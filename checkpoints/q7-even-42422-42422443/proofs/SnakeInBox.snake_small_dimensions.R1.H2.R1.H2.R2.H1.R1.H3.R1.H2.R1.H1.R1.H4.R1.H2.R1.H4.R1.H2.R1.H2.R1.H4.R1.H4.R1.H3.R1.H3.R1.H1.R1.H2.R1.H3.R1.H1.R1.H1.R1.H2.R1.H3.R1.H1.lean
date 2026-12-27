import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s28825 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375485) (lf 155653) (lf 155653)) (node (lf 12148088997) (lf 126455917625396) (lf 12148088997) (lf 12148088997)) (node (lf 13758980291) (lf 1022421580829409328) (lf 13758980291) (lf 13758980291)) (node (lf 16980484325) (lf 120957016735770) (lf 16980484325) (lf 16980484325))) (node (node (lf 1138699) (lf 119855693643854) (lf 1138699) (lf 1138699)) (node (lf 34637904994319) (lf 1035940071326990412) (lf 34637904994319) (lf 34637904994319)) (node (lf 16443482329) (lf 7231790286609372577804) (lf 16443482329) (lf 16443482329)) (node (lf 17114783959) (lf 7674737335355692335136) (lf 17114783959) (lf 17114783959))) (node (node (lf 12013723795) (lf 13690830876) (lf 12013723795) (lf 12013723795)) (node (lf 34638307581975) (lf 15436021862) (lf 34638307581975) (lf 34638307581975)) (node (lf 1126021967399051474) (lf 6493974567954688507918) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3277077) (lf 122058541875260) (lf 3277077) (lf 3277077))) (node (node (lf 33537050976269) (lf 139648580960286) (lf 33537050976269) (lf 33537050976269)) (node (lf 1515681) (lf 1022408384944848918) (lf 1515681) (lf 1515681)) (node (lf 130307766132901) (lf 7674638249566820237332) (lf 130307766132901) (lf 130307766132901)) (lf 3227973))) (node (node (node (lf 1204359) (lf 98959536390151) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 1008918473160097846) (lf 1384489) (lf 1384489)) (node (lf 130306155323533) (lf 124807320944700) (lf 130306155323533) (lf 130306155323533)) (node (lf 974965) (lf 104457765879834) (lf 974965) (lf 974965))) (node (node (lf 13758472331) (lf 119855693889626) (lf 13758472331) (lf 13758472331)) (node (lf 8781442908838841073806) (lf 14362001486) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48934106488855) (lf 999887087601975308) (lf 48934106488855) (lf 48934106488855)) (node (lf 14020088513050675347516) (lf 936838887815741476) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 84023517546404981246148614) (lf 1026940568519524380) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1531963) (lf 1022418279878557708) (lf 1531963) (lf 1531963)) (node (lf 123710025162911) (lf 7010591488410552565774) (lf 123710025162911) (lf 123710025162911)) (node (lf 3522847) (lf 999907982081310788) (lf 3522847) (lf 3522847))) (node (node (lf 10551816850933027127310) (lf 102266258800686) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 125907840311491) (lf 15234203674) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143297191) (lf 990906277163565076) (lf 131407143297191) (lf 131407143297191)) (lf 3342673))) (node (node (node (lf 1105927) (lf 138547525812252) (lf 1105927) (lf 1105927)) (node (lf 12416524453) (lf 139646433427510) (lf 12416524453) (lf 12416524453)) (node (lf 53331750412361) (lf 138003609010238) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023635) (lf 120960238354458) (lf 2023635) (lf 2023635))) (node (node (lf 783713206245908614) (lf 16912523388) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 3959873587) (lf 981902374564741206) (lf 3959873587) (lf 3959873587)) (node (lf 122609976533143) (lf 999903580276637708) (lf 122609976533143) (lf 122609976533143)) (node (lf 9408965512754617893054) (lf 7674701309857208188966) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 2214797333) (lf 17046683676) (lf 2214797333) (lf 2214797333)) (node (lf 1423205656064114740) (lf 1022408384407977998) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 123710025212121) (lf 5903633724897170210836) (lf 123710025212121) (lf 123710025212121)) (lf 3178801)) (node (node (lf 8191210140627843072142) (lf 9371981913024715604014) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 127008023044291) (lf 1022424878290599968) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108541542600) (lf 7969714098252183502870) (lf 128108541542600) (lf 128108541542600)) (lf 3318163))) (node (node (node (lf 79791760605869320014184452) (lf 1089590) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550758563) (lf 119859250413626) (lf 12550758563) (lf 12550758563)) (node (lf 5839151171) (lf 1044959922079203408) (lf 5839151171) (lf 5839151171)) (node (lf 2072821) (lf 828750296393383968) (lf 2072821) (lf 2072821))) (node (node (lf 14026940559) (lf 12080021532) (lf 14026940559) (lf 14026940559)) (node (lf 93091568025196665124454420) (lf 14630715482) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12691900407449987383320) (lf 7010438366023221690382) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3260681) (lf 7969876242132420296752) (lf 3260681) (lf 3260681))) (node (node (lf 32437673631771) (lf 10603839518) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325179) (lf 1022408384810631188) (lf 17114325179) (lf 17114325179)) (node (lf 123709622460577) (lf 6789122476433113088020) (lf 123709622460577) (lf 123709622460577)) (lf 3309881)) (node (node (lf 15100813471) (lf 8265060178308352278580) (lf 15100813471) (lf 15100813471)) (node (lf 7047159881) (lf 124809335046180) (lf 7047159881) (lf 7047159881)) (node (lf 1958125) (lf 7674701301061115166742) (lf 1958125) (lf 1958125)) (lf 3391851)))) (node (node (node (node (lf 548871) (lf 3473789) (lf 548871) (lf 548871)) (node (lf 30239724199971) (lf 139650057355316) (lf 30239724199971) (lf 30239724199971)) (node (lf 14698504331) (lf 1022435874480783408) (lf 14698504331) (lf 14698504331)) (node (lf 2072813) (lf 936839987327189018) (lf 2072813) (lf 2072813))) (node (node (lf 9597722763) (lf 1105998) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 119860458373196) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16443449493) (lf 990874390789013516) (lf 16443449493) (lf 16443449493)) (node (lf 13872496543863466164280) (lf 990906277968871456) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 29139004465171) (lf 119852807864348) (lf 29139004465171) (lf 29139004465171)) (node (lf 1515577) (lf 9372081023002843512934) (lf 1515577) (lf 1515577)) (node (lf 15101305051) (lf 990879888481452046) (lf 15101305051) (lf 15101305051)) (node (lf 3211543) (lf 122059749982268) (lf 3211543) (lf 3211543))) (node (node (lf 1302559) (lf 98967723868206) (lf 1302559) (lf 1302559)) (node (lf 5033746499) (lf 1022424877619511318) (lf 5033746499) (lf 5033746499)) (node (lf 9003074085041039229124) (lf 7969822183543728963604) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3162439))) (node (node (node (lf 1335443) (lf 117656804573212) (lf 1335443) (lf 1335443)) (node (lf 7046766631) (lf 14630469686) (lf 7046766631) (lf 7046766631)) (node (lf 8117504253868195217548) (lf 124808529051708) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974931) (lf 14898659354) (lf 974931) (lf 974931))) (node (node (lf 25840603766799) (lf 15033491552) (lf 25840603766799) (lf 25840603766799)) (node (lf 1450033) (lf 1144034160575987790) (lf 1450033) (lf 1450033)) (node (lf 12618104419557713690646) (lf 7674638245168773726220) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16980549853) (lf 6789194543922755797030) (lf 16980549853) (lf 16980549853))) (node (node (lf 118208171548823) (lf 1135026961187029020) (lf 118208171548823) (lf 118208171548823)) (node (lf 94905178124558541550600218) (lf 1022425976460066828) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 140202699612319) (lf 120955809005582) (lf 140202699612319) (lf 140202699612319)) (node (lf 3277089) (lf 999917878491414608) (lf 3277089) (lf 3277089))) (node (node (lf 122606352326807) (lf 112161863598126) (lf 122606352326807) (lf 122606352326807)) (node (lf 15369576645) (lf 124808529051674) (lf 15369576645) (lf 15369576645)) (node (lf 9076843046387410583718) (lf 122060555845652) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3178841))) (node (node (node (lf 581639) (lf 10604306462) (lf 581639) (lf 581639)) (node (lf 15637881001) (lf 8265060181606887161914) (lf 15637881001) (lf 15637881001)) (node (lf 12396644407632502259728) (lf 1022435875822960708) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1859795) (lf 122060286918682) (lf 1859795) (lf 1859795))) (node (node (lf 2214731791) (lf 17046683655) (lf 2214731791) (lf 2214731791)) (node (lf 12550824099) (lf 126458199326806) (lf 12550824099) (lf 12550824099)) (node (lf 8191327264458147414166) (lf 999913475881435148) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17047716064) (lf 999913477626265638) (lf 17047716064) (lf 17047716064))) (node (node (lf 5972959257) (lf 9371729702649489375262) (lf 5972959257) (lf 5972959257)) (node (lf 34638576148527) (lf 1022421578547707918) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101321433) (lf 720657306387431444) (lf 15101321433) (lf 15101321433)) (lf 3309873)) (node (node (lf 18144022470673) (lf 1135002771931463726) (lf 18144022470673) (lf 18144022470673)) (node (lf 1035945575462789254) (lf 124809335013408) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 128108541313192) (lf 7674593214670058078230) (lf 128108541313192) (lf 128108541313192)) (lf 3514795))) (node (node (node (lf 1646727) (lf 102263641718842) (lf 1646727) (lf 1646727)) (node (lf 11879620749) (lf 125356808634426) (lf 11879620749) (lf 11879620749)) (node (lf 1761491) (lf 15235530972) (lf 1761491) (lf 1761491)) (node (lf 2007221) (lf 855771894291857440) (lf 2007221) (lf 2007221))) (node (node (lf 11879587985) (lf 5234933788) (lf 11879587985) (lf 11879587985)) (node (lf 134702591025317) (lf 1144034160576233562) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101272265) (lf 990874390923231246) (lf 15101272265) (lf 15101272265)) (node (lf 3195149) (lf 936849882932019256) (lf 3195149) (lf 3195149))) (node (node (lf 50031738707987) (lf 117658348077086) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015911243935) (lf 1022424877485293588) (lf 105015911243935) (lf 105015911243935)) (node (lf 827491) (lf 7674566191972782178324) (lf 827491) (lf 827491)) (lf 3440955)) (node (node (lf 12013838499) (lf 1144013269854961716) (lf 12013838499) (lf 12013838499)) (node (lf 15638012103) (lf 124805710315558) (lf 15638012103) (lf 15638012103)) (node (lf 1958115) (lf 999907978994302998) (lf 1958115) (lf 1958115)) (lf 3359091)))) (node (node (node (node (lf 286739) (lf 3383707) (lf 286739) (lf 286739)) (node (lf 88859811120682653817520134) (lf 102259816349750) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12248998395249496195084) (lf 124806918275128) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7449927727) (lf 936845484885409818) (lf 7449927727) (lf 7449927727))) (node (node (lf 13624270987) (lf 1026938371845161046) (lf 13624270987) (lf 13624270987)) (node (lf 97318524477583) (lf 9371954907919625748556) (lf 97318524477583) (lf 97318524477583)) (node (lf 16443285653) (lf 936825693675929612) (lf 16443285653) (lf 16443285653)) (node (lf 1007707) (lf 122060555943968) (lf 1007707) (lf 1007707))) (node (node (lf 99516071190675) (lf 8053702684) (lf 99516071190675) (lf 99516071190675)) (node (lf 66524279136297) (lf 1022395190134030348) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103053766861) (lf 7010510423617259749390) (lf 139103053766861) (lf 139103053766861)) (node (lf 3326231) (lf 999906882167013438) (lf 3326231) (lf 3326231))) (node (node (lf 18144022421519) (lf 981880382318624814) (lf 18144022421519) (lf 18144022421519)) (node (lf 8338874188302428700867) (lf 124809334931478) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273252903) (lf 120956211658772) (lf 57731273252903) (lf 57731273252903)) (lf 3342663))) (node (node (node (lf 106501) (lf 126450682527751) (lf 106501) (lf 106501)) (node (lf 3825606697) (lf 15301640246) (lf 3825606697) (lf 3825606697)) (node (lf 8707854109071898083468) (lf 15235530812) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 679987) (lf 972881979022753818) (lf 679987) (lf 679987))) (node (node (lf 81604190059559036492267526) (lf 125352379449349) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1450159) (lf 1135030259721961550) (lf 1450159) (lf 1450159)) (node (lf 135804653084887) (lf 7231952416195958210572) (lf 135804653084887) (lf 135804653084887)) (node (lf 1720444884832141422) (lf 828753594928267302) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 963853893275631750) (lf 123153356161052) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 137451705688242) (lf 138003474382860) (lf 137451705688242) (lf 137451705688242)) (node (lf 9371954918371161194654) (lf 7969849201842958352398) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3260709)) (node (node (lf 105014031999119) (lf 117659421818926) (lf 105014031999119) (lf 105014031999119)) (node (lf 47834058006599) (lf 16846143514) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731273498697) (lf 936831191234068502) (lf 57731273498697) (lf 57731273498697)) (lf 3293529))) (node (node (node (lf 1630343) (lf 11678048302) (lf 1630343) (lf 1630343)) (node (lf 3959775243) (lf 1026922976333381690) (lf 3959775243) (lf 3959775243)) (node (lf 123159329734856) (lf 1022431477910601798) (lf 123159329734856) (lf 123159329734856)) (node (lf 2007157) (lf 738678303845810208) (lf 2007157) (lf 2007157))) (node (node (lf 3288473613) (lf 95661135872028) (lf 3288473613) (lf 3288473613)) (node (lf 33538930286643) (lf 8412724223781565628506) (lf 33538930286643) (lf 33538930286643)) (node (lf 9076798001593970114710) (lf 666610814203101198) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293443) (lf 882802288551755824) (lf 3293443) (lf 3293443))) (node (node (lf 12416393367) (lf 10603642910) (lf 12416393367) (lf 12416393367)) (node (lf 69823216705583) (lf 1022435872199081998) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101321377) (lf 81367887200276) (lf 15101321377) (lf 15101321377)) (lf 3408183)) (node (node (lf 53328528777241) (lf 98961281433652) (lf 53328528777241) (lf 53328528777241)) (node (lf 5436416071) (lf 1022408385884373028) (lf 5436416071) (lf 5436416071)) (node (lf 892971) (lf 7010591492808599076886) (lf 892971) (lf 892971)) (lf 3359079))) (node (node (node (lf 1646725) (lf 1144016568994218042) (lf 1646725) (lf 1646725)) (node (lf 129754184630436) (lf 12483231802) (lf 129754184630436) (lf 129754184630436)) (node (lf 14698602707) (lf 7010402336126691033100) (lf 14698602707) (lf 14698602707)) (node (lf 8121147447) (lf 122056528592928) (lf 8121147447) (lf 8121147447))) (node (node (lf 1543675923) (lf 918836583665713180) (lf 1543675923) (lf 1543675923)) (node (lf 1098979476296319124) (lf 138553498501216) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 50033349713947) (lf 828740400520052750) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211535) (lf 7674701319752812838968) (lf 3211535) (lf 3211535))) (node (node (lf 18143888236557) (lf 123155906297886) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819308721) (lf 1022431474555158548) (lf 12819308721) (lf 12819308721)) (node (lf 1859779) (lf 8560009907512451268628) (lf 1859779) (lf 1859779)) (lf 3195197)) (node (node (lf 1351717) (lf 9371927873127721943092) (lf 1351717) (lf 1351717)) (node (lf 14564335817) (lf 1022431475763118118) (lf 14564335817) (lf 14564335817)) (node (lf 1859755) (lf 990910675344359446) (lf 1859755) (lf 1859755)) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 1204357) (lf 1204357)) (node (lf 8486285992611741450374) (lf 12482723894) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 121509793849485) (lf 1022431476971077688) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114718439) (lf 855785088431357978) (lf 17114718439) (lf 17114718439))) (node (node (lf 9887580933094851559428) (lf 117656670634070) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 131403384938639) (lf 138552156323916) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098997070428668052) (lf 720652910220017676) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2056411) (lf 7010591500505180471332) (lf 2056411) (lf 2056411))) (node (node (lf 1237015) (lf 1035945568885194780) (lf 1237015) (lf 1237015)) (node (lf 11511308765289750265880) (lf 1022405085738827788) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 123710025195735) (lf 792711603769704462) (lf 123710025195735) (lf 123710025195735)) (node (lf 3359007) (lf 8560226103384309628990) (lf 3359007) (lf 3359007))) (node (node (lf 34636696870935) (lf 95665565122606) (lf 34636696870935) (lf 34636696870935)) (node (lf 11953940559313576148996) (lf 124805575901210) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407277777095) (lf 999903580813508628) (lf 131407277777095) (lf 131407277777095)) (lf 3457359))) (node (node (node (lf 1155205) (lf 229383) (lf 1155205) (lf 1155205)) (node (lf 11879653543) (lf 1144040757645852726) (lf 11879653543) (lf 11879653543)) (node (lf 12322920480632667160590) (lf 1022431477373730878) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2007251) (lf 972885277557686298) (lf 2007251) (lf 2007251))) (node (node (lf 96217938911371) (lf 15436144742) (lf 96217938911371) (lf 96217938911371)) (node (lf 1450129) (lf 16912449614) (lf 1450129) (lf 1450129)) (node (lf 135804250415255) (lf 972854491232043020) (lf 135804250415255) (lf 135804250415255)) (node (lf 14093884496544902529086) (lf 855775192826740774) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1677910037) (lf 15435874332) (lf 1677910037) (lf 1677910037)) (node (lf 33539064504349) (lf 1022399588314824718) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332287299617) (lf 999907978457432078) (lf 53332287299617) (lf 53332287299617)) (lf 3227943)) (node (node (lf 855771900802154638) (lf 123156980039726) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 98531217821732469624815622) (lf 1022413883174158368) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282128667113555558440) (lf 6125039690877872898070) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3440987))) (node (node (node (lf 598033) (lf 1144013269854748677) (lf 598033) (lf 598033)) (node (lf 1400971) (lf 117660227125306) (lf 1400971) (lf 1400971)) (node (lf 123159329702032) (lf 1044959921408114758) (lf 123159329702032) (lf 123159329702032)) (node (lf 8389566565) (lf 7674593220167616217120) (lf 8389566565) (lf 8389566565))) (node (node (lf 5436219409) (lf 837768490630152220) (lf 5436219409) (lf 5436219409)) (node (lf 33538661720085) (lf 8486529214475047567450) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526963769369) (lf 990873291411587086) (lf 66526963769369) (lf 66526963769369)) (node (lf 3383707) (lf 120958090706992) (lf 3383707) (lf 3383707))) (node (node (lf 14563877013) (lf 9371783745845017919518) (lf 14563877013) (lf 14563877013)) (node (lf 69823216672799) (lf 1022399588717477908) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101305041) (lf 122055723008020) (lf 15101305041) (lf 15101305041)) (lf 3178809)) (node (node (lf 10625756950164884619280) (lf 1144013269854765108) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5973286981) (lf 1022424878559035428) (lf 5973286981) (lf 5973286981)) (node (lf 811083) (lf 936831191234347030) (lf 811083) (lf 811083)) (lf 3539303))) (node (node (node (lf 1384601) (lf 13691297868) (lf 1384601) (lf 1384601)) (node (lf 129754184581260) (lf 9372080998813587701818) (lf 129754184581260) (lf 129754184581260)) (node (lf 14698569875) (lf 5903624713299868942348) (lf 14698569875) (lf 14698569875)) (node (lf 7986798679) (lf 7305793446681575456800) (lf 7986798679) (lf 7986798679))) (node (node (lf 5570224147) (lf 1144016568389681180) (lf 5570224147) (lf 5570224147)) (node (lf 31339772796951) (lf 9298194966416557129828) (lf 31339772796951) (lf 31339772796951)) (node (lf 12765696388194831515674) (lf 972855590743392270) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326223) (lf 8560226100085774745656) (lf 3326223) (lf 3326223))) (node (node (lf 33537051025421) (lf 126454441230366) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564849) (lf 1044959918052671508) (lf 1564849) (lf 1564849)) (node (lf 57731139018789) (lf 7674584206371291693076) (lf 57731139018789) (lf 57731139018789)) (lf 3350935)) (node (node (lf 88255274414891845003001860) (lf 8486529193584326639668) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663051) (lf 1044959919260631078) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 87964957016090) (lf 1941613) (lf 1941613)) (lf 3449251))))) (node (node (node (node (node (lf 548869) (lf 3391869) (lf 548869) (lf 548869)) (node (lf 15369412773) (lf 9371981916323250487348) (lf 15369412773) (lf 15369412773)) (node (lf 14698520779) (lf 1022424879364341808) (lf 14698520779) (lf 14698520779)) (node (lf 15906676941) (lf 122056528363546) (lf 15906676941) (lf 15906676941))) (node (node (lf 1006739467) (lf 123154228576334) (lf 1006739467) (lf 1006739467)) (node (lf 34637770743823) (lf 13690847308) (lf 34637770743823) (lf 34637770743823)) (node (lf 14832836757) (lf 990873291277369356) (lf 14832836757) (lf 14832836757)) (node (lf 16577781975) (lf 990900780410650656) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161207443) (lf 112158239719452) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 138553901154406) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1126021967399051466) (lf 720654009731645454) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3293461) (lf 936856480001851452) (lf 3293461) (lf 3293461))) (node (node (lf 10478020867438799962132) (lf 810743594062610478) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1450145) (lf 1022413882503069718) (lf 1450145) (lf 1450145)) (node (lf 134705812644037) (lf 828743699323617300) (lf 134705812644037) (lf 134705812644037)) (lf 3260741))) (node (node (node (lf 1204363) (lf 9060139036) (lf 1204363) (lf 1204363)) (node (lf 2751782949) (lf 13690830902) (lf 2751782949) (lf 2751782949)) (node (lf 121509793800333) (lf 124807723647036) (lf 121509793800333) (lf 121509793800333)) (node (lf 958547) (lf 114354578489370) (lf 958547) (lf 958547))) (node (node (lf 13758505101) (lf 1026943867054456837) (lf 13758505101) (lf 13758505101)) (node (lf 8781505959783715651726) (lf 1135024762163740750) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 47834326425623) (lf 7010510422517748121612) (lf 47834326425623) (lf 47834326425623)) (node (lf 1711436586065756220) (lf 7674701308757696561188) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 84023517546408279781031942) (lf 1035947767908483100) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638710399003) (lf 124803965485068) (lf 34638710399003) (lf 34638710399003)) (node (lf 140202833862815) (lf 855761998687207438) (lf 140202833862815) (lf 140202833862815)) (node (lf 3178785) (lf 999913479639531588) (lf 3178785) (lf 3178785))) (node (node (lf 10551816850382935736334) (lf 837765196256067630) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 15369543875) (lf 124807320944666) (lf 15369543875) (lf 15369543875)) (node (lf 135805189808295) (lf 999913476418306068) (lf 135805189808295) (lf 135805189808295)) (lf 3424599))) (node (node (node (lf 122887) (lf 10603446277) (lf 122887) (lf 122887)) (node (lf 15637749925) (lf 1144052852273938486) (lf 15637749925) (lf 15637749925)) (node (lf 53331750412305) (lf 1044959920871243838) (lf 53331750412305) (lf 53331750412305)) (node (lf 2023603) (lf 122059749982234) (lf 2023603) (lf 2023603))) (node (node (lf 783713206178758790) (lf 16912449543) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12550840499) (lf 123159664394326) (lf 12550840499) (lf 12550840499)) (node (lf 135804653068439) (lf 8560145011103226118156) (lf 135804653068439) (lf 135804653068439)) (node (lf 2089213) (lf 990896382766727206) (lf 2089213) (lf 2089213))) (node (node (lf 3825410069) (lf 138546787581980) (lf 3825410069) (lf 3825410069)) (node (lf 1423205656064114716) (lf 1022413881966198798) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 15101321437) (lf 6789077440436839301140) (lf 15101321437) (lf 15101321437)) (lf 3211569)) (node (node (lf 999903581552427150) (lf 11677925422) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 963880284776317062) (lf 1022425977802244128) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 128108541542568) (lf 990879889018322966) (lf 128108541542568) (lf 128108541542568)) (lf 3375457))) (node (node (node (lf 1187975) (lf 1105974) (lf 1187975) (lf 1187975)) (node (lf 12550758539) (lf 123157785346106) (lf 12550758539) (lf 12550758539)) (node (lf 5839151123) (lf 124809335472216) (lf 5839151123) (lf 5839151123)) (node (lf 16980549813) (lf 7674674284960909033504) (lf 16980549813) (lf 16980549813))) (node (node (lf 10805715085) (lf 98964099989532) (lf 10805715085) (lf 10805715085)) (node (lf 101716973740197) (lf 138553095848026) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101272279) (lf 7305586271203111387150) (lf 15101272279) (lf 15101272279)) (node (lf 3293449) (lf 999913478297354288) (lf 3293449) (lf 3293449))) (node (node (lf 50029859676187) (lf 86869472296990) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819226783) (lf 1022413882368851988) (lf 12819226783) (lf 12819226783)) (node (lf 15101272225) (lf 720657308266528788) (lf 15101272225) (lf 15101272225)) (lf 3326265)) (node (node (lf 1008894837821472912) (lf 112162266251316) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13490512069) (lf 1044959919126413348) (lf 13490512069) (lf 13490512069)) (node (lf 1941731) (lf 7969849206241004863510) (lf 1941731) (lf 1941731)) (lf 3457387)))) (node (node (node (node (lf 155659) (lf 3506557) (lf 155659) (lf 155659)) (node (lf 56628540203047) (lf 1144013269855305780) (lf 56628540203047) (lf 56628540203047)) (node (lf 1679437) (lf 124809335144496) (lf 1679437) (lf 1679437)) (node (lf 1941709) (lf 122056931065882) (lf 1941709) (lf 1941709))) (node (node (lf 11476770955) (lf 8926462030) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943849737030778894) (lf 981896877006602316) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16443482309) (lf 720652908340920332) (lf 16443482309) (lf 16443482309)) (node (lf 13872496543863466033208) (lf 8560226086891635212320) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 83417800140907063963435012) (lf 125351037091868) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339772813353) (lf 16912449656) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709890977997) (lf 999887087736193038) (lf 123709890977997) (lf 123709890977997)) (node (lf 3227927) (lf 120960775290940) (lf 3227927) (lf 3227927))) (node (node (lf 18144022454295) (lf 9371756733043346669614) (lf 18144022454295) (lf 18144022454295)) (node (lf 13356277955) (lf 1022425977131155478) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229092) (lf 855765297222090772) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3211591))) (node (node (node (lf 1597587) (lf 123151744991237) (lf 1597587) (lf 1597587)) (node (lf 3288670245) (lf 15033172022) (lf 3288670245) (lf 3288670245)) (node (lf 8707800064226900869260) (lf 124809065988156) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974899) (lf 127550328635418) (lf 974899) (lf 974899))) (node (node (lf 43432789811215) (lf 1035953267681312868) (lf 43432789811215) (lf 43432789811215)) (node (lf 1369121227842846736) (lf 1026943867054456910) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 12618104419007622332438) (lf 990888684440387596) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980484317) (lf 792724797909237798) (lf 16980484317) (lf 16980484317))) (node (node (lf 118208171532435) (lf 1026943867054456860) (lf 118208171532435) (lf 118208171532435)) (node (lf 94905178115550791936065562) (lf 1022431474018287628) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 140202699579551) (lf 122055320633358) (lf 140202699579551) (lf 140202699579551)) (node (lf 3326241) (lf 122060556337232) (lf 3326241) (lf 3326241))) (node (node (lf 105014166282383) (lf 11677581358) (lf 105014166282383) (lf 105014166282383)) (node (lf 15369609413) (lf 124809065988122) (lf 15369609413) (lf 15369609413)) (node (lf 9076870067985174806694) (lf 720658405899059222) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211609))) (node (node (node (lf 1171591) (lf 95666571755566) (lf 1171591) (lf 1171591)) (node (lf 8560118009301034123428) (lf 112162668904506) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12396644407632368042000) (lf 124809335308356) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1859763) (lf 14899970074) (lf 1859763) (lf 1859763))) (node (node (lf 3288473615) (lf 17046757502) (lf 3288473615) (lf 3288473615)) (node (lf 12550824083) (lf 14362280022) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061571222) (lf 6051198666989325418510) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162371) (lf 828759092486406192) (lf 3162371) (lf 3162371))) (node (node (lf 5973155865) (lf 6862999530218191224862) (lf 5973155865) (lf 5973155865)) (node (lf 34638576148511) (lf 1022424877082640398) (lf 34638576148511) (lf 34638576148511)) (node (lf 123710025179297) (lf 738671705165348884) (lf 123710025179297) (lf 123710025179297)) (lf 3375413)) (node (node (lf 53328528793629) (lf 1144009971320422446) (lf 53328528793629) (lf 53328528793629)) (node (lf 1035945575395639430) (lf 124809469231136) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108407095464) (lf 990883187553255446) (lf 128108407095464) (lf 128108407095464)) (lf 3391845))) (node (node (node (lf 1187973) (lf 963872583899070522) (lf 1187973) (lf 1187973)) (node (lf 15906250893) (lf 1026922977675739194) (lf 15906250893) (lf 15906250893)) (node (lf 1794259) (lf 127558584336488) (lf 1794259) (lf 1794259)) (node (lf 8523817079) (lf 936836688792485920) (lf 8523817079) (lf 8523817079))) (node (node (lf 14027071633) (lf 123151745204252) (lf 14027071633) (lf 14027071633)) (node (lf 134702322458773) (lf 125359358771296) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101272217) (lf 999881590177972238) (lf 15101272217) (lf 15101272217)) (node (lf 3244301) (lf 972878680487854136) (lf 3244301) (lf 3244301))) (node (node (lf 50031738707979) (lf 963857189729648670) (lf 50031738707979) (lf 50031738707979)) (node (lf 140200551866543) (lf 1130511268542185492) (lf 140200551866543) (lf 140200551866543)) (node (lf 843875) (lf 7969714097152671875092) (lf 843875) (lf 843875)) (lf 3473723)) (node (node (lf 11476983971) (lf 117659824472116) (lf 11476983971) (lf 11476983971)) (node (lf 14027399365) (lf 1022421580158320678) (lf 14027399365) (lf 14027399365)) (node (lf 1958091) (lf 990906277297782806) (lf 1958091) (lf 1958091)) (lf 3391859)))) (node (node (node (node (lf 548899) (lf 3408255) (lf 548899) (lf 548899)) (node (lf 88859811120685952419553286) (lf 963872580610506806) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12249124497688531386380) (lf 1022421581366280248) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523735119) (lf 120958090608666) (lf 8523735119) (lf 8523735119))) (node (node (lf 909820592747806859) (lf 1035945571099918422) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 105015240155279) (lf 125358016593996) (lf 105015240155279) (lf 105015240155279)) (node (lf 1098999269854691524) (lf 120955674509324) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 1007675) (lf 6789194542823244169252) (lf 1007675) (lf 1007675))) (node (node (lf 12147925139) (lf 138546787237916) (lf 12147925139) (lf 12147925139)) (node (lf 66524279119913) (lf 1022398488668962828) (lf 66524279119913) (lf 66524279119913)) (node (lf 15101305037) (lf 7305658328797149446158) (lf 15101305037) (lf 15101305037)) (node (lf 3162395) (lf 999907981678657598) (lf 3162395) (lf 3162395))) (node (node (lf 34636831121431) (lf 1008901980485500974) (lf 34636831121431) (lf 34636831121431)) (node (lf 1613893) (lf 124809469149206) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798918) (lf 122055723286548) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3375437))) (node (node (node (lf 172037) (lf 126452897726492) (lf 172037) (lf 172037)) (node (lf 7046832169) (lf 1144039658134208566) (lf 7046832169) (lf 7046832169)) (node (lf 44535523106831) (lf 16846143548) (lf 44535523106831) (lf 44535523106831)) (node (lf 111830139851395718072385586) (lf 120959030247450) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 81605370651179753903570950) (lf 125353252028516) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11879702697) (lf 15435874382) (lf 11879702697) (lf 11879702697)) (node (lf 122610110881943) (lf 990893082486964236) (lf 122610110881943) (lf 122610110881943)) (node (lf 14093884496544902529086) (lf 7674674288259443916838) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 963857191877664902) (lf 1135030259721961500) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 137451705688234) (lf 124809469067276) (lf 137451705688234) (lf 137451705688234)) (node (lf 1144037465621479582) (lf 990896381156114446) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3309861)) (node (node (lf 122606218043535) (lf 119858445107246) (lf 122606218043535) (lf 122606218043535)) (node (lf 56630687948871) (lf 127558583386138) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731273498665) (lf 972859988789903382) (lf 57731273498665) (lf 57731273498665)) (lf 3342681))) (node (node (node (lf 139271) (lf 1144009971924451374) (lf 139271) (lf 139271)) (node (lf 1433771) (lf 12482887738) (lf 1433771) (lf 1433771)) (node (lf 1008921229187940496) (lf 1022435875957178438) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8389599349) (lf 7674584212968361459744) (lf 8389599349) (lf 8389599349))) (node (node (lf 5435957261) (lf 11677319196) (lf 5435957261) (lf 5435957261)) (node (lf 33538930286629) (lf 8486511200076538052698) (lf 33538930286629) (lf 33538930286629)) (node (lf 1777753) (lf 7010429358823966933006) (lf 1777753) (lf 1777753)) (node (lf 3326211) (lf 891809487940714544) (lf 3326211) (lf 3326211))) (node (node (lf 14563877015) (lf 837756397344473118) (lf 14563877015) (lf 14563877015)) (node (lf 69823216705567) (lf 124809334865934) (lf 69823216705567) (lf 69823216705567)) (node (lf 123709890961617) (lf 855765297221812244) (lf 123709890961617) (lf 123709890961617)) (lf 3424567)) (node (node (lf 10625473221738958618640) (lf 1008905279020384308) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 5973286983) (lf 1022418281489170468) (lf 5973286983) (lf 5973286983)) (node (lf 909411) (lf 7674674279463350894614) (lf 909411) (lf 909411)) (lf 3424615))) (node (node (node (lf 1253521) (lf 112159112151116) (lf 1253521) (lf 1253521)) (node (lf 1062946280492531852) (lf 138550948364346) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 14430134467) (lf 7674485122781442850828) (lf 14430134467) (lf 14430134467)) (node (lf 8523800679) (lf 1044923081459990560) (lf 8523800679) (lf 8523800679))) (node (node (lf 1812111379) (lf 102259816349724) (lf 1812111379) (lf 1812111379)) (node (lf 9002839869819446395028) (lf 139653010145376) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1558312547387064394) (lf 78069352316942) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3244303) (lf 990896383974686776) (lf 3244303) (lf 3244303))) (node (node (lf 33537319477275) (lf 9371954882630858309662) (lf 33537319477275) (lf 33537319477275)) (node (lf 12819308705) (lf 1022435872601735188) (lf 12819308705) (lf 12819308705)) (node (lf 1859747) (lf 738671706776043540) (lf 1859747) (lf 1859747)) (lf 3244349)) (node (node (lf 55528894308389) (lf 123157382692916) (lf 55528894308389) (lf 55528894308389)) (node (lf 15638077641) (lf 1022435873809694758) (lf 15638077641) (lf 15638077641)) (node (lf 2056395) (lf 122060555862038) (lf 2056395) (lf 2056395)) (lf 3375481)))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 1335429) (lf 1335429)) (node (lf 1035920284480454790) (lf 102262634922038) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 121510062301381) (lf 1022435875017654328) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040911023) (lf 936849882931986458) (lf 16040911023) (lf 16040911023))) (node (node (lf 81000833945388945089052676) (lf 117656804851798) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131404458745999) (lf 139651667968076) (lf 131404458745999) (lf 131404458745999)) (node (lf 1098999269451923604) (lf 7010483400919983849484) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2056379) (lf 7674674287159932289060) (lf 2056379) (lf 2056379))) (node (node (lf 47832447049751) (lf 14362001436) (lf 47832447049751) (lf 47832447049751)) (node (lf 11511308765289616048152) (lf 1022407284762116108) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 140202833862875) (lf 7674638246268285353998) (lf 140202833862875) (lf 140202833862875)) (node (lf 3408159) (lf 999917877283455038) (lf 3408159) (lf 3408159))) (node (node (lf 34636696870927) (lf 1135002771930923054) (lf 34636696870927) (lf 34636696870927)) (node (lf 11953940561512800755716) (lf 124805710135322) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 135805324288199) (lf 8560145015501272629268) (lf 135805324288199) (lf 135805324288199)) (lf 3490127))) (node (node (node (lf 1220741) (lf 1105948) (lf 1220741) (lf 1220741)) (node (lf 12416524455) (lf 983094) (lf 12416524455) (lf 12416524455)) (node (lf 1712209) (lf 1022435875420307518) (lf 1712209) (lf 1712209)) (node (lf 2007219) (lf 120959432949786) (lf 2007219) (lf 2007219))) (node (node (lf 6420178585566483398790) (lf 126451891093509) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1466419) (lf 17046683726) (lf 1466419) (lf 1466419)) (node (lf 122609976631495) (lf 120955674787852) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114718431) (lf 936839987327369254) (lf 17114718431) (lf 17114718431))) (node (node (lf 2214797335) (lf 1144040757645852700) (lf 2214797335) (lf 2214797335)) (node (lf 68723570860085) (lf 124804099424270) (lf 68723570860085) (lf 68723570860085)) (node (lf 193520556769360) (lf 990906276760911886) (lf 193520556769360) (lf 193520556769360)) (lf 3260711)) (node (node (lf 999887088878010510) (lf 9371954891426951331886) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 98531217821735768226848774) (lf 1022418281220735008) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108807751456828358694338600) (lf 6789122477532624715798) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3473755))) (node (node (node (lf 335897) (lf 1144013269854748679) (lf 335897) (lf 335897)) (node (lf 11745452195) (lf 963872582892437562) (lf 11745452195) (lf 11745452195)) (node (lf 1008921229187940496) (lf 1022435876628267088) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8389566517) (lf 7969741125347505913888) (lf 8389566517) (lf 8389566517))) (node (node (lf 9731956877) (lf 1008905279020367900) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025198314593337380) (lf 125358956118106) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12691792317210438467608) (lf 999880490666328078) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3178761) (lf 122057602334768) (lf 3178761) (lf 3178761))) (node (node (lf 12416458905) (lf 112160789856286) (lf 12416458905) (lf 12416458905)) (node (lf 69823216607263) (lf 124804502077460) (lf 69823216607263) (lf 69823216607263)) (node (lf 123709890896033) (lf 1044916484389945364) (lf 123709890896033) (lf 123709890896033)) (lf 3211577)) (node (node (lf 10625756950164750401552) (lf 8264979113515059462196) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 7047028805) (lf 1022425978070679588) (lf 7047028805) (lf 7047028805)) (node (lf 811051) (lf 972859988790181910) (lf 811051) (lf 811051)) (lf 3178857))) (node (node (node (lf 1646745) (lf 13691314252) (lf 1646745) (lf 1646745)) (node (lf 1433647) (lf 963882476215320652) (lf 1433647) (lf 1433647)) (node (lf 14564352149) (lf 6051198665889813790732) (lf 14564352149) (lf 14564352149)) (node (lf 7986798647) (lf 7674728328156437577760) (lf 7986798647) (lf 7986798647))) (node (node (lf 10134659219) (lf 112155421147164) (lf 10134659219) (lf 10134659219)) (node (lf 34638441930791) (lf 15301804132) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610379350227) (lf 120955808727054) (lf 122610379350227) (lf 122610379350227)) (node (lf 3178773) (lf 122060556140600) (lf 3178773) (lf 3178773))) (node (node (lf 18143888187405) (lf 1035914783767707678) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564833) (lf 124804636295190) (lf 1564833) (lf 1564833)) (node (lf 107598678076773038304280644) (lf 990882087907393556) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3547567)) (node (node (lf 10773348927599102173188) (lf 125356405981236) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 5302231115) (lf 1022418282294476848) (lf 5302231115) (lf 5302231115)) (node (lf 8389501029) (lf 855771894291628058) (lf 8389501029) (lf 8389501029)) (lf 3506553))))) (node (node (node (node (node (lf 90119) (lf 3416479) (lf 90119) (lf 90119)) (node (lf 8412526037914533249156) (lf 12080578612) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13758980235) (lf 1022425978875985968) (lf 13758980235) (lf 13758980235)) (node (lf 1941733) (lf 1044923081459761178) (lf 1941733) (lf 1941733))) (node (node (lf 1812045835) (lf 1089614) (lf 1812045835) (lf 1812045835)) (node (lf 34637770711055) (lf 1144026463994495052) (lf 34637770711055) (lf 34637770711055)) (node (lf 16443449541) (lf 999880490532110348) (lf 16443449541) (lf 16443449541)) (node (lf 66527500640313) (lf 8560181050895361425440) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 945853788350218387) (lf 1135019264605519900) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 93696104730989123407855638) (lf 139653412798566) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1126020867820241098) (lf 7010483402019495477262) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3326229) (lf 972885277557686332) (lf 3326229) (lf 3326229))) (node (node (lf 10478020867438799962124) (lf 8264952088618760306734) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 104465954111648) (lf 124804636573718) (lf 104465954111648) (lf 104465954111648)) (node (lf 134705812644005) (lf 7010591491709087449108) (lf 134705812644005) (lf 134705812644005)) (lf 3293509))) (node (node (node (lf 1335435) (lf 102258473926663) (lf 1335435) (lf 1335435)) (node (lf 3288670247) (lf 639030) (lf 3288670247) (lf 3288670247)) (node (lf 130306960629901) (lf 124807857881148) (lf 130306960629901) (lf 130306960629901)) (node (lf 958515) (lf 118753161871386) (lf 958515) (lf 958515))) (node (node (lf 918813498284261508) (lf 1026943869269082208) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781505959783715618958) (lf 1035947767908483150) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12618104419557713788998) (lf 792710504258076684) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1711436586065690684) (lf 999903581887250468) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 87421443301523) (lf 14630469660) (lf 87421443301523) (lf 87421443301523)) (node (lf 94905178124558541550665770) (lf 1022421578413490188) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 140202699612375) (lf 936826793187835918) (lf 140202699612375) (lf 140202699612375)) (node (lf 3211553) (lf 999913479773749318) (lf 3211553) (lf 3211553))) (node (node (lf 88521357582479) (lf 9297996778346138517550) (lf 88521357582479) (lf 88521357582479)) (node (lf 13758963909) (lf 124807723647002) (lf 13758963909) (lf 13758963909)) (node (lf 9076870068535266394310) (lf 990910675210141716) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3473751))) (node (node (node (lf 188423) (lf 10604290078) (lf 188423) (lf 188423)) (node (lf 12416589993) (lf 918836583800078394) (lf 12416589993) (lf 12416589993)) (node (lf 101553310987325458780586000) (lf 1022425980218163268) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056419) (lf 1044949469739221018) (lf 2056419) (lf 2056419))) (node (node (lf 1187857) (lf 16912539772) (lf 1187857) (lf 1187857)) (node (lf 12148170915) (lf 8486529212276024311894) (lf 12148170915) (lf 12148170915)) (node (lf 135804116066455) (lf 7969876222341210996748) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089185) (lf 999903582021468198) (lf 2089185) (lf 2089185))) (node (node (lf 5972893717) (lf 1144052852273938460) (lf 5972893717) (lf 5972893717)) (node (lf 1423205656064065564) (lf 1022418280012775438) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 123710025212065) (lf 7010438369321756573716) (lf 123710025212065) (lf 123710025212065)) (lf 3244337)) (node (node (lf 1318945) (lf 138550143057966) (lf 1318945) (lf 1318945)) (node (lf 1035937878814244998) (lf 1022431475360464928) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1049465172316979368) (lf 999887088273063958) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3408225))) (node (node (node (lf 1253511) (lf 138546787041285) (lf 1253511) (lf 1253511)) (node (lf 11879669901) (lf 9298167921729048674362) (lf 11879669901) (lf 11879669901)) (node (lf 6107586627) (lf 124809469689944) (lf 6107586627) (lf 6107586627)) (node (lf 2007269) (lf 7969822190140798730272) (lf 2007269) (lf 2007269))) (node (node (lf 11879456909) (lf 1144013269854748700) (lf 11879456909) (lf 11879456909)) (node (lf 99517816152213) (lf 139652607492186) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564384969) (lf 7674521152677973508110) (lf 14564384969) (lf 14564384969)) (node (lf 3326217) (lf 122060556075056) (lf 3326217) (lf 3326217))) (node (node (lf 50031738724379) (lf 8265105202209998159902) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325167) (lf 1022418280415428628) (lf 17114325167) (lf 17114325167)) (node (lf 15101206689) (lf 7010483405318030360596) (lf 15101206689) (lf 15101206689)) (lf 3359035)) (node (node (lf 2617548835) (lf 9371864822732938641460) (lf 2617548835) (lf 2617548835)) (node (lf 14027399367) (lf 1022413883576811558) (lf 14027399367) (lf 14027399367)) (node (lf 1941707) (lf 990896381692985366) (lf 1941707) (lf 1941707)) (lf 3285391)))) (node (node (node (node (lf 286731) (lf 3539325) (lf 286731) (lf 286731)) (node (lf 88858040197222780681601030) (lf 9372080995515052818484) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388872717) (lf 124809469362224) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735143) (lf 96761050169370) (lf 8523735143) (lf 8523735143))) (node (node (lf 13624254603) (lf 981902375571374166) (lf 13624254603) (lf 13624254603)) (node (lf 97318524510351) (lf 9371927886321861476428) (lf 97318524510351) (lf 97318524510351)) (node (lf 14832672917) (lf 76969840689164) (lf 14832672917) (lf 14832672917)) (node (lf 1024123) (lf 990910676015448096) (lf 1024123) (lf 1024123))) (node (node (lf 10182728842672787832836) (lf 126450682937372) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 31339772813337) (lf 17046683768) (lf 31339772813337) (lf 31339772813337)) (node (lf 14832853197) (lf 7674584203072756809742) (lf 14832853197) (lf 14832853197)) (node (lf 3277079) (lf 122060286918716) (lf 3277079) (lf 3277079))) (node (node (lf 18144022454287) (lf 837765192095285294) (lf 18144022454287) (lf 18144022454287)) (node (lf 13624729795) (lf 1022431474689376278) (lf 13624729795) (lf 13624729795)) (node (lf 9003074083391570215076) (lf 936830091722719252) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3227975))) (node (node (node (lf 1597603) (lf 123151744991239) (lf 1597603) (lf 1597603)) (node (lf 3825541157) (lf 1144037459110920246) (lf 3825541157) (lf 3825541157)) (node (lf 8707854109071898132620) (lf 15235514428) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 811091) (lf 882809985133166618) (lf 811091) (lf 811091))) (node (node (lf 43433863553039) (lf 15301910628) (lf 43433863553039) (lf 43433863553039)) (node (lf 1369121227842846736) (lf 1035951066443415630) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 122610110882003) (lf 828739301277106188) (lf 122610110882003) (lf 122610110882003)) (node (lf 1139548161054703836) (lf 999895885439959078) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 711652314142883974) (lf 1035951066443415580) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 94905178124557991190806554) (lf 1022435872064864268) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1144037465621479638) (lf 7231979438893234110478) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3178789) (lf 122060556402776) (lf 3178789) (lf 3178789))) (node (node (lf 122606352326799) (lf 95665565319214) (lf 122606352326799) (lf 122606352326799)) (node (lf 8412634141899923931268) (lf 15235514394) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908841) (lf 82467398828054) (lf 1908841) (lf 1908841)) (lf 3227993))) (node (node (node (lf 1237127) (lf 95666571952174) (lf 1237127) (lf 1237127)) (node (lf 3959808043) (lf 963872580610670650) (lf 3959808043) (lf 3959808043)) (node (lf 123709085556937) (lf 124809469526084) (lf 123709085556937) (lf 123709085556937)) (node (lf 1728691) (lf 127558113624090) (lf 1728691) (lf 1728691))) (node (node (lf 5435957263) (lf 1008893184392282140) (lf 5435957263) (lf 5435957263)) (node (lf 837768498751226002) (lf 138552827412566) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9076770979996205891734) (lf 6124985643284297842702) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195139) (lf 8560118009296671146032) (lf 3195139) (lf 3195139))) (node (node (lf 10268893333) (lf 98966650126366) (lf 10268893333) (lf 10268893333)) (node (lf 69823216705591) (lf 1022425976594284558) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101321425) (lf 792714901499101204) (lf 15101321425) (lf 15101321425)) (lf 3424565)) (node (node (lf 53328528793625) (lf 9372080992216517935150) (lf 53328528793625) (lf 53328528793625)) (node (lf 1646665) (lf 138003608764448) (lf 1646665) (lf 1646665)) (node (lf 909421) (lf 792716001816215574) (lf 909421) (lf 909421)) (lf 3424613))) (node (node (node (lf 1253509) (lf 12483338298) (lf 1253509) (lf 1253509)) (node (lf 15906152589) (lf 9371972912422530613306) (lf 15906152589) (lf 15906152589)) (node (lf 1728707) (lf 127558584352872) (lf 1728707) (lf 1728707)) (node (lf 8121147495) (lf 972865486348320800) (lf 8121147495) (lf 8121147495))) (node (node (lf 14027202705) (lf 442396) (lf 14027202705) (lf 14027202705)) (node (lf 828761849185206420) (lf 126458870415456) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1008925627905540248) (lf 720654007852548110) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3260685) (lf 120958627577912) (lf 3260685) (lf 3260685))) (node (node (lf 85232590831888008332066826) (lf 8265123216608507674654) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140200551866527) (lf 1022425976996937748) (lf 140200551866527) (lf 140200551866527)) (node (lf 1876195) (lf 990879888884105236) (lf 1876195) (lf 1876195)) (lf 3506491)) (node (node (lf 12013854883) (lf 9371909858729212428340) (lf 12013854883) (lf 12013854883)) (node (lf 14564270277) (lf 1022424878693253158) (lf 14564270277) (lf 14564270277)) (node (lf 1958059) (lf 999913476552523798) (lf 1958059) (lf 1958059)) (lf 3424627)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005338443943) (lf 981886979388424246) (lf 127005338443943) (lf 127005338443943)) (node (lf 12249124496039062568972) (lf 1022424879901212728) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523735087) (lf 122057602236442) (lf 8523735087) (lf 8523735087))) (node (node (lf 1155085) (lf 14362386518) (lf 1155085) (lf 1155085)) (node (lf 131403519221903) (lf 126457528238156) (lf 131403519221903) (lf 131403519221903)) (node (lf 990910679371776148) (lf 122055186137100) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 2072827) (lf 792723698397610020) (lf 2072827) (lf 2072827))) (node (node (lf 12147957909) (lf 139646433083420) (lf 12147957909) (lf 12147957909)) (node (lf 66524279119897) (lf 1022399588180606988) (lf 66524279119897) (lf 66524279119897)) (node (lf 16980353229) (lf 7969741115451901263886) (lf 16980353229) (lf 16980353229)) (node (lf 3375389) (lf 990906279982137406) (lf 3375389) (lf 3375389))) (node (node (lf 34636831121423) (lf 1026916379263418414) (lf 34636831121423) (lf 34636831121423)) (node (lf 11953832472922519257092) (lf 1044959918186889238) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108203214782563847118798886) (lf 1044916484390223892) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457357))) (node (node (node (lf 303109) (lf 229381) (lf 303109) (lf 303109)) (node (lf 7046897705) (lf 15435874358) (lf 7046897705) (lf 7046897705)) (node (lf 12322920481182758551622) (lf 127558583386172) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2023669) (lf 122058541875226) (lf 2023669) (lf 2023669))) (node (node (lf 81605370723237347941498886) (lf 125352379449351) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11879702673) (lf 1135033558256894030) (lf 11879702673) (lf 11879702673)) (node (lf 135804250415303) (lf 882782497342455820) (lf 135804250415303) (lf 135804250415303)) (node (lf 1720444884832141374) (lf 990893084231794726) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 963857191810515078) (lf 1144037459110920220) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 137451504287914) (lf 1044959917515800588) (lf 137451504287914) (lf 137451504287914)) (node (lf 1144037465621446814) (lf 999903580410855438) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3162407)) (node (node (lf 122608365592727) (lf 981880384332185646) (lf 122608365592727) (lf 122608365592727)) (node (lf 98530627489893313900199942) (lf 1022407286104293408) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500754985) (lf 120956345597974) (lf 66527500754985) (lf 66527500754985)) (lf 3359067))) (node (node (node (lf 204817) (lf 98959670804485) (lf 204817) (lf 204817)) (node (lf 1400995) (lf 1144016568389845050) (lf 1400995) (lf 1400995)) (node (lf 114912656949392) (lf 124809335324742) (lf 114912656949392) (lf 114912656949392)) (node (lf 8121131109) (lf 7969732118148251156512) (lf 8121131109) (lf 8121131109))) (node (node (lf 3288604689) (lf 1144009971319816220) (lf 3288604689) (lf 3288604689)) (node (lf 33538930286613) (lf 123159932829786) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526963769431) (lf 7674512145478718750734) (lf 66526963769431) (lf 66526963769431)) (node (lf 3416479) (lf 936845484885508144) (lf 3416479) (lf 3416479))) (node (node (lf 10805780629) (lf 8264979101420431556638) (lf 10805780629) (lf 10805780629)) (node (lf 34638307647519) (lf 124809469083662) (lf 34638307647519) (lf 34638307647519)) (node (lf 15101305049) (lf 936830091722440724) (lf 15101305049) (lf 15101305049)) (lf 3473719)) (node (node (lf 87046200935750735069642768) (lf 12080037940) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 7047028807) (lf 124805576097828) (lf 7047028807) (lf 7047028807)) (node (lf 909387) (lf 990893083158052886) (lf 909387) (lf 909387)) (lf 3457383))) (node (node (node (lf 1384593) (lf 1008918475643289676) (lf 1384593) (lf 1384593)) (node (lf 129754184630412) (lf 139650460008506) (lf 129754184630412) (lf 129754184630412)) (node (lf 14430134419) (lf 999877191997177868) (lf 14430134419) (lf 14430134419)) (node (lf 8523800663) (lf 7969849211738563002400) (lf 8523800663) (lf 8523800663))) (node (node (lf 1812127763) (lf 1008908577555300380) (lf 1812127763) (lf 1812127763)) (node (lf 1098977826827436180) (lf 126459138850916) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1558312547387064346) (lf 855761998686928910) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3260687) (lf 999903583229427768) (lf 3260687) (lf 3260687))) (node (node (lf 15944730714125) (lf 125354929586206) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564857) (lf 124809334915092) (lf 1564857) (lf 1564857)) (node (lf 1876069) (lf 7010501419716539875348) (lf 1876069) (lf 1876069)) (lf 3277117)) (node (node (lf 10773132748219717271556) (lf 9298167918430513791028) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 15638143177) (lf 124809335062566) (lf 15638143177) (lf 15638143177)) (node (lf 1663147) (lf 792721498568917018) (lf 1663147) (lf 1663147)) (lf 3408249)))) (node (node (node (node (lf 1597573) (lf 95666437472284) (lf 1597573) (lf 1597573)) (node (lf 1035923583082487942) (lf 1135009369000722486) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 114912724033677) (lf 124809335210040) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718383) (lf 120958627545114) (lf 17114718383) (lf 17114718383))) (node (node (lf 9887797112474236461060) (lf 1008926172224684122) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 7010555477762724118670) (lf 1026938369496236110) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1098999269854576788) (lf 7674566187574735667212) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2072701) (lf 8560118002699601379364) (lf 2072701) (lf 2072701))) (node (node (lf 84022336846697872777953286) (lf 117655797940252) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12416622761) (lf 1022408384273760268) (lf 12416622761) (lf 12416622761)) (node (lf 123710025195679) (lf 999895883829346318) (lf 123710025195679) (lf 123710025195679)) (node (lf 3440927) (lf 122060556189758) (lf 3440927) (lf 3440927))) (node (node (lf 34636696838159) (lf 837765193437495342) (lf 34636696838159) (lf 34636696838159)) (node (lf 13490495683) (lf 124806381305882) (lf 13490495683) (lf 13490495683)) (node (lf 135805324288167) (lf 7969876226739257507860) (lf 135805324288167) (lf 135805324288167)) (lf 3211601))) (node (node (node (lf 1351813) (lf 8053293063) (lf 1351813) (lf 1351813)) (node (lf 15637749927) (lf 16912449590) (lf 15637749927) (lf 15637749927)) (node (lf 44535523156041) (lf 124809335259198) (lf 44535523156041) (lf 44535523156041)) (node (lf 2056439) (lf 120959567183898) (lf 2056439) (lf 2056439))) (node (node (lf 711647915559436422) (lf 126451891093511) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 3691421747) (lf 138546787582030) (lf 3691421747) (lf 3691421747)) (node (lf 122609976631447) (lf 122055186415628) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114587327) (lf 972868784883204134) (lf 17114587327) (lf 17114587327))) (node (node (lf 3825410071) (lf 983068) (lf 3825410071) (lf 3825410071)) (node (lf 68723570860061) (lf 1022405085873045518) (lf 68723570860061) (lf 68723570860061)) (node (lf 193520556769312) (lf 999913476015652878) (lf 193520556769312) (lf 193520556769312)) (lf 3309863)) (node (node (lf 999903581619609750) (lf 9371972905825460846638) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 118210990497987) (lf 124805307662368) (lf 118210990497987) (lf 118210990497987)) (node (lf 13282196222757233557544) (lf 7010483406417541988374) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3490139))) (node (node (node (lf 598041) (lf 102258474139653) (lf 598041) (lf 598041)) (node (lf 12550791339) (lf 9371909862027747311674) (lf 12550791339) (lf 12550791339)) (node (lf 1728595) (lf 124809335406672) (lf 1728595) (lf 1728595)) (node (lf 7852564533) (lf 792721499374354464) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805715087) (lf 1026919677798285340) (lf 10805715087) (lf 10805715087)) (node (lf 93091568025198314593337364) (lf 1026940569861783642) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12691900403601495359512) (lf 675618011176157198) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3211529) (lf 1044931877553012784) (lf 3211529) (lf 3211529))) (node (node (lf 14563942553) (lf 963857187447881758) (lf 14563942553) (lf 14563942553)) (node (lf 12819325103) (lf 1022405086275698708) (lf 12819325103) (lf 12819325103)) (node (lf 15101304993) (lf 6051252713483388846100) (lf 15101304993) (lf 15101304993)) (lf 3227961)) (node (node (lf 10805829785) (lf 102266661453876) (lf 10805829785) (lf 10805829785)) (node (lf 5973352521) (lf 936838889090973732) (lf 5973352521) (lf 5973352521)) (node (lf 614443) (lf 120956345876502) (lf 614443) (lf 614443)) (lf 3309929))) (node (node (node (lf 1646761) (lf 117656670355534) (lf 1646761) (lf 1646761)) (node (lf 34637904994343) (lf 1008918473160114252) (lf 34637904994343) (lf 34637904994343)) (node (lf 14832787653) (lf 666609714691473420) (lf 14832787653) (lf 14832787653)) (node (lf 7986667575) (lf 7969876233336327274528) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013707411) (lf 1026932871938015260) (lf 12013707411) (lf 12013707411)) (node (lf 34638441930775) (lf 138553766936676) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610379350219) (lf 122055320354830) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195157) (lf 936853181466918972) (lf 3195157) (lf 3195157))) (node (node (lf 33537319477269) (lf 10604183582) (lf 33537319477269) (lf 33537319477269)) (node (lf 12416589985) (lf 1022405086409916438) (lf 12416589985) (lf 12416589985)) (node (lf 107598678076773038304280612) (lf 7010510426915794632724) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3178821)) (node (node (lf 12148056227) (lf 1026919679140855860) (lf 12148056227) (lf 12148056227)) (node (lf 6107537483) (lf 124806381404208) (lf 6107537483) (lf 6107537483)) (node (lf 7315693645) (lf 936836688792256538) (lf 7315693645) (lf 7315693645)) (lf 3187075))))) (node (node (node (node (node (lf 155655) (lf 3441021) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 138550545711156) (lf 1368103) (lf 1368103)) (node (lf 14698504387) (lf 1022431476434206768) (lf 14698504387) (lf 14698504387)) (node (lf 16980484301) (lf 855775192826560538) (lf 16980484301) (lf 16980484301))) (node (node (lf 1812062219) (lf 638983) (lf 1812062219) (lf 1812062219)) (node (lf 91277957943850287122169894) (lf 117661435084876) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14564237461) (lf 7010438364923710062604) (lf 14564237461) (lf 14564237461)) (node (lf 13872496543863466164312) (lf 7969930276531855818784) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1220629) (lf 1144026463994478620) (lf 1220629) (lf 1220629)) (node (lf 93696104730988573316399126) (lf 1144040757646000230) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1126021967331868874) (lf 7674566188674247294990) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3162391) (lf 120960238354492) (lf 3162391) (lf 3162391))) (node (node (lf 10478020865789331144716) (lf 8412526041208705155118) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4765294659) (lf 1022421579084578838) (lf 4765294659) (lf 4765294659)) (node (lf 128108474179749) (lf 7674674278363839266836) (lf 128108474179749) (lf 128108474179749)) (lf 3342661))) (node (node (node (lf 1597579) (lf 9060335644) (lf 1597579) (lf 1597579)) (node (lf 3825541159) (lf 14362001462) (lf 3825541159) (lf 3825541159)) (node (lf 8707854109071898132676) (lf 114355853721660) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974947) (lf 14764441626) (lf 974947) (lf 974947))) (node (node (lf 1171471) (lf 15033475168) (lf 1171471) (lf 1171471)) (node (lf 8781505959233624260750) (lf 14630469710) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12618104419557713788950) (lf 7010555458514021908492) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 14020088513050675347516) (lf 7674728330355460833316) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 118207768879251) (lf 119854821228572) (lf 118207768879251) (lf 118207768879251)) (node (lf 94905178124558541550665754) (lf 1022424876948422668) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610245099679) (lf 972855590743670798) (lf 122610245099679) (lf 122610245099679)) (node (lf 3244321) (lf 990910679236673616) (lf 3244321) (lf 3244321))) (node (node (lf 105014166282391) (lf 9371783754641110941742) (lf 105014166282391) (lf 105014166282391)) (node (lf 125907840344261) (lf 124807857881114) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266394278) (lf 999917874464882708) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490135))) (node (node (node (lf 319495) (lf 10603446279) (lf 319495) (lf 319495)) (node (lf 15637815465) (lf 8043699252721969889338) (lf 15637815465) (lf 15637815465)) (node (lf 12396576851988690042896) (lf 1022431477776384068) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056371) (lf 120960775290906) (lf 2056371) (lf 2056371))) (node (node (lf 1140973581) (lf 17046741118) (lf 1140973581) (lf 1140973581)) (node (lf 12148170899) (lf 125358687682646) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571270) (lf 8560172032700990390284) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072801) (lf 999907980068044838) (lf 2072801) (lf 2072801))) (node (node (lf 3825475609) (lf 95668115193886) (lf 3825475609) (lf 3825475609)) (node (lf 1564735) (lf 124804099702798) (lf 1564735) (lf 1564735)) (node (lf 123710025179345) (lf 7674521155976508391444) (lf 123710025179345) (lf 123710025179345)) (lf 3260721)) (node (node (lf 18144022470681) (lf 139649654702126) (lf 18144022470681) (lf 18144022470681)) (node (lf 8486466154191170060422) (lf 1022435873407041568) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1049465172316979368) (lf 747680005542428694) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3490145))) (node (node (node (lf 1384583) (lf 139647037456438) (lf 1384583) (lf 1384583)) (node (lf 11476967565) (lf 9371954898024021098554) (lf 11476967565) (lf 11476967565)) (node (lf 6107586579) (lf 1044959922616074328) (lf 6107586579) (lf 6107586579)) (node (lf 16443547829) (lf 999900283083882528) (lf 16443547829) (lf 16443547829))) (node (node (lf 14026940557) (lf 102258474139676) (lf 14026940557) (lf 14026940557)) (node (lf 101716973625493) (lf 1135026961187274842) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564384921) (lf 7969669057857863204878) (lf 14564384921) (lf 14564384921)) (node (lf 3178765) (lf 855785088431390776) (lf 3178765) (lf 3178765))) (node (node (lf 50031738740763) (lf 8412679154799943008286) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325151) (lf 124804502355988) (lf 17114325151) (lf 17114325151)) (node (lf 8302034753247350751392) (lf 7231844334202947633172) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3391803)) (node (node (lf 11208532131) (lf 12080234548) (lf 11208532131) (lf 11208532131)) (node (lf 14564270279) (lf 1022418281623388198) (lf 14564270279) (lf 14564270279)) (node (lf 1941675) (lf 999903580947726358) (lf 1941675) (lf 1941675)) (lf 3482023)))) (node (node (node (node (lf 548875) (lf 3359103) (lf 548875) (lf 548875)) (node (lf 88859811084653856798556166) (lf 918836583665713206) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12249124497688531386436) (lf 1044959919931719728) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7449927759) (lf 855780690384781338) (lf 7449927759) (lf 7449927759))) (node (node (lf 11476787339) (lf 1008923973201428566) (lf 11476787339) (lf 11476787339)) (node (lf 105015240155303) (lf 123158993305676) (lf 105015240155303) (lf 105015240155303)) (node (lf 16443482261) (lf 855760899175301132) (lf 16443482261) (lf 16443482261)) (node (lf 1040507) (lf 8560262115688654241824) (lf 1040507) (lf 1040507))) (node (node (lf 10182836929063844724740) (lf 639004) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 66524279136309) (lf 139654889193596) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980353243) (lf 747675607495917582) (lf 16980353243) (lf 16980353243)) (node (lf 3293463) (lf 14899970108) (lf 3293463) (lf 3293463))) (node (node (lf 34636831121435) (lf 95662746550318) (lf 34636831121435) (lf 34636831121435)) (node (lf 14161600707) (lf 1022435872735952918) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 972858889278554132) (lf 1892455) (lf 1892455)) (lf 3260743))) (node (node (node (lf 7158066364012550996100) (lf 125353386082332) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046766629) (lf 1035953265466703926) (lf 7046766629) (lf 7046766629)) (node (lf 8707854107422429315212) (lf 16846127164) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811059) (lf 936853181466918938) (lf 811059) (lf 811059))) (node (node (lf 43433863667727) (lf 15301927012) (lf 43433863667727) (lf 43433863667727)) (node (lf 167129056083984) (lf 15033172046) (lf 167129056083984) (lf 167129056083984)) (node (lf 122610110881991) (lf 7010591487311040937996) (lf 122610110881991) (lf 122610110881991)) (node (lf 2089087) (lf 8560081975002093977638) (lf 2089087) (lf 2089087))) (node (node (lf 7895918115861830975622) (lf 15033171996) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1126004372998078634) (lf 124809334849548) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1008928926708973726) (lf 7674701296663068655630) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3195173)) (node (node (lf 122608365609119) (lf 1144009971320078382) (lf 122608365609119) (lf 122608365609119)) (node (lf 1630279) (lf 15235530778) (lf 1630279) (lf 1630279)) (node (lf 66527500755045) (lf 855766396733440022) (lf 66527500755045) (lf 66527500755045)) (lf 3277145))) (node (node (node (lf 1368199) (lf 11678031918) (lf 1368199) (lf 1368199)) (node (lf 3959775267) (lf 1008908577555464250) (lf 3959775267) (lf 3959775267)) (node (lf 123709085556881) (lf 1044959921273897028) (lf 123709085556881) (lf 123709085556881)) (node (lf 9224480056518695862450) (lf 6789140497428692369440) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214731789) (lf 10603446300) (lf 2214731789) (lf 2214731789)) (node (lf 1482805) (lf 139652339056726) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061472918) (lf 6789068429939049660430) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3260675) (lf 855780690384879664) (lf 3260675) (lf 3260675))) (node (node (lf 10805780631) (lf 1008893184392478750) (lf 10805780631) (lf 10805780631)) (node (lf 34638576082975) (lf 1022431474152505358) (lf 34638576082975) (lf 34638576082975)) (node (lf 123710025113761) (lf 828743699054936084) (lf 123710025113761) (lf 123710025113761)) (lf 3522869)) (node (node (lf 53328528793617) (lf 837768490630168628) (lf 53328528793617) (lf 53328528793617)) (node (lf 4899528773) (lf 1044959918857977888) (lf 4899528773) (lf 4899528773)) (node (lf 893003) (lf 828744798835245078) (lf 893003) (lf 893003)) (lf 3457381))) (node (node (node (lf 1384581) (lf 12483354682) (lf 1384581) (lf 1384581)) (node (lf 96768433094796) (lf 126456320278586) (lf 96768433094796) (lf 96768433094796)) (node (lf 1728659) (lf 6124958620587021942796) (lf 1728659) (lf 1728659)) (node (lf 8121147479) (lf 120957016965152) (lf 8121147479) (lf 8121147479))) (node (node (lf 1204243) (lf 139646432886812) (lf 1204243) (lf 1204243)) (node (lf 1098979476296319140) (lf 15033368672) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1794139) (lf 747675606019424270) (lf 1794139) (lf 1794139)) (node (lf 3162383) (lf 122058139205688) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236565) (lf 119857371365406) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200551768223) (lf 936830092997951508) (lf 140200551768223) (lf 140200551768223)) (node (lf 1892579) (lf 999887088138846228) (lf 1892579) (lf 1892579)) (lf 3522875)) (node (node (lf 12013887651) (lf 119858847760436) (lf 12013887651) (lf 12013887651)) (node (lf 15638012101) (lf 1022425978204897318) (lf 15638012101) (lf 15638012101)) (node (lf 1859787) (lf 8560226081394077073430) (lf 1859787) (lf 1859787)) (lf 3506547)))) (node (node (node (node (lf 1138821) (lf 3473791) (lf 1138821) (lf 1138821)) (node (lf 783718705347707014) (lf 1008908577555300406) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 114912724082829) (lf 1022425979412856888) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449731119) (lf 101159096746010) (lf 7449731119) (lf 7449731119))) (node (node (lf 42333143965709) (lf 14362402902) (lf 42333143965709) (lf 42333143965709)) (node (lf 105015105872015) (lf 13691191372) (lf 105015105872015) (lf 105015105872015)) (node (lf 1098999269854691476) (lf 6493974566855176880140) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 2089211) (lf 8560081973902582349860) (lf 2089211) (lf 2089211))) (node (node (lf 810731505810817156) (lf 1008923970718318620) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11511025036863824265240) (lf 124803965206540) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1135030266232520908) (lf 999890386271125518) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3490077) (lf 999913479236878398) (lf 3490077) (lf 3490077))) (node (node (lf 17044242358287) (lf 11677384750) (lf 17044242358287) (lf 17044242358287)) (node (lf 97926681079912863791333380) (lf 124805307432986) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563297027211302) (lf 7674701299961603538964) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3359055))) (node (node (node (lf 565253) (lf 1089564) (lf 565253) (lf 565253)) (node (lf 11342766245) (lf 126451891093558) (lf 11342766245) (lf 11342766245)) (node (lf 12322920481182758551566) (lf 1022424880303865918) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2007267) (lf 1044939574134423578) (lf 2007267) (lf 2007267))) (node (node (lf 81605370723245044590043142) (lf 15435874309) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 1450153) (lf 983118) (lf 1450153) (lf 1450153)) (node (lf 119311441649815) (lf 936825693676208140) (lf 119311441649815) (lf 119311441649815)) (node (lf 1720444884832075838) (lf 8560118003799113007142) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1253401) (lf 15301640220) (lf 1253401) (lf 1253401)) (node (lf 1126004372998078634) (lf 1022398488803180558) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1843297) (lf 999906878945787918) (lf 1843297) (lf 1843297)) (lf 3211559)) (node (node (lf 122608365592719) (lf 9371927869829187059758) (lf 122608365592719) (lf 122608365592719)) (node (lf 98531217785703672605851654) (lf 1022408385615937568) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500738633) (lf 122055857225750) (lf 66527500738633) (lf 66527500738633)) (lf 3391835))) (node (node (node (lf 335889) (lf 12080685108) (lf 335889) (lf 335889)) (node (lf 1532075) (lf 8265105217603160948794) (lf 1532075) (lf 1532075)) (node (lf 123159329734800) (lf 124809469542470) (lf 123159329734800) (lf 123159329734800)) (node (lf 8121131061) (lf 6789149504627947126816) (lf 8121131061) (lf 8121131061))) (node (node (lf 5436088337) (lf 98959670804508) (lf 5436088337) (lf 5436088337)) (node (lf 31339638464533) (lf 9298167939321234718810) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526963769417) (lf 7969660050658608447502) (lf 66526963769417) (lf 66526963769417)) (node (lf 3514795) (lf 972874282441343024) (lf 3514795) (lf 3514795))) (node (node (lf 12416393365) (lf 102265185058846) (lf 12416393365) (lf 12416393365)) (node (lf 69823216672815) (lf 1044959917650018318) (lf 69823216672815) (lf 69823216672815)) (node (lf 123709890961569) (lf 120956211380244) (lf 123709890961569) (lf 123709890961569)) (lf 3522871)) (node (node (lf 10625756950164884652056) (lf 98964100005940) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 5436416069) (lf 1022421580024102948) (lf 5436416069) (lf 5436416069)) (node (lf 909355) (lf 855766396733718550) (lf 909355) (lf 909355)) (lf 3506535))) (node (node (node (lf 1646737) (lf 1026932871938015237) (lf 1646737) (lf 1646737)) (node (lf 129753781928076) (lf 1144016568390189114) (lf 129753781928076) (lf 129753781928076)) (node (lf 14698569923) (lf 666609712409772044) (lf 14698569923) (lf 14698569923)) (node (lf 8523800631) (lf 999903581618815008) (lf 8523800631) (lf 8523800631))) (node (node (lf 3422740499) (lf 12482723868) (lf 3422740499) (lf 3422740499)) (node (lf 1098979476296204436) (lf 1035953266674679908) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1558312547386998810) (lf 936826793187557390) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3293455) (lf 999913478834225208) (lf 3293455) (lf 3293455))) (node (node (lf 33537051025429) (lf 9298185920734395400222) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819243169) (lf 124809469132820) (lf 12819243169) (lf 12819243169)) (node (lf 59930430971973) (lf 7231862348601457147924) (lf 59930430971973) (lf 59930430971973)) (lf 3309885)) (node (node (lf 10773348921001831055364) (lf 9371954894725486215220) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8560262142083443769540) (lf 124809469280294) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9224444023323630321834) (lf 828750296124751898) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3424633)))) (node (node (node (node (lf 1138823) (lf 95666571690012) (lf 1138823) (lf 1138823)) (node (lf 1035923583015338118) (lf 981896874993221686) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510062301325) (lf 1044959920468590648) (lf 121510062301325) (lf 121510062301325)) (node (lf 139654017630382) (lf 122058139172890) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 9731940491) (lf 14630821978) (lf 9731940491) (lf 9731940491)) (node (lf 8781505959783715651750) (lf 1035945568885194830) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1761367) (lf 990879888347234316) (lf 1761367) (lf 1761367)) (node (lf 1711436586065756268) (lf 855774093315112996) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 84023517438318590189256710) (lf 1008926169741606940) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101716906541208) (lf 1022413881831981068) (lf 101716906541208) (lf 101716906541208)) (node (lf 140202833862871) (lf 828740400788733966) (lf 140202833862871) (lf 140202833862871)) (node (lf 3490079) (lf 1044957172092174398) (lf 3490079) (lf 3490079))) (node (node (lf 10551816850933027127318) (lf 8264979110216524578862) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 13758931139) (lf 124806918242330) (lf 13758931139) (lf 13758931139)) (node (lf 128108608413863) (lf 990900779605344276) (lf 128108608413863) (lf 128108608413863)) (lf 3244369))) (node (node (node (lf 1613957) (lf 9060679708) (lf 1613957) (lf 1613957)) (node (lf 11879653541) (lf 17046683702) (lf 11879653541) (lf 11879653541)) (node (lf 53331750412365) (lf 122058542374974) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023651) (lf 972891874627551258) (lf 2023651) (lf 2023651))) (node (node (lf 783705509597364358) (lf 16912449541) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3959857203) (lf 119861129461846) (lf 3959857203) (lf 3959857203)) (node (lf 135804653068487) (lf 990896381021896716) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310388927) (lf 122056931246118) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 5972893719) (lf 16912449564) (lf 5972893719) (lf 5972893719)) (node (lf 68723570810909) (lf 1022407284896333838) (lf 68723570810909) (lf 68723570810909)) (node (lf 193520556703776) (lf 999917874062229518) (lf 193520556703776) (lf 193520556703776)) (lf 3457327)) (node (node (lf 999903581619609742) (lf 126455514972206) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 127008023060679) (lf 1022421579755667488) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608659657) (lf 7674566193072293806102) (lf 128108608659657) (lf 128108608659657)) (lf 3539291))) (node (node (node (lf 598057) (lf 9060335670) (lf 598057) (lf 598057)) (node (lf 11745452171) (lf 8265123232001670463546) (lf 11745452171) (lf 11745452171)) (node (lf 6107619411) (lf 124809469624400) (lf 6107619411) (lf 6107619411)) (node (lf 16980549861) (lf 7674638256163890004000) (lf 16980549861) (lf 16980549861))) (node (node (lf 11879456911) (lf 1035926877187244060) (lf 11879456911) (lf 11879456911)) (node (lf 93091568007182266614972436) (lf 126458467762266) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 103972048137830297584074776) (lf 5903633721598635327502) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3227913) (lf 999903582692556848) (lf 3227913) (lf 3227913))) (node (node (lf 14564139161) (lf 1026907583170592798) (lf 14564139161) (lf 14564139161)) (node (lf 12819325087) (lf 1022407285298987028) (lf 12819325087) (lf 12819325087)) (node (lf 15101272273) (lf 6493974571253223391252) (lf 15101272273) (lf 15101272273)) (lf 3277113)) (node (node (lf 10805829777) (lf 9371783757939645825076) (lf 10805829777) (lf 10805829777)) (node (lf 7047094345) (lf 1022431475628900388) (lf 7047094345) (lf 7047094345)) (node (lf 109412288176133264657432618) (lf 122055857504278) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3359083))) (node (node (node (lf 7379454317793767374980) (lf 117656804573262) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 26941189316623) (lf 1026932871938031692) (lf 26941189316623) (lf 26941189316623)) (node (lf 14832836805) (lf 7010429357724455305228) (lf 14832836805) (lf 14832836805)) (node (lf 17114783975) (lf 8560172043696106668064) (lf 17114783975) (lf 17114783975))) (node (node (lf 14161191059) (lf 1035940071326973980) (lf 14161191059) (lf 14161191059)) (node (lf 31339772698647) (lf 139653278580836) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956933029675210) (lf 6125039686479826386958) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227925) (lf 120959030247484) (lf 3227925) (lf 3227925))) (node (node (lf 33537319477261) (lf 138549069316126) (lf 33537319477261) (lf 33537319477261)) (node (lf 1515697) (lf 1022407285433204758) (lf 1515697) (lf 1515697)) (node (lf 107598678076771388835266596) (lf 792714902304587796) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3195205)) (node (node (lf 15369281699) (lf 9371972909123995729972) (lf 15369281699) (lf 15369281699)) (node (lf 6107553867) (lf 138000520937520) (lf 6107553867) (lf 6107553867)) (node (lf 8389501005) (lf 972865486348091418) (lf 8389501005) (lf 8389501005)) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p28825 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fc43ae5003848617227ffc7b10ec31f043b04fd988be129a7e0c4e31ffd1f8e2cf85c68db31b6435845df8fc6177a407c69b0c9a0b241658fd90a0d1ede34d85010c9a0cda36ac6d510051b66348880f10261b6436a88010f6e3f042e786a49f9b1a441fe85ff1f99400634d825d06ba0cca1b5c69b04ba0dac30e86c10c860cda7ffc46909953ff631d864d092d3fee40887b49fab1a4427b84f50baa3f5235bc68f0d6d3fe603b807b03c53fde30986b686631a6c1984ff59e721e5a3e3c6770d691a7e346880f10261b6436a88010f6e1a7a36bc6d70f8d1a7e27b84f50b9e188c34f4ff384163b127f8c6af0d913fbe236846f005d133e34d8fd08993133c32084c88d671854347867706ae1aca7f6c2470b8d165e2b585969fd708f411b858a9fd315bc2b982188fbf1b643ef85de8d4f1a9c7f3c5df100220443ef47bd8dae1ef27f2c5ff1fc71a3c7ef869f1fc3200436c87b5101e3db27efc3ff0c261a3c31086230d62115c2794fdd900a1eda7edc4091fb3101c0174401880a1004017445788ae1eda7ebc60904e11f4e3e988149fab18a43584fd38ae215cc0174fd188e2149c2834fcf8cea1ac23cac7e70f293e5e3058f969f9b204c36a87b7101e1b64400869f0c4613ca7e5c68f0d653f262b6865f0c02162a7e3c1ed043d3ede7db880e8fa71fe43e947e18fc2177a7e2c3b30b2d3f0e3ea87e70f493d6e7ad86b89f831a4427986230d453efe16083249f7b0934160832c9f771a3434f46b18d1e1ac23c9c4f308261ed440887929f731ed47dbc81110011cfe3f3873e9f6b030c060802300e604ba7d9c2170c36086a7d8c04f042e186c7c046e18fca1b827d7c38b07890bde01e823703ce0812176c2ed0c760bda7d6c14101e6042c0eb8fab8dfa1ffc3924fa988e214027d3c0cf03a53e9607f80fd0c9d3e8e161832e9f43190c32684c69f3f12b4258864e9d1f3e7c74783df1d0d3e7e1f083dd1d153e7601d815700fd3e6e33482f09f3315b42b883ac9d0b08e411b82709cff2f0c1e88bc49cf339e474283cf1cfd39e61ea83db1cf13e5e34d82570bed3e56027823b00fd3e4e11883169f23094c30584030bed3e3e25f84bb0c9d3e361f284589f1701441f4807e9f1315bc34b867f0c9d3e1e052860b04e13e161f985c88e5f1ffc3974f81846e3e027c1c37306fa3b3a7c0c04f03ce086a7bfc28f1efb013c11c821c8f131ff43c4444d889a01fa7bdc32d03461d9e3b388050e353dde36c88010d4d3dd634687650eda1b6436b88010f7a13d427b86230b9e1a9a7b1c34f015e068279bc32b0c6213e279ac68f0cee0d6435c4f338fda1fe43b44185830a2b7c49c8f3712f22c143478f35068e28d433b86b5101e1b64400835f1e6629ba7a7c8110ec93cd60c28adf1e6a2c127a2c68f058219dc1968f530d653cd679a89389e7320443e144578daa204a228c45100ee115a79ac68f1e721b644078f349e731a3c79d8a6f10023cce7998b031e8a3ce27a5c43f07f6104a7a2c68f10023ccc3308b029e73182434c850f0d593cce19e86a50d4617e42fd85ff0ca2196c7b1447788ee141a57ac43f0a7d061649c818502ca29bc79b89790e2b0d7c79d4185960a3cdc4bc89390d1e3ce45378185067a2c0c34a86610c121ab4580866b0e2a204c36a87b71e891c563478f32830b24e47a586d90e2a20043f987931eee26fc1b1818488231a3c3b3876d0daa1b5c40987bd0d62175427b41859eee26fc34782b104a63dec04a8185030e07140838f4f16061a54330860904e20e143568309160219ac57a868b09a614e426a8ac908d2145424c8a9507260ff42084af58cae1954500820315e93d3e7ba8f4e9ef73de458186a30d4a196c32c85f914022bd410182729ef3182413a4f778d1e0d4430a824d0d6e3d6e7a983289e732c147a586d910023ce47ad8b029e733cdc4bc835f1e723cfa7bac34d14693d2e4078f4a9ee70b0c17a45898ada1622198c331066618ec2f386ac9ee31c2c3f886f29edf1a6420185049edb1a3c30983ff0d6218a42794f6b8d2a181c20186ad0c7214127b4c16706593d1627b83fd1e893d9e7a087c29e6f3cdc5804f658236067a7adc68f1eb63d727b1ca0115ea2a547b0c2031ebf15b41d5858c9ebb1a6c12b83349eb70b0c500865b0d460cfc49c4f4f8d1e3d3a7acc68f02c23d3e7a786d910021a8c31086250d6a0c9c7a9c8131ea320143b34f4f8d1e1d9440783270c561ad27a3c2bf06493cde5828f51160a19ac34786b51e9e2c0c34a86611ea6143c7a38f3715bd3d5e21f853a9e8f204c36a87b70a1e145454a8f4715bd3d5633186951ea718243564f4f960a19ac3478f4f10021b6440786b51ea30d6451a4f4f8ca62c1434786a31e9e29bc19e89389e9f1a6c12b8335058624e419f8a009e9b1a3c3da87b70db21b5440088130d3e17343584f3b8d363cea7a5c68f1e693d260b3824d09ea18c41964f4787fa13da7a2c51515293ce634d863b1e722a5430385150d591f8640287e09e87194c2ff86a09e8320444074f3f8d360cc279ec6610d593ce634a8f391e77095c1994f398d222c141fe8f3510261b543db84f71e6e0d7c4bc4f3782c624e279aca350cee3cce358861315653cc636b88189e5f1414326833488f3141423bc47708f200ba2e1c50f09fd10d61fd83b3086917062e0807d0b85) (ReplayFast.packedGroup 6 0x142c27f46a78d1a093419e86a6a05b0ffc279501385720adc03f501182c60ff427b42af8dba1d24157500988e213fa7ded0630a793ed626a86869f5b09341964f87848e17227bdc0df01813dde0b188ec9ed30e2c1e34f598b5e1a1a7a4c2cb20213d1e02490328def032c37b409d806202723c9c6910f253d163498f7a9e6f0d3c7a44c8d80964182433c56b10cd20461fe8f36900b0d2c81647ff82de3eb223bc69908ed1ff601c8f868ff319e480947f7867a3d623f8c6931ed11fbe1a68f44886b183c21a428d8d360a323f4c17d19191f9e3498f468fcb0114820428f809e0a3a3eec68f1eed1f4634890088f9701347da47c986923ef23e3c68f0f8d0ca634983288af715a42bd410b8066042a2c9c56b0b2507de01a81f683f300d40fc41f5806a07d21cbc037072d0e5601b8394873300dc1cc40998062026204dc031013504860228120823f011408f4123808a048a08ec0450239043e019810e8163010c05840b5808602d2059c043016502de02180b6841f011c1074211808e0842106c04704190e6e01b839a83f700d40fd4213808e084a086c03302190ede02483b6877301241dc43b580920ed21ddc04907751ad634786b48f8320143e546e390221b8a3c7c8110fa11c6640887188d9f1f9436747838fca1e0a39dc7e50e751cc63f287308ddb1f9437647478fca1d1a37ac7e50de91e363f2878e8f031fc43c047398fe21ce2385c7f10e151bfe3f886fe8ef71fc43c647578ef61d5a3a7c77b0e9d1c863bd87208f4f1f243d3471f8f921c7a38bc7c90e2d177e3f385de8f0f1fe43fb474d8ff21d323bcc7790f0d1ece3bc87b28f431de43d047918ef21e423bfc7c10fb91dde3e087768e931f043a4473d8f821cf2399c7c10e651b363ff86cc8ee31ffc3bf47358ffe1dc2365c7fd0d951b963fe87348c671fbc31946e38fd218ca030c6e500c11b7637180608db71b7403046d38db6018200ac6d300291b3e36780148da31b4400a46cd8d9a00527adc3510c2a1a3c0b2824d1eb51dbe3b7877b10363f2a7fbc68f1fed0c963498324865b1a4c19643278d260c9a195c69306551a9634686a49e871a347a144f78d2213da279c69109e513d634884f489f31a4427c457d8ad215f22bfc5690afd0e36028838ca0bb012c82e503f809a40fa80bc04b202d3f1e0278fc69f6308dc7d84fb3809e3eca79ec6951e793fae2b68fea9f5f01447d74fd784ae3f5a832c6131f9d3f4634c8fd09f531a647d44fa38d363e8a7c2c2491f09085e02782168433013c10c421b809e086a10fc04f043d0f1e02883c6879701441e543c580a20f121e1c05107850f2602883c88d831a5c360421d809e0872281c6990a05140634c85008a0f1a6428344ff8d3213fa282c6990a09170e34c85c29ed714447b540a5807202921c8c5710721045e01d8116817f012c05f40c38096030a2d5c56f0b5504be026812e826301340984135809a04d2099c04d0265030602580c08177012c05d40bd809602f2096c04d0259162e2b6858a8b5315bc2d445a78ade169a2d2c56f0b49081601e8204875b00fc1d6432f8d360cba199c69b06650cd634d83348b1b15b42c646ad8d2a1ab2805c69920153fa60278fe89f3300fc7cc46cb8d960052819c0d92065418e0e588eca0670f4481950618176023c04885f6871f0f1c2b8838f0c9d417e2f8826304c2193c239c47308ea00ba798c5f10bde024c7e9479b9d563b2c17f8dcc8d731a3c30984370d723cc43cd438d871a0f1282ec0910179416e1fd843f086d41662348498a0af34d478b84331e25406e7008dc3032e34223b2c68d0ec916562b586110cf61652401d01b100516561058594a0ab19642fd86a18d1a1a82829c175172d1a8e34686a29e8f09347a34f7788be13d23ccc7e70f3137e66468c9902ea37e2646c16f02f632323b2cf770ec94146349824d06920c92827c73f0ed53cce7998632a08b088c5fc4337a08a0182146c28d05260cda04ec061208a02723dac7b510221f0c29d47cf8fce1f3a36fc7f10dbe0182819c4492066018281cc061207207d23e6c7cd0ff2201a826c15100fd0a3e1478218a0971ea4383c7fd0e0d1fae40287eb0c6541260ea887190e21c2a823c7ab0dfb1ffc37e50458dd21b72821c72703b51bde15680b10e921f0437b504181e2047a81fc15302591d4e3fc87528fdb1fe43f686328f5b1fc43d6503d8e461bbe3fe86ee9f871eb4438c7f10e4d219e33c84a51f86164a374c7ff0dd1214e43388710692214a81dc0eb00fd40e639786dca06f3d443a8503589c21b8603086e10f5d40ce36f87f10f3d12760af807e892b125431c849ca063072c29f502f85960b24200502d8d220b040b38f6909ea40ae3b7877b0f7d40a6349834d0f8d3ce629f8f390f69405633e90148f471fe43d145c388d6170a813c7c90f353cde34981651e6d40963bd876ea0470ac414f502185620a8a3eac7e70fa93efe349834d1f7d407e7a78800a03b1a4c0b384f6a03720143e24797900220443cb4fc58ad63f1280cc6730c1a1ac280bc0df0179405608d8306a0270ecc2c94fd58d3e3f52808c63b0592124c1cf802ea01f0fbc03f500d89c6124a805c40308d614342824f2f8d3611e419a8f2f05920b2c7ed500988be13ca389c7fd0e25401e39490058dc2018223cc69b0bea098413184788ebb)) (q (ReplayFast.packedGroup 6 0x4328c0c4c1078545fe37486f0a2fb157c22951578216455c08f40b5810602d28bdc07309d918be04480db0179189e313862f1ea73f2c7a98324a2f3022c07380a4a2ef08fc102517583ca07e4108857522e7163c2e3500f807e403a5b5c033006e2daa8b8c66f09aa12928b7c6691fde12628b6c0cb0192397a8b5c0870165340606b80cd1a013b861ee83d71dc145a60198037006a35da8b3c3dd18c116f63bf85bca2cb11cc2655163820a00ba7b4c3e31ed145860f281f4a2771adc7b3853ea1ef44ec287854321ee1b228afc07703c5457631d8334a2b7053c099515981ba03028abc6fd0e1144ee2a190f72275455630a8fca9a0b065c6825153887e2a1a8a8c6530d45453e3768700a29b0ff420a5149a00a45228a5c66b0d6945263d784dca28f17fc35251458c5217542795143857a0c12310c81910161adc35a85cd0c423eea8a0ca53087e292a89fc6690c9d18ae3df87bd204a2064315513d89ee1ef440c913709fd44ee0c48532a2730fd42e5513786b21f1a89ac2bd0fd944ce1ad86b48c570d4c35b86b50bae18ac196513186761f9a897c5d1065544b619e833b11c144ae1298274a253094c151512784a617da892c1670655448e10182f4a243278c21f89e6a0bf0b0c82f8fa2a23f115c27b511d8bfe446e7dd8fb79f6e1ad2733c1cb1ccd438619e816521c1446619e8940a22f176427951158bfe2a3a889c3551fe54446044802ea19b1874866510f86ba43d284fc65b213d443633b86711619442e3098f34a213053409651078406162a3e9c7d30b29441634185a6a20715ac33d87eca2030d2c53a469f82c61a7c35a50ff84c60cca87ec3ff07fa2a0a87dc16309ee0ffc52950f986960b040b3832d0bba40727b0c6651ec143de35e8f3aa1eb09747d150f3867e196c35150f1815e185c14450ef8316063c6f146e38dc62002803d00703a543b636f86f2a1d70b0480a50e9815e185c82d50e78ca641da872c5f504e9438e1ff80af0c2e10da870cf75064d437e0a98132a1bb0d541a589a0a167038c2155079a0f2281c19c8a72a0f30cfc19e89dc9fef08ec10e495180ea01e40f147a789ee0ffc55b44ff89fe1e9c4a885c38b86143c2f28f3c92a328a47fb87a712a223b40b18e4a9fef13fc3638a2b0d8628fc4a88515144623b41fe816309ee1eec3de8ffb0f3220643e18ff6a06719941f183ac8e33125c24a8665075913fe51e84ff1476194c3628a3f0cd61e9c38c846b2066288c51285ff0c2642ca38cc71914513dde1cf84928e3328f427f8a3b0ca61b1451f866b1eee254227fc7a7145641e438c846b09fd41e683c86c89fef3fdc5125079947a1c644a890791455436e039845aa193058419350798a1a288c476907914763d0c40586d7206210fc51247198d9225445158a29147a1e9c51d865311da1c641a390c907fe2892848d0910d811c660e5816320f21a8c400880b0e323fec36b819f09ea14f408c845d08be134c5138681099513fe27f8403144a1144511843f1e5543661bc86c0a1a7053c09650cd86ca1b027fbc6131fee10fc86c905aa16b080c302858ca0f30cf419f8a1913aa28c61b090c68f4f1e9c36390790f4e28ec28c8a270a3628fc512906510261b542a48a3d0ca642d451847a7a19a1e9c33086c88f4f433483c89510a4a1b0c5138a2b147613543288a3d0cca1e9a866ca2b20f225448668a3b21a623b286ac49705e2134c184868aa1a728fc33581cb144a184c35890d310314336866869d12a241e486a86c88fef0d4c3fb4a31a0ee3eec51185fb210628c286cc1950a7d435e161864ea1ab14945128a27145628ec32984d520c6288c83987a7946217ec3d350d38dae14fc21f90d1a016288a865c66b0d62184c512507992a228a486586c5147e28ec3358a250c260ffc35890791025432e8658532a19f17ec32c8fbaa197432c866c6c3147941e67ee9078a19728ec3298a290d7a254451283ff11da43260b184f70f7a202c351833f067a275450c90c784ae3e8a862c26104c63fba861c1fd04e140ce2019032a1830d7484550bf9e9a13cc2e785d521653dde7a68f771fa942f626a853ca1773d0427990b98baa1ac285bc7bd09e942d632886130cca28ec518866b0bf642ce35888130daa3eea858c4030c060eac8418547084d42be7db86a0a15b186c2d250ab87160f0a839c50d08d6420c83983ab07ea13b40ac849aa0c741dc21f906310153ef6350901f064d1e9e7dd880b0dae3ef2319c7a70c6542a630c867f0b56169411e85caa14f11a424950a5825a008c06150a3847a085a850cfdd09e5427e19f86a0a13b0e543bc80608f1f1e3c3f943a78c060e9c2c4509b8f7a18ca83ec60120f9426636a87f48d4f0fec353509782a204b284ac2490b89424e32a85af0d1142462f6833284b70a8c152825b0435423e25287a30f7142360ab8116a11709741975085a10a13da839c60320e542262b683ab0932421e7d281168e931b743a482aca10b3ee4350508388d614341d58492a103048483fc7070da541f632f8588856b144c1d5846909c6199424942b3856a0acc03f507b8a1a140a83ccf7709ed41de2ff8fbaa0eb180c33290738756162221ac43f086941c6329906f8bfe41847dc8fbaa0db0384060506b8f321eea834c0eb03c5419e25784eca0c71b5c29d506188be41061fe84f2a067) (ReplayFast.packedGroup 6 0x48e25c3c32313191d660a5831b0eb21d6c38387350682047417e82ff17d50d065c28b7b170e0c8c1a042a98eee15bc2b686090c6e17045e78bc117762f1c3429281007a08d41ec8037029619242b991f909324adc1678201022a044c18d87630f66137424f82a917720ac410c813125650aa62f882a904ea4aa495a52b78ada48c417b92b2a56b0b3c089831b1fa61d7c0448b3d0086032c80252b3976e2eec5be82ff14754ac62b7856d0b822eec5e792af8d0a28125afd2af16ce0b4c5af52af85aa0b5c5ea5281977a2eec325856d0c6e2ed417782d325014ab62ac91aa8eef1ddc955c56f0ada1702471c41f014923762b6856f11ba238a94dc22f04522f4294bc3df07b6311a81cc1e520714a3e947817d02e62d6a947cb6702de2e828c4c6ff0ee51dde1c087769263033c06b8b2a925724ac49848ff8dfa462247ec56d0ade2ef45e78b1916ba2f145e08181081a240c47f85af11f91dde30485f10eee0dfc13847778c1218dc35687770ab24a3c949c41f08a14a46019803716d14a3e2f8837f04e91dde1bf8776916f22dc591817b16cd22de0be92968eef24b417382cf04824a6c2b785730d8e086c2b7869d0eee2f3c5e18bb70b221b0c0c24777a52a15bc9499291008e1ddc5b68b7916c616441e89267116e2bb40e8926c8eef011c06b803302821ddc93383df02fa0abc5fe4777828200cc06b8c59251e0f443bb86dca553007c03180a4a54f499c5d9529b8c1217c494d837f254b09c4951c2e712594a86630853918cd4a465f48bf925222d8294fc04700862d0294ec6490c6e126294dc56f0ae20f1432483e70c6e0f8c24c5299811202fa742ce8504354a5e0bf8b12a52b4a54607822517f14a56119822917c94a3e9478c34a4af0f9c92b5293985231845b8929182fa499a947c17d06894a365e5928b98be14e4632528996e614e45b85287978205bc5d25285978a05bc5d44b5996da12845ac504b823e412c26d5267a4ce24f2941c5af14014a062bc89fca4630534918527f8dde02c2496c56d0ae64912495c56d0ade24b42d7892aa4fb30743428c62a4f716bc57552798046029293bc27f0ded237646f85af11b949d62bc8bc0a4e704ec08f52718f061c32937c049008a2e2a936c0d5055d49ae0528023022d49a631f86490ade15c41e284cca4cf15b42b789390b5e24da932c07f013e3f4a931c56f0ae6086a930cc5d0a72318a92fc5dd09f149762b685730486081292dc16524b3117c27a52578ade15c425783c6903f09fc3a4481d903a207c03f525588360fac1d6525385fe2df2928cbe316f20b5c60f524f87d6039c20e845aa49b204c7a88326a4972cbc0b88baca357039c8d5522d8dbe48b2924c2f7053d491e0738452a48b0904102524397762ed416b8b5c9727315c63284a1172549061ff84f6a47f0fcc91ec0ed08b1197e32f86aca20f199c88347e387d21f8a370c6e109b548ee18c8fff09b948e636e87611f2548de2f085e7054548d617b92338c0a1622918c0fb022d1f8e11e87e2a45f1e0c3d7522d8e4e0762915c23b043548a607d814d0261489e1428eaaa2e3117c8b8522585920984197522382aa045a910c5ab2146169290fc58d0486162290ec60b04ed42ce07590b2a437013402581c2a42b203c90a521990261b5483b52178806142c2815215a4260cba407c64d101d484e2fa826104c611da908c45f09f1478e8f187f2a41f15bc341913ea41b12642118496a27f11a489f50bf8cea117c85f520ba15e1ac2904c45f240d1fe62b587f889f7193427d8479065d481e7dd8fb92059481633784d51f76480e84c8686a40300a410b51ff8a4a1b028fec1510265203e2838409101d47ee34184c6a0871b7c82144cf899e17d419751f98a2a3cf27afc50f1e791e3e3328f5e8b271a1c3c78592a3ef3f2c2eb832490cf0ecc43351f58b5a41d28f9c66b0d6147c61388277057202927b0c60b1ec13d961ac8f64a3df190c177419f8e3e067a8f6c587093147ae101860504e11f063e087f4a3d3123417651e784f209d40fe8259005d479619e86a4a3c73d0435851e18cb60cec35051df8756126a883c605220d417e34d905e830b061457647d98b2a082c3ec8757060d45960148023024e45928eec2850419476e064818d03a5476609891d78206040432751d5819a026c375877b08660ed28e9c61b053d4746078810e886317842f5842a885310c42f28428884b109420c85f6a39f0b241308334a3470f3c1c3810d23460e528e6c7330f09472e2c8820e8b1718142c551c982a208ec18f51c78602164410851c58e0e1b9408e820d031209ec05d51c38062034c36951c18b320f1225ac59b096a0f1a8dfc0cf0062011407886db0dfa46f60bd810ca37703cc0b7810ca3730fd42e441f383e60e628dbc7910e2146d61c38394a36701cc05251b18c321b028d7c07909d946b6076845aa357107c22d51a981ce1162008c11d0022083283dc40320f5469e31a8641092d46963059126a3471de438251a182ba13b28cfc07d00ea11628cec3d50dbd198e2f285f504e1108633186ac882f105c21085f6a337051407884a102414666163831ea32f00ac1e1519581e204328c9c1e904094646172811685d7090c0148fa505d6463e2c28204a31b08dc10b518b8b0e172a8c4c10b230f002c04c51858b36171a8c1c0f302ea))) (q (q (ReplayFast.packedGroup 6 0x383408180ef17fa2ffc11782351d2a3b2c97882e2a5d7088401492eb1dba08a497152eb859e03ec6bf805f00b60884077802317fa2ffc97991d70cce4bac2e352f5817a3462979c2cf01f635fc706810101de18d417892f1a5964bbe1c08e5ca597054402d805702de042c37e872503a64b2c2618edaa5db017c02d80ef00464bae03b83e907e60fbc7698ed51da2043c3808783236a4ba6205840d25cf029465252e5820600a48eb82e3231d4b8e10d8eaaa5c3063470652df81a6103404d52dd8d0a4b6296dc08501354b661c08ecaa5af0f441da50498276062c824811ea5ab11ac28252d3881a3b64968c47f1da14b3e3b0870ea59b0a5c76752cb8312062c0998dcca593152476d52c783120644962c62f1a314b0e04480db01494b062358500a57f0fc42b084eca33b01248ce52bd8032008403f42e983d20b32171c2e905c6193a47fc6e911fd4aee022818b200d4ae61f880eb08a54ade1f892b5895e0f0a959c049070e4272958c3f30ab2116a956c2e3040946ee0a091baa537022c04685f6800f00cc0ed87250e4e1bf436f800702193ffe2708fff06354a5e2c383aca5030a140585277886602ca11fc033047d4996019814507ba08fa916c1a50c5d476e1c38591076d462e23484d0a2ef00e4071807ea1570f3403b877d236a102c05250458942047a7e1c0f305ae042a39ac2270e693eae1f7918a9f333f0c26d4c778a8a078a2c2c58505ed30ee36e8c2b8ec20c5a609c22d05fa0c5a5e9c027017d2e8e11181e503f12e6e06a922c96c707547d5810c969f0f8c8554add806e0f6480249fd810e02c23f4c7e918ee05cc63e4831906205fc0b98b1691bb12845ca4825975614e45d4477796be2f4c60882d916c91dd60648b4e8e6b0bec18b4345a52e313c1eb8c6086834a6c8228be2856f0b648b042a9829205045b9423fa00a1c0408640018c1217c434e877700024aac154823f056e09c44128341028e23749338c0f176608c406a88fd172a27f41a287750e6a1d1c39282ab23b6074c13d8b57031229ae06d8089017527f616782d524622de247ec1470ade03d40c581d30e461c1c08e82ff1f022fe246ed2671869209630485f104e24a3c41282010c1217c43ae91f9022a044c9549264904b15b42b98609040a01d403c88fc856f08fc32585f1066a15c42b686090c6e1ab41548763255600043bb8269056e4a3c46c88dd090630d45d08bd5184630ac2bc868514d605942878adc856f1ddc9558341056e209211fd2ab00021ddc30486370d5a17c413a823f11ba20c65d08171164508fe30485f104ee09d411f92ab0eee20c23aec03d007209da154c3cd00fa01dc95580010eee182431b86ad0be215b42b9875d251e23640a389fd04ea09c41548205059e2d8c0b98bb3173a2e9411a80d5006e145405280891676120c021875f17552d8e0a383cd00e201a461a8bfd184608d406a803716c63f4c07d8b85008a0aba5b1c235079a02245a38483008630ac3afd0050d0a1d7c18d49fd80021d74947807b00ee4aac3bb86090c6e1ab432588dd174205c4591826905de23f608b802323f2029246ec8d9251e192c2b6863702fe05cc58b8bb304d212341778b99174a120c169857917561a144fe48d9982205cc5cf475d80fa4aac3bb875d10630d04412d2ab00021ddc34e92670c9617c419a856d0ae630d45d98825040a2f8c16988d906f20c8c6214825986a192c31b82cf05de0d141348775166a1bb43ecc0cf0ee7021404c475d8c9617c419a83cd00fa4aac00087770c1218dc356856d0ade15cc34e8271055208141678341028e499c61a8c4f181e2ecc01b823101aa0d143b987750eba1b7c3a3831b1f2601144128831055619b416083230fb10d069338c1e800315b42b788fd06823fb43bb86090c6e0004356834109060e0c46e46f78ada15cc8bb43418ae215b430486370d5a00041a0855511fa120c948864b0eee0bc42f485f10ae609d4138925d040a0bdc03a8079044247e4052808101120a8494f88dd03c606241bd86f7255a1d6494b926716c6050c5cd8bfd170e0aba5cdc143253e0b540bb8b9d17362e8c5c3928096c74a7c5b08b6324ee2cda46ec64b0c6e0bc45dd8bbd179e2e5c5ae817705aa237247ec5710ada182431b86ad00020d043bb85f10c9615cc03e8c1311fa09c4102848305e123f61f883f507062f3c61d8269090623f261dcbbd1776192c31b82ef176a120c1698b9716ba05dc46e4c138c1218dc28a86ac970f03640658b4e86830fb43b140018c1218dc35680010eee0aa41a0838317751d8e28a83ac8683182431b86ad0eee000415485f10c9615b42b9834104ee123411f82f104090d0632586090c6e1ab43bb8001055209a424682ef16be0e0c9588bc6855317c4325856d0ae618dc13a8271084612347cc82f100fa0812000c7770c1218dc2f486490be215b42b785730d3a1b1c2e082a907060dec13a82710072038c8fc8499255202940aa8023010202240f18117225206241678201043201fc94a83cd0dee1d6400083411811000634280008683192c2f8832f18562fcc61d834117551d6632585f1065e30d46078c4317f22ecc1a0c27d05f62e1a000c14b253e0c6c3ad875f0ec61cd43d984dd093e04c43ac8341000203d48028b9d01962cea37bd29f252a2fec5f38c13168a09f437b528185f6) (ReplayFast.packedGroup 6 0x46162598eda8b3b0bac6e6802b17fa2ffc1e6859d1da6161c76883d90b473b5c25b83c285d700ac5fe8bff05d63b4c2c38ed10b460f641eb8ed71daa4adc76d517382ba03ac95e45a385d63b4c2d1877d87d21de601592b51db5168e5ff8bfd05d63b4c2c38ed107d235fc76b85a30aea45cc8c28ecb233215d41f4813901de00ac8f6839b0efa1dc43bc87070f561c148e883c3093e048418784dca3db008c20580a5194a103476c92b11da9466609c80450066017c0778021018a1b4c0309005047e1c1c3d987790e020e6c8e891b31cba05ec65280e7258e3b5408e8539061e13828c2c57502720114019805f230a01843bc839b081646648e0c073063d46ce039917701d632942068ed4a33304e402f802300323e2c052815b194a46fc72e518587d200640158bfd17fe03147c5815b1cba033c06b8ca51daa099c8e0841708a945ce10185a385d63b4c08c8029040a0b1c2d18029040a0fa40158bfd17fe171c2cd82e308ea0f0a8b7c02300420064014916e8b0f0fa40118021003200a42c38fef040a0b1c33491850c9d0bae6bf8139008a00cc02f80ef0046008400c8029005616741758ed701563b441f78587252e3fbc10282cf0cd2043c24b920d0e02106c65290050b0b034c76a40ab894204e4022803300be03bc0118029070e16148e882cf040a15d41cc877d0ee21e2438380ab0db51616250804500be03bc01186fb0e021e24383900501570ed482280c501560ea60c492f485d716741758d7f00520fd41d48ed1231e45cc2c28204a31f046401080190052031403f815f02ba3b2c3cd8e5d05fa085c06492cca2e715d41c38139008a00cc02f80610ef20e622cec3d3079e3b5c1d48ed085d735fc09c80450066017c1758ed707ea0ea476883871db645cc03087790b3a15d41cc459d80521674102517380420064062807f02ba397406780d7194a3b542a392472157107c76c459d9afe0bac76b8585858e0fd45ff866905e24c0490785c6875300a42c38205058e46647cd42eb827203bc014919b0e121bf41758ed10b0e0814167810e85d7466c38486fd027245cc8e88575059e08120f9c139008a017c01183f307de3b5476891c32156329202fc0290442017c2c28dcd03e63b2c11682351d2a3b741d483e907ea0fbc7698ed71da20bac6bf9305059e0c2c102857522e50bae0f98ecb046a3b741168e95044e3aac110802917fa2ffc17543a983e63b2c11a8edd045a3a541138eab044200a45fe8bff07520bae2ce82eaa2e70e1c8cd927107313e260ae91768b470bc431c8104875307cc1d482c71f350ea601080190052008c7f78d7f03e63b2c11a8edd045a3a541138eab044208148c785870932086c96481f31d9608b474a82351dba161c7688575044e3aac02f858f0b3e3b4c1c383991c1a1df43bc87890e0a0ee48dd849f234239720f9c1f31dba08bc74a80290442168c102860504523aac10b825304ea41d40118fb30cca48cc1d491b3257a036c1ba91288b47088401481f31dba08a4755821b045e3a54010801900463fbc02f805b01de2ff45ff82cf058e19a408982e3241e3e246bf85a3021e3b4c37d87010e0a1e0c3d991731dae057c96484ed00ee0fb41f88ed11daa0e1c1ca840b25a64b9a8b9c7070b0a373402f805b01de128482284db031214dc29a8eda83e7008400c802900463fbc110802b17fa2ffc8b98d7f03e63b4c1f493111d56088c74a93090cd20b8c2cd84b523da171a984d313040a463c8f6517382264c520f9c021003200a40118fef0b0a37341108107263e0b3c9898ed709424c247688499231e199418f8e9500f645cc0f95309844216146e6805f00b6015c1f793131dae0c7c039815b1cba4c2429c85371daa3b6420d845aa63f041c2c28dcd00b608840778023021e1bec383931f1da2466476b904503124c8c18f807302b602f472e92e11a314c8e01080190052008c7f782c7020946661f78bff02be4c04242931323320bd490793218b0e171a98fc0ef00b6043c38087830b0a373402f822117fe0e1c98283991dae15d40af930107ea4c4c2e39199241d4c161c3805f00b64c148e885750e021e0c1cc459d8b3a086a982c4a100be016c8e886fb0e021c143c487830f664c1426d531d8c5e44a298dc17b03b7076c47f8724a633155c76c531788463b6298ac157063d48be91784daa627057c18f41f3870e017c25083b90f161bf43b881f2a623167c10d530f893e0f0a984cf9926114c3629c8ed507ca0f0a985c2171d554c260ed81d902f64b1c6525307895e3b6a438c87103b14c1602f8221070e0ed41dc83950b1e10fc2e383f31da907ce02f805b03e64742981c3e9078d4c060af83f525ff4b242765233a466081297ec175194a038c97cc42301494b2e97c8ca48b0b08842c28ecb02a24b2a97dc02100320fac81d52f988164bde07180a4a5e3127c09992ed83523b6a2c2c22100522ff45ff8227045a08d47558e951dba086c2ce91d70cd21612975c16f1cb94b2e18f815125e23b7497582cf01f635fc7068103044203bc010801917fa2ffc97b8eab04463a54171868302664bb4965807f03be397297bc2cf01f635fc706805b00ae08840778029042e4bdc72e816f02161bf439281d325c2063c966d2cd1a314bde11080291f66085c011837322520694979c0dd01794bc616780fb1afe)) (q (ReplayFast.packedGroup 6 0x39723bec2991dae35fc02280b71dba0f840f9803300be00a480286db0e021dc48e8877987360b3c2ba8579040a3a52388c18903c518e606980cd194a34640d6862e8b0f35fc0fa8e5d232e127c6e68045016e3b7414c8ed707c207cc6bf803300be03bc01080190b0e047c3868711200a1ecc062807f02b63b2c34284dc8b0f37346bf81891c1a05d40cb92708b0b329485580a48b071b4c3838417a61e047a14cc2991da60f9c3bc42998b0639740f980b71dba35fc02f80ef004601241ea85871daa0fc447182991b9a054c2c292bc8533008c6bf85831cba161c76a88e307e207cc05b8edd00be03bc010801917fa2ffc3cd8639018a033c8c780c900fe329408e8d1902be1c3c3848ecb0e7a1bf408582d71d2a099c94c827b082e0a643be441787e2105c8be46398b0639742c38ed50f36008c6bf88e30c711e6e0c4879a91c705ec6528ed90fc7039c471479b80464b8468c80e101791df67558591042518e6024805f016e3b741ea81f31afe00cc2c190071cb9161e024805f016e3b741ea81f31afe00cc2c18e5d01ae401438091bb1c19160e0f980b71dba35fc019805f004200640ae83b11daa0f7c2c18dcd008a161c7698edb0a96166c31c917700fe329406280dd238634643778433010602cc0ce837b1d9d18e60ae915e8b3706240d68e0d1a3203340438433233a1bcc05945879db60f9c0ae84af0a9613b22c1c15d0b063b4c1f384b7263213b22c1c0b71dba0ec476a83df02ba07cc6bf805f01de008400c80490b063b441f6859d00fe1616062823e8b07012470683df0066017c2c18ca502ea0214069833725bd160e706815d0066017c01180e3024a3b642ab81e3245a062468c80cd233a1bcc8b543b187e245ca0f9cd7f02863b2c0a092ee824b10cc76d8d19036602f205bcd7f0042160c05b8141028a39742c38ed6816f160c8cc81f3024a3a546bf803300be03bc01080190b0a3b5c1fa85871cba02dc03f92ff018a036c073849f1a323b5497083b10fca373425b8e0d1da6021c1e890ed24ed0ec638486fd021902de01085871cba0fd48cc803300be03bc014815302be373476582d702161bec38087030dde1c1c37287310ec21df46098ed31d9e166c31c918f042e401413d82971a324b8405b83b10fc918e6077810b0df61c1c72e92c70239166e755879b22e916162c1919903e635fc02f80ef0032043437d87010dca1e0c2c2859b08164c5c76883d915ba46d41cd83951da615d400983e91f161f8c2e38eab0b1e083c108827b0c72397406492991a3118e60a7815b0f35166e6bf81f32332160c93c858580be03bc06280e724ca3b522c1cd7f03e64664652859b22f23b5c0a2858501de043431a805f0056160c31c91b3047e0f4c8eac3c31da546ce95e8ed7028a033c0638e5d1a32053c94b92b11da5161602f80ef079a0fcc2c2823e8c7332940f98d7f0b3645e476b863b0c72160c95e81270209160e0778145021a1c048cc805f018a2b7476885830b9545e68cc805f01de008400c83f5090a3b448bc8dcd027246cc03f92ff018a08fc1e793071da546ce09c805f02ba1df472e8ed3079e46fa8bcc3f52332017c07780210032054c03f80c522f208fc1e78ed3096e4bfa8bcce0d010a00641fa802102a601fc02e8141028639747659173236603749808ed51a32127c25b8ed3070e47522cdcd7f17fa2ffc2cd8139028a050c6e68ed71d9647b48eb459b994a07cc6bf80ef00420064015810d22f2031406780d3018e397476a8d1907e645cc03f8ed7029e4ac4769859b252d4ac66e686fb0e0e03bc0119045031202f294bc0230042006401583c3017a06b48b25179994a07cc0778d7f021a1c0437687731c19166e2cd83c49dc332940ba8e0c8b0f0fd47c4427981ce107c8bc87fc83e735fc0f9858683eb05bc70641f39afe07cc0928e9503ea3832137c26f0bce09e20fac59d1b9a04e402f8023004205d46528ed922ee038c052841f25fa05740ad840b1daa3b447658ee105ae474438087310f0607d400983948b3b0084706816f02ea3974652814f22ed07ce03b83cd07d20fcc1fa83ef1da63b5476b8ed1028a07cc6e682eb0b0f4bac70641f387ea3b5c0a283ef1da20fa4769838707e63b541e6807701de008c25081f30f121c1c96b83a9a08a10cc1d442eb8066017c0118e0d02ea329491680a51a32102c95841259afe00cc02f802300420bac6e68e0d0b3a049472e814f252e161c0ba8ca51db245dc071922d014a107c97e83e91a32102c76a8ed11da64ac606692b28b0f35fc1758dcd252e46640928e5d029e167402f80ef0046008400c8587047e3b44062807f1f160fcc7698ed52346034c20592e6a52f2ff45ff814502863b5c76592e523db12e49805199805246622c3c2eb1b9a049472e814f0b3a35fc02f80ef00422ff45ff8587201e3b4c0628b63809208fa092cd7f05d63734706816f0282167402f80ef0042006401491ed16c63b541f9807f024a466411f80cf019249c69628ca4a33301240238ed326223aaa5b1d1ed0b3a0bac6e68e0d1afe035c5b18ed702a60fd48cc4b6381ae05bc0a0805f01de008c29c823f16c6010c1d451ed9afe0bac6e68e0d02de05042ce805f01de00ac03b80c5047e012476991811db546666bf82eb1b9a38340b781410b3a017c07792c9047e13b402484b71da5) (ReplayFast.packedGroup 6 0x383409d804501de062c939870d0e0e1c8c05a84171daa12d40678ca50276114c0eb459b83ca0832229c537003201d403e90ab08a5160e76985911db912d620b8ed5008a04ec077818b24e61c3405a8019209214dc8cf4417808a04ec077818b24e61c3405a805f01ae412429c8ed71db24b440dbc03707ae401205ac01900ea017c011802b02de05c46bf8ca51db203f407f8c13014a3b4420f80371daa035c0819004815714dc043807500fa106c76a84530816026c8558ca4803302ac00c83a91dad00660db80b51cba006468c80c9015603ec6e6813b1c1a062c022805f01de00ac25a8ed31db212347688add0e1a105a25ac0b51cba006468c80c9015603ec6e6813b1c1a062c022805f01de41143868add0b0506de05a8e5d0032346406481b71daa02ac07d8dcd027638340c5804500be03bc1f283f107d63b4c76b8ed1208a2b743864019836e3b540708019194a42ac9614019815606dc76a80191dae12d476880fb1b9a02d472e813b1c1a062c022805f01de00ac06781710b36075456e870d023e411424f930d1da50066010801902b20fc403f459b896a3b4401b80ab01f6373405a8e5d0276011402f87270e521b7c56e83cd1dae056495e41b7836e00dc2c1ced1096b02ac2468ed8836f00ac05580fd01fe040c05a8e5d01ae03ec6e6813b1c1a062c022805f01de1b4c80287070e52047c24f81b71da60f0c1f38ed70a7207621d8c3e700fd06de05580fb1b9a03bc05a8e5d027638340c58707023a1bbc02f802b01fa03fc08183b1194a035c8228ed71db6056420d8d190c5e06dc76782fd1d96044c18f441b810e49da081c3cd07be0f4476e81031da50ec60b8803101ae04ec95d410397fa2ffc1eb83dd1da2106c76b40b5815603fc07e802100562ff45ff8155016a3b5408192bd22ee32941d883df07ae0f741e88edd1da23b5c769841b890a12d432743b19c1a03ec6e680dd1a32065c0428031018a011402f83b11da649dc3798ed90dbe04fc2418ed68763383407d8dcd032e00c4022805f01de00ac1d48ed7027e160a1d4c4831db107ce93d8184820702ac07d8dcd020604f496c410382063b5c1f38ed307da3b4401b83f51dba01dc05a8ed5015605540f982998ac6078a0f9c05f0b363b6a081c3cd00ee02d476a80ab02aa03ec6e680451c1a017c0118029005604fc0818ed307c63b4401b81cf03e6127c76d841b0da61bbc14c81e3035a06bc68c8ecf13fa09ec10b808725023aaa14cc5451db107ce01b80fb1b9a04fc022805f01de047c38680b72009040e05580fb1b9a04fc03b80b51daa3834077802302061c1c82281cf8312065c97a410382063b4407d8dcd027e0f3403b804500be008c8e18f8a820703ec6e684a1027e0f3403b80ef00460e1c08187890e0e0ea41da4103806e03ec6e6813f008a017c36980b78c723b6a05ac0ab02aa03ec6e680ef0042006401483b101d64bec76b807f1da204fc1e683f307ca3b7476984a1070e3b642ad81e303124114386878d016902ae02f80ef0046008400c8d7f006602dc76e81f305323b5c1f080ab1c1a073c081814f0b3a3b5407592fb00fe3b441f28ed300924acc11f840b02ea4b9a376c0dd2579167608181cf0156383405b8edd05323b5c1f081f31afe00cc02f80ef004600a4376859d02ea01dc6528ed925ee48b497c840b1a323b4402190050db61c043b88779021d1bb60558103029e073c05b8edd05323b5c1f081f31afe017c07780230042006411f810d0092010c00280090e023b4c68c86ed0f06037403f83e31da24b7c96583948207073c70680b71dba0a6476b83e103e635fc02f8e5d02de040c76a8539000d049e0249042820735fc0558e0d1cba05bc0e780b71dba0a6476b83e103e6017c077810307d608fc0108019005601240218ed31a3203841e1812700fd040e0e780ab020602dc76e82991dae0f840f98d7f00be03bc0108019005608fc02480431da6346424c83e501c218d403f918122ca0f0a2c3c0c9019e34642de8ca4839f031405580210032073c03f814f1cba03240678d19194a16f476d41cf8156073c03d8586816b02d41dc4587804602ac2c38ca5018a3b6c2de8d19019239742a787058352078a2dec1b30c5d161e06280cf018e397468c81a50179073e76a80d701a6033472e8ca5245a3462055c0b71dba0a6476b83e103e635fc02f80ef0056373402280ab047e073c24f84a11db63b4c20dc3c307ca1e6c76a41cf821a1c143d986fb0e0e0f8420d87e509b61a140e792ef1d95106e086904709b902d62c7859125c502ae6e68045016e3b7414c8ed707c207cc6bf803300be00a42c38ed3094207d472e80ab1da2106c06280e301ba03ac8ce86d3194a346476a86f30f1210cc05a83bb04f6164498540ab85323b5c25080b71dba0f840f98d7f070e02ac74a857907321dc43d592dd09b9106e05b8edd05323b5c1f081f300be00ac3be8ed525f60fac0ad8ecb0d0a3b6420d83ad09ba15d42de87b091c71074052477d816e3b7414c8ed703e635fc011877d11c63e2e6528c13a5f23b62471c0b71dba0a6476b815b1d961a1402283e103e635fc019805f01a645223bec04507c200cc02f80231db24be465280d32386401438387af0fca06240f1853725ba137a2c3cdcd0046161c03b83e507c63b5476892e91db61df43cdc0d70c72)))) (q (q (q (ReplayFast.packedGroup 6 0x189e2e986269f57144c8584f8b8cca41ca3ffc0330ffd163e1f0858e88a70134229441b819a106a7c1c0cd24ed3d961ed91da9dbb04fc82242b784460ada76bc14123793b4e11491ca9da319b4849471f8cfe1c7a2cec1530b391b7612186dc9d57057495f4103880a040a74ac11322dd383612092ac9b9b090c7d54d3f8ac24ae269cc22322c11f660b887d88ff3183c3fc4d01819a45b2652c0d91a0131de33290828fcb04e43f2428f84720a3a3e4c6930f91304e06582ad24fe1d025ffc0db25312b7633f91b091c7199c85a46078c0e47e23f7c3e507191ec60f38fb08f570f8c7d74515858e14523cdd025101a1a8a3c7c16509ed1df627b877988ae3f2a2e6c5cd0ba23d4a38fc52b23611c3e51e8a730692271224ec2450939167625c813087370f6c2bc80a508160e6c8e6859c8dbb0fbc990465f8d0616a231cc1b320d9168e022813f0dbd1676114857903ca07da2c7c14b0d0a1382004c0370f021b7c00483948b0f42a42e04585831a27f22c1c5e10bda09c229acfeb04351456162802e89bf079c8c644b588a214543644485a34e125c24a90330999103e2ff83fd081d114e0a7903a864b0b0418390370649105e917839487771a6c86b43a987ca0f12152c07722f50a7615285ed05390e5e300865e8633179c35642eb84a60ac491b827484f3140c28284710a6907e669f84a11a71073e3058426824b04940d041b7a26e3d94092c71f1031040e05080ff84b2024a05bc24d0fdd02ae293900880bf04e48ca405da00a1ebc26f4019803201f403c80ab093e040c02e83d3024a3b4a02ec0ab016e01746e680fb1afe006403c805f01de03fc76980491db606dc11f858725e239720dbc05d1b9a03ec6bf8e0d003205bc72e8ed9035215144a840ff8156127c07f40ab836e02ac769805d1b9a130476d41b78056006403e80ab23a9049602e8dcd003201f401581251dba0f842d1412580ba373405b80fb1afe006402f80ef047a090c1248eab1d2a3b2c16b810f0e021cc48b040ab80ba373400c807900fa2ff45ff80ab07a60f3c76b8ed1090a4bfc25c91d6815702dc02e8dcd01f635fc706801900ea008c0558eab046e04940b781751cba3b6465292fd04f23b441758ed4824b3b6c02e8dcd01f635fc019805f009202dc00c80ab1d5608dc74a823b1d9638347e18701200a01d401185871cba06a40db8125039e3b520dbc05d1b9a03ec6bf805f016e1c0438187610e621bec3c4801901563aac11d8ecb046e3a5416b823d1dba0eec1da801303f2048e2d7831a8157006403a80230156346405e805d1b9a06cc76d40ab80ba3734055812301924bb472e4123831201746e68e0d010e012405b80fb1afe00cc02f86df0de64a0476781b51db502ae02e8dcd01f635fc706801900ea008c09181251daa3b6c055816f036e3972055c05d1b9a383402480b701f635fc019801900be073c72e92e10192401436f87290dd61bcc05581d4839f00642a78950824701746e68049016e03ec6bf803300be048c00983b50f121b4c06480cd1cba3b540dbc01900f201d40f1855b1db1048e02480b700ba373407d8d7f0066006402f81b707760ed42c883871dba3b4412182491d2a3b2c09186dd0e66105a091c01900ea008c06680c7024506de02e8dcd1c1a021c02480b701f635fc019801900ea017c07780230f161e2436686d3070e03340638ed102473b544718ca4816f01746e680fb1afe006403c807d028a3b5c8c292fe80bb017400c807d093e01e405b8103a5fe3b5a07fc019005601f41e140b780ba127c00c807d005612848ea40b58106040a02ec0b51cba017405b8eca80bb03fc76b813f01de017408f81cf1c19017638781b70ec21cf407f8ed7027e017405a8e5d0232006403c807500fa017c0918d190aca078c0d58ecf05fa0c643428edd047a090c7558e9508b60794108858f0b82075e301878e8247029c2b2801900f201d409181e2836f1d8439e80ff1dae04fc02e80b51cba006403c807500be153c0f181ad035e346476782fd06321a1476e823d04863aac74a81e523b9048e1bd81c281ff03fc765813d016a397402e8561003201e403a80ef03c6062408f8e0d0e121bf409183a91afd048e02e801900ea008c8c185848207031c04d40ff816a397405bcf83003208ec75582411d2a07941248edd00fa017c0158301016e1c3c39e8211238e163c1e28ed2816f03bc09181991c19017605a8e5d003203bc76a80b700ba04e409e813f1afe3b2c76b823b1c1a3aac07f8f8303320c0409140ff8032092476e82411d2a01d401187090ee2121c768857925d20e6a05bc045003201d402f80ef004600ac05b8d7f01fa03fc706810303ae073c08f870d0e0e06dc8e18f8b1da1073e00c80750046073a109c2670bed075e01580b71afe03f407f8103003201d402f80ef0046034c0668ca51a3218bc96181890816047c38787090e661dc40eb8eab046e08f474a8edd1db24be47688579072e004c0fb41d781de033468c80d3194a02d472e862f0312047c387873d03563b3c180801900ea008c03e805f00564a6413d825304261ff42c78243078a160a05bc0b51cba02dc05a8e5d008a006403c807508a61f940c481d688a71c2438686fd0066017c802801901de0f7c76e824304923a5476582d7021d105e16b916083af3b6c63b8ed8816b) (ReplayFast.packedGroup 6 0x2404289860b04e209d40f881fd01423fbc8148817102a1f3c3f6857f08be0e4c806891a838f0ac4334834d0ce211ac284890f0c263f2c40a8787038e044c16390d4838f094c41d92ed04e207f49098504816f0d340e38925223a24047b089370ad217ec05b41c7a2aa205c23585092016141448085e507f217d420481c7231e47c205bc2c10d26455405b881709e220520e4c5ff233106de0b481b715e1071e2b485fd0bbd06de0b481b715c624fc0b2834d0ce20b043be92d2836f19c41a6816925a620543a6850908d60b04190893f036e2bf430281c70562094c8918271140e41e40f8830f0cae0b6a0e3c501259506de0b48671069a4b4c40a82c10d2615a432a87ed0fc211cc4bf900b05820d3433892d310263d4449f8161065a093c12885dd0ba22ae4309924d102a1d4c40b87950a12230c45f8a9925821464566846108c6046c0db86cd060a071c0e4817f06221b6c21e841288e71d4c1a682c103c214741b1921708e51f8628492d725951df64098f510ef913c63f684f10bbd18b67d5907a8bbf1a4c30a824d0bbd082632b903282d3181c1a682c10d264bfc97e8839106a24041fe9029102a204c3a987871fba3d4487c84f720c24104467816b02d2188c316846525c6234c30a824d0fc20824184830f11c247a42fe8936a3d30e5c367c20323d2238a104c67106060c143458209027e1b3a97ed2fd25ff4bc43038a890d8e2b5433892ff10321b5c980853f087e2a9a980d2ff10263d4449282c1039625bc97189b31ea605cc3e452ff869a4bec7e552fd869a19c4208c2c102ca10443be52fb8c262a9a97ac16112dd4bc6235850f25df3cf4976c5e50a094bae1f6849a8efb0cb42eb85dd0ef94ba608a807ea5cf0e4c24d457d8caa17f42be52e587fe1e3a971c36325314b8612982708a03147428052dfa04a206c3b687bd08be3f2c2ea84f8a5bb0d8c14f52d98f5612627dfc6710ca63efa96bc51d258145b60b2916ca213059488452d39f96184c55c52d18c26279a822c6131f953efe160834d0b9a1a847df9044a38301d48e052cd8d060efc26352cb927e25fc4e28161016d4b260dd81bd25730d8c5ff4473856243b412983850bc20a7c18492b8816f185405b43a188e610041d0802ea58f046434184caa2870c3c8a150458b9a41127dfc8010bae3d3c7df4fbd82c23ef24b6c16512d94b1632585f106694afe36a90cea577040409a52b9840e0c0a810c61d20414ade7c0826e8dc715a437190cea56b201c87952b38c262aba958c15b03c54ab6026804b037145561ab9154a5331824876c2b121d94a5e10587690ea60c0a861c12903ba06f23d2d0c30f491dbe3b7832ca50311c48e8852522bd344610580af1a2149fe12687dea4bf3e0414f512384a647aa88bd25f06593cce40388010fda3fec88b480f85963cfa055c4030a2202aa3f8c5dd0bb23ccc3f844cf8a4e203c2674fcf86960b040b3912288af1f7422b8fcea4f30afc1704f5386a218541268f52a49b05841a9924d1f9549de3618af2a4e31fb43dc84f28fbf185c1fd87dea32f0ffc8cb51618bda09d21d0d16107420e42932c6130d6148ee40590f2a47308c491c5237867a1a8a917c34f015e34c23cdc33b0f35484e2fa840708121d7401751ff8d02193a8fcc5251f5147be2938fa8a3db11c429285069fa3149c2388699089e3f428eec16f1b1d476e01e803b05e9475630e91d18d0247fa849c14d21251f9e32186c08b2f082c2cb46278bb6189a3cdc79b0fcd473634b861d1f211906294836d0c81472e0dc86bd0375471e83f811e9917060464551c3a2c248822d2c6190b49449e3048001224d1b3e367811ea3671a0430e91b2a37f18042c651bd8a561b028d9c52b236546e634084c6a36b18748d9c36f0d8146c63428e728e9f1d3c406444f889e469e2f7864e889f0b14227519f8c0610aa1b4c25d06d20cca8ccc3fb0bbd1a9e2ff86170d4d465e30b85dea32b013c02885aa8e77083439d870ca31f080c49b4289831a13cc2ee8288a31b079c10c503da07a07528c2c07324f146063ea87f88d9f1b3c386517d81ae3faa884c4f90bb21fb2876c253221243b43d88270a16b169c85a85aa8da31ccc368517b8c3219fc2d351238d261ee43df87ed204a176c19646678cce448a89ac6712269377e6ef81911a5537de0bb8df6a2f3095c1618334a2eb09741995173a426203c19a516f96162bf42d78b028c830cbc2f685f50d821904283516d87fa13e28b2d29b01490c6618c8334a2c301441e0802ea2bf17ac283514980ee02fa884c27525860a72876c275258644a23dbc04d00960702281c7b70bea140a86bcfa1207e13422c4d21f0b921622861c7d50b2d42867e7845f2142204a85ac3e90b9542c639f8754a15f18d48f750ab84aa430a849c0fb025d42268fe8133029a0bc27edc5fb0cb215f2227c64d058e3f6c283444d889e1132842c1631fa9420e12b8270a0e716bc2ca43c387d20f0a092c615015e04947e5504987fa4212823c02504aa47c2822d0af1f9540ee8f0901f226140de15f8339219140ce18786710d11001e0a080069fff052c7ff5009829648ea803c66521113d263268f48896b156425a448588d2121220bc3d9082d30ae1168c2a871f01441c7479387fa1e4a79bc6931e6d3fae07a90489f8704ec8df4fb181f644227d7c2492371)) (q (ReplayFast.packedGroup 6 0x1441d8432781ba47041c240ab8db22b84502832701563cec5384327815629c421e8a3b064e1c54361835d12fa2c3488689c32266205c3cc90e9156d10f651d8347015629c458585ff06c22c34886911b0cb6463a055c7c70db22b8428780ab152e24f43fb843d161a1b6457083270a6e2adc228843f1e56149c4be835303963c541bd8e88815724f43e386d915c21fdc21e8b0d015614444be83530bae204c7a8903725d91f1e21e87c68fef1fdc58586d925e22b823fbc7f710261b5481447f7887a2c345659065156d1f1e18883268f4f14dc21f84511e5110f63618b0b0db22b8455b87a7138618741b291d115962adc21e86d915c24bf44be852915ba2c0449e87f70f8d1e9e21e8f4506ce1e9a7a2ca3b069210f436c8ae125023d1429487a6a09f4054858828a9e8b2b2c51d827b15ba2c041d9820b1e263b141e5802d043d1f5e1608f44887b1f5c21e89c30db22b8419385370a4a14a435e897d156e0d3c0578cf520da030471780dd054a37ec29c8e308faf1b6457083270a6e2adc82784030fad413e36c8ae1204f11ac283443d887a1b6457083270a6e2adc5d791cd0faf2a5c228843f1c8510f636c8ae1156e14a44be852515961af412983270a6e408c8108207014e1f5c580843d14762a5c228834b087e38ba3ebc6d915c20c9c3078fc50fae409c82d8a05a0162a5a3fbc3270db22b844048799086a4bea3d3d2fd12f91b6636c86c30db22c2c3fb83610f4e29c23fbcb0b209e29c43fb87bd101624f487990c71409413e3fb87bd101640a649e87c7867a1f1a3fbc6d90fee29c44d1c3611e751fde49e92e5156d1e9e49e833d02ca1b641b28a3b13863dd42be46d9927a2c343d38a710fee268c585893d0f4e29c40b286d88fef1e9c5388b0d0f7a20648148a3a8f4f1e9c586893d0bae204c7ee904f16161b640b187f6a09f1e9c58685d710263f7449e90850fef1c544be47a7868e3cea36cc4f707fa181c54b42878c220a1a193caef127a449488587f715c21b645388165067a0c9c1a68a3a865344bc84f43278db229c43d387bf0f7a40944058329064e174482747a78fee1e9c57046d9a24a28ec8ae86c7161619dc3fb8ae1127a1b6455b515da24a4bfc88546ad8c12095c8ae86aca5ff24f44e18a3b0d66204c36a90f3231f45e450247f78a121fda892c6c516191fde3fb910b8d8e2c2a3fbc6c5161a4b0428e897d221629c43fb893ca21711ac3628b0d25822adc28e897d127a442c40986d522f2463c5029125152d4bf60b0893ca5f741ec54b52ed9eaa28123e3c6a50f8e1a8a875c34b21d51b66309910f140a0cfc36c52dfa1fe02ea57dc18d1a691f1e32d8a050cb22bec2ff8f61152d175e3e38a3a88e7117c96f8473065a204c2eb8fcaa5d30f941e34fc58cf23f128d3c699234e141a227c6690d3211c42928681089e47b2819c67b20653f9e2b485fb1fce4152970c8010d4949b62b7856d0b8d49369268800a3ef19dc8fb504f8c4a1a82143c3490afa082c8278286a047094c8114fc58c1e3f12892c5ff213d408e30e90229fb33f6435050f18cd200f401d82f29fb3407c19542f9894a3f641db82f9236e0472871c167224a18c427a4f6388be059c27c41cd869e059c1ff871b039a1dac3dd92e0839b07340578617069e093439f879921e20a2c8718225088249b238dc16707fe3d8c38d8fdd1ea24b8627c86311f594b5e33783b30c1e164a7edc1f11fb53ef619e8fbc9f6b19bc7da52d387d20f1293fc69324fd1f362fd87cd0af54b2e2d683af0b4942f60e590bca52f053c26545938b5e164a926cf410d6542ee7fd90baa46f20047a092fb0d61487e5399217816e28f2909c6130c2a26724d1c1651fa926664cc834d134547c629491b4a32f09348cb47a58f4a12aa885d10b14753d1608d8f44a3d317ec9035181a3021eea8afd15f0d813cde7fd8f4f1e6d47561f482430b9542d626f8201216946661b08fa30bda1b028c7c50b1edd1f761af8f3e8ef31de43ee515786ca4752310cfcd0c421ad43de8629208145560b18e02889b19941d58429243e113281cc52920f51ce64018fba88731e6421c4223844640e2008c70b0e720042896c0830161449e1f6803f0096037c24e5123a0f615b43168f9f18ed426e348906108be426a88ec4d520c5445e22f902c9fb73f6c3e6c7cd219d43e628492d69f170cdc3ec462d9f16199431650458cea4112706c695224d07a60f48e0ca1ab0ac497050c980ea172a278c5af09e23b42828c6091e79412e2d78afe8ecb1d943be503385824a5c2be45a58cfe16924a4c34b12911d9e0e581610f921d9c7b14949869225222edc7b90f7e1fb481285db065540360f5821e9fe314a45714fbf86ce2b727d5cfdd0fa13e4605b8ace91870d244a348bf8d8624fa3f0c33d246e1f0680f857c8efb0b041a590c88da302dc4a0461b8692262a2efc3670e3d15fe34b86810c9e13447d0815323ae04b2183c207060d15f616090508a0303c48ab44f18f8215f21c5c38b075911ce7a88fdd222d11861b180bc887b1a642b7861b1f210c4629b86c882d318bc15040b7816e14dc0b48ff083fb04fc82541c7806a1b445d141b78cd2124c24b83a525d102de0db8fbf067a24bc0db8fbf067a194c1a6867105821a4c41d8837225a19a405b88d304a60ac489189370ad217ec0e38925223a) (ReplayFast.packedGroup 6 0x300a3a1cbed0e860dfc601822513fe311c06c82ac93ff2fb41bf8c03044a011c019856f1f0a313c4e08a030db603544ff4a03828227fe1c08bc093fb08a49558c4e93d3011c11486da93830f3493a83d5137b41b462249a78c9618dc17886f6854f0a9c4c582a292b315bc2b9827b050a087c5f64949983e2f8c1698c3490b7032406a8b428c3716bc055446190b6062c0c68b3882d328fc0b48347160e192c2b785731e7e252410f8461134e4bf45f382fd17022704519446182d228fc4a48349137a11841a3864b1e7e186c00089cd067615b44ac9055100e1e1c10489ca937b2524982495994da0d244de494982d20d1c4a484610bd217c42f1856f0ae615c44ff8a0d056244a414f82730172086c1858039005e01f41e289591292118451f8169160e15bc50189e913fa307c62c82fd07662e5409589ec93fb11842b6856f141525662f48169068e17c414f830b08c227fc51f8b07209627f24a4c169068e118451f8a3914f225644a489ff0bd217c42f18a4294f305a451f8a3908c20d1c2f485f10bc60d2c1aa89a713fe290e158931d04e528e60b48347180128362f485f10096013c15349ff8bd217c42b78f810dee0a7a230c9ff0ade15cc10f85f102d20d1c7d18a3f141a0bec17e8b81138228cc2308be894672f9451f816906920d541408959168206cc5fb49c1947e05a44e0834914e928362b789ff0ae6087c5838be70be205a41a38fa3147e4bfc0008b09182127fe0b48347160e17a42f8864b0ade18dc158829f1f020bba4fecc1f24a20bf497649df983e0bec5fc41698ada05a42b78a410b8215bc0b48a390ada28cc2d7800114863f6c983498b8ade15cc11c821a927724ec5dd47458e8a2f9242dcb7d032e2cf242cc5fb15fd1d1617f8b82861b06c4082430b8ade15cc14bc23d043505a65f5816913be30849628b071822283431f85e90c9217c4325856f0c6e0a5c5c2830b21e20bbc1788f811f6203ec0c481a7036206d47e98ba1234e2ef45a385b10102051c06482a10162269c4db86ef02ca1c8c0e9430b8616262c1b1837917fa0c3406580d1168e18bc591430d960e30441858297170a0de45fe8231061a1d14155430d960e30444c5837917fa08c41b18fb116ce050c42d88590ada1bfc18686df186a0f34936810f00f203bc4fe45b18c9618dc87882ef05e209a47a2430d90b227fc2d886de852f0c2c5838c110c9615b42b785730c6e011417f813d17d2086c10f82971efe3e04110823d168e2ff41778c35019621644ff85b10e910c2e5838c110ade15cc167830b061a29e45f4821b043e0a5c7bf8f8100f22d1c5fe877716be2e145d08087032e304a5afc0fb13f929e65838c11061a0b3c2b6857305fe2e1453c89fd00f205341028b5e94f30b3c5838c110ada15bc2b9857101f62d7c92e8205186a01f42c883c5184927f60968189034e06c45d08bbd168e03244fe86ef0e46074c08b928e941b013402792fa93bf4c045f5864b00024c2486088e594f228344ef833d11c929e6985833f067229e2985c945067623e2984c9cd13160cfc46a530798860de484f530197d6118296ecb81172a16445c552538bd217c496e44618ade18dc583864b05de3e042f485f10bc600044e08275066a2c24150829f0112036c2304b09939a269c19e88d493830ac44e3493ba4a62eda0b4c56f00022c245f589c1127630841b1856f0bd217c42f182b104e209d47c08168927715bc32590c1127629ba97dcb8505fe2fa2600c64b1e7d2fae2b7857304f6087c2b6904b0b822fe41058b0492770cf449d4b07a3b60dd49808c0125f60d245838beaa5f74bec2f4837f0be2476c1ba829f260b15b42b789c1137a16bc4e54c01a5f6192c2f88375065e15b42b78a6d14de16bc53b4b0786ea15bc2f4837f0be2476c14f864b065e2c1c98092ff180209fc5a485e317fe09d2980d2fb0ada15bc5198a390b5e290297fc34925f92c1e97d85e906fe17c48ed8375053e15b42b789c1137a16bc58352fd94de082c4d352fb8c9617c41ba832f0bd20dfc8ed829f25562fe461a8c0f188609f44d3832317652c1e5838a410416272a976d23117294b069608bc2a09715b42b780ab20962c128b3d16707c20f7c62d5167a2ce319a969c3d507a6319a92ac56d0ae24952960cbb70b222f3a93ac3db07c23122915cbd917462fb28edc56f0ae648aa8cac56f0ae20f128c7d047179d186e30d89dea2bf0fd4897515da0a644ce0bd817116b544be123926ca21b15b42b782492219449690683aca21b0fbc2e3510b84fe2eda86bcbb517760b4c5de5053a0a62d72858c3f524d9428611c8fe8a13f178c2f88270883b10741d6506d8ade15c425b83c6a0bf144c1d65047a4ea2ed281bc0db00fd40a615f833b05b53e2e11e8fe89eb315b42b7807700ea17127a8c56f0ae24b4a7a2c0fb1e613ca632486371e2b0fb424b4b0d97822c9c5d280cf02823e2a585c3f108b12c061f9926c9417282c4ff85af14052b8633491db20bd2b2e13180bf03712ade34084710f8d2a5e7ee86d52082188c83b4a7180d201942764a3b8cda3d62502c61323e525f630c867f23291d3e1ff90a085c30cfc879874f05c11f7616187dc927b137c13747f78c0a07fc82347c7809a014426846418c86435a2ebc5092581144683d8a4a887b1904321864d22bd04961ad81248763))) (q (q (ReplayFast.packedGroup 6 0x1e41678c6303c614dc18e8c1d24fa3ffa0e9cbad0c9217bc28285f10c960cd40e949538c9217bc28280e30ada15c431b83ad014a125c03d807d07de008c08b9179175a074e0e9863f0c92257c0b28163099a06a44a9495f98c6074c0b28163149a254c25081a91721074e635856f0ae6074c552495980262ebc618817716ee12346344923883a248c5d48c2902ee2dc42468c5c925310742118c5c924715bc3d5843312432e9c490848d18a924865b68177184910762b6857107d6107246fc37b0d81208662f843318ad1f3632c87cc8fb349545e447cf82ba078a3c5c3e323291dce07181e28e8f19242b685710c6e0fbc89241d38b22086c5fa4099a2fe0262009cc4b03a6004a3a1c63f0c92013402884cc8db303d408f45c5809644422bdc3cb07ed04861408c128027004c0908c4b0a1e1b2218dc15907e213b2009cc4d024214942b7801316d214a48498b890d7a30dc18d8bc1032625e42b78c4d0242149429485710796311435e8c3700262da48498b8906362f040c9857b0ada17144b385af0b82313a2e2c56f0ae20f2c622857b00262da48498b890ada12841d98c4912be056427685af07ea313a2bdc97b12d60ecc4b1431b989a1af461b81210a4a004c5b485290bd217c40aa838303c60e047ac80dd054a30546278b4b054631244ac868513850bce0aa81af20d10486090856f0ada1704627926718960c6c1798c4917821a141c08c14878f03ec7e9438f809a3d12090c6d902410dce191830111cd0c6e009848316d10c360d984cc8243004c5b48c4b0002145c2418c49061a0c6c5e081210a72311c20f8b2702e22e92090c0010ada15bc5688ad315ae19642fd8121219d0c6e0098b691896000428b8c4d0bde178c0aa90b303c61c140d781ad169630dc5c485e90be20e0c1c08c030546305414082fd13210c3600089290ada24842fd86590ade248c86788090f9e15ec2d7892685e72e940b98c22856f0bf491c412190121f3c2bd85af15dd02a62b7857125d1004e09080a900264a1a0e9c5431899004e009855d1895004e0e98b2701c6041c32486370026078c0adc15d0931004e1bd81d3164e00e40ad81070bd219242f8864b0ade15cc2b88013009e087c1518089034a458a009c15b1806004c60a837b186e0adc083864b0c6e2fb4929827d05f60bc44c141d3824202a40c08c2282b70e0c0909287015104860098c15020e08c41168c03134e2f62054c0a9188e004c60a814302b62e2407882b702161c04090873105e504860788045188e004c60a8143006615bc2b886fb0e021c1c80283cd068a0f4462283c7093e048417f830b17d9056e0e98701002630540a18ba501e6056c08541d38152311c39881d305e70364066837318062d2c5f682ad847207ee1488fe883a700cc0548c4703a6004c60a8143200a011c5f68013182a15b40fd82f717b20b5c41041fb820e192c2b786371f020bca0e9c3cd07ba0f444de8c488153004c05481070c9618dc178412382a612cc27640a9974a03cc0098c150152050c15b810b0e021bf43a3872502462f040fd8c0301aa074c0c5818d189a2e245a5863904f60ab20fdc013020e269c5d280f3182a050c15b810b0e061d843808731015215bc18d92ab1316313c941922a82470c345ec8ba501e6004c60a8143056e042c38187610e021cc4054856f03f634e45f688df02460c2c6274123802630540a18122861b2e940798013182a050c15b810b0e061d84083856d134e0bdc6018bed1f260bec1bd8c36856f004c60a815b85aa308a054c56d0ade088411a8c4f07e61712009c15b1782004c3748ba501522c9c0ba82b706fa300a15bc0d10ee5056e5d280a9164e004c37487d881532e9418680a9184603cc00986fd02ee042c16782d9125a2f62054c15b0152039c01c80130e5e051409c8c4917120fc47ca845317da090415b430d974a03cc00986fd17824a1c0a0810b059e24b45ec82d9184502a6009872f020e00cc324864b0ae615c405491db17da011c1b9838f180608941c08bc102821d0c61b878b04f609fc5a5804b138200e406d8089005e0c3405d49c18702476c5f6838f1806089402380a900662c323c5c0a90e911d0e112804704fa1d221c7d1db17da004c3978373056e004c3748269164e308c0c0877317490dce62380d901a6300c5938269056f308c15b8bd881530f344e04013a3b600cc5f680470e862e2409c89fd13fe1b6c009838f188d004e0098bed0e862e2409c89fd0066011c4ff86db01e20dcc13d80c50e120fc41f28c49188a3b740c480a901822d2a009cbed0e862e2409c89fd0066011c4ff86db071e004c623438f81b2035c601837d1781004e3a189ff17122fb439b878b06e60fc41f283f31892311462784a11da6164400983b886e72fb43a18b89027227f401980470e1227fc36d863f0c9619142b7863714063124934838f188a0dcc8cd4a0397da1d0c5c4813913fa00cc023870913fe1b6c0af8a03093e31342a384ec940703c409c812106e70c0461b837106e6300a4ffc56f0ae20f344e089ff189e0f541e28c4493ff092458049c18ada15bc4ff47438e8630dc4e08371180527063a18c3713820dce06a837293832fb41128743186e2fb402380330ada15bc50186db079a270484a8c4e940705041b9c373178127fe84a83448e872fb43a1827d06fe) (ReplayFast.packedGroup 6 0xe3c017808916ad1b7613482ee82470f4c0918c6a85e3043c009856f172a0bc47f5849f1ed10f4e009856f0f563154631801307de1d1c087841d24c21b7493683d3009205241108243048e2e745cc803517361b840c4849f0942424c5bd46dd98c6043c0098747083a498436e872b82e630b236ec3d30092043c0a4801307de107436e926d0442090c48e8bde8dbb0f4c024810f029215b42b8801307de0eb4205856f08961e7c3d087ad0e56171c36e84db03aa088424f84a103121b7c849803516fd247601a9042921b063420d48dd87a6410a446c0d5019e2c7a435c7750db61ba404d8b2e8fb34b4c62983e118b11dd60a4813b171d1d8e024804717dd1ca60a48585828e306a1d2c03500622c6a1c7c043021e004c2b7818d071e075413d87230e521bbc3d583a5200a00d45ef841b17b50e961108fe906810e3e0c6903d0b090c7606b877485e32ecc6308b9522fa07ee63388dd18b1048e93e80aa821f004c08781fb02461d8c06e804b007e192c2b785730ae218dc18e87d9090e0fb41c1856300fe22341c0838f05e200bc1d280b9043e092a3ecc7d9070617c42f1862f04e91f6631f85ef0c9215bc28281ab034a06b42658f6917260e0432585f1065e1f6448e8ac114b605945d647d9a4fa31aa3e6cbab17661a145cf4763821e048c009855d07020e0c01f848d0c9618dc178909f074b17c42b685e30ae608144a885a304e9048e0fd810f0246004c1d28b5308fe2d4459b8b570c9618dc1c08b4705e22d1416a92ae844712845aa8b390aa21c120fdc123002607ec1d2822283fb03d40fe43a5891a2d4a111c0130246043c0fd822307de44bc5a1910d168a15b42b885ad0bd219242f88637092e1d8c1bd8b4905463e2c5a0827d05f6266c3e68994844711fc5a941fb80260fbc897856d0ae20eb4087803f0bd217bc2f885e30096037411183a50fb211fc0ae842d201e168c044823d03f602ea3ecc013021e0fbc1d28747225e16d21d2c0dd00960fbc89785f10bc60554807824304e1088e08780dd00260fbc2b2845883f70dec14f410f8246004c59e81fb07de44bc88687d90026048c59e83a503f60fbc9368bbb177208c45e280d916ba050c01985710ada0fbc1d6804b007e17bc2f18573047a090c5db8bb52486011c1118bc708fe10b4044802f01de043c3808703200a30ac73f82ff20da2df2111c047177203645ae803307ba088a0fdc7d9074a2f3c5e283df16ba21ac58c80d3121a07ec0a181451776449c5e341fb83f62ed41568bb7008e2f3c11780350db61bf48c18b96921b21ac0fd85f10bc609ca435c90d258507ee5e48bcf03f62eec23f8bc70d0a02aa0fdcbcf0fb22f14120892d25460b3c5ae886b178e05145e481fb11ff108c96141fb80662ef41ef85f10bc62c6413a80d3030223fc4f481fb176d21ae025803f0bde15b42f1857107da11fc0af83ad206e10b22d1c5730ae2012c044802f071f192432581a50209074e1f1905e8247004c0e9886b0246004c1c785a28b6b178c2f882748b4715bc3d5856d0b82499c26ecc61086631621c7c01307d61594075c0eb08b1048e2b787ab007e18fc324856d0ae22f0c2198bc517960fac92a841d075a2c642058031018e02d437586ff0f5a048c2438bc707a60e3c5be84cd0942168c09f8919044213742da926d179d0e3e053838e8247192431b8b5d092e017c2a3812316f924362118bc89217243448585af122124863d58c5086ef066c1bb8b24911b0c740f1486b83a6243a388c51f0a56078a385c6490ada15c431b8f150759114e35e853283a7004c0e98b97179212345ae817717790e962468bc883a7004c0e983a5091a114c2a5c54b02ee05d4591454b962605e45b34453962e004c1d2848d16b606045d044158a8a1c121d2c0a7007e15bc3d583a500d20fbc1f68f291e6203bc07d807d0706498c94a841517590e962f7856d0bc615c41d6842d01d60e942b08458874b178c2f7856d0ae20eb421680eb063a15bc3d586490086029c01f8637092e0e9403382211e6203bc07d841517562c5c5d38b7b07a600c4063813f09421b4c37087070a6e1c4476e4415808631545978c63172200c406383d3032e04fc83f8edc874b19242f185ef0ada15c41d6842d01d60c742b787ab0a0a00fc229807f24d22eb462a8c6317221284962888d02ca21aa18ec03f0c9215b42b8807b00f20194039815d063a0eb20e9c0130ade1eac009892112b2004c49180e3012a18fc32485f10c9615b42b7857103a611fc2a28423075a01ec7fc80010e0a06bc28b84cd065e14a40b4854b0cea0e945278a7d15622aac556833d0bfe1964306920a874b19d41d2856f156a406440c86d70a7a135455e43a58ada15bc20a8a8114fe291430685fb074910562ff870b101220043ca8f4121721052385d1e5219e29422a5c56d0ade2a7454f8a7b154629342fe860d0ce60e9632c833d2415074e49180e30ada15c40e9848707da152c0ae83ad0e0a078c4948189019a13b424f8bad16ea2e448b58f710fc90c760db83a483a7248c4a9892901c62eb4631870b03a61d1c0aa855103c5074e491895312522eb4631870b01c6074c18e83a58c9218dc1d2849702aa4af408b431d8aa225420e9cc6b1246254c4948bad18c61c2c1e880e3063a074a385c1890352106c5c886f301ea1c2c76e431d8442)) (q (ReplayFast.packedGroup 6 0x495408780b5021e000c0038013010a49548b3878b0246052403081271049018608780030026021492a848d2511000e0038013010a49548b3878b0246027408781490612000c205848d00c2020413b86df0dc21c9c24f812f16262d6489981d5031247f2097c1230292049c58b913324cd0206042801324aa459c003878b0ae215b4001840b091a01840e983ad00f601dc091810f02924b0c052802301020edc01981270dbe1b845d38b3b0de6127c2508f8316f6062409743b796da2d6c59b8433121a0e9637c87a1089101860099255021e0c7496189308007004c0429255021e02d4042801324aa459c003809d0f16000c091810f02920c241db844504ee0e9436d80610dd21e8419b925508962ea21d2c123021e0524184827700c21e841d2444580264954246842316e22db421992c3166d0ede042801324aa459c003878b0246043c0a4803300c21e8422581d2874b004c92a844b16550cde0b892da84ef00cc01a80310e8e2c4a091d1db0ec5000e0878149002615b409181d3088a1e7c37f87ad09c2000c2468b6d23762e9a001c77b233a000c1db85af1146144c43b41d3821e0524009925518a201245d48127091a2dc2093c16f04ed048e0099255021e02d6062831d1262022497c409d802615bc3d58c590092043c009808524aa318406b814922ce12345bc80330245001e009808524aa459c087856d0ae21ca405a8007013a318459a80d7091a108c5bc83ad00660f8c62c804902471b6c37e91bb176502760098085016a001c087872924aa459c2b68571091a027460c8b2116ca035c2118033075a0f8c60b80490db61bf48dd8b9e813b004c0429255091a027405a8007021e1ca48b38127010a004c2469255021e074c62d8b7301ae048c36d88250dfa46ea0e9c0850026123492a810f038a1a140e9853925122cac21192c3250a209418e827781e608fa0e9c0850026123492a810f02462bbc06b831d0a264b0c595409d8ada15bc0198b730d0a0272093c013010a02d4003856d0ade010c0938685116a186c45e4127965a23fc5a84123821e1b6c03086fd0f66163c5b991bb175502d62f885e30ade15cc05a823504523a145f340b5844215bc2b98c1f044e086c5fc4007816a043c0678013010a49548b38123024e12340038b78824f043c0b88bb28247043c0e9812302e22e7a091c013010a49540e980b5021e033c018872922ce048c0938c1683a702d408787290026021492a916704ee074c2468b7283a7043c0678031002615b42b8868515de074c246903500922db213bc0b5021e033c01887290026021492a916702f6048c13b8685107a410a13bc27718a5048e2b6857107c60eb4289892a816b043c3948013010a49548b3856f25164a8405a92890246306c11a827718a63da42608fc3171d09de11a810f02f6033c0188049233a1b6c37586fd230e3b5a091c10f0026021492a92a1016a4a2439491670a72306411a810f02f6004c0429255019e15bc412892101e62d8a05ac013091a021608781232496021204ec8bb0c3622c2042d2ab0e56048c2b78573010a01d4076821b066d021608780b5029215b42b880130e560fac1d6840b024615bc2b98085111a16cc10d8221165e09dc9348f690fb249bc04e4277821e048c395856d0ae2004c1f583ad016a18dc2d98b2f0ade3e041d285730436088403c821f010a22340a4840b0c92125c01f80fb071e04b404080b901361b9c13b45b3810a048c19bcb2f252a043c091888d016a05242b6857100261cac1f583ad0816192431b84970ade0cdc9348f690fb21d8c04e4085816a048c2b6856f13161c9402680510e8620cc417882925ba07ec25085b3010a2ca2392c98b00261cac1f5856d0ae20eb4091803f0e4a2cbc042c98b021e02d40a4856d0ae2004c39583eb075a102c3248637092e15bc01880cf066e49a47b487d90ec61b6c374809b010a2eb219bc10f019e00c40a48013007e0e3c040809b0dd231ac5fa83e113d109de13b83368e4b19242b6857304420d040db82048dcf15bc02480430f562d32185c233045608c45f192a3183d09de009856f0f561f62106c00d041902d62b6857100261cac1f583ad0816192431b84970246043c59680cf10d61b9c37780b5225e30243928b51019e0c2c5f9827f225a06240c882768e4b1cac00983eb016a192431b84970ada15c41d6840b02462cb408780cf10d61ba4392804b01c22eac48e8923026e1ca4124900e92473e9c087491d8312062c13bcfb1171d02d6324863700261cac1f584970ada15c41d6840b02462cb408780cf10d61ba43c5803118ce02d43ec8bf304ee27a2435c09b010a2eaa13bc5f10bc61ca49518276816b1cac0918b2d0f161f646338c530092043c06780310ada15c400983eb075a102c3248637092e00fc02780b516a203841568bab18120214119809b10d61bac918891d036d02d606780310ade15cc05a86eb04362476110823b0e5246723c5c78b00251cae08780130ada15c42f181230bde10b41d683ef0e5631aa3a3cb1b25462c82395c83124cd048e0878013083a048c1e9c0d718b9048e32486370246125a1e3c10f175a05bc5ba4123821e048c178c72b1759048e1e992a702464a8c009841d07a6043c930926705e10e3e02683c685e3004c20e9167021e00fc2b9857118ce0bc40a4804d01f6) (ReplayFast.packedGroup 6 0x2f1c5e792c10d0a28da0adc98b070624ea042c63f0c920214266410b8216016a078c05b01e2042e0698007178a03441c18c0681e30fc405a80c508b102d602d8007016a03c42b08553179103c606980070ac62f1205ac05b01a6001c31f8649016a1334265812f0aa22f1205ac05b000e02d4078815b02162df42ad8b9082b72f1c2ad8c62821714dc06880c7000e015402c80030aca2cf45dc8bc300c20ab41c384a125820ee43c487a909b503c602d80d3000e2f1462e854518bd02d62b7857107950276054808587ca49a202dc05b1652001c58c812f0109017e0aa81e280b7016c0038b191666017c58881ad016a02742a28b2e816b000c1c986490c6e056a04ec007163203140f1405f80b62c5402f80071632032c58f8b1300aa2c5c591854b06ee140416782d90dee2c6a02fc0cd1656032c58f8061166a001c58c8b1301e2000c1c3805500b2128c58b854b06ee021c02f91a30df61c04389878302da0e642bb879280b72c5402d80071632031405a8085965603641c18b1e80b7016c59580d9163e001c1c18b1880b7001c58c8003070e2c5402a805900b62c440658b1f00c22cd458b80f506ee047c386878d07721644042405b800e2c640628b3302aa06b42a781e2800f01640628003019e0324003805b12622c4403082ad166a2c740978b29070e164404e8b15162e03d40c580b5077246dc93940b5825e2ca42508b33165a151c585409d819e016c00380c9162224c458b82ad163a018459a85f10c962c8c19a809d164a0a4c31c8b32813b15bc1918a6f0b2204bc594405b800e035c02a80c5000617c4325856f0c6e00e4134805b063a2f7c0258089055a30a47e98bf101de02d42bc8c6117520cd40e9838f013a042c17a8b7118721c0c16c8323031e1d843ff894b0e6a06cc60c8faf2515074e06b805b171a001c18e82ad17e230a42f8864b17520cd40b9810f06e630e2087c29317fd042e6148039021502d606b800704d2016c5ef831d055a2fc40f2804b007202247e980ef1852015405a8c39021e1cb4398870102d62e34085c38f251e2dc416c810a82d7015402b80c506024712087c1e500ae07da05ac00706e2016c06b8007063a0ab45f88c290ada09a45ef805500ae192c2b7863718320bbc16989f917461cbc3ad83170e6a082c61c8293130d016e003898b0192016c05a812f169a000c003806116ae09a459f8579168216441bf8b5116ae15b42b78b450d0a2bda05ac0c900b604bc5a68003000e01845ab856d04d22cfc2bc8039018a15bc1f880b51672262c5a08591115612745a282ff145d02d61f880030192016c0978b4d070e001c0308b5704d22cfc2bc803900b203140268153093a01fc5a282391682164405a8785073102d60f2805900ae1cf4399877f04222e8c18785ba810319dc160847280b7012c01c80891fa6001c156806104d2014c062864b0ade016c05f827b05260a3405a812f0102043c5e88b9917b62f5c2c88a6f06462f52040c0ef000617bc324856f16f62dfc5c08b8b25ba1f8c0f283871da629bc28280810e6d04be2b785710751043e05a8089000e00e41c785bd251e2ddc04480030af2012c01c8fd301de0ab408782d91861043e02a810b0e021cc45d18bf6816b001c04480c5017e0a4c13d805b009600e47e980ef055a0184134805500ae2e545fc8bb317c6310c1c78b7902de02d408586fb0dca166c1bf89de816b2de41348be305b230d204ec1b1052602ea040c003006e15b42b781e50af21b340b58ad880c30fcc897405b800e022402580391fa609a407787e3000e0ab402a8057018a2f845fa8bad03ca062c05f827b052630f418080138e760472003c0d501ae216c4468c0701121f8c60540038026043c003800301022232001c013000611fc08784870e16102c030809d0026000c030810f083a016c05a91bb0e0204bc378847f07da41b462a804902a601340a08033007e31741e8890d200a2d4c110903680b7004c20e810f00c205040198007000611fc02d870118ba302c5c8804518d2495c62a83d1200a08cc1188c6b221a307202dc0610026000c23f8b9100b6017a097c061021e1bf48dd80b58026000c23f8bac800f001c009800308fe121c385840b021e018404ecb2f019e2eb48dd914f066d02164c58b1c800f004c001847f090e2dd4009800308fe043c003809d16a62eb463491bb24ae1bec62a86ef1219001e087814101ca004c20e8007000611fc1f68487007e1924325804b01120ab47e980ef020a054c836807f0ec631541108247010a08fc1e883d518c102760098003083a11fc62e40858026020620e800308fe0f4c08740618026000c243847f16e9016e009800308fe043c0be8c2c800f004c001847f090e0f1a001c01300060fbc2b7856d1fda004c042800307de15b42b883ad084617c42f1926d048609ca001c0070006016c633822923b62fca02dc003000e02740018061045202040038013010a495408780b517e214e402d40b5a3b6001a02dc05b00ae476c5b08b1d068224b4167931a80c30204001805b00ae001c009808524aa043c9508b7900c224b41678c3502fa02d40ed8b34816b001c001809d80c209a48ed92948103000c00392a300c3476c1a0400380260214246800316e6043c15480070f16048c009808524aa316c06b9167024e2eaa001c013010a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c42058455013a005c03680bf0072007401f8add078a00842068c7480370d1c04e806d003600740378071015e10cc14288450a462b7410c83c51d8d09de139843f114e074c46085ff013a215c01c803f207621b413b80af108a148c1b68cc1081a3c4213bc09d002e01ac03680bf06c200e401f8d2d081a31c2139c85700d601c42058455002e01b405f803b04e609dc66a82d91a4909de13981d3118217fc42b865b0d1a01ac038840b08aa02bc422827705060a1c3ef88011f750a1e42b803b16de0b64613427783a623042ff806b00e2102c22a809d10ae40ec436836d106e0cfc77e427383a623042ff88570cb61a3430b806b00e2102c22a809d002e01b405f803d17ba3434057884520ee202440081c924fe0a0c436836d1d45091e01c803d06fe09ba111c5f5085508461a4903a841f093414341d38d86027207bc66f2135027604e88c68043008469b409d8156027407b86090eba095c33581d310da215c0ed8339106d03de07b88c083b70afc7a941d380da213a0d5c039007a095c90e40f78156194c07b907710023d04502888481ef027401e887910ae075c30588ad0bf603dc036884f06ae218207bc06d109e40ec43682570eb902764308669007600f405580b71ee621b2036c1d300da00e401e8253056209cc2f2889f08d61424282406d813a03dc03681ab118103de0e9803b007200fc07b887883ab011484041d380da1abc04e86c883673d5c7b38a0483573f9444240f78a2612542af842880db231c362806d007600f401f80710d8623040e981db08d213b424a80f71132222c45091170f7a202c86788b303ae145a07bc6c31182194c0ed846903a606ac01e81b3110621f4440907110e6075c07b41b38d86230432981db08d2074c01e81b3111e22740ea907103ae21d20d9c6c31182074c0d981db08ba00fc32981ab007a03dc2c685f9240e227a0fbc4d50cde1a2a0edc1b3035601b401d803f00e2126427691b3108906ce0e986c3118206ac3288665108a46cc0ea80f71132222c45981b311410756447889d110622940d9c45f23d103de42291b3115a1a342b490cf100e200440587a30f0e3fec36b81b310fa220426a866f08be3ed48b887d1094e14f434587ed0b6e16bc1c4813b01ee0be20d9c5fb0366227a0e9c1ab03aa074c42241d580da01c48ab84ec83a700ec01f846b23e218d424c41b3a41222520d5c18900d60d9400b8253017a40820b6d01d0bba438a0b5c5ff2091043e0cb8dc48217393c16c8e6081e3193424d40ef9bf634146de40c798fa358c0b88d50818b051c6c440998ca64812041c083018e026489640b58caa164a056c3c509a102a62b18e46813b094c304875c80c30f8c1c5405b81c20f945e983c480b309fc155405787be1d2202acfb32252085a029c47b0912193a010cf2308663c8200ac007002a2df40108b8d01b20e0c5c140218042016c949801517210086003801516fa016c00183930bde178c2b28b8d019a2ce4961855d084d005600a80530aca02b4029801500b600e400183930c92192c31b8057013a0fc40ae849b00aa09a480982ef0042045a02ac057002a031404e815d03c60624029805b00aa3aac24f8061023e1c243b8812f00a6005402c80030c7e192426881ad015234fc1c3840b0729018607780b500c102a660280cb1699027602b80030726192431b849280af014c00a805b083e34fc000805b00a6107c06280a50046192c31b863f0c92145c8d392c3015a005400183930ade12640aa811705e60bbc13482011f022c0402b80a916a2088c04e4057815a016402b810b01962d445a48b4516ae0bf4078410b80b2015c6048bfb181e1d14078c685201102b61c0801480c3302c0658b5280a7014c1c1801480a7014c00a805b007201842d1862e80a7005402d80530bc617bc0018393018a02b401180a5084e055428981e30706000431f85e900c206b40d586c10d9102b60aa864b0c6e02d408b86dd00c1014e00a805b00a602d41be8061970e2d0c0668c0680a74a8c00a805b018a17c4011837d0ff9005602d8007018a000c1c9863f0bde19242f8864b0bc603c45cb80f5002a2f1406680d9167a2ee40258089055a02d49618269176e04142138bb5177a0cd40858483178e014c1228f9d07362f3c08783e9177e2f0c2668323060212845094053977a435c49d89cf067a235a00ac007172e03d402d816d000e2e5c02d80b5167a032c0438bb904d201845da898b025e000c0038bc3070e2f3c0298057006e2edc96081e5002a1b343c887371eca02b410740f180b6001c001839302d606cc05a8b3d01962ee41348061231e0004030812f01e106ce0b5800700b605b601187e3179105ae0038b9700b617c43258bc5019a036459e8bb9055a2edc0008bbd066a043c5df830106462872085c007176a0ab45db81e50c9618dc16782ef1a721cb40b58371177d03c65cb84610ada15bc2b9897715f206e414792c08153127c06680cb180e302405484a1180902765a18b4d013a2e1a05ac0390ae615c42e2405b80b602d4078810b01a2031c5a18007177203140ad815503c606b4606415b80060e4c94e410b821603c404280a900b6001c00183930ada15bc030815b13160df45be8bc7179e4b045e184a1158a411c951915d1231056e085806101e2021405480071316056c1c18bbb0ade) (ReplayFast.packedGroup 6 0xd1c05c82430c8e192c32682e305ca0b14163863b093612641fa87450b92172c30c85df15ba160436184ed054a468429481530e260e140dc85170ac6100421540b9868e1ccc39e80b90b0e1b14159892e8b0f190c31d852b0bbe1b042e085e10b190ace48d80ab0b5a161c361893f056624da2c3c63b0b1a17e43008099127d0ace2fd809881731cf4399834707de1d1405c825f91da0d2446940b987de18748d98b4f0b0e0e8c23980b904be0a8c159837f022a0bb23a2c34700ce012c027806300ca208c4be8349103a3e1c14e43eb87d6116a39ec8ed069a250239dc6070d911cde30486c88e6b0d2c47747338e66233c1a584fe8e670b0c47b473188be423c88b46418c822812141c3fd05051cb62008f968103059c040472b84a615b430285f68e533d3c7a082c1069a47da392c7d30d65185e23484e5093110e60578617202a413c3aa85dd08710176342805c8e3705140a4814b1ac11c4e1f984588e1713fc18780aa821f063408743ad82ca0eb2384cd531bf605ec64746f3804a1bca382c1ed04351c0e1a488ee8e03046480d818b032233ea37fc16512ad15de03d81170aed1bf60ba81711ac91bee06880d5019632740d68c728df31bd4466896d12a91bd637a88f502c6297a37ac16102ce247a379c023059908f6027823d00fd1bc60c0817f1add1ae605786b88dd310fc48746e786ae234a35bc9dd069a275201ec03d06a61ada371c9ab06ae2892366c4ff06ae1b3236ed14114c51b364a384ff06b20d2c07b8a748d6f28b41a58a668d6b1ad45338a2d069226ea35ac6b5133e0d5c50b46b586a20d344c943038cee0c0a009c1650025197632682cd02561332328cdb7032233f2320c8190dae2bd231cce9f1dce0b5c6c5462b818603040128075042d175e29f88030d49174e34090cc8b8b1eac8dc45b38c9e124c1c9800281ef1b1c2d986c301ee28222d9c7dd0d86181c54d85b30d860ff45798981128216ec2dbc43f1575165e308859681ef1b0c07b86c71e760d7c1ba837b0b6d16f616d817d05bd16ee0b181cb1e7213da2dbc397147e02ac187894115e6260487b8e668b53095c7bc44f1a1fe00ba0f4c30f0ce21a2a07bc6c315fe02ac3618a3f01ee07c40f440f78b660c3c15e865d059e03dc0f4cfd702d30de479d40f785ee15a497886c302d21a5436386070cc22a6c57980f709e22b3c58284690d06193c55d84510596464c0f4843f00f2090c77b81170b52152c03084988b674bc43618ae48b4711ac977459b86ba43b22c9c6c31281163e03d90da8aef4bac24b456381120394052842584ca1092122c245048209ba2b0c2ef058a085a2adc5d50ba649c202bc5e50bd6106494d92f6802742dc2a740118a9e1ad435b87bd2289003611980568017089400886f30162002c00680128aa712cc0d4909286fb190c34c837c8a9f206435a88190d6e184c33b8a248a9712bc296432d8582059419645478d8a2bb2291c2372319147e0ef81dd00fd0e9e076923f074e116228dc415072114560188037198e32c43428cc48a0300c401a8037006635ec63d84231aed13e632d84f889f717fc0188037229913e601a8033067649e2170c65b057e0b82270d0e70f2e43a2267c199027a0bf408e92cf1f250e3e10e821f00fa00b41e24017802e0e3a227c017089d0ec600b83b0889b005c22641b7802e06da1d0c0170741129e00b91c2893b005c90a447b802e45ca23cc017099d11de00b8fd088e7005c28a4461802e13ea22ec01723cd115600b90c48567005c159444b802e3cc2224c0172025111600b902e887b005c23c4429802e3d2220ec0171e5d100600b8400882b005c7f743ed802e3f4a1f2c01708ed00be00b802e80ff005c03f43898c2a0e221f1c99906ae0d4450d43d38c924b9c00143c78d2e47fa08ec13d02390eee1a587d6876f102c3d3432781be0c9a0d5c17d03e905760ae81aa80b3032c02c43b585862b821d6c67508e50ea628c85d6873719343204399869e1c6a1c5c65525ad0e2633a877886fb199489143778d22465a0e3c047038d0aae32c82aa86e7196c8144371829e1c121a0c14f08290cde1a49032863b0db421e431786ca408a004c36500110be633483ba85df19a417742f58cd20bd2179c525156d0a260c7828883cb001c47e41c783ca071a155c68d0dc50aa63488f32839319a4844409b8d1a0722010c65b0f35003e32b91348013094c8104005881a0024375809b000a003c010406b881a01aa149d24d20ed0a3e19e877c851b005c1d5846f1fde1004050842e850f0634674428382ce18ac80e4277844a207a139c4711edd091e0a481470d1508666f484331bd9074e830906b086906ae7fc84ec823f062c08f40b38dea1e34059800f0769027634d82c3241d01c61d9917080df01dc03a85c880db0fc48d6406b819e0cda01fc2b122520a743d88582807b25cc4a7834d12a900ee3b690250f7a203427c85cf0d4900e600b804d2099008601b840d07ae427200bc247002e00f401d82ec803b15f480f8f428037194c0554017802e0274036806b007a01c43628459110a213c43c86170036075c456401b807e00e400b887903a62304346806d109e215c0d5860b10da10ac19d824d07f23f9a00bc88500da213c04e885703a6230432d8273087e229c13b83470036005c28f851b112a41bc44f401780d6)) (q (ReplayFast.packedGroup 6 0x194424d411f845e08d423e82f71d2503d607a811e81a721945e6400581a6001205ac66d01691dce6ef8e708df73fdc41b40c582820312040c34d010117ce06c86fa823f04ec08f4059844a0162153c5e9054d08b6118822c889f05543b940578be6015a036c55f00d90bce179844e863b14a418e4867840642d213bc04704ed003606c800c8b6301342d844a78d06129a23bc66908ed2196620818f1761218634091bc81d70fc4075485d837212cc0df485b8b3e0e3a3aec0e11615161e3ae858690af0bf417d8dca90ab09fc651484f8cca477a1f1c3e3109e29dc1a48a40909f0f8c4e548458bc2179c14f483d9e1e392c0b98e908fbf20f43ef8d6d02e6355a3efc83d02fa1f7a41ecd911cde05bc713483789be087c16282ee859b0ba416681ef04e1209640790c7022d07ae01281eb0ff916360ff858c9047299419c89f484bf0d5412f481f880614ba40ed10b1679206e0c08c90903305d40bb8cba8207040c239473d8c1609d22b1c5630e79203601b80351d4d1ffe3ff8db119ee067471747ff901a1ffc672480d8336065c6f048038c3a03023b0d2a908911c060b9816f1b290a1e3b08701050e406a3ffc1991a5d1fb6694817319f51fa609e87d68447179c11147d1880a024a3dac7b50fa232ec0b88e268fa305cc3e845ef8fa64c4a213c5e30bde109a217c5e30bde10ba155c4010556146a278d225101e13c23f2c4cf1db10a9e2f882a68fbf05dc70047db88e63e6a3ecd22903791f5e17f800a8ef31be47134707808a1c1a3b0c7011b69161e3b087791d2608bc76644dd93be30ea16dc4dd16ad031e16d80c70b0e322c6a447d380fa46ba11fce79177608fc5ae47d182fe324a3dace6f193e05e470047b391b624cc19d88f48f6336040bb8e108f53044c22547a7993a05e46fe40538cca15b424380530b190996132826b0bed014e0ac8fa52322014a0e7c1cf01491e866c6816f1c4517962f290e48f2f17848b047479d121e5c72041398e8e04e23cfc259017d0f261f383c88f372b7430e925e8f2f05bc6d042b7827a0ada3c6c78d0b491e463c88f188f2719942c547919df20bf46f7478d895e2b72136cdcf1dce0c04758421384da084a3c5c6f30c9d146e28d802e8f0b48cc332820485b3036c0df410b821635746b082d31ac50b5e3c282d91b1a0b5c750423f828608fa3c2c2d905aa0b4c6bc41278282049a16cce9b1b0e0b6477447838092011c0218d1289f3219442e84f910a91dfe1fa90028ebf00cc01b80311901034691991930ebd033e06780d08e0f012438341398272350409e8d608efb088410e847c8ec31de43b0477b808e01146dc40cf81aa033a068c0cf01b2034464e415f82be090418f463b87ce419a1e9c63707a516062c08ef11bc20bfc76045818b02374c17d8dc88b030bf41808eb28af30bf41808eb4838f39ec6838dbf1cc637f47358e8b1ca63a0472c808701ea0b4c2bc8387038d03be2c080ee81e318ec07846e38462089472b40db81b60224371862e8e8b17242e08243237d158e06a874481df03bc2b18ced033a36aa39ec73d0e89064e0c581931c691d1e0a087468e7b036439e4779846608ac118875d1d391d863ae822c8ebf15cc327475da46a11f2116c22d046a3a5a085c10b05aa0b5c728475b86ea0d9426f82ec8eaf08d41f040c58e3603123aacdb3032638c209cc143028204e46dd45818ac616040ca819319b9033e3aa80cf01ae32a23aacc9701a6397a3a3c1470276350a3a2cd01194a346a276c3f509d90e462fa83908d67361c3598d468e7b032c68347338e0a3e0417a47138d063e02383c04319c51b8e8da80be8d6735542678d9687c30f843af469d84fa0a0466644cf81ea133a0a9c3e7096e054c27645bd8d2e1a5436445b98d2e1a64298459b8bc617bc21542e58cd20b943274575808e010c67f447d88fa15d411982251d6d15d623e8ea904523b3223ec227046a08c4757439785aa0b6474c430587620fd4856430385220b7e11c821685b7031c0bf87e882331a0c266410d821a181c1cb850f0d8e180436180f70aea27bc56a80ab1452195c15e866b061e166c4d983570d66205440d87570e9a1e1c16d8303060a08243458185045204642d684d309aa135c2dc8fc920fa2afc3ed81f108fa1a0c38382df099643dc3f24343a23e47ca16dc30f04160c0a086d00101ee181c16d810d0dc6153c3de90fd09ed043616d810d02c63cec1af896085b703dc055866b021a181c932881510261d343c38fdd205a49040b183430e2a256c27f894d05b619021a1c6c70e2a25c216dc6310c46082418785ad1f9207c42de410d81560e5c287892501ee19ac47088ed021a4994487410d861e0af407b86c7125e195c30389010cd61a74190881510261d343c38fdd04121a2c82085ad09b2119c7e481f105b60b7c08691890685161e0bb817918f1031e6fc80c68b0336bc6fd819119e9158e2b1819b031e066466f456381de06340c58ce0801709fc005410f8936043c0c58cea8937380c0878d0a800b0f5c002443989aa1ed488b4437816e02aa041c413010610da155c39f005d097e10583b3087102e616188f70e7a1b0c49f80ab0c861ccc39e80b904be46cc47691f10ce20aec48d892508be41c4155890120ea24da171c5c107d21eac2c442b38c1e219a05cc0b91b9a1cf432187330d8a) (ReplayFast.packedGroup 6 0x27744c489d50afa407c8a847298b5a21da347c65703d10b4633a845f21761fcc3e1868f09aa195c16844578e522982168c53d0d1605cc16884568653117c15f81650651147628e89a48b6705942d9449d86be1272194c32924b122a60de9231018d21de83a916e907b1c5404d47f9842e169a394c0b71451026e1b686c70135199e33787f88c4f19bc5428a8d0ff227920e0c351038114764cd80b7139113d627a8a048a2326bc4d680b7131d026e1b686c50135142e90b80aa89eb204c36a9150875b41ec54a41c1869a265a04dc09b159e296421b8a2681370db404d8b0f013629d404d81c1147e0d1c1b190f905820eb48708ae8875b194c19e9151058219f419e88010e523d3c2be89b6813707041b18347013620f41b18347086e484c33a8fcb10263f74529911714c20d8c4d0900b0156292c3298292813728f450c833d0cea189c51289970c2641141268f5b102e026c27a41c18cce14445878a7303c202dc160834d075a2b9c28e8e771e0205fc0be8cc11b323c74914850b25860702288c51114ea144419e82c10cfa02ac32990f915ca4544394c8011ff6201c346845f2211144633e87290156194c85f8a5314c2419428e88130daa41dc288483d886e29ca3fcc45f02ca16cc88b472985820cf4394834d0b9a4b82333c66714790a36305828c8ccf28fc3338a1120ca204c7ee86d5222e285428e907b1436439c50746678cea0cf40558653217e2894309920b0bfe13d6514851d20f6288a1b6c92f001f003c3618666803b05940b585cf09ed003e333801d063a2bbc5618af115aa117c1b68aed001e1f744f9400f8ad61a3422f8a2b001e4ad21b6caf1063a2b54454836d0ade19fc5578455205a21dc4f944559f46115417c416b8d4220047fd816509ee13d42ee86311fb100760b58af114c60cf4333852920f6445400e8aef0ca61a8440487d51f7e2b0c5768aaf0ff216b4883927a803b00740b5c16b15dd08463058213085500763338aef0f6614a483d836715ba00745618a6315e227cc5768aaf222a478440487d5107a3f1200ec52920f608444ed89f513c2261400e89d2842314a483d89b914c62bc45159115042121de3de923a90d711b47bb46678e2a21da24ed21b0939176e471848d0ccd16ce15f865706531a4c2ed42a98c7e16ca0b5ca6315aa05945618af114c62b543378653067a117c15489f302d613d454787bd101641547b08aea8553117c19e82bf1eea0aa4194483d840e0c5a353c56b0d4d156e329920322a1115e2ad8456906f20dc0b981771ae120de6ad817d1c0920b69478bbc8e13190c8ec4215842a474a37ec7090dfa326c0b78c7e905741ec052808d204d1fa606587e8850b0a041428eac904738a476d8f01010e34aa2cdc0bf038512ae6cd8181198508b668f80871d9508ae6568d8302ea385a08fc22d023e3a741158ecc83e707cc577418b8956062c73b423384761ccc18f411f8466047a282c0030726166a049c26301251186230850485cb16d4172826e8eab00cc0188c7c8b6718dc32586490b6506660cc8d331bca065c719419990d633ec0cc8ce88e5745d496f4289851237fc73a81991b8113ce279872b1bc6065c698472b8332066c673412182420fbc0cc8cea8c2b1a542f287970002383464645a38e56094c92444f399f238c40ce8db28243066c1f74087810e066c09044ab831622aa1f7cd351c6a065c6f3419587de08f20c9c27d044a1d220c7c193031e2bea0c9ce35032a33f20c5c18b032636da0c5c18f0316379a144d0ef0ea9035641b88230b461074800883d126a245c416882b11d6247c469867508be18541ab8fcb102e2054409873f0f463f747258e911e5a3c74279814906be1774466811b031a0a24255828b01aa089446e48b19a6a379c0c88e76906f168c411883d106d208e41185a310ef21dc57746b1a5661ac2411c41d0e2a14c23d9c7b310461ecc19e833f13b51636302858c911b292454880b7144120de41b8aee807b00f4533895506b2285a122c385048a0c7a2d1c6c90b46223444148ad86ae45d446948ab9c0606646e245a38b4614b2453c149027637c22d1c5a30d91228603d88a0914b0d641a988e6914701ec18f4895859a193a447c88f112922860398458913f100c22843a7874e114244ed07911c224fc19d88f6913301dc864489589fe44044c0488f89fe0d341ac89568eaf052c3ab46898cd6478c344488d8c0e1142445cf0b1cde14e4783488391063a42442c255005d220e79585391e59220671a8d9902ea3302368c6d101551f5e69e8ee31dee3b243eb8dec8da323dc36888ec804313fc4a38957129a25fc1a4802090fb02841554879948e02dc50f46e98dd2240243bcaf314c602dc515417b82f635bc65081751c0520de49a88eb016e23d22dbc5b71535126e41b8353093521d66648da302ea390a439c87310ab215413e828118dd215642a8c7090e71a740ba886d90da09f41408cee90db33d413f8e068d3b1a746be827f19a505ee0bd8d5902e232120bdc17b02de3252435c19b033a36d2432c00307b60f3c62c483792ae0d444a3478994c226cc2be8a288baf17fc21f85d68ca33f7c7f086a289370d6c4d0443192b610fc4b04405880a02fa056c5a701590a5614a8f7a885b17ac2f0842d08fe10c21dcc915122223cc05b88e8845f1e241dc410f821e))) (q (q (ReplayFast.packedGroup 6 0x14842e2845101d6031c2d992310372037c1b482b1003104264188bbc8017003c29085c50a2e1aa4355845101d6002c96181090906076c0f7837b06c60d7c00c859a83df1a541c292f71e76008c045800104e20ba47cf41db86ea0e0442e41098b8a002c961800f0a4211a428b86a90d561a5422880eb0312042408e838506c60d7c0da80190b361234000865d0d0612fc30f916500ea01cc037821d022e00a43c281c703aa05cc6d88cf71c3638443f48e0883ab3ba46ec8ed509f2349200cc0ab0952006436e411d8a4211a428b8695035e023697b8f3b01161bcc046800121da17dc32786830c3d04261ba838103de06e4918815a8017003c29085c50a2e1aac075800b09a612cc2a5848308fe031c3af81ad035e0e04383871508a2042419c86dd21da09bc0ea87b08213031c0e28451045604740ba80ab09521b7432b866b062a076c00686870fe61fec7a086d70a7a1ac2005c00f0a42171423485170d520afc005810d06be0e144078f3f0352488c321849900c21332005c00f0a42171415f845101d6002c2d98385015612a436e8363003319ac19c81db016e265a005c00f0a42171428b86a908d20afc355845101d606b40d481af0212123400583390dba43b413784df0b022862005c1dd022e03f401481af035206b434a852108a2062400c85f305ae1c1c08c90ed043e1a741168745079a002c33382310296189c01b80311969002e773826d00160f8c26c86b4845b1a742c3822d0cce052c1f186b50a2a135c31342d79f1e30845d08b471ea20c2c0434109801e1484228849f02120ce436e82d70f624a641cb410988a208ac3aa811d02ea17cc11880ab0dba0c54187810902ca28a215fc45101d60c241ba8381018e16cc083908d015612a440786570dba0ce415f80b705ba1d2c7a090ca8d3b3bac6ed8d270fd23af2345c171197119767d28894897b353c0b98d6083df21740dc8129098212f426191c1063e193c79d82410cba1bcc0f787fc872f0ce426f83970b0226321cbc39709be21b40bb869c872f1a2c14083971aea0b4c6c2468b8d160b541698cca8d1733c40bb8cce8ccf348c6eb87e91d71189e3a481930c1f0a0468745c5801e1484075873a83ab137c2c08873131905d67118d8d02ea32da084cd511b5a389408483dd03a9166e252859a8b6f05dc6af45b38b661e9c0b9817f192116ce65b8e2302e239aa0f3c1e703d5166e3d08e6a8a0b04bc28244f98fd23aea254c5b715e51296252817302fa3552252cdfd02ee35a21b4c36915960cca24aca0710ee02aa16cc46925b246e2075c00f0d0214ac1b380eb037a48c416c80c688c748c4221c483099511061ee86e087cf385c6c1816f1cc10f26668816f19e50ede89089f281d70dec00786c50d860e041c183c9009a04ac91881a5001e1c7c340852b0d8217b4199889d01d60edc272851f04423bfc76c8d29010e389a075c00f08d21a0429586c10bda0ccc2f591ed03be17a428b83e701d6120421683c70de60ba43fe43e7801e1a0429586c10bd647b428b846921861a5c803800f23661c7c2e0877d0a561a0436085ed066622744114277819609da116ce17045a3b9a1e4c1df001e1a04295871f236611a48c584cb07ce0f14013859a876f11a42e28494875b489c68c43739c52364c0ba8cbc85a3123c168432985d2487218ec1751b21002e68f8dcf00163ac2168c155210d04767708d7e816b40ac972400f801e02ac05a8607016a047416886c3036614dc296853708a23c2418e83290a7e1f0c7a08a0515410ca60b98e42863b03dc4f6833914b9003e05a86c7001d06ce8a98aa0823b02ac05a86c3107a0ca408e82d1063a06cc2db81b3087227c2194c0b50d8602ac41e853705a214b405a811d063a11440d980f714ea0ce4313843f1e1106ce309874f03650c7630380b4836713540d98a8885a34bc405a41e989aa07a208ec0b50d86279c41e811d015619bc32b8715063a0b441948a52863b19bc22f84ef14aa22d419c85b286231354055411d816a4bc455340b5816a27ac05a8a07016a0c4441e811d063a0dcc88b87b90f4602ac0388a0086e727bc055865309aa418c81c89e2863b0d9c56e852913de445c3dc87bd0f0e202c86780ab13f6194c8388fb523ea278a189cf090a7239c208ec0b513cd02667da80990fea173c7d540b5816a2b3418880b51542047487988011ff64b9438a8a58823b2afc1b3852915ba2b2451390f3100e1e1c3a680ab063a2964187820906e63b442d681f10f262b1a05ac3111176047418980b514e641e433380aa816b0eb4571883d0a6e14a458180ab0766183c26a80b515fa18b42288a99087e0edc1e48f24875b0d9c7f88adc862720f418991170f721e8c3c383ad160601c405543ad8156195c8b892cb1f690c4e18e8ae2823b20f418888bb119a04748798801100e3fec88b8787118d0476879880710161b5c3c387a30e9a20243ea865b06ce06242948add015619bc26a90630a7614f434581e9075a110422181d106260ecc7e284a50952011c231811d0e1a13e480248cd907a43cc4008ffb222e201c3c3831d118f196c05584d503d228a245dcab90cb620f487988070f0e22ea460c5ad075e169453748bd8ca644721a1c3ff068522ee05584d503d22892188c311107922d652a925b155122ce07f851a915710fc54c4877a0f2) (ReplayFast.packedGroup 6 0x47400742558016008631780ef001644a40104249a3820292115c00b049212c425984e709ca07cc34b86bb0d7a18bc8d483850ec208ac3ef8489090e109c843424983e61a5c34086bb0d7a0e1412492310fbe056c212851684930394005862f08d213347c6822b001641e444587788457002c0778517084a0a9c01041f3801614ca095c12b075907be234918b0762132a0f5c2491146172a0edd20d0a2d050e0a183e6835706ac1368dd705fe3ae20eac3ab0cca12620e8c8a1022d071e40e8bb8837314444ce41b188d2118a0d5c26d05fa0bec6e341758af2215c6ea41538a3a27320a2ceed1c3a05e46594087844a021a062c66b0cee03120a1c4bd02fa37da09bc469099904ae13e860e823f3b9c3338ece82170c4c78640eba146137c0f5405d821606ac0b98d4c80674a442808b6b0425003e0378175088214e4007810b023e0aba007ce5d1ac600cc157400b801e002c8f7800b0a1e0172046d29902a501760f7800b0752003a005c00b01d6017404640cf99760c74713405d83c20172062c673146d017600580eb00ba0232042c30d098d017602e800b001e14842af87b50fbe48c47e08085037a06ec264863d0d064b0c3f7805b0536469202ec05d001603ac046d0510d91017600785210016138c2b340199b3e05bc71e400b801e00642ac80eb0d921aa402e800b011a156400780c72462120c0dd81db0991017620f92470fc6493c2c78023022e185a00cc08d018a002c00c837911510066062805d0d8e023400580eb019e031c45485b309060d8c09582d70c0e0062095c1450256380c0bc8ca0819f0314046800b06be203c1c2908d02f50316046800b018a033a095c1450a7205cc72440cf80160234964805d019e0d8c04687150d8e03ac918859b0c0e054a067c00f011a002c1c281bd0252050a02ec715011a002c09b805d018b0de415881b880bb003c02e8137246204a407586c90aaa14dc046800b093e06240a180c5019e0e141b181b109be158c2cd81d11b9a11f409581d904561c9c1ef87ad038e136c0198da683a3003c234859b0ac6031424f8189093218d433284c723aa11f409581d904561c9c1ef87ad038e136c01980371b3904ae055907900de46c41f3411f806600dc6b3410b8b6e37d2067c00f0016023402e804d025604a409b8143246203ac36485550a6e07441b181b10216108c234848b019e047c30287f7074609c412c802e823f01848fd85c0819f162c0f9811f006600d406781731a95042e00580eb011a1b242aa805d009a003c0949231026e050c0e881b10ac60d8c0628537093e06248b48469093218d433284c7023e0fa442d889900fe088408581d903aa1c9c0e383d702ea0f740b98e38838f1eb436f84db008e010c68a410ba2d2031408581c70aea1b6c370872f1cb634e472a411f8ac60314007849f0312047c0f981d903aa1c9c3d6822b07be1b7c26d80431a4e05f466b422b906e1c0471541f3821612520eac4a50f4107460df85132585071e0e38e8707b239ea0e3c3dd07ae39f20dccbff037d050e1ba91c1063e06fc12080890ffa094c5ff413780ba02340058136818b031438d8142826f48c40bd40ff8f560754215807707190176046805d00164b2202ec0ff06ea0de41b1800f0016023407586c90aaa132429b81bb1f821a0c83c80c7001e06e424f8189091a017408b802b004645241e2405d80f60172037c06f1cd9033e01980351ae501760678079026e172410e877d00b906e6736868b1c49017602e81d90e4e1eb426d83dd0371017664c877b1cc239cc747803100b903fe00581bd011b03fc2ae800f01d60dec36486ab0d521a5423486070119054e00c83b681ff07440d2837b0016486c007812b089603ac2ae86c90d521aac34a838308d203fc2ce847f02a6193c1668333072213c207fc0eb0aba1b24303800f08d2074491886a906f6002c24c80ff021a3cfc0308fa081ff157407586c90c0e0dec94c855d03be03ac364860703a248c4354800f08d212641f581a502560dec005921b07060dcc7bc879704de179412a82591b9a03fc25383a3038e1ad40f984aa838f071c43a41d5880a10aa0e8c0eb0aba1b24355837b0016181c0ef838303863de4876879e838f006489041439cca050c0a38d6a83730f6478141b59cd238840b78d8a828b39c429c8f0c81ff070c09580ff005d047608e8d63028a39b20bac3dd07ae3c1208ec1490282363a037d1dd1c49002e005800f0a4203ac0c481750b8a145c1db845125861a5435586a908d204741bd836306be0de40da83750b360b5c2b18483091a000432e8683097e187c383916500ea01cc037821d022e161c0ea80290f0a071c40681d102e638fc72283e11c3504760ba85c52586003c290845100160edc075811d037248c42cd411d8a42145c35486ab023905d6005800f0a4203ac2e28517076e114434a86ab0d5216cc0e281a9035e07741c0838302ea488c412802905ae08ac2b7868305a108ae29f87c31e8208ac2c082970a6a0afa16bcaef13ee274c05b89da857f14fc3e18f4104561e4450592d10d6e44ea115c9d913a228144eb4175845605d2116ca05015508ae3d886b302ee206a0f7c0eb0d91076e0708f8c8017003c29085c508d2145c354869500160de41c181db258603940dc80a51e760004261878a83b7002c1c18379001e)) (q (ReplayFast.packedGroup 6 0x38c37b82cf02962194001803706f2499c1588bcf183e310c8508007024e1372002c111020a4aac04f80030726048c241814b01c61bdc1348e9508960ab409392670009038e32582ef01c5048e1bf809e8223005c007809f0c9609140844105802e027c02e864b06fe3e6c4d3877711c10176325800f00ba09a417a40e391c2499c4a4409f8002041400b85e90be2027c0aa92ab01c641a41c081af035a0a8c088801724ce003c94987a881c704142da8483013e005c2f492ab06f60e04364810500060e4c0aa85f10ade15cc2b880e3089e1c440d683cb0546087c1fb9177049604449338201001d04462b78573043e1d6460f409f802e027c0f281058002056c0889257002e192432585730b6a038c1a087cf020a07b429486c88223005c04f801702b64aac07dd2570246219400180370ade1b2435e909f125a0904399825b24ce2de46078bcf18862fe40a080070325027e12486c8802f15642aa8016811306947d840178aba005a002c00318c2001459a4017802e150c08492ab24ce31b200bc15b0a86044400b92310a26022404f837f0b61027e00b808903ca48c432582ef0296036407d814d054e14dc0018037072615bc2b98571013e08040e392ab07ee499c10d83cb18ce4a7c093849f0dc1071e918864b05de08040a680fb013e052c06c82a70a6e000c1c9856f0ae615c414d92ab07ee0c2c1e5849f04364a7c136826b038d07962f885e3254904462a185370be215b42f1856f0ae6005408885c106fe3a140938513044d04460ad85f10bc609c495181112556499c5e78bb3172a079460f41118be2178c13882350402150c324863f0996005429b8003072615bc2b8829b25560c2c11380a101460fb4088857b257908d62b68573040a144c0f942278c9218fc2658265054e000c01b856f0ae24b0c0dd810f079649bc5c986e112ba20845a84127824e08d41148be6824f307c1138bf8813f16d410092a900fe027c1f640f380060e4c0798127047d012602482ad0ec503660038bc501b22ee2132c77504c9052e0a58585178d0126024804316990a9e00183d707b2316a0c8c19103b10a6e5fe8b9d02e62ee2140c63f0c920a0484982979ea2131a140d28d0c7e19242b7857109964c0c5c9862f021e2592136c003006e1d24371823111b1052e0a58149177509ae94f8003006e001c3708c6484cb2f1c09f8b7c84b720b49478b9702ee2d72084c83102122c640bc8b96848b0dfc13482ee84570b9c1c2406780d2019c93641b595de1be43e6414386aa0d3c50b408d811a437427f411d8cd21c22072c0ab09aa25a2046c4ff1186255a02ac415092d003e00792c5001e023434d86ad1e76095c19a8643021a0de402a8fd700de01e48c94055801e0234356800b1e760dec1ba80550285023600789a30d9101be247908680bb22dc8298b1880ab43dc12a40218d861b32007c02105720ac4007805506f2002c074923120164bc43648525018203bc132405580420e0c00780210016015406386c30a4a1aec83c882d01c901560078021018e1f7c00582b104d20de41bf86c91ed64a4c2cd86dd076e12a419c849b0c710086007800b00aa04740e7805d2016008202ec055023a003c005808d0a4a17bc317800906ea1b0c037805c811b01540ab811d001e0dd43ef91ab0d92166c7b5808c82af01ec03e831e80df02ac83c81b502ae01bc14089b909aa26c20abc3c91a05047602a811d0702055c1ba8244823b0e0406340558456096c135837b0d86038c1b8800b0c5e254402a811c84d7003c115825b0a4a1a6413584fd06f61b0c35d800b04de168c8ad84df023909ae00785e525a90996055894d12e225fc4ad896912c2195c88e425b849208aa12ac70b1299092635e83848457003c97886c883eb10c44b8405d80ba39740fa8d7e83e701d403c926a83db21f428b40e981d2017a0eac94712f20cdc4ab41cf81c64ac2007c00b001e14ba072c26b01ca16e48b2881f04c9003e005800f12a23fe41c1837b0702075425684b1095e12cc3e7806301c603740f986c30d76073c2b7878d215216ac33283c703da002413785e52402373445941d5801e0e041bd838303e61a5c34086c30d7608ac0ea800b029e2544918815b001604b401491d70cca081413741d58456002c34b81d522b2037482e85a304dd075611586810d2e0924004800b1ff2254412a825b0b9607542cf813683ab3fe42d584bb0782075428b871884b724f488242558ade055484381170cca00a42e58217220909260058951039d08ae005844f01c60dc41158517014a009c242422b8016038c1b8822b0c5e002407189510492079c10b4249889e1a047fc89510b5645ec25d81d50b9501560f380548457002c4a8862f039f096c10e811d801641e40d584fe801f002c00786c30a6500ce05584ff130202dc4ab4021a11a008c124400f801e11a43da80c70a2e48c4241848f0d921a5c34084cd0a0a421c1e388a1091a088c2478fa50651003e005822b06fe0dd400784b303e61aec010400f84560dd41bf846900161b2434b86810d7618bc00787df055248c48468fa5099a03bc01480230cca1244922803308a2002c83c888b12e100ce05186631f1a073a007c00b0c5e11a424f85170832108c20f856304aa01349188151098247242cd81d50f0616ac2e083f7014600cc03f822120f2) (ReplayFast.packedGroup 6 0x632120ce031c5205f40bf8d59192a3ec4317810e8283050425c90de847f176490842398016250211ac26f0f2e17942d14219843233aa117ce4b0a9a3902009c1650026153c31486310f7a1e3c2ee85d50edd08361a68677082102c637786e5041a02c20f7c12d03dd08a633484e7022a0b62113c31115e1086e160824d100a188c0b38f371f5a20043b68fbb0f7a173c80e4141828240fa109c239042501ae2a2854100d504368bc810c835707242b3405398ee014c427412b8436089c0bc8e0f1b5e33d43f48e06823f013c08f81ab1095047e0958381023d089e6538c8718e21fa4651421b995e05e470c421389be1582108c259110906366b78cdb031a3562059c0cd086602ca0fdc18b214a019a0f6c1ed11aa1c0c47c41ed8dce239c1a888d083cb48a47cd41d98ce2450a0e4c6c700d5071e0b186fe80df0d6c35c4001800201ba08ec001023906d600090868337000422a4193800208420c8c00122c9063e0008212830f000439640578002015a0c1c001078d05ae000857e82b700048e6414d80020be20a5c0012535051e000913e828300048eb413b80024692097c0011f49049e00085f682470004327411182c64902084c33d0ec904161c9840e80d7144c0354103867a05aa071d0f712fd01ae362806a812f17fc480406b8a12025c362850900d6038c587850b14e5038e06c80ab0ca6038c073c33d00d9038e52585ff01c5036607380aa80db45444008ffb003901ae035848d00da03644bf9001020626044ad894d015613fc4a386570525040e16190c706ea3e6a07dc5370a4220f2068c027005a101c1f2406d80da14240c48ae315322c3c1fe80d080db01ac2a1848d0a1201b204fc34b21c101b604f8a8900da2b9204fc0fb0156027c54d40fb82c60e4c1fe85ff09ee1eec3de8795101645343789146800f18c400340f5a302445a04fc66b0ca63d34842406b8d8a14240358097924a240404f893e80d702ac0358537001620f43349059020e025c5878a3d016e1f7453940978156142406c80e7012e2a6c079ca23016e292a073c45715c9025e329907710161c5c4008f4f1ff6201c3c388090f2a17fc0c4853709f6038c19e816522da20440c3818308ce11941278251012e18a412381d90e461b2c4648fe3110d038e53a8fe314a503663ee800a80d714240358ae3127e2a641fe80d10d8a2c3a068c97f02c644f2035c50900d6249448086c5013f25047f2890e80d714240358a8900da1b14572406d8156194c335923720ed01ae362806b12b626047f2896080d702ac329806b153642143358f4c80d7058c055865320ee20047fd908524822aea033c067031e380c0cd8d0a80cf063c73b405d8e6a23e2024c613121d011e961810f0266461409a40418276064201bc4610a0500162898004802f4aec0e4400380f6000a00ac1031f35001e33c87a4800b180c226400380fa0c12000c017009200149558c6b000e0e0c000800518160f4c933800307b6001c00280370c7e17a42b6856f0d9245bc1c0837b183a30f43608c2d24ae154c19f8015172249bc15b4007800a2f2400380490c8a00141548a71093e019c0288865009a00540278041000a000c01b8b9117ea3154635813b04520e1c2c8822f0da5001e00b8049000a000c01b83931792001c1e98159008e31ac1ed805d084e10bc1f8831b01ce127c03f8bad044201ac5c88045027641fc07a406b800a12cc634405d802e012402e83f100da491c2da405d800a005c1e9800518ba05640238c6b179201242b6856f013e31a492b8c5500d610fc02e890a80d7000c1c3800518ba31ac1ed8007072a1dc43c0879d0dd6111c2198b5325862eb40358b2e813f001463582f11255011e0028bc9000e000c01b856d0ade457c7ac83f52162302c84a823d044230745fa8147008e0abc0028003079e0f5c62a812f18b9017600282f08093005c002854918d1005e32282a9000b00040248005002e192431f855700d246843e384830c9601741c08f9b001d01260008005013e01240338051009a18fc324856d0ade1f1c5388b931136224444985af18d9012602e8005003e01243f1810880bb00142b6856f108220fc417883300ba194c867866d0b5e134c901405d8e86019c028804d0ada15bc414883f105e20cc2d781fa8093027c00280670c96005c2418049001e3e6c02e80fa8093012c02880670ada15bc41f882f106601244134017802e001204fc559000a012c02885430c9218fc3e38067009a15b42b785551726226c448889310fe01262d782da802f1d0c0338051009a15b42b78897115e22e430d81fa800b00040248005002e0342024c0010b6a001400b863f0bd2036400b809f0c9618dc32480050c7e469c24180490bd24a3407186c90d820d9c1b083750369038e002928d013e005c31f864905020a5c1b6409f8002027c00280170c7e17a406cc8df0d91027e00b8005013e0004068c63f0bd24364364409f8be2178c13a809f213e000402480050ada192c0718f9b05ee18dc31f864900060e4c32280d100fa15bc2b88017070a1b241b3831714d60f145bb929f068a03642c3825b24ce03cc5d940e3800a005c31f85e900021b241ba86c08093039c024409f8ada15bc84f82430b8e0fd40ad4049800a005c20f882b0a2d001604f83830222027c00281052556048c241812f0092)))) (q (q (q (ReplayFast.packedGroup 6 0x220206ac971012224bc31786fd12a23fe40a786ed21a502fe1f7862f110102467d8818b00be03741f740758492005649786970d0201844b8807504f61b0c2348091017e0354007814d028e0b1416381430dea38840788d53030205f47198c8f057e29ac0e7801481e338847d880f11bf603bc0bf8a6b191d03c6074844f05c9035605f806112e201d413d80d50182456403981fa81ab1a0405f86c100c225c42348067070625447fc8797025607e494b40c588d2132c26884e5078902fe1b086bd017d0056234866912a23fe40628517002a139c31d847f20d20a0c11187d0802b19a424c839f002903160fc81db092d02fe340807504f6018404884690d8625c434b80bf0f6619a40a3816b058e07bc0628229078a04b401380c3052d03161bc861910ce0dec1ba82ed04de041c535818c817f25c437a8e2881230244940409f88d23ec4221409180c20dec1b086810a4a47e483d86c305e606c43d9836112e224bc2288e290b36058436e40758122149403a806112e21a0434b892f001e11a40a3814d05762b54515809f14c502462e989b880eb1b0c5784061925e46cc4dc91b30bbe002c34b86810d8614ac0a38fc723320d9c57885471456298c105833d06923ae2003c25f02360ecc0034047838606f406e80be807311bc165812280031c54000402180162492000c00101ee1b1c36180ab030a13fc30680390b5e195401087250d1226cc385910f13dd008600080f7018a13fc01c86c70d86061480080ab01ee183427f860700423f2c40b88130faa3f7483982d8807303dc086860712ea2b6c54983590a9e0ff43de84f702c624da000c1690d2a198402384690d06048c165809d021a181c000837503d6423401c823b0cbe0f041544039a382055c23493130072416403081188003043402386950cc211a434181230592027400082051fad0006086804701aa3cf434a866108d21a0c091809d0d8e01d403c800101e202442f6810f06660b2c1af84530735043e086804701aa01d4341809d0d2a3cf403c800100fa03c404886c70c0e116c33085a100c2416425b84af0e2a0b344a8810f0ac604e40fa87d681231a54330804708d21a0c09182cb0592043430381912442129c030826320b2049c19984b7095e02441af837b021e05ec46740f186ba097410a40d58d2a1984234868302460b2c164809d0c0e17842f386ab0aee035403c81b501e20184910835d042903562e591052002085a023c661021a1b1c36180471e7a178418c91cf06624004321837b01aa1f4c89c87f8808f1c5479d86c30d8e14c48bc91cf0d560434303837906f6114484185a9040a011c0f988cf03ea166a16cc9a911a640444a342d7887e10d47fa853a85a305dc73842cd8c1218bc30a42bf9bf605dc6b242b9806a1d5a15bc7530e390abe1ac911a855b0d7488782b1007e18bc11a424f8a8615642ae8555035504ee031813a8133194c04c401f803e093a155c01f08ed084600f821081a3007c06842a9803e13c2153c01f0769015600f80548547007c28f419b803e066a01bc01f006d0a6600f887c81ab007c06a4293803e1f6a00ac01f00290a3600f851a8507007c1554187803e061a10cc01f051907e600f8f88800b007c00241b7803e06da0f1c01f074106ee00f847a835f007c23c419d803e11ca095c01f22ed048600f845c823f007c22440fb803e111203fc01f087901a600f842880cb007c20e4063803e1002028c01f082900be00f802e809f007c03f404d9e3614e478b404b8cb641bc4ad401f803e1b0c031401f803e048441d8849112e2314444800b0096232c33a90651026218c3ee86d510de4794160833d069a1732025c04b00a201a40328889009a08640908849003e013c4be81f91172218c76383010416415c1b7885080cb03ec032883b0532002c1bd90c681f70a64032835f255a0a62032c06510de232c21b886280cb20ec14c800b0242013c025804d0d7a01941c183810d86431c14e811f118a20ec19e886e80cb0a64025804d2395007e0908849003e0784025801f0a420a0a00fc01f0242012c026806323962122031c1211076212405588cb0016218c05b87dd10dd007e032883b00c6078c005819d01f61f7429581af00960714090804f003e01341c18381053a0abc30380a502560a9c1f186b510a6190443d419d80ca018c0f180fb0a561b2207dc06500c60a4c0f14069833a048441d884901f60484424819d00d215943db406986f620ec031804b009a01a414c81bb01f6116214cc12110910676031806908b104860328063031206740f1804b009a03bc09086bd04930924364419d833a0484025804d055907e644b82a3111106762a881218096013408782b70532012c026837b02420aa46db829900a2012c0ce81f8856f014402682990992225a14cc18900960134087806300ca0a62157c06500c601340f1818900960e0c08f42ad8a860a1a154c051009a3c4c6f384a11e350a9e42f884d069221a2151c3b311710a6e3098342852f0dec087429386f6486a141c04d03750a0633d859684db19c42ad426b801623b2127c24f11c509a619e87c123c90996301858884b7058419c8e2883df01dc03d807d03dd094649288f712820a0c480424f87460842125c0dd00bd092636192f10a65091e70c8dd1032e3482122c7bb102e3db20c6c10f1f62) (ReplayFast.packedGroup 6 0x1ba4497400386f607840e280430016047400180470a4e016403b807d1206241c48288fb09ea0cec79d88f080fb002c49780871e7601f2043c087122624241dc88e9115a1882043caf50c821f144938a97128501f647289450bae245203bc00b00ed016630381e100061b22023c00303c21b2430380030086002c1c0837b03c207743688059008d01de3688059835e0002023c11d101e06bc08b85170231011602288ec80070dec00180470d020dec2958add0006009c06240478a5646cc023404386f6000c021852b23662b7434080c5004e011a021c0590085004e0e0801280b3181c34a837b00060e0c0ef860921da0164052808b032209c4100861f011e0a8a02cc609070642ac7aa866907023de42f2826f04b2080410182a300b2044c2468121077a0a3202cc617073a049a02bc8791515010e0f086c8800701640d281a70706015c00181a90702053c14e88d300161f744d0818900ee4a040a9807d008501de0a789a111a6062404385c300ed021e0a78043069a26dc0b2807d9c160bec70f4043932205940218cfc80ef053c0548ebf1a5638a40438eda8087382c70a8225008501660d281a70706015c14e8003035207740a788d300160e0403b4057834e06a41c181df00ae137c03e8add00b2087a03ec05709be000c0d381e1070607740ef807d043e085c11d80b103da002c0a182ed0c8e193403b8091215e0b942c184a70e6e052a058c333101e17b413184a7026101f626f805983ce09ba02bc1a7034a00fa001c38101d6002c0ee800300ed010e06580b10e820162001c1a5034e0e0c001829d01d6002c3ee81a900860aac02b86c300fa033c0a9c9a102ca26ca03ec29d1c1e21b471089a1067a271202bce3500161f74155829d019e26840b28991136e02dc4da4043834e06a478e80eb001613143408003034e1f740d281a90706010c02b8ecf1c1e05e46534057853a12d402b90570371015e02b886d04fe21540bc8d2280af381c75c81791945010e075800b0d0642bc340863d00ae000c0d281a707060a7430f818e800703ac005815300061c4c857400382a6069c075800b034a06a40f0846900060bbc1628043096e01f424182ec80fb002c01f86fb24422b742f084210d91010e0ee81df0352054c075800b08d2000c177807d047a0e0c0d281a7059e34d476f8ef51d4a3c7c78d804301960ae203ec46900fa13949668704800708dc26f8f810546000c96640eb81d60e040a9c1a70352077477a8f0102a6047403bc07703c9054e16782d524623662075c1530702069c0d281a90706077c69a8edf1dea3c0402180cb007e137c752826f0b0600d416981e701d6047410f8f1f215e1d5c91084b71e35054e0d381a503520e0c14e80cf11a5053e1428d1704fa34720a2c5f504c609841464143847608dc177405d914a017209fc5ad013104e62d780988257003c467412784de0a4c102411d8016238208ccf0f1b520b5477d411586f63cea087c24f0d9104363f38f3e81ff0624120818d02de0b42026c04d1ced014e235869906fa180c02940f19eea20047fd816c80ab19a4435860b0cd242ac07882590422044c02a40f18c1642ac1388275040202840518051036d03be362892e80eb16ac1e185a6807b00f403a40cf9d8a3b7c13f8d3480b7016c06740e9801a1fb206ec65514750106064804080c301841b640398d3600e203bc6470239000e03b8002819f2ffc07f401d867a007205dcae314e60e6455c40a993420cf40a9408f88d213941df8118808b05d40874031825a04cc23a810103050036018800d008a023c78e800d0062011404780a91c95023e0d6808e815300340188045001602a4167808f035a37cc1c1838101e1023e00592c30c16023a054d2c30c1648b4047c7df17fe0ac411590d481130c5c5ff405f833a051a022c62f001900c600692b90c5d00363da800d035a03ba006c7b506f6022406787b5001a00c471980e9008a023c8ac829f0c3a223a022d2f30f6900c61c187b4801b037405d80dd00be324c05480311f6236d406e815500be15947208537008a04fc006823d032a0fa471d8e3d081a0e1c2508416801b39047098e4d001a09ec8ac40bb852202ec012830281df392c044c7b506f6022206ac1c725ea2982044c0cf0f6a03740aa80ef01120354005811700460e0c11a80ba81df2cc40bc8c2e81ab0b3c08680ef01aa0a44109410d87021ed2077c7b50702033c08687b501120b3c1c180d5828a03bc06a81790fca3bfa087cec302ea379417f8ef2821b1ed4067800b01ba055408b8383004602ec422912a81df03bc64440f19dca133c77d40ef82f23772074c0dd02aa431c08b80230596422c05d40cf81d2033c40c8179190503a66ab8c93020e02540c080ce81ab32246558c93197e133c65940b387a202ca05fc063233d024616382ee80eb25c44978091001e01d48638017017e058452b8a170236375c0bc817702e6321c6a2844f1b7902fe4978e21017e18bc647817f030237ec1258d52817f24bc048800f00ea005c3348aef12e203bc0ae84f3017e113c0e782471f360bb4342864d1c6e373424c40bf925e02440078075002e36bc4b880ef02ba13cc09f8cf51c42323c01881811aa6066408a80e9091a41a47078e2d0ffe0f5c13b8e0705d624f2048c971125e024405f80d500ce25447fc814f0256)) (q (ReplayFast.packedGroup 6 0x14c076801701662b7430e808a8273007446740ed82324242045c957128e25e427f808d0116082c37d8ec4808b0e0c44184c701da3e32020c6d10026010407582b106fe0de49128f3f0fba0b7c7fe92310089048609080a8818f031c0244135a29602aa099c971016625a44b78979027225d207fca6f14a6298407a8a58816b02d419640ef80160122060cfb90075026641e804992361b4445f8099119e23dc34980c101de19f405589250ca60122077c09909fd030606088d30d8a24bc055815b01fe2402060c0ef121e026447b8133119e02bc29b834f04f6127c05584d509c2240483d86bd026a0a94060850d1a6504d613d922f0f96456414441338132233c47b8835107207344924099921e1b1449788bf013224e405584d5117a0e2c4808937207241d409f892481330d9c362892f117e2b7429480ab124a19bc26a809925961cc2098c0b711d9037682a909901b904ae051804e81cb19941d5858d0432124a034c60b2106095c39e80a106be078479f838502be01a2029c6c500a619fc56e812b01561b144b884ff016625844ab8653058204c48e880e520c6402c4ad4131815604c446741038206233a029c0ab0d8a1a5c029868123a21b0409588cf001e051c15d8131816625bc4ab80d50ca60cf47ba832b0ba2040a095c19b0255014e362897100a604640cd812b0d81014e05580b30ca61a3402984ff12c225bc4bc896912ae0b04043405392d2258426a88bd12f20e2c4ad805312e9049e19e88ce800f02c427f80b300ce01cc003803682430d5403341198c860d8479f41138ca619dc157400784161844003407188be40b43dc87a3013245c403888c0821f1b1453a80ab009a194c90c8a0514a50416912917506663cfc2f682630596129a080c0c91202246c07fc8bd121d03e65578aed1372097c56140f7809a0b040544057819600f401880b100e6074c01b40018002015a075c001021d02ee00080ba81d3000411340e38002487a070c00101c5037e00088aa81af00048b740d380021ca2067c00111390336000870e8197000457840c9800224fa05ec001140d02ce000897e8163000456640a9800228f203fc00115f901ce0008ab880cf00044e2405d80022c3a026c00114e500f60008ae2806f0004581403180022a62017c0010a2d008e03f9225006e0cbc2038409059600ba00bc0670316062401e80230cd2005c018868100e6200c360403d81a6019c0c4862f007a0c9c060403d856208d2011c067031218bc0c58fb1018e02a406f90170e56008c02e812d207e01ec01e824f1e3900f601e923d009902a603381890c5e062c7d880c701a60e1484b8023020202f479f832701c2017433481410356013401e40a58c5e0a543cb40918002145c27181c8806b3e041c7821d1efa3fdc77a822120ae06244588de71e2e3a947898edf12a204f401a85371e8d01ae3e5818a808313ac274811e803345e44a6400d80020064052854d0aa215240358537001a34247448e8d1c020f740208dc3098202447414041800200642a8806b0a9a3a242a48e8d07ba3804052849f0a6e07f200cc0010a9a15442a4806b0a42127c29b801902e603a43ef8e411c8e3ec41ee81491b6a3e6402040198002148403580a50a9a15442a485370032000424f852100d615242a8854d014a02c46ee88a71c4e035c29b80a88163003429b822f1e4e34ec3a3814901923ec46f580a990e21b6200cc00d093e13047d880190e8e0f44058816f1b4a02a466c40b187a2391c67d80a98292136c05987ae814b0004035800d000215440358521050e3ec43ef4091819a10cc1d2841a80bf138c0d581c90876041485340538a1a014a000c6c7000100b609782e902450096016802500bd023e3b6811b02c2072c0cf408b8c22093413d83210d1a13fc0468843108e2534160820b0cf6196c19d9131064a0754107876b0ed204f4118873f0faa440c1458595050203e406584a307aa471a043c45f0cde15ac31980708107003c0e58e7080fb0cfc4674077857a195c34886710236117c0ec87511fba08fc3f5402b826604d403c802b0052085c03a4057a43e2c3a01dc6a30d4a188c31285d100760caa024c2c10696117c3f88f6308be3f3a023c5fb126d007e13584fe80271b24000c0130002002c03e400180fa01dc00080470d5e007c0558607111a072c009800f0106011c2e1804900ad020e02380830b86015c0b18e3481070d641a98a0e80930dec8aa401f8002011c00f84ff008e44dc4098fdd00920004009800f2022170c0414077808e000400fc6af00650006009800100fa003c0dd401380ee007c0558047016e181c03e84ff25e24b8c0098a28803f4bc4531860700fa011c055808314960ff422886dd14a61904122829b0f2a05cc0b88f07082617f400f8a688107011c35780d880fb181c48080498092180403e8f5f000101f602386af0da1012636392f100ee011c357840b0092243c49b88f70086094449283fb0ad217f412287950f320ddc0414077a5e20002023c5930d8e49dc29b86c301ee29d4023800b001e282412d8980808f011c36180f70c12414400f8aff0bfa15a42058a751ebe2b940b2853700ee4a64158912b06c60dec22992c301fe260203bca3f138e1f243b583771575007e2ed86cf058e0dfc00f91ea80b3255c0578a52808f1b0c3038a9a8087) (ReplayFast.packedGroup 6 0x11c422880450c320dec1ba804702163bbc26984e5007e156c2d680ad0eb618ac3b98254808f033c43382ec808b0ea4292907b08a2034400a868125021a6406282f3019e00fc1bd810a807f12040a04027804e28a427f803f0a4e41ec24e80012366177c0558653000223b45118a19144a265c3538a34807f149c83d849d000228fc4768a2314320cf48a388011e8208b45124027804e28a201cc00120aa1a8456d85ff007100f60009055228e2b6c01cc005151100de4ad800512e900d600085fb222a00145754027804e13fa018c10f149500b60008969117a2582015c001135622f44d4402784d61f7402480270a6e026a013ca27145628948688001117a02aa011c3672501005e4f7833f12490036000804711c2246c487865b124a482400040058cca180c0eb83ab000a07fc00b8513001a11bc236805100c60844050842b074e1cf2006d075075600143328499002e144c0eb877f0062001400b851320ea0eac3328499001a0fd48d081d70efe07fc7b0802b0046009a015c51300c6106401c8049001e05ea013c005002e144c83a800d09da22841d581d70b7a064a00bc1d703fe08644274005820e3d8400690750b5a0eac0eb86650c5a00141fa83f307d216fc0728513005603f40168017044607c419a80270002012417080fe802f18f420c818f04ce0cd402480130016003c35f8ff9002d00160eb81ff20ea090c1d58665006a144c10c849302b204ac0024035a0ea075c12185c903fe00343168f610756199401a802d00c600ac2cc8117030e228406780490326003c6194035a0ea075c12185c9006319fc009402d825e00e434b80490a5a002c06a8bb08057075c0ff83ab0532074405f402793d627bc50080f513cd008e30c8012801b075c83a83ab0c0619940068023058602743bf82e31d2a051419a4023801a008c3218f5c80470eac234866500461264918869b20ea401c01c8123026e01ec16482650b32061a011c69b056a11a40eb90750486199427284e70efe013c341803902460b2407d81e3030e028c216875d0125003615a801320ea075c33283ab1ec200343bf84d3019e02ac2d680010bbe09b427f400d88d2429c24c80eb0d2e1a0401640078a560112000c0c90046009c02e80a9000e01cc01580b300021a04006834b06aa0134033836b054e003a000c001007a003408887bf0e42032c0e581630342029c057800900cd00ae00380730d02000401e800b236602a41538067009a033412680b4804f0034357801280470324000803d0152008c1af8367009a083402e4023819202a40068001019600f405981630396008c026835d06c2019c02e8677024a01ca011c0c9001a032c05981cb000200f40548321041a01741b280bb00cd0036362805d0156038c362805d001a008c05983590151008e006834701921b1402e800b015243d41ab8066801b001c064800d049e02a401180b306be3c72011c6c500ba04d44098fdd102a1e1c3a988170faa001c00680ab000200f48088031056a11a4271807f004602f4887809d00ce41cc01b40238412076496380d68003001c01a80730a32032c015805d004e02cc00080e1004609e413983f901be13fc33b806f06ba019a000c02b000100d6015805d004e02cc003847100e6184c27f83a90cee0d6479a80cb102e20543cc87530a0e17d42f58403113e00c406f8e4320b643a478b80a7032e019c1bc835d054203dc183402b8056013401384ff000e0ea406586810a4a433403380b300e61d9c064402b800e00a61b09280804f0324005802700ba1f7407180aa804f0bcc003c0a9004e001c05987dd00160322013c027000300040554027800e02cc05883670d8a032c0138add0a5202ac074803d00e600a433e91170e621ee41d787870b4a1a3c2d680bd1f6a19547b0807e8053037c21c4027800e02cc03980b10d8a032c01b80e9004e40e416b8030804f02c4074803700e600f402b845f01a60aca003c189000e013401480aa800f00fc02e86c5000e00d41b540078312001c01f805d0162046c30c8067023206243628073005602bc02c8ceb018618ac013807480b3062435e852f21ee008a01fc0ab01c600fc01e80c900b2019c1ac80b10192058c040804d221e02f403b80aa80b30d6401e80b102c60e2201fc18900ca03840dd4035a21e003c064402989fe02cc19080b1000200a40b080c8805300a4033824d077602bc03940298696046c0048317014e081c0d182b721d5007e27f801f06aa00a48ac8044803f1b144dc801f135500a63628add005213fc01a801f13563fcc5594035955e26e46888aec805310ec7be8523043e0874806827104de00a491280790c1629ac046812d006a07d200fc43f15ba007c360810d0d02016401f8317056218bc95b405989fe02ac0468007187e194c02980af1a6a45640354053815626fc4d089a913620b0483d80871365007e2f6861d014a014c7d1801f1e0234d4057806713120cfc469401f80a617b47d1801f0c3a1b141aa81211312234c19f81150105014e052861d00a6268402c808d1a69014e052861d011a3c0469a80af00ce0cf4469404595ba1b1400b81bd037e014c8d988610d0204a49408bff0bc211a43cb811f09ca0214030805b01220112029c017037e03b402980c701b6190c0de8add01de3e6c0a882330111014e3ec8017802e))) (q (q (ReplayFast.packedGroup 5 0x2654d800515fd001e004900b002a00ac01180070092000400b80ab0ca600547dd880b0dae20047a78027051e42f452c4015802a008c00380490042005c00080ab0ca6009c4b8810914c5008e0008023002e02ac003802b005202ac00381008053194c39c8028805700840558007005a256a014d0bd036640c2011c021001211ac00a8007004e25c40118af3023205344f982bd06c224bc007836b15ba03e2011c015004225c400b80ab004e044c0004021802a001c1b680170012001c38a802310121e540148a87008e14a4550804906ce3d2c01080950562094c3cd826e8053005400980010156194c01188070f0e07dc184802703d21c5400480070a52012408e802123e20d9415882530f3642ba011c7150002005c0558653000e439c35080391495008600080170156009c011802b004209a452540238002005c003802714b209a44d840218002005c0558027005622f41348a52802f00042ff80170042256c38a8017000217fc010895b000e005401a85f9001202ac32980270d1a292c0798a9b0a520d9c56e8a83009243b43f080528043000400b85ff000e2a1c00a8035004e008c0108a4a804700042ff8017002a00d40038a870156194c013917913c607a43fd803f012d005e8058009802a004c0038abf0156005456a84d50002194c0138017007a201c40087871e9e07a44f78a310f120d940048add15be037456d8005151222f455340098156000400a8ad50ca6001c55f8027002e00f4403878710023d3c0f489ef14621e241b28a6103ee0c243a982b100120c5c1c28207035a43ac4b7401780020114530811906c2066c00b40158002008c01386c515ca00544b78029226e001440992bf15b500560118537000e0052014c00100462a242ff86c515ca009c055811312dd008e011850900c9008e29b80070132009c3628033111e02ac0008023016e44dc0188813000a00a2011c027000202ac329800714ea0b0402480231f7a001442c40478156001c0138f9114b100861a58020807f1b5c85e4039867a0122010c049011e0a3a00ac83d1249001e00a800712de00fc0138021124a00e434086c506c2003c9128add219a2b7c10f9113136500e601380ab0ce2000400a802113de249419f865b000e25bc57283591f6e00e2010d179007d001e01f80150fba0082001c3670006001a01fc01514c200fc022c001067a249201fc015007a20047a78925002a2984000833d007e009c3c4828f236625ba01fc0d9002b00540134029a57e29a2011c001153629d42ff8fbc802b0ea400985251f52008c0558671005214943408699013e0ea4000801501a2433494080ab20f6) (ReplayFast.packedGroup 4 0x26047f28a0512b6204c00286d5219e25d2009c6c500261f7411c40138d8a093c00380011fca1f740058901008201a2008c0030d8a001c000801112ae26047f2895b000a25d42fd8659020500460088001000e02ac50288130daa3f743298fe5002600740984013802e0002008c6c514ea004c00c8009203e004200cd1190001004e362853701362502008c6c5001220243ca81e1049e001c00084e30a4228fc2be89c705620044334805500be2a6a008c6c5047100260009055228e0022006c6c50007004400980030019005e867801594d2001452540118002001c0088015002e26043288960802f005c4d18956802f000400386a310023fec09c4011801a005400b8801002226040008019024e255a00cc001146201f44a640178002433c83b8036802300040038ffb1e823f54008901906460d1c4bc810512ad005600d8000801b00344b48017119e255c0008007038e0cf400a40178002001c0068969002e260485f865b0031005e0068969119e001c277800114620d84055800f129a2b74025800502650056060925a801b004c1b6800d009202ac00b80010ca6001c00a806c802f001c000801714b10056055800700020cf400a801780e2294a006c7dd06da02ac00384ef0016246c487800d0872001402140158016000419e87dd14b1)) (q (ReplayFast.packedGroup 3 0x3419d833d000e000c0b38321031213bc47080490d02051c27f802501720b1c10d88d30c3a0d9409d802f1c65003e000800d067a003a006c00d0022268c47b4011801a003e0028940801b0034000833f0d3600140018189000e0ab48bc8a090d8a0d8400789f3003e279c1ff85ba801b000c003800b801620047fd90fa801700048678015003641da002c00b0006062427f8007000244dc4098fcd0daa24048678005126d002e001818909fe19dc1ac80070d3e0002001c0110006002c3ee800c8007000c487400d801a000c529400d801a001c00080ab0ca6039c368401192c2000e001800700021b1400880ab0026) (q (ReplayFast.packedGroup 1 0x1c4a08111157500064d18003000e004400580070006059c006800f000100460068003000e000447b8167001f03c401d400d801e1b1400786970002) (ReplayFast.packedGroup 0 0x8005001a00244008ffb0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28825 : (runProg 6 (evenMask 217) (s28825,get4 s28825 0) p28825).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6591 := (m.poolC false [30, 46] [60] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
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
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h46 h47 h56 h64 h77 h78 h86 h91 h94 h96 h103 h106 h120 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s28825 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3873,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u86 Z901 86),(R (R Z5408 u56 56) u120 120),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u117 Z1903 117),Z6458,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2784 117),(R (R Z7303 u46 46) u77 77),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z175,(R Z4522 u103 103),Z175,Z175⟩,⟨Z1137,(R Z5658 u103 103),Z1137,Z1137⟩,⟨(R u106 Z2174 106),Z6740,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z3037 121),Z7468,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4845 u56 56) u78 78) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1358,(R (R (R Z5863 u56 56) u120 120) u124 124),Z1358,Z1358⟩,⟨(R Z2344 u77 77),Z6934,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3417,(R (R Z7738 u47 47) u94 94),Z3417,Z3417⟩⟩,⟨⟨Z669,(R (R Z5053 u56 56) u120 120),Z669,Z669⟩,⟨(R u128 (R u96 Z1651 96) 128),Z6182,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2599,Z7112,Z2599,Z2599⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3987 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z970,(R Z5447 u91 91),Z970,Z970⟩,⟨Z1966,(R Z6534 u94 94),Z1966,Z1966⟩,⟨(R u57 Z2914 57),(R (R Z7353 u77 77) u94 94),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u86 Z264 86),(R Z4638 u124 124),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1178,(R (R (R Z5721 u56 56) u103 103) u120 120),Z1178,Z1178⟩,⟨Z2198,(R Z6790 u47 47),Z2198,Z2198⟩,⟨(R Z3180 u64 64),(R Z7525 u94 94),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z517,(R Z4877 u78 78),Z517,Z517⟩,⟨Z1447,Z5986,Z1447,Z1447⟩,⟨Z2434,Z6983,Z2434,Z2434⟩,⟨Z3467,(R Z7800 u47 47),Z3467,Z3467⟩⟩,⟨⟨(R Z729 u47 47),(R (R Z5231 u56 56) u120 120),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1744,(R (R Z6254 u77 77) u94 94),Z1744,Z1744⟩,⟨Z2658,(R Z7159 u46 46),Z2658,Z2658⟩,Z3696⟩⟩,⟨⟨⟨Z88,(R Z4044 u78 78),Z88,Z88⟩,⟨(R u68 Z1010 68),(R (R Z5507 u91 91) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2035,(R Z6592 u47 47),Z2035,Z2035⟩,⟨(R u121 Z2937 121),(R (R Z7384 u46 46) u77 77),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z332 u103 103),(R (R Z4714 u56 56) u120 120),(R Z332 u103 103),(R Z332 u103 103)⟩,⟨(R u57 Z1248 57),(R Z5793 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2233,(R Z6853 u47 47),Z2233,Z2233⟩,⟨Z3263,Z7599,Z3263,Z3263⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4900 u56 56) u78 78) u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1522 u22 22) u32 32),Z6050,(R (R Z1522 u22 22) u32 32),(R (R Z1522 u22 22) u32 32)⟩,⟨Z2481,Z7038,Z2481,Z2481⟩,Z3545⟩,⟨⟨Z756,Z5306,Z756,Z756⟩,⟨Z1805,Z6318,Z1805,Z1805⟩,⟨(R (R Z2713 u120 120) u124 124),Z7197,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z4354 u56 56) u91 91) u120 120),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1067 117),(R (R Z5562 u56 56) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u57 Z2097 57),Z6666,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7434 u94 94),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4795 u56 56) u78 78) u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1313,(R (R (R Z5832 u56 56) u120 120) u124 124),Z1313,Z1313⟩,⟨(R Z2268 u42 42),Z6908,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3355,Z7662,Z3355,Z3355⟩⟩,⟨⟨Z602,(R (R (R Z5008 u56 56) u103 103) u120 120),Z602,Z602⟩,⟨(R u96 Z1583 96),Z6118,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2498,Z7071,Z2498,Z2498⟩,Z3586⟩,⟨⟨(R u96 Z794 96),Z5356,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u4 Z1838 4),(R Z6386 u46 46),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2737 117),Z7259,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3877,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z928,(R (R Z5414 u56 56) u120 120),Z928,Z928⟩,⟨(R u117 Z1917 117),Z6474,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z7326 u77 77),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u65 Z202 65),(R (R (R Z4540 u56 56) u103 103) u120 120),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1153,(R (R Z5683 u56 56) u120 120),Z1153,Z1153⟩,⟨(R u106 Z2178 106),(R Z6760 u46 46),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z3074 u64 64),(R Z7475 u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z446,(R (R Z4851 u78 78) u103 103),Z446,Z446⟩,⟨Z1394,Z5868,Z1394,Z1394⟩,⟨(R u106 Z2375 106),(R Z6942 u46 46),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3424,(R (R Z7756 u47 47) u94 94),Z3424,Z3424⟩⟩,⟨⟨Z705,(R (R Z5204 u56 56) u120 120),Z705,Z705⟩,⟨(R u1 Z1672 1),Z6202,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2607,Z7123,Z2607,Z2607⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4016 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z980 4),(R (R (R Z5484 u56 56) u91 91) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1972,(R Z6546 u94 94),Z1972,Z1972⟩,⟨(R u57 Z2921 57),(R (R (R Z7359 u47 47) u77 77) u94 94),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z289,(R (R Z4660 u56 56) u120 120),Z289,Z289⟩,⟨Z1182,(R Z5731 u103 103),Z1182,Z1182⟩,⟨(R Z2214 u47 47),Z6823,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u128 Z3196 128),Z7567,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z526,(R Z4881 u78 78),Z526,Z526⟩,⟨Z1471,Z6002,Z1471,Z1471⟩,⟨Z2443,(R (R Z6997 u46 46) u94 94),Z2443,Z2443⟩,⟨Z3472,(R Z7834 u47 47),Z3472,Z3472⟩⟩,⟨⟨Z738,(R (R Z5254 u56 56) u120 120),Z738,Z738⟩,⟨(R u106 Z1752 106),(R Z6270 u77 77),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2663,(R (R Z7167 u46 46) u47 47),Z2663,Z2663⟩,Z3725⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4108 u56 56) u120 120),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1016 68),Z5525,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2055 u56 56),Z6610,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2942 121),(R (R Z7389 u47 47) u77 77),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4719 u56 56) u120 120),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1279 121),(R (R Z5807 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2237,(R Z6871 u47 47),Z2237,Z2237⟩,⟨(R u128 (R (R Z3311 u120 120) u124 124) 128),(R Z7620 u47 47),(R u128 (R (R Z3311 u120 120) u124 124) 128),(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩,⟨⟨(R u4 Z564 4),Z4936,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1564,Z6066,Z1564,Z1564⟩,⟨(R u128 Z2486 128),(R Z7053 u77 77),(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3550⟩,⟨⟨Z760,(R Z5310 u124 124),Z760,Z760⟩,⟨(R Z1816 u103 103),(R Z6334 u46 46),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R (R Z2717 u120 120) u124 124),Z7221,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4380 u103 103),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u86 Z1114 86),(R (R Z5573 u56 56) u120 120),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z6690 u46 46) u47 47),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7444 u94 94),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4802 u78 78) u91 91) u103 103),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1329,(R Z5836 u124 124),Z1329,Z1329⟩,⟨(R u106 Z2279 106),(R Z6913 u46 46),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3373,(R Z7691 u94 94),Z3373,Z3373⟩⟩,⟨⟨Z618,(R (R Z5025 u56 56) u120 120),Z618,Z618⟩,⟨Z1593,Z6138,Z1593,Z1593⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7076,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3593⟩,⟨⟨(R u65 Z845 65),(R Z5372 u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1854 68),(R Z6410 u94 94),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2742 117),(R Z7275 u47 47),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z941,(R (R Z5420 u91 91) u103 103),Z941,Z941⟩,⟨(R Z1946 u46 46),(R Z6494 u94 94),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2819 53),(R Z7337 u77 77),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4600,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1161,Z5692,Z1161,Z1161⟩,⟨(R u106 Z2182 106),(R Z6773 u77 77),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7483 u46 46) u47 47),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z469,(R (R (R Z4856 u78 78) u103 103) u124 124),Z469,Z469⟩,⟨Z1403,Z5954,Z1403,Z1403⟩,⟨Z2382,Z6962,Z2382,Z2382⟩,⟨Z3430,(R Z7773 u47 47),Z3430,Z3430⟩⟩,⟨⟨Z710,(R Z5214 u91 91),Z710,Z710⟩,⟨Z1706,(R Z6218 u46 46),Z1706,Z1706⟩,⟨Z2623,(R (R Z7133 u46 46) u94 94),Z2623,Z2623⟩,Z3651⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4031 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z987 4),(R (R (R Z5495 u56 56) u91 91) u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1976,(R (R Z6558 u47 47) u94 94),Z1976,Z1976⟩,⟨(R u57 Z2928 57),(R Z7365 u77 77),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z302,(R Z4681 u124 124),Z302,Z302⟩,⟨(R u96 (R u86 Z1210 86) 96),(R Z5736 u103 103),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨Z2221,Z6831,Z2221,Z2221⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7578 u94 94),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4886 u78 78) u124 124),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R Z1496 u77 77) u94 94),(R Z6016 u46 46),(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨Z2450,Z7004,Z2450,Z2450⟩,Z3493⟩,⟨⟨Z748,(R (R Z5281 u56 56) u120 120),Z748,Z748⟩,⟨Z1770,(R (R Z6284 u47 47) u77 77),Z1770,Z1770⟩,⟨Z2669,(R Z7182 u77 77),Z2669,Z2669⟩,Z3730⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4240 u56 56) u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1043 53),(R Z5536 u103 103),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R (R Z2077 u103 103) u120 120),Z6630,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2946,(R Z7401 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4769 u78 78) u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1289,Z5817,Z1289,Z1289⟩,⟨Z2241,(R Z6891 u94 94),Z2241,Z2241⟩,⟨Z3325,(R Z7644 u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4962 u56 56) u91 91) u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1568,Z6082,Z1568,Z1568⟩,⟨(R u128 Z2490 128),(R (R Z7058 u77 77) u94 94),(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3574⟩,⟨⟨Z771,(R (R Z5316 u91 91) u103 103),Z771,Z771⟩,⟨(R u4 Z1825 4),Z6350,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2725 53),Z7239,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4420,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R (R u86 Z1124 86) u94 94),(R (R (R Z5581 u56 56) u120 120) u124 124),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨(R u121 Z2121 121),Z6722,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3003 57),(R (R Z7450 u47 47) u94 94),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4814 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1337 u94 94),(R (R Z5848 u56 56) u120 120),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2313,(R Z6921 u77 77),Z2313,Z2313⟩,⟨Z3384,Z7699,Z3384,Z3384⟩⟩,⟨⟨Z654,(R (R Z5038 u56 56) u120 120),Z654,Z654⟩,⟨(R u96 Z1637 96),Z6146,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7080,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3599⟩,⟨⟨Z864,Z5396,Z864,Z864⟩,⟨(R u68 Z1862 68),Z6426,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2748 117),(R Z7283 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z966,(R (R (R Z5427 u56 56) u91 91) u120 120),Z966,Z966⟩,⟨Z1959,Z6510,Z1959,Z1959⟩,⟨(R u117 Z2843 117),(R Z7344 u77 77),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z249 u22 22),(R Z4610 u124 124),(R Z249 u22 22),(R Z249 u22 22)⟩,⟨Z1174,(R (R Z5703 u56 56) u120 120),Z1174,Z1174⟩,⟨(R u106 Z2186 106),(R Z6783 u94 94),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7513,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z493,(R Z4871 u78 78),Z493,Z493⟩,⟨(R Z1419 u32 32),Z5970,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2428,(R Z6972 u94 94),Z2428,Z2428⟩,⟨Z3460,Z7785,Z3460,Z3460⟩⟩,⟨⟨Z717,(R (R Z5219 u91 91) u124 124),Z717,Z717⟩,⟨(R Z1736 u42 42),(R Z6238 u77 77),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2645,(R Z7142 u47 47),Z2645,Z2645⟩,Z3684⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z4035 u56 56) u78 78) u120 120),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1002 68),(R Z5502 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z2003 u47 47),Z6578,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z2933 121),(R Z7372 u77 77),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z321,(R (R Z4696 u56 56) u120 120),Z321,Z321⟩,⟨(R u96 (R u86 Z1222 86) 96),(R (R (R Z5748 u56 56) u103 103) u120 120),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2225,(R Z6843 u94 94),Z2225,Z2225⟩,⟨(R Z3237 u47 47),(R Z7588 u94 94),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4894 u56 56) u78 78) u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1506,Z6034,Z1506,Z1506⟩,⟨Z2472,(R Z7019 u47 47),Z2472,Z2472⟩,Z3501⟩,⟨⟨(R Z752 u77 77),(R (R Z5294 u56 56) u120 120),(R Z752 u77 77),(R Z752 u77 77)⟩,⟨Z1789,Z6302,Z1789,Z1789⟩,⟨(R Z2689 u56 56),Z7189,(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3737⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4309,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z5555 u56 56) u120 120),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R (R Z2081 u103 103) u120 120),Z6646,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u57 Z2951 57),Z7417,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4785 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1305,Z5823,Z1305,Z1305⟩,⟨Z2261,(R Z6897 u46 46),Z2261,Z2261⟩,⟨Z3341,(R (R Z7648 u46 46) u94 94),Z3341,Z3341⟩⟩,⟨⟨(R u68 Z587 68),Z4978,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1572,Z6102,Z1572,Z1572⟩,⟨(R u128 Z2494 128),(R (R Z7065 u47 47) u77 77),(R u128 Z2494 128),(R u128 Z2494 128)⟩,Z3581⟩,⟨⟨(R Z783 u32 32),(R Z5326 u91 91),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u4 Z1833 4),Z6370,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2731 53),(R Z7251 u94 94),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3792⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4498 u56 56) u120 120),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R u86 Z1128 86) u94 94),Z5586,(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨(R u121 Z2128 121),Z6733,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3013 57),Z7461,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4825 u78 78),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1344,Z5855,Z1344,Z1344⟩,⟨(R Z2320 u46 46),(R Z6927 u77 77),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3390,Z7721,Z3390,Z3390⟩⟩,⟨⟨Z660,(R (R Z5047 u56 56) u120 120),Z660,Z660⟩,⟨(R u128 (R u96 Z1641 96) 128),Z6162,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2576,Z7089,Z2576,Z2576⟩,Z3613⟩,⟨⟨Z888,Z5403,Z888,Z888⟩,⟨Z1871,Z6442,Z1871,Z1871⟩,⟨Z2753,(R (R Z7297 u77 77) u94 94),Z2753,Z2753⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3874,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u86 Z908 86),Z5411,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u117 Z1905 117),Z6462,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2785 117),(R (R Z7304 u47 47) u77 77),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4526 u103 103),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1143,(R (R (R Z5659 u56 56) u103 103) u120 120),Z1143,Z1143⟩,⟨(R u106 Z2175 106),(R Z6744 u46 46),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z3039 121),(R Z7470 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4846 u78 78) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1363,(R (R Z5864 u56 56) u120 120),Z1363,Z1363⟩,⟨(R Z2345 u77 77),(R Z6936 u94 94),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3418,(R Z7742 u94 94),Z3418,Z3418⟩⟩,⟨⟨(R Z675 u46 46),(R Z5193 u91 91),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z6186,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2600,(R Z7118 u94 94),Z2600,Z2600⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3992 u78 78) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z973 4),(R (R (R Z5450 u56 56) u91 91) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1968,(R Z6538 u94 94),Z1968,Z1968⟩,⟨(R u57 Z2917 57),(R (R Z7356 u77 77) u94 94),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u86 Z270 86),Z4649,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1179,(R Z5723 u103 103),Z1179,Z1179⟩,⟨Z2204,Z6809,Z2204,Z2204⟩,⟨(R (R Z3181 u46 46) u64 64),Z7533,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z519,(R Z4878 u78 78),Z519,Z519⟩,⟨Z1450,(R Z5990 u94 94),Z1450,Z1450⟩,⟨Z2437,(R Z6992 u94 94),Z2437,Z2437⟩,⟨Z3469,(R Z7805 u47 47),Z3469,Z3469⟩⟩,⟨⟨(R Z731 u47 47),(R Z5232 u124 124),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨(R u106 Z1746 106),(R Z6258 u77 77),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2659,(R Z7160 u47 47),Z2659,Z2659⟩,Z3719⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4105 u56 56) u120 120),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1012 68),(R Z5508 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2039,Z6594,Z2039,Z2039⟩,⟨(R u121 Z2938 121),(R (R Z7385 u47 47) u77 77),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z333 u103 103),(R (R Z4715 u56 56) u120 120),(R Z333 u103 103),(R Z333 u103 103)⟩,⟨(R u121 Z1268 121),(R (R Z5798 u56 56) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2234,Z6854,Z2234,Z2234⟩,⟨(R u128 (R u96 Z3294 96) 128),(R Z7601 u46 46),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4901 u78 78) u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1524 u22 22) u32 32),Z6054,(R (R Z1524 u22 22) u32 32),(R (R Z1524 u22 22) u32 32)⟩,⟨(R u128 Z2483 128),Z7042,(R u128 Z2483 128),(R u128 Z2483 128)⟩,Z3546⟩,⟨⟨(R Z757 u77 77),(R (R (R Z5307 u56 56) u120 120) u124 124),(R Z757 u77 77),(R Z757 u77 77)⟩,⟨(R Z1813 u103 103),Z6322,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R Z2714 u120 120) u124 124),(R Z7198 u46 46),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z4356 u56 56) u91 91) u120 120),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1069 117),(R (R Z5568 u56 56) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u57 Z2099 57),(R Z6674 u46 46),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2979 121),Z7438,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4796 u78 78) u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1316,(R (R Z5833 u56 56) u120 120),Z1316,Z1316⟩,⟨(R u106 Z2269 106),Z6910,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3357,(R Z7675 u47 47),Z3357,Z3357⟩⟩,⟨⟨Z603,(R (R Z5009 u103 103) u124 124),Z603,Z603⟩,⟨(R u96 Z1587 96),Z6122,(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R u128 Z2499 128),(R Z7072 u94 94),(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3587⟩,⟨⟨(R Z806 u78 78),(R (R Z5359 u56 56) u120 120),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u68 Z1848 68),Z6394,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2738 117),Z7260,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3878,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z935,(R Z5416 u124 124),Z935,Z935⟩,⟨Z1924,(R Z6478 u46 46),Z1924,Z1924⟩,⟨(R u117 (R u86 Z2789 86) 117),(R (R Z7329 u47 47) u77 77),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4542 u103 103) u124 124),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1155,(R Z5684 u124 124),Z1155,Z1155⟩,⟨(R u106 Z2179 106),(R Z6764 u77 77),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R Z3075 u64 64),Z7477,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z461,(R (R Z4853 u78 78) u103 103),Z461,Z461⟩,⟨Z1396,(R (R (R Z5869 u56 56) u120 120) u124 124),Z1396,Z1396⟩,⟨Z2376,(R Z6943 u47 47),Z2376,Z2376⟩,⟨Z3425,(R (R Z7759 u46 46) u94 94),Z3425,Z3425⟩⟩,⟨⟨Z706,Z5207,Z706,Z706⟩,⟨(R u65 Z1689 65),Z6206,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2608,(R Z7128 u94 94),Z2608,Z2608⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4021 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z982 4),(R (R (R Z5490 u56 56) u91 91) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1973,(R Z6550 u94 94),Z1973,Z1973⟩,⟨(R u57 Z2922 57),(R (R Z7360 u77 77) u94 94),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z290,Z4676,Z290,Z290⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5732 u103 103),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R Z2215 u47 47),(R Z6825 u46 46),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u128 Z3198 128),(R Z7568 u94 94),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z532,(R Z4883 u78 78),Z532,Z532⟩,⟨Z1472,Z6006,Z1472,Z1472⟩,⟨Z2446,(R (R Z6998 u47 47) u94 94),Z2446,Z2446⟩,⟨Z3475,(R (R Z7837 u46 46) u47 47),Z3475,Z3475⟩⟩,⟨⟨Z739,(R (R (R Z5264 u56 56) u103 103) u120 120),Z739,Z739⟩,⟨(R u106 Z1755 106),(R Z6274 u77 77),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2665,(R Z7173 u77 77),Z2665,Z2665⟩,Z3726⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4196 u91 91),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1018,(R (R Z5528 u56 56) u120 120),Z1018,Z1018⟩,⟨(R Z2056 u56 56),(R Z6614 u46 46),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2943 121),(R (R (R Z7392 u46 46) u47 47) u77 77),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4720 u56 56) u120 120),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1280 121),(R (R (R Z5811 u56 56) u120 120) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2238,Z6887,Z2238,Z2238⟩,⟨Z3317,(R Z7633 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u4 Z566 4),Z4938,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1565,Z6070,Z1565,Z1565⟩,⟨Z2487,(R Z7054 u77 77),Z2487,Z2487⟩,Z3563⟩,⟨⟨Z762,(R Z5311 u124 124),Z762,Z762⟩,⟨(R Z1817 u103 103),(R Z6338 u47 47),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z7223 u46 46),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4388,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u86 Z1118 86),(R Z5574 u124 124),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6694 u46 46),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z3000 57),(R Z7447 u94 94),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4806 u78 78) u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1334,(R (R Z5839 u56 56) u120 120),Z1334,Z1334⟩,⟨(R u106 Z2281 106),(R Z6914 u47 47),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3375,(R Z7692 u94 94),Z3375,Z3375⟩⟩,⟨⟨Z619,(R Z5026 u124 124),Z619,Z619⟩,⟨Z1594,Z6140,Z1594,Z1594⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7077,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3594⟩,⟨⟨(R u65 Z849 65),(R (R Z5386 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1857 68),Z6414,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2744 117),(R Z7279 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3882,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z942,(R Z5422 u91 91),Z942,Z942⟩,⟨(R Z1948 u46 46),Z6498,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2820 53),(R (R Z7339 u46 46) u77 77),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z225 u77 77),Z4604,(R Z225 u77 77),(R Z225 u77 77)⟩,⟨Z1163,(R (R Z5694 u56 56) u120 120),Z1163,Z1163⟩,⟨(R u106 Z2183 106),(R (R Z6775 u46 46) u77 77),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7501,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4857 u78 78) u103 103),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1409,Z5958,Z1409,Z1409⟩,⟨(R u106 Z2385 106),Z6964,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3441,(R Z7779 u47 47),Z3441,Z3441⟩⟩,⟨⟨Z711,(R Z5215 u91 91),Z711,Z711⟩,⟨Z1712,(R Z6222 u47 47),Z1712,Z1712⟩,⟨Z2634,(R (R Z7134 u47 47) u94 94),Z2634,Z2634⟩,Z3671⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4032 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z989 4),(R Z5498 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1984,(R (R Z6560 u47 47) u94 94),Z1984,Z1984⟩,⟨(R u57 Z2929 57),(R (R Z7366 u46 46) u77 77),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z303,(R Z4682 u124 124),Z303,Z303⟩,⟨(R u96 Z1213 96),(R (R (R Z5743 u56 56) u103 103) u120 120),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2222,(R Z6835 u46 46),Z2222,Z2222⟩,⟨(R Z3233 u64 64),Z7582,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4887 u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R (R Z1497 u77 77) u94 94),(R Z6018 u47 47),(R (R Z1497 u77 77) u94 94),(R (R Z1497 u77 77) u94 94)⟩,⟨(R Z2451 u103 103),(R Z7005 u46 46),(R Z2451 u103 103),(R Z2451 u103 103)⟩,Z3495⟩,⟨⟨Z749,(R (R Z5288 u56 56) u120 120),Z749,Z749⟩,⟨Z1782,(R Z6286 u77 77),Z1782,Z1782⟩,⟨Z2670,(R Z7183 u77 77),Z2670,Z2670⟩,Z3732⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4252,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R (R Z5538 u56 56) u103 103) u120 120),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R Z2078 u103 103),Z6634,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u57 Z2947 57),Z7405,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4780 u56 56) u78 78) u120 120),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1299,Z5818,Z1299,Z1299⟩,⟨Z2242,Z6892,Z2242,Z2242⟩,⟨Z3327,(R Z7645 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u68 Z581 68),(R Z4968 u103 103),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1569,(R Z6086 u46 46),Z1569,Z1569⟩,⟨Z2491,(R Z7059 u77 77),Z2491,Z2491⟩,Z3575⟩,⟨⟨(R Z779 u32 32),(R Z5320 u91 91),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u4 Z1827 4),Z6358,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2726 53),Z7242,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4470 u103 103),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u86 Z1125 86),(R (R Z5582 u56 56) u120 120),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u121 Z2123 121),Z6725,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3010 57),(R Z7451 u94 94),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4815 u78 78) u103 103),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1338,(R (R Z5849 u56 56) u120 120),Z1338,Z1338⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R Z6922 u77 77) u94 94),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3385,(R Z7701 u46 46),Z3385,Z3385⟩⟩,⟨⟨Z655,Z5041,Z655,Z655⟩,⟨(R u96 Z1638 96),Z6150,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7085 u94 94),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3601⟩,⟨⟨Z879,(R (R Z5399 u56 56) u120 120),Z879,Z879⟩,⟨(R u68 Z1863 68),Z6430,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2749 117),(R (R Z7287 u46 46) u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z967 u91 91),(R (R Z5428 u91 91) u124 124),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1961,Z6514,Z1961,Z1961⟩,⟨(R u117 Z2845 117),(R Z7347 u77 77),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z250,(R Z4612 u124 124),Z250,Z250⟩,⟨Z1175,(R (R Z5704 u56 56) u120 120),Z1175,Z1175⟩,⟨(R u106 Z2187 106),Z6784,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7516,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z512,(R (R (R Z4872 u56 56) u78 78) u120 120),Z512,Z512⟩,⟨(R Z1420 u32 32),Z5974,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2430,Z6976,Z2430,Z2430⟩,⟨Z3462,(R Z7788 u47 47),Z3462,Z3462⟩⟩,⟨⟨Z719,(R Z5220 u91 91),Z719,Z719⟩,⟨(R Z1738 u42 42),(R Z6242 u77 77),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2647,Z7143,Z2647,Z2647⟩,Z3686⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z4036 u56 56) u78 78) u120 120),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1004 68),(R (R (R (R Z5503 u56 56) u91 91) u120 120) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2030,Z6582,Z2030,Z2030⟩,⟨(R u121 Z2934 121),(R (R Z7373 u46 46) u77 77),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z328,(R Z4697 u124 124),Z328,Z328⟩,⟨Z1235,(R (R (R Z5749 u56 56) u103 103) u120 120),Z1235,Z1235⟩,⟨Z2226,(R (R Z6844 u46 46) u94 94),Z2226,Z2226⟩,⟨(R u128 Z3245 128),(R Z7591 u94 94),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4897 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1507,(R Z6038 u77 77),Z1507,Z1507⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z7023 u46 46),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3503⟩,⟨⟨(R Z753 u77 77),Z5297,(R Z753 u77 77),(R Z753 u77 77)⟩,⟨Z1790,Z6306,Z1790,Z1790⟩,⟨Z2690,Z7191,Z2690,Z2690⟩,Z3738⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4311,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1062 117),(R Z5556 u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2082 u120 120),Z6654,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2953 57),Z7418,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4792 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1310,(R (R Z5824 u56 56) u120 120),Z1310,Z1310⟩,⟨(R Z2264 u42 42),(R Z6898 u47 47),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3351,(R (R Z7649 u47 47) u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4998 u56 56) u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1573,(R Z6106 u77 77),Z1573,Z1573⟩,⟨Z2495,(R Z7066 u77 77),Z2495,Z2495⟩,Z3582⟩,⟨⟨(R Z784 u32 32),Z5333,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u4 Z1834 4),Z6374,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2732 53),(R Z7252 u94 94),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3793⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4500 u56 56) u120 120),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1129,(R Z5654 u103 103),Z1129,Z1129⟩,⟨(R u106 Z2166 106),Z6734,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z3014 57),Z7462,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4838 u78 78) u103 103),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1346,(R (R (R Z5857 u56 56) u120 120) u124 124),Z1346,Z1346⟩,⟨Z2322,(R (R Z6928 u46 46) u77 77),Z2322,Z2322⟩,⟨Z3412,(R (R Z7727 u46 46) u47 47),Z3412,Z3412⟩⟩,⟨⟨Z663,(R Z5048 u124 124),Z663,Z663⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z6170 u77 77),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2581,(R Z7091 u46 46),Z2581,Z2581⟩,Z3620⟩,⟨⟨(R Z890 u22 22),(R (R Z5404 u56 56) u120 120),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u53 Z1874 53),Z6450,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2758 53),(R Z7298 u77 77),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3875,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z914,(R (R (R Z5412 u56 56) u120 120) u124 124),Z914,Z914⟩,⟨(R u117 Z1907 117),Z6466,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z7305 u77 77),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u1 Z180 1),(R (R (R Z4538 u56 56) u103 103) u120 120),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1146,(R Z5662 u103 103),Z1146,Z1146⟩,⟨(R u106 Z2176 106),(R Z6745 u47 47),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3072,Z7472,Z3072,Z3072⟩⟩,⟨⟨(R Z436 u77 77),(R Z4847 u78 78),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨Z1364,(R (R Z5865 u56 56) u120 120),Z1364,Z1364⟩,⟨(R Z2346 u77 77),Z6937,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3420,(R Z7743 u94 94),Z3420,Z3420⟩⟩,⟨⟨(R Z676 u46 46),Z5201,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z6194 u94 94),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2601,Z7119,Z2601,Z2601⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3995 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z976 4),(R (R (R (R Z5460 u56 56) u91 91) u103 103) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1970,(R Z6542 u94 94),Z1970,Z1970⟩,⟨(R u57 Z2918 57),(R (R Z7357 u77 77) u94 94),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z276 u78 78),Z4650,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1180,(R Z5727 u103 103),Z1180,Z1180⟩,⟨(R Z2210 u47 47),(R Z6819 u94 94),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7536 u47 47),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z520,(R (R (R Z4879 u56 56) u78 78) u120 120),Z520,Z520⟩,⟨Z1469,Z5994,Z1469,Z1469⟩,⟨Z2439,(R Z6995 u94 94),Z2439,Z2439⟩,⟨Z3470,(R Z7820 u47 47),Z3470,Z3470⟩⟩,⟨⟨Z736,Z5233,Z736,Z736⟩,⟨(R u106 Z1749 106),(R Z6262 u77 77),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2660,(R Z7163 u46 46),Z2660,Z2660⟩,Z3721⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4106 u56 56) u120 120),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1013 68),(R Z5521 u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2052,Z6602,Z2052,Z2052⟩,⟨(R u121 Z2939 121),(R Z7386 u77 77),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z334,(R (R Z4716 u56 56) u120 120),Z334,Z334⟩,⟨(R u121 Z1270 121),Z5802,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2235,Z6858,Z2235,Z2235⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z7602 u47 47),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4903 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1526 u22 22) u32 32),Z6058,(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨Z2484,Z7044,Z2484,Z2484⟩,Z3547⟩,⟨⟨Z758,(R (R Z5308 u56 56) u120 120),Z758,Z758⟩,⟨(R Z1814 u103 103),Z6326,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2715 u120 120),(R Z7199 u47 47),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4361 u91 91),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u86 Z1105 86),Z5570,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u57 Z2100 57),(R Z6678 u47 47),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7439,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4798 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1322,(R (R Z5834 u56 56) u120 120),Z1322,Z1322⟩,⟨(R u106 Z2270 106),Z6911,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3359,(R (R Z7682 u46 46) u47 47),Z3359,Z3359⟩⟩,⟨⟨Z609,Z5022,Z609,Z609⟩,⟨(R u96 Z1588 96),Z6126,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u128 Z2500 128),Z7073,(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3589⟩,⟨⟨(R u1 Z814 1),Z5362,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1851 68),Z6402,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2740 117),(R Z7261 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3879,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z938,Z5417,Z938,Z938⟩,⟨Z1937,(R Z6482 u47 47),Z1937,Z1937⟩,⟨(R u53 Z2817 53),(R (R Z7333 u77 77) u94 94),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4592,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1158,Z5686,Z1158,Z1158⟩,⟨(R u106 Z2180 106),(R (R Z6769 u77 77) u94 94),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7479 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4854 u78 78) u103 103),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1397,(R (R (R Z5870 u56 56) u120 120) u124 124),Z1397,Z1397⟩,⟨(R u106 Z2379 106),Z6953,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3427,(R (R Z7760 u47 47) u94 94),Z3427,Z3427⟩⟩,⟨⟨Z707,(R Z5208 u91 91),Z707,Z707⟩,⟨(R u65 Z1698 65),Z6210,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2611,(R Z7131 u94 94),Z2611,Z2611⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4023 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z984 4),(R Z5493 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1974,(R (R Z6554 u46 46) u94 94),Z1974,Z1974⟩,⟨(R u57 Z2926 57),(R Z7362 u77 77),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z291,(R (R Z4678 u56 56) u120 120),Z291,Z291⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z5733 u103 103),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2216,(R Z6829 u94 94),Z2216,Z2216⟩,⟨(R Z3209 u94 94),(R Z7575 u47 47),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4884 u78 78),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1473,Z6010,Z1473,Z1473⟩,⟨(R Z2448 u103 103),Z7001,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3488,(R (R Z7843 u46 46) u47 47),Z3488,Z3488⟩⟩,⟨⟨Z740,(R (R Z5265 u103 103) u124 124),Z740,Z740⟩,⟨Z1761,(R (R Z6278 u46 46) u77 77),Z1761,Z1761⟩,⟨Z2666,(R (R Z7178 u77 77) u94 94),Z2666,Z2666⟩,Z3727⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4212 u103 103),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1038 53),(R Z5533 u103 103),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2067,(R Z6618 u47 47),Z2067,Z2067⟩,⟨(R u121 Z2944 121),(R (R Z7393 u46 46) u77 77),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4744 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1282 u91 91),(R (R Z5812 u56 56) u120 120),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2239,Z6888,Z2239,Z2239⟩,⟨Z3319,Z7641,Z3319,Z3319⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4948 u56 56) u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1566,Z6074,Z1566,Z1566⟩,⟨(R u128 Z2488 128),(R Z7056 u77 77),(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3566⟩,⟨⟨Z765,Z5312,Z765,Z765⟩,⟨Z1818,(R Z6340 u47 47),Z1818,Z1818⟩,⟨(R u53 Z2721 53),(R Z7228 u94 94),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4406 u56 56) u120 120),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u86 Z1121 86),Z5576,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6702 u47 47),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z3001 57),(R Z7448 u94 94),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R (R Z4809 u56 56) u78 78) u91 91) u120 120),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1335 u94 94),(R (R Z5843 u56 56) u120 120),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R Z2293 u124 124),(R Z6917 u77 77),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3376,(R (R Z7693 u46 46) u94 94),Z3376,Z3376⟩⟩,⟨⟨Z621,Z5029,Z621,Z621⟩,⟨Z1595,Z6142,Z1595,Z1595⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7078 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3595⟩,⟨⟨(R u65 Z851 65),Z5389,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1859 68),Z6418,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2745 117),(R Z7280 u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3883,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z950,(R Z5423 u91 91),Z950,Z950⟩,⟨(R Z1949 u46 46),Z6502,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2821 53),(R (R Z7340 u47 47) u77 77),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z228,(R (R Z4606 u56 56) u120 120),Z228,Z228⟩,⟨Z1165,(R (R Z5698 u56 56) u120 120),Z1165,Z1165⟩,⟨(R u106 Z2184 106),(R (R Z6776 u47 47) u77 77),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7502 u94 94),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4858 u78 78) u103 103),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1410,Z5962,Z1410,Z1410⟩,⟨(R u106 Z2391 106),Z6966,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3451,(R Z7783 u46 46),Z3451,Z3451⟩⟩,⟨⟨Z713,(R Z5216 u91 91),Z713,Z713⟩,⟨(R Z1734 u42 42),Z6226,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2635,(R Z7135 u94 94),Z2635,Z2635⟩,Z3675⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z4033 u56 56) u78 78) u120 120),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z990 4),(R (R (R Z5499 u56 56) u91 91) u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1998 u47 47),(R Z6562 u94 94),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 Z2930 121),(R (R Z7367 u47 47) u77 77),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z304,(R Z4683 u124 124),Z304,Z304⟩,⟨(R u96 Z1216 96),(R Z5745 u103 103),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2223,(R Z6840 u94 94),Z2223,Z2223⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7584 u46 46),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4888 u78 78),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R (R Z1498 u77 77) u94 94),Z6022,(R (R Z1498 u77 77) u94 94),(R (R Z1498 u77 77) u94 94)⟩,⟨(R Z2452 u103 103),(R Z7006 u47 47),(R Z2452 u103 103),(R Z2452 u103 103)⟩,Z3498⟩,⟨⟨Z750,(R Z5289 u124 124),Z750,Z750⟩,⟨Z1787,Z6294,Z1787,Z1787⟩,⟨Z2675,(R (R Z7184 u46 46) u77 77),Z2675,Z2675⟩,Z3733⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4253 u91 91),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z5541 u103 103),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z6638 u46 46),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u57 Z2948 57),Z7406,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4783 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1300,(R (R Z5819 u56 56) u120 120),Z1300,Z1300⟩,⟨Z2248,Z6895,Z2248,Z2248⟩,⟨Z3331,(R Z7646 u94 94),Z3331,Z3331⟩⟩,⟨⟨(R u68 Z583 68),Z4972,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1570,(R Z6090 u47 47),Z1570,Z1570⟩,⟨(R u128 Z2492 128),(R Z7062 u77 77),(R u128 Z2492 128),(R u128 Z2492 128)⟩,Z3577⟩,⟨⟨Z780,(R (R (R Z5323 u56 56) u91 91) u120 120),Z780,Z780⟩,⟨(R u4 Z1828 4),(R Z6362 u94 94),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2728 53),(R Z7244 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4486,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R (R u86 Z1126 86) u94 94),(R (R Z5583 u56 56) u120 120),(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨(R u121 Z2125 121),(R Z6728 u47 47),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3011 57),Z7456,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4819 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1339 u94 94),(R (R Z5853 u56 56) u120 120),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z6923 u77 77),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3386,(R Z7702 u47 47),Z3386,Z3386⟩⟩,⟨⟨Z657,(R (R Z5043 u56 56) u120 120),Z657,Z657⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z6154 u46 46),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2560,Z7086,Z2560,Z2560⟩,Z3602⟩,⟨⟨(R Z885 u22 22),Z5401,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u68 Z1864 68),(R Z6434 u46 46),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2751 117),(R Z7295 u77 77),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3982 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z968 u91 91),(R Z5429 u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1963,(R Z6518 u46 46),Z1963,Z1963⟩,⟨(R u117 Z2847 117),(R (R Z7349 u46 46) u77 77),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z254 u22 22),Z4622,(R Z254 u22 22),(R Z254 u22 22)⟩,⟨Z1176,(R Z5719 u103 103),Z1176,Z1176⟩,⟨(R u106 Z2188 106),Z6787,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3158,Z7520,Z3158,Z3158⟩⟩,⟨⟨Z514,(R (R Z4873 u78 78) u124 124),Z514,Z514⟩,⟨(R u96 Z1431 96),Z5978,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2431,(R Z6979 u47 47),Z2431,Z2431⟩,⟨Z3463,(R (R Z7791 u46 46) u47 47),Z3463,Z3463⟩⟩,⟨⟨Z722,(R Z5224 u103 103),Z722,Z722⟩,⟨(R u106 Z1740 106),(R Z6246 u77 77),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2648,Z7147,Z2648,Z2648⟩,Z3690⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4039 u78 78) u124 124),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1006 68),(R (R (R Z5504 u56 56) u91 91) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2031,(R Z6586 u46 46),Z2031,Z2031⟩,⟨(R u121 Z2935 121),(R (R Z7379 u46 46) u77 77),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z329 u103 103),(R Z4699 u124 124),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨(R u57 Z1239 57),(R (R Z5750 u103 103) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2228,(R (R Z6845 u47 47) u94 94),Z2228,Z2228⟩,⟨(R u128 Z3247 128),(R Z7592 u94 94),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R (R Z4898 u56 56) u78 78) u120 120) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1510,Z6042,Z1510,Z1510⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z7024 u47 47),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3505⟩,⟨⟨(R Z754 u77 77),Z5302,(R Z754 u77 77),(R Z754 u77 77)⟩,⟨Z1793,(R Z6310 u94 94),Z1793,Z1793⟩,⟨(R Z2692 u56 56),Z7193,(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3739⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4313 u91 91),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1064 117),Z5558,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2083,(R Z6658 u46 46),Z2083,Z2083⟩,⟨(R u57 Z2955 57),(R Z7424 u94 94),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4793 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1311,(R Z5825 u124 124),Z1311,Z1311⟩,⟨(R Z2266 u42 42),(R Z6901 u77 77),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3352,(R Z7650 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u68 Z590 68),(R Z5003 u103 103),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1581 96),Z6110,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u128 Z2496 128),Z7068,(R u128 Z2496 128),(R u128 Z2496 128)⟩,Z3583⟩,⟨⟨(R u96 Z790 96),(R (R Z5336 u56 56) u120 120),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u4 Z1836 4),Z6377,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2735 53),(R (R Z7253 u46 46) u94 94),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4518 u103 103),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1134,(R Z5656 u103 103),Z1134,Z1134⟩,⟨(R u106 Z2167 106),(R Z6738 u94 94),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z3015 57),Z7463,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4843 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1347,(R (R Z5858 u56 56) u120 120),Z1347,Z1347⟩,⟨Z2323,(R (R Z6929 u47 47) u77 77),Z2323,Z2323⟩,⟨Z3413,(R Z7735 u94 94),Z3413,Z3413⟩⟩,⟨⟨Z664,(R (R (R Z5051 u56 56) u120 120) u124 124),Z664,Z664⟩,⟨(R u96 Z1649 96),Z6174,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2582,Z7098,Z2582,Z2582⟩,Z3632⟩,⟨⟨(R u86 Z895 86),(R Z5405 u124 124),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u53 Z1879 53),(R Z6454 u94 94),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2759 53),(R Z7301 u77 77),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3876,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z917,(R (R Z5413 u56 56) u120 120),Z917,Z917⟩,⟨(R u117 Z1914 117),Z6470,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2787 117),(R Z7323 u77 77),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z186 1),(R (R (R Z4539 u56 56) u103 103) u120 120),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1151,(R (R Z5676 u56 56) u120 120),Z1151,Z1151⟩,⟨(R u106 Z2177 106),Z6755,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z3073 u64 64),Z7474,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z440,(R Z4848 u78 78),Z440,Z440⟩,⟨Z1367,(R Z5867 u124 124),Z1367,Z1367⟩,⟨(R Z2347 u77 77),Z6940,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3422,(R (R Z7755 u46 46) u94 94),Z3422,Z3422⟩⟩,⟨⟨(R Z677 u46 46),Z5202,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u1 Z1663 1),Z6198,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2602,Z7122,Z2602,Z2602⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4008 u78 78) u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z978 4),(R (R (R Z5477 u56 56) u91 91) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1971,(R Z6545 u94 94),Z1971,Z1971⟩,⟨(R u57 Z2920 57),(R (R (R Z7358 u46 46) u77 77) u94 94),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z281,(R (R Z4658 u56 56) u120 120),Z281,Z281⟩,⟨Z1181,(R (R (R Z5728 u56 56) u103 103) u120 120),Z1181,Z1181⟩,⟨(R Z2212 u47 47),Z6820,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3183 u46 46),Z7540,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z523,(R (R Z4880 u78 78) u124 124),Z523,Z523⟩,⟨Z1470,Z5998,Z1470,Z1470⟩,⟨Z2440,(R Z6996 u94 94),Z2440,Z2440⟩,⟨Z3471,(R Z7833 u46 46),Z3471,Z3471⟩⟩,⟨⟨Z737,Z5234,Z737,Z737⟩,⟨Z1750,(R Z6266 u77 77),Z1750,Z1750⟩,⟨Z2661,(R Z7164 u47 47),Z2661,Z2661⟩,Z3722⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4107 u56 56) u120 120),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1015 68),Z5524,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2053 u56 56),Z6606,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2941 121),(R (R Z7388 u46 46) u77 77),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4718 u56 56) u120 120),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1271 121),(R (R Z5803 u56 56) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2236,Z6861,Z2236,Z2236⟩,⟨(R u128 (R u96 Z3306 96) 128),(R Z7615 u47 47),(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4933 u56 56) u120 120),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1553,(R Z6062 u94 94),Z1553,Z1553⟩,⟨Z2485,Z7047,Z2485,Z2485⟩,Z3548⟩,⟨⟨Z759,(R (R Z5309 u56 56) u120 120),Z759,Z759⟩,⟨Z1815,Z6330,Z1815,Z1815⟩,⟨(R Z2716 u124 124),(R Z7217 u94 94),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4368 u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u86 Z1108 86),Z5571,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u57 Z2102 57),Z6682,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2981 121),(R Z7441 u47 47),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4799 u78 78) u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1328,(R Z5835 u124 124),Z1328,Z1328⟩,⟨(R u106 Z2272 106),Z6912,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3372,(R Z7688 u94 94),Z3372,Z3372⟩⟩,⟨⟨Z615,Z5023,Z615,Z615⟩,⟨(R u96 Z1589 96),(R Z6130 u94 94),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2502,Z7074,Z2502,Z2502⟩,Z3591⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5369 u56 56) u103 103) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1853 68),Z6406,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2741 117),(R Z7262 u47 47),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3880,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z940,(R Z5419 u91 91),Z940,Z940⟩,⟨(R Z1945 u46 46),Z6486,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2818 53),(R Z7334 u77 77),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4594,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1160,(R (R Z5689 u56 56) u120 120),Z1160,Z1160⟩,⟨(R u106 Z2181 106),(R Z6770 u77 77),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7481,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z464 u42 42),(R (R (R (R Z4855 u56 56) u78 78) u103 103) u120 120),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1398,(R (R Z5871 u56 56) u120 120),Z1398,Z1398⟩,⟨(R u106 Z2380 106),(R Z6961 u94 94),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3428,(R (R (R Z7763 u46 46) u47 47) u94 94),Z3428,Z3428⟩⟩,⟨⟨Z708,(R (R Z5211 u91 91) u103 103),Z708,Z708⟩,⟨(R u65 Z1700 65),Z6214,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,(R Z7132 u94 94),Z2613,Z2613⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4028 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z986 4),(R Z5494 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1975,(R (R Z6556 u46 46) u94 94),Z1975,Z1975⟩,⟨(R u57 Z2927 57),(R Z7364 u77 77),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z301,(R (R Z4680 u56 56) u120 120),Z301,Z301⟩,⟨(R (R (R Z1208 u22 22) u32 32) u56 56),(R (R (R Z5734 u56 56) u103 103) u120 120),(R (R (R Z1208 u22 22) u32 32) u56 56),(R (R (R Z1208 u22 22) u32 32) u56 56)⟩,⟨Z2220,Z6830,Z2220,Z2220⟩,⟨Z3211,Z7576,Z3211,Z3211⟩⟩,⟨⟨Z541,(R (R (R Z4885 u56 56) u78 78) u120 120),Z541,Z541⟩,⟨(R Z1495 u94 94),(R Z6014 u46 46),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2449 u103 103),Z7003,(R Z2449 u103 103),(R Z2449 u103 103)⟩,Z3489⟩,⟨⟨Z741,(R Z5267 u103 103),Z741,Z741⟩,⟨Z1765,(R (R Z6282 u47 47) u77 77),Z1765,Z1765⟩,⟨Z2668,(R Z7179 u77 77),Z2668,Z2668⟩,Z3729⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4238 u56 56) u120 120),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1041 53),(R Z5535 u103 103),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2071,Z6622,Z2071,Z2071⟩,⟨(R u121 Z2945 121),Z7400,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4747 u56 56) u78 78) u120 120),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1288,(R (R Z5813 u56 56) u120 120),Z1288,Z1288⟩,⟨Z2240,Z6890,Z2240,Z2240⟩,⟨Z3323,(R Z7643 u94 94),Z3323,Z3323⟩⟩,⟨⟨(R u68 Z577 68),(R Z4959 u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1567,Z6078,Z1567,Z1567⟩,⟨Z2489,(R Z7057 u77 77),Z2489,Z2489⟩,Z3570⟩,⟨⟨Z767,(R Z5313 u91 91),Z767,Z767⟩,⟨(R u4 Z1822 4),Z6342,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2724 53),(R Z7238 u94 94),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4408 u56 56) u120 120),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R (R u86 Z1123 86) u94 94),(R (R Z5577 u56 56) u120 120),(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6718,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3002 57),(R (R Z7449 u46 46) u94 94),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z387,(R (R Z4812 u78 78) u91 91),Z387,Z387⟩,⟨(R Z1336 u94 94),(R (R (R Z5847 u56 56) u120 120) u124 124),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2295,(R Z6919 u77 77),Z2295,Z2295⟩,⟨Z3382,(R (R Z7694 u47 47) u94 94),Z3382,Z3382⟩⟩,⟨⟨Z653,(R (R Z5032 u56 56) u120 120),Z653,Z653⟩,⟨Z1599,Z6145,Z1599,Z1599⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7079 u47 47),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3596⟩,⟨⟨(R u65 Z854 65),(R (R Z5393 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1860 68),Z6422,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2747 117),Z7281,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3884,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z964 u91 91),(R Z5424 u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1954,Z6506,Z1954,Z1954⟩,⟨(R u53 Z2822 53),(R (R Z7343 u77 77) u94 94),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z243,(R (R Z4608 u56 56) u120 120),Z243,Z243⟩,⟨Z1172,(R (R (R Z5702 u56 56) u120 120) u124 124),Z1172,Z1172⟩,⟨(R u106 Z2185 106),Z6781,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7510,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4869 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1415 u32 32),(R Z5966 u77 77),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2398 u78 78),(R Z6968 u47 47),(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3456,(R Z7784 u47 47),Z3456,Z3456⟩⟩,⟨⟨Z716,(R (R (R Z5218 u56 56) u91 91) u120 120),Z716,Z716⟩,⟨Z1735,(R Z6234 u77 77),Z1735,Z1735⟩,⟨Z2639,Z7139,Z2639,Z2639⟩,Z3680⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4034 u56 56) u78 78) u120 120),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z5500 u91 91) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2001 u47 47),Z6570,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 Z2932 121),(R Z7368 u77 77),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z306,(R (R Z4693 u56 56) u120 120),Z306,Z306⟩,⟨(R u96 (R u86 Z1219 86) 96),(R (R (R (R Z5747 u56 56) u103 103) u120 120) u124 124),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨Z2224,(R Z6842 u94 94),Z2224,Z2224⟩,⟨(R (R Z3235 u47 47) u64 64),Z7586,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z546,(R (R (R Z4890 u56 56) u78 78) u120 120),Z546,Z546⟩,⟨(R Z1499 u77 77),Z6030,(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨Z2454,(R Z7013 u47 47),Z2454,Z2454⟩,Z3500⟩,⟨⟨Z751,Z5291,Z751,Z751⟩,⟨Z1788,Z6298,Z1788,Z1788⟩,⟨Z2680,(R (R Z7185 u47 47) u77 77),Z2680,Z2680⟩,Z3735⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4298 u56 56) u120 120),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z5552,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z6642 u47 47),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u57 Z2950 57),Z7412,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4784 u78 78) u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1302,Z5821,Z1302,Z1302⟩,⟨Z2259,Z6896,Z2259,Z2259⟩,⟨Z3337,(R Z7647 u94 94),Z3337,Z3337⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4975 u56 56) u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1571,Z6094,Z1571,Z1571⟩,⟨Z2493,(R (R Z7064 u46 46) u77 77),Z2493,Z2493⟩,Z3579⟩,⟨⟨(R Z781 u32 32),(R (R Z5324 u91 91) u124 124),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R u4 Z1831 4),Z6366,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2729 53),(R Z7248 u94 94),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3791⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4489,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R (R u86 Z1127 86) u94 94),(R Z5585 u124 124),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R u121 Z2126 121),(R Z6732 u77 77),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3012 57),(R Z7458 u47 47),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R Z4822 u56 56) u78 78) u120 120),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1340 u94 94),(R Z5854 u124 124),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z6926 u77 77),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3388,(R Z7720 u47 47),Z3388,Z3388⟩⟩,⟨⟨Z658,Z5045,Z658,Z658⟩,⟨(R u96 Z1640 96),(R Z6158 u47 47),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2572,Z7087,Z2572,Z2572⟩,Z3603⟩,⟨⟨(R Z887 u22 22),Z5402,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1865,(R Z6438 u47 47),Z1865,Z1865⟩,⟨(R u117 Z2752 117),(R Z7296 u77 77),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3984 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z969 u91 91),(R Z5446 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1965,Z6526,Z1965,Z1965⟩,⟨(R (R Z2857 u103 103) u120 120),(R (R Z7350 u47 47) u77 77),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R u86 Z257 86),(R (R Z4634 u56 56) u120 120),(R u86 Z257 86),(R u86 Z257 86)⟩,⟨Z1177,(R Z5720 u103 103),Z1177,Z1177⟩,⟨Z2189,(R Z6789 u46 46),Z2189,Z2189⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7522 u94 94),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z515,(R Z4876 u78 78),Z515,Z515⟩,⟨(R (R Z1444 u91 91) u124 124),Z5982,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2433,(R Z6982 u94 94),Z2433,Z2433⟩,⟨Z3465,(R Z7794 u47 47),Z3465,Z3465⟩⟩,⟨⟨(R Z728 u47 47),Z5228,(R Z728 u47 47),(R Z728 u47 47)⟩,⟨(R u106 Z1743 106),(R Z6250 u77 77),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2649,(R Z7154 u46 46),Z2649,Z2649⟩,Z3691⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4040 u78 78) u124 124),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1008 68),(R (R (R Z5505 u56 56) u91 91) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2032,(R Z6591 u47 47),Z2032,Z2032⟩,⟨(R u121 Z2936 121),(R Z7383 u77 77),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z330 u103 103),(R (R Z4713 u56 56) u120 120),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R u57 Z1242 57),(R (R Z5792 u56 56) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2232,(R Z6852 u46 46),Z2232,Z2232⟩,⟨Z3255,(R (R Z7594 u47 47) u94 94),Z3255,Z3255⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4899 u56 56) u78 78) u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1519,Z6046,Z1519,Z1519⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z7028 u47 47),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3540⟩,⟨⟨(R Z755 u77 77),(R (R Z5303 u56 56) u120 120),(R Z755 u77 77),(R Z755 u77 77)⟩,⟨Z1799,Z6314,Z1799,Z1799⟩,⟨Z2695,Z7196,Z2695,Z2695⟩,Z3741⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4328 u91 91) u103 103),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1065 117),Z5559,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u57 Z2095 57),(R Z6662 u47 47),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2977 121),Z7428,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4794 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1312,(R (R Z5828 u56 56) u120 120),Z1312,Z1312⟩,⟨Z2267,Z6902,Z2267,Z2267⟩,⟨Z3353,(R Z7657 u47 47),Z3353,Z3353⟩⟩,⟨⟨(R u68 Z592 68),(R Z5006 u103 103),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1582 96),Z6114,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u128 Z2497 128),Z7070,(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3585⟩,⟨⟨(R u96 Z792 96),Z5339,(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u4 Z1837 4),Z6378,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2736 53),(R (R Z7254 u47 47) u94 94),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4520 u103 103),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1135,(R Z5657 u103 103),Z1135,Z1135⟩,⟨(R u106 Z2173 106),Z6739,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z3036 121),Z7466,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4844 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1349,(R (R Z5859 u56 56) u120 120),Z1349,Z1349⟩,⟨Z2342,Z6933,Z2342,Z2342⟩,⟨Z3415,(R (R Z7737 u46 46) u94 94),Z3415,Z3415⟩⟩,⟨⟨Z666,(R (R Z5052 u56 56) u120 120),Z666,Z666⟩,⟨(R u128 (R u96 Z1650 96) 128),Z6178,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2585,(R Z7108 u94 94),Z2585,Z2585⟩,Z3633⟩,⟨⟨(R u86 Z897 86),Z5407,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u53 Z1885 53),(R Z6456 u94 94),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2761 53),(R Z7302 u77 77),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28825 ok28825)
