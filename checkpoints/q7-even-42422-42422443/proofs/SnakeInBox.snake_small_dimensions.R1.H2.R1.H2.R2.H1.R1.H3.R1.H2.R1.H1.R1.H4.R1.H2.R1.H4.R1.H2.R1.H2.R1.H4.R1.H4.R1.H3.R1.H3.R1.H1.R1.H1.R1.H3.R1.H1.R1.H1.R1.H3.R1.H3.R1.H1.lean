import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s33842 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359055) (lf 1153035863212032012) (lf 155653)) (node (lf 125906229436579) (lf 10603937820) (lf 7969930289725995352120) (lf 125906229436579)) (node (lf 98531217785703672605851654) (lf 1008922871206674476) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108541542568) (lf 8486529206778466173004) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1006739467) (lf 3506553) (lf 7010591491709087449108) (lf 1006739467)) (node (lf 26941189316623) (lf 1135019264605519900) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523106831) (lf 1008901980485795886) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488510992432) (lf 1135030259721961562) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1812111379) (lf 139648580960261) (lf 1153035864151556122) (lf 1812111379)) (node (lf 101716973625493) (lf 837768497341087796) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098997070630109380) (lf 8486529193584326639668) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2072827) (lf 1022425977131155478) (lf 2072827) (lf 2072827))) (node (node (lf 86871821664394) (lf 927853682350473292) (lf 7674701308757696561188) (lf 86871821664394)) (node (lf 138551150198964) (lf 123155906429024) (lf 138551150198964) (lf 138551150198964)) (node (lf 139653010800798) (lf 17046683760) (lf 139653010800798) (lf 139653010800798)) (node (lf 3227927) (lf 140752723574840) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597575) (lf 3178841) (lf 1153009475066789902) (lf 1597575)) (node (lf 1035923583082487942) (lf 126450682658844) (lf 118759872987196) (lf 1035923583082487942)) (node (lf 5436416069) (lf 1135030259721961516) (lf 5436416069) (lf 5436416069)) (node (lf 109412288176133264657432618) (lf 8412679181188222074958) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 24740957921293) (lf 3506559) (lf 17181081620) (lf 24740957921293)) (node (lf 131404458745999) (lf 117653784674332) (lf 131404458745999) (lf 131404458745999)) (node (lf 1712209) (lf 123157382692916) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 1144039658134306916) (lf 2023651) (lf 2023651))) (node (node (lf 46732801187861) (lf 8926396460) (lf 7010555469509138186272) (lf 46732801187861)) (node (lf 12416614568) (lf 15436333158) (lf 12416614568) (lf 12416614568)) (node (lf 119311441649815) (lf 113263388508236) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089087) (lf 1022407286104293408) (lf 2089087) (lf 2089087))) (node (node (lf 10478020867438799962124) (lf 963886877416013908) (lf 6936804530807277813808) (lf 10478020867438799962124)) (node (lf 1144019321196232862) (lf 963865983540641836) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 141302345441441) (lf 954865381624414266) (lf 141302345441441) (lf 141302345441441)) (node (lf 3195173) (lf 140751447810128) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1105927) (lf 3514795) (lf 1153025967741452302) (lf 1105927)) (node (lf 15637749927) (lf 98962086723612) (lf 17181474884) (lf 15637749927)) (node (lf 1663051) (lf 123156980039726) (lf 1663051) (lf 1663051)) (node (lf 8389533805) (lf 8412679184486756958292) (lf 8389533805) (lf 8389533805))) (node (node (lf 96217938927759) (lf 116557158711324) (lf 103364159832086) (lf 96217938927759)) (node (lf 11879694480) (lf 1144039658134208540) (lf 11879694480) (lf 11879694480)) (node (lf 123709085556881) (lf 8265060178308352278580) (lf 123709085556881) (lf 123709085556881)) (node (lf 8389566549) (lf 1044959917515800588) (lf 8389566549) (lf 8389566549))) (node (node (lf 963853893275631750) (lf 95666572230702) (lf 7969840204539308245024) (lf 963853893275631750)) (node (lf 103916399648923) (lf 112160789971020) (lf 103916399648923) (lf 103916399648923)) (node (lf 5973385241) (lf 117661971955796) (lf 5973385241) (lf 5973385241)) (node (lf 17249059068) (lf 1022431475628900388) (lf 17249059068) (lf 17249059068))) (node (node (lf 105014031999119) (lf 1135024762902249558) (lf 104465416306736) (lf 105014031999119)) (node (lf 5033730115) (lf 13690830892) (lf 5033730115) (lf 5033730115)) (node (lf 130307497435301) (lf 1144016568389943354) (lf 130307497435301) (lf 130307497435301)) (node (lf 3391797) (lf 8559955859918876213260) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1187975) (lf 3408241) (lf 6493974571253223391252) (lf 1187975)) (node (lf 12550758563) (lf 16912449564) (lf 12550758563) (lf 12550758563)) (node (lf 12249124497688531386436) (lf 7600977388355065577518) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584211023) (lf 1008923970718351446) (lf 7584211023) (lf 7584211023))) (node (node (lf 5435957261) (lf 102265185689658) (lf 91269800181786) (lf 5435957261)) (node (lf 33538930286629) (lf 10604118060) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430134419) (lf 8412670159695316156468) (lf 14430134419) (lf 14430134419)) (node (lf 8523800663) (lf 140754333843470) (lf 8523800663) (lf 8523800663))) (node (node (lf 12416393367) (lf 14362386518) (lf 1153035864554209312) (lf 12416393367)) (node (lf 68723570860085) (lf 1026937273877037140) (lf 68723570860085) (lf 68723570860085)) (node (lf 1558312547387064346) (lf 917594) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3293449) (lf 1022431476434206768) (lf 3293449) (lf 3293449))) (node (node (lf 123156108083344) (lf 126452763590758) (lf 17181311024) (lf 123156108083344)) (node (lf 97926681115941660810297348) (lf 102262098051116) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870068535266394278) (lf 954875277229064268) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3547567) (lf 6789194529629104635916) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155659) (lf 3244369) (lf 17181016076) (lf 155659)) (node (lf 1026919682161262724) (lf 10604118044) (lf 1153040264211398712) (lf 1026919682161262724)) (node (lf 127008023044291) (lf 117653784674348) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108407095464) (lf 9371981929517390020684) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 9597722763) (lf 3375485) (lf 103364025614356) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 113255738097692) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027448523) (lf 8486511175887282241582) (lf 14027448523) (lf 14027448523)) (node (lf 958547) (lf 1144039658134208602) (lf 958547) (lf 958547))) (node (node (lf 10134659219) (lf 95666437472300) (lf 17181130778) (lf 10134659219)) (node (lf 134702859460757) (lf 1008905283181477940) (lf 134702859460757) (lf 134702859460757)) (node (lf 1098995421161226388) (lf 1144013269855240244) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1711436586065756268) (lf 1044959918186889238) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 837756402512576650) (lf 112159112429644) (lf 6789194543922755797030) (lf 837756402512576650)) (node (lf 4228341807) (lf 1135032461027147876) (lf 4228341807) (lf 4228341807)) (node (lf 193520556769360) (lf 8265060181606887161914) (lf 193520556769360) (lf 193520556769360)) (node (lf 3162395) (lf 15235268670) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335443) (lf 3359067) (lf 7674593210272011567118) (lf 1335443)) (node (lf 3288670247) (lf 11677319196) (lf 1153049060572987452) (lf 3288670247)) (node (lf 7047094345) (lf 138546787516460) (lf 7047094345) (lf 7047094345)) (node (lf 1941707) (lf 1026933971449757774) (lf 1941707) (lf 1941707))) (node (node (lf 80999653353768227677749252) (lf 126452897726469) (lf 6493974572352735019030) (lf 80999653353768227677749252)) (node (lf 8781505959783715651726) (lf 1135024762163740700) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843434513) (lf 7527109350565335220276) (lf 62127843434513) (lf 62127843434513)) (node (lf 2056403) (lf 1022399588180606988) (lf 2056403) (lf 2056403))) (node (node (lf 117108257235091) (lf 810743599364210734) (lf 8560081971703559094304) (lf 117108257235091)) (node (lf 101716906541208) (lf 927843788423544890) (lf 101716906541208) (lf 101716906541208)) (node (lf 16577650887) (lf 123158993305676) (lf 16577650887) (lf 16577650887)) (node (lf 1720444884832075838) (lf 1022425977802244128) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 10805829787) (lf 1026937269984591879) (lf 7969822198936891752496) (lf 10805829787)) (node (lf 4228325425) (lf 1135002771930857516) (lf 4228325425) (lf 4228325425)) (node (lf 843875) (lf 9298113878533520130106) (lf 843875) (lf 843875)) (node (lf 3227943) (lf 1044959922616074328) (lf 3227943) (lf 3227943)))) (node (node (node (lf 581639) (lf 3457381) (lf 1153035863346249742) (lf 581639)) (node (lf 12416589993) (lf 1135006070465789980) (lf 1153040265150922822) (lf 12416589993)) (node (lf 5302214667) (lf 139649654702126) (lf 5302214667) (lf 5302214667)) (node (lf 7315693645) (lf 1135023662652145748) (lf 7315693645) (lf 7315693645))) (node (node (lf 6420178585566483398790) (lf 125353251864604) (lf 1153030366324899862) (lf 6420178585566483398790)) (node (lf 3959857203) (lf 139646433361948) (lf 3959857203) (lf 3959857203)) (node (lf 1008921229322190992) (lf 7822347327737772490804) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7852433461) (lf 1022405085873045518) (lf 7852433461) (lf 7852433461))) (node (node (lf 1677910037) (lf 954862085975212084) (lf 7674701306558673305632) (lf 1677910037)) (node (lf 9224227824150620029098) (lf 1135019266887614540) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709622509781) (lf 126458065109076) (lf 123709622509781) (lf 123709622509781)) (node (lf 17249042656) (lf 1044959919126413348) (lf 17249042656) (lf 17249042656))) (node (node (lf 7010483411371519295630) (lf 9060614234) (lf 1153029268558086192) (lf 7010483411371519295630)) (node (lf 13624713411) (lf 737324) (lf 13624713411) (lf 13624713411)) (node (lf 9003056068993060733092) (lf 9371954898024021098554) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3359035) (lf 84671790792716) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1187973) (lf 3506545) (lf 7969714097152671875092) (lf 1187973)) (node (lf 24741897609229) (lf 963872580610506780) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323589) (lf 8486430111093989425198) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449927727) (lf 8486511197877514797142) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731956877) (lf 116558836834388) (lf 101165404979226) (lf 9731956877)) (node (lf 93091568025198314593337380) (lf 11678236718) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972369429) (lf 8265105214304626065460) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577781975) (lf 1022413882368851988) (lf 16577781975) (lf 16577781975))) (node (node (lf 14563877013) (lf 1089648) (lf 127554087092256) (lf 14563877013)) (node (lf 4094074925) (lf 117658348109910) (lf 4094074925) (lf 4094074925)) (node (lf 17114603735) (lf 126458870415456) (lf 17114603735) (lf 17114603735)) (node (lf 3260685) (lf 140749300326448) (lf 3260685) (lf 3260685))) (node (node (lf 11208532131) (lf 139646903238768) (lf 103366441533496) (lf 11208532131)) (node (lf 117111747322053) (lf 112156226453548) (lf 117111747322053) (lf 117111747322053)) (node (lf 62129454243941) (lf 8265105227498765598796) (lf 62129454243941) (lf 62129454243941)) (node (lf 3342661) (lf 1153018271025725452) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391829) (lf 81373390077966) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 360476) (lf 7674701321951836094524) (lf 88859811084653856798556166)) (node (lf 8486466154191170060422) (lf 1144031961552699436) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909411) (lf 954876376740692046) (lf 909411) (lf 909411))) (node (node (lf 10403045515) (lf 3473789) (lf 8560145015501272629268) (lf 10403045515)) (node (lf 97318524477583) (lf 113257214492700) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040730831) (lf 1135002771931398190) (lf 16040730831) (lf 16040730831)) (node (lf 974899) (lf 1026943867859796064) (lf 974899) (lf 974899))) (node (node (lf 10403111059) (lf 102263507337260) (lf 90170691190816) (lf 10403111059)) (node (lf 9002839869819446395028) (lf 12483543098) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104419557713788998) (lf 117660227125306) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 14020088513050675347516) (lf 1022418280818081818) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 15944730714125) (lf 963883579015348302) (lf 103365233573926) (lf 15944730714125)) (node (lf 105015911243935) (lf 139648580960368) (lf 105015911243935) (lf 105015911243935)) (node (lf 15101272273) (lf 7822347331036307374138) (lf 15101272273) (lf 15101272273)) (node (lf 3440925) (lf 1022435875957178438) (lf 3440925) (lf 3440925)))) (node (node (node (lf 106501) (lf 3490139) (lf 1153018271159943182) (lf 106501)) (node (lf 3825541157) (lf 95663551791132) (lf 118760007204926) (lf 3825541157)) (node (lf 14564270279) (lf 7822230230848925761582) (lf 14564270279) (lf 14564270279)) (node (lf 1958059) (lf 1008919573745631310) (lf 1958059) (lf 1958059))) (node (node (lf 79174300680324) (lf 95666437472284) (lf 87970996813846) (lf 79174300680324)) (node (lf 3288719405) (lf 7516930076) (lf 3288719405) (lf 3288719405)) (node (lf 101553310987325458780586000) (lf 837768492777685044) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1728691) (lf 1022408384273760268) (lf 1728691) (lf 1728691))) (node (node (lf 954846693886673028) (lf 927837189676056622) (lf 7231952427191074488352) (lf 954846693886673028)) (node (lf 94905178124558541550665770) (lf 1008908581716361274) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076770979996205891734) (lf 116562057658446) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17249067247) (lf 16845635616) (lf 17249067247) (lf 17249067247))) (node (node (lf 105014166282383) (lf 116557158940756) (lf 7010609521500759752752) (lf 105014166282383)) (node (lf 4094107681) (lf 927840484519739436) (lf 4094107681) (lf 4094107681)) (node (lf 1859747) (lf 8412679170193105797178) (lf 1859747) (lf 1859747)) (node (lf 3391789) (lf 140753059471464) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1630343) (lf 3408231) (lf 5903633724897170210836) (lf 1630343)) (node (lf 3154485291) (lf 13825064988) (lf 1153040265822011472) (lf 3154485291)) (node (lf 13758980235) (lf 7896044228741662457902) (lf 13758980235) (lf 13758980235)) (node (lf 7315497005) (lf 1008922872280514644) (lf 7315497005) (lf 7315497005))) (node (node (lf 7600842271574514024582) (lf 126452897726492) (lf 1153049058022850582) (lf 7600842271574514024582)) (node (lf 12148170899) (lf 1294380) (lf 12148170899) (lf 12148170899)) (node (lf 5839167571) (lf 8412643138097551884340) (lf 5839167571) (lf 5839167571)) (node (lf 16443547861) (lf 1022418280012775438) (lf 16443547861) (lf 16443547861))) (node (node (lf 2214797333) (lf 98964972896308) (lf 107762877497376) (lf 2214797333)) (node (lf 9224227823600260169882) (lf 113260301598798) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709622493337) (lf 14362034262) (lf 123709622493337) (lf 123709622493337)) (node (lf 3449251) (lf 936839988602601510) (lf 3449251) (lf 3449251))) (node (node (lf 6509830169) (lf 1135030260326170720) (lf 7969930285327948841008) (lf 6509830169)) (node (lf 14161633475) (lf 917548) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798918) (lf 1144016568390123578) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506491) (lf 6789122472035066576908) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1253521) (lf 3424627) (lf 7010501419716539875348) (lf 1253521)) (node (lf 90673421238059478307651620) (lf 1135009369000722460) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1062963875027697860) (lf 7896161322331974303790) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 17114718439) (lf 8486529212276024311894) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805715085) (lf 117658348478550) (lf 103364428267546) (lf 10805715085)) (node (lf 103916265447603) (lf 963865988372807726) (lf 103916265447603) (lf 103916265447603)) (node (lf 12544308434414017740820) (lf 1008905279020679220) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1693418338862825528) (lf 1022435872601735188) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1269787) (lf 17046683655) (lf 6789194542823244169252) (lf 1269787)) (node (lf 8389107757) (lf 117658348290134) (lf 8389107757) (lf 8389107757)) (node (lf 17114603679) (lf 126459138850916) (lf 17114603679) (lf 17114603679)) (node (lf 3260687) (lf 1022420481854636088) (lf 3260687) (lf 3260687))) (node (node (lf 12013854883) (lf 95668115193884) (lf 7969849224932702535736) (lf 12013854883)) (node (lf 8412634141899923931268) (lf 954876376337989676) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274537) (lf 1008918473160212556) (lf 7047274537) (lf 7047274537)) (node (lf 3260743) (lf 7674692288364302270476) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597573) (lf 3539285) (lf 5903651735997144842254) (lf 1597573)) (node (lf 127005338427555) (lf 116553870049308) (lf 7969885255928744820796) (lf 127005338427555)) (node (lf 4899528773) (lf 7516930092) (lf 4899528773) (lf 4899528773)) (node (lf 811083) (lf 9298113889528636407886) (lf 811083) (lf 811083))) (node (node (lf 13624369291) (lf 3383707) (lf 1153035863748902932) (lf 13624369291)) (node (lf 96218744414351) (lf 1035944469373550620) (lf 96218744414351) (lf 96218744414351)) (node (lf 13893197967) (lf 113261777895476) (lf 13893197967) (lf 13893197967)) (node (lf 2023669) (lf 1144037459111051360) (lf 2023669) (lf 2023669))) (node (node (lf 14161240211) (lf 116553870049287) (lf 91270202834976) (lf 14161240211)) (node (lf 466997) (lf 14362591318) (lf 466997) (lf 466997)) (node (lf 14564384967) (lf 126456320278586) (lf 14564384967) (lf 14564384967)) (node (lf 9445872513900345131196) (lf 1022435873004388378) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 33537319477269) (lf 113258758275150) (lf 114360350015526) (lf 33537319477269)) (node (lf 105015844126878) (lf 837765192095219756) (lf 105015844126878) (lf 105015844126878)) (node (lf 15101206689) (lf 927843785336537146) (lf 15101206689) (lf 15101206689)) (node (lf 3211553) (lf 13959454800) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1155205) (lf 3408225) (lf 7674692289463813898254) (lf 1155205)) (node (lf 7046897705) (lf 837768490630152220) (lf 1153030369411907652) (lf 7046897705)) (node (lf 15638012101) (lf 102266258800686) (lf 15638012101) (lf 15638012101)) (node (lf 1663147) (lf 9371972923417646891086) (lf 1663147) (lf 1663147))) (node (node (lf 9961448974183116652550) (lf 229383) (lf 7305658333195195957270) (lf 9961448974183116652550)) (node (lf 91882494582086001678942224) (lf 1135030259721961500) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 114912858317001) (lf 9371783757939645825076) (lf 114912858317001) (lf 114912858317001)) (node (lf 958565) (lf 1022431474018287628) (lf 958565) (lf 958565))) (node (node (lf 10256777027746147745798) (lf 1008901983103090734) (lf 8560118000500578123808) (lf 10256777027746147745798)) (node (lf 105016045559987) (lf 1144016570537721914) (lf 105016045559987) (lf 105016045559987)) (node (lf 6510288983) (lf 125358150811726) (lf 6510288983) (lf 6510288983)) (node (lf 17114718399) (lf 1022408385884373028) (lf 17114718399) (lf 17114718399))) (node (node (lf 10671579287) (lf 1026938371710943318) (lf 8560136023695180660784) (lf 10671579287)) (node (lf 1441185969646010400) (lf 98963563118636) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 107598678076773038304280612) (lf 1008908577555562554) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522861) (lf 5682263784414951669772) (lf 3522861) (lf 3522861)))) (node (node (node (lf 335889) (lf 3391851) (lf 6789095454835348815892) (lf 335889)) (node (lf 3959775267) (lf 15033171996) (lf 127557845188696) (lf 3959775267)) (node (lf 1679437) (lf 8486340039101441851438) (lf 1679437) (lf 1679437)) (node (lf 138554371768524) (lf 1035944470044786772) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 3288473615) (lf 10604306476) (lf 87971265249306) (lf 3288473615)) (node (lf 1482805) (lf 116558836432940) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 9371873829932193398836) (lf 14430150867) (lf 14430150867)) (node (lf 1040503) (lf 1022435872199081998) (lf 1040503) (lf 1040503))) (node (node (lf 5972959257) (lf 13691297868) (lf 8560181050895361425440) (lf 5972959257)) (node (lf 4094124061) (lf 1135020366399242318) (lf 4094124061) (lf 4094124061)) (node (lf 977398781112287384) (lf 138552827412566) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3178761) (lf 828759095103651888) (lf 3178761) (lf 3178761))) (node (node (lf 1008894837821472912) (lf 125353251962980) (lf 118759067680816) (lf 1008894837821472912)) (node (lf 55531042054213) (lf 954865381221548076) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608413863) (lf 8412643151291691417676) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408193) (lf 8560009903114404757516) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1646745) (lf 3408249) (lf 7674638249566820237332) (lf 1646745)) (node (lf 1433647) (lf 1008918473160097820) (lf 1433647) (lf 1433647)) (node (lf 1062962225558880396) (lf 8265105211006091182126) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17114718383) (lf 9372081014206750490710) (lf 17114718383) (lf 17114718383))) (node (node (lf 14027071633) (lf 10604290160) (lf 107762474844186) (lf 14027071633)) (node (lf 99517816152213) (lf 95668115734574) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704738771141) (lf 1144013269855060020) (lf 134704738771141) (lf 134704738771141)) (node (lf 1024123) (lf 1022405086409916438) (lf 1024123) (lf 1024123))) (node (node (lf 10404224881745549475850) (lf 102263507779642) (lf 6936804524210208047140) (lf 10404224881745549475850)) (node (lf 68723570810909) (lf 10604118106) (lf 68723570810909) (lf 68723570810909)) (node (lf 17114456223) (lf 15435956326) (lf 17114456223) (lf 17114456223)) (node (lf 3277077) (lf 972878682836893752) (lf 3277077) (lf 3277077))) (node (node (lf 55528894341157) (lf 112160789856284) (lf 107764488110136) (lf 55528894341157)) (node (lf 1630279) (lf 113257214492716) (lf 1630279) (lf 1630279)) (node (lf 7584161865) (lf 1144026463994593356) (lf 7584161865) (lf 7584161865)) (node (lf 3391821) (lf 1153025967607234572) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 286725) (lf 3440975) (lf 118756651761676) (lf 286725)) (node (lf 810740302977712260) (lf 123155906297884) (lf 114361557975096) (lf 810740302977712260)) (node (lf 98531217821732469624815622) (lf 116555749425196) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1049465172316979368) (lf 1026932872743518284) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1812045835) (lf 3539321) (lf 101165002326036) (lf 1812045835)) (node (lf 34637904994319) (lf 1144026463994478620) (lf 34637904994319) (lf 34637904994319)) (node (lf 12322920481182758551622) (lf 1026916379263713326) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 13577312605488510795824) (lf 1144037459110920282) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3422724115) (lf 139648581017726) (lf 118757591285786) (lf 3422724115)) (node (lf 134702591025317) (lf 918833290633904180) (lf 134702591025317) (lf 134702591025317)) (node (lf 972894631594852500) (lf 1026919678603984948) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2089211) (lf 1022431474689376278) (lf 2089211) (lf 2089211))) (node (node (lf 102265185853586) (lf 954875280114745420) (lf 114360215797796) (lf 102265185853586)) (node (lf 16912982202) (lf 1135030262003892320) (lf 16912982202) (lf 16912982202)) (node (lf 139652339712158) (lf 139654889193596) (lf 139652339712158) (lf 139652339712158)) (node (lf 3277079) (lf 140754334187576) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1204363) (lf 3227993) (lf 7674584203072756809742) (lf 1204363)) (node (lf 1035923583015338118) (lf 7516553244) (lf 8560262131081817030716) (lf 1035923583015338118)) (node (lf 5973286981) (lf 1144037459110920236) (lf 5973286981) (lf 5973286981)) (node (lf 1958125) (lf 963883577471844430) (lf 1958125) (lf 1958125))) (node (node (lf 42333143965709) (lf 3539327) (lf 1153049057888632852) (lf 42333143965709)) (node (lf 7010555477762724118670) (lf 1008923970718318620) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 53331750412365) (lf 12080513076) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023635) (lf 1135033558256975974) (lf 2023635) (lf 2023635))) (node (node (lf 83417800140907063963435012) (lf 9060614188) (lf 7674638256163890004000) (lf 83417800140907063963435012)) (node (lf 12416614552) (lf 1294448) (lf 12416614552) (lf 12416614552)) (node (lf 14430134471) (lf 116561923440716) (lf 14430134471) (lf 14430134471)) (node (lf 1720444884832141422) (lf 1022408385615937568) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 88521357615255) (lf 963886874261880839) (lf 7010591507102250238000) (lf 88521357615255)) (node (lf 4228358201) (lf 95663551791148) (lf 4228358201) (lf 4228358201)) (node (lf 141302345375905) (lf 8265096210403906191418) (lf 141302345375905) (lf 141302345375905)) (node (lf 3309861) (lf 140752723771472) (lf 3309861) (lf 3309861)))) (node (node (node (lf 122887) (lf 3375461) (lf 1153029266276384782) (lf 122887)) (node (lf 11879653541) (lf 1008905279020367900) (lf 1153049061109858372) (lf 11879653541)) (node (lf 5302231115) (lf 125356003328046) (lf 5302231115) (lf 5302231115)) (node (lf 7584194637) (lf 963886876006727764) (lf 7584194637) (lf 7584194637))) (node (node (lf 96217938911371) (lf 116553869918215) (lf 1153024868766679062) (lf 96217938911371)) (node (lf 97318457376912) (lf 126451354222620) (lf 97318457376912) (lf 97318457376912)) (node (lf 1008921229322191048) (lf 8412634130898297126964) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8389566517) (lf 1022398488803180558) (lf 8389566517) (lf 8389566517))) (node (node (lf 963857191877664902) (lf 1135002772535476270) (lf 103364830920736) (lf 963857191877664902)) (node (lf 103916399583387) (lf 1008918477321011276) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510288969) (lf 14227816532) (lf 6510288969) (lf 6510288969)) (node (lf 141304291885280) (lf 936838890701586468) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 10671546511) (lf 1144031961552699399) (lf 8560145030894435418160) (lf 10671546511)) (node (lf 5033746499) (lf 13825065004) (lf 5033746499) (lf 5033746499)) (node (lf 9003074085041039229124) (lf 8412724206189379584058) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3424565) (lf 82472767504396) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1253511) (lf 3441009) (lf 6789122476433113088020) (lf 1253511)) (node (lf 12550758539) (lf 17046683676) (lf 12550758539) (lf 12550758539)) (node (lf 12249124497688531386380) (lf 8265060175009817395246) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7584210991) (lf 1026938369496268886) (lf 7584210991) (lf 7584210991))) (node (node (lf 3288604689) (lf 112160790339660) (lf 96767358402586) (lf 3288604689)) (node (lf 33538930286613) (lf 138549069316140) (lf 33538930286613) (lf 33538930286613)) (node (lf 963886882651390098) (lf 954862084565925940) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 7986798679) (lf 1022401787740766228) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563877015) (lf 1089626) (lf 118757993938976) (lf 14563877015)) (node (lf 33539064438813) (lf 116558836662356) (lf 33539064438813) (lf 33539064438813)) (node (lf 1558312547386998810) (lf 16912449626) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3326217) (lf 1022435874480783408) (lf 3326217) (lf 3326217))) (node (node (lf 2617548835) (lf 1135033558861054054) (lf 1153049059767681072) (lf 2617548835)) (node (lf 117111747289283) (lf 1135009369000722476) (lf 117111747289283) (lf 117111747289283)) (node (lf 8781695141208057757862) (lf 9298113888429124780108) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3195205) (lf 7674638245168773726220) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 286731) (lf 3260753) (lf 1153049057351761932) (lf 286731)) (node (lf 1026919682362613892) (lf 138549069316124) (lf 127555697705016) (lf 1026919682362613892)) (node (lf 127008023109831) (lf 1008923970718318636) (lf 127008023109831) (lf 127008023109831)) (node (lf 909421) (lf 1144026463994773580) (lf 909421) (lf 909421))) (node (node (lf 10403029131) (lf 3391869) (lf 8560136008302017871892) (lf 10403029131)) (node (lf 97318524510375) (lf 1008919572671741980) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912858300559) (lf 1008901981559586862) (lf 114912858300559) (lf 114912858300559)) (node (lf 958515) (lf 138546787516506) (lf 958515) (lf 958515))) (node (node (lf 10403094675) (lf 95666571690028) (lf 1153049058291286042) (lf 10403094675)) (node (lf 6936804533563976614036) (lf 1026919681690992692) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098997070629994644) (lf 112162668904506) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 14020088513050675347516) (lf 1022407285701640218) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 18143888236565) (lf 1135019265209892940) (lf 8560081975002093977638) (lf 18143888236565)) (node (lf 8523341883) (lf 1144039660281905252) (lf 8523341883) (lf 8523341883)) (node (lf 193520556769312) (lf 8412634134196832010298) (lf 193520556769312) (lf 193520556769312)) (node (lf 3195163) (lf 1022425980218163268) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597587) (lf 3391835) (lf 1153012773601722382) (lf 1597587)) (node (lf 3825541159) (lf 918829986595848220) (lf 114361960628286) (lf 3825541159)) (node (lf 7047159881) (lf 139646433361964) (lf 7047159881) (lf 7047159881)) (node (lf 1941675) (lf 113257214591054) (lf 1941675) (lf 1941675))) (node (node (lf 81000833945388945089052676) (lf 2953019397) (lf 6789122477532624715798) (lf 81000833945388945089052676)) (node (lf 8781505959783715618958) (lf 123151745499164) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62128917192781) (lf 7600896326860307644468) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056371) (lf 1022401787203895308) (lf 2056371) (lf 2056371))) (node (node (lf 117110136283283) (lf 11678031918) (lf 1153018272367902752) (lf 117110136283283)) (node (lf 1531963) (lf 954865386187817018) (lf 1531963) (lf 1531963)) (node (lf 14430036119) (lf 125358016593996) (lf 14430036119) (lf 14430036119)) (node (lf 14093884496544902529086) (lf 1022431475360464928) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88521357582479) (lf 1035944471454072916) (lf 101166881374256) (lf 88521357582479)) (node (lf 4228325409) (lf 1144009971319816236) (lf 4228325409) (lf 4228325409)) (node (lf 1876195) (lf 9371900854828492554298) (lf 1876195) (lf 1876195)) (node (lf 3260711) (lf 15571116136) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1171591) (lf 3506533) (lf 1153040261392826382) (lf 1171591)) (node (lf 15637815465) (lf 1144013269854748700) (lf 17181491270) (lf 15637815465)) (node (lf 6107521091) (lf 7527109347266800336942) (lf 6107521091) (lf 6107521091)) (node (lf 7315693613) (lf 1144030862041104468) (lf 7315693613) (lf 7315693613))) (node (node (lf 7600770206283894702214) (lf 125351036682247) (lf 114359276273686) (lf 7600770206283894702214)) (node (lf 3959840787) (lf 1144052852273938460) (lf 3959840787) (lf 3959840787)) (node (lf 1008921229322158224) (lf 7896134304032744914996) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16980549861) (lf 1022407284896333838) (lf 16980549861) (lf 16980549861))) (node (node (lf 2214797335) (lf 98964972716084) (lf 7969849211738563002400) (lf 2214797335)) (node (lf 9224227824150620029082) (lf 1144026466142371916) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 119311441764553) (lf 14227996756) (lf 119311441764553) (lf 119311441764553)) (node (lf 3162371) (lf 1022413883576811558) (lf 3162371) (lf 3162371))) (node (node (lf 1318945) (lf 138547525812314) (lf 7969885249331675054128) (lf 1318945)) (node (lf 14161584323) (lf 15033172012) (lf 14161584323) (lf 14161584323)) (node (lf 9003074083391570215076) (lf 1026922977138868282) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391803) (lf 8559982881516640485388) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1253509) (lf 3539313) (lf 87970862596116) (lf 1253509)) (node (lf 26941055082509) (lf 102260621656092) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 927837188266770478) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735119) (lf 1008923971792142422) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805715087) (lf 116558836850772) (lf 1153022670011826202) (lf 10805715087)) (node (lf 93091568025198314593337364) (lf 837765198806204462) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972254741) (lf 963869283820683316) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852597337) (lf 1022418280415428628) (lf 7852597337) (lf 7852597337))) (node (node (lf 12416458905) (lf 1106032) (lf 17181179936) (lf 12416458905)) (node (lf 4094074909) (lf 1008923974879150166) (lf 4094074909) (lf 4094074909)) (node (lf 15101255839) (lf 15033303136) (lf 15101255839) (lf 15101255839)) (node (lf 3162383) (lf 140752723509296) (lf 3162383) (lf 3162383))) (node (node (lf 11476967587) (lf 139647037456496) (lf 8560136028093227171896) (lf 11476967587)) (node (lf 125907840344261) (lf 1008918473160097836) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274597) (lf 8412679180088710447180) (lf 7047274597) (lf 7047274597)) (node (lf 3162439) (lf 6936804511016068513804) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138821) (lf 3424597) (lf 1153002877996924942) (lf 1138821)) (node (lf 10847144904496058220550) (lf 102258474057756) (lf 104466221613116) (lf 10847144904496058220550)) (node (lf 8486466157489772093574) (lf 123151745499180) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1007727) (lf 8265096221399022469198) (lf 1007727) (lf 1007727))) (node (node (lf 11476787339) (lf 3506557) (lf 1153025968144105492) (lf 11476787339)) (node (lf 131403519221927) (lf 963886874261880860) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027448463) (lf 1144009971320356910) (lf 14027448463) (lf 14027448463)) (node (lf 811059) (lf 9371972933313251541088) (lf 811059) (lf 811059))) (node (node (lf 12013723795) (lf 102263641554988) (lf 8560027928508030550048) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 13691502668) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104419557713788950) (lf 12482986042) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 141304224719037) (lf 1022420479841370138) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 33537051025429) (lf 1008919575154917454) (lf 104464745218086) (lf 33537051025429)) (node (lf 140200551866543) (lf 1144052854421438588) (lf 140200551866543) (lf 140200551866543)) (node (lf 17248821465) (lf 7896134307331279798330) (lf 17248821465) (lf 17248821465)) (node (lf 3490077) (lf 15235334214) (lf 3490077) (lf 3490077)))) (node (node (node (lf 172037) (lf 3539291) (lf 7674674275065304383502) (lf 172037)) (node (lf 7046766629) (lf 1008901980485435420) (lf 1153040264614051902) (lf 7046766629)) (node (lf 15638012103) (lf 7896017207143898185774) (lf 15638012103) (lf 15638012103)) (node (lf 1859787) (lf 9371954909019137376334) (lf 1859787) (lf 1859787))) (node (node (lf 918813498284261508) (lf 95666571690012) (lf 8560009908611962896406) (lf 918813498284261508)) (node (lf 62125695688749) (lf 138546787336220) (lf 62125695688749) (lf 62125695688749)) (node (lf 101553901283135817486237712) (lf 8264979113515059462196) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9224480056518695862450) (lf 1022413881831981068) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 954862087049461892) (lf 927837189810274350) (lf 7674674284960909033504) (lf 954862087049461892)) (node (lf 94905178124558541550665754) (lf 1026922980225876026) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777753) (lf 117661569302606) (lf 1777753) (lf 1777753)) (node (lf 17249067199) (lf 1044959918857977888) (lf 17249067199) (lf 17249067199))) (node (node (lf 10805829775) (lf 116555749425159) (lf 7674692308155511570480) (lf 10805829775)) (node (lf 4094042145) (lf 954862082686615596) (lf 4094042145) (lf 4094042145)) (node (lf 1876069) (lf 963872582355566650) (lf 1876069) (lf 1876069)) (node (lf 3440941) (lf 5903597691702104670220) (lf 3440941) (lf 3440941)))) (node (node (node (lf 139271) (lf 3424615) (lf 6789077440436839301140) (lf 139271)) (node (lf 3959791659) (lf 14227767324) (lf 127557308317776) (lf 3959791659)) (node (lf 13893198019) (lf 837765194242801710) (lf 13893198019) (lf 13893198019)) (node (lf 16980484325) (lf 8486529211176512684116) (lf 16980484325) (lf 16980484325))) (node (node (lf 1187857) (lf 8926396444) (lf 6493974574551758274586) (lf 1187857)) (node (lf 12550824099) (lf 102265185058860) (lf 12550824099) (lf 12550824099)) (node (lf 6107603027) (lf 8486430114392524308532) (lf 6107603027) (lf 6107603027)) (node (lf 16443547829) (lf 1022425976594284558) (lf 16443547829) (lf 16443547829))) (node (node (lf 3825410069) (lf 1135006071070359604) (lf 7674737335355692335136) (lf 3825410069)) (node (lf 1548349) (lf 1008919576832639054) (lf 1548349) (lf 1548349)) (node (lf 1008925627905638600) (lf 123159664394326) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3514795) (lf 1022435873809694758) (lf 3514795) (lf 3514795))) (node (node (lf 6509830161) (lf 1144037459580928096) (lf 114361021104176) (lf 6509830161)) (node (lf 8338874188302428700867) (lf 16912449580) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798886) (lf 9372080998813587701818) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522875) (lf 6936696424625011425292) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1384593) (lf 3539315) (lf 90169885884436) (lf 1384593)) (node (lf 90673421238059478307651596) (lf 1144016568389681180) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 936861435992506508) (lf 954858784554647598) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16040911055) (lf 1026938370301657174) (lf 16040911055) (lf 16040911055))) (node (node (lf 11879456909) (lf 10603937797) (lf 1153024869035114522) (lf 11879456909)) (node (lf 101716973740181) (lf 95668115554350) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311307530437) (lf 1026919677798596660) (lf 119311307530437) (lf 119311307530437)) (node (lf 1693418338862694456) (lf 15234924564) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 50029725442067) (lf 102263507599418) (lf 6936768495413189017636) (lf 50029725442067)) (node (lf 8389107741) (lf 1135024764445753430) (lf 8389107741) (lf 8389107741)) (node (lf 17114521807) (lf 15301738596) (lf 17114521807) (lf 17114521807)) (node (lf 3326223) (lf 1022431476971077688) (lf 3326223) (lf 3326223))) (node (node (lf 8338730055520019054755) (lf 98966650126364) (lf 104465953177656) (lf 8338730055520019054755)) (node (lf 8412670170696942895236) (lf 963883575726948396) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7584161893) (lf 1026932871938129996) (lf 7584161893) (lf 7584161893)) (node (lf 3293511) (lf 7969840193544191967244) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 6493974567954688507918) (lf 1138823)) (node (lf 783718705347707014) (lf 117653515894812) (lf 7969930291925018607676) (lf 783718705347707014)) (node (lf 5436416071) (lf 139646433181740) (lf 5436416071) (lf 5436416071)) (node (lf 811051) (lf 9371900865823608832078) (lf 811051) (lf 811051))) (node (node (lf 7453250302387237781643) (lf 3408255) (lf 118757188632596) (lf 7453250302387237781643)) (node (lf 105015105904783) (lf 116555749425180) (lf 105015105904783) (lf 105015105904783)) (node (lf 13893165199) (lf 116560312827956) (lf 13893165199) (lf 13893165199)) (node (lf 2007267) (lf 9372081019704308629600) (lf 2007267) (lf 2007267))) (node (node (lf 7748434236364146507923) (lf 8926216236) (lf 1153012774809681952) (lf 7748434236364146507923)) (node (lf 466985) (lf 1294426) (lf 466985) (lf 466985)) (node (lf 16577667287) (lf 12483166266) (lf 16577667287) (lf 16577667287)) (node (lf 1153060609606975676) (lf 15234973722) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 33537319477261) (lf 1135020364721520718) (lf 8560226090190170095654) (lf 33537319477261)) (node (lf 139650796044462) (lf 918829986595848236) (lf 139650796044462) (lf 139650796044462)) (node (lf 17248821409) (lf 9298086856935755857978) (lf 17248821409) (lf 17248821409)) (node (lf 3244321) (lf 15235416144) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1220741) (lf 3440993) (lf 103363622961166) (lf 1220741)) (node (lf 11342766245) (lf 927840484519739420) (lf 1153035866970128452) (lf 11342766245)) (node (lf 14564335817) (lf 116559910174766) (lf 14564335817) (lf 14564335817)) (node (lf 9224444023323630321834) (lf 1135020364117442638) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 9961593089371192508422) (lf 1105948) (lf 1153018271696814102) (lf 9961593089371192508422)) (node (lf 97318457376912) (lf 1144037459110920220) (lf 97318457376912) (lf 97318457376912)) (node (lf 123709085573325) (lf 7600977391653600460852) (lf 123709085573325) (lf 123709085573325)) (node (lf 958549) (lf 1022435872064864268) (lf 958549) (lf 958549))) (node (node (lf 1252047977019793414) (lf 1026916381478387758) (lf 1153022670414479392) (lf 1252047977019793414)) (node (lf 105016045559979) (lf 927853684028194892) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332287348761) (lf 13825343566) (lf 53332287348761) (lf 53332287348761)) (node (lf 9445881521099734106302) (lf 1022420480512458788) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 105014032031887) (lf 1026938369496236039) (lf 1153024870511509552) (lf 105014032031887)) (node (lf 1441185969645944864) (lf 1135006070465789996) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 107598678076771388835266596) (lf 1026922976333479994) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457327) (lf 5903624713299868942348) (lf 3457327) (lf 3457327)))) (node (node (node (lf 598033) (lf 3457387) (lf 6936669407425293664276) (lf 598033)) (node (lf 11745452195) (lf 15301640220) (lf 17181638744) (lf 11745452195)) (node (lf 44535388921869) (lf 837765195719196718) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 9371981933915436531796) (lf 1957999) (lf 1957999))) (node (node (lf 5435957263) (lf 95668115922990) (lf 8560009910810986151962) (lf 5435957263)) (node (lf 31339638579237) (lf 117658348077100) (lf 31339638579237) (lf 31339638579237)) (node (lf 14295916739) (lf 7896161325630509187124) (lf 14295916739) (lf 14295916739)) (node (lf 974951) (lf 15234875406) (lf 974951) (lf 974951))) (node (node (lf 5973155865) (lf 13825515598) (lf 7969930276531855818784) (lf 5973155865)) (node (lf 8389107771) (lf 1144027565653999694) (lf 8389107771) (lf 8389107771)) (node (lf 1008925627905540248) (lf 139652339056726) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3211529) (lf 1022424879364341808) (lf 3211529) (lf 3211529))) (node (node (lf 123156108132504) (lf 1135032459349426276) (lf 8560262124484747264048) (lf 123156108132504)) (node (lf 55531042086981) (lf 963872580610506796) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143297191) (lf 9298086866831360507980) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440961) (lf 1153009474932572172) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1646761) (lf 3424633) (lf 96766955749396) (lf 1646761)) (node (lf 26941189349415) (lf 1026932871938015260) (lf 26941189349415) (lf 26941189349415)) (node (lf 1062963875027648652) (lf 963865985285799982) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16040714415) (lf 1026943867054456922) (lf 16040714415) (lf 16040714415))) (node (node (lf 14027202705) (lf 10604306544) (lf 108861986488346) (lf 14027202705)) (node (lf 103916265447589) (lf 1135002774213197870) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311307415701) (lf 1008905280094470196) (lf 119311307415701) (lf 119311307415701)) (node (lf 1040507) (lf 1022407285433204758) (lf 1040507) (lf 1040507))) (node (node (lf 102815008776339) (lf 102263641997370) (lf 101166076067876) (lf 102815008776339)) (node (lf 68723570745373) (lf 138549069316186) (lf 68723570745373) (lf 68723570745373)) (node (lf 139653010866382) (lf 138553901154406) (lf 139653010866382) (lf 139653010866382)) (node (lf 3326229) (lf 15235219512) (lf 3326229) (lf 3326229))) (node (node (lf 88253503491431971867082756) (lf 113260301500444) (lf 1153029269094957112) (lf 88253503491431971867082756)) (node (lf 56630151028807) (lf 1144027563506122796) (lf 56630151028807) (lf 56630151028807)) (node (lf 7584161833) (lf 8412724216084984234060) (lf 7584161833) (lf 7584161833)) (node (lf 3440973) (lf 108861046964236) (lf 3440973) (lf 3440973)))))) (node (node (node (node (node (lf 548869) (lf 3457359) (lf 1153040261258608652) (lf 548869)) (node (lf 1026913085091496068) (lf 125354929586204) (lf 1153035866164822072) (lf 1026913085091496068)) (node (lf 98531217821735768226848774) (lf 1135023662652096556) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1049465172316979368) (lf 9371972922318135263308) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1812062219) (lf 3187075) (lf 1153022669609173012) (lf 1812062219)) (node (lf 34637770743823) (lf 954876376337989660) (lf 34637770743823) (lf 34637770743823)) (node (lf 100949364581849158054887438) (lf 95665028546606) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 13577312604388730732592) (lf 1035953265466703962) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1812127763) (lf 139648580960263) (lf 1153040262198132762) (lf 1812127763)) (node (lf 134702591025301) (lf 927840489888661556) (lf 134702591025301) (lf 134702591025301)) (node (lf 1098997070630109332) (lf 9371972909123995729972) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2056379) (lf 1022435872735952918) (lf 2056379) (lf 2056379))) (node (node (lf 102265185853578) (lf 1008918475643289676) (lf 1153035864822644772) (lf 102265185853578)) (node (lf 16912982196) (lf 1144037461258649696) (lf 16912982196) (lf 16912982196)) (node (lf 1843297) (lf 7600977394952135344186) (lf 1843297) (lf 1843297)) (node (lf 3293463) (lf 1022435875286089788) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335435) (lf 3277145) (lf 1153011674090078222) (lf 1335435)) (node (lf 1384489) (lf 138546786959388) (lf 127555966140476) (lf 1384489)) (node (lf 7047028805) (lf 125351842578476) (lf 7047028805) (lf 7047028805)) (node (lf 1941731) (lf 9371909873022863589454) (lf 1941731) (lf 1941731))) (node (node (lf 42334217707533) (lf 10604306437) (lf 6493947550754970746902) (lf 42334217707533)) (node (lf 8781505959783715651750) (lf 1026938369496236060) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843434573) (lf 138550545711156) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023603) (lf 1144040757645934694) (lf 2023603) (lf 2023603))) (node (node (lf 83418980732527781374738436) (lf 138547391594540) (lf 7969786161343779700768) (lf 83418980732527781374738436)) (node (lf 101716906541208) (lf 16912728188) (lf 101716906541208) (lf 101716906541208)) (node (lf 14430134423) (lf 117661435084876) (lf 14430134423) (lf 14430134423)) (node (lf 14093884496544902529086) (lf 1022413883174158368) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88521357615247) (lf 1008922873689800788) (lf 7231952435987167510576) (lf 88521357615247)) (node (lf 4228358193) (lf 1008901980485435436) (lf 4228358193) (lf 4228358193)) (node (lf 1153045214162190496) (lf 8412670162993851039802) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3162407) (lf 14496325720) (lf 3162407) (lf 3162407)))) (node (node (node (lf 188423) (lf 3391845) (lf 1153030365788028942) (lf 188423)) (node (lf 12416524453) (lf 1026919677798285340) (lf 1153035867104346182) (lf 12416524453)) (node (lf 6107537483) (lf 11677859886) (lf 6107537483) (lf 6107537483)) (node (lf 7584194605) (lf 9371909876321398472788) (lf 7584194605) (lf 7584194605))) (node (node (lf 113811198697611) (lf 117656804573212) (lf 104463671476246) (lf 113811198697611)) (node (lf 11879645328) (lf 1135033558256893980) (lf 11879645328) (lf 11879645328)) (node (lf 8265082710607389065360) (lf 918833287546896436) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7852564565) (lf 1022399588314824718) (lf 7852564565) (lf 7852564565))) (node (node (lf 963857191810515078) (lf 1144009971790233646) (lf 8560136014899087638560) (lf 963857191810515078)) (node (lf 105015911276699) (lf 1026932875830526028) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510288921) (lf 123159530176596) (lf 6510288921) (lf 6510288921)) (node (lf 141304291885280) (lf 1022435873675477028) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 12819095703) (lf 125353251864666) (lf 1153025970023153712) (lf 12819095703)) (node (lf 5570617411) (lf 14227767340) (lf 5570617411) (lf 5570617411)) (node (lf 9003074085041039229092) (lf 1008908578629353530) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3473717) (lf 5903651734897633214476) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1384583) (lf 3457393) (lf 6936696429023057936404) (lf 1384583)) (node (lf 26941055131685) (lf 927843783054671900) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249124496039062568972) (lf 918829989012013102) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523735143) (lf 117655261102166) (lf 8523735143) (lf 8523735143))) (node (node (lf 5436088337) (lf 113260301500421) (lf 1153018271965249562) (lf 5436088337)) (node (lf 31339638464533) (lf 139648580960300) (lf 31339638464533) (lf 31339638464533)) (node (lf 1744981) (lf 9371900851529957670964) (lf 1744981) (lf 1744981)) (node (lf 17114783975) (lf 1022407285298987028) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805780629) (lf 15301910628) (lf 8560262115688654241824) (lf 10805780629)) (node (lf 68723570860077) (lf 1135023664934125652) (lf 68723570860077) (lf 68723570860077)) (node (lf 12765696388194831515674) (lf 17046683738) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195149) (lf 15235153968) (lf 3195149) (lf 3195149))) (node (node (lf 2885984291) (lf 138547391594608) (lf 7010609525898806263864) (lf 2885984291)) (node (lf 125907840311491) (lf 1144016568389681196) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870067985174806694) (lf 9371900864724097204300) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227973) (lf 96766418878476) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 286739) (lf 3342673) (lf 5903624714399380570126) (lf 286739)) (node (lf 1368103) (lf 139648580960284) (lf 17181376568) (lf 1368103)) (node (lf 7896134315035445444742) (lf 117655261069356) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 893003) (lf 9372081008709192351820) (lf 893003) (lf 893003))) (node (node (lf 11476770955) (lf 3416479) (lf 1153024868632461332) (lf 11476770955)) (node (lf 97318524510351) (lf 1026933971449659420) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027448519) (lf 9298167915131978907694) (lf 14027448519) (lf 14027448519)) (node (lf 974947) (lf 139646433362010) (lf 974947) (lf 974947))) (node (node (lf 12013707411) (lf 98964972404780) (lf 6789140497428692369440) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 98966650617908) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 113262180548666) (lf 1761367) (lf 1761367)) (node (lf 1711436586065756220) (lf 1022408385213284378) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 18143888236557) (lf 954876379626373198) (lf 1153018272770555942) (lf 18143888236557)) (node (lf 8523341871) (lf 1144040759793533030) (lf 8523341871) (lf 8523341871)) (node (lf 193520556703776) (lf 918836586081779770) (lf 193520556703776) (lf 193520556703776)) (node (lf 3277083) (lf 15235317828) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597603) (lf 3440987) (lf 7674638246268285353998) (lf 1597603)) (node (lf 7046766631) (lf 927837185984806940) (lf 8560226103384309628990) (lf 7046766631)) (node (lf 13490512069) (lf 98967723868206) (lf 13490512069) (lf 13490512069)) (node (lf 1958115) (lf 8412724217184495861838) (lf 1958115) (lf 1958115))) (node (node (lf 81000834017446539126980612) (lf 8925839388) (lf 7674566193072293806102) (lf 81000834017446539126980612)) (node (lf 8781505959233624260750) (lf 125351037190172) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843418129) (lf 7822257255745224917044) (lf 62127843418129) (lf 62127843418129)) (node (lf 1859795) (lf 1022405085738827788) (lf 1859795) (lf 1859795))) (node (node (lf 117110136316053) (lf 837765197128482862) (lf 6936804522011184791584) (lf 117110136316053)) (node (lf 34638576115739) (lf 963872585442574394) (lf 34638576115739) (lf 34638576115739)) (node (lf 16577650839) (lf 13691125836) (lf 16577650839) (lf 16577650839)) (node (lf 17249067255) (lf 1022435873407041568) (lf 17249067255) (lf 17249067255))) (node (node (lf 105014166282391) (lf 1035944469373550599) (lf 8560118009296671146032) (lf 105014166282391)) (node (lf 4228259873) (lf 12080021548) (lf 4228259873) (lf 4228259873)) (node (lf 1892579) (lf 963872580879171642) (lf 1892579) (lf 1892579)) (node (lf 3309863) (lf 2097379) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1237127) (lf 3539301) (lf 17181032462) (lf 1237127)) (node (lf 15637881001) (lf 12482723868) (lf 1153049061244076102) (lf 15637881001)) (node (lf 13893214411) (lf 7600896323561772761134) (lf 13893214411) (lf 13893214411)) (node (lf 8389501005) (lf 8412724220483030745172) (lf 8389501005) (lf 8389501005))) (node (node (lf 7600842263877932630150) (lf 125353386082332) (lf 1153035863883120662) (lf 7600842263877932630150)) (node (lf 12550840499) (lf 95668115193900) (lf 12550840499) (lf 12550840499)) (node (lf 1008921229187940496) (lf 927840485325258804) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16980549845) (lf 1022408384407977998) (lf 16980549845) (lf 16980549845))) (node (node (lf 3825410071) (lf 1026919680013271092) (lf 104464342564896) (lf 3825410071)) (node (lf 9224227824150619963546) (lf 954876381304094798) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 119311441764505) (lf 138552693194836) (lf 119311441764505) (lf 119311441764505)) (node (lf 3195139) (lf 1022424878693253158) (lf 3195139) (lf 3195139))) (node (node (lf 2214830105) (lf 1026943869269082208) (lf 108863462883376) (lf 2214830105)) (node (lf 13624729795) (lf 15301640236) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 9371972912422530613306) (lf 1892455) (lf 1892455)) (node (lf 3440955) (lf 1153006176397639692) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1384581) (lf 3359091) (lf 8560009907512451268628) (lf 1384581)) (node (lf 33538124849165) (lf 1026922976333217820) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306155323533) (lf 9298086850338686091310) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735087) (lf 9298167937122211463254) (lf 8523735087) (lf 8523735087))) (node (node (lf 11879456911) (lf 117658348077061) (lf 7674692296060883664922) (lf 11879456911)) (node (lf 93091568025196665124454420) (lf 918829992099020846) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12544308436063486623812) (lf 9298122882434240004148) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7047159865) (lf 1022425976996937748) (lf 7047159865) (lf 7047159865))) (node (node (lf 14563942553) (lf 16912523388) (lf 1153049058693939232) (lf 14563942553)) (node (lf 8389107765) (lf 1026938373388664918) (lf 8389107765) (lf 8389107765)) (node (lf 17114603727) (lf 138553498501216) (lf 17114603727) (lf 17114603727)) (node (lf 3211535) (lf 140749300523056) (lf 3211535) (lf 3211535))) (node (node (lf 12013838499) (lf 1144052852877934716) (lf 1153024871048380472) (lf 12013838499)) (node (lf 125908377247941) (lf 112157702848556) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731273498665) (lf 8486466156383682871372) (lf 57731273498665) (lf 57731273498665)) (node (lf 3211591) (lf 101164465455116) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204357) (lf 3473749) (lf 5903633721598635327502) (lf 1204357)) (node (lf 10847144907794660253702) (lf 112155286667292) (lf 1153025970828460092) (lf 10847144907794660253702)) (node (lf 8486466157489704943750) (lf 125351037190188) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909387) (lf 8412670173988967317582) (lf 909387) (lf 909387))) (node (node (lf 13624270987) (lf 3539325) (lf 7969930269934786052116) (lf 13624270987)) (node (lf 105015240155279) (lf 116554273030172) (lf 105015240155279) (lf 105015240155279)) (node (lf 131405666967695) (lf 102266661453876) (lf 131405666967695) (lf 131405666967695)) (node (lf 679987) (lf 1035951067114553440) (lf 679987) (lf 679987))) (node (node (lf 14161207443) (lf 112159112134700) (lf 1153011675298037792) (lf 14161207443)) (node (lf 9002857885867424645268) (lf 13825720398) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511405016791359471638) (lf 123157785346106) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 141304224653501) (lf 1022425977399590938) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 33537051025421) (lf 1026933973664432206) (lf 1153025969352065062) (lf 33537051025421)) (node (lf 140200551866527) (lf 810743593928343596) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101272225) (lf 927843783860142138) (lf 15101272225) (lf 15101272225)) (node (lf 3522845) (lf 1044959921408114758) (lf 3522845) (lf 3522845)))) (node (node (node (lf 303109) (lf 3318163) (lf 101164599672846) (lf 303109)) (node (lf 3825606697) (lf 1035923578652311580) (lf 127556100358206) (lf 3825606697)) (node (lf 14027399365) (lf 810743596478529582) (lf 14027399365) (lf 14027399365)) (node (lf 1859755) (lf 8486529207877977800782) (lf 1859755) (lf 1859755))) (node (node (lf 112159649513604) (lf 229381) (lf 1153009475603660822) (lf 112159649513604)) (node (lf 7583703087) (lf 139646433181724) (lf 7583703087) (lf 7583703087)) (node (lf 101553901350691461298454544) (lf 837768494254080052) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007157) (lf 1022420478901846028) (lf 2007157) (lf 2007157))) (node (node (lf 954862087250813060) (lf 954858787440328750) (lf 7969822190140798730272) (lf 954862087250813060)) (node (lf 94905178124558541550600218) (lf 102265185501242) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332287348821) (lf 13825163342) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114783983) (lf 140752723378208) (lf 17114783983) (lf 17114783983))) (node (node (lf 12819112095) (lf 1135023663256404052) (lf 7969840213335401267248) (lf 12819112095)) (node (lf 3825606689) (lf 963869282075574316) (lf 3825606689) (lf 3825606689)) (node (lf 57731139018789) (lf 9298122885732774887482) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457325) (lf 6493893502061884063756) (lf 3457325) (lf 3457325)))) (node (node (node (lf 598021) (lf 3457383) (lf 7969669061156398088212) (lf 598021)) (node (lf 3020251147) (lf 14362001436) (lf 17181573200) (lf 3020251147)) (node (lf 13893197963) (lf 8264979110216524578862) (lf 13893197963) (lf 13893197963)) (node (lf 15906676941) (lf 1026937270790029396) (lf 15906676941) (lf 15906676941))) (node (node (lf 1140973581) (lf 7516422151) (lf 6789122479731647971354) (lf 1140973581)) (node (lf 12550824083) (lf 112160789856300) (lf 12550824083) (lf 12550824083)) (node (lf 6107619411) (lf 927840486801653812) (lf 6107619411) (lf 6107619411)) (node (lf 16443416757) (lf 936826794463068174) (lf 16443416757) (lf 16443416757))) (node (node (lf 5972893717) (lf 12483338298) (lf 7969885240535582031904) (lf 5972893717)) (node (lf 4094124085) (lf 1026933975342153806) (lf 4094124085) (lf 4094124085)) (node (lf 8265118743802991411352) (lf 125358687682646) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3547567) (lf 15235072038) (lf 3547567) (lf 3547567))) (node (node (lf 10625756950164750401552) (lf 1035953267547095140) (lf 8560226095687728234544) (lf 10625756950164750401552)) (node (lf 1613893) (lf 17046683692) (lf 1613893) (lf 1613893)) (node (lf 131407277777095) (lf 7822347340931912024140) (lf 131407277777095) (lf 131407277777095)) (node (lf 3350935) (lf 7674566187574735667212) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1646737) (lf 3252619) (lf 6789194534027151147028) (lf 1646737)) (node (lf 90673421238057828838834188) (lf 927853678659469340) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707800064226900869260) (lf 954858786031042606) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911023) (lf 9371972927815693402198) (lf 16040911023) (lf 16040911023))) (node (node (lf 14026940557) (lf 10604306522) (lf 104463939911706) (lf 14026940557)) (node (lf 103915996995749) (lf 1008901984646594606) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311307530389) (lf 98963563429940) (lf 119311307530389) (lf 119311307530389)) (node (lf 1693418338057388088) (lf 1044959918052671508) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 50031738724379) (lf 1008908580038639674) (lf 7674638258362913259556) (lf 50031738724379)) (node (lf 33538661785629) (lf 1144031963700510806) (lf 33538661785629) (lf 33538661785629)) (node (lf 14430101663) (lf 138553766936676) (lf 14430101663) (lf 14430101663)) (node (lf 3178773) (lf 972878681226281016) (lf 3178773) (lf 3178773))) (node (node (lf 1351717) (lf 1294364) (lf 8560145035292481929272) (lf 1351717)) (node (lf 8412670172895966150788) (lf 113255738097708) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258185) (lf 112157702963276) (lf 7047258185) (lf 7047258185)) (node (lf 3342663) (lf 103363488743436) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204359) (lf 3424599) (lf 7674566188674247294990) (lf 1204359)) (node (lf 8486285992611741450374) (lf 6040158236) (lf 114361826410556) (lf 8486285992611741450374)) (node (lf 5973286983) (lf 1026943867054456876) (lf 5973286983) (lf 5973286983)) (node (lf 1007659) (lf 963883575995449422) (lf 1007659) (lf 1007659))) (node (node (lf 1155085) (lf 3441023) (lf 1153040261795479572) (lf 1155085)) (node (lf 105015105872015) (lf 1135023662652096540) (lf 105015105872015) (lf 105015105872015)) (node (lf 16040714383) (lf 117659824472116) (lf 16040714383) (lf 16040714383)) (node (lf 2007251) (lf 9298194966416557129828) (lf 2007251) (lf 2007251))) (node (node (lf 1220629) (lf 123154228576300) (lf 6789194540624220913696) (lf 1220629)) (node (lf 466969) (lf 15033679968) (lf 466969) (lf 466969)) (node (lf 14564384919) (lf 138550948364346) (lf 14564384919) (lf 14564384919)) (node (lf 1153060609606910140) (lf 16845586458) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 33537050976269) (lf 1144027563506122757) (lf 1153035864956862502) (lf 33537050976269)) (node (lf 139650796044446) (lf 927837185984806956) (lf 139650796044446) (lf 139650796044446)) (node (lf 141302345441489) (lf 9371873833230728282170) (lf 141302345441489) (lf 141302345441489)) (node (lf 3277089) (lf 13959651408) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1351813) (lf 3473761) (lf 1153024868229808142) (lf 1351813)) (node (lf 11879653543) (lf 954862082686615580) (lf 1153040265016705092) (lf 11879653543)) (node (lf 15638077641) (lf 117659421818926) (lf 15638077641) (lf 15638077641)) (node (lf 1941613) (lf 1144027563506401358) (lf 1941613) (lf 1941613))) (node (node (lf 81605370723237347941498886) (lf 102263507337244) (lf 101165136543766) (lf 81605370723237347941498886)) (node (lf 11879694504) (lf 1035953265466703900) (lf 11879694504) (lf 11879694504)) (node (lf 114912858316945) (lf 7896125296833490157620) (lf 114912858316945) (lf 114912858316945)) (node (lf 958517) (lf 15234859020) (lf 958517) (lf 958517))) (node (node (lf 711652314142883974) (lf 1035923580733145134) (lf 7010609512704666730528) (lf 711652314142883974)) (node (lf 105016045559963) (lf 954875281792467020) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510288981) (lf 138552290541646) (lf 6510288981) (lf 6510288981)) (node (lf 141304359002337) (lf 1022425978070679588) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 10671579279) (lf 1035945571099918422) (lf 7674701315354766327856) (lf 10671579279)) (node (lf 1441184869865881632) (lf 1144013269854748716) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 130307766132933) (lf 102262098313274) (lf 130307766132933) (lf 130307766132933)) (node (lf 3309873) (lf 6936642381429482881036) (lf 3309873) (lf 3309873)))) (node (node (node (lf 598041) (lf 3285391) (lf 84672327663636) (lf 598041)) (node (lf 12550791339) (lf 15435874332) (lf 17181769832) (lf 12550791339)) (node (lf 42336231399437) (lf 9297996778346138517550) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211047) (lf 1135023662652325972) (lf 7584211047) (lf 7584211047))) (node (node (lf 2214731789) (lf 1294469) (lf 1153009475872096282) (lf 2214731789)) (node (lf 33538661834773) (lf 10603937836) (lf 33538661834773) (lf 33538661834773)) (node (lf 14295916691) (lf 954862083089530932) (lf 14295916691) (lf 14295916691)) (node (lf 974935) (lf 1044959917650018318) (lf 974935) (lf 974935))) (node (node (lf 10268893333) (lf 14227767301) (lf 114359947362336) (lf 10268893333)) (node (lf 33539064504365) (lf 963886879093735508) (lf 33539064504365) (lf 33539064504365)) (node (lf 1008925627771322520) (lf 15033172058) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3227913) (lf 1022425978875985968) (lf 3227913) (lf 3227913))) (node (node (lf 123156108132496) (lf 1144039658604183652) (lf 1153040263674527792) (lf 123156108132496)) (node (lf 97926090784102505085681668) (lf 102260621656108) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805189808295) (lf 9371873843126332932172) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473729) (lf 90169349013516) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7379454317793767374980) (lf 3449251) (lf 1153018271562596372) (lf 7379454317793767374980)) (node (lf 26941189349391) (lf 1035940071326973980) (lf 26941189349391) (lf 26941189349391)) (node (lf 1695823) (lf 9298122879135705120814) (lf 1695823) (lf 1695823)) (node (lf 62129454063665) (lf 1035951066443415642) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1204243) (lf 138549069389948) (lf 7969930273233320935450) (lf 1204243)) (node (lf 103916265447573) (lf 1144009973467955246) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704738771093) (lf 9298167918430513791028) (lf 134704738771093) (lf 134704738771093)) (node (lf 1007707) (lf 1022408384944848918) (lf 1007707) (lf 1007707))) (node (node (lf 102815008776331) (lf 1135009369605242938) (lf 1153022670682914852) (lf 102815008776331)) (node (lf 139100906021045) (lf 139648580960346) (lf 139100906021045) (lf 139100906021045)) (node (lf 123159665295518) (lf 139653412798566) (lf 123159665295518) (lf 123159665295518)) (node (lf 3162391) (lf 1044959920468590648) (lf 3162391) (lf 3162391))) (node (node (lf 88255274414891845003001860) (lf 116558836432924) (lf 108863999754296) (lf 88255274414891845003001860)) (node (lf 56630687948871) (lf 963886874261880876) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608659625) (lf 1008918474234003532) (lf 128108608659625) (lf 128108608659625)) (node (lf 3457357) (lf 7969930265536739541004) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 155655) (lf 3178833) (lf 127552744914956) (lf 155655)) (node (lf 8412526037914533249156) (lf 126454441230364) (lf 118759604551736) (lf 8412526037914533249156)) (node (lf 118211393151171) (lf 1144030862041055276) (lf 118211393151171) (lf 118211393151171)) (node (lf 128108541313192) (lf 1035940071998275660) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 5033385995) (lf 3219847) (lf 7969840197942238478356) (lf 5033385995)) (node (lf 91277957943850287122169894) (lf 963883575726948380) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12322920481182758551566) (lf 1135002771931217966) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 974965) (lf 125351842578522) (lf 974965) (lf 974965))) (node (node (lf 3422773267) (lf 139648581034110) (lf 127553684439066) (lf 3422773267)) (node (lf 103915996881045) (lf 954862087652933684) (lf 103915996881045) (lf 103915996881045)) (node (lf 9002984002601856041108) (lf 1035926877858742324) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2072701) (lf 15234940950) (lf 2072701) (lf 2072701))) (node (node (lf 102264984453258) (lf 1026932874152804428) (lf 17181212708) (lf 102264984453258)) (node (lf 1564735) (lf 1035953269224816740) (lf 1564735) (lf 1564735)) (node (lf 53332287299617) (lf 7896125300132025040954) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326231) (lf 15235252284) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597579) (lf 3342681) (lf 7305658328797149446158) (lf 1597579)) (node (lf 2751782949) (lf 139646432804892) (lf 17181409340) (lf 2751782949)) (node (lf 5973352521) (lf 1144039658134208556) (lf 5973352521) (lf 5973352521)) (node (lf 2056429) (lf 1008919572671840334) (lf 2056429) (lf 2056429))) (node (node (lf 42334217805837) (lf 125353386082309) (lf 84672461881366) (lf 42334217805837)) (node (lf 8781442908838841073806) (lf 117655261069340) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62128917192783) (lf 139650057355316) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056419) (lf 1022395190134030348) (lf 2056419) (lf 2056419))) (node (node (lf 83418980840614172431630340) (lf 139646903238700) (lf 96767761055776) (lf 83418980840614172431630340)) (node (lf 12416516248) (lf 17046945918) (lf 12416516248) (lf 12416516248)) (node (lf 118211661586583) (lf 13690945612) (lf 118211661586583) (lf 118211661586583)) (node (lf 1720444884832141374) (lf 1022418281220735008) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 105014166282395) (lf 1026937272199315540) (lf 7674674293757002055728) (lf 105014166282395)) (node (lf 4228358177) (lf 95665028186156) (lf 4228358177) (lf 4228358177)) (node (lf 827491) (lf 954865383100809274) (lf 827491) (lf 827491)) (node (lf 3211559) (lf 15235481688) (lf 3211559) (lf 3211559)))) (node (node (node (lf 319495) (lf 3424613) (lf 114358739402766) (lf 319495)) (node (lf 15637749925) (lf 98963563118620) (lf 8560262136579375169606) (lf 15637749925)) (node (lf 6107553867) (lf 138550143057966) (lf 6107553867) (lf 6107553867)) (node (lf 8389501029) (lf 116555749474388) (lf 8389501029) (lf 8389501029))) (node (node (lf 113811198828687) (lf 125351036682245) (lf 1153025968278323222) (lf 113811198828687)) (node (lf 1466419) (lf 138546787516444) (lf 1466419) (lf 1466419)) (node (lf 941365585509941392) (lf 9371864822732938641460) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7852564533) (lf 1022401787338113038) (lf 7852564533) (lf 7852564533))) (node (node (lf 1253401) (lf 12080685108) (lf 1153024869437767712) (lf 1253401)) (node (lf 105015911211163) (lf 112160790151244) (lf 105015911211163) (lf 105015911211163)) (node (lf 103971162662587912732344344) (lf 125358553464916) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17249059040) (lf 15235055652) (lf 17249059040) (lf 17249059040))) (node (node (lf 12819095695) (lf 8926396506) (lf 107763951239216) (lf 12819095695)) (node (lf 13356277955) (lf 14362001452) (lf 13356277955) (lf 13356277955)) (node (lf 8707908163813707907236) (lf 9298167921729048674362) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3522869) (lf 6936669403027247153164) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1646727) (lf 3482023) (lf 7674566191972782178324) (lf 1646727)) (node (lf 26941055131661) (lf 954865381221548060) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082829) (lf 8265069182209072152622) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449927759) (lf 1144031961552732246) (lf 7449927759) (lf 7449927759))) (node (node (lf 5436219409) (lf 113260301967438) (lf 6936804518712649908250) (lf 5436219409)) (node (lf 33538661720085) (lf 810743601041932334) (lf 33538661720085) (lf 33538661720085)) (node (lf 48933972369477) (lf 963869282344288308) (lf 48933972369477) (lf 48933972369477)) (node (lf 17114783959) (lf 1022408384810631188) (lf 17114783959) (lf 17114783959))) (node (node (lf 12416393365) (lf 15436128358) (lf 1153040262600785952) (lf 12416393365)) (node (lf 68723570860061) (lf 1144030864188883028) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101255887) (lf 125359358771296) (lf 15101255887) (lf 15101255887)) (node (lf 3244301) (lf 1044959919931719728) (lf 3244301) (lf 3244301))) (node (node (lf 3422855203) (lf 138547525812336) (lf 7674692312553558081592) (lf 3422855203)) (node (lf 125908377182403) (lf 927853678659469356) (lf 125908377182403) (lf 125908377182403)) (node (lf 1908841) (lf 963882476483821644) (lf 1908841) (lf 1908841)) (node (lf 3260741) (lf 8560081960708442816524) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 548883) (lf 3375445) (lf 7674512145478718750734) (lf 548883)) (node (lf 10846892702916925472774) (lf 98959536521244) (lf 1153049060304551992) (lf 10846892702916925472774)) (node (lf 8486430125394151096454) (lf 1135024762163740716) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 892971) (lf 7896161339924160348238) (lf 892971) (lf 892971))) (node (node (lf 13624254603) (lf 3441021) (lf 104463537258516) (lf 13624254603)) (node (lf 105015240155303) (lf 1035941170838618140) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912858267791) (lf 9371972905825460846638) (lf 114912858267791) (lf 114912858267791)) (node (lf 974931) (lf 8486529217773582450784) (lf 974931) (lf 974931))) (node (node (lf 14161191059) (lf 1089580) (lf 6936714450018637217824) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 1144013272002838580) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106488855) (lf 116560715481146) (lf 48934106488855) (lf 48934106488855)) (node (lf 1711436586065690684) (lf 1022413882771505178) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 33537319477275) (lf 954876376337989639) (lf 8560118003799113007142) (lf 33537319477275)) (node (lf 69823216705583) (lf 138549069316208) (lf 69823216705583) (lf 69823216705583)) (node (lf 1585320401054597152) (lf 9371864826031473524794) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3375389) (lf 1022431477910601798) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3473755) (lf 96766553096206) (lf 7158066364012550996100)) (node (lf 3288670245) (lf 963865983540641820) (lf 1153035866567475262) (lf 3288670245)) (node (lf 14027399367) (lf 6862999539014284247086) (lf 14027399367) (lf 14027399367)) (node (lf 1958091) (lf 8486511193479468286030) (lf 1958091) (lf 1958091))) (node (node (lf 81000834017453136398098436) (lf 2953019399) (lf 7969714098252183502870) (lf 81000834017453136398098436)) (node (lf 1450033) (lf 126450683035676) (lf 1450033) (lf 1450033)) (node (lf 62128917192721) (lf 7896044232040197341236) (lf 62128917192721) (lf 62128917192721)) (node (lf 1859763) (lf 1022407284762116108) (lf 1859763) (lf 1859763))) (node (node (lf 810731505810817156) (lf 918829990421299246) (lf 7010591498306157215776) (lf 810731505810817156)) (node (lf 32439015923739) (lf 102265185321018) (lf 32439015923739) (lf 32439015923739)) (node (lf 135804116066455) (lf 139651667968076) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304358953151) (lf 15235022880) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10805829783) (lf 116555749425157) (lf 1153022671488221232) (lf 10805829783)) (node (lf 4094107697) (lf 837768490630152236) (lf 4094107697) (lf 4094107697)) (node (lf 1859779) (lf 8265105217603160948794) (lf 1859779) (lf 1859779)) (node (lf 3375405) (lf 2097403) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1368199) (lf 3359079) (lf 1153049057485979662) (lf 1368199)) (node (lf 1400875) (lf 13690830876) (lf 118761215164496) (lf 1400875)) (node (lf 13758980291) (lf 7822257252446690033710) (lf 13758980291) (lf 13758980291)) (node (lf 8389500973) (lf 8486511196778003169364) (lf 8389500973) (lf 8389500973))) (node (node (lf 7600842271574581174406) (lf 126450682527751) (lf 17181098006) (lf 7600842271574581174406)) (node (lf 12148170915) (lf 98966650126380) (lf 12148170915) (lf 12148170915)) (node (lf 1728595) (lf 8265069185507607035956) (lf 1728595) (lf 1728595)) (node (lf 16980549813) (lf 1022413881966198798) (lf 16980549813) (lf 16980549813))) (node (node (lf 5972893719) (lf 1026919677798285319) (lf 1153025968949411872) (lf 5972893719)) (node (lf 9224218816401005428890) (lf 963883580558852174) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123709622493385) (lf 139652204838996) (lf 123709622493385) (lf 123709622493385)) (node (lf 3416479) (lf 1022425978204897318) (lf 3416479) (lf 3416479))) (node (node (lf 6509830173) (lf 123154228707424) (lf 1153030368069730352) (lf 6509830173)) (node (lf 14161600707) (lf 15435874348) (lf 14161600707) (lf 14161600707)) (node (lf 57731273252903) (lf 1135009369001164858) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473723) (lf 6493974566855176880140) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1646725) (lf 3391859) (lf 1153009475469443092) (lf 1646725)) (node (lf 90671650296583557193433100) (lf 102262098051100) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130305886822541) (lf 9371873826633658515502) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449731119) (lf 9371954913417183887446) (lf 7449731119) (lf 7449731119))) (node (node (lf 14026940559) (lf 117658348077063) (lf 7969840201240773361690) (lf 14026940559)) (node (lf 93091568025198314593222676) (lf 954858789118050350) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12544308436063486623764) (lf 9371909858729212428340) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1693418338862825560) (lf 1022431474555158548) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 14564139161) (lf 17046741118) (lf 7674593222366639472676) (lf 14564139161)) (node (lf 4094009373) (lf 1035945572643422294) (lf 4094009373) (lf 4094009373)) (node (lf 15101190303) (lf 139653010145376) (lf 15101190303) (lf 15101190303)) (node (lf 3244303) (lf 140754334122032) (lf 3244303) (lf 3244303))) (node (node (lf 11476983971) (lf 10603560988) (lf 7674701319752812838968) (lf 11476983971)) (node (lf 7822338331541218279556) (lf 1144026463994478636) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7584161895) (lf 963882477960216652) (lf 7584161895) (lf 7584161895)) (node (lf 3227975) (lf 1153022669072302092) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 1153003977508569102) (lf 1335429)) (node (lf 96218610196643) (lf 113254932512796) (lf 107764756545596) (lf 96218610196643)) (node (lf 1646665) (lf 126450683035692) (lf 1646665) (lf 1646665)) (node (lf 909355) (lf 954876378217087054) (lf 909355) (lf 909355))) (node (node (lf 11476885643) (lf 3359103) (lf 114359142055956) (lf 11476885643)) (node (lf 131403519221903) (lf 1026937269984591900) (lf 131403519221903) (lf 131403519221903)) (node (lf 13893198023) (lf 112162266251316) (lf 13893198023) (lf 13893198023)) (node (lf 111830139851395718072385586) (lf 1135030259722092640) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12013756563) (lf 116557158711340) (lf 6494001599448057430048) (lf 12013756563)) (node (lf 1515577) (lf 14228373588) (lf 1515577) (lf 1515577)) (node (lf 14564384979) (lf 125356808634426) (lf 14564384979) (lf 14564384979)) (node (lf 1153060609606975724) (lf 1022431474957811738) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 18143888187405) (lf 113258624057422) (lf 1153030367398641702) (lf 18143888187405)) (node (lf 140200551768223) (lf 11677319212) (lf 140200551768223) (lf 140200551768223)) (node (lf 17248821457) (lf 8265069188806141919290) (lf 17248821457) (lf 17248821457)) (node (lf 3178785) (lf 1022435876628267088) (lf 3178785) (lf 3178785)))) (node (node (node (lf 565253) (lf 3375457) (lf 1153022669206519822) (lf 565253)) (node (lf 7046832169) (lf 12080021532) (lf 17181425726) (lf 7046832169)) (node (lf 14564270277) (lf 9371756733043346669614) (lf 14564270277) (lf 14564270277)) (node (lf 2056395) (lf 1026933972255146062) (lf 2056395) (lf 2056395))) (node (node (lf 112159850864772) (lf 1089564) (lf 6494001593950499291158) (lf 112159850864772)) (node (lf 7583703085) (lf 123152819290140) (lf 7583703085) (lf 7583703085)) (node (lf 101553901350691461164236816) (lf 9297996781644673400884) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1024117) (lf 1022425976460066828) (lf 1024117) (lf 1024117))) (node (node (lf 1252013892092182534) (lf 963865986829303854) (lf 101165807632416) (lf 1252013892092182534)) (node (lf 94905178115550791936065562) (lf 1135009371282964538) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 5973401685) (lf 123159127523406) (lf 5973401685) (lf 5973401685)) (node (lf 17114783935) (lf 140754333990944) (lf 17114783935) (lf 17114783935))) (node (node (lf 87421577519247) (lf 117656670388310) (lf 103365904662576) (lf 87421577519247)) (node (lf 1441185969646010416) (lf 98962086723628) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 107598678076773038304280644) (lf 9371909862027747311674) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3506477) (lf 7674485122781442850828) (lf 3506477) (lf 3506477)))) (node (node (node (lf 204817) (lf 3359083) (lf 5903651739295679725588) (lf 204817)) (node (lf 3959808043) (lf 737308) (lf 1153049061915164752) (lf 3959808043)) (node (lf 927853687049044106) (lf 8412553062806469427246) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16980484301) (lf 9371972926716181774420) (lf 16980484301) (lf 16980484301))) (node (node (lf 2214731791) (lf 139646903238684) (lf 6936696432321592819738) (lf 2214731791)) (node (lf 837768498751226002) (lf 113260301500460) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6107586627) (lf 9298086853637220974644) (lf 6107586627) (lf 6107586627)) (node (lf 2023543) (lf 1022431474152505358) (lf 2023543) (lf 2023543))) (node (node (lf 3825475609) (lf 12482723847) (lf 108862389141536) (lf 3825475609)) (node (lf 4094124077) (lf 113260301779022) (lf 4094124077) (lf 4094124077)) (node (lf 1008925627905638552) (lf 14362214486) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3383707) (lf 1044959919260631078) (lf 3383707) (lf 3383707))) (node (node (lf 88521290481808) (lf 1035953267681312868) (lf 1153035865627951152) (lf 88521290481808)) (node (lf 55531042021443) (lf 927843783054671916) (lf 55531042021443) (lf 55531042021443)) (node (lf 135805324288167) (lf 7896134317226884448332) (lf 135805324288167) (lf 135805324288167)) (node (lf 3375425) (lf 87970325725196) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1384601) (lf 3375481) (lf 7010555462912068419604) (lf 1384601)) (node (lf 90673421238059478307602444) (lf 112156226453532) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1062963875027697804) (lf 9298113871936450363438) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 17114718415) (lf 1144031961552912470) (lf 17114718415) (lf 17114718415))) (node (node (lf 11879587985) (lf 126454441500774) (lf 1153025968546758682) (lf 11879587985)) (node (lf 103915996995733) (lf 1026916383156109358) (lf 103915996995733) (lf 103915996995733)) (node (lf 117112149942421) (lf 1135006070466101300) (lf 117112149942421) (lf 117112149942421)) (node (lf 1693417238545760312) (lf 1022401787874983958) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 50031738707979) (lf 1026922978548154426) (lf 8560081973902582349860) (lf 50031738707979)) (node (lf 68723570810925) (lf 123155906297946) (lf 68723570810925) (lf 68723570810925)) (node (lf 17114521759) (lf 139653278580836) (lf 17114521759) (lf 17114521759)) (node (lf 3195157) (lf 1022435875017654328) (lf 3195157) (lf 3195157))) (node (node (lf 55528894308389) (lf 102265185058844) (lf 1153025970560024632) (lf 55528894308389)) (node (lf 8412670172896167501956) (lf 1008919572671741996) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7047258153) (lf 1135019264605634636) (lf 7047258153) (lf 7047258153)) (node (lf 3375437) (lf 104463000387596) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1335431) (lf 3490135) (lf 87970459942926) (lf 1335431)) (node (lf 1035920284480454790) (lf 123151745122332) (lf 1153035866433257532) (lf 1035920284480454790)) (node (lf 7047028807) (lf 123152819290156) (lf 7047028807) (lf 7047028807)) (node (lf 614443) (lf 8265105228598277226574) (lf 614443) (lf 614443))) (node (node (lf 42334217674763) (lf 3473791) (lf 127553281785876) (lf 42334217674763)) (node (lf 131403384938639) (lf 1144030862041055260) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781587041621250719886) (lf 12080332852) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2007219) (lf 9371981942711529554020) (lf 2007219) (lf 2007219))) (node (node (lf 46732801122323) (lf 125353251864620) (lf 6936768493214165762080) (lf 46732801122323)) (node (lf 101716906541208) (lf 15302115428) (lf 101716906541208) (lf 101716906541208)) (node (lf 135804250415303) (lf 139650460008506) (lf 135804250415303) (lf 135804250415303)) (node (lf 1139548161054703804) (lf 1044959918455324698) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10478020867438799962132) (lf 1144027563506122759) (lf 17181229094) (lf 10478020867438799962132)) (node (lf 139650795946142) (lf 954858784151683116) (lf 139650795946142) (lf 139650795946142)) (node (lf 123709622460577) (lf 7896161328929044070458) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326241) (lf 1044959922079203408) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1613957) (lf 3490145) (lf 104463134605326) (lf 1613957)) (node (lf 12416524455) (lf 963869282075574300) (lf 127556503011396) (lf 12416524455)) (node (lf 15638143177) (lf 11677679662) (lf 15638143177) (lf 15638143177)) (node (lf 7584194661) (lf 8265105231896812109908) (lf 7584194661) (lf 7584194661))) (node (node (lf 96216999387275) (lf 116553869918213) (lf 1153022669743390742) (lf 96216999387275)) (node (lf 97318457376912) (lf 125351842578460) (lf 97318457376912) (lf 97318457376912)) (node (lf 123709085556937) (lf 918833286070501428) (lf 123709085556937) (lf 123709085556937)) (node (lf 8389566565) (lf 16845471756) (lf 8389566565) (lf 8389566565))) (node (node (lf 7895918115861830975622) (lf 95666438012974) (lf 7674692299359418548256) (lf 7895918115861830975622)) (node (lf 103916399648939) (lf 963882481047224396) (lf 103916399648939) (lf 103916399648939)) (node (lf 5973385289) (lf 139651802185806) (lf 5973385289) (lf 5973385289)) (node (lf 141304291885280) (lf 936838889090973732) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 12819095707) (lf 117656670568534) (lf 7969849220534656024624) (lf 12819095707)) (node (lf 4765294659) (lf 12482723884) (lf 4765294659) (lf 4765294659)) (node (lf 134705812644037) (lf 1135009369000984634) (lf 134705812644037) (lf 134705812644037)) (node (lf 3375413) (lf 81373255860236) (lf 3375413) (lf 3375413)))) (node (node (node (lf 79791760605869320014184452) (lf 3375473) (lf 1153006176934510612) (lf 79791760605869320014184452)) (node (lf 11745452171) (lf 917532) (lf 11745452171) (lf 11745452171)) (node (lf 44535388872717) (lf 9371783754641110941742) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523751535) (lf 1144030862041284692) (lf 8523751535) (lf 8523751535))) (node (node (lf 3288473613) (lf 1294471) (lf 90170288537626) (lf 3288473613)) (node (lf 29140480991253) (lf 123155906297900) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134467) (lf 8265096207105371308084) (lf 14430134467) (lf 14430134467)) (node (lf 8523800679) (lf 140752723230734) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805780631) (lf 14228168788) (lf 8560226086891635212320) (lf 10805780631)) (node (lf 33539064504349) (lf 1008922875367522388) (lf 33539064504349) (lf 33539064504349)) (node (lf 1558312547387064394) (lf 15301640282) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3260681) (lf 936845486160740400) (lf 3260681) (lf 3260681))) (node (node (lf 1008894837821472912) (lf 1144039658738401380) (lf 127555160834096) (lf 1008894837821472912)) (node (lf 97926681079912863791333380) (lf 1008908577555300396) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394310) (lf 7896161338824648720460) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522881) (lf 91268860657676) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1138699) (lf 3473785) (lf 6936804515414115024916) (lf 1138699)) (node (lf 34637904994343) (lf 112157702848540) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535523139655) (lf 9371909855430677545006) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577312605488510992464) (lf 123152819290202) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1543675923) (lf 138549069406332) (lf 114359544709146) (lf 1543675923)) (node (lf 134702859493557) (lf 12080889908) (lf 134702859493557) (lf 134702859493557)) (node (lf 134704470204565) (lf 9371954894725486215220) (lf 134704470204565) (lf 134704470204565)) (node (lf 1007675) (lf 1022413882503069718) (lf 1007675) (lf 1007675))) (node (node (lf 837756402512576650) (lf 1135009369739460666) (lf 103365099356196) (lf 837756402512576650)) (node (lf 12685099188) (lf 1026943870946803808) (lf 12685099188) (lf 12685099188)) (node (lf 139653010866334) (lf 16912449648) (lf 139653010866334) (lf 139653010866334)) (node (lf 3211543) (lf 140749837197368) (lf 3211543) (lf 3211543))) (node (node (lf 125905424130211) (lf 117658348077084) (lf 1153030368606601272) (lf 125905424130211)) (node (lf 98530627489893313900199942) (lf 116554273030188) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108541542600) (lf 9371954907919625748556) (lf 128108541542600) (lf 128108541542600)) (node (lf 3490125) (lf 114358605185036) (lf 3490125) (lf 3490125)))))))
set_option maxRecDepth 524288 in
private def p33842 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19942e8475d90ea1d7402f479f901a07543ea879ea74b12d49c6d38d00bd4e4602f939103f54e8e423887d111d4e86410877d910a1df29cbc855105d21be446886f0d2d3e0e0ea93970f0124de140850f126d1dde44387769edf4e543ad4f379f063dbc1da8f36a73f03fc09c52cd82c604f23b2d2cd0ec92eee1b5836f17754e76363887190fa21c434b47c1911a1f029cdc797273322143b5539790ea1e6a9cac8870ec94e4e1ea84eca7231e843ad475f80be1d7c412538f80be12dc9c6d38d0eb9208e411938d90ea20229c5c70507054e2602582ac93bf27744ef807c906349941db472b82de01f20c2c6e109aa158441888410fa2228419a86170e55060e0c2802303054e1e0a6815b0a25142e93486c10c1a1c22281c5030d3a142a9c2c3cf078e14029c1c07909954e0632783710e1d4dfe16a82d3263d4cce381867926651f4e3e987e110654d4638186e50ce21cea981c58d252f4a5c41452e18e024b82394c6fd07161ca242bd3510e75207643e881c8c43188433f930310ad216632f86e110b14a8e37f817525454df63f087d290ab219c42a4897912e1f24392c6fb0e4a1a44198537b9072162a9bcd29b11114dde2c28748a6eb03ec266937380f60b129b8c8370b194dbe0d481daa6db191497c536b911a20e2400c889113220029b4c6df0cca1c8a9b3c0ed01954c4e1fe85d0907f20fc98953658c024d8e1248328a6c30dc49afc2b107754d762268470a6b713542af52918e0a1c6c38e869f25211e264428788a6b31d7c02f5357848e181a9aac4d50a254d4e32f932a8eaf1d5c39153518d4a0d22971c65f0e45216e42d86208e9f1d3c445482b894a1a0a3abc6fd112e226c3ab874f111220ac971860d0e1d4bfe37e84450c9a4bfa9a7c25d0c754d3616982d5263e18ea9a5c3ed08e14cae37e883f26564c4a9a4c69f0d621412995c8290e461d5c343932aa68f226441453138dfa158c2b0861526254d1637d8728a68701d403c81d8a68320e42c6533f8cd61ca2946c70525194cf6445888d0fb120fe37c889711361d5c3a7888910564cf23a9c753107d4cf62b185610c1a1a24384533b8d9a14122abc5350a25154e2a980790aad0b0626d84dd005d0af6160807305794ce610b82ac88a71154229802ea66f1bec36f86650e494cd62d6867308161ba42f2533387261cea998c5ad0b62087242cc8590e454cbe3ab88570c414cb63a98830a657222438453298c9a4c9e37d93230e124c9644487571052225c9445323888e19ac37d86870d121c8c264855ea643223441553018c82197c9808722a63f1144227802e89931324415531d8056060298dc6b3263302641e88119005d4c5e15b8680a62b17a42e953138d1e1c8a988c5af0b6200ba987c6e10e451ff643387fca61b195c38e530b8c8a129422180a708c54c263409307911622344305305a4c6217a981c89910bd4c0622286fb25ff226c3a7882b112e1d5c44487090d12157a97ec65f25f71bec39252f9856e1a0a97bc6550c754bd62d586cb0ca61712979c88925e31d5c44b8722a5df031c12e839105514bb612e82a8a5d74b6444b52e990fa214a191c3230c414b9e2508682a5cb1884417886710b54b8e37e855f0d121c3296fc62d0c464b7a391c6fb0e454b863668716a5bf1b2c2e252dd8abe118c41488990fed4b6e41492d9913222223ddc8670f754b5e10d8675043d1d7e42e875ea5ab0f1c2074315807a08ec0f4820686170c2c34f8314a5a703dc0f052d1809e08f4147821aa59f1ddc966c8870f314b2e087810d0d654b261668348a58b145c28d86b2a2ab4b148aa841b22b54b1e08c84f309c54b1620e842722a54b0e2ec84330a51176e2d685db0c754b060f48204a57f01441e6844d0819125e24b83cd08194af633992bb889a18ea294c04f0a514ae6085812ea56f042c0b3812e8a53087c01684108a4714a429186b2a56b05ac0eb52b3885e123426552b1a2da19f48b052af8b5a1c0c37286b2a55b03c40eb52ab887a181a058c03901611e8644387a0a54b013c95252a784764a9a954c16b03bd4a9e02781e9043d4a9610f801700f91fae44287ea897f12fc03e47118eae222438852a3866e1a542b247fb83f20dd413a47518e02194c365871884eb0f6c36280a70b4e16ec42387510f661fec13a861f08c94a860388554a53f134429a8510a53b073c2c5529b91321f2294cd2870b114a5e44c883689931d3c44d44c3898601d4264529589461632949c0a71ff11f2e37d87cb0fa21d3c3a9889b10621c8c30a856284eb194413a52798b4e1b1c3259278a52318ac1a4528f859a0c4a2e1c5ab0b854a361a5834d0d3e18ac38f528b8f0221d43b752898df619ac22387230d1e157a3efc8a307761d563aa87dea50f498c41b52858e1e183c19852838b560fb42e552818d86193c1bb870aa4eb0ccc3459274a4ff226c93ec88d0f9509d60538274a4f70b24198527983f216ea93bc4a30b1149d619a860f0e1549ce21c8606a4e31bec414882b0eae1d3c444889b0e12182c39148598c42226c191c88d10b10c861918077064149be169821ea4db14e436e926b8d7a0c6437952698dfa134c2af5267856219b41c683b70e4a49963eb92639132225a930c6cd0e3d07761b780a70341076e0ed807103b9497e22183fd090518060388077058917fe2ff807b0c01) (ReplayFast.packedGroup 6 0x50be15482ab04b6087aa16c4d50a6e49a4a15c51128532074416542782ce04baa12c25d0691508ea0c8562a8430244068541f8b560fb4283941da59604ba989c6492625506e9cf9266a8334b6c38554178c9e1c2aa0ac3db2481504e1f68500a8234c843a7850aa81f04e4a06c77d0e99502e36585c2a8130fb426c8549280f1b4428054058976500e226934b8caa4d2aa00c09101954ffe94b858aa7fb13b440b884aa7f7193438453f98caa1b441f685c2a7ef4b6c386487b894621ea9fac65325c14fce35b93f18c9a4f749f7d2db0e114fb607780cea7d7201441753e98cae1c629f3c6570e2d4f9629e8588a7c703e40ec53e1a64215829efc5190ab54f7626a93d5888a157a9d5c4470abd4e7e2769381902620b29adc6bb0a7a1bba99cc4450ac54c4e1ed85b6a5bb14e437752c78496181a401c803103a1442951c0ed019d4a161288846a4f70f1c20852758a6e1bba933c44524d102be01880ae90b31bec42c525f8dfa4b7286bc6f92509226602593d4911b111495141858dfe0612285c6f90a15221e37c9274910b1bec933487d8dc64c4a42bc70310ad09d6328827490f7199c92f48758e0a4eaa3e4c1990f9121ce37f927a90db01149cf46658b521992433c6fb21ad219637e935a90bb1be49c0485b84b64ce2427c517258d211607982c4866b1bfc19a45b78b4e16da091c033024517462d485d083fb00d40fe41fb806a07ea1efc03707bd0f7601b83dc87c300dc1f040ad806202b2054c031015102ae01880aa8273011409c413b808a04ea09bc045026d049e01981268173010c05c40bd808602f2108c0470421084e0238212841f011c1074215808e0852092c0330249100602484008807012420143ff80920ffa202c04908091c9e37d87268ba716a42e947b1911a1ec23fcc88d0ff12046446881090832234422476191321d8240dc899109d202e44c881a8fcf21743f347ab90ba1eaa3b4c85d0ed11dc642e87708fe3217440547ef90ba1fc23f2c8750fc91ea643a87a88f0321d43c047e190ea1fba3e3c7e10f8d1ee63f087b88f2b1f843ca481f9082207a40bc841102d1ffe42087fe8f2721043c9484790ce216a41ac86710c9209e43e887a8f8721f43e1481390fa204a3f4c87d108d1f563ea87e8901b1f5441347f58faa20323f1c7d50fe91ef641a87bc8f5b20d43d647a3906a1e8a008c88700211e9644387e28f17221c3c5474b910a1d2a3b1c8850f491a5e43986968ec321b434b405f8ec6017a3adc76100bd1d663ad805e8e9b1d6402f40118e9a004298ac65d0b524c5299fc6fb267d0cc637f833086671bfc19943378dfe0cda384c6f90e111c3e37c870e8ac71bf42b1455f8dfa157a2b0c6fd0ac1159637e85648b73169c2dc45bb8b4e16ea3fdc6510ff54b3602692cca6cf012c9b352d7809e4b5a9edc0f3016149863809260a5ab014496a52ef8cf64bba986c70126194f66335930ea5931c14964449780a2125a960c23b25814ade01d92b6a587090496152b980764ae29ebc08b0161086e027821a843b013c10e421f809e087a111c04f044510460288410882b014420a440f80a2103a206c0510819104e02884128e771c0c39d4221809e0882102c03d040949be027926e86a31c141a8471b8e021c6a05ac039016907ce2d881f287a716bc1e94133807604ca098c03b026104be01d812e819b012c06640d1809603422f2c5ad0bc904fe026813e828301340a04145809a05120a1c04d0285033e02580ce8193012c06440cb8096032a059c039016502de01c80b6827b013409e4135807604d22e2c5ab0b8917262d585c88bc716b42f145e18b5a17822efc5ad0bbd080e01e8202841700f41054207807a081a104c03d04110fc601f83f087df00fc1f743f5807e0fd21f9c03f07e50fde01f83f686931c141a4434b8e0a0d2a1a6c70506990d3e382834ea5031be494045c78b56171a2e5c5ab0b951c7e380871e8e3b1c0438e47198e021c6238bc7010e2d122e025848aa663013c998474b8e9600429eac0c90126324604a863a9853478c8ee86ed235d2ea661482b5056e2ea2614cc91056230a29e8c6b302364f429e9c63504c6098435984e189be138401753d18c6a18cc04d9310a79f451c8f683b52375122e077848b012a032a887d173075a443a9e6c04b009e0a9a9e5c64b03f209c2243c4430946121a9e4d041050246529e3d085031643aa9e2cff7211e065c8a653c382da07829e0c18b032e3f229dfc16f063d40660d485a4a01b40647d9819120194ef600d801d03014eee5c181cf14151c4637c8710a773498c421536b871e4ee2445d36b11154ee633688978df2225a9dbc6bf0c8e1c2e37c870a8f6b219c3da53b5888e49a2869d0d320c206447e75265a4ca0ee23c4c78902f11c3637c870ca4f7095c93d53b3a0de06447ed52d9a0de3f6c0c890dca1af13542b048978e164b6444b480590ce20127e3c7c91fa6064486b47c98316065c7e347118e221f229d8c8950eaa0eda3d9c1f90f654ebe16482e885af0b5c359484985d2212443387c48f671b1c2d3864b056209441b485b904e2211c43e87b29e7707e479d53ad844e3d5a7b7cf6f00bd4eae146829506a102be02f8f6f015d4ea694d87d6905320a444c88370b11214e429887d10051dae43388488177010c442876b01754e9e02180ba8ccb)) (q (ReplayFast.packedGroup 6 0x58161b3870eac0720d434056018d860d8438555ffa50e1c8aafed3050e4557ee1f68508abf34c1433f55f78d821c22afad2cb2bcd54ce208840d257e54caaf9c141022b045408986b2abe3022407480b0abdf096c10c95ed8cea0a92af5d5e30e9911ee311862f08e911ce23d862908e51e7e072879f096157a61698261069d579e0b281308423173c10855e581ca1e6c0ea432582c208fc19252bb87e60fbc32a92baabc71df409b55e1806203843a644698b7a11a41f855df81ba00c402280ff0eb21ddcaec55dd8c5618e423b55db805200940c355d9832e0492aebc101031604923dec6d30b951e1e3f1878685731d6c3de82b8abab0e341c48d1eab9b573430355d381f61332ae8c0f50995573e03d95cd80ee156aae5c4670999545e03b9516ab9304dc006820eab8f05ac0f055c58d321a8c28255c382da56ecae0c07503c156fe311862f08ed56f629e853917f956ee0b6855a87731f5c1dc55b9887e181aadbc16f064d56d603d8073099502ee04280baa59b044496655b381ee0b0c03b81e0ab6303c49e153098c824c22ad7c41f0eb956b603d82c2ab571904ad4c6c306da1c2a233c46708da18eaad3c231006a01140a6935889f313cc27c86b2ab4b045c35955a381fe0492ad0c2f9025d567e11d821aab3b13ec098559b8a420502accc10b0261565e04580b2ab2b025c0c0559383c6084aac8c081274e02acac7d3950ed902f604080bcab1b132cac5c0710ab556262df84f907e5561e04480e901951c96931929b0e4956163ec87d724fa498c39255838dfe1a3442387cf113e1c92346c68d0d26560697d957fa4fe0cc2984d3090e1155f61228204aaf7052cab581050ede1e0409c400fa6b2017c3c187e30272003c1ff5579904e1bc2abbc6dd0a721442abac6d50582141aab9c76110ed55c63488330aadf036406b9122aadb059c17e8328aad702149d3556981ca036c80d556780e202c2ab2c4271f3d558e0b38312aac33e447a985cf1f5155560399554aabf01cc0388328aabb13542688e4aaab705841935559a24e47642c391d2aaaf1aec35e8ce4aaab01c4193555380f20c9a93dc42d24f55546413889caa9f0d541b4836b1425553601380b0aa970dc41ad836d175d4776919920907524772aa4d2870b1952461a794910695551e1bd95458c9e1c3aaa1c16902695506975870eaa7f0b541a7553d8a6a0484a9dc4d109dd54e607880b6aa6f048ca9ac7770efd54ce339863aaa63022c0c0552f81220602a96c0e9016d54ae33692faaa531b3c1be82cd0e32549e315834eaa4b128c6f755238726097499986a506a1548635b870caa3f0dec3609416aa3b0d2c1a686a50c621cea2ddc6490b75546e3b48778aa330d641b78be0aa2f01c4161551584ba0d42a89c3cf09c5544622284648f1f4d1c3c7550f8db21c9aa86c11909c6009c0c048578726215aa85c83b0b15542629c853d1c85541e088813eaa0b1a3c30a855eaa07228444993450e4e182c3438708aa0336642518d8ca9ff1b5435954fd80e204c2a7dc0a708c953e633986e90816177aa7bc43f0c1153d60908ac8a9e707e436385b8a9e30d8443954ef8d821c32a76c6cf0e3153ae0fc82e8a9971934a654c258c8e193c61254e989a615822ddc3db0b75539e66284a319a953961a086b2a9c353848a754e386e6451aa70c33d21b9537ea31855ca9bb4f4c1a754db8caa536636985c2a9af18642af54d586ce06160ba8184a9a71adc38454d18a6e13b2a67c64f06f609c2a66c15d0279532e3278beca9930b341a552858cde4a12a63c5e70bc153161bc86c30e19530e3b08888a98301ec03b855c8aaf13442ab54bf8d6e4feaa5ec4d509a6390a0a1c163028552ee226857ca973179c2e248578cf2097442b54b780ea077aa5ac4d90a0952ce96d8562a96305ac19354af87c61402a56c3730e1d52ae03884cca9530b3418754a7867a060aa26c4d128995296038855ca9471b04a50d3fb25b6499aa4fc37d0e3d52761ab949b84a60cd2a4cc67b0c75525e37085350e4e4a1c2c55495859a1acaa49c6c10a6a1c34445858aa92309741cf548f8e0e1d22a46c4290472522e9c684b2a8ff1b64a3f54898c8e1afc384548781260342a42c26104c60b02a41c08d016151c62699470a8ef51dc2c5548187960fbaa3fc6b728f551f632783710e1551ee938855f0c1a18549798708a8e31b04a0892710abe226ca3854798a72162a3f0c7e1101151de41c88370e9e498ca3ac7090c161c8aa39d2630abe51c630a8722a8df179c1fc85dea8db47fc28790bea8d714cc3775469a5d61c2a0f6c1ed0405519e1e3840ca8cb1c2c9bc8332902b0f6c27684610ffa2052a22c6bf0c8e20bc996876b112616e438581f506a60c2aa16c6b70dba50b429b926907f220b4a2285dea8c719c43728431087e177aa30c871105a157aa2fc6710dca17942ef945d84821822a2dc4d90a0102fe12f80bf055151661f88500a8af090410d545585e604baa29d3210abd51461ee944f8faa017aa26c5370a21512e32986cb0e2d512635c85b6a88f21f4377881b903621daa22c8270bce1bba1f5c65507d6170aa21c25d0559510618b830ca817194ca05541b87b6506aa1fc74f10f150f60b7855ca8771ae42f586f0a873093430354378a6a50d6a08937aa867209c41654318d6e14f4a0888790de5) (q (ReplayFast.packedGroup 6 0x1e4ae0415d82ba042409856bf83660ab2b5ec0f103c1554e2d685ab049a554c30255638642558c19356bb846608b479c539183c64e4275cc0dd01ca3ae253eca7d0bd629eab5cc01b00c202cab5bd6a11e3d3b861808ee0ad6b09241934f67811203327a5cf4b1ece08a47ab4f4b846e08b47a5569188625a42b57c0792d5d5ace7cd96b18cfa3d92afcc63f2bf15a862d585ad2d413bc60a581511e0a14bc77856af80f60ca2b56c16502694e8609c93a10a8d5aae0858132ad435a8455ec5ef0be62af2297c15d0a5d1d963b281d49dc316ac2d88ee09d233a4474785f31d293a462f585ef1d211efe94d87be9e233c4478582e51dc55aa60a58138ad4f01240228f00ad4b1a8435685ad0b5e14c4246840ead473e9c3768f7aad4316ac2d68ac3958617ac55f569f8b5a16c410f569d8b5616b42ff569b887e18141269042ad331ccc3a356979f36161c7d356958926561ab49c4d50ac15a462d685af0a321042459c8b1116601f2b47c43507e126a601d89a89efb3d2477a82e51ef95a360e78f2eab1b15e42bb843b2b19566e0b38134aab710d407a846b0999544e44d927d06654ea675e81971de5412e1c58d14a08b3df41da8f66a0873cbc812cf7b076a3d9280bcf2f1d7a065c0c68ef32cfe3c6a809c21f05493b8612282069dbf054411695de93773cd47c083b51ed526a6085894f81164c423f0c07303c11d7e22385628bbb03ec26545d98d961c7a295d3a9077514a632f9344822701140899016864b1d7c2a343158fc212c20d6c6230c560aa2089c52b008e40ac1929037009241140d685d9209e044c376904a8227011c8158edf1dc2012482281ad0bba044c08a89a8822701248228047205606b42ec904f0bba14ac0898ee11dbe1a7c3688325062a40dc81286ed209613e427e9043129e404a0d6c047205601248228ee11dbe06b410f802903e226ec2938529028126ee0249045008e40ac0d6821f005226a4825852b02261b4419290370dda413c21986049353058cacd41ad8092411403d8077035a412c2908411005605020d6c047205608fc81b8241035914be084812e8a570124822852b008e40ac0249045135205840b18529206e14bc82549a99352044c36a8047205601248228ee11dbe5a324d4c9a900924114218842d00f2044c36a850709b213740a049a980f2044c36a8049208a3b8476f8109135240dc179955a9353044c0249045086201ec03c86d513750c0e1e383f282270124822852b008e40ac02490452586413cb47904b022601e403d86ed064e40da089d68f20960124822804720564b0c827811302820584a894113822600ac08490132d221b4c1f9904309d626a437685b5206e0c0c8125691808e40ac1929512ad1f01248228163086215624a7c2e50b6a253a089c047205601248228ee11dbe044c0b1852108625a360a0802b022a177420849bb808e40ac02490451dc23b7c4dd821f005207c4aadc527028126ee825804720560124822852f8bb206b6376904e822714bc810815f2096011c8158049208a3b8476f81130bb217748278115027a06b482089bb2962544e37690368227011c8158049208a3b8476f9513005600a4089821f0a4e01ec208551382be011c8158049208a3b8476f8141027a149c0d681f12082087c4ddc23d047e40c41d490368a5f011c8158049208a3b8476f955b0a4e26ec2ee81152a261aca293c5270a5e1acaaadc04720565a340f8968f2ab640dab47c3b5075640c49689040ad1b08f411f9031076a40da4ddd04b008e40ac024904524f6410c95392c3204a172482785b5135214dc4dd452980f201dc294568b847e087ab44c10902ba0502b43c1e904055a1636693e6aaef1354abb568385a609841a454578bca515c2ef56818b96091c2e14c618956129c630567f82d24ae2b06c6b92c1957fe29e86d92bfe162ab3ec0f7278559ee26a8564a5e34bc443b5679848a082ab3bc1bf0b0159d62d686e929fd59ce29e9434a9db0df4a7654ff89b253fab38c8770de559be2b2932d11424f62b36d4690e45599e26a9666acd70eac379547b89aa1b84a3d487d8b5221f2b34d2db0ac9599e38492db2755599641a9316acc74a5c9f25661a8fa4c1c98b565f8dba14e4b2ec709287e1bbab2dd12322920ea489954478cc216a42f79446acb3224441a867eacaf17cc37742e185c216e295ec5ad2579595644e88270ddd594e9be88a325f54a0e3689282ac17582c2dc56518bd2197498b564f90be59369319622ac97582c37756498dde206c2e856478f8221e2b22d2fb0c2e0cc2274c7c3104e21c417584e90de5590e3789641904e218ab1fc2b704e14ebe18c93aeac7b1ba42ef53178c8a4c5a197c61b065e21bab1dc2bd056e4782b1cc6ed09d9119623296378ffe212ab1ac247041558ce32f838b2b0558c69d5962fa65a224c387562da5b61582b15d3a9076d21a63ff8868ac53197c32184ab0cfd589e1298330ac4b1cf497056238cbe588636c8722abf3197c36c85f32bf24beab0fc4bb26b9510644f889d0ed6209c2dc86f103ea5102b0ed603113d586e1f686550b960c1c2845619860e140ab0bc2cd251e0c340b38130ac2b1904a56484190822182abcd5791139534e32094d2ac2717cc2dc9611ac161bc2b07c4d90ab558362f985b6ac17210443c560982da4f8ab03d26325f5) (ReplayFast.packedGroup 6 0x80abdac25d07220d42bd9d30f09aa5ec6a29889aaf5f5e240b057ad811602d2bd5d3172f534cbc42f57a78be618fc3b587b5106a5834139845f0d095e961ab8359143105861668160aafb1b3cb4182cd069605860b0810b251e55f41874161859a585c1028077048a04c418740998132060209fc161027d5e8e2f38680af430974964579f856a4ebabcec5f32e4551969db88892536498c35f864728ca0cd4348861725f55e6e32386bf0b715e6632582b104e65e5e0c683baae47198cb915795807a01b401d806b064e0c2abc9d563061912fe26084beaf234ebc36c83af2f1d57a6bc495e8af1f17ccbc6d5790a515876b57824d0c114ebe32f863f0a5217ccb0e47bf86aa07e41ae87bf275d4f2e1b482b104a24f2abbbc8890c2e5ddabc5c43308195e26012802903015cde33682b50fbe4d12a11c4452845590e34a8564ac4f590c3405601a79653c63dc8894a8d351a497d5379ac024de4a78435d85920d74b134e538be6394ab29c3592ca5572e07a95caa9bb1c14a6e541f8da2507a000c41d00014b3e0a892cead9f0194b6756cdad9a2c9aa23c6e3288d4f4e38293d2a4bf111492f57358c825cdab91c6412e690a5e1ab82969f0704147c1570b8db25c8aaefc14b2e1553360a595de8c3b0424a66432f8c3a0cbab0dc6d32c3556e612695b8ab9b10fcae6468d8c221a32a0dc6c528355dfe338977e800b053c002571181b65c42056c0df01595bb606d96eca707053c9c156d982ce5b62778c1591de1253e01c894eabb30544aec559181aa5642108c22d042150ee36d943a88d310f4234572d86fa5cb2abac12b2ae956760b4959cac1b18fcb0656df837a5b7a43ec66710f9562621c9588817b035405e556f84860812ab4c0db2add532e0739568984b1904a65486d8c82309236fc14910d9199636f8664909f0f2c427578784922112bc2c1652b31044e0218112860710b41814f6781d23d9abc1c65724c1519e2169466a5ab10b496a52c1807a4b02bc0c67b018e0ab2bbfc6e528ad21ce1aa82b510e55d0e1689742aefb39443228c00aef74cb42b253af8d7a4ebabbcc6dd10e158ae390874690e70e24b158872aeef4a6c198577582ea158abb9c60d0ac5594e1c581752ca60cd2307c60b0c1e5602bb8c43f0ab91cae124872aaedf19d42f1576d8486080a182c167026a0c14b7a576b884e039c3a6576981ea02dabb3c6d10b915d9621d8558aec7195c38f44f7885e1234209400f89ee13fc35940058a1e041409c40018092143c007800500021e0c09c5761808a053c3ae54d984065364102575f80f601d4162429f84be0a7c648575d81de124cbadc1bd28015d6633d849eaeaf0924a8b8326aeab03cc9eb575381f20782ba8d45f0bfd5d3e01083f0ae9b03e49e1574b82d21572ba4c099012e18eaba3c0f909995d1604c8456ae870b3c017574184961822b9fc0fb098d567e0f4959ea92b1c14a4a573d8cf20e5c39d573b859e0b44229428d851a22660768898ae73110c2305737856e51f49838682ae6b0ad43405733885e103ab82c16503ad562eab581052e090aae03a958a85470aac31882a28513198c1444c698cee19e43388c68ae635cbc5a985771c3d5cbe2b885690ada2d3a2ecc6530bb15cb696486cf2e5718ac38f57298b5e16ac1f9572781d65002b92c6e30a6e511ab91c6b72cd95c860588472ade3498c9ec517383f245ca092c0ff0249568e0a495a2ab4b1034b78841082330464ad2571d81025c72b8fc5ff2507195494147e180ee1f82b8ec0d501555c6e32a85c4ae3301dc03981d6ae2f078c1075715806e10849ac5713886201f2b88c0852dd91d963b280aaad2b070cb4a570f885e123c20647e3880a1f8c02f570d892603bc065570b83160752af1c1232bc61dd2b84c16d0ab955d6011801d002a00a4aba570782721e1c2015705a51604dab81c02301615c0607880b0adff10dc2aa56fd810602aab7dc41b07fd3e0e0a58f8302715b16126807c824b052409296c4a74f020406a93a6920f10c42064903920e240c03e55af809256bab7cc015003a01f2b7bc013003601f2b7ad2cb02614b360dc92ccade701c403a855b09b21572b78c6730bc1575e0a895d6addf0bf495b408f811a023c31d568784765a1ab76c481274d5b0e01996c2ab3b042cace56eb8d9a1c6ab74c03901e201f23f6c0fb05891e9621d859d09990f7620c83bf07fe0f743d287ec90e70d541c488728e4b0e5c10d42978716094c392428d851a0a5c31d55078372541a9c1c50f027102b613580ac84ef01c49c1426f84de183c13b47a183c6011c3ac875b0f421eb40fd82b1041d5b9e3d68212adcb00b410356e389361032950c075254152de0b694b72b7507f611381e303f95b8612682450b895b7e24d9400824b54d409256dd80e201d42ac40058fde4d6400283fea59f07549678124adb710b424d9466adb30c1419456d7806e108c9ac4fb9810a02e23e4c7c91f72063c7de4eb59d6a066c0c78eaaadab143c78456d387220602b68c091262155ee06b957a929f5ae44a756cf8096018415682c2ad9b0e2c58856cb81ae3b5ab64c67d1e55394e2f78e5299a7173c66956c782925b1607f8136ad7710ecae94d03906a20ba680c5ab0b5a34042f78d02a75b5aec9d68f48ad874d643bc81249e2703a404480c89d6b3c4c0c68eb4ad83)))) (q (q (ReplayFast.packedGroup 6 0x1cf42728ac5171e2b8c1578ba9158e0e4c12e86792f42166c15496ab2be24f12571cac50e7a2b8c1c9839514160af4b0e4ae3971e2b1439e84e515c65e84a1285710b365aac16a818101164f145304ae3958a1cf415e91b10ae2282c1b78ae2971f2b1439e8b8f17520e4c12e834c971f2b143998b8eac3b2b8c1b791b69d4b0da418c91a0971f0d3412e82bd23812b1e51282b7158d2b16b0e83432e5619e419e8ea5055e0a9410682a9012257c439e838509ca15c42cd872d0ada15a498e818128022e3c607810b00ea4f14206945f15893a96b0e833d0e7a13942cd85930ad23a9430097552b324f14554853724615caeb0e833d0e7a0af45d491c0ac3b1cf41c282cd2a2a2ea415e961cac3f41ec87181911fc9587639e91c1072a2c92b09c2fd235554561c99514a79b20d434153cb89a6468a9a6d0e9226e06347f651e5aa2e55728e3c63f2c25468e2228564a25f47948d183b3225d422e31f85f32c1a2104340427584ea1d02838c0f3016d3a9619e91c0984f188c31784708b8b5ebc1a742758182171483882751d4a0af461386cf2fda1394bd74c2797aa180461350718b8a030413a8ea5057a2f5412e8601069e0b34613d363052641c48f447c58cae587a13ac7c51d4a139461386cf02c25d8c016802907ea585c0fa8bd521162b247508e0b06de09d2845c2b7236e0dbc5608a8307b6471a613c4e52d56309c83891b7056e342456483210526048483f5071a0e25fa2613cc2718562ef451385f302420c64838908b2c3a41fa3e2cea50f8a0b3436791a9ae560d3a3e2c7c521235fac838c36f06d62ef23e2c7c50cae5f8a752c3530e2a0df48388ea5067a18049b191a89d4b0abc14983b70fba1dac5ea90911d4a2b22848c2bd05261394300813526c64244ab9957ca1230e448f9507186a613943e2833d2d5642449a68d0915923a8409081f9063241c4b3c9080a69b0adc8e05091984e30ac5de8a270be6048418c90912c3a42023e2c7c5279a2e42752c6451582292c2f994f29107198c34047c589ca555c38297e317aa5fd46848ac91d4227ac4f4812103f20c6417787c50f8e1ed444193cb2876324c752825d2f6a16b433a934cafe321e43e082eaafc75f8cbf897f5856e0c84bf9c29323555fc62729557184e2ef45138bef0c7e17cc090831907b616dc425884d102e1f1c278869505d517162e285d90e815fbebdb97d507dd4c76013931cafdb0e44bd057eb94960da451357e986d2292a2e2c5c506fa1d02939c05f0fea12c22e2c0c10b8a49cabf3c0752fcb01e40eb57e18dba14dc37957c3a24e41ec0c590e2a4e749cc19e8b9106420a4c27293cd0c0255cc09a8a0d2afb43a489b818b21054f3619082932fd22b9296fd2df2fce30aa2e2c385018217141c89273864246a614991f28b8b194c365870506420a4c2e24f75a10643a40c88fec8b8b0af42d584e5235204ccaa1813500524b2c90380772f6e14dc10185c51eea1ba49394f759eea39da8d4d1a91a125fb456451a9857a4f348d54f7598fe0ad48d540c18182175e39e97c28183175c0608d83070e1394abe83211eea2e4414997e109ca0e1cabe91a91eea509412e834d05aa0c8433a8293070e060404882a92ae647a41d391369eeb0e1c8d4942509ca55f4163832109ca555c7ba57e18bfe5f8490557e39a1230ac5648ea10ff6382abf0c5f322695f160288409005d3dd614985930ad63dd28b9c36922e546a627283872afa0c84593859b0b2615ac8d445d78bae5f44be257ab8c8a09442f797aaafbb03d49eb53e190f2134c9f057b9a5820a9415682432f715f462b88b24af8b175c3a056518c7e17a4b28884129e555ce300955d81ee075a9e6c2b72fcd4c6e12582c4a5bf0adc1588c92a3530af48d485370bfb17f41d483ab224946a673b8e7519de304463f85f30f653dd67ba8d5aa26b17bc74f45d78e7a164c1be85d7164d3de6903908309d647e22ebc56b0bad3dd6272955d0dba14dc3798f791eea55ca2fed1a9075a44d22ebc3211ab60a4cbe840c1af8603042ec42938632329a0ffc4d30ac90306bf0873d06fa5fac12e838709ca194c365870506425f74bda817d0bae5f9432986cb27b60a4cbe296872eda07fc15680c105890a4e32986cb25be0a4cbaf802d03e65f5c1f781ff2fc5175e2d586750c764f342fe82c500d2018406082ad0bae086498d45fd8bfa090c2e244e387a2138a9e6c5ab0cea18ec9e682a52d0e175c10c85cb0d6600fc98c57dd8642139432986cb0b560b4cbdb97d52fba19d496f97e4afdb048484157eb857a0df439e83212fcb5f946c057e9856e46aabf2cbd52fca329aa7ad4f51a115f9e15a8baaafcb0adc18c91aaafc70b1407d95be8baf5a1c2eb85c4afc31cf459352df8d96194cbea92c72eda4b7abefc2d32f120d42beec03f04ba1c1431d83c907de4dfcbedc04f27115f6630385c4afaf5a0430385c2afab5edc03d843904061712be9d1b5074e4492be8c537240d5f3e3228272af9b11cc23b803f263d5f0ebe18b24981f16ac36982cd292a54341a84b8f971e197435d85ef0db6174c974885510c621fc98b86ef0a6e303abe5c6fd09a621babe4c31919495f1e2e292730b955f162e285cb08724b1abe1c5710e815f062f79626af7f590437757bd864e0c42bddc2ad2f7303b416257258d765c92bdbc5cb2d02) (ReplayFast.packedGroup 6 0x2f0494b8a10b10f13942e28d0b1a2661c629e84ab30e1348658985791a414a5e0e784ab30064a5c2c745c586fa17642e258018e9211942ec835306fa34546ae8bcb056e094c52c98011a5111965e582b714b234a46b3864508c91716367837d2e5a0b3438f83950c561712c42d5dd0551620e2bb8ad0acc7129cb3193b4b10305b40ef586b863261aac3dd64130f52136bb8843f109961fe1c99424b0fb19c42ef587b856a220ac3cc53d30e62c8c2bc8d3ab0632c6c2bc8589306261de41a883caf7f19742f786db2f7d61d632985cab0df0ad4c3758658a7a1aecc0285f330ca1dac347887f0ddd21ce18c8872b0e7128cc38c82924cd61be3318682b0db00fc01e85cab0d70da4420586987265e82c33cbcb06d23282c32c6bb07b64ff4c025863a52e499ac30c31919414e4e35d8813104e1bdc37985e70d1e4e4c2e1541b89a6506aa1ed6af2879617e030802eaff71344bfd48498c9e51f4158825110922242b1cd31307b658e2c2ec53724ea6136c2684ec8a4f014427085270235616e12882b12c39616604780b48d271a4c19b58578b36450ac2ac351069a0b341c25853b02e46aac28c65508e9613e0c88fd6b09b179c1ea85c2b08309741c8834c865b0b34bda40c181821c1c1968740981f054c277432d8182303cc20984d06b61b042b88b79065a1c32c26c5710e66164c2b492310a6e2dc2c25c443108d61263378846b083030460798410d8219041ad870b0ae20cb458d58438cba610ac23c6ef09ce5832c20c0c10d82303c1ad86410e1622249a385710e66164cc208b1aaf2f094c15b949d2f2e5f3ac22c17530155de60c584ee865b22249a3888f0d821be426994e9276a157c196972f0c325de2c21c5ef30420ea43405841a76a48c429b972eb07f013c02885e4b07b083c3d5c7ab0f052b1e32e8ac68ecb0c743b2478b8efe1e2c0bc4c0f981e60ee2b88b22b0732b841588af8b06f30641588c84b06b0c64651582f888a118ac16c6d32929605ec0b91c0b04705c42b24c0f8182608cc168d130c821b0460788910e11303e41a831909ca15c4399859b0b261cb42b68569305e303ac19c65d0bde1b6c2e94c0f9792327c61f8d3504ba198460793170be6357a0f9c25b03e560c66938bc91a6a0adc415582f862e09e415a9723057a1bb42fe91beb05b608c06086410ae215a4afb888f104e5f845b4582b8c8257dac14d39b03a91d9604180dd031a1d92c11c0c10d8219043848889268e134cc1187330b36164c2af8615304e4c2437692310756458ac13c3a9076a4532c11d82301816096019803709e11f9640487e507bd608e36086410e1222249a3888f104e5f842b68569276a34cac10c5ef0db61bc22e3c6550b8d31666268c5129f23162c0fc889303b4d1ca7457398cc21a02973c6450f9e1f443da8835265a5f3c2b2809d25cd0b5e015802d05ad175e2529738818303042eb8d80b037047427758198c2a1592c0bc3ab224d6056275916283430d64129961d06b2029ca4e83ad034158deb1b9510b027029c7fa433582ea600c3e98334b02300b41f297b6a4eb1aec93a57bfaf7e4c5ac07c60102696036990927d30171594c04c61f06695f8635d97e0a9a31344a6858078cc21e42c02c3db2c19600e0ba93ca88cb029c23247b98be61ee2bc2c3af076a451293ac6dd24e95c5634882eaa3d703947c151c78232061a8bcc079109b01dc30447b98c8a16e442687e90f72218c1388d1f8c2e1a02424c7b504e51196bf1861507b61194b0648418c8a07e42f991c70b721a4442447d9a36e41c47fa47b78c7e17cc33f4791894a19fa165c6610be618fc1ed84a502bb5834420867e8183175c3a080c11a3e45e41bf874122f21c543898bd512e21aec53191eb1a5e600c3ec831b063a359415b82530c8a0d5c26981752f5e0eac3db809d0142601c13881f502ba0cdc3e787d1106a4cb4c02415d89ca0b1c1658311023a0574bc2819f214e43643c881370b46204c3c190ff2e2a13c2c03c7af0f724d1c43598058aca4b9e220861525ce11dabc2d5992f0a180489347b784e606843c987b6af5f05d426982b704a60d5ca4e87cf0f9a1f4494d87b510264cb43eb97cf0aca0eec04e8441032e11e41ea84f08fb31d048bc871517aa298c8f58d2f30060adc1ab91ab0c0235948d584e509a605d487497552b323fb48418197077a44dc3ec85a326425ebc23b580394c62f5415b83172aaa0bf4a639803070e0e245938c491aca05d4871907b27ae3f940cb91272962069411f82a2b0070adc1298357076e1f743ec87b524fa5f3c19a819120f547ae15b825306ae58743d79347253622346b2517997aa0adc1ab98032ec617643678d7705260c8465381f90be647acb1a9178b007094c6978a631aca6006b0e84d302ea11143d793470ac95ffe0538fed20e246aaa63c6012d690a1e0ba8b7c841b1eec41a82870d020834a6357fd8ce21b942f057fb8a6e13ba274c6bb09d157963ae95e4aff3134c57157f78e7a2cda22dc45b0d055fd61ac8357144906260138188afd712ec2268476831300ac0c457e982320622bf1c3db21151a4e3498846af5f11042b2572baabe4ad2b0ec0a70ca209ca562d0891fea065c8a142758ca2211a060c0c1158a09d286ac19d22850f261e48456971f064c86a4ae3888e1592415c66110552b1e2f78680958b)) (q (ReplayFast.packedGroup 6 0xecc8b54a1f98420dcc50f521799d2489a6f8c4d3059a1aec18b8d6d188219343848891111e22243b587b510264d1cb1c93cb1ace05c4369834f061a2f2c12781f506e20ac41384c1d99d21196367871a866b0cbc69441a19a2a11941a981a11be20e2c36c8c1d1826287c2698175066a603430b9844983b0e2c1298d5d066a2962232c1a130e637c41c58465242e1d4460f8c1d27c314a49dc980488cb0684c3984651be2111412983570ca258cc6b55217ac56068273dc0c7054511961c5962b0ea239ec73f8465182537c61c586d9065e37c42698a7917d605d4129949d2ca61f4430a977a88cb0adc9d741a1865e11946ff8e831b922aec0d08c229d2737fc27285d923d23a4cb5783db07ee485a232cd1527c26284674832f314a35ac3298464b14b1b3c38b58a3a65a499ac50cd1530e761cc6b6589f8a6e496ac4eca77183e0ac46455895849252c26e3c37306b2371ac49d0a124b613ac92057f181e2571a197d89530ce0cba659d7f1196520661b58aba865f624c36c832f312a6184190881909ca328452c8bcb024222146208b1d04ba0e443a3908502665aac0868350b1370dc41b78ab8b1330cf417e9897a212062c8505895865e2064c4a8657312d6256c4a9892b12f1d1ca7657ffaffe21c2197cd15312662541978d6a8d2f1bec34b58958db23574a388d6cb12720646b7584591364bea521c65f0c8251a23e6c3730e191d961b48884865f1b641c584e90a52227c44d88a30f6a4c8493e8755065e33c42698a432fe26112197d27d264220643a3865708b21aec367871906a61f34269980b02ea0cbc50f82b72f9e0eec3b283b68f9b2aacbcb8c128c3713249d544e987161b6437d831905920d5430d84e90d1b1f3434646978c361a5c438937d0d1b2274b22461b8c361a32c48c36f11095c5632f970a99fb5c5467e83691841623e21b855cb11b45ac90683b523c1622e11e82bab1131c0c33c934eafd35d24bf455ad856a4c228e3c0752b5920663908819238e5cc28fdc4eb23f5621e18c812130874834acd90a0a7c31c8440c832b2fe20c84c30837f23d9471e8e3872110324f846b6865729da3452c0ed16b2142065c80453e19ad61c8440c86bb1aba29640ba835917961914c0e87af0fae217c43b94e910664df4bcb838730864d446b451c7a38e1c8440c86bb30e635ac3208d5d0e1222249a38d15059a4f846209883856a61e29f0d3e12a2961e615e91e0b0e70d6ca778889268e29646ae980182ea53a28e3d8610d7635ac3208709111e209cbf091c6afe30d541ac8a42ae630c84c30920cae2b0dcc1b68a428f8f134429b87c6a9bf0d0c31d4b6ba9be2d4c2b98b6aa9bf15e4b9853e182e253a29e6d47d0e1219345f54a09886a0fda40cc6bb141233a429e93cd10324f8467a831902420daca6f87c6a7c34f8464f4819839e14f426993ff2fe21f1c586857919a91f1e35d831902420dac2778819102e1f1c4409714afe34f8429e81cf27fe32642bc8afea7c314f435d831902420dac9f094df8d1e1a54bf886f2a7c3073c29e86bb063204841b584ef1032204c40b875510762204c00858ea79b295c9f08a5ea52f28042bb8aa099d303046b58a0901821394a6f853714b20c84c3093cd055e4a5c0908ce90aee2c229e6d86106424f32a6fd4df14b160c691883ad23b1537e272832130c2481caa18553210615dc0908b08a79b46ac15b8bca941303043ca8a0929be3584a6f853d14ae073c5e48645056e2c6c2bc858b1a6a20f425386612799600e39981c8a9bf14f4a6f98313006297a693c1751a4d60c629e874929be297c0e793ff306250f468d5871910261a63a99478a7ff4ffc9da5831b0620df468d5831857a14f4272983117a2311469d82b10ae6154c8da583186de2f42a6fd83129bd578e07f81492bc560c629e980327c1603ec418bc6b00705d40e78d26b0030ef433e86f6afff1864a2954dfa7c2598c3a4865729be50f4bff54df839e14f43a486bb09ca0af4c00837d18722efc15a97bf224e476468c816d29bd542e409950ab0031b3c38f57ff9a1a15e458857af8af227daa1ec37d30d14f86b318a511a4315e44fa4a0981821e545048d5d1ad6348452c87490cae2f2c15b86bb09ca5ebc1d58b1d0aee154c6a9853723b2458c973c60125a534863a48a590cae348429b91c79aa63f162bb8b1c9a4305d41ac84d30d762f2c15b825325ce0cdc34893e10de5325eba491c694130304504419d833a3f125d2d5552b8d29de15b82b51749282627287490b8a34523cac0c10e921e546908a0914ee14f42728cf515620c6409081cf287929de53b81cf0a7a139464b5715ae2a1bca64bc321193e0c64bff4a778a7a29dc52084ab30ca0c6455686cb0ca64e4c41d85889413600429e84e51412325c53f4a09b00214f427298731412073c19098352ffd282650485791521600629e84e530e2293c64bc1cf192d50f6bff959b287a426a64bc3212ffe0c6464b57ffa40e44dc9e1816d00ea1572690cd6b09ca348453c8cc1063204845f582b7252e566c9b2907aa52f46acc0790829a4361841908a5917960adcbff47958182348494b41a182ea600c41788330f6a1e549be81a0a52f35ac6b098791a5934860608d209a4f4ffca744d218e92600429e9887252e19146908d27095660c2690d66330e2348294bcbc90a7a) (q (ReplayFast.packedGroup 6 0x649c16c86b50fce0e241e047e78a7a649c36982d90d6a50d40e781d10f1257dc3208d728f13134c447888910264d1c27794e924d2040409180870f121dd21e0d41110721624a1a81d1039e528c269825706b653bc447888910264d1c94d84ef09da49a41988103024610841e087790fce0f7ac98c6d30ae22c7ac97c6d9325d64aec958e9f9d3e1b6c3698d77325f649ca38992d8da6357a74fd9270da63a7c36c94711d0964ae369992b11124d1c58f85791abe4ed469c592b8d6a649cc9587cd145164ae36999270d6a1c341ad83530d3e61fc3e68a6cacbb1b6c32085ef2cb964a67bc93b4b24f1b4c3678d748a5752741ab82b10a5564963358722ade35bc443b55798db255e4b114e599caa17ac72c5923912220d4b9159218e420302b15d62b2c4551de360853d0db251dac8fc4310821540e97f95030e4e4cb434793d4b23b03dc162591baa36568ac8cc4812199645e0c19108ad8b10f4b625915888a5ecac89c3190d7a1bc2c88c65f2f65497e32880a724bd643e29c926ab21b0adc415590b8af21d1ac84c38d2e6d641e3a79488b20b111c33597b2b2070dccaa059018e9e1c3ac7fc73d27cd572624f80c70afd0a2e11e81ef0516086a9c8c22727211ea63c087a92b9163f604080b8abbf10dc01f804b01da1caa9cdc0d72bbe4e6c7dc58fb82ca4ae2c7cc3ad23ed63de05a80b72f5a41c4a9c802300e204bcbe158f581820682a45c0e5291563ce05a97ad04c60d3ac78c02300e204baa4cc25d293163be26a93aab1db05c4bda58eb82ea1d7ab0cd28307da5862bb7d4672edd63a628184db07e1639e07f96c2b0b7111442356458b565912b97c36f30b52daeb978b6aa1ab065c86a58118caa6042befc2612fbd5fd61ad97f4af3f0e34bcf582d8b5660b22ddc6c50b7553ce36093faa6271b14989464b8c9653cac72c5a12cf9510635c94408f4300d43d058e380e618221e4c095079161f6372987cb1c310dc2ac58df894211dac6ac07931a9637636793e6851f0a3cc4558dba642219228ac049008a1452a1fd43f29116366329986cb1af17ccc6844c580e21312a1fc5eb287d529603a94a4ac8317ccb2b964131a1635603884c6b1a720e42c458d18cc2129c33f543fa87e4d6ac26c6530d9614f435d8813104e61323eac3d50bce502a3bdc7d50ef6048ac26d84d26b5633e12b83309057190c41547b78cc2129c3db58cd86b20d6c56558cb8e8e1d42c64c35505d1631e1e383f0ad7f06d4b5f58c5894e1a0ac61c4ab0c861a0ac60c65f0cfd51ae36893f907da179ca358500a743053c9d058b58daa140428283e93169612e326984ab17f18bc23c58bdac1a595c1ea85330a01595e35c9656b177209c34658b9894e12ac6ec58b7895632eac53c4370a11186e30d98a6b16b04b403e58b387aa1422c58c5390b1160669be88a30fa24cb426a981925f562be31c82a690fb17bc43e54fb888a1944a7d58ad8a7a0682c55c32b06fd62a63358cd4b14f19ac97d58a58dd219d42f058a1832a3f6ac4dc6810cfe5dac37758738caa4c7cc39802e8ccb17bc332587387ca11c2b1cc6bb2c7151a63079468aa3f223ca8f563d8cea58f2c33c17516ed61769759488b0931c44198415d8be60572be2d7c50bc95fee35d97faaa5f06f4a9758478c821c22c22c6350e0a15dc37381192b29585e16683130216585aa61c5a729865222203c40707a56036026804b0391535e2ae8530a7df4fbc294546f888619fca37848290e3223c4448871268e535abffc2a3048250babecc2572799592e2f9964b2c1953b61be92c90c5653b213ac44304e95f562f785d0aef7219c264930eaeaf197c98757318dfa1c8c44e97ff11351a4e1b182530c8a1a4ab22c5ad0bfe3ec2b1cc4d130b90c0e1818470ab030e3c33682572b0158ae2f9863f0db21aec44f889d27de1dac41382db8b720b6c37854a18c8a190c5f5538189de4e042af53ef8be6169c36c86fb0d76227c44e876b104e611c43853cd8cde110c997536b888e6122954d263253659128f8c36504a6193c9b54f7999f620b2749c89329893a3e9f793b49be317cc7474cff8e924d4267dc6dd0a6e134440e88270a2251bc93a4cc184065f54bec4c41998233ec2528cce98471b9c3594c21af5a402260ec2970f5d1d9618c86d90ec921262fe91f0903300fc01d8f78866b0bd435941a190321c840d087472e610cbe1c6952a83430cbc40c872103420df43679216865f31041c2833510321c843a1832f1092308460e8ab89093068462082cd066a308c35d93fb11124d1c9e58171163a5ed45e58353109133a6190920c988320643908743244e287ec4d8a1e98470cd419788190e421d0c5558c13183b029c80480b720e254e40398071064e623240ccd6f1032068460e837d2551307640c833525521aec6ae8c1d2942308260ec32f1aba1aec60e81711be130760d08353059a1aeca8a88499ada310452c80a71091206660e8ce9184633fc18c832f10323a4a674cc1d19d20c84c30986723d9307661186cf183a485e3a3871a983b3074611cc23242e4aa6190986119d2483290bc7431d3633fc1b6922698470cd461181a1059a0e1c1a58171065e1aec6ae8df1a7964cb444993cd1ad9308e6f887431d36489c1b88c229be335740d082cd065e0cd4c3f8df1242e1e5491b920d072a5554bab92a923c2) (ReplayFast.packedGroup 6 0x139a2e9c73322d5139e32386f90b4e2a6c7238373276e22445b185791c2e111c9428c0289731b543678e5d05ff1b3c36a8d4d05fe198c1e083098be61ad4ad642ff878217cc00386d50d3e12e42738a95145261fc17f8309288a150225cc3c10be618fc00386cf0daa1a6463b8e490fca15b460285411c320adc25c882e89cf0f042f980070d9e1b5434c84e7291222249a38c3b0a83001c36786d50d3e1a64a8a87e502e215a42b685630ac2111c26a8e0e89cf18fc63987e506e615b49db8bff1c22224415b84b98cc2580a003c0070daa51dc6a744498dba4b720fdc6610f21079e37f97d8800f37dca3b86cf000e2e4a0f2c5b904ca1a02003c3c12912377c003868f0ba62a041e086471bc21ad4448876b0b6e0f64bcd8035111e209c93a88131bee51dc36986cf0d32079432d86610a82139c39f81a1315a1bdc224953b03f62e340f3840b29f217941208609097210fc9289249095e1f8a273c1e70ace07ee33094771a7d079ea3b8d5a83cb224441a8de10782191c0f386810cfe039c3b5979b045e001c34786b50b6e0f6401a888f104e222440986f91bee51dc2d382d90a8224143ad87a303ca4cbc22384e683cb08bc13281e503f5079e003868f1bc2223c41388930ea6204c44888350ed651dc1e086b50a8225c432386810cfe039cbcd822f0b6e0f6401a8e0d0eba2024258853d03ce1bda2a0c541181e1bda273d4771ac91126a3b897083cf191c340867f01ce5e6c11785b707b200d4706875d101212c41da858a800f0f043238de10d6a22443b585b707ae0f64bcd8035111e209c93a88351112383437c8df728ee169c16c86ef0de24d6cc56854109ce54eca6181e7262a3824984867f01ce001c22484b10e9620244e1875c800f5e6c0f3953b006a001c3ad87a3262e07ea3a5c5672719112637785410df2241433f80e7006a626c3ad874b0f4611240fd8265265d4e36258899f27194c566fb9477172138266f086b5111e209c37798ad24ea51dc6ef86611a7e159c6ad45d39bee51dc2e9865d1721174e35a83c1111e209c6f088910ed6191c36d85b70dde15049d183d9106a38346fb94770ba619fc5c845d38db6378444888550ba6223c41386b507821daca1d953b2f3651dc16c8e0901ce4c246c04e09808e00d43ae87a110124c2425b4a818782191c6f086b511221dac2db83d92f36223c413883510aa3834a3b82d91c162a0470486db0cba4c5437786810cfe089c2a080e70f414e8e36d943e9c1b4e8c9894df7a8ee36041e08e0d29460f0470694890d6a0f046f08e0d0c8e1fa42dc8df727fe51dc2d38891106a1be42b38d3f1aca19842238681108e09945ea53ff9bee0f0470686471bc251dc0d095f7112220d4c6885751a7d37dea3b8df71ab5383636794771b0537dea3b86cf1b060f046f09275320e21e26f1c63908e137861e085f31bbf51dc6c04ddb8dba51326eac0ed19f70a44c454b49834a5c9a59ec1b303ad2a06a3b86cf167a3834540857116912a0636a86cf167a51dc7068de3315a06846fb8b490af2376c54081cf27fd2cfe2f9866305664c2259ed47707821b5459f8de5291222249a38b3d0af215dc6ea8ddf31de378259fcb3f28ee34ba59fc3c10c8e1ad434c86712912223c4448cfb268e2cfc2bc85771bae4ed46f34b3f967e2d042b98e8f167559262f59648a9e7197c36c8891111e222441a882724c61a0437883a90a514e8e9d194f28f2317cc3c8545da8ba1792a3bd92b078251dcc2e9622a8ef51dc36a8d4aaa7717dc118979aa8ef64ac1e086470db21ad4c9787272a760684afb888f104e51daa9dc6d9325664bc391866b28e254ec2b78d34b25f0f04c2e992ab25b17ccabc592bb24e54ec1e086cf325654dc6bf592b8db262b429b856f1ab234f4c92889b264215d469e93b51ac5649e36786d51a9951ce9a39472acd74ed4b1bc4c9324955c636a8d42aa775194a8f86d928e22c6aa9bc6d92c465544b2b54778db214f4b359476aa3f1b5458b54a3911e5222a32c6cf164950d632395f6a85b14d4a9d5269a68a1c9c30b957089e3134c1ed84f0a4cf5b1c07f95369d3f0f6cb1b85ba9cc70e2ca324c158dc251c25b6c3c10c8e1ad474747e58e924cca3c4d2db0f990f0636a86d31a8e64bc1e043df8866091c30443c19d3e0f7c0d085690d320f0433899270da61ad43c48e6319f6223c934478987be068474f85710ad20f0433899270da62db435a8699285a33ec306877b911e1c221efc3df3259142e367874887bf134c29e992705b21ad4b39850b111e2224409934709de0f7c0c594e88a171b4cc9383c11d3e142c3bd94ef06b62cca3bdc6710d3215e42bb877b2bee1834a168d548ef759cc29e94111072162407294a30d6a1a6444787e519f6129c710450b8a7a649c2c283c11d3e19c436986d505b21ad434c832b286a15dc1ca85532462142ca08967310724a741d381d10f121c32285ce63155a305467d951e87bf134ca08850b29d2499c2af8839111e112c2c4881309da13bc210810102a21dec1ef5435b2561b4ca1a592b8a7a649c36986b50b1620e43a787cd14b53a7e3698d7687830f0474f52698f9a2ab23f2c4d3111e2224409934709da4eac93484210966112c3f247e781821d221e0d92732561b4c35a993103420f043f38e86a86b073c50247e78a7a597474243c18a7a))))) (q (q (q (ReplayFast.packedGroup 6 0x547a98dc0eb2e09283601d85b10b5e0244085802e850f0a1c5064515855e18b431a85ab0b621b4cb0382a5054e0e74af881b10a2945fe8bf931aac0f16b42d88241043d580e77e8f090b9e3c02ad6d5ad1e5157de23e92d4aacb559421584291f2d5596ab28fa8abb3107c20e8fa8ab5b3c8c2e78f32ab3716b42d8968a9f173e2c2da8f3caaff3d142758ee4aaa705bc193807b0ab9547ea8f97b4a26b360489a9552aae30bf41905553aaa63eaaa9fc2fd2b3554ee2c28746aa3f05ec0be93109eb73d6c7b154f5adee02c2a79c43f29ad4d861269360a9af092c44b54c38b5616b412684390c093c86034985e8a2b0ed428a8f20a9733c2c787826b1d55528e21f8896857701b403482baa9373d947a3826b1d793d3623583f08a4316b42d7852108213ce679c85b51e99522e27d944ca8ef057c0eb53b1a7624eda074c0e900f93d6e77484eb1eb551a6b588faaa2ff16ac2d6807522fd519632e9660a89b10dcb9451358be616ac2d691349ed719f47b554458b5616c4ab7543fad663eaaa1dcf332d923c92a1acf470b6a3e32a08c0092bb14ffe08896d0a2ff01cc30142e385c60b948bf53a3a94a4e4621d84caa71b53d472f5361887a225a9aac4d90a924cea5a6cb4d11354cf60e7916aa65f45ac92d858724a94c2698491e09cb7339472d8c071cbe594472b5309a61248da98ac38506954c261d6916aa5bb06844d2528585620adc49f52698db21aecc5694732ce1499ec5686f29ef3136499d4ead89aa51fa751c64d0d6e17bcb2c93fa9cbb0ff49254e498d6e5972344d8d326421d3c9ea868927f5391eb42855c9c7719acb104e1980c6019c2ad4e118ce21b94c1f4e0d8d6e190432f86d91c1a38441d183a52c4d384670686b70c82197c36c85292f1a227c1d796029c1b190435b94f30e1d38261b581cf2e6d37de9ee8dbd2eae37026f0c3710c9e0e34aa0952a933326644cb802e9bbf0144b894dd3827a535a681c44d08d60f1c24f4407889a0f8c2034c7786c6526a639d347107d31a6aaf95c6988f226c607d27d06bb0e2c1ae47e38cda1f8a602c6e130312e361be97a096db193c1bd870a969b4c843af4ae389aa2b8a54ac1cf226d1a363e1868c950310bc20849c385921b0cc244971855e0a8a34bc4d10dc21a5a4aec38b0dc213541ac81750aca6064c04490591121c3a388c711066d225e2d685ab0c091f961c587e3912e1f8c345957e8fc74bec34388968f231904385478f86ca193c12987d1112605d4385868b066d1dee99688a110664df43a5c38b24d11b562f285e1079a5e2a369c24704091b3e169826106a1196e04793da897319b49b084b90fae1a1cb0341dd888a0772307c00706260c3c12294b08b6f1d1cb4241dd8ac61e3c0ee451584d63ab2288c71529721a02285c1332d5654fa259c08b005d0cc61ab833087bf1a54347868906b60e2c30794692eee1c2a1ecd8cd14e60dcc6e943d7800e00f401d83108783001c036803d007601acbde4305800e0c3418283128613080417fd2c10bca0f7c2f04103856e2b32003c6b507820c2417f86dd09a214dc25986fd000e191ca4494c31122223c444876b10262074413934707b213b427786f30dde4ed41eb810302a617ac200c51126aa10043c38136800f001ca3244b387820bfc18484b30d6a191c003877b0a6e1b74413965716f112ce00386cf16f5001e259830905fe001c1e082d90a1650d444788132ff6209cbf0815311261d4c40e84d10dba14dc289858b039e499a259c00705fe12cc285c571034112ce2c283090dba0bfc29b800707821b3c35a86990e9215e4b9e85150966142c3388f788a2b18fc2f996412cae61ec636450b9c764ed474544b39d46150471d430987820bfc2859435112220d425983092f3a2c8a184c3090aee001a285c6cf000e0c242bb8b248613355c1e0850b0966198c184450b8d9e3562259c50b0966001c34c8c452e7a2c8a285c2ff28ee030428544b389660f0417f800728ee1b3c34c87e71ab215a462381a10be618fcb9e85150ae6358c2698b592756340cc684515ae7a2dca259c007096614542b48d508a2b1b3ca3b82ff0fce12cc1e0863f000e1a640d094352746224441a98d718d21cec61f8397163512ce1e082ff2912223c44888350be618fc16c86b50a2a0684c6884b28a2b0bfc003856d0ad22db469944e7808e4e421ecc3d90bea16da259c53d09a6204c27683d909de209ca0d8647291259cca08888902a220e4430934727ca53a42af80e52ef2040430a81230ef21fc425985f30d020ed437b42ff85fe1b546879927078255c4a8f86470daa139c34786dd1a820d6c2ba96311a61139ec9383c10cb655c4a4488930ea622249a3888f104e207427386470daa1ad4369853909aa4f74c77965f0b12162c3798515270e17d42fb895d29151b4ea8f80070daa15dc6a0465b8cb61b546a244e789ce649c1e085f30c8e001c36a86b52cbe1b4c2bc857316b91b4ec9384e7078217cc3239489112220d4c6886b52cbe001c36a8e0f0aee2d32273c4e70cb6001c36786d50d321d24b9e8b5e89cf139cc93465b800e1b542b88b168a831b741fe86672c91139e1e086d509ce4edc1b98a5289cf17cc44888352e4630ea25cd47d267a4d8217fc4b909ce0bfc1e086d51536391c63a8373276e4b6c2a044e789720bfc00383c10daa) (ReplayFast.packedGroup 6 0x288475e8a85ac0e1e0445481590b5616bc7c688a7086a0fc422c86ad0d365ca428285ad0062037421596a524f657647a78759272a02acb8e80831db6283478d442b8f02037401881591f1a00fc7c1807f01564e547d58f55085644d24c8c9911edd288635685ab0b6208949d698b5040d235601885ab015e1d74135876725825bf478548cf8b5616b402188cb119e3b742f488d4932310ac4c88edc93af00c42d5875d015e1d9c135971d25823b2a4c8c5ab0b5e3e3421a83f108b216b4aec92d508fa5642454c8a71f1a10d445494d71ec61e047c683b529863dda454c6ad0d363e3445384352e5214142d585af07e211640948ebb0f0203745109395115200c47d489912bb255847a989d722692886055971d01063b645068f1893af3aec2d68ef126620bf47708f851e8a09b45104991914e04a475d88a92bb23ea47c880490f02037401885ab0b5e3e3421a83f108b21ab434d97290a0a00fc02789d71db203bc50696491e323d8c041823701565f943b3852f132262d24ebc0dd006216b42d8971d0ece087c4c8c225047e4cc4ad748a98b5616bc7c6843507e211642d692d52e6e11f4ac88ed8914f3e9c3c08f9b1f1a16ac2d78625025218cc23b83f1085a105c1fa84e528765a5c0ac88a70a8e209445480e51d7a00c47c9804926b208e41198f7b1dc23d1a454cf8d0b5616bc312863308ee0fc421c8faa914f1e047c685ab0b5e1894094863308ee0fc4216843900f601e4a1d8fab114e5a8475a956d2d45229e7c9850d0a1e541c78341298f023e347a68129101b03947cd4129b05204a47d5479d95262a641fe8a8482535a847c686ad0d3604a4282972900ea1e049eb85f19e36062c7794129825260a47c68f4d0f0218b4319879d141a566425989a909ca0144b6496b9093e11642f88edd2daa5c4c4c845f180a212cc78295652d2e47ac2f887f5101a12dc7cb8f8f1e06143c2a345f1808216ac45485eb0be2229c02f48a9808216ac2d689d7115217dc02f51eb8b5616b42f985ef13ad1e768f5832123d61e0417e879d2d633c6c0c78f868f3b60a4b5b91eb1dc23e347a698290f025a5cb50879c9f070134b58479d9f1a3d34ab28781007e16c42d78fa91f06056402681090f3a00bc0448edca3d760a4c244f838f023e342d68f0923d63e0c286927a82533e34c14803f0d5a16ac2d7869b00f201dc03180712e520fc4c5a85050252509cc24d6a31f55208e21384b11046151ac14c7811f1a10e40e58897049a092c821581980ca225ac04c0e301ba3acabf2cf050eb24e540558ebcabb357647c8842b1f293c160ac814b1e095f6628783249e9f01240238f4eaddb5bb47c957bd8ae215b4ac3533182b2055c7bb4f3d806a00c4757479d80861e047c685ad2f7a075413c87970f3a4e64ab5847d25aa4cc49ac80351e825c4479e5331844a4cc49d657bdb0523ee2b65c0e52d951e7e240879eaf3700cc01a8ee4aef3393c2f58e4ca3d73c7c7cf8f0923d65b567d496d51f291e067c68f2f0f024ab459ec0eb167934062d68d010bd617cc68347818f023b6abbbc10527415cde24792d482bb18fc0ae57139f3e12047ca4a8f951e17ac54657058292639ab76cfa70a1e3c1aa1dc6ad0b5616bc34d83f528760fc2b04c7330b011e063c08f2e900f036c2d692d508fa02ee25880bb100d4e0e3768f328f033e343c093829ed73ec47b58fa2ab83018c0f05383a55a4e0cb9b95c0a70718cc2d586250b5e0fc423b80f92706167c9e153838d5a5ca434d85050c4a18cc2d585af07e25c4c23b52ad807e1ab42d585af00f201dc031807102da5ca4bbb83f08f033e342d585ad0b5e03c43c092d5085a49ec1f885670aea5a44bbc81d88f033e4c9568f8d01e21e042ca93c28f035824078953908b25d3406d841b2e0a06bcbbc81e10b0a12c440488070f024e64b8896ed1e323bdc0049382aef300fc356807900ee018cb949777b16a5ddab82c0f12e0a5f94b94570581e21ab434d97050a095dde356869b07d214140b296f9025d5826b04974d9e9a3e6ab93c59b1f4558262d6847d25aa12047c94f4d8b5616bc21a8f4ca687167cba644b3809a044425952ada55a3e34356869b268610d4b9485051e5e16440d49608a6874ab47c68f2f03525c9cb9493432e6f166c7d6572783521ab42d585af0d365c9c1f885050c6618942ca816d08ee03c40ec57278d5a1a6ca1dc4370a094f8e2ff943aa55b3e349f18f2f0c6616ac31285af02ca06a4b9383f1255a11dab93c165035201d40eb53e3a7c616642cb8f34a7c73cbc0b281a927c55c4eb3896d18b463eb2ac7d58f01515b2635086ad009a014429856b382d210ec2ad4e918b5616b474856b182124c4253ec5ab0b5a29f2b39c1b303b559c60b29752941b012c5064a818b5a16bc540565d836a076a259c5b10b5e00e42595649847a0a449985465846e56ba8bfc59b03b544d6023822d0eb142461a8837e9e7702249ed4d7d8456083a369c681260e1e420d8c1b103ad14562d58d770a2a360cb2485e717aa1afc2d68d7d28ca360228ad64922fe16ac2d886d317aa3cec6bb91351ef63d1c7b281f90562329c624837d0a293ceeb2485ab1aee44d435785b10d362f54369830d194e424479d56498b5a35f42d58d770bd63eaab03c5ad0b62547e11e821ea713547c027862d0c6a0e449c4951f8d5e)) (q (ReplayFast.packedGroup 6 0x3a475b850f1d76124c2c89390824f004406e808301ae3a9cb248eb11d72042476080e91d6e173c02e94451d5e16d42d585ad03862e1a008c08300223cecb65401181ae00440938ed300ba020c0848edd0b6216acab78ecb0b6a16b4b038ecd0b9e35c2093c48d02ed03a6247817680235d74008405380ba0f547c585cf1e710046025803901124c440419649021216c42d5956f00a6034c35780e90926033413c8875024e05dcb4a80fd00ba16b477b8efb1dfa3c04b0181e3077e084468c80110f4d05de2d685af2e65049e041808901a6124c066827901d2012c01c931101fa592408485b10b5655bc02b80591e123d5c78f8f491f063bd40c5812702461dd43b19716824f16c42d5956f2f0e3df2008c05d006e16ac2d681e30b6a00440bb8e84821310f4a6b40e9810602240258039262216c42d5956f01fa03a2080c3bf07fd03a6041964900ae01640698f471eaa078c24980cd04f202aec1e81368107038c7b2405d9f1a1e0402e808330123d340804083821216143c085ed02a200cc02e8f8d0106522c21b81cb01d24ea4055877f2d3a3eac821816f2b36156c7aa850d226a1b7c20f8f070a423e4a074cf8d0106513427285ed0f023d3409384b31e36575c3bc822301561db421b85211f2601240b1804d02a200cc01f8f9b08365c449ac8edb044a03a2093cf8d1e9a1e042f681510066017404181270ef23e6c7b28f07008a5a447c9841b26b208dc11a8fab29863dea093c7810bda0544019805d1f1a020ca2684e51f363d94783804501fe049cb4882d91f26106c0ea93590f065b1a0eac5ab0b62089411782071e8d02ae7c68083289a13942f687810eee575ca45943b08b202acad18ebd1e3612cc78341098f0217b40a8803300ba3e34041948b28761164a2684e502123d34c0493a908561bb40ea87990f3602ac75994651d6d07563c08f8d0106522c0848f4d27520174c0485ed02a20752376c42b02123e34041948b287616b496a84bb1d2110ae2d585ad0bfe10ac3c0805d208910ae08493611f5502ae9ca8777282202aa084c10900ba40943c0410980ba5a740808f8d0106522ca1d87810bda05440198459289a16b47cd842b1f5610a4748854924f651a4084938e885701742d685b1044a087c7a5410180ba1e0407280e31ec1017602e8f8d0106522ca1d8459289a13943c085ed1d7a03742158f930dda040478d442b9f1a020c02e8ebd0c4a522ca1d863308ee10ac22c85ad25aa5cdc23e95911db51bb63c08f8d0106017475e80dd086e522ca1d94d71f5617b40a880330856116420f86ed1db65c743b393952b5e44d411c8f552b363dea376cf8d010610dc02e94d71f563af42f6944d09ca1e0401f804b2c924ffc7aa8edf1e0d04a606e8101abae546c094405d9f1a020ca458ef32eaa3e34041944d09ca1e0402e87591db63c6caeb96910eea3e4c9cc971080bb1e040a8975501e63e347a6842b010651342728437291600fc35686af00960224b24931101fa046c0b1852100fa3d3c7c9822504960174b61841b083e3e7a02ec6ed1f1a3d343c0880d2eaa3e347a6842b0106522ca1d84590f0204047778ee30e563b0c3cf877327321fd43cb81d500ba12c440384811dd91e7e7c68083291616b4b88956b2bee3bb2395c5b10b5655bc7c68083291604047728f4d1dde5d54bcd842b086e1e0401f86ad0d5e012c04496492bbe4c447738eeb0236011c11381570a423bb420d95e482033e342158083289a13943c0803f0202012c044931101fa4b3a080d75501e616c42d5956f1f1a3d342158083289a139421b8781007e1e7c39588a71152040477b85b10b5655bc7c68083291603cc01f84370e565d547888f4d1e2e1abc34d83110c5a18cc2d681630a4201f424f824b047a3c3478a8f1f0902334a080c101259d22a63c081511f1a020ca2684e5086e3b447638ed71d963b1411885211da6012420d80ae914f3e34041944d09ca229c3c0479f8f0205447c68083289a139402680511f361e7c453c0ff259d1e7e7c68083291650ec22c87811e023b1420d879e8eb35d347c646ed83a61e022f6cf8d0106522c779442b9f1a020ca45878127525d54111cf8d0106522c2f8878084131d649ca8128827b03b4bad4129831a5bf2084d59b1e9d02be0c581012d85020e04186ad0d363e3445384352e5214143c080af031a066c7d38f1b1f0e5bbc7bd81090dda3eaa084c78101061ab434d8f8d114e10d4b948505031a3c6c0cd8f872dde072ca6b9042815f04a475e4083ad3a229c09485ad0b6202bc03980fb043e020a057c781115205642d585af1f1a229c21a83f108b21ab434d97290a0a04a42d685b10bda6024057821f044a3af47b281092d4a49ecaec96a711aa28344eb41098f0204a445385ab0b5e3e3421a83f111521a6c0578ebd0b5a4a9c79e85b1043e089403b82230bda60240ac84590d5a5ca4282803f02123e0c09e807f018602ac4678990815f17b409480839d7a3d2c3c08129301222a40ac85ab0b5e3e34453843507e21164356869b2e52141401f85ad0b6200c421596a524f657647a78759015e4e54055971d00fe020c46293110256042c10494b8918b012c76d45ed915204a42d585ad2c0e288402680512d92234446688c52c065b5428785ed150a3ada510d6071f1a229c21a97290b5616bc1f88129007e) (q (ReplayFast.packedGroup 6 0x179c4908e0d12491e7e4ed85f313c91e6e01d803f08ba140c299812726aa077c3c38963088a1e6c4ec991113711e6e4b4953703bd1e6632f99148f0f117401d8039007e1e644ac445d88ba1e1c4ac445d88ba16cc3cd879f104121d6022940e904311742d9878703be1c84034806d00de18242668747101b00e401f900b2486117c92b47f3859a0f023d3d277250e38ea3cdc79b12da1b343c0479b83be117435c86d90b6601b4037932927e24bfc9809369132e18243d3445d83be11744e6812713a2273c35b880d123911760ef879b0f0e1c84034803d007e01bc3f981270da2172c39f863d099a11744c5891513121adc406d47d100f5934444445d8df600e401e803f100e20344f2865f095640048c2923b1f4219fc22e82692f51203636c803b007e1adca5f888f1112209c9a386ef089214cc28384cf09b24f544db4807924a2484a5f865f095659623f9c79b0f0e077c4c389d90cbe190c255964f0cfd1e6e01e803f0bce5d9c4b2478783be1c843c387430f0e25b40ef879b007a4a0c3f98807007a4a0c3cf480783be201c323932712b5201e0ef8995264e19044ec47f38bce00f4941879f1d5a1fcc4dc89d929f217bc4ea47f38bce17cc2f587a7937e53e46bc479f938e17cc4e2479b807a01b403792830c1200ec851803920161e1c0ef879b13ca276435b86470e12271c4698889032231ca3cdc78712da38340ef47998a061e5e2c884728f0301ac01d803f00de1e023c3c06b007600e401f806f0d9a5a14281850908e613642ce855a8edb0c64b1341df83be1db44b747818a06583c2844349869211e23bac5a727391db63b6857111b91dce1c197948edb2374035803b007e01bc2bb855b0a051d9e98193dc8eb3073c98198ee8e571354b1846ed8c821c3a2f6c6b70c9a508a290c319128d12ce358850888af1a64351850888571b043208e8e87ff00ec01f83fe882341acc2790d887ff4544c0a906a869b00ec01c803d1f7e09ac8394349889a132a0efc1df12dd0b867de9065031a416a0efc1df05c20054009818685c301ac00c806f069a0d24170855d134a23a42bb839713424d442bc853913561044215898c86930d24035806f034215a42ac803b0072258429b9105213a40140c888b6869301ac00c806f0b0a15741ff83490a1a10344ad845712ce1b94b9e88dc88af14f4215c3fd24910ffe2bc88dc869b25a44af98f512be01b4037834d111e60ac1ff842b0c110ffe4af834d111e60ac035806f0b0a157429e842d0be649621a6c95f104e0d342f983ff085910be4bb812712f910b64b2842b824e25b21ffc585291d0d3635d8449069325842bb88dc83bf077c4af42e18ae223a20efc96f0726097417087070692077c38387e686931f9ca9142e192de19e41c9825d00d200e40098019007e01bc170834d06a2548c35787e70e7a1c541a4988905521264265847308ad0d26034806d05890b8612e896f0726077c39682e112d9077e33c806b00d201b40379351254a077c15642e18cf201a400b806d00de049c162860905520a94b6f85df043d081e35b965e83bf0054a9741d581020354ac798fc82ef0f6c93c416b807600fc2a48502824f1b2cc6c4109809e012c31c862f055903a621698c681a705ec16a97b48147024c31d4083800e0c8202cd543000e5bd202bc4f509fa1aca029c5f30cbe191c36c92e3113e5c2cabc876b05c1003602b80592da2015c06993c3001a016406980b10046020c02b805d07aa1ab42d585b10d36140407495e71502078403c8077040a5a7c44b80528107015c02c96d101a6571a02cc0590019016e1a4818280b301741ea86330c4a11c4a968f9b01b63b6a02bc0111e5d003675e80df024e05dc0ef80e9150200347ae8eff01be3d8c28780d51d9e004479280d300ae0594041405781be035476780111e4a034c02e83d50d5a1a6c2838ee91eb62a4c0c880a31e1e0f740d2847d280100360ea81271d7a035400880d3001a5924ae38ec8801b07540ef810902ee03a4540801100ae016c02c805d02d662547968f232b5a3ca41df850f08065c1c3f9800d2dcd05ae0ea81271d7a035400880d31df205ac76241d583be04240bb81270022081c0ea8f26840f581c08480e915025114b38805283ab4e0c79640e98d421ab4074853080a71ab402e83d50d36141c2d585ad00a655fcc56956103aa3ea2029c6af0d360c442d585ad1a8e352464d80531ef9077e0bb81271d7a037c06a80e10022034c02e83d50d5a1abc34d8f2b1dae3d847cb816b1ee6020c0b285071dde511418884eb1e820b9464d416b82d6020a0bbcebd01c205dc7d180e100223cac06f98e51ec107562da8d7082ef034c09393c30876049c75e80d50022034c76484930995049e75e8011024e05dc2cf8f2e82ef03840088f2b0b423e8a093cebd01c2004435086ad024e14c42b3817703a9049e75e812703be088c7d382071e0d088e02e83d5042318cc3128478840f161406f80d50022015c02d805d0b5616b4b688ec91e4a3ca40849649077e143cad684031bda39c43f583db1042151a0efcebd01c200440ead7271e55049e75e80d501c216b42d78a81082a126c76b40e9885e5a92041c1b303bd004602d80d300ba037406b808300223ae475381092c923b0475880e91d6e0efc2e781271d525d74755810503aa100c3c396a883ab) (ReplayFast.packedGroup 6 0x540b58ea31285004e10e80130946273c15d857111f1004e10e894700d201bc1368459098e004c0b580cd00d600ec03681e704f6403c172831f206509ee10e801513ca19344a386c30df201a4037826d08b2131c47c827b05060a141a693cd11124fea1a6c16b00d201b41618f5e84f700544f2864d00d201bc1368459098e0aec4a3937912f20e5491541e7802a279432689470d861be4337806900de09b422c84c70576004c0b580cd007a3cfc81188f927f62244444984b03ce0a144bc839523010876034806f04da116426382bb002605ac0668015002e00f403684a5043a09ec79f8f43204623f41a691810e4a45bc161828122e90d363218283050a20ac9e6885e84f709ec0b58069007601b416182b520f109ee4a3816b00d201b4172827b05860ad48d3427b80d601b4194421d8c86251c37c86c30e121294321866f088601a4037826d08b2131c15d801302d6033400b806d1122222440288350d0619fc2f3834d090a3b541fc93cd30fa09ec10e9028869b1294321816b002e01b413e8281279a086c7a8426d84da0aee1af896e84db0aec136816b056a24aa15dc57911f109b6036806b0652251c0b580690586005418c91af024f15b43a4401982d6005c00c806f0fc5005600a81270e0e05ac035806900da01bcbca860905860ca4136879b121224344908319056a17cc8d6426d802a01b403781270c1205ac03482c32f2a4a14136806b06523a94453426d807200f48bb8fe704da46e200ac34d024e01ac034806f085e001c0f080150f02157496e816b057600ec403881907fe24d448b8389056214ac0b897c2903301b4037860902d622c446488ad11a617cc1589128900f01b4037860902d60aec0e788b1119222b446988c10be60ac429e91da802b0d340358069085e07840b582bb06fa0054009892d12ea244445e81cf0562061c459460584365ff22dac389279230a2290c40d28bd10be1bf806d00d60ca4217834d024e05ac00b806f0b6a1c4c30487810aba086cbfe8521118a206472989b08b6b0d34035806903c205ac15d806d0652049c3838039007a00fc03788cf0c0a14849078807223a44347e8913104d616d43cd480780da01ac194816b05760d340378127119e1814290920f007200f446883ad100e3fbc135917c91a300ec01c803d007e41d47f091a522e2065c2da88c8919f01b40b58017043610bc093806f0ce21b9430485e0918b00ec01f850302d6148440c8935134e25243d98916916700ec01c90d290e71b1ca75442f86be0d344e988d7039e01ac03481e102d6251449382bb0562449a1ebc319226d0d36093834d06be01b4035806900de277c46483d7130e18244ec816b127600e415f891f10e60acc05389d50bde3f9a1ebc34d024e27640368069119205ac49d83d700765a14c6e89a7129a0afc48f8121056641ea1a6c3d7024e05ac0358069007601b4037842f11661824462892f2d0a637449a8929057e2424090834d20f523160b5893f0be600e480380a7121110be0b5806900da0b0c21782b505622482439c16b002e0064037856d0fc719c43728569081a515a217c3d7024e0d7c00c806d00de182421789e923be17ac4f0987d0ada15a4206442f8be6478a1ebc12706be05ac034806d00de1cf44a289dd13d20b0c30482b50be6477a1afc8c5024e1f8c36c88d1113e226c45187b524fa1d541c683d713b210bc1af89792f2a095c4908353293a5e64469442f87ae23143f189210eca233c4a843d7918a049c3f183d72f3e21cc217891f0eca233c4a648738fc65e7c1c686d911a2228c3aa889b24fa227c3da88c5024e21cc4a69795123e0d4cbcb88c891a30cbc3f148cf86fa5e521afc6d90fc625e44a888a906be234a462c3d713ca1f8c15a88c4919b064487248c587ae249436c83d713ca1f8c336979f0eca0cbc4ed8953113e001c41a803d007e61b42e4863d2f4522de003928e91530b24ac04807915a01ac034803b007224740f081cf276653823f1c16b12551f36363986a8b8f00f401f85c68f0f0484bfd438f871e1e1a1ebc7cd29a60f5a3e6c80707af1adc36c816b127e19b41eb92f327f51e1e12b87e287af24843e6816b007600f44548007136224fc4c4928313b21afc8f88979251e0b341a983d705620e343c348a98f9a05ac01e89b1127e26244a8825125060db494082b12c0227623e6c6c102d624ac1c686d92a56226c3a787cd116d208697192eb308d1e7e44f883531811e6e4928127123d1e1e18b93b088bb197c340442da392117c7f443c18cbe4c5a0efc0452e0905ae4b4806d00d60c9c0ef816b121e1adca3e88890e0e1c84034865f056e1d041628297235e25543f9852082d7243c4b6842d00da01ac0b582d9065207e401e831922f505ae0b59795128d05ae0b5894706fa25521aed2631c7505ae0b598ab12be077c1e082c707164fbc4b4416b91521e6c0ef8821000e1ad43c3879f0ca21174aa5870b11124a6c1ae816b11990d764b9835d12951e6e41080070d3e1e6c1c2825d002a004ca1296d3069d20860ef845d104222a44628962919b077c462cead12c122a63cd896c904300ec01f84d90a92141a3cfc79b0f0e11740ef872100da01bc48d88210e82182492e879f26523ab445485eb0be627844df94f9132d22a64ca85671371229e4a685f312a1208601e803f2ece)))) (q (q (ReplayFast.packedGroup 6 0x158a4d5c5390ccd222e2c6888b0e1d269e359850107aa01723acc4a70eb1269635d926693431ae43f488270b721bc44cdc1f5062e0c324cbd86327c91a1632184ab0d0916ee1ed93fd0b75265638d871d0d3e549a22dc65f04a60adc1c58357052e259cac1885f08b51a5e36482c90d2d1f961b882530fc9264e03c94aa9323091c12683108ca3194497c498d8c9a58bc9ee498b85921dd24c4d8a70a09261e18682cf04352616022800513071074a0649818b1a0634c17497d8a6e54da4bcc0e50de61bbc3f1948c92b71984253895a8c231854308946092ef0adc1588c649223628c4b7468f8d0e1a3c48847a98e1e1c3430586870ead02ae4b78727268a4cb4a82400b905e20cc9be8692801308a43d4876f0172002400580aa92eb05a427d96fe92e7090c186496f9142543a4b6c17518ed0cce34a833292d3355c2ba8b2292cf094c32f82b7183a5f3a3e7c4452cd24fea345c25706b6198c15a8641041a1f3c44898cf0d161e424b2c17512c7073c86c4961a5164e9a4afc6cd0a0d256e2c498770cfd220e159888292b31bf4c2d4955825e00a41014953816a02dc01194fc92a31954382863b04c66044017494d8c825504bab494b806200d415b826e929310d4263494786b60e2c97d889b24fa1d3c386868b21ad0bb601a803305d92516c57975892871a5419b480386fa5d8a176c8130f86609434a82ec8ccf1b8c1fe8667088e135440184828027004c9c4493f8026377a49ec013316924ee00997c4926b004cc3945278026149a25fc013097d24c6009973a925f004cba1492d80265212495c01329b9138600984e09253004c9e9492780264f42492c01326312486009937e88a7004c229491f80264c7a160c013058100be009802e80fb004c03e491d8e0a060a48dc14f2fb1245e35698b300b924563818c2292234fdc2b047a585561e92487c14d026d208e0a7850f0902208a486c38d1c1124262c292688f2b1c843ca405982d2016247ec361138523e635b8b3e89cf00d427341fb8c7e07ea2a0c6b90a8123a60d08d44850b1aa414246d58e0a5262317c62f0da9237635d94d089e31b1427848998c923a7a22ac6b91131048e0a48122885f03bc217410188320402035c45500d5137e1139716880f137c20348d7800e52a246ac00729290c36003830c8627001c189430f800e0c3a469c3632f2d234600394408d271bfc3494161800e05823d0c22f0f4121c637e887090831af442047b98d721ee2467d7292575232616498c8918b001cb0b48c18d72592a45ec6fd26d522ce322963e9163609cc0b48ad8d725e42453c6d92f19226636c978e8003053c000487b809e5b3a2ebc6430bad214e1839686824703fc0914819a28e0eac8f645c786e6171a406c6c92a79201e18c8a948fe7588c9dc960c8c53188c314849e8d3b1a6434e85308fcf0df42ec47e382b2055c37947d1a7ba4fac43d47b3abe2127a3cdc49d093218ea3c0c383070a0d04188c00706211dcec568b5f0a722d72392d2a3093a2262383c47908ee10d4337c0ef0995181600996c480af05a402b8058841300c410445c786da0dc450743e1877e10641f0452b82ce5152247c03101c21d6a109c1e303fa17ac1094485806203543a6442f891e032a216c4fb02d2623a1ffc0dd01ca40021afc705059a59d21a6c3fd2aed0ca603a80730c0d0c7e36e866107fa17bc2e8885309050b96063867b0722510a15dc03300623eea142c16909ea016213dc63f0dba14e4b20426d8cc220d440284a528dd087626384350a0507fe0ad80e70649079e25593dd268e20dcc58416b80261aac9bf934e818b009c01581868137026c8a783a92275026e1da98f880df053c0a6920680db053c09c406b84be031404d4069895612946cb403fa3c241c4804403d8fa24df499688950aca00ee306870e80731b04a0c81fe802f15b420640158ae21d22009c017002600543b94019b202218200bc7f3002700540b5801700da0aec00980190bce00e44f2898b0b8e276c2f4860513c500e600c85e702d601a403682c300260aec1368947002a0d7c035803d007e01bc01c892f1312260415a95ab0c82224441a986f094e261401d89872ece260c3f3856906521564614403b802600e44c485f3003100e600c85e70b8e00e449085f3123d00e600c85e70b8e05ac01c893f0be624ea01cc9470076198c3618039007e5cd42508472807700642f385c702d601a403682c3128e005401e89d9250a0e148b9401982d601a403682c30026251c00a835f00d600f400c803b131224843d9928513b20ca4941831903ce26c201dc01902d601a403682c30026251c00a835f00d600f415a803b131624943d989db25060ca44da831903cf1f9c8d7403bb24656aa00cc16b04da251c00a8943127e24c436186612cc22422009c01904da05ac0098931132e198c00a899b0c9a251c1af803d007e56ac15a8891106a1a0c34084ab0bce264c060898d2f3a5d9c4ca401982d601a401c803f00da00ec00c82c3085900661368013132e00ec255899300d201bc22c84c7057601b433e880d0032181a01dc26d0026265c0b58931056a01a40b5806d058609b4034806f08b2131c8eb4013857600ec0b58013127e12943308015128619344a3801700da079c44888350cfe179c30241e78c9a56a201dc16b002624fc2528661127a) (ReplayFast.packedGroup 6 0x3c8e21f93569ddb502c21f8f048f4b16743d24b459dda2d123bbcf390eee48b41d691d49ddb3bb47914f4387560ec49084f418a320aac9594f3f8b261e942b984c282930524828814d20c53cf62b985770a1a3bc479d84a516d53cee7788b429e73600c5c34c419882129cc5b4f2d875a0ed48fa4f2b887e1824ba880771e213bbea318eee9e5356d43f64f1f8c023c7a3bbd8030eed3c9e0a5815721793c962d693e29ddb038c7764f239dda039c06f8fd4869310ec28496f306913c7e15593730ab53c6615a8c609e2f10ec1a44f15a38248d433e922a9e2729dc5cdced7056a0adc5cd81e717412e1e2f985ef170d3c4621893de9c931a6c48b4b89971239245c34de39e2615e47b344b38d3e12ca2d7c62b1bc50b5e2d782d69e1f471ca8b855a9e1b0adc56f4f0ba24e19f48b44f098cfa5e147814485890a479c1d991a682070ad40814f058c0e17fc12398749e03448c89983af227d1dde778877718821f3456f4eeb808a3c02771c0e31dc53b9633c942e9d673acc7714b45968a3baa767c3b5075a4202764c1511dc91cbe83b83ab20e90ce6381872f06721aca5a2cb4522a642b48338ec922bd2d1633e8b449d67039c767424b84963b326bec2b7056a07525a2ceb3083645623bbcb4509562dfa0efc0e5085235f40ef87772bae4292781d11d0cfa44e2242c3b1076a46ca1e6c3cd081902f6242939901793c06024804721713bfe118823922253bde0228ef69dfb013c11e807c9df706e42984ef98c56096ca6c4ef78086405206ac0e101aa4122775d061222e44a41168eea9dbf3b7c6f8414982a605440a490aa9dab05bc11f8326810340847ed80811da935f6019842903be44d485b498983c635f2185c00706260c2c358816f0a122624ba7807c9deb3bd492b841f24893bd6214841b24993bbe48d987c9ddb3bb406e80e51fc53bb67e780e122453b7676e901b01aa3f3a76dcedb1dde3bb2778c4ab094e2cea777c0e101b63eca776cfd501aa407276dc0dd01ca035c7db4779a34e0eac8de47698582142408d8a2e824710ec83e90311fd242ec09187791d621da476d89929dd7448c89490a90852077a774d1ad0756470a773c0b920213b960ab814b20a507ae00383110d660b040f481eb054d3b8eab494cb205937c62f78df09dbf17ccc5c4edd81ba035c7da40a9a0fa42ec7f480a9010240c276dc4592e393b6621f855a8da7190435b86d29daf0adc15a8ba29dab3f6c83780a921690d261a484cc973b0adc15a8b9c9da70ad45cd4ec7a10a42fc7f78ec7206d10e615793cf07660ebc89d43098d46384418482c0878f1a9421c983f125e0f1c1f3945c9da3012c04981eb05813b160a88ec498c7097c64882a693bb31844ee8c629d9f036480e4ecd8c0e384403e4ecb81b2037c7d94ec9883e077a48dd467081a0f3c28441f3808a246a066c04b019a07cc1604ec7810202a2762c155029242ba761c14b02b24152760d0a31d624342485c2b7056a242a75dd16d076648a219ac4f306693ae607a84cc9d6f058c0a04eb58a120f1c4974eb3a0da077c8594eb18ab6157428684e50dbe54d4ad14eaf806e5142755c7330e8507060e0861c9d5324543a142f9800e0be435942379d523aac11b8229231d3aae7549189045a46b2754c22b047208d48c54ea7852208f410d490989a624223e4c28103361f2251cd54f14720d5c50742e1832606547dd42819f8e0b82004c28100113a9614d948696132c240e789f29d3f28a40908aee9d1f4a849e140a9b23602a2704d2552012117c9204ded836a1cea6c2d0310902473a466c8cd1fd120a629c882931dd28d67ac97a89467134c308973094635ebc5394a2f87c600ba516c2cd149a36144fa86a50aee28bc35289f51b0a28c4b9e85710aee1d245168a5514be296452b82f503ce5e0c5274801894e198422384831002611a518c389145110ce2ff843325aa5f5a517c57914a229545298a5f145e5c9452e4a2f8af22944338992914ad28b62bc8a5114be15dc2b88a5714aa296413d81e714b64a0c5274a2b94a2296452f8a5514ae297425386668fa328c45198a2b145a28bc3e88a349bbf05040e44d858716298a438c4d510e135c626a942b31dd26de4db8e3a973f0adc5cf4d4780261b523eac643106a1ff423087d50cfd05ae357816a866b001c19a4cd389b2152c2834c77821654c2633c1eb0405319634f86b10a0130a6319862d093d308e04880970551307621e84ca8c0b0fcc1f884e508b204a209fc0ef009605bc3024111822204fa59fc1cf286d2ce6003949e8f530dcca3988890f512ade3bd895c9533129492f4a958a6a4a64bab4a8b8cf65722542d14d211e062c87a41f183e2087a540c6250e2d29e60ba8b34850f0a1c59c4a2189462fe24ebc4ab13ad28365019867166127a632f98a893cb1134339849e93c720dc2c549e1809e090403e49dfa53214a24eecc8b094a319a4edc4ab09462a424eccab714f2129454549d7894a2fda4eac21f0559274e03495011b8901a60348d89094e36124e8d0e5220219f488540c7818e06b24e7c62b0c465f6a4e6c1752ef5271e51e80a717652716b7b96f9030d270e03d80770aa9122e14d848b0c75250e93e932102ea5dd42b0861f128526fe00382cd06fa46a24dcc86d295926de4508753252926d625595489363111432184ab1302)) (q (ReplayFast.packedGroup 6 0x1bd47df916883d7028c2b695cf2b6e028c2b6874917c6392478f872d0e6619dc3818e351e56573432994031d6a07ac24d879b0532179275ac1db1e265f0c7be85a09c6b028c2b68be31e3e38d20f5ce490d9a0aa415181ad25da18e412f825b009e49841bf975905823ad40f54e358ada1ccc0ed8f0a992346dc7f0912697c715e40514555887616742aa4b45a87e01623e8c73d0aa51ef6226865708ed1e9650389ff13fa5c944fd4779a196480c8cc9047001305340044777a89a18ca37bce350cfa3d5c78183a322411686b2d86f70ef1028e0518fc68a834a0c2a0934a890b3c8cb8f43c9859a63ca051c59301461ccc2be82ab0162008c9eb95f127863adc0e4430b9f160a061408ff5031a43c2140c18f1f19028e05185930af9028e051828109f63c5c23942818b26028c1858280878f427c0cb900686170aac9c880070e061d2432b847308ee10dc1f184510ab6018c497872d1fcd028e2c980a286130d641b9836f17c5028e051830906150cd627d85ab1ec65d9a185c1690556573c49f8ed930fa0a0427d87a5000e16843a48f1f1dda56dc24289d91dbe3d4a184c281000e028c0b48ed909f60c1c2e482f709ea1c0c39687d10d65028e2c980a284fb1ddc89340a381461cc439687330502570c3d287491e3e573c1558ac524c217643158f2b06165ee496082ff157a09f2051ce490e621cb439982812b86573c3d280070e923c7c38a837d14ea028cadb83348147573476c8f2b02c639243988733000e1c0c0e480a30a121ef47688c910611028e39981c90e621cb438183c909f2028c1e34335800e1c0c7bb8eef1c920cd478a8ee92cb50cd60038eed066a4bd2140c28109f63c5c2398b449ea32e1c8224f178b3a5aca5a2c7a5050213d427e8169025e043495784fb0e06164c39695cf1db23cb44aa97672b86405c4ec8abd1f3d1506b43862e89e7519c1f6945e8673065c7e54281850216842a086cd0e7a5e0c32b82ab1e3e3e14724837f1e2e4e44279843728ce0fb419c8b448a833d442d082810a660e143a4859d0a9e2b14239946707da517c2a04f518b420a047a8873d2f06195c1558f1f1f0a0dfc78b9391072a10dca3383ed168b5d4478542818b260a0248bc9fb094a27e23bbcfe5032e41ea140c2ab27863e1439987a505021d24366891705564f0c398872d0e661c0c1bf8715168a10dc27c855b06820cfc0b1863b0eee02541e480ca8eef0dfc39687490d9a245c38187330e620aac9e18715168a13e4169833f28ce3c7c3bb95cd0552515a5a2c9170966142426d857d168a1b3c1a8980d04c60b025a2c3432e8a18ea3bbc37f0e921b3448b82ab27863e1478f87310e5a1cccae787a509ca1c0c21b946709f2156cc3e834103da49bc0b1942f30064bd43bb8b448c6718943198470a01b0ea488f4f579eae4512802c2b713dd3b26be1867d1d9128be48f8a2f07a53f9e48b8f4c9fc7457490e819b1ffd3f860cd8fe49fb70cf41c14fd9a45648741d192029fab47a47e8c3a9236d0a0656282809ec31c0c08c8f61192d0f36c3e83cd28ce16ba79dc6410d6e599a0c9c19321b13c26497830e9c6b38d42ed8f0922512d4e7788f3b094a2d4a7e7c19713b13f1e2c985529f8305a4acc4fbf9eb2176a7dbc07b1f6d3ef616783109f7710fc3038fb780ee15627dad1c72a2e1562716d4631c5a61f27d9c3ad23e53c5e78b84729f533ffc0ea90468f934f0482e818d1f7d0b86320872a85032764767419d8f920a04170819d20ad3e8e1ac8373166d3e860e78b309f2f062c0c68fc0926324c47964f8f9f1e015a774cabd1dd13e4638185ad0dca4abc7c7c2f71e593e360cd8fc89f17450c7eb819521b13e1e4ff81e713f11a267be86889f0b05bcb57855a9f075a446144f7d93f212ac50146899402280c4fc8689141516862d095c29e0316840ed4485890a3c02767cecf226645241d1913e9ecf0c447b34f7793b25f0c33e86f49ee70eb49154f6f847a07c27b3d31507011f462618fab1f3650d46fd427d93b21f4413e91d49c5b5ff4206802d043537eec5c8e2d317212946fd4f6382d24b2cad080569ec30e540c04f5f81163d7608581869ea73d4c8b44f5baf061d227acc5ef140d02ceb9080b28a83281c50289ff0a8227ea7abd11f0cfa44fa562cf57158a066c0cc8fbe9eaf41ac86a8fd69ea748940cd90069c0317cc2f78e009e2b5f0c764867d1e2a596a764d169220e062c84f43cda8c60f320a4cec902910f261e4980294eb1c0c64b49d993b2276c2538a748deb1bd48368fd90322436a7a8c5930e912d1611b8b452f864f14806828315d10b5e21b82d69e9f10c42094f4d89f211ca796c16928393ba679685ff1dd1176e7968ee8879b1c0cbfe987d079a176a78ac67d0def0ed41d691ee8deb4f0484f401980321a0a343c6f50d0e1bda785cf151e9a3c2cb2d4f4d875a614a7a5c63f0d72582cb2b4f4985460aa4027863904b6097c1e94f438a3261f2742c679054d2eb615b8bac85af13cc16b83f087a700bc16083d29c6b3b3cb2d40af815e17cc2f786410d6e39c474296671c693c66c3b86829d9f3d0c8f783a723cd29de78c8a769d3b614c33e8f2c84fb48b413f919a84cf099c13e81d48e5f3b3c39740af8bde17cc74e404982a202ba023c6c30f21010e02480470086409a7a3cf0b22b93d1612197bb0579) (q (ReplayFast.packedGroup 6 0x4014091419d9e3e071421d855b02de0cd402194b701465a141c2819d13e6282c1b693ce824f049c50286471415071619a80430afa028c78f94031c69070ea4195ca8237038c7654049866a010c2be844d0cee028cb4293512b9a4fe402481692d6613ec78887b308e50126ae694b70a662e1c5c490a3221645b431f818b024d010e78f958d0146245c05195cf2b1a01241558579066a139402187370e7206d40e283970236518c2798e2d1e564a0c32a959f0bca18bc206954d08e9046eae795cd0442077a021c0492b1a573c19a80a326a257349fc80430cf250bc0d985d3157a3aec8f1404381464d440214049ab1a573c19a8703009213ec27e84f50c6616bc61384731f223e3c39b811b27b6009404489d51e1d046e024958d0146245a024c33501465a140248f0f2a460e0a057d00b214645b4094910a80930cd405786e50af23d3c39b87350d461a9470c95cf01465a14024942f0386030c08d8a2f04b60a949538ed51ecd012605786e50e6e010eae7822101465734ac689d1066a4fe42bc8f4f0556139422c93c308a63bd40218de30e5e06340948abd2145010eae6845313a2573c27281c90f92010c0b18327046e0122057c0a3066a5a1454295c3066a028c9a895cd27f215e47a7873b2e7a5634ae7968508b23c3c77a845313a202bc218814702c605bc0e48de304420ffc3978eeb046e0822218c0070c5a1c0c2ad843708f6378c21840afab9a573c9df80af0bb53ace31198be8f933b8c75941df8ba6114c3e48eb723c641f48c68151045a077a75bc67d1d752ebeaa7836f175d3a3e8eb919d240a433449890488ef3474c3bc80d9208d24c606c80088f93458490f83b323ad092e079824a8c07114c8d783b123750cd619a80a31262180c2c887c90ea23edcb6e94f7058a26423e4ce8f0c0615c43e44e8f9d1e24c419a830b2dba02da747c9310b2a3a3a498c931066a028cb758eb70f910a5614a92a29d6f180c2a785510b2a028c19a8eb71d8f41c41404eb793f20cd4051899108720934aaa8ecc887310e48f0460381460cd449894b70c050a06140916a8c0745ac9139109031e180a498c57105564f0c2bc89f9066a028c8b59227221249540c789d8923745ac913818f22111de63bc91d28ba7114c4e8818f0316423219ac5330ba605a448d83350aa615642b685710b2a518c21f843720e204d400383070b923b1a19ac91b1d6e153c2e984f509fa3e4496390710b2a15b449880a30a660cd4a258ec6866b246c75b854f0ba613d427e8f91258e41c42ca856d126214cc19a8ec78cce2e1c763433589fa13ec38185c9066a0af41218ef90e6e1552763d169220e06348034eb79e3e246a75acb8724b924c648d85711e3d246e2e9816901461c0c498944b123610fc2ff85592d3a1b946f6c4fd1f1d24c62e98169123610fc2ac969d09f613f427a843f1f22181c3818f8f1f221cdc2ff96810c56155248dc0a313f2264248bc1691db22642397cfe9201619f48004339a5b22e1c7cb833920bd180e5018f8714010126024872e8ba7028c4fc86030aa616542e98917289614cc2b8856d1261245e30185530b2a15c42e980a320e23ad2301c5d3014614cc3018ded0ada15c42a78eb70d9a512c48d945f20e2245a75bc0a30ba6180c8388ded0ae23ad637b87c89bdb3c7c2e946038b2a37b433c8f0e8ba727e430185530ada15c42ca85d29d3b53dc4c845d3814626447dd85d326a1180e05186030d9a512c74e89f9014615b42a7891b2ea2264274ec6030146512c4fc8e359e5626426f6c59517c60aac21b84571bda62025f1c5952b7527e621d85911387264c2ad47c9940227e44ff93f31415180e30185910b2a15c42b6858502861f2405185d28f93028c9a887c92b0e14cc48bc6f70ccf27ec48b8a0113fe199c503460393862a140518602968b3df492a46038a66180a542c3950705270e155868901464d44ae68991a4aa478433e925c926324c43e88a0113fa27e4a0d8a04926341c420889168ba7495448b98970ba51f263e491d31ee645723e4c9172f862a148b5904d22124284867828327351a2621d84cc8c07076c37a868881530e141c1982d11aa0b342d68602810302a476383b5010110463e484108fa343fc84b818b22b91da68b090990316440237bc7c922d51bd6850916b03164422301cf6b1322180a2aad855070513e683e818b21c9123684b8fff032243fa229d2b1225510c6af981c8867f39247a64127940a17cc50189ff040e282a051c12702d20cfc2aa833f2dba049c0b480a30e0615b43968ed913860b145a2433f824e3c5c051856d024e05a476c8be31e0213f438187330e5a0cd43a495cf1e3e156ca31833f24c2189402b8f2d05e63b3c74e86f6867f1c0c7c7956d1ea23c9214ccf83093e24c402b41eb867e098c1308768824f028c2b6855303d61cb4051856d17c61c0c0c182990912049c1558f3f27ae5e0c32b84790682392427c429983d6028c5f1872d0e6615b40938f1f05310d260488f832e910a662b695cf0d9a4ef4bc4931d0cee1c0c7248119030254bc2298c232e92127c10d865308623cacad24127824e028a0f5c0a30ada07ac3e8874883d707ac21d80a309261234244856d17c6076c39986770e0639243a482ab1e3e3cfc2ad86cd0cae058c0b7863b29060d2414c83ed1e550a66c3e93f91e72) (ReplayFast.packedGroup 6 0x471239ac0ef27211cbe0e78e908d571b9c3a346678e261d2232cc5730e8d18b638294e48c0b15dc3a346038aea4e8a0f7d53303de56920ead07d024a42ea048c2b7056a0ed40ea90348103024415b80808bb723541c145d38d561abc7c741eb83d60d422e4d237241a0ea48f045bf8da257ea2dec6cd02de194cb7083268ab34bf4982845c88f711ec87f454f856a0adc5d041938a9e064c835818f20b9064e2a781990325153e8449143031643c227cc6412e2913d63198f8f0c4e18dc23844f3889a18a4238447ba1c619f4883446baeaa2b12227ce4908da11ac05885090d52023a1e6c3cd22b910c613e811b0cfa3d1c1e6d097032e3ffa1e3cec90fa10eceafe8682873318fc3228bcc869345ac804818d22110cd62ff8990853310fcbeb85fe846f11ac4a441c5887e4b1a0bcc4f92255049e06d80e72061046e1e39168816710ecb9f40a38876270a048c11b1db900e6222803880b70cac0bc4049a21242840c890088087130c0e240178086005c085804901160244ace808b05565acc059404980b6005c0b480490ab25d9411b404989f61e5c024405b8086005c085805b0116565c15580918ae2060202dc043002e05a4acc89f90086005c085816900b615b4788952f0af219dc08587030c520d240c0405b8086005c085952f0086028c02d85ab0c5a1a84b4884310e7606fc2d585ad170e3ec202dc01709f627e402180a301221cd437287371e9e016c21f8399258e56e4bff8be30b42382456a89771b0a2cea02dc0910e6e1cd435280170086042c09382992b2a016a14cc0a30ae227e41e64127802e13f427d8043021605a4381812f060e172409385710302060cba4837d0cb1049e4fc81268123010c00b84f5053215c404888d503050a6600b89f902d2028c15595cf1db215f4b9e82bf1321024600b967f0085005e0218091002e5b749eb40178146010c19a8399012239241d982990dca005ca9843e598ce18ea00bc43f0e0600ac08c86d11e56005c21843b380865eb40484399837e15c49a895cc866b028c19a85910086024404593db13210cd604880432fba049e05183cc8123010c0518335024e024414c9351053210fcbae81bd08e60ecc42796db068a517c2df92ae8123010c093975d037a0cd405180910e6e0e642b6818328420cf442b43998e060e642a940918086049c0de80a3012215b40c197890a9d024602181272eba0cd4adf80a30e0606f4aee847307ca10dc04885530556573c2ad9685019205bc0c1978910ae08143c043e5886e4fe41f296dd119e50021d9c2990dca19c42d6870308e60ecc79584310ada519a1d9c4730caa16fcbf44237886e11ca093c47b066a010c0518703024e15b42c8931d2b7e11cc48383d5086e017411b82992ea256242de85d326a108de093856d08f6010c98e8907046e61f40518eb4846f049c2b6847b0086164419a847307aa10dc051818309e64fe4a25855902de08dc19e83931f6a0eca11bc533046e4f14227920c824f0cd402180a30e06154cae781271e5610fcae688970caa1b449a886710ba71b94ba48f60824f028c02183350aa611eca5d85d303064c742ed843b27f23d04a2f968509e6049c5c3900b22da065c85145db8cee1c0c24f991f26a21b941a2833e8ba715f423dc5712b1a028c02192cd0af206fc0d493510aa613947a795cd24ba17ec23d4431887e5d4219ac43100860cd42b88182866b028c02189f9086213cc19a818289e706a42ca94b6886310c42ca85710ada010c2999789263a241c279833d07265dfc562866689e710c42b885950ada028c9a8853309e5153e9a8975b027a5084039867904ba404a279d81d0ccd10c6ae795b7086111ee804916b219e428477a94cc8863010c21894b70146573c1558453067a0e4c161843888a7483491b844f875645aa218c0a3008615e40d489f903890f3678f89908767114c9e783b30c050e6619f834503050cd62bc81c482fb05f4169802e82ff022c1a0817e84971b0cb3341c5a2d6402492a8fcf2141010e19a80430ada15c42c881c502d20f3439b8431087e5a7414c855909e611cc2d7958704961c0c0b4843f0ab213f427a8f2d1ec62354941975107324b0c74244318e0610c427d84fd09ea4fe431987030d663cb416780a31d6a5ff4968899088631ddc02c43cd808615c40e283cd06690ffe27d98e0879b028c9a8829902d20f342ac8135086e536c75a43cda6a24fe475a4299887e3eec30382472e3d077e9a88ee4838b0714021856d0ae216442ca833501461bd47db829903be518c32b944b0c120f320e2c1c5008616542b8856d066a028c29985510a9e1bd4b428a0b13fe27ec35b9447140e40148f0824b01e63bf4bfe42998dea1e920e2c0a3066a010c2c88473086e15b42ca81c507fe1bdc14c43ff88e6195ca258477089e0fca14cc0430ae215b40ef4237941628044fe89fb0d824ed4269939e84135fd4509837114e1077e5058a0113fa10ac4fd41c588e6519c21b80a307c60fb427997510dee2af40e1d00b22da428c302910a8087010c2a9419d811e02c2091d12b075646ba024d6b309f611ca021c335008615f433b870300921cdc70c812302d25acc27d84fd1e220a64af8847282470aac021857d0cee1c0c0e2843b024639240e141239e3e071421d80430afa124ca5b855b02c6067416c80a30822)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41c40db85df0b8506de0db95371bf5068e0d190848ba718fcb1344fb89f645822e1d2572002458484c8197157916f614c84d90a36176c1c242998532010a295c6790579149e33c825d1ede0ab214cc601294a4dcc2ae41b7853206dc2538ddc89f748141d5922e88db19049a94403808610ec2ee95d3080615cc30087470876391a201c0430876177425083530ae611b4157853308062c92242cb8721a245b4295910a88db010c21d85750bb90066320801888171b342ae44038c821c3c4488893106a1d4c34185890cbe2e121d0c5ab0b5a2af4b224299895606da13fd3c904fe0a0c8154241a1263fe40c890f683ab233483e41c3881627920d1c1971fdd04a636f8139020a415a08bc7eb080502a619d83a081030414b544043890a010a02cc5df1579010e28e805900860204054862509fa045c48e8602822f010c02c81db0102045c2868b45069254b48b590cf24aa44248268b5308fa55ea08bc0a90102016431284fb09fa0752054c0810086076c02c8129034602a42a584d91322070c37a981d123a565c08b8073065259d430486e907021b4431641c3808601645a240a983b602a20d1c12901020164a2581a30a96136436687170a12188c1f88027005600b44c894f70bfe09040e14129825213642df805901020a644c880afa9ee02bc2ff4299825213642df8059008602044c88f2b0b0104a602c804303b60204054c9910a4e5dc2040c04303b6016404080a90d1201ccab6988c8153020421d81690aba13f427d804300b204a425e80a908da0a642e194f91d690a6614c89e1266914aeabd904e815313ec0544129810210ec0b4855d09f65744054c0f90a3637b2040c52b09b2016402181db015216fc094854d087602042de97dd303916f650285f31d8102a621d8eb90d12607407780a8825317fca7b95b5015f090499a408183b61bd426c85bf0a9a10ec04095d129f20cd2040c1db0dea13642df845909ca10ec09480af157a53e426587352aaa0202295c04300b210ec0ed855d0a4f05bcc46405980b2121602185ad0b5617fc1e3cb871f550166021852b078e1d1c02c852709b21b9c38181db0cce1d247c7813f0e2a10443e88f3d0e0612142df867129ee01cc0ce452780b213643a386e70e06010c0ed852b0cce3e3c2de850880b31d1c1e3843f00865dc403b806300b2181a218c1a116bd016633887030dce0164a5281db0cce1d2438a8431033a1044bc497490a4d10c65008a0313fa598c2e943c78e8e1b9c381843109b2010c0ed852b0cce24547c7813f09660f1c2dec3d50b7a174e2b989fa8b7b280c3a48661094e057450285bd0e661682218c7470ae6010c29587470e061b9c02c94a503b63d0c2e9843127ae0f1a2e9ca0313f63d6425392528a57174c29584d90e8e199c38186e71f1e15ccada84c30b7e53da2e9c0430a5613640ed85330e8e199c3a487030dce245409f8f8f0966174c1ea862729f2281c7ac86db22d2477c46083b5140a16f490546278942130c4fd93f90cc20574502417d82fa015a2e9c5092ab61042295c6592745149e270813e82fb1a7c2e9417b82f605f2288c64511050bb636482ec88b7190c22d44f5821a14aa25cc64131a1089e1139592892b0e3425c417f86b6398a08bc11702fd05460a88ec2889f1674b5d42858d460a12200c69508010836331820c886f1b2c28840298052149a203d3e7098d084e116821280a71af402942f18cba3a8a0e1c6e9127506de71984a51bfd04fe316818281070df40c14043808655c40218083027e03acae3413f8086020c21b82f109ea1cd426c80ef0d1216fc09f94f9080e12542a5816f0642001c284844f303a2af476081b7038513d672484d909e9020e0218ba50106010c21b82f189b2392427a854b00860c84178899128723ebcb3a4083808610dc26c86272ab6020c2844627808610dc26c8e4909ea607405444f58cce1d1c48a82f1064110deaa98042815340248f08d7d2099010e02195b1086d010e02180a909ea13f43138faf1f5a180a313c7490e0213ec27e854b0d563e3c2d68f05287d13d6054804302d21e5c3a480a909ea010c312c1690f2d13d602181692ee202a4355943f09e9181634d8a8089eb1c0402c40a9815215d426140a989ea010c05484fb0e924d0c10884fd1e6e180e28d8f8e89eb010c21d974a81f3189c31b8478815310ec380974b09fa13ecb4282110d563e3a021c4370c0a03e402184f50a965d1c2ba80a889eb10dc30280f909b216fc27a93c300e63a7227ad343086f1814c464335957a3b02094d12b1fd241f409490e4834b276484b8eb1219503e62ba86030c0a010c0548473311a10dcb8440a9a4aa01244ec409181f2132a021c043034a18140dd930880870244302804301525a14bd640a98aea010c04580910a965744054959d09fa02d40eac51b09e902a6048854b00865744048854b09b2181428d80a8808715d40d4860503aa024436687170c4a512cb4287010986010c7c786e90669010e048860503aa5a1402141d58122153426c86050a3606a40ea92b91376176a0eac1a9259a1394c0e808103a9068e426899081230244a5293d681233f04302850d0f4a11f404881a30eed1e9630293a3012205b43cbd771132102467e08605303a45ac804809123c11dde80490a1209a433c4b086de824706fc04dc09b0246) (ReplayFast.packedGroup 6 0x4ae4be383291be2046a293c679072a61fcc2081bd0a4e4bb250fca050dfa39a470f8c79143e302a55ccbf71c5e333c322864a943f111c2d497aa8edb398473f8e7d0dba17bc3b649fd83423514023871104da20cca1e83211aba0224c30862f098627f47358e1f1bd21294901462f9c221b942d687030cae18bcc4449fd9ad625d626a8d3717962a646944833808e1c4413683952e5a627415e832130c246aa349cd452d0a34a2136c0470af2354c13686931b8a34646cb865d0bde21f4974886310651a4e13689751ad235ac0ba84d51a6e111c34949759cfe39f455c865d0bde4ba4431931718251a4e2b2939710f909b66a980470af2011c37286710342357426a86931b8a368c6cb866113fa20bc41a826d1b1225d4419d31717bd18be36685ad0c5e114410c891f25962752349c1751a6e111c2b2882f10664df46b586610d262f2a3b6ce7f1c4e304c67886610c8a0adc35e876c93fb4eac6cb49758bce17cc4fe47898f1225d2500c17506670cccc05497582ea5dcc3854711808e1c444ba479789aa28049d547119ada1c4402385790c821adc50f8aba8e23011c388839519fd1e3e32a87968e231e3c6b6470b8e1622249a381750ac6158430f86950e212aee385889110aa2aea3c7c0471b8e1e3c35b86410e1622249a38d5d1aa663bc2bc8d369577354c69b887d1ad12816331865d1911011e0238a5894034cb47494047808e35ba01fc2b7007d27fec8688692615241622392e531dd21ae26d94ae8f2f0fb436897b68177036c05d4047808e354a325c3190d7a5f02023c0471ad506162268d46808f23a402385b70cbe34a4c8a8d5c814717cc32540479aa61b840238e97183e193c1bd8e7f09aa51cc48240478146011c1668a1f030a5ed40b889fe830b197c50f8d6d0dc21d5c500404799fa35ac3cb8d6d0cbe1c8c97580468147028c0c281a11b451ec6430886b24fa1ec43aa88d284db190c13640a3830a028c6e48daf0dc2371432f872311364c842db8a04830b35bc1ac818492db05d44b641859aba354c82581849573398473e887d1c4d2aae0ba8ae28d371a8434d40a3814635ba551c5ef0da5022604480171ad525d67358e971cfe307c35b8b6d11124d1cc7785791c611e3e6e28e7f02ea39ac74b8dc51cfe13542b0932d0f1e307a49fc0d3025d18a642c9226814735b456a8d5c811329642a980890556570c05187472d0a02dc1a440a38aa6022436682ab2b861d1cb4280a32b2e15ec0de8717303a18a439fc1691e2102260448abb15462ae47568aaa8113287cae182ab0e7e573c2bd8b3b06921bd4b59897502d224fc05b9721011213ca59dc17116762d1473689ff1d2d2d1636c86b72a4249c4444883f24c6588c73f4b3b9cde3a6c741952109aa58b256acead1aa52a168ae90ff031a3ffa2f8c5f11e5d2a068469147031643ca503c02525ae0aa2502cdaf1b124f746dc4047808e1d5c6784a038716544c9a24a0199023784609496d980a25b24ffc6e10cbe5dec39189f31d0127f69fc8dc29033206490a484f909e489a05ec4810179274635889d093f74b5c05f49f99faa484a004d1c5218e41048fb80092329088e7f5907f0322439a07cc22312ea03e40be49f38c8255024f2c53d1c1d27860a88ec520d1275e37694ef16c52756160933a93a324b41a849a7b1d24cea34dc69b0d5e1ab44d349c38a72383a4ddc53919cd262e29e853919b502be77880ae8313235c0c48f08851b12741464849909217f48a583b5237d10be21780272e1d189e313913d201a44b24b0c2c1295e00ba4a4c5f311a124ee26a91a292432fac4eb8c1e87eb0fdc1fa807b2dc9247629c8a92920f03d44839768922f14e450d4907a906119a466d25b219e143c92548b189aa111cb374897ad0e319cbc048838d4614022e1c9d90b8501662f3805890b345ac0cd9008909f45ac0cc90a0909b1b8452a47eb8c821914512479f8f3e14a23f2c07531c50dde5f0837719691f26672853519dd1ece918922b0b0e4532378c6d925e21bc23d2c6b90de11e5e3708d528eef06fcb964735a162455c28791628d93379c22d8c088d131bfc4c546678a7a1e9a32cd8ad0a723912184c6410cbe1f92037cf2700de42c2104c309041118de91091430b0e4872262c0790989189e31383a507464472313d12f075e4482312c587240d180e2d3863f10b1177e798818d1d7d176e84790f503223fda2e1c9db14fd16f61c69265065d100e4588403226d14ae36c838b059262ec93545179b8a0e2c74c440391623eccc2940df8806449c06f8fd68807038c06e8fe4878f017421284191f290e8618c8c988673134c9c0403b87be0e2c055877b1136157c3a7803a866b4c8c992870c8533498c94441c5a8e620da0dbc9430716226c05541a5aa724022057cb4709462d5a021c043015e16b4b3e81c5034a15dc2d585ad078d06962d585ad0e8e591479a8df1039e0e82057c0430b7a1c040d282990a9613642a686cd2cfa06dcb42944b20e202bc28e851b0aea53e47c7813f06720cd20dbc659034b16f438084030086145c28e851b036e15dc14c854b0a9a1b346f68509258a04fcb3e852b20e210440d2452b8e020f8c32b96850a561ccc32d95dd08ee21ec2288921125e0dfa0dbc5190a3616f43808403008614cc14c854b0d9a37b4b3e874728961c5cb4297410c46)) (q (ReplayFast.packedGroup 6 0x1ebc2cd97b50d621a941c886cf01a6145438a87130e0a603448f816b0cea11dcaf881c90b2614bcaf9850500ee330472d44778e2a165c23b47af86720e4414983210b361ebc9a648bd92ee2fb2456c2b118192236190809a910f2e8c6428c350f9a320a3cbc54f18f51e4e76b8c848c975aac56245bd86d60dbc5dc88ad17990ef619788a30eaa0e342de83bb110e0ad418c8bb886f3104419e93c486730af419092df2fe509d60538df884e74e34bfd42338632327a050c0890ade02820e6c385057a4b7c8dd419f871a30fa050c0890ae202820a9d385082902860508d830142356413a80a1320a34f208dc1210671028613a800b06f2046c32580a1059a5ed4bf683531c4a39dc0b8844729661bb2050c2cd2f6a05c4bf68353014263bc99688932fda0d4c3769545185502864ce899f17f638f432784d5056e55144488889112622543da8835268e1e4c3aa967b2346187c30a88b304e64c5c3418233014210a493981cd033e054c1de464b801612a41f882cd2f6a05c4bf6835317e65514639888886f309d43a0811b111a0de43258c7f18220ac4128864f10ba224445e82bd1ed1192e1bc825784ae63ba1bccbfb10ba31bc5fd82510562001c44887b5106a533c32581f51c7a5c8cbce85e72e3638e2170d6370ebd046e13a88d31ab6046c66c8d0906e60b8208dc7971c7a0de408d48d384ea223625483f11a6509d66b18d651a6a38ec44d874f04ea217460442759a6a0dcc71d889b0e9e1bb413a4887871a4d7a433c64f0e550ce629b83388f5f02d405b95f1004601c46ef476d8cea0aa213acc191d163a3471586dd0d6e193c13a4669814e4022005c0890ade002a301c2532c3a1ebc9a3929b111916a61bf930c883f6074b3f8348801702242b8800a84b316a49da400b8016346c301800b04b2107c6ce8db71b5613446e093ab105a204c41388dd07aa14dc36e92752cae179ca058dcc883f002c3018669083e364c6cf83d987b24ed220fc4d50db2197c987889b26424eac32f930f11364c8444e8827103a204c26a8d910d7614dcbf08ddb24ea219c46e9731270e107c1df85ef02e61002334c00b04b2180c3b68dad1b2a195c9ec889d1026209c6d085372a6e19a46dd476d84b2002c3018d951a22197c9ec889f0ed6342c2218da1300a1db46dd46038016180c6cc8dd11b6619ac370872311364c84c778dbc8c0709640058d0d1a26111c33088870c0636dc26a88d317ca4c5ca29886091a7179c2f993f91b99180e330800b0db21c8c44f883511a6180c1e08bda8c07179c2f993f91b61079632286b90be6079430148d3888e1984bd94887888e19844438d8f1b6e1294c77882f106a1f540fd8dcc910f111c33086d90e46227cbd98835088e19846c384a503f61f546d8400b811215c400548338be63d2a2d4d32d114238ea23fc66b08fd0f7e4be8cf28017002c6c083590b5219ac1ef8d608b5338ac7118bf9071625b2005c5a91a7e19846b28175088e2f540058aab1ab5206e67787cd1ce91ec667c8c1b0f9a3a223bdccd917f61f3471c46c9903660822d4c2590cbe1dec2d486c908ff05d4223847e8d93197c60486c906b20e2c12982b70c8a259c32b87b10f5358cc341809d0882637a2d4cbf31c3a094c2d4477b8ef64f6444f889b11461ed4990927d0eaa2aac1c588d317911dee370865f139a197c5fa836304a60a5c1c595850f5e4bec93f88d28eeb0dfcb75476d894a1f52388c359156d1a2e0608e5e8cd31b2cb1c464b97f65cbc6ee43df82ea111c1ef461b91a62fa22e8c86126424f522d4c6d92ca5096612c85278ade0222264c38d187112a637084d50f5111fe1ac83df8ef6590c501433382ea00f61ef838b007a221c96d833287f71354370861a87e30dcc19a426d9c764baca904259811215c4136425786e60fc2114c5a90df2190435b85ef0db61e443698891111e215441a88273066174433f98210dde08a41fd84a908fe056c3ad88470f5a095c12c820e87e34cb4449952087b31324b11426d84da356c6ac83d91cca36cc711836706690f6632083d91b5a4c9c6c943d986ce34cc19a8d5084db09b46c183d907e236746e886410e5637021f8c3d91a7e0fc474686b70f110fc6320872b1ac909b613683f11b36373cb11889b264263bc6df43f186b21dec4ae8d6284db0fc413686410cbe640c987426d9b3236f41b9826c87e30e2c1b386e129aa0fc4715866b128d0fc64f992fc85b7209c35e863f0be60b6c3ba42758cd659b2136c6e10cd61d5a08dc6410dda1cac4448d3f24c65d5a044c01314b1011e1c4868a805b25542814013808e15e40d080470e2209b41ca8089002653b49a8811b0cf2097499995230d4606f497682ad0c024a9c11e92b9043e0b14016807506524bd413a8e511c9e337c60096511c9909d6b4283f112bd046e0d0989d02365a1471f8e511c9e5df466f86dd140a192a08dc11b1cd639fc6458e311d2a307c6fe86fd0cd263bc2d4825104ea20ba08dc4c3057a627450294a10eda3db47b491d7143e277449086dd04a2241455c40138342011c388826d13fa20cca1e8013180238fc7288e131c9e5df466f82b70dba198432540139ad6354c023871104da20cca1e86cd13fa034c293876d00261c54c4483950212097433c870312ea05ac48f9515037a06a497682ad10b6196c30092a7058a) (q (ReplayFast.packedGroup 6 0x36040908d5b0242073c2db8d651a5e12ac3b345b78242073c2c2861b0b6e353a19bd2ef0af5048609081cf066e19446758ce70cbe09d4665860d186664241b78bb48c1b4bbc1578185197a190c3064651866e328cbab88a10ea6073ca3c41858cae061219bc21d1aae048410e890d066e30f432f81cf1aa2349413a8643095634cc97782af0d3d185615b86450d3d1836255869e866f195c10e8121039e24346a88275187a0614699421d843a1b840e78d6109aa51cc14cc83728f108763709757113a209cc8741218242356c090821d19d636cc732836b036d0876090865f043a32bc67383591286226c394421d824208746884275894e163441c883726420a6210ec36b0cbe04841648d5102ea280a0f2c9932ea504860e7833703ca04846848cb9198e33e41ac84ab12864d02090c33703ca073c13a83371b020cdc0f2836b024208720f2c3372a76073cb4281e5197233943e48d2719f107960e781e50ca10cdea9d8615066e183230ac1cf2d0a1a5430d837f0c2a2f643a88da70f9a3692363d871321d09d66e88d8f04ea12ac9b8469f9e32163234ac1cf0dc21a546588cad09aa14d434bd47313c51a560e787110716525c66e460d839e1a543888cb50c1a32a234accf50c1a32fa328c61b1b5507961b581cf0592186c72581e5180d186e40685352a1518561b587110716186c29486971136303c5ff41218956190c0e7858d107a20e43fe88351286048460d84630c2a194210ecd8f17de08746fc4337839e0cdc3068d1b0c371b84388838b1832311c393460d936a5d5a19bc6e10c1a2fb46c683371be91836bab889f1136228c3da927d0eaa342c388838b0c3517462e88dd70956388a2e8c4a72a4916f600b92508acb129cc584527894e2a52285c535138511de2f79847260e12e21efc4a710510f3e1a68d06840f112410388790c1a636a1bcc5e707f261f468c437582e21d7a159c2b30031054e7a7815286731b6435b8820866f0dd412982c902ea1f2c19b4275a4c64d1c6fb8d8e84e754e449f86f4843b0b240f2c25302ea0cdc3e99692824309d460d411bad5a012207dd1b712624642059c00b014202ec29383532896046cb4292e10c4618ac09080b303ca03ec10e8e3b113a226c3e1932104e637bc6758e7327aa0c6434a8872843b38dc66a81f906324834b3c918681f703ec223991113fe37ac3e68cbc81f70ce432f86fb0dc21354bab9915113e22746ec8cbb0ed60b6a059c37901663a1c67a83190eca07e444383912f720c848be40b3879e0adcc7b83df014e12947f4900111a603ec059821c87bf32fc3e68df2879f38a466687cd1c550de65db8bcd18320c64363992c82430bbc1bc83cf08ee13540908d8115321f3466343cf8ef638f21bccbfb18222f346158bef09aa17440fd42ef8f623a32139c66b322a34b20f2c1e5178e19acc8a8bc083cb2fe45f9879917cd04867028a991d41046e05080bb2896002c1a98527023609cc17781e504b20484711833999961f34710412189a61b84a39880f10be5fec0908cd519a217cc1e041e585de512c36c8339088e19acc92889f11361dac41a932106f2338467181e519b50de62af84d5297a028c72043399c2e332470a831910810bbea258bcd05de0ce4223866b2f663034b158bb486732fe44be8bf285df1ae45f88bb30cd60c6437885f3180509cea2582731a860bbc1bc833907be339a19cc379056e048485088d323c10bbe6a18e29199a38740fc86b906320484bf0964705dd09ce5db8bf517fe0ce4604411b8142149c05d944b1aca046c1e7827308ef206c73b427388ee63bc4168813104e09cc3c38d050dba14dcb2b44779cbe33943e68e5682372fec22395571822301c08d8bbc879f336471287c71c350de667a8e6506731b6429b96f124d507761e784148177022400580a1017607742cd82bb86420aec19082bd037e100a15dc391284a1a7cbb197ad05762b120eed84103ba072c2ec928d070e0ce42de985683bb07740c9893f06150776bc181930b2e142c09a82632ace577205dc0890b3611dc005852701760e443c988dd03ba5d543cb41dd80160284044852708ee02ec3c988dd07220774b7782bb91a6100a0eec27d06f218049b287af07560aec3d781710db2541c4588233029207742c98597037a3b6c1e68ef7306a197c391889f113620d499083c1047210a493984472ff2159426784d52676350246ec39101a62374af881c90a5e050430097c291bb104446985148f27002c29384770f2602ea458cbc9178622c45e3479387220c841fdc2af080502ee00582bd07f602ec19e87930f2f4f5caaf84028f27002c19e82bd04fa5bbc20140bb87f6028404482bd0e2a1454af898f708b2164c2cb88dd21c6474c8e691d9205e120420e80ba87f724140b889470f260e341588c1917f20fec60647938f261e5c4588c6a928f2e742a788b11dad2416050808906a62414af8871506420ef4abe85930b2e43a49019207206a109c49f845911ba02ec24091fc927f02d4c7880b6877b1b641de49058db20c849a683bd876a0c641de8c2c8f1f0094011878f02652376a33847108a24afc03a80b091a70af4300893e8a2b449c871818d1fc911de044859b0112002c0508477067a0c8428a97550805145614983210a2a1ebe8419137032e3fb228ad2b90c02100a23bc0c10672) (ReplayFast.packedGroup 6 0x26c0df8348824344ec875818d1fdd03de0e68123039a036407b862f016618341a9857702f21c1c149809b07220ef207bc37f0c19036605985770d8e03640d781b90a5e064a06cc385016615ac2ba80d9039a143409095b301ee5b049b781b304f207842ee833f02ca4234861903d243e43cc36f80db0b1904860e6884f01b2234c05985770241068e3839755034504860598575039a0e0409041a3834644ea06cc0b30ad610e4b6080b30aea4dbc0d981af036a02441c281cd067e43cc861903d23da46ec90a80d9020a0a0c487858da5163ee2090c1210b1a47b221cc1cd016615dc36384388e0f4f1c89d46c781660d4c0e685750b1a4832306c1cd087113f6380954309fa1814306469fa19e467c90691e11262413234ac41d084648e2317c93f2d0a186a074c53101d21402316c8e905260e84246866b2bfd138603184e08c3704d409980712e05183628d8f2c8bb747a487481951fd917461da91b085c30a4c36c82e08b1b08cc14983a1066a5f2214cc2232baa31220ccc29903322e3a271c4d90a61036606c80e720710d2e38294de82a305441a544c986d632ca0f8d7b504ba0a8c3b681f0898b427c92c84eb247d123618c8c9a85c308cc14982e1074111be8e0903f23e64314498919287d345340c68ff687a3440c094d003031a458a019c033008a42c2019d06b22c642c4019976b0efa04a20c5c5872136062c88143cf8cae5eb21e6c08b01625eb4bc194a486973b144f0814f20a10d068778ff30322421a19fc5c717750a6682c818f20c5073605981cd0ad61d1a111c38b099107a615180f12e02520c503412186d6048207dd03b01f643020e6c57701650526213832481f3439c83f818b225902ee1ac8bae816702cc05d82ba817b0c8486e913b046605d464a40bb816615e40e780f9017a02ec190913b193a08cc23783a081f302cc15d8299016607a405e80bb0af206a40d981af036a161463487e126a20d4cae181cb04460524a9182bd044247744c59685039a03e47474223844626ec4c589432d0a20e407c858c844744141119208853302cc2c28c69017a02ec2bc81a9036a54740a4835921e647b4111c175046507a611180a103d202ec05e81cf016615e41c0839526a20c8489d8c9d04660e843ac98ef28520f3a111c1e9014202f40f580bb19ee33b405081cf016615e466b98ef268e0a620f5c1cf29c507a61c280a1017602f40598579035206d4a8e8121029243cc0ba8c9e817b07ac05d80b30af202f41b78bb9176a2ec43ac8bb6829332d46578cab0eb232c205ec0b30af207ac0e78585017602f426180f922ba06a411180bb03d602cc2bc8585017a130c07c81cf22ba570c927898b0d9a31a490187330e5a1c0c9158f9b075212548e99071091903e62c28c4129cd02f611181eb039e161405d80f926de0d2c05e85ad0b5634042ff8f32817b088c38981eb039e06e42c2936f037a3bdc32b80b30e661cc439685790e065d2464b811906860d04316863b09c60f4419084030cb621ec4698f29057a1ebc0178149067e0f3423982790c5e0ab40f483e928ce4b1c8aa8eff203e3f5c05e915686971614bc1898b0c1903e611180b30e6607ac05d84c501f21abc31a909081f3088c0598703017607ac3988733098a1c4c32b872d0af2073c2c2834b0642100c32d841101f214bca0e980300f21c1c95f873519390d2e11180b30e0602ec0f587310e661314389872d092a16143f08c690696176c7ba83a9323a587a1a5c5852b8631a432b865b0696262c918920707524762262c5852f06262c2a9922088df1d64651434b8ba211bc2814223a6ee07ae05980130e7a028205dc321016615c405d8807002502ee0598571002615e405d95c318d206a40d981af036a07ac1119351069603c40f08079082609dc18c9209206e47fc902946d090227921a5d6ad18d20c64171d08521d606447f74223ad5a31a438187310632088c1c28f7501e2078413b82e3255a18ca171c0f10cae1c0c0ce4223ad5a1f84634836b0d2a0b8c32b85d104450b8e1b584c523d242241a581ed05c507ae0598571036a31a4ae180bb06d607ac34c86a30e5a5a141c2850502ca078407b869e83d7186c05980bb0ae206a40d781b50ca2570c38183850d9a1a6c24a934903d60dfa361d61f1eea0ea42ed461b816615c40da8c6906d6186cb9e95b30d3f48548f683a923751a5618c8f708c3702cc05d85711eb517460479700898b0dac1c0831923d112560b2941c87cb58d4123865507c902ee05980bb057715c400940bb857602ec0e78585098617448ae8c690632480a15dc1cf0c3508761c48c61188907362629752817715e4059c0bb194e02ec05980a1039e16141b5821d1cce39e436187891b6e1d141c281cd228e06a4c20421d816602840e7821d016602ec6c1421da98a61a444940bb816602ec15d821d19490aee05d8c9c843b0dcc254894d19e904861ac8373196d02ee059838506d602840e78121043a53143618889268e02ec6a88bc7107e12540b89841187902eea3d80ba843b02cc6ac80b3043a0282090c36b02425314444926325361d2c68984a91a2104866b18d590e22347205dc94d1ac102ce090800b017602cc9488995034e0aea328c0612b81186e36e86c68c1b154c8a045b786b206da1dcc6d906320b241c592a9077104860908ca70242)))) (q (q (ReplayFast.packedGroup 6 0x3c7c7857d02f2241c9ae985882f315f40cc935d064e0abc0bc84fd07a10666244847926ea0c9a0a0c411120e616404780b129764d2c03a806105561f942be847113aa340c0f7849e810701bc04c800701060df438a81f10e8d02beaed97cc81071d24037c2e101060264003806f015e14b429286b305ee1bd2091c34b094e5422057c0af00dd03660388140815f020cb4486f480df026406c98dd015e048c2bb850d022603640418099000e0e0c37a82cd09e60bf4183910922d6433c826806f241a461c92d85230102035c01a82311306492a091c0d9010602bc0e4809902460e54c6e8382824706642a9829b024602ba0ccc29b015e036404180992d0a0e0c16686f509e6048a07bc53109c25bd206cc083015e026400380d901ee1bd417b92c5069202d405b8953004e01d426c81cc81ef07241c182cd22d61bd41a4989920e2087a06cc0af053602dcbb480d8815f02bc04c98dd01ed02be0cc808301320cec2b986e706925da421c80af0ed110e617b94ff12a50cee04c80f706fa0d4c14d80b72ed20aac99781791e1a2e020bccb3116ee2d0c3018ade81ef06640418099000e0e0c166817901ee15cc37392c529fe5bd403c84310692574499740f781ee0b86af8829a81ef03dca5d829b033202641c182cd0106545415e817905fa10e40cc809907060b34041951502f2001c19d87370e723e3c31d89070caa4cbc17040f782f2187404c82fd0332020c1c182cd2a2a0a6c05a9071016e009403980f68537020c1a441798332020c1c18099059a545415e8179036f040cc1c4199836e0264c6e857f013206dc041944b0536160437a834908fa0bdc0cc429b8c6a1bd20dcc52d0a4a23520dbc09907060b340418353000e1bd41a4857f0a1a4b14291829b0dea18741a4850b12a64cbc27281b88107020c0df84528107026404184f8815f02bc0db44f99fb6114e04c84f905fa114a264d5cf2b6e132227cc4f9303a5d549eb9555013513e60df94a68247004c2bd8123265d11de35b847689e70264003842d09f24b1439f84f30af50a6eaf8858102460a6c997842d0e7e13ca31ac9530691087e1a4869f016e02d4bb4895300e603640129675043d142ebb4834881b3036400944f9a58a5aca1fdc00f2de90f360c68fde8697142c4f2432787f614520ccc50d0c3a57c4b3a819883d705bcae7832683734424925925b219e1074bbb40d985564cba04cc0990c6a1abc1a581eb03720f341a8873301b10f3602e83d52f5a5f7431940d981b202620dcc09900da0c842c68f8081b301b40ed84f881330d2c0368099079a06e40ed832101b2119e49f97830c3506e61e6834b03d61c1433e84670c5e1c4c38a87310e5a023c0dc44678cfa01b41e681eb03b602641a5870508ce1c54398808f0162557c2c6957c8cfb0f341a587470c5e119a06cc58d01b1119e03681db01320c842c68706881701b42c643cd8e920f320dcc1b901610f3603683210b1a483204cc34b08ce0f3c03681db03d60264930871d2d325f74baa83cd0cfa10c204cc1db0e0a0cf4baa97ad27ae5f7432b807500e2557c363840b0e261cc439680988817195c38b968508164cbc21846c78e8e026a33ec6372ab20e943d9446780da1d2423383210b1a0cfc8f6462d98ee213a233c74906965d540f5833d00da076c44641d583aa119a170c2e117010d2e1a5806d03b60c84306d34d0b1b0c6457f44fd8a722c621dec49327d90d2e0f5870500da076c1de834a89f316ac2d685ff0e8e3ec43978f348993573c1558485858a026a1a5c06d03b60d2c56292b92d5612142ec978322f2264c3008f531fc6324433e8b22890b1d24314434b83d61c14036833d070a1214264872d0e2a1c4c3988099823202641a544c9867a121403681db303a4ae4b55967f00f21b3438b931d0c460734351873a890b01b40ed8747303a4ae495b8601013510e60ed809a877b405c34d96ab05c74ea479742e195ea2e0c56f88f916fd0a6e5c08b8309f22e12149d6ab303907ae1bf824100da076c14981eb05365e0c30d819285370a4c1bf824100da076c49f819283d70dfc05d824100da076c3a4914721e64eec0f58a0c85270dfc120806d03b60c2a141c6e70af9090603681828417073c31341f18e5a1cc453a41cdad0a0732067c0d131e2033a0eac49101210736366944b28b106e6038941c836f2d4c5c041a38086005a0cdc07912a9066659185ff0909063e63392f7041505ce14d879a824712444834121970e2c8a036c32100d903e632b97ea81b3066407c40b386fe1c6a036c0b3039a15ac036936f036606bc0da80d90fc21b3c97381f101ef086c34f40d9816615ac03681cb0aee036465084c91ade0ee468a40d9839a036405985770ad615d403681cb06fe02ec8f683a104660a4c31681b72d0a26dc68540bd83aa0b8c1d4824080db03dc05985750aee073405e806d02e2234c17081a280db073406c80b30aee15ac2ba80f7017a048c157850d0dee04840c7852f09fa61841d082330526073c86e90b522ce05cc03687850f5a066c1c3838d0d9e0724bb68dd5222a262488d419b8fbe4cfa091d0710c5e5a140d1848d074208cc12c8292817b02cc2b580d9039a02f40df837f0176206205ec123024261840e783190179063e0c798a121b9063e0c7819b1f99048e1bf80bb0c5e2a0207bc0f7039a) (ReplayFast.packedGroup 6 0xd8e00694fe822b003408a433b801a57d2193c00d2a650c7e00692ca862300342914303801a18ea171c00d0d650b860b8832c85a3134ca3f42cf82ea2ca2157ce3b16ad0aae16694912bd2058214dc3670e150a3696d93b4845f21dc4bc422d871a28a209ec13d01350896223831e843f04cc09a802b00f20fba10ec5850ad6028210dc6c90db607c2108c10b2a5d00f60ba803c83e74ccc51441f18cba5f520f7c0c116c9062e0608a9c816b02dc8388073016905e61c58a4c816b54b405a80b7054600944fd416f8cbe19ac5484163863232720a8c355077100f61ad803c80770d6c01d414786aa14aa0a0c0bb1471045e1ab896681ff1a4420040bda8061502040d7310c26184202ec14f130900de06d8822806710740f9401188d6064a007c6c50b7500360f881ef2d3a3eac7d6800d31ca00342d585b10fc256c41028146801b3cbc00881ef0d4e00cc041869b1c3214340078051078e0134006804f0082017401b8f071eaa3e4c7d5814b045a0efc2e781170e9900ce008806300ce07bc724855d006500460f881ef00ba00dc1ea8f2f002202f4724816901fe3eac21281410c66084421d96b301ea26a4286807d1e36089428e8f07008a052ca068080828307c40a081632ed205420b1c44f1f5905460f880bd1c9203fc7d581471dc2410a0a3c05d07aa50d40bc414183e202f47248f9b01fe3eac79781ef00ba16ac2d681412d22051c251845f1d7a0544a96821f18522a3a0a3c21d1f5505067488faa81ff16ac2d694f32d3502f6797801103e207bc02e83d50aa65294a60850d031603fc03e843b0c6607bc2d685ab2982528c7d580bd1f36017410d8a7d07b6128c22f8a8d02823af207fc05d29463eac2128037028e05a40b781631de63dec78380ff047221d210dc1ef294a3cbc10d8fc1043f0024b5841f183de3e9cc5686a70d36062e0c5969d1f5500ceb64800f00a2013c02685ad1f563d547c996ed006507be0f886050b2e07c40f785930c0907be353869b00ba0f5431985ad0b5617fc7cd8fab03de087422f89531d7908762d685ab1c02380c2f58e0683e307c42c98fac843717c4acb82e283e33eb42d685ab0bfe3eac353869b031664843a041ef8b5a16ac2ff86a70d3601747d38fab1de613ac0c541e9834202245af41d58bd623420c5c5ab0b5a394c0c541999f46282c1ad89f6831716ac2d68e5882f316aca4d8bcc82a301741ea810b0c66253a0a0d52d1f05049e2c2856b0015048e03681d681ef0d8c30140d98cf62512066c06700c2133205ec1a12ef1020e00e8063026101be0c19595259100ce2e789bc801300cc00481af03b50026019808302ca5af400480332cba02649b7806e810700242d580330d5e16c404c80832fe202f2041c6a10d5a1abc353800726de020a05ec3110fc20812041c1db0ca206cc493406f9d7a3c6c7c481911de60bf40b28f7b07524b4c7b24033801216ac2d685ff1f565a34748400f80ce6062004c033001e076c3f081b5001215dc0374009801e076c0da81b3035e1f84b6086510132001c009991d2962002417b83072ce205940f096e9010615e42e487490e621cb438a837d25960fecafa86b308e6172c26d87e5081a61f47a4822108de1de410e89d28107003c0ed81b50fc201bec8e94b10e8e1722004c00f0fc252c4c8e81db0026570c0da81b3035e5b049b78099001215e4048808301e254e40f4948300de155432b819d0e625a148ee81231d1d020e00781db0fc252c4c8e81b526de1b0a004c00f0fc252c4c8e81db0026570c0da81b3035e5b049b780990e8e477404180f12a7207a4a41806f0aaa0754747837d2d0a049c32c82230011020e00781db036a1f84c8e874726de1f84a5880bc80df567c7de821a801f003c019c7012715003e04c806f0106003caf8803302821cb4399841105ee53fc0bc403380de0504399872d001e57c40418099000e104417e82f7060e1acc019857902f20c9c15e80ed1baa030c0664033813201bc0a08083001e57c420882f705fa1ccc01987152be215f424c828d064d00ceaf883830aaa54543158725064d003e041806f0132001c007815100660b341be81b9258a148c75587430d9e61543968263125203dc033806500c2018ca7a841080670544007808300de02641c1871502821cc4396857700661ac416782d105ee10444839859011e02c403a806100e224d448f83031ba500ce037838302821ccc0418099001e15dc39687310e2a054400392c50a462454292843102f2241c32d808f2ab202c403896f50fa200cc17d80d882f3001c20882fd2dea180419340338fa255f411a803282a3003c0378099000e13640a882cd06fa3aa20a8c099001e01bc1c1871502a21d1c26c80070e622454c2c808f059e0b4417b84b307c63c84058415180de026400784d90106001c20882f7122a1d1a007c06f0132003c1be874881b3062c019822f222100ce0a8818b0e6a00ca007c00f00de0e0c38a80830132001c0a087310e5a600c08a8179011e0364058417980de0504041800f30065a2420841418e8e01ba007c06f07061c540418099000e003c2bf87310e5a1ccc0a082fd2dea01c4300819d064d050603783830afe1ccc398800f0aa61c540418411011e196c05887732aaa2122007c06f07061c5404183530132001c2bf87310e5a1ccc0a082fd05ee)) (q (ReplayFast.packedGroup 6 0x1942e58391058602c432c85148b97172c1c3806300c20194033890311f6197c2508529113e20d49b688d88b970e54084873311f6172c46d465b80262c721d9c65f076507160e285888cb3242c49182b1128104261c98108855f192415745c9829a172231ac04b009a15e40e483970cb112064b586350902196c25388df00a24914025904d00c201942bb8397002e0b0c8f0893724a1196e58e85cb072e24e232cc5cb1265042608489cf077d18ee25392568c6b012c8268051009a6464864448180964134028804f232e12048ce446fac461b642374297852e217c1e045cb80c2019413c82b50b9518ce33098c48c431b64b2a85288c330af496f91e08c2f0ac45114615915a31ea2eec2b5145115360368a5e8a331b04a77888f102650b440e94930aae073caf14509800e24bc171420d841a3462179c6552fad0ace1bd82b2859f129c3308614855f134c2228814850f197c32282b704a60a5c1ab811710be1ea211cc47f16ae1b6432f965304a62b5a090c23504721a02074cb2300b21b34139945b01d20fb41ea85690ace04845ad87f316a90486591866100b21b34074827328b60fb41ea856902422e2c84582b715c9048659186cd00b203a4139945b07da0f543f98b1e81d30164366856913ea03a45bc827328b60f542b38b91168e0abc44f87fd29f62b82074c05901d24fd42cd935513ea1b34139945b07aa15a42b38121137e0c8449f860c82432c6c1ce8121050e5b3487a4121ac46227c44d87fd26422c4c99c85d7059d03a602c935513ea1874366827328b60f542b480e90dd20bcc59181211aca1fcc6af412182420a1c0ba87f3166504862ff8121220d0bce4df8321127e16349a6859b241901ae047806a80b3016416bc00913e9016636692170d9a1b9c30c97830bb20164a5a861d01d1016636685730c321c6cb0485d90b021b9c30b84d90a32152c2a697510d9a1c7c31185d92f061c0402c82d708d6142202cc4c30bb20bcc02c8a5e85e7076c1858193163a41c4179820a80b328b402c89d9245902fe26184350996177405f896081a3034421c80ca8c33002430b858109b20dfc17b8a5f03464cea30bc9bf013227d2074c4d901d1184e2be8b1c8c2309442ae40398c9a00e2302c6991105180e5d491e08be3018c030806700ca53d22e7c4272bc1172e16191e08b9308ac43a45bb884e056c3ad45b180da28a22d6c1752d2516ae1b783690b8e292218ac6790e750c4e11e83128203106c22f831502010516327941729e209c208ac1150289160626c86cd07c505863f38161137d15f62bb80888abb191415b84378f6a20d421b45558cba2a8a0dac2b71781067e0cf80a0810f1b742ab86fd0d7613449908811010e157c0da82c90c3221ba043c4d1264220442b0855f2ff6021c082878b2d8d152618c8bac8a831fc43c64243912e5a1c1218e7a85575fb415545318d6e1b6452144eb89a61a5a068d48709d60342277c8950eaa22443da827113360eda237d55126b50f3e2d385f30c4106d626a85570a6a578c27741af94ee627445e84a317f20ac463540fb80da06d40d494c9024e06bc0d987e1323a54e45d294c9000e0f3c38f81ad062603ea1e7c20913f103ee2ed846f074603ea189d59f130d09ce18986cd0b261c6c298837d0e2e5a141398595083d09ce1e782728a630c4c2a485850016164cb4293f5030614c4bb49071016e1f944c88b7914f24422298c3130a92161400581830b2616541a4452d95ba060c884817515a514ae0ba9108862715241898523802e297a189c6cd0b261c6c1a9968527ea15242998523062614ac1be8a5f2a6e2f3453d845b14d914ae299859327ea5a14366871b06a61524291831314be197c295930f113a54dc413926b148914ae50d8a3f154a07e441943139592289c5418ac10be60adcb2b831310fe185cb324523909a298a21bc8b303ea10da189d6572f4e21fa16dc6230ca61c5417f8312833f01b44df800a82ff50140bf96850ace28a42c280a10ada0e7c91b8afd033e148c57d417f8ace14ac16d817f280a1f1439e83d50a62316c2968c5e8a631f141ea94050cae2ce45148531191e324c3e68c368a6301b457c87f315ed0b6e2b6817f280a1d04bc187c507aa2e9c5d5852d06fa221c5d086e109aa1bf4bab889f113a1dac296837d172a0b6c5e6452d8fe6315a295c56d0e8105fe2b7817f15f62b3425d87bd2d0a027439e8afd022e2be2291caf70a462bc20bfc56d15fa2bcc0bf817513e105fea02817f15ed14961b3817521e1148e35f947a8a3b2b245538a9b182a2ac2285c3fd1ae104fea86813e89fb001cbc944f9899e608a159c663056513ce76b983689d7025418144e192ee3b4c45e44cd856a2e7a07bc2b701ed12ce98e97892fdd127e4188528892b0df4af48494893321a423144958ea20584a94448b82ea2caa212d3ed02e70a84212400d801a05ca0dcc00d0371063e006818e87f700341fd43e5801a0f92244c00d092911ae006941c85f3003417c4453801a241a0bec00d02f90676006819c827f003409f444f801a325a21cc00d18c51096006848a883b00344a84401801a1e6a1f7c00d0da90f8e0068914850b00341424057801a015a182c00d06090f4600697e88053003401443c7801a5d221dfc00d31110a7e006829e8773003446a408f801a023a08cc00d0231) (q (ReplayFast.packedGroup 6 0x1c042868d1918b21ba433985e72c46227c2378835189e58a43668c4b0cae15d41e8805887a715dc57543af875e315462d86410d6e314c3848891111220d4931962318be0f4c2b98c4c87a71adc400847706f212e21d7c3d30e42316c1d782990a610f4e2b48c5e875f0dc45cc439b84e6550a1c7c4a714c907a60f498ad12390bc6139933a85cb111425584990d0907fe6c584e9198507de35c85f30c7e1b6444f889d0ed620d441386892c1a16e4c60845d2cae1e9426a842303ee07fa160c9af1366338c72a81471b4d021e405808685730a1c69182b914a601b45b3848d064201b404c873d31fe1a64160933305871334c3c42c19a86060c24590ea857f15c44fa42b9850e348c15c8a52857715dc4fa42b9800e200c68798dd05721cf46a742b9af4a35140e78d430e8e05d415c82bb0af215dc4a1834b26f50aee0ed818321b10ae6253930331d50ace0368b070f9a2d82143cd2305462f1432b82871a1d0a5e15b82968547195c59c8a5300da2c5a14bca1900da2b62145c3530c210566c6a85a482a3197c14b41478d721b641c5835505920c640a881470f7e22a495481d902b21f5c43b81f7076e644c07185f505710a1622284ab0fa909fe27998788437215c103c73d0131078632086b710fa0ff442892e904361d3c4318791075e2b1a0ecc2c907160d5434688c883a30f9c017419d8d6e081a0ccd3dd286649b200cc0190a1102fe00c80be815f00640574189803227420bdc019031105ae00c8f08821300640bd410780320f4a07fc019145d03a600c841c81b300640b540cd803224f2041c019097d01f600c892c80cf0064495406580322492031c019123d018600c82c0805f00640174051803201f2025d83122c501062b68041162e15cc58c853709a21b7401e8b25163a012c589986509562c7cc26883b0042163a025cb1d0096010458b8573163214dc00b803d164a1c0c2268657257a2b4415b80510bce5ff414589f503b6073c89240518cae49d443f8879106a4c842888ae9077e2c444fa98011635012e0208b170ae62c6429b86bb16425efc5684041807a2c94025873d163a010401e8b25163619dc381850d0dba14e40f380171626113432b9783009a2c7c46083d5009f11c423c84bd0339013622686770e064fe4941961907c9012e01e8b25163615ccb428b191626079c2b68b1c807b00f4020c573163100f635b86410e12224c3a98889268e223c413881d0dba11f42b68b1d1636112429c887110ca5a4c2f785f90b16041c22587e301fd00860e789f4803f14ec0e8858a803b0d641b78bd680371f84b6086068033018c46f803d0af2020c0df804d0082006400e801b003e00842408635133100f601e808300ce0e6a01ec8df0106010401e801900c20144027804b00ca0e5c2bd82c501b1020e033827f11bd019e032806100ce0afc026865923c1019e46f8041007a013c08482e50af5018e0208650809b01340208746809b0104031806103c21cb446f88bb00da00f4020865b00c6018400d804b009a01940339803138a04241dc80b1057e196400c88bb04fa0a14aac404191760104041806d043a1ddc0934083a77a010646f8585007a067c45d403d80c6018400e801b00ca019c01e80cd11f6020c481819911ce01040c088f501d20f6447541998ace00f2066c56b007b00f4041c57711bd00f63a388bb001222ec32885f10c51006603180610332078400c8199019a195c01e806100ce132c38088bb003a006c248857503020164041819d0821066601e859700320184028804d00ce16442b3869d080d00f60318061007a075c01e801d0036060433e403d803200f445d806300c207640cc81e104ff018c030804b009a019403389c50391066645d803d003207640368199044b1d1ca7641d980da1614b96800a833306642b8806100ce15e4265419991ea006c45d801d030223c400c806300c2066406681d90012172cbc181308333384447b88fb094215b411288e68033006446f404191fe1904031806100ca019c2b48567120623d499388e680331a6c45d806300c2019403384cb0082066400c89eb12f6279c47d8367138a272413f81750d1e182c3ab401980c2019c265804103320a8c4f6865f12fe006445d8575138227344e542a39176010415982a306f6244a159c8bb06ce0a8e02080190c82007400d818704ff018403384cb007a128445d980d0aea072c445865a8033018403384cb0082066401e84a11176018c027804b00ca23fc48188e10c82197c1b3838f003225c446d4199917615e42b988fb11fe238447a88f10c8216b496d96048083018403384cb094222ec02081090af223ec47f88db05662362020c061007a013c02580650e8a0b1415191e104fe242c4a0403d807a4ef40df803d807a1664328803d8cba0b0c25088bb00c6018403280670d22010426381990d36238447f88f5007a240a0ccce110af223ec47f88f705e2238a020c58509761a7c7088041117615dc15d4041808223ec45288e1033223fc47388f704531984114469f9176018c030806500ce1a6c47f88f512060fc4473469b843a22ea348c06311761974030806500ce3aaca7a83488cbb0b0c45d865d0cfa049c066969931b919f647d88bb00c2006c03280b1058a236415b85148cbb0b0c031801d025e0dfc2e5c19311750b0e45d80610036) (ReplayFast.packedGroup 6 0xf742f98a5b07a2179c36c8645056e197c97a81f5048605e497d889f0f6a09c41298a4c84870f442f785f30bce1b6415b83dd14b629743f392f52816030cb43849f110a0e1c4fa8a2904866294bb743dd86a60f442f985d914b50f461e8820902f214c453043d1856e1c843a091e107ba0f442d5838526ca030c8f643dd870e29841b8853087a31c843a0963b0c8a197cbd083532e1629821c8ce0d14c2293432282b70db215641c38b8d0c8a0adc36c845d10c6209cc898a3686eb1af41c58319114d021e43c808710ed0bc63b0887713490b960368b9085ab298c0368b26856717cc369415594c601b40aa8b4b16ce01b43fd8ae4841f083c3d6848e82ab292c0368b0e822b134c1ed84f102aa13b206cc0d902290aae155859b2d090aae27280bf2fce26fc36682730e020aac2448165025e1a8c015859b03990aaea9c84e5017e26fcb9589f50b1a3dd20e4c319141d050e19089f50b1a55f449f934c81b3050c30e95c481a7137416a82e281870c6451b40bf80ce030c05f89bf00d902fe069928d017e0df42a640bf86fa01b405f80d3872a298a05fc1c905565ed435280d30d9e06241be806d0d9a1c042bc86790ae2548c19081a30e2a141428080d9025e122405f89d90c021682155c37d052f01b453141c983920df40368a2904a2177415e864505560a5c25083210cc6295c51b8a510dfa0c642238a350d050aae036857914c50a5e0c4837d00da1b3438091e103a2296453181a30a0a5564396848883a31cf453141c986fa01b450840c380ce26fc0368a11137e01b414b82ab01a60e440c482b701865a148f08a4f0c0204bc9b182f114b24dd496984ab09f5030e14b89bf0556034c1c881892f6a1a9436787210e8e0adc32f806d0d9a1c0413982f10a0214bc24483d52116072452d80c303a10aae4df806d145228443b28a36852f26fc2a64067838626fc03382970386081c54d837d2fda31d41c682bd18060ac41b781bf23610a5e14b9347106e081c0e1837d000e019c72f81f1072a3514a6492c915366114a84929c852f081c0e1837d00ce350c72f83950af253241ba8e16840f019c5b141c380ce0f4454d4067838617140e1820700ce0a5c6a28d430572079c151c2bb15250a5e39e944b152d081e036806716c2081c22c82b8840f194c365806d038612cc10382bd099a0aaa103c2072a450a1e54f806d16cd070e0e18a53064212341518297050d0a8e03686012aba04d43d797552af90a1e0e18067050e294c32986cb05460aae03684b331ee1454b56961e850f2f341598a968387019c6a187e7179a395c14384453222390436c82b70c8a5cb41c385290ab2227c2f38e53106a53e44158e1480cf070c0338c070556001c1be976305c90f662f982b70c7e1ee40fa830d062e0edc3ee88351a3e5e9a172cde5180e2a7c161c3c906de604a155c7cd19c9019e0338d450b661cf40f882ab07264d44190848d0bfe394c90542ab8e7a0b0a0f8c73d29da0e5424a4067838616142d98067180e1d1c3e6861919ca0df415540678572350c03381e717fa15dc56c40678c7e0adc033943d057217cc17287cd138d019e15b80670cc6094415c863f0b4e1bf422297a93185019e15b85f30f9a30c4003837d059a0ae422281e70d0a31c443086e707c6019c99084f88387350c0e181f087a711341f741c38cbe58842f9889f106a58a46918657038507c60f88d4284cb0df416689a083e31ae414387990be618fc2d3865f2c4654dc3f99579113e108c0ad876b106a25642a385b90cfe11740908825095a099448c96d68387116431f85a70cbe1bec36c96210d7217cca9b87f3113e226cabc85390a8a150c1ea876b10aa20d499081210b7219fc3db845d094212bc1ee81f107a6110422584751d5e57c44c789a3038626b21e9c8470abe099426b89191d5d0f460368b6287831aec35e86b919c10ebe0448b1c807f11641d7803f0ae20e5c2bc93511a3215f429c850d13a6130c2de8dc513a636644d58dbc807f11644fa8ad3166a029c01f43af875e0f041e88577166e076c0c1857308b2047421883d913a60f4a1ecca670012246a1e9c9971a250f4653483c11b5e0ebc6da84591b662cb41cb857900124d446c984c30ea234642ff8db10bd618ea1d7c3af078315a42b88b2c875f0ebc2bb8573163a1934a5f88911112224c3fe93470ea62cbc59484450946158c4c089f4875f36bc59683970af24d446c98d1908ee36ca021c04318a50a1636e943728620ec428c40439452010c628822318aa135429c86dd039e4a7434b8aeb1072317c99093ab0af23132111c585008628a40058aea8087010c1e98c5e823b15dc0c180588087010c62d872107a2316c68c85ef106a0f045cc40438446316c32f86e9023a38ec44f8c53075e317462a88350f6e315c36587012cc60a146278c4b09b25e0c1f682e30086319208ec6e90446316c36c83af18ba1c041ec889f113a1dac41a87c3104e314c12c8c4f09b24d54366811d317a0b8c62b82c728121764625835305ee190cc038c2f24d60c6437582ea87b338ec111c2230ace31321e8c89f053214a2111cc5b18aa0f442f783d9189e1aec29e82230c410f661ec83e5913e588a1ecc3af18ba1b3426c84e50bde3154286876b10aa20d4332962907ba312cb06978318ae010ca0943d198aa313462d83af18ba))))) (q (q (q (ReplayFast.packedGroup 6 0x13949d0405d826a087c03c95dd119d00d6001800d21f25c3487f90d9000a440c2c383b3021a00ac7e480dd1e3a18748538031019600d403a8071026a139427f803300ba43ea006c0032e1a43fc86c80052206161c21383b3021e3f2406e861d214e00c41ea845f00e6003401a9761101101ce23e849b21f6143c080403580064d9c06585152abe08d4874400da1fe440c21384b7096211f49b380cb08f601d403980710c12501c09a400586160d242c9800880070ecc075830b2ae203ac185800901d64d342ef830b02460ecc00680a9031a0a5428a8003150a0394002817d0a36160a002c5df01ca08d414a80df0c3a0f3c02281290b4a1c5400283d1006a16ec3d680d1073d017618896e2800b0c1c1c2400381d6048c14a8515046a037c1d9861d079e053408280ef27da032c13c829d004e0f3403f8129000605cc21797330a1a173409c87ab0429000e02e8005000660f203fc0eb076618741e7812301de032c03f8023052a037c28a814d020a01141858169025e0c1c09b80ad07a106362b3849b01d64d3405483b30c3a0f3c2498a850ada11f40b9818d0a1e089c094418d81d60ecc30e83cf029a0414091838708362dd45b481390f061fbcb7d840507860f14bd8933682e7455c0c68ffa801b02a400640ad846200d43bf8783272a4d6420b84c708b202b41ae40d184f20a744c483cc801b003407585df0616048c1d9842501a20396399873702fa1692068c0eb0bbe048c068817307790346075934d001a048c14a85150766187454281c70252109c11a83cf020a0a5406f8ea50bbe0e7c14e82a1079a0344181807507c21724072850d092d0f86018835d876a3f5a072c14d020a17240728734838f03ac113400d81d6177c1858123015215b400640a9838e048a006c00d01521002113c593069106c60b483fe81d7048c1d980eb02ca06c20d5ca7916f1048e1ae81ab0766048c1ae852f05fa0f84113435d8246089c1d9831307d20f8c0948407269a0d741d58fd6880f08fcab643e3844e048c1d983e305fa08fc9df43e3844e0c4c1f0cdd508050d761d9822702460c4c9a6835d079e0414487877d029a01142e78a8501de33ec189840286bb08c442983d086270f8c1d9412387660c2c075816502460f84113835d05220c4a1f0c3b3061603ac113823f09ea4ad4b6c806d0602558a1aec5db06ba06547e89212844f0ecc1f1822707c20c2c0048127137e0872113c3b307c20c2c17e934d060e0f441e682d90c3a0f3c0828407121e0eac3c287ad0f46089c0fe82130b9a16cc2ff916887c30f84190806d0c190f861f083b288872b4c0ba8adc880f0ecc7fb818d263645321f1c16516790f860b280eb02450f361e6911887a344440c68fdc879f3f0c0c690b08767104402481b322fe10420d5c0eb035651da02dc06d00b60dfa0ebd55f03ad0d767f28ff707523fb2072c105008a0394af5434580c66142191c43d097a014218fc071025a1e3c05842cb8caa1b441f6968127f24aac9ae402180422c72134d78303465862133d68504e61d1a0fdc6610d6e5cd450840e3904e1fa400398bd0d62268202cc3d114a2198402c80e304ce07ec99483dc84cf2b2c0a88a2483f71adcb9a8a2681c7116407182bf0985038e52883d101c607ec15f857d13e907ee37c94bf11223e6413340e380b227d42b8857d0aee2aa40f38ab280b329441e8845904d2038c0fd84c314b20b2cc328a5314a20f4413480e303f6296422c84c3059609ec52a81fb00b10b2e0fd8a5905960c7c0f383230bb22a5a191c5d9154a016626c85810dce15dc08e81db00b20ee41a283211d9d0c7e0fd8a590886198455687d5107a159494b42cb94b2598c2ec8aac83f71cf43a896eb03f62a5c2b48017313e2a920fdc2cb0e7a5bac033832314cd038e1348a5101c60c7c2ec815104e2227c41a81fb17990c7e0e887512dd60c7a071c2693196296452880e306ba2a5c3338ac086bb61943db8a9f06ba217a071c3d114a2296427280e314a229643db885f24c638ec53140e3888619843218ac1118e232c36c8e3b0f4e26dc44f83b30a86151407187fd100a20d42eb84832c520f842fd944e84d309a438986cb000e29441e786cd0596294a1e7c3d108b2291418c920d24aa5554b5784c686471bfc22186610c860b2c1e7825314310c7e56082cb153d09a6528866107a2116401f84c304d20f8c0d18a590e02493cc56891714321b9ca5a8581063e0bdca1381c9240509a633083e3034629642038a59321a21843fc82b70346110c33086432d3211243d995590c023e647ce82cf08c60c8c1d582692406460c17d93628893072c1674407856e1c5c99791d70c4618ac1f343e3880e1d1ca258ac1144e057415b83d507c5101e390874724a900fe52883d1007e10742034431a8962f32203c4430cc2190c0e8944b14221bfc1298406807f294420e81d1086229cc509803f2c7510c60e8944b08860df4508990d2c7621849908431158215a4a918aad154a05c4b3d44318f9a28da20ec1511421101e1e78a5a84cf110c33086430ffa201441a884708c6121c133863287df05c405f43e7aae60af4c8e823d2d7d0f8e22c8e0920e2475a1eeca1d02a22ad21e8c4a514a10e46444926304e327d432f930f14aa1b64c9282438aea29420a8c645056e1b6412181510ab20e341c88a288487) (ReplayFast.packedGroup 6 0x289c4f7858500b901ce0868053944601cc51287eb00a64fe42f3928307da197c36c96230d6e227c44e8835104e19fc377946b094214cc26e934b08e6140c031831f040204ba029ca2300e628943f5865f179a1b64b1187f30be654dc029970b07aa14cc07e835318ca2342039c073179a1ae40268a2300e604541cc8bcd0d9a197c45588af08b2588c3f985f32a6e55e444f83d502b6108c41a945b0cfe1a040908a1b122e039cc829272822b2f34299953680e75e0c39080730d7a03f4133961880e7288cb11889d104e1b649fc85e72f0655e437785332c320722027c151157d013650e8ab102462ad438181151566195cb42962500e6046c55086dd0a7201341348aad04f6230454483d5089a19dc027411d88a611e2026c11515665a140918ab500e62874558811b154214e436686572c4a5e0c0d1886b01fa1af43e697bf155a2abc941804d0dca19c4075d68701d5046e32b96252f06068c36685811ef2516c17b83ed01fa1f3455641159562287408a86b7023a0adcb3082b3023504565588123156a198408a41239562054450e411d86a60dc4bc18ab28237179c9fc8aac822b3484544410f942e129c0fd410d9a42289a080c151152103f60778a4b148e054450740ef948e27d402e8585057628fc29c801701de076c584916281df0aec51f857914760f7c52040ed857a180a075c5e52f161782072c0eb069203ac03480e481d7195c38e8069067a03acbaa93d72abe026a075c069052503a6034806d0386350c245991681a3116403480d1039603a406881cb303a03440e580eb069100ae36680690e0211ac01584350c0903ae03492b900e201dc95b845901a2072c075806d294e1212075c0692dd603ac325830a81d701a4bd6862f032503a6bd680e58c5e1bd206fc06907361692068c0d1013a45ac06f806900da076c08d80692dd60aac1bf40dfa2d60344072806900da029c22c80df28965f9c1fb8bcd282a070a072c0690481037e03498fb00da512c069c1db2fce09cc4d340d188b206948b5402b80d204bc09a802b09ba0732034c46506fa034406980691669034e068803f31ba037c0698d2d014e308429540df9ac2034606880d380d200fc232837d0a590346034803f08ca0df4c6e82b701a101a6034846506fa049c01f40d18306478430090712aba0d2201fd8dd149e11940348a5f007e15bc4fa406980d211941be98dd01a20e7400480c714be01642ba8a5914aa079c1ee40d188ca002403480cb81920e5c4fa40c9857a03348f040c794fe28540a88a8280d311941be98dd0192031c065860126ea41c49699255303a03448b58e09085a4cbc06980691ade116c5e540d38a2e4a4c60f406980d23e842ba808881a3032c30080c725a663748388349303a042c09884e50d26034406340cb819211941be80cb018e001c38b862b0c4611941be98dd016a0aa4b398349303a308c7ae40cd9452177430b40cb853248da063d8dd000e1c5c0638a5f13ea15d400640c794be296406689f5001a1324997937523c2031c2ee40c981960322068c465019f161400440cd8fc26474ae194b114be47848ee82b7122d032e00387170c56188c232837d31ba512c9a885790afa15dc26185ff0012032c99783e70fc206cc0ef94b1044228a42da8a4c819714cc51540c985ae1192057c695247a106492440ad8ad20472054c54f0c2900f62bc803c812b0d6c3a540938e7a2c7203fc6c5022901eea1e821a80d70f1c03540418af20102039c73d0c25017e38280d280bb15c42be40458cae02ba01ac3730f1100ce37e8a328053018c0744023804600a2006c059149d00161f6934b0caa5a04041400380f6152c0664001abe20ecc0018fc9000201b418990d90616037418382fd21be43a40ab80050382429c006819f076a438c28682d902761e143c187ad0f46569c20b803321c2084c0fe91070b665d02019c0ed051d0036001831312c50016001831321b20ecc000806d06160bf487483ab21e900061d9931b0002000c1d9830b000a0bf487490d9076a438c076829101920094753400180060ecc185800505fa43a418390df05b23f2486c8f1d0c3a429c0a5804521c20004881817d001a11f402e80330836108487d90f90a3e06c2019c23101ba00c402f84e70fea073c05384b0801b078c853823121b203740a58045006643fc006841b084243ec87c851f28cd00ce21d866f0b3a4422000d0a721c208c47e490d901ba052c0228031000200cc87f80ef27da09e426f87630e9a105c29f80cb27da009c04a8093015100ce0f18231084e003610787a104f24a8c87140019f92436406e90a708fa0004006400580063f2486c80dd06160ecc30e90a7006200140138023012a024ca13812f026643a403c816909ca440c039807f006a1874853814b008a033c05490ff0b0e0524019850d081a43ea054c0451e3a19bc2c2803321f65c3c207850d314a17541928303084611a487c407f8766000c0028023284e43a401290d91d4e0ed428a4073845608c4870885321bd00160018fc921b203741d9861d214e00c40029427025e04cc874807102d2139406580c9220600d4115823521c20a448714035806a017624990fe806b161c019800d893643ea002c003001a43e4b8690ff21b200148818587084e0ecc07e802b1e3a187485380350936127487d850f00ba)) (q (ReplayFast.packedGroup 6 0x17cc0be86530d96176497a835303ea09bc06e8d1904465b3433a8303032e5a1c10c830705ea0544053800b1a161ba4b1e8063089e008a0cbc6751e8a57b206ed2f50d96194c38087e72d0e054403680a716422ba45898675314a178c1f59811064d027632282b70cbe06c436c80150a524ebc2ac889f114605f42f385fb0bf21ed43aa85d925ea0d4c145855d03ea0edc4a583bb04aa09bc18c831d013a1f9c038c07115fd027604e80dd039632544ab83070eba05449e2876f032e10441ce81bb1dcd06c61c582530362197c15b8529275e227c0be816d0bb106c652f8b2306561614005850d1ac211fc4b48d3a82db19141a9843682c30df4af48160804f046c0b684e52d5a01b4bf3944b31260fcc013931d2e0201220d5c37d00da55cc838837d0c02607495c8348834f00acc0e418b874e46d20c0c6e30a15058e3a080150e9105161b989f482875f9cb8c86068277082409d411181524782023c68b002b0054c1d40418c82010458d8b190e562c5201bc0411629005601b80150e7a5f442b8835b0d6e1e4444888350c822b4412982b7028a07d40208b15321a5ce45899283028500de2b88037166a00dc2b480470d6e19045978b2d2cce15b45944047806e5fda00ac0150e42030458b4015806e16142bb800b002a1cf42bc87210182352c0c58d311a9207846a040158e7a1c840608037002a19c43728387072e011c0888da8808f1c8439e80c10ce21b9400a83971a9a352c0238c3a8223369c1118bd90c820ad41b8885d04a21554106889080df0c5c1a983b10c4d00de2b88733006e166c03783170b1a0b34a8a81b080df2c6c2b48b190e7a1ccc01b856d0ad204443968703000e0464398818100de0f1c1a9863d162a1cac592411196460e8411981631e765f22038c06d018500de2cd8071022200dc39985710e62070412e92ed055a08f40d58845034d06ae03887330e62070497686010ae2044439980710e62070497680372eaa06aa0e0c1110e6606c615e8402827f15345914071822204fc2b6975b00e25ef42b88037035727d495c87ae82f7189c89783a7075a468209fc111006e15c4bde81a6822300dc1904075aa3e0ab201bc17b0ae207041668733000e1cf438185850b26165c2b6872d0ad21cc408c81ab25924c740c0813f2a5e022c27281110362308c1568601047a0b1403a840d006e55543c040378232060404596ef07f640d49039203217a3fb48fc91fd08be00da0d8c2bd13ea06dc13e96ef2355044630e81110f0106ae39683b9099e001c38181190b2e05c404b826100fa00bc1e585af035505ee39981c10ae207140d88343012e5654085817b2aaa4f5c56289f483634b2417d81b0838b1ccc12e86792f720804bd083070ad2001c2c9872d077204fc03285030b820efa0e0c5710e6653241669515057a27d40db96132f8506c615e81b7235506ae39e872103de030469186b70f9e350a0d3c60d13e9069697a80528347076c036972d034e26fa019d8ad0d761b6401984d312120b1ca398317061e203cc0d402d805a2862051c0a32c9a210a0cfd0ed2f5a3fc20c9c4ab144106362e18a5882ff1d441024115822a0c8c9a541398db21614269966b315a242435d947309d607141d5813882fb35cc58f80f71aee15dc6aa85791a7215c46b38d5f0eb2296a07bcb1f14b603dc0be856b1acd05f60be8a5a81ef05f40368007001602841be976301ee34aa0bec17d24c62c7c036817f070e0e2c1c68d1718865e841968d5f06fa05c42368d7482ff02ac6af417d8cbe05f444d962082fb4c8444496151aea20dc3fb8d5f0b6e26c468b8d2b02f201b458f41798cae2ce207bc4591abe296c0368bcd014e03dc1b782b71a2e0df43ec4015802a4d420b9c7e70b6105761d2914082b7168cb38860e82af081427e41078c72098c130810682ab08fc11d830c829b09244b9403f807e0c82006c00d14bd052e2f985d282930e2c509413b8706489a08bc17914c5040e1168a6281f3187437a40e781ce04ec07c806d0206060c1bf930d08ce166c0c9410380da039c09d80f9013a1f141ea81170632195c36c83d302062be4c488ae08207039c32b813b07a601b407c809d0f8a0f5408b836b0632040c15e849f071a05fc30d8e9f20f5045e32b806d0db22c3432f8acf022e0adc580908b07a62c2cb1d8ae70bb20cbc145889e8277039c036813b0632052209dc06d01ce04ec0a4cb05161a27a471d847f113e226c5808acf106a4c8498b93b5029104ee03686bd047204ec3358e3b0de2226c99093b5162205262f3820727f2050e59185f3163d04ee0368b1481cf01b43908741070a039a09cc911045d04deb089448826726fc0a181318556076a097c88f113a51d2094c443056e06aa090c25f08720a7c154411b8242046c205920c824301b48bf411b80da075a087c10323c1039e4fa833f244d01ce28184db2d1d014e55e8ac2809b0554702402d9446039c52c8073142e1984253802d179a01341ea815c809b285c52c804d021e2892026ca5900a6289c36697830346516c13d8a1a805b01cc50b80e714b2014c513804d0da20fb49fc85e7022a114408d802d00e209dcb90411b944a1fac25c895b10c214cc990945b31de286a016c3ed0da21954b4092832f0609a40d1802c822b4fe41f68655269611e421e95d0821b4ccc06440e780a6) (q (ReplayFast.packedGroup 6 0x3616c804700da002c52c804f00ce003429c8a54801b002c16c804700da013c03398ad0bce003402d8d190bde29ba02dc05b0aea011a033c6d924d621dc931962080b7013c36c872311364c8416c804700da02fc0b88a570ebe294202cc00b0e8d003616c804700da002c061804f0db21c043748723113a209c93589a50a66003405f80670d9a13641718efb08120422006d4f905b2011c036800b14ce1d1cb42800c809f0b6414b8046807f0b64023806d007d01369018625226d011e16c8321001600840ed83d6807f002c52c402b8e8e489a013cb1b00da2ab450e87cd1561003e0a385f306e9002e00582bf001d008e54d80591a45002e00580690046009c0368b78804700ac0058069004500ae013800f001609fc2b49333002e15b434c803f0ae250f4ae293e727ea04c403880d3005500fe007800b004e07c41198ce8804f009c007800b00d201b401f8775030603a4884856902ea005cc4f8b2c807f002c034806d2896009c01f968501ca046cab991790b32264201fc00b00d201b4a258027001e011c01f80e8808f002c00780d10ad2005cc4f8d24807f15b4139813100e26354bb481a6804f009c005806901a201b45a3402780166374036803f322e002cb4280e931ba009a01fc00b2d0a03a4c6e806d004e29e2011c37f0282489a007c047013a01cc007802301ce03f400586570db213a452680c907a659ac0808a168047013c03b400f80b6011c03f800f009a013c039809d0046002c04d80c3244e03f41e0803f0db2020204dc047064100fe01f9084809b013c026804700165ab406f40819efe0b7417397cb22fa21e41fa91fb0de501fe0078047001601b4913836f06d62b3a02dc00f009e01cc023809d0046002c2c281c3017603f45338a97117e230c0a381f704e1003e023837f001e293c0078047001601b40d591e1036a2d1a007c00b01a201cc01180a3008e013c07e809d00ce11141a980730b0a19241ed800f105e20b4996876b0ffa204c17688a124f24c4c230951100fe09c445784290bee038412c93a4801f1924023804f01fa027403380730b0a003c06e8a22801f27d49da93cb07b6192422284d303f205440bb8899001e212c052809f0ffe205c23084f1084e047c25a854100b5013e00596eb008e013c1bf4073808e0b52027c04d008e008c00584e504e604c480c80be809b011c16a86d9008e013c366804d00e603f404e806709a61ad4011800b0632610c9069679230e0b7c0404073809e1b340268067008e002cc43809d00160344023806d01ce2c0a026c0470016008c02786cd0b522824026809b2481013625080c1009a01cc6c684e91989026e25080c107b605f2039c04d03fe04dc099404f801601cc023804f2d564f9c31781352d5a63542b7834913e9013e011804700e60f0400593e70942027404d85330b3e02cc0339769083e031c16a82af009e10c2059c047001602ca09bc38b2bf207fa099d62b195103066918287058203046568da50f9a2f62060c38b08b657e45e6409b8046002c9f380731412002cc4980778016011c011828701d20302039c00b27ce008c139807700e6141203bc27300161c6c9f380470056166403b98d502ce1fb42b787750136529c09940dd87b61b1432f86d90be64f84bf183a9026d028e0278bcc813b002c03480a3013a008c0988d4301ba0bba098c00b04e65a1403885a481bb048c098800b244e0dfc272802701b904c60938bb706d62872093c36f06d203f2038c00b2dd60dfc038813081bb002c06e89f4817702ec91340a38016027405180dd01c5028e2cc800b00d2008c986968506fe039455a80fd155a2ac40518a1c81c7048c55a4027804e039206ec0d11681034e0b48158818328f450c8a9701462a6a04ec04700da295a023c00b00d1008ea25800b80160744011812700160272011c00b03a2008c1be80d28047002c00a8bd5002a002c06081d10bb2011c01180dd059a5cb41c380e307320f241b7813f3026381209fc2b7059a1c042f983d90f7207d41868317076e1f6c13286d70dba0d8c69240e39cae348c603836f07b1037600581d101a701b404ec015164d01c6c7d80d2808f002c0e8801505ca002c0e88015008e30acbc182c31c15008e22c97830571002e0058bd1027e1764005809d071614a45e685f30732227436c807101c6008a038c38b0a522f341cc86d900e2252416393ef1789027609f85d900162f3404e80dd02972efcbcf97ed172d04fe06e800b0e2a2ce45df800b17a20e2c1a9800b0a52226c990927d14220e2c5008bc881bb0274036800b142102760058ad080e32f34011d3af0a921152005c00b004601c41be813e80e3008c00585d900e2001c59c89bf2e5a5d8c311809d01ba06fcb9689bf070e05c4a87889b26422d1c5b8893b16f103761af86e905fe231204ec5d902fa008c038972d070e2ce431e82cd00161b646bc81d5266d01c6005832119460c641b491e88047002c52f81271645002e15b865f0db202741c38071001605f43e686b90046052a005c071013a0e34005825d02e62ba2038c0710cbe06c406e8c9506d21f340be85d90aba0f9206ec0710c8a0adc32f8007001618ac38f9623113e20d40b686810be605f2038c24f0015008eb96807080170f9404e838d070e191415b865f036200542c287010f6a20d43408ac70bce) (ReplayFast.packedGroup 6 0x574460e8c1b182e0fac1c5839900b62f32026c2b7001a110c03580532be2007c003800b00b205d4279804d00ff0e5c0d680090e3d0136005804d003d016600f8069001a073c15b800b22ba129cc858bd680a70034029806f0501014e02c8bbf0016014c02c82b71b8a0ac40218747001a073c1b78411003e0e5c037820b229a3f4c180826b221d01de5ee82b71b790166006841100a6007c005835900b215f40e7807109e60e5c037820b1fa644f4180910f04d62f22038c965001901be006800b0011004e006800b02ea015c009806b056e3a6423f85751c6101ae0058bca80af258c006405380160084006812921b1012e38080b70162195c047401f80160264006ca110096007c0298a9f001a0a8a00fc01f00ae014c5314057801a295426c86e7077202b2029c01f0e42002c026c74700d1012e4fa804b0016296452b8a510af2298c45a8151117204e2025ca5700162964b318a5e808f1d1c30c4023857a044200dc00b008d006607b8dca801b0064286800b009a00344fa804b0192478419b801b056e008a025c019009a00344fa83870016012c3f0806b0366077a025c019001a01348f083ad070e14340058a59099214e48b3402395920e2c537401b8292289a006c00b001a03f452c8539009a0064286801b0ca6195c38a87470046014c2ff804b002e2ac40438a7e8097476c1d292228047002c3a387150ca6188c51680070e021b9495782db05fe015c182807f13ea136cb6085790a41006e28680710a4601c400c800d01fa006c1c3972d13ea00640058a590a720134011804d0016296429c8019070e012a011c5790016003407e8a2d000e4abc1c38a592d8202440118a29019a0e248e8838f14dd008e2bc86710e020204af780a500c21e54011401b80e2002c00680fd000e296429c804d00320e1c2868701003601bc1be852313ea15e404e809f0d461cc40ee809b0102028c03b96c1014a520203bc5fd00ee0bec0d240a580165b040d9970101226212051c7012816014c03b9247067613143ce409f945a001c380809e813b006400680fd06fa28b40038701013a027e39682e2813b136c2868019009a148c005800d01fa001c52c8539070e1c042bc8415013619e4040806104b60aa415281b3254e085c03b97c700a5026e0268019145203341c491cb1a320ff453240818cf20482037c00b009a00641c3850d0102570c0f5806e8103002c00680fd0a1a296400c804d0a7201c400d8a2d0dba01fc0e581db2d82056ca3c85791076104c413808107520e944d2921924361e74bc1818c8103002c03f96c10826003407e800723b646d48e591d100a60e8c0c693932f061e7203fd7d3075a057203bd1db075a459200dc0070016179c2ff801b2b9a17f418b824d0d0e5f1c44082fb0ea6162c1d6818a80e301c400c404d80320134038c3870206045c0068b8d01f90136286800b0c025d7c2ad801914b2531c29c8d21001618049698a591e5201341d5915b14be129c528406b94520e2452694ed003f003407e40198032038c00c8a1d003e002c52c850d1562005c15b80770a7201c48df4019803e143403b807f010e026c52f800b14b2005c04081e9122e0adc8e086cd10d65e0c32b800b0e020af4300867925a61ecc3f68f2909261cb442d83d300d6018400c837e8103002c52c8071237e0adc04096631a42285a038c00b14b21804969914b004215e47948070813701dc03f8087003e002c52c850d142a29fc15b80170a7246fc300937525a601c2043c00b14b24f749a388370a7251e42c480210af2276a03fc05900ef007c0058a590a1a14e491995c30991007e0058a5900fe01dc4b7932d27ba207c3a986e10e421434393889f0f76021c51180810a6a53a42939497253e155c432801f13be285c0e983f90c3e11042508a8b14520334ac58288810f01dc0a88a5e810300b450a407f824601de5318733019501be313817b00de0eac2e840738016068a038c00b2d321eca033c36f06b22f9202dc5e90f3d013e4e983571242064c5f384a717d9011e3a391e0807f002c05381cf17ed003e1c3916b26120eacb5a920c801b011c006857905b201b401f8a890aee2a1c006800b008e15f416c806d24da021c006800b008e15f493688792642003c05f81712d2500fe006800b008e15f40078577009e49b443c9321007e003400580470afa0b640368577009e49b444087530aca2ac2027c04705b201b452a403f888e4ed41f7967a801f003c16c804700da00fc537804f14aa49b4440875300b61594532405b808e15e4006404f808e15dc006400f85b2011c036800b001e2962013d283302203aa007c00f004e011c006800b315a0c6416486ff05b201b435e8577002e295436e84d11f4a0bc2013c04705b21532007c2d9008e01b452f800d008e15e41aa86bd05920c6416c804700da00342bb8a5524da21e43e082e903ea0bac43b880b0a721b7400b804f001e135401392831a85013e00584c313b20c84900400f824a144a006c2d9008e01b402786d9001a644c43b9263001e0cac71d80c30d7a1bc4121805a801f045ca87400d85b2011c03680c3009e1b6435e85e7001a076445a88b903ea003c97a8a5a801b0b64023806d009e003402d857502dd016e16c804700da293416c800b008e01b4027866d145219ac52c8a5714aa29440cc8185149d)))) (q (q (ReplayFast.packedGroup 6 0x9e00a8571021d007e39b800f803e15b400a86a5001e54542b88027009e5f7c025404f969204f2025c25d0cf21b9403a92ec804f007c00785710d4a545412e86790ada1b94aaa975b2fbe5a2c156400f803e0054013804b2a2e003a013c04b004e4792025c01f002a47840db80278ae2007e37383af004e1b9402d801f13ea29742bc8a570302294200fc05b003e002401386e5010e15e4027837b00d2019c0c0804a810f014c1bd804e80b714e4013404f8e5a489a013c05b004e1b9c1d740278dce009c2b88ada804f1b9c011805b0dce009c0278015075d013e1c980b50dce3494352951502e261fc1a98669009e17b455040278d4a61fc02d805d004e002452c40278dce009c37286d70d461a64043808980623502043d61b00ae193c42e8891111e1dac41a882716e20adcc5e8ac71ce102163738a1a8047006c011405b8b0a1b9c52a80090dce016c1b980818036489a03fc4d5275620b440e819d2aee0d341bc407b956a006c040807b2a7601fc60d408181024cf474140818b0a01ee03d8b7c80ff3a3415b91e10c0255cc969858500f72ad40058e82801f003c91b400b8016087203bc00b067d01ce00580a080e3002c3a4406f80161d12035c00b070501a60058d7a80cf002c6b1405b8016356202cc00b190d015e0058b7280ab002c63e405380162c92027c00b155101360058a708097002c69e404980163232022c00b18d9010e0058d7e807f002c1c0403d80160822018c00b0b0a15a45b58b6916e210ac5b9402780160e12000c00b02c6000200ec3530c5a2162000c56b0ad2159c0008b7d16a2002c5bd826d06f62b72000c00b0ad600040b885690ace00745c98b59169a38ea00ec5690ace15ac00e883f08da4cb4449954715c100765ad84470ac64cb4449954715c9000600e85690ace15ac28685852212000482690cf0226009c01e85950062496c02a88f31202239412c9776807b14342b5801d219e44240828001209a02142b4916b01ae5aa43c18771017209e41cf9237071a2c9a018d109020a15ac28685990b2a03c492a925b01b6109c0a7940f256a0c6c9064027a212041400081130b0a0d2402490090b3216540b28031032a035492a925b2aba489c213814f27424784a0784e5046a54fc906401d8ad603e42b4815f023606e4b66839d246d00660058bd300322f545e88641003e2f2c00e8bc717924c9c2b38bc2803b002c0138019942200f400c803f003e2f2c00a801c807f00f400f8bcb002a0e4ca91856926a24c742b68bc7179e105472e8bc2807b007c5e580150021007e00f8bc915a2002c5ea8bd3007a2f1c01f8bc509b21adc36c812f104e15d45e19327265221b4a358bc0807f002c5ea82d117a500f6005802797aa2f4c7568bc8803f002c5e98bd1007a2f0c5e48a110eb2603a00dc00b02c500660058bd317a2190403682cd179252b4444934724c600645ea865f003500765e89883172d006e0058bd301560e3499598ed172d00662bc857717862f24c778bc680271b440134011801604ea006c00b0e8a03b2005c01f002226fc0088013068e003400f82cd06fa002c38081bf2cee15fcaf4839f0cf6006c1b180190fce00740ab8211029a0554153401b8022058400f4013801a007c008800b0449003600f801106fa001c2e2800d0c5601f438c872d07710036008801f06fa003403d82bd00360f2400992c9072a06dc648401d803e00441be88d7116e09140bf401b802205e400f401980161aaa009c01100e60032008c00b0022076c0098577001600fa009c00d001600440ed808900265b040e5801f000e1c04add804326de00242bd801901f65e0c396873106760114025834100360134253801c809b43f484a81911ff9012ea8495bd059e0d2a022c0f10095010e005801103b615e401fc7470033002c00681db003e001c00493e901f5004e006800b00225b040ed801f000e079404885790e8e00249f44011801a002c004800d0026060c00580430032184c2bc803f0c025d7c79485770ab600447f1863702160114005804e807f00340098043192201340098183003215e40058613003e001c380803f0cae5e0c029857700ae19e4396844e80af13cc05483df1739014e00c8013030615dc00d800b001a006430985532a12073c8a0403f809a004c0c180190af2002c3098171003e001c3808057003615dc029800b098600340d784f309c202a40cf915d105200fa02bc013030600642bb800b0026060c00c8613009a007c00387011736014e33c8053030e1cb408c4053872e308a00cc013001a007c0058747244e006c3a8818300ce0d641b7814b0031010e062801f1ebe022c9eb955502d5004e00982bd00de010c33c805301e6012a029c06f06160032026c069003d010e00f8007001a002c3a393e91d8d006ea8c800c8027004c8f080430036016a021c00d0026073c893401b801615f400d4013801a013402995f10016004c5f08dc50562015c02c80428027007c034800d009a014caf8801300e2015c279805980b204a2009c00b1cfe016c2be801280b3007c0348007001a002c03f8746809b013402c405b8016024c3a34059856e015c035404d856a0adc029800d0e0201ac0e7804d08a6016403b80430cf619e45eb827517c9016600f800d01ea5da4380845309420adc003800b02ea13cc33d86790cea) (ReplayFast.packedGroup 6 0x534c4498753253a2c541ca80050045003e32084a71115001e0018a29001e001c024400f8ae2014a003c00300b20114000875900aa15dc0294005800a003c0018fc5000e1cc42b98577002d001e0678030800b004c33c8005000e000c51480770101004e00f8050800f5a0c00f8705000e0ee496494c9023201943158631012e00bc1e5811d0b5d00160078003003e00141dc92c929925e8403e81710026014c02780388027000c00085790352130c4ee8a2907923f8a002c081009e020403b800f0af2130c002818d1fb1001600785790986020403b80032abe0014c2081bd2b2e049c0c68fa8800b28a4001c01b000209e4c4140018006000400580048003000454880050ade000e0008005162a15b40028001162a004c2b38b70800300044fa8043000200146b083f1172215a412b8b70800300142b88d610002010c0018a9b07e2397a001c47d0b0a3584021856b00e62b240b78aa726524c3c0108a7f1136000c3a793b7157d00160028b230aee00145918d610002010c0128e5f007e0cd42ba8e16804b0014591802900da2b2403680430096222493196210c160092014c00500520d7c6bc80430042010ca90888924c64da46c04029800a2c8c52f80431b020dcc2ba8d6100860cd41998d98804b358402193270aea2a42002cb23008601040148395003e35842bc8021005600cc012870f11124d1c002817103120ee46b0804301de2a9c1258a90804b010c012886c8067000454d402b808600841ca801f0af23584000806d077200ac7218e1710ce300a015c4cf1ac2010c0c481710ac24cb444994ad004a26e2014cd61008600ac5648e7700da00844c680290c8e1afca44829b111237449a3969305c2011a015cd6100863ab46ab40298002397c70580031d4100960018c2480032c8c00080430d8200940148e8d00421c34444926325360252014c04300020cac3608035007900962bc8043004253bc44493470051000602180210056010c3608001166a36f42bc870d051a3662000c02b004a05c40008395003e00cc16683510c62014600d873a806701b402186c10e1a22249a385791562134c9d58a90800300ac5bc84e50086000426989d711124d1c9d58b1513ea2cfc2b98b70805700042c2806f244e00042c2800914bd00a66b084d3275634ea012cd6100861b04c0f870c80030004591401393ea010c5c884a916f100060d0804309ca00042b880730a3900060d08569034200cc27280430002297a002c5632d26111c7114003804a0014001928327f2091c1f6801308ae140c2a88f23010602f2009d3f900264a0c01283ed1e46140a009c029000600140094029a80a1134002928327f2091c16586730051009601293f92506091c02886070ce6501422680050053010c0c787050e0600a401540258006001494193f9048e00940288607002715ec37286710025014694193f9048e00140cd4025a5064fe412380050006066c94193f9048e0fb430380250c0a05a44aa4025a5064fe41238203004a0fb400980bd1d661304058403f8042010a014c37706c20d945dc4005a50608049fc824707da195400285bf0a061aa426e8061087e018c9a5847901ea02340288f230aa24af413b4005a50608049fc82470da204ac0968063000a0452001d28327f2091c1f686550da2000c01482cd04020d7c16586071e4610cc669843d2aea041c07f8307068a022c1a740298006136494193f9048e0fb4368803f0a0e00a4374819b0c0d00a61f684d90da200fc283852f0e0a4fe4a0f805f05c6138c03c82d305e61754014403f8e0a136494193f9048e1b4479186e903da0b8a015c03f0055000ea0480030132297a001c05709b24a0c9fc82470c0e0ca4001405780ae4a0c26c86e905f216fa02bd4090e0601bc008404f8042014a026c01b23c1012e010952080031b64025800100e62c6c254947116b900e65798aef00722bb2000c04b000223a2025c0210e421614004802a806716145648b910ad601ca016c01f00364cca011c539004500861b6804106e603f41b8835300420514bf68a29144e1adc36c832f11361d3cc238a2280430dcc15f837106e600b450e8a15297e22249a393dd14360aec020802d06da0dcc07e8371142a28741a9806f144e0084a8197ed020500860ed802122d500b62e3804106da0dc41b9835314b200b450e8033050a289c042801b0219010600d8010807b00f400880150082296201ec117142201ac01e864f04a60d6caa288fd111203f494d8331058e13bc15b8a5e808300442c28070807b00f453789f50082012c02e8a728097013435b83910f21010602580411461012e5328a6b13ea0104539804d00fe2954020857714e5010636c804d0d6e20845374031803e07ca013c395001d00760c18524802f006c00782830e75003e2b88b23002a15a400e83150ada4d442b8800f002e2dbc4778057169e23b4596822906ce27d200bc01d002a15c401383150d3215a400b856d26a2054c38180d91199009e00a857126a215a42b6808916422c5402981e1164500762b88b230ae200544fa801d004e00c41a4401d803a009e8f28026806300542b48017006216949a891e502862642018c569002e166400e80150ad24d4427b80f50ada08dc05785990b0a27d407c925b2212433c46680312eed007600a85690ae227d400e804100a5)) (q (ReplayFast.packedGroup 2 0x1600080530042001458e95450c9e0adc44888350c6600da002c007002a0012003c05300020c24195807b007a01ac00e400586560042001c02d000615e415e81b70099000e0018a290002001c002800f0026009c2be40138042190458e8b150e5615a4578400f800632042b88af2800b000401081cf001e) (q (ReplayFast.packedGroup 1 0x5fb4001800d0672011a003c0010082000c20e8a62800b001c0028b10800f000c000805300421bb444492632c462c9a002c019000a2c9c029803b1635) (ReplayFast.packedGroup 0 0x380010006002c0024003800a006c00480990022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33842 : (runProg 6 (evenMask 217) (s33842,get4 s33842 0) p33842).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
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
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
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
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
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
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6659 := (m.poolC false [39, 45] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h32 h46 h60 h64 h78 h86 h91 h96 h109 h110 h111 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33842 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3680,(R Z6873 u64 64),(R u1 Z5 1)⟩,⟨Z899,(R (R (R Z4743 u15 15) u78 78) u109 109),Z7718,Z899⟩,⟨Z1788,(R Z5150 u86 86),Z1788,Z1788⟩,⟨(R (R Z2714 u120 120) u124 124),Z5693,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z176 1),Z3863,Z7119,(R u1 Z176 1)⟩,⟨Z1135,(R Z4847 u78 78),Z1135,Z1135⟩,⟨Z1984,(R Z5285 u109 109),Z1984,Z1984⟩,⟨(R Z2881 u64 64),(R Z5821 u109 109),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4117 u15 15),(R Z7387 u64 64),(R u1 Z392 1)⟩,⟨Z1328,(R Z4938 u15 15),Z1328,Z1328⟩,⟨(R Z2183 u110 110),Z5403,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6206,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4470,Z7533,(R (R Z647 u78 78) u109 109)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5038 u15 15) u120 120),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u111 (R Z2451 u109 109) 111),(R (R (R Z5505 u27 27) u91 91) u120 120),(R u111 (R Z2451 u109 109) 111),(R u111 (R Z2451 u109 109) 111)⟩,⟨Z3425,(R Z6530 u64 64),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3725,(R Z6945 u64 64),(R u65 Z27 65)⟩,⟨(R Z968 u91 91),(R (R Z4763 u78 78) u86 86),(R (R Z7759 u46 46) u110 110),(R Z968 u91 91)⟩,⟨(R u4 Z1831 4),(R Z5176 u86 86),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2736 53),Z5719,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z242,Z3885,(R (R (R Z7169 u46 46) u64 64) u110 110),Z242⟩,⟨Z1175,(R (R Z4868 u78 78) u109 109),Z1175,Z1175⟩,⟨Z2030,(R (R Z5320 u27 27) u91 91),Z2030,Z2030⟩,⟨(R u121 Z2936 121),(R Z5859 u120 120),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z459,(R (R Z4174 u86 86) u120 120),Z7425,Z459⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z4961 u15 15) u27 27) u91 91),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2224,(R (R Z5443 u27 27) u91 91),Z2224,Z2224⟩,⟨Z3211,Z6294,Z3211,Z3211⟩⟩,⟨⟨(R Z676 u46 46),Z4554,Z7633,(R Z676 u46 46)⟩,⟨(R Z1605 u91 91),(R Z5064 u86 86),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2499,(R Z5543 u109 109),Z2499,Z2499⟩,⟨Z3489,(R Z6669 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z88,Z3763,(R Z7008 u64 64),Z88⟩,⟨(R u68 Z1006 68),(R (R Z4791 u78 78) u109 109),(R (R (R Z7814 u46 46) u64 64) u110 110),(R u68 Z1006 68)⟩,⟨Z1871,(R (R Z5215 u27 27) u91 91),Z1871,Z1871⟩,⟨(R u53 Z2755 53),Z5755,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z315,(R Z4010 u78 78),(R (R Z7253 u46 46) u110 110),Z315⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R Z4893 u78 78),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨Z2071,Z5356,Z2071,Z2071⟩,⟨(R u57 Z2952 57),Z6022,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4240 u120 120),Z7448,(R Z543 u91 91)⟩,⟨Z1479,(R (R Z4994 u15 15) u109 109),Z1479,Z1479⟩,⟨(R u60 Z2258 60),(R (R Z5464 u27 27) u91 91),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),Z6378,(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z748,Z4616,(R (R Z7656 u46 46) u110 110),Z748⟩,⟨(R u1 Z1666 1),(R (R (R Z5090 u27 27) u86 86) u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2605,(R Z5565 u109 109),Z2605,Z2605⟩,⟨Z3564,Z6746,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3827,Z7070,(R u68 Z160 68)⟩,⟨(R u117 Z1067 117),(R (R (R Z4811 u27 27) u78 78) u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1945 u46 46),Z5247,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2809 53),(R Z5789 u109 109),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4068 u15 15),(R (R Z7328 u46 46) u110 110),(R u4 Z347 4)⟩,⟨Z1299,(R (R (R Z4917 u15 15) u86 86) u120 120),Z1299,Z1299⟩,⟨(R u121 Z2125 121),Z5376,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3011 57),(R Z6100 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4334 u27 27) u91 91),(R Z7478 u64 64),(R u68 Z580 68)⟩,⟨Z1507,(R Z5015 u15 15),Z1507,Z1507⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R (R (R Z5484 u27 27) u91 91) u109 109) u120 120),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3357,Z6470,Z3357,Z3357⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4694 u120 120),(R (R (R Z7684 u46 46) u64 64) u110 110),(R (R Z810 u78 78) u96 96)⟩,⟨Z1736,(R (R Z5111 u86 86) u120 120),Z1736,Z1736⟩,⟨Z2661,(R Z5664 u109 109),Z2661,Z2661⟩,⟨Z3620,Z6818,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3691,(R (R (R Z6880 u46 46) u64 64) u110 110),(R u1 Z12 1)⟩,⟨(R Z915 u86 86),(R (R (R Z4747 u15 15) u78 78) u120 120),(R Z7726 u64 64),(R Z915 u86 86)⟩,⟨Z1805,(R (R Z5157 u86 86) u109 109),Z1805,Z1805⟩,⟨(R (R Z2718 u120 120) u124 124),Z5701,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z202 65),Z3873,(R (R Z7133 u46 46) u110 110),(R u65 Z202 65)⟩,⟨Z1153,(R (R Z4851 u78 78) u109 109),Z1153,Z1153⟩,⟨(R u111 Z2005 111),Z5293,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u57 Z2917 57),(R Z5827 u109 109),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4122 u86 86),(R (R (R Z7394 u46 46) u64 64) u110 110),(R u65 Z415 65)⟩,⟨Z1333,(R Z4945 u15 15),Z1333,Z1333⟩,⟨(R Z2187 u110 110),(R Z5414 u120 120),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6226,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z651 u109 109),(R Z4498 u120 120),Z7567,(R Z651 u109 109)⟩,⟨(R u32 Z1555 32),(R Z5045 u15 15),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z5525,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3441,(R (R Z6586 u46 46) u110 110),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,Z6965,(R u65 Z31 65)⟩,⟨(R u4 Z976 4),(R (R (R Z4769 u27 27) u78 78) u91 91),(R Z7768 u64 64),(R u4 Z976 4)⟩,⟨(R u4 Z1837 4),(R (R Z5188 u86 86) u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2740 117),(R Z5726 u109 109),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z249,Z3954,Z7190,Z249⟩,⟨Z1179,(R Z4874 u78 78),Z1179,Z1179⟩,⟨Z2040,Z5328,Z2040,Z2040⟩,⟨(R u121 Z2940 121),Z5962,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z470,Z4190,Z7432,Z470⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z4968 u15 15),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u111 Z2232 111),(R (R Z5447 u27 27) u91 91),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R (R Z3235 u47 47) u64 64),Z6322,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u111 Z735 111),Z4567,Z7638,(R u111 Z735 111)⟩,⟨(R u32 Z1611 32),(R Z5071 u86 86),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5549,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3501,Z6682,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3780,(R Z7026 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4797 u78 78),(R Z7826 u64 64),(R u68 Z1013 68)⟩,⟨(R u53 Z1887 53),(R (R Z5221 u27 27) u91 91),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2759 53),(R Z5766 u109 109),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z328,(R Z4026 u78 78),(R Z7277 u64 64),Z328⟩,⟨(R u57 Z1242 57),(R (R Z4900 u78 78) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2080 u120 120),Z5363,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2956 57),Z6042,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4274,Z7455,(R u4 Z548 4)⟩,⟨Z1495,(R Z5000 u15 15),Z1495,Z1495⟩,⟨Z2269,(R (R Z5468 u27 27) u91 91),Z2269,Z2269⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),Z6394,(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z752,(R (R Z4636 u109 109) u120 120),(R Z7666 u64 64),Z752⟩,⟨(R u65 Z1692 65),(R (R (R (R Z5094 u27 27) u86 86) u91 91) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2610,Z5571,Z2610,Z2610⟩,⟨Z3589,(R (R Z6775 u46 46) u110 110),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3831,Z7077,(R u68 Z164 68)⟩,⟨Z1082,(R Z4817 u78 78),Z1082,Z1082⟩,⟨Z1962,Z5263,Z1962,Z1962⟩,⟨(R u53 Z2819 53),Z5797,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4082 u15 15),(R (R Z7349 u46 46) u110 110),(R u68 Z361 68)⟩,⟨Z1310,(R (R (R Z4922 u15 15) u27 27) u91 91),Z1310,Z1310⟩,⟨Z2140,Z5383,Z2140,Z2140⟩,⟨(R u121 Z3039 121),Z6122,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4354 u27 27) u91 91) u120 120),(R (R Z7484 u46 46) u110 110),(R u68 Z587 68)⟩,⟨(R u32 Z1511 32),(R (R Z5021 u15 15) u109 109),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u111 Z2433 111),(R (R Z5489 u27 27) u91 91),(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3376,(R Z6489 u64 64),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z840 65),(R Z4718 u120 120),(R (R Z7693 u46 46) u110 110),(R u65 Z840 65)⟩,⟨Z1749,(R (R Z5130 u86 86) u109 109),Z1749,Z1749⟩,⟨Z2667,Z5673,Z2667,Z2667⟩,⟨Z3641,(R Z6828 u64 64),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3708,(R (R Z6897 u46 46) u110 110),(R u1 Z18 1)⟩,⟨Z940,(R (R (R (R Z4753 u27 27) u78 78) u86 86) u91 91),Z7735,Z940⟩,⟨Z1815,(R Z5164 u86 86),Z1815,Z1815⟩,⟨(R u53 Z2726 53),(R Z5709 u109 109),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3877,Z7143,(R u65 Z212 65)⟩,⟨Z1161,(R (R Z4855 u78 78) u120 120),Z1161,Z1161⟩,⟨(R u111 Z2011 111),(R Z5308 u120 120),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u57 Z2922 57),(R Z5839 u120 120),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4134 u86 86),(R (R Z7407 u46 46) u110 110),(R u65 Z424 65)⟩,⟨Z1338,(R (R (R Z4952 u15 15) u27 27) u91 91),Z1338,Z1338⟩,⟨(R Z2210 u47 47),(R (R Z5422 u27 27) u91 91),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z3183 u46 46),Z6250,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z657,Z4520,(R (R Z7593 u46 46) u110 110),Z657⟩,⟨Z1593,(R (R Z5053 u15 15) u120 120),Z1593,Z1593⟩,⟨(R u111 Z2485 111),Z5532,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3454,Z6634,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3739,(R Z6981 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z984 4),(R (R Z4776 u78 78) u109 109),(R (R Z7787 u46 46) u110 110),(R u4 Z984 4)⟩,⟨(R u68 Z1853 68),Z5198,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2745 117),(R Z5734 u120 120),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z3982 u78 78),(R (R Z7198 u46 46) u110 110),(R (R Z275 u78 78) u86 86)⟩,⟨(R u32 Z1184 32),(R (R (R Z4879 u78 78) u109 109) u120 120),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2052,(R Z5332 u109 109),Z2052,Z2052⟩,⟨(R u121 Z2944 121),Z5978,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z488 u78 78),Z4210,Z7436,(R Z488 u78 78)⟩,⟨Z1469,(R Z4972 u15 15),Z1469,Z1469⟩,⟨Z2239,(R (R Z5454 u27 27) u91 91),Z2239,Z2239⟩,⟨(R u111 Z3245 111),(R (R Z6336 u46 46) u110 110),(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨Z739,(R Z4574 u120 120),Z7643,Z739⟩,⟨(R u32 Z1618 32),(R Z5077 u86 86),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5553,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3528,(R Z6710 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3786,Z7038,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1027 53),(R (R (R Z4802 u27 27) u78 78) u91 91),(R Z7836 u64 64),(R u53 Z1027 53)⟩,⟨(R u117 Z1907 117),Z5226,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2763 53),(R Z5770 u120 120),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z333,(R Z4032 u78 78),(R Z7292 u64 64),Z333⟩,⟨(R u121 Z1271 121),(R (R (R (R Z4906 u15 15) u27 27) u86 86) u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2086 57),Z5367,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2980 121),Z6058,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4298 u120 120),(R (R Z7464 u46 46) u110 110),(R u4 Z557 4)⟩,⟨Z1499,(R (R Z5004 u15 15) u109 109),Z1499,Z1499⟩,⟨Z2281,(R (R (R Z5473 u27 27) u91 91) u109 109),Z2281,Z2281⟩,⟨Z3333,Z6425,Z3333,Z3333⟩⟩,⟨⟨(R u32 Z777 32),Z4666,Z7673,(R u32 Z777 32)⟩,⟨(R u65 Z1703 65),(R (R (R (R Z5098 u27 27) u86 86) u91 91) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2634,(R Z5583 u120 120),Z2634,Z2634⟩,⟨Z3595,Z6782,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3837,Z7086,(R u68 Z168 68)⟩,⟨Z1098,(R Z4824 u78 78),Z1098,Z1098⟩,⟨(R Z1971 u110 110),Z5268,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2843 117),Z5802,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4088 u15 15),(R (R Z7358 u46 46) u110 110),(R u68 Z371 68)⟩,⟨Z1315,(R Z4928 u15 15),Z1315,Z1315⟩,⟨(R Z2161 u46 46),(R Z5390 u109 109),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R u60 Z3074 60) u64 64),Z6150,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z599,(R (R Z4367 u27 27) u91 91),Z7501,Z599⟩,⟨(R u32 Z1515 32),(R (R Z5025 u15 15) u120 120),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u111 Z2437 111),(R (R Z5494 u27 27) u91 91),(R u111 Z2437 111),(R u111 Z2437 111)⟩,⟨Z3386,Z6494,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4734 u15 15) u78 78),Z7700,(R u65 Z851 65)⟩,⟨Z1761,(R Z5138 u86 86),Z1761,Z1761⟩,⟨(R u60 Z2675 60),(R Z5680 u109 109),(R u60 Z2675 60),(R u60 Z2675 60)⟩,⟨Z3647,Z6842,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3715,Z6917,(R u65 Z23 65)⟩,⟨Z956,(R (R Z4758 u78 78) u86 86),Z7749,Z956⟩,⟨(R u4 Z1822 4),(R (R (R Z5168 u86 86) u109 109) u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2731 53),Z5715,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3881,(R Z7162 u64 64),(R u65 Z219 65)⟩,⟨Z1167,(R Z4863 u78 78),Z1167,Z1167⟩,⟨(R u111 Z2018 111),(R (R Z5316 u27 27) u91 91),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u121 Z2930 121),(R Z5849 u120 120),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4151 u86 86),(R (R Z7419 u46 46) u110 110),(R u65 Z431 65)⟩,⟨(R u60 (R u32 Z1407 32) 60),(R (R (R Z4957 u15 15) u27 27) u91 91),(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,⟨(R u111 Z2220 111),(R (R Z5426 u27 27) u91 91),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3206,Z6274,Z3206,Z3206⟩⟩,⟨⟨Z664,(R Z4540 u120 120),(R (R Z7619 u46 46) u110 110),Z664⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5059 u86 86),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u111 Z2489 111),(R Z5538 u120 120),(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3470,(R (R Z6657 u46 46) u110 110),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3759,Z6995,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z990 4),(R Z4785 u78 78),(R Z7802 u64 64),(R u4 Z990 4)⟩,⟨(R u68 Z1860 68),(R (R Z5208 u27 27) u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2751 117),Z5742,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z302 u15 15),(R (R (R Z3991 u27 27) u78 78) u91 91),Z7220,(R Z302 u15 15)⟩,⟨Z1205,(R Z4887 u78 78),Z1205,Z1205⟩,⟨Z2057,Z5339,Z2057,Z2057⟩,⟨(R u60 (R u57 Z2948 57) 60),Z6006,(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨(R Z515 u15 15),Z4228,Z7442,(R Z515 u15 15)⟩,⟨Z1474,(R Z4978 u15 15),Z1474,Z1474⟩,⟨(R u60 Z2248 60),(R (R Z5458 u27 27) u91 91),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u111 Z3257 111),Z6350,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u111 Z744 111),Z4598,Z7650,(R u111 Z744 111)⟩,⟨(R (R u32 Z1629 32) u64 64),(R (R Z5084 u86 86) u120 120),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2582,(R Z5559 u109 109),Z2582,Z2582⟩,⟨Z3534,Z6732,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3803,Z7057,(R u4 Z153 4)⟩,⟨(R u53 Z1041 53),(R (R (R Z4806 u27 27) u78 78) u91 91),(R (R Z7844 u46 46) u110 110),(R u53 Z1041 53)⟩,⟨Z1924,Z5230,Z1924,Z1924⟩,⟨(R (R Z2805 u86 86) u120 120),(R Z5779 u120 120),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4052 u15 15) u86 86),(R (R Z7303 u46 46) u110 110),(R u4 Z340 4)⟩,⟨Z1288,(R (R Z4911 u15 15) u86 86),Z1288,Z1288⟩,⟨(R u121 Z2112 121),Z5372,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u60 (R u57 Z3000 57) 60),Z6082,(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4322 u27 27) u91 91),Z7472,(R u4 Z564 4)⟩,⟨(R u32 Z1503 32),(R Z5010 u15 15),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R Z2292 u124 124),(R (R Z5479 u27 27) u91 91),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3351,Z6449,Z3351,Z3351⟩⟩,⟨⟨(R Z806 u78 78),(R Z4678 u120 120),(R (R Z7678 u46 46) u110 110),(R Z806 u78 78)⟩,⟨Z1726,(R Z5105 u86 86),Z1726,Z1726⟩,⟨Z2649,Z5657,Z2649,Z2649⟩,⟨Z3615,Z6791,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3859,Z7112,(R u68 Z172 68)⟩,⟨Z1129,(R Z4842 u78 78),Z1129,Z1129⟩,⟨(R Z1975 u110 110),Z5278,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2847 117),Z5816,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4106 u15 15) u120 120),(R (R Z7373 u46 46) u110 110),(R u68 Z378 68)⟩,⟨Z1322,(R (R Z4933 u15 15) u120 120),Z1322,Z1322⟩,⟨Z2176,(R Z5396 u109 109),Z2176,Z2176⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6174,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4406 u120 120),Z7512,(R Z620 u15 15)⟩,⟨Z1519,(R (R (R Z5032 u15 15) u109 109) u120 120),Z1519,Z1519⟩,⟨(R u111 Z2447 111),(R (R (R Z5499 u27 27) u91 91) u120 120),(R u111 Z2447 111),(R u111 Z2447 111)⟩,⟨Z3417,Z6515,Z3417,Z3417⟩⟩,⟨⟨Z882,(R (R Z4739 u15 15) u78 78),(R (R Z7708 u46 46) u110 110),Z882⟩,⟨Z1765,(R (R Z5144 u86 86) u120 120),Z1765,Z1765⟩,⟨(R u60 Z2683 60),(R Z5686 u109 109),(R u60 Z2683 60),(R u60 Z2683 60)⟩,⟨Z3672,(R Z6855 u64 64),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3683,(R (R Z6874 u46 46) u110 110),(R u1 Z6 1)⟩,⟨(R Z911 u86 86),(R (R Z4744 u15 15) u78 78),(R (R Z7719 u46 46) u110 110),(R Z911 u86 86)⟩,⟨Z1789,(R (R Z5153 u86 86) u120 120),Z1789,Z1789⟩,⟨(R Z2715 u120 120),(R Z5694 u120 120),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u1 Z180 1),Z3864,(R (R Z7124 u46 46) u110 110),(R u1 Z180 1)⟩,⟨Z1137,(R Z4848 u78 78),Z1137,Z1137⟩,⟨(R Z1998 u47 47),(R Z5286 u109 109),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R Z2883 u64 64),(R Z5822 u109 109),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4118 u15 15),(R (R Z7388 u46 46) u110 110),(R u1 Z395 1)⟩,⟨Z1329,(R Z4940 u15 15),Z1329,Z1329⟩,⟨(R Z2184 u110 110),(R Z5404 u120 120),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6210,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4474,(R (R Z7553 u46 46) u110 110),(R (R Z648 u78 78) u109 109)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R Z5040 u15 15),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨(R u111 (R Z2453 u109 109) 111),(R (R Z5508 u27 27) u91 91),(R u111 (R Z2453 u109 109) 111),(R u111 (R Z2453 u109 109) 111)⟩,⟨Z3427,(R Z6532 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3727,Z6953,(R u65 Z28 65)⟩,⟨(R Z969 u91 91),(R (R (R Z4764 u78 78) u86 86) u120 120),Z7761,(R Z969 u91 91)⟩,⟨(R u4 Z1833 4),(R Z5177 u86 86),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2737 117),(R Z5721 u120 120),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z243,Z3886,(R Z7172 u64 64),Z243⟩,⟨Z1176,(R Z4869 u78 78),Z1176,Z1176⟩,⟨Z2032,(R (R (R Z5323 u27 27) u91 91) u120 120),Z2032,Z2032⟩,⟨(R u121 Z2937 121),(R Z5864 u120 120),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z461,(R (R Z4176 u86 86) u120 120),Z7428,Z461⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R (R Z4962 u15 15) u27 27) u91 91) u120 120),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R u111 Z2226 111),(R (R Z5444 u27 27) u91 91),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R (R Z3232 u47 47) u64 64),Z6298,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z732,Z4555,Z7634,Z732⟩,⟨(R u32 Z1607 32),(R (R Z5065 u86 86) u109 109),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2500,Z5544,Z2500,Z2500⟩,⟨Z3495,(R Z6670 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3775,(R Z7015 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4792 u78 78),(R Z7817 u64 64),(R u68 Z1008 68)⟩,⟨(R u53 Z1874 53),(R (R Z5216 u27 27) u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2756 53),(R Z5757 u120 120),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z321,(R Z4011 u78 78),(R Z7256 u64 64),Z321⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z4894 u78 78) u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R Z2077 u120 120),Z5357,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z2953 57),Z6030,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z544 u91 91),Z4246,(R (R Z7449 u46 46) u110 110),(R Z544 u91 91)⟩,⟨Z1481,(R Z4995 u15 15),Z1481,Z1481⟩,⟨(R u60 Z2259 60),(R (R (R Z5465 u27 27) u91 91) u109 109),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R Z3313 u96 96) u124 124),Z6379,(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨(R u111 Z749 111),Z4619,Z7658,(R u111 Z749 111)⟩,⟨(R u1 Z1672 1),(R (R (R Z5091 u27 27) u86 86) u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2607,Z5566,Z2607,Z2607⟩,⟨Z3566,(R (R Z6760 u46 46) u110 110),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3828,Z7071,(R u68 Z161 68)⟩,⟨(R u117 Z1069 117),(R (R (R Z4812 u27 27) u78 78) u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1948 u46 46),Z5251,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2810 53),(R Z5790 u109 109),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4076 u15 15),(R (R Z7339 u46 46) u110 110),(R u4 Z351 4)⟩,⟨Z1300,(R (R Z4919 u15 15) u86 86),Z1300,Z1300⟩,⟨(R Z2131 u109 109),(R Z5378 u120 120),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z3013 57),Z6106,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4338 u27 27) u91 91) u109 109),(R (R Z7479 u46 46) u110 110),(R u68 Z581 68)⟩,⟨Z1508,(R (R Z5017 u15 15) u120 120),Z1508,Z1508⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R (R Z5486 u27 27) u91 91) u109 109),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3359,Z6474,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z814 1),Z4702,(R Z7687 u64 64),(R u1 Z814 1)⟩,⟨Z1743,(R Z5113 u86 86),Z1743,Z1743⟩,⟨Z2662,Z5670,Z2662,Z2662⟩,⟨Z3633,Z6823,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3692,(R Z6883 u64 64),(R u1 Z13 1)⟩,⟨(R Z916 u86 86),(R (R Z4749 u15 15) u78 78),(R (R Z7728 u46 46) u110 110),(R Z916 u86 86)⟩,⟨Z1808,(R Z5158 u86 86),Z1808,Z1808⟩,⟨(R u53 Z2721 53),(R Z5704 u120 120),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3874,Z7135,(R u65 Z206 65)⟩,⟨Z1156,(R Z4852 u78 78),Z1156,Z1156⟩,⟨Z2007,(R Z5294 u120 120),Z2007,Z2007⟩,⟨(R u57 Z2918 57),(R (R Z5833 u109 109) u120 120),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4124 u86 86),(R Z7397 u64 64),(R u65 Z418 65)⟩,⟨Z1335,(R Z4946 u15 15),Z1335,Z1335⟩,⟨(R Z2188 u110 110),(R (R Z5419 u27 27) u91 91),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R Z3180 u64 64),Z6238,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z653,Z4506,Z7576,Z653⟩,⟨(R u32 Z1557 32),(R Z5046 u15 15),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z5526,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3443,Z6602,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R Z6970 u64 64),(R u65 Z32 65)⟩,⟨(R u4 Z978 4),(R Z4772 u78 78),(R (R Z7783 u46 46) u110 110),(R u4 Z978 4)⟩,⟨(R u4 Z1838 4),(R (R Z5189 u86 86) u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2741 117),(R (R Z5728 u109 109) u120 120),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z250,(R (R Z3977 u78 78) u86 86),Z7191,Z250⟩,⟨Z1180,(R (R Z4876 u78 78) u109 109),Z1180,Z1180⟩,⟨Z2044,Z5329,Z2044,Z2044⟩,⟨(R u121 Z2941 121),Z5966,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z476,(R (R Z4194 u27 27) u91 91),(R Z7433 u64 64),Z476⟩,⟨Z1447,(R Z4969 u15 15),Z1447,Z1447⟩,⟨(R u111 Z2233 111),(R (R Z5448 u27 27) u91 91),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R Z3237 u47 47),Z6326,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z736,Z4570,(R (R Z7639 u46 46) u110 110),Z736⟩,⟨(R u32 Z1612 32),(R Z5072 u86 86),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5550,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3503,(R (R Z6694 u46 46) u110 110),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3782,(R Z7030 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1015 68),(R Z4798 u78 78),(R (R (R Z7829 u46 46) u64 64) u110 110),(R u68 Z1015 68)⟩,⟨(R u53 Z1888 53),Z5223,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2760 53),(R Z5767 u109 109),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z329,(R Z4027 u78 78),(R (R Z7279 u46 46) u110 110),Z329⟩,⟨(R u57 Z1254 57),(R Z4903 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2081 u120 120),Z5364,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2977 121),Z6046,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4282 u109 109),Z7456,(R u4 Z551 4)⟩,⟨Z1496,(R Z5001 u15 15),Z1496,Z1496⟩,⟨Z2270,(R (R (R Z5469 u27 27) u91 91) u120 120),Z2270,Z2270⟩,⟨Z3317,Z6402,Z3317,Z3317⟩⟩,⟨⟨Z758,(R Z4644 u109 109),Z7668,Z758⟩,⟨(R u65 Z1694 65),(R (R (R Z5095 u27 27) u86 86) u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2611,(R Z5573 u120 120),Z2611,Z2611⟩,⟨Z3591,Z6777,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3832,(R (R Z7078 u46 46) u110 110),(R u68 Z165 68)⟩,⟨Z1088,(R (R Z4818 u78 78) u109 109),Z1088,Z1088⟩,⟨Z1963,(R Z5264 u120 120),Z1963,Z1963⟩,⟨(R u53 Z2820 53),(R Z5798 u120 120),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4084 u15 15),(R Z7352 u64 64),(R u68 Z365 68)⟩,⟨Z1311,(R Z4923 u15 15),Z1311,Z1311⟩,⟨Z2151,(R Z5386 u120 120),Z2151,Z2151⟩,⟨(R u60 Z3066 60),Z6126,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4356 u27 27) u91 91) u120 120),(R (R (R Z7485 u46 46) u64 64) u110 110),(R u68 Z589 68)⟩,⟨(R u32 Z1512 32),(R Z5022 u15 15),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u111 Z2434 111),(R (R (R Z5490 u27 27) u91 91) u120 120),(R u111 Z2434 111),(R u111 Z2434 111)⟩,⟨Z3382,(R Z6490 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z843 65),(R Z4720 u120 120),Z7695,(R u65 Z843 65)⟩,⟨Z1750,(R Z5131 u86 86),Z1750,Z1750⟩,⟨(R u60 Z2668 60),Z5674,(R u60 Z2668 60),(R u60 Z2668 60)⟩,⟨Z3642,Z6829,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3710,(R Z6900 u64 64),(R u65 Z20 65)⟩,⟨(R Z941 u27 27),(R (R Z4754 u78 78) u86 86),(R (R Z7737 u46 46) u110 110),(R Z941 u27 27)⟩,⟨Z1816,(R (R Z5165 u86 86) u109 109),Z1816,Z1816⟩,⟨(R u53 Z2727 53),Z5710,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3878,(R Z7144 u64 64),(R u65 Z213 65)⟩,⟨Z1162,(R Z4859 u78 78),Z1162,Z1162⟩,⟨(R u111 Z2012 111),(R Z5309 u120 120),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u57 Z2927 57),Z5842,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4136 u86 86),Z7409,(R u65 Z427 65)⟩,⟨Z1339,(R (R (R Z4954 u15 15) u27 27) u91 91),Z1339,Z1339⟩,⟨(R Z2212 u47 47),(R (R (R Z5423 u27 27) u91 91) u109 109),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3197,Z6254,Z3197,Z3197⟩⟩,⟨⟨Z658,Z4526,(R (R Z7601 u46 46) u110 110),Z658⟩,⟨Z1594,(R Z5056 u15 15),Z1594,Z1594⟩,⟨(R u111 Z2486 111),Z5533,(R u111 Z2486 111),(R u111 Z2486 111)⟩,⟨Z3456,(R (R Z6638 u46 46) u110 110),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3741,Z6986,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z986 4),(R Z4777 u78 78),(R Z7790 u64 64),(R u4 Z986 4)⟩,⟨(R u68 Z1854 68),Z5199,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2747 117),Z5737,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z277 u86 86),(R Z3984 u78 78),Z7200,(R Z277 u86 86)⟩,⟨Z1186,(R (R Z4881 u78 78) u109 109),Z1186,Z1186⟩,⟨Z2053,Z5333,Z2053,Z2053⟩,⟨(R u121 Z2945 121),Z5982,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z491 u78 78),Z4212,Z7438,(R Z491 u78 78)⟩,⟨Z1470,(R Z4973 u15 15),Z1470,Z1470⟩,⟨Z2242,(R (R Z5455 u27 27) u91 91),Z2242,Z2242⟩,⟨(R u111 Z3247 111),Z6342,(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨(R u111 Z740 111),(R Z4575 u120 120),Z7646,(R u111 Z740 111)⟩,⟨(R u32 Z1620 32),(R Z5078 u86 86),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2560,(R Z5555 u120 120),Z2560,Z2560⟩,⟨Z3530,Z6716,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3787,Z7042,(R u4 Z144 4)⟩,⟨(R u53 Z1032 53),(R (R (R Z4803 u27 27) u78 78) u91 91),(R (R Z7838 u46 46) u110 110),(R u53 Z1032 53)⟩,⟨(R u117 Z1909 117),(R Z5227 u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2784 117),Z5774,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z334,(R (R Z4034 u78 78) u120 120),Z7295,Z334⟩,⟨(R u121 Z1279 121),(R (R Z4907 u15 15) u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2089 57),Z5368,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2981 121),Z6074,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4306,Z7468,(R u4 Z560 4)⟩,⟨Z1500,(R Z5005 u15 15),Z1500,Z1500⟩,⟨(R Z2289 u124 124),(R (R Z5474 u27 27) u91 91),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3337,Z6430,Z3337,Z3337⟩⟩,⟨⟨(R u32 Z778 32),Z4670,(R (R Z7674 u46 46) u110 110),(R u32 Z778 32)⟩,⟨Z1706,(R (R (R Z5100 u27 27) u86 86) u91 91),Z1706,Z1706⟩,⟨Z2635,Z5586,Z2635,Z2635⟩,⟨Z3596,Z6783,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3841,(R (R Z7091 u46 46) u110 110),(R u68 Z169 68)⟩,⟨Z1100,(R Z4825 u78 78),Z1100,Z1100⟩,⟨(R Z1972 u110 110),(R Z5269 u109 109),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2844 117),(R Z5803 u120 120),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4089 u15 15) u109 109),(R Z7361 u64 64),(R u68 Z372 68)⟩,⟨Z1317,(R (R Z4929 u15 15) u109 109),Z1317,Z1317⟩,⟨Z2164,(R Z5391 u109 109),Z2164,Z2164⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z6154 u46 46) u110 110),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z606,(R Z4390 u109 109),Z7502,Z606⟩,⟨(R u32 Z1516 32),(R Z5027 u15 15),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u111 Z2444 111),(R (R (R Z5495 u27 27) u91 91) u120 120),(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3390,Z6510,Z3390,Z3390⟩⟩,⟨⟨Z859,(R (R Z4735 u15 15) u78 78),(R (R Z7701 u46 46) u110 110),Z859⟩,⟨Z1762,(R Z5139 u86 86),Z1762,Z1762⟩,⟨(R u60 Z2677 60),(R Z5681 u109 109),(R u60 Z2677 60),(R u60 Z2677 60)⟩,⟨Z3649,Z6843,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,Z6934,(R u65 Z24 65)⟩,⟨(R Z964 u91 91),(R (R Z4759 u78 78) u86 86),Z7754,(R Z964 u91 91)⟩,⟨(R u4 Z1825 4),(R (R Z5171 u86 86) u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2732 53),Z5716,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z225,Z3882,(R (R Z7163 u46 46) u110 110),Z225⟩,⟨Z1169,(R (R Z4864 u78 78) u120 120),Z1169,Z1169⟩,⟨(R u111 Z2021 111),(R (R Z5317 u27 27) u91 91),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u121 Z2932 121),Z5852,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z436,(R (R Z4158 u86 86) u109 109),(R Z7422 u64 64),Z436⟩,⟨(R u60 (R u32 Z1412 32) 60),(R (R (R (R Z4958 u15 15) u27 27) u91 91) u109 109),(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,⟨(R u111 Z2221 111),(R (R (R Z5427 u27 27) u91 91) u120 120),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R Z3207 u110 110),(R (R Z6278 u46 46) u110 110),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z666,Z4546,Z7621,Z666⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5061 u86 86),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u111 Z2490 111),Z5540,(R u111 Z2490 111),(R u111 Z2490 111)⟩,⟨Z3471,(R (R Z6658 u46 46) u110 110),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3760,(R (R Z6997 u46 46) u110 110),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z999 68),(R Z4788 u78 78),(R Z7807 u64 64),(R u68 Z999 68)⟩,⟨(R u68 Z1862 68),(R (R Z5212 u27 27) u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2752 117),(R Z5748 u120 120),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z303 u15 15),(R (R (R Z3992 u27 27) u78 78) u91 91),(R Z7237 u64 64),(R Z303 u15 15)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z4888 u78 78),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2058,Z5352,Z2058,Z2058⟩,⟨(R u60 (R u57 Z2949 57) 60),Z6010,(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4230,(R Z7443 u64 64),(R (R Z518 u15 15) u27 27)⟩,⟨Z1475,(R Z4991 u15 15),Z1475,Z1475⟩,⟨Z2249,(R (R (R Z5460 u27 27) u91 91) u120 120),Z2249,Z2249⟩,⟨Z3259,Z6362,Z3259,Z3259⟩⟩,⟨⟨Z745,Z4599,(R Z7651 u64 64),Z745⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5086 u86 86),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2585,(R Z5560 u109 109),Z2585,Z2585⟩,⟨Z3540,Z6733,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3806,Z7058,(R u4 Z154 4)⟩,⟨(R u117 Z1062 117),(R (R (R Z4807 u27 27) u78 78) u91 91),(R (R (R Z7845 u46 46) u64 64) u110 110),(R u117 Z1062 117)⟩,⟨Z1928,(R Z5231 u120 120),Z1928,Z1928⟩,⟨Z2806,Z5782,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z341 4),(R Z4056 u15 15),Z7305,(R u4 Z341 4)⟩,⟨Z1290,(R (R Z4912 u15 15) u86 86),Z1290,Z1290⟩,⟨(R u121 Z2117 121),Z5373,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u60 (R u57 Z3001 57) 60),(R (R Z6086 u46 46) u110 110),(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4326 u27 27) u91 91),Z7474,(R u4 Z566 4)⟩,⟨(R u32 Z1504 32),(R Z5011 u15 15),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2293 u124 124),(R (R Z5480 u27 27) u91 91),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3352,Z6462,Z3352,Z3352⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),Z4686,Z7680,(R (R Z807 u78 78) u96 96)⟩,⟨Z1729,(R Z5106 u86 86),Z1729,Z1729⟩,⟨Z2658,Z5661,Z2658,Z2658⟩,⟨Z3616,(R Z6792 u64 64),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3860,(R (R Z7114 u46 46) u110 110),(R u68 Z173 68)⟩,⟨Z1130,(R Z4843 u78 78),Z1130,Z1130⟩,⟨(R Z1976 u110 110),(R Z5281 u120 120),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2848 117),(R Z5817 u109 109),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4108 u15 15) u120 120),(R (R Z7379 u46 46) u110 110),(R u68 Z379 68)⟩,⟨Z1325,(R Z4935 u15 15),Z1325,Z1325⟩,⟨Z2177,(R Z5399 u120 120),Z2177,Z2177⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6178,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z637,(R Z4408 u120 120),(R (R Z7518 u46 46) u110 110),Z637⟩,⟨Z1520,(R (R Z5034 u15 15) u109 109),Z1520,Z1520⟩,⟨(R u111 (R Z2448 u109 109) 111),(R (R Z5501 u27 27) u91 91),(R u111 (R Z2448 u109 109) 111),(R u111 (R Z2448 u109 109) 111)⟩,⟨Z3420,(R (R Z6518 u46 46) u110 110),Z3420,Z3420⟩⟩,⟨⟨Z885,(R (R Z4740 u15 15) u78 78),(R Z7711 u64 64),Z885⟩,⟨Z1771,(R Z5147 u86 86),Z1771,Z1771⟩,⟨(R u60 Z2684 60),Z5687,(R u60 Z2684 60),(R u60 Z2684 60)⟩,⟨Z3674,(R (R Z6865 u46 46) u110 110),Z3674,Z3674⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3684,(R Z6877 u64 64),(R u1 Z7 1)⟩,⟨(R Z913 u86 86),(R (R Z4745 u15 15) u78 78),(R Z7722 u64 64),(R Z913 u86 86)⟩,⟨Z1790,(R Z5155 u86 86),Z1790,Z1790⟩,⟨(R Z2716 u124 124),Z5697,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u1 Z186 1),Z3866,(R Z7127 u64 64),(R u1 Z186 1)⟩,⟨Z1143,(R Z4849 u78 78),Z1143,Z1143⟩,⟨Z2000,(R (R Z5288 u109 109) u120 120),Z2000,Z2000⟩,⟨(R Z2885 u64 64),(R Z5823 u109 109),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4119 u15 15),(R Z7391 u64 64),(R u1 Z398 1)⟩,⟨Z1330,(R Z4941 u15 15),Z1330,Z1330⟩,⟨(R Z2185 u110 110),Z5407,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6214,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4486,(R Z7556 u64 64),(R (R Z649 u78 78) u109 109)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),(R Z5041 u15 15),(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨Z2454,Z5521,Z2454,Z2454⟩,⟨Z3428,Z6550,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3729,(R Z6958 u64 64),(R u65 Z29 65)⟩,⟨Z970,(R (R Z4766 u78 78) u86 86),(R (R Z7764 u46 46) u110 110),Z970⟩,⟨(R u4 Z1834 4),(R (R Z5179 u86 86) u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2738 117),Z5724,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z244,(R Z3898 u15 15),Z7176,Z244⟩,⟨Z1177,(R Z4870 u78 78),Z1177,Z1177⟩,⟨Z2033,(R (R Z5325 u27 27) u91 91),Z2033,Z2033⟩,⟨(R u121 Z2938 121),(R Z5865 u120 120),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z462,(R Z4182 u86 86),Z7429,Z462⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R (R Z4964 u15 15) u27 27) u91 91),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u111 Z2228 111),(R (R Z5445 u27 27) u91 91),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R Z3233 u64 64),Z6302,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z733,Z4562,Z7635,Z733⟩,⟨(R u32 Z1608 32),(R Z5066 u86 86),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R Z2506 u110 110),Z5545,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3498,(R (R Z6673 u46 46) u110 110),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3776,(R Z7021 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4793 u78 78),(R Z7822 u64 64),(R u68 Z1010 68)⟩,⟨(R u53 Z1879 53),(R (R (R Z5218 u27 27) u91 91) u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2757 53),Z5760,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z323,(R Z4016 u78 78),(R (R Z7261 u46 46) u110 110),Z323⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R Z4896 u78 78),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2078,(R Z5359 u120 120),Z2078,Z2078⟩,⟨(R u57 Z2954 57),Z6034,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z545 u91 91),Z4250,Z7451,(R Z545 u91 91)⟩,⟨Z1485,(R Z4996 u15 15),Z1485,Z1485⟩,⟨(R u60 Z2261 60),(R (R Z5466 u27 27) u91 91),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R Z3314 u96 96) u120 120),Z6382,(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨(R u111 Z750 111),(R Z4626 u109 109),(R Z7659 u64 64),(R u111 Z750 111)⟩,⟨(R u1 Z1674 1),(R (R (R Z5092 u27 27) u86 86) u91 91),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2608,(R Z5568 u120 120),Z2608,Z2608⟩,⟨Z3568,Z6764,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3829,Z7072,(R u68 Z162 68)⟩,⟨Z1077,(R Z4815 u78 78),Z1077,Z1077⟩,⟨(R Z1949 u46 46),(R Z5254 u120 120),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2817 53),(R (R Z5792 u109 109) u120 120),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4077 u15 15),(R Z7342 u64 64),(R u4 Z352 4)⟩,⟨Z1302,(R (R Z4920 u15 15) u86 86),Z1302,Z1302⟩,⟨Z2136,Z5381,Z2136,Z2136⟩,⟨(R u121 Z3036 121),Z6114,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4346 u27 27) u91 91),Z7481,(R u68 Z583 68)⟩,⟨Z1509,(R Z5019 u15 15),Z1509,Z1509⟩,⟨(R Z2320 u46 46),(R (R (R Z5487 u27 27) u91 91) u109 109),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3373,(R (R Z6478 u46 46) u110 110),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z817 1),(R Z4714 u120 120),Z7688,(R u1 Z817 1)⟩,⟨Z1744,(R Z5114 u86 86),Z1744,Z1744⟩,⟨Z2665,Z5671,Z2665,Z2665⟩,⟨Z3635,(R (R Z6825 u46 46) u110 110),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3696,Z6886,(R u1 Z15 1)⟩,⟨Z917,(R (R Z4750 u15 15) u78 78),(R (R (R Z7729 u46 46) u64 64) u110 110),Z917⟩,⟨Z1813,(R (R Z5161 u86 86) u120 120),Z1813,Z1813⟩,⟨(R u53 Z2724 53),Z5707,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3875,(R Z7136 u64 64),(R u65 Z207 65)⟩,⟨Z1158,(R Z4853 u78 78),Z1158,Z1158⟩,⟨(R u111 Z2008 111),Z5296,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u57 Z2920 57),(R (R Z5834 u109 109) u120 120),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4126 u86 86),Z7400,(R u65 Z421 65)⟩,⟨Z1336,(R (R Z4948 u15 15) u120 120),Z1336,Z1336⟩,⟨Z2189,(R (R Z5420 u27 27) u91 91),Z2189,Z2189⟩,⟨(R (R Z3181 u46 46) u64 64),Z6242,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z654,Z4514,(R Z7577 u64 64),Z654⟩,⟨(R u32 Z1562 32),(R Z5050 u15 15),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z5528 u120 120),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3446,(R (R Z6614 u46 46) u110 110),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3737,Z6976,(R u65 Z33 65)⟩,⟨(R u4 Z980 4),(R Z4773 u78 78),Z7785,(R u4 Z980 4)⟩,⟨(R u68 Z1848 68),(R (R Z5193 u27 27) u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2742 117),Z5732,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z251,(R (R Z3978 u78 78) u86 86),Z7196,Z251⟩,⟨Z1181,(R (R Z4877 u78 78) u109 109),Z1181,Z1181⟩,⟨Z2046,Z5330,Z2046,Z2046⟩,⟨(R u121 Z2942 121),Z5970,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z482,Z4198,Z7434,Z482⟩,⟨Z1459,(R Z4970 u15 15),Z1459,Z1459⟩,⟨(R u111 Z2234 111),(R (R (R Z5450 u27 27) u91 91) u120 120),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u111 Z3243 111),Z6330,(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩,⟨⟨Z737,Z4571,Z7641,Z737⟩,⟨(R u32 Z1614 32),(R (R (R Z5073 u27 27) u86 86) u91 91),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5551 u109 109),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3505,(R (R (R Z6698 u46 46) u64 64) u110 110),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3783,(R (R (R Z7033 u46 46) u64 64) u110 110),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1016 68),(R (R (R Z4799 u27 27) u78 78) u91 91),(R Z7832 u64 64),(R u68 Z1016 68)⟩,⟨(R u117 Z1900 117),Z5224,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2761 53),Z5768,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z330,(R Z4028 u78 78),(R Z7282 u64 64),Z330⟩,⟨(R u121 Z1268 121),(R (R Z4904 u15 15) u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2082 u120 120),(R Z5365 u109 109),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2978 121),Z6050,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4290,(R (R Z7457 u46 46) u110 110),(R u4 Z554 4)⟩,⟨Z1497,(R Z5002 u15 15),Z1497,Z1497⟩,⟨Z2272,(R (R Z5471 u27 27) u91 91),Z2272,Z2272⟩,⟨Z3319,Z6418,Z3319,Z3319⟩⟩,⟨⟨(R u32 Z770 32),Z4650,(R (R Z7669 u46 46) u110 110),(R u32 Z770 32)⟩,⟨(R u65 Z1698 65),(R (R (R Z5096 u27 27) u86 86) u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,Z5576,Z2613,Z2613⟩,⟨Z3593,(R Z6778 u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3833,Z7080,(R u68 Z166 68)⟩,⟨Z1093,(R Z4820 u78 78),Z1093,Z1093⟩,⟨Z1966,Z5266,Z1966,Z1966⟩,⟨(R u53 Z2821 53),Z5800,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4085 u15 15),Z7356,(R u68 Z366 68)⟩,⟨Z1313,(R Z4925 u15 15),Z1313,Z1313⟩,⟨(R Z2157 u46 46),Z5388,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u60 Z3072 60),Z6142,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4362 u27 27) u91 91),(R Z7488 u64 64),(R u68 Z590 68)⟩,⟨(R u32 Z1513 32),(R Z5023 u15 15),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u111 Z2435 111),(R (R Z5492 u27 27) u91 91),(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3384,(R Z6491 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z845 65),Z4732,(R Z7696 u64 64),(R u65 Z845 65)⟩,⟨Z1755,(R (R Z5134 u86 86) u120 120),Z1755,Z1755⟩,⟨Z2670,Z5675,Z2670,Z2670⟩,⟨Z3644,(R (R Z6835 u46 46) u110 110),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3712,Z6902,(R u65 Z21 65)⟩,⟨(R Z942 u27 27),(R (R Z4756 u78 78) u86 86),(R Z7740 u64 64),(R Z942 u27 27)⟩,⟨Z1817,(R (R Z5166 u86 86) u109 109),Z1817,Z1817⟩,⟨(R u53 Z2728 53),Z5711,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3879,Z7158,(R u65 Z214 65)⟩,⟨Z1163,(R (R Z4860 u78 78) u109 109),Z1163,Z1163⟩,⟨Z2013,(R (R Z5313 u27 27) u91 91),Z2013,Z2013⟩,⟨(R u57 Z2928 57),(R Z5843 u120 120),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4142 u86 86),(R Z7410 u64 64),(R u65 Z428 65)⟩,⟨Z1340,(R (R (R Z4955 u15 15) u27 27) u91 91),Z1340,Z1340⟩,⟨Z2213,(R (R Z5424 u27 27) u91 91),Z2213,Z2213⟩,⟨Z3199,Z6266,Z3199,Z3199⟩⟩,⟨⟨Z660,Z4530,(R Z7604 u64 64),Z660⟩,⟨Z1595,(R Z5057 u86 86),Z1595,Z1595⟩,⟨(R u111 Z2487 111),(R Z5534 u109 109),(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3458,Z6646,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3756,(R (R Z6988 u46 46) u110 110),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z987 4),(R Z4779 u78 78),(R (R Z7792 u46 46) u110 110),(R u4 Z987 4)⟩,⟨(R u68 Z1857 68),(R Z5200 u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2748 117),Z5738,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R (R (R Z3989 u27 27) u78 78) u91 91),(R Z7201 u64 64),(R (R Z279 u78 78) u86 86)⟩,⟨(R u32 Z1191 32),(R (R Z4882 u78 78) u109 109),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2055,(R Z5336 u120 120),Z2055,Z2055⟩,⟨Z2946,Z5990,Z2946,Z2946⟩⟩,⟨⟨(R Z492 u78 78),Z4214,Z7439,(R Z492 u78 78)⟩,⟨Z1471,(R (R Z4975 u15 15) u120 120),Z1471,Z1471⟩,⟨Z2243,(R (R (R Z5456 u27 27) u91 91) u109 109),Z2243,Z2243⟩,⟨(R u111 Z3254 111),(R Z6346 u64 64),(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨(R u111 Z741 111),Z4582,Z7647,(R u111 Z741 111)⟩,⟨(R u32 Z1623 32),(R Z5079 u86 86),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2576,Z5557,Z2576,Z2576⟩,⟨Z3531,Z6719,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3789,Z7048,(R u4 Z151 4)⟩,⟨(R u53 Z1033 53),(R (R (R Z4804 u27 27) u78 78) u91 91),(R (R (R Z7839 u46 46) u64 64) u110 110),(R u53 Z1033 53)⟩,⟨(R u117 Z1913 117),Z5228,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2785 117),(R Z5775 u120 120),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4035 u78 78) u120 120),Z7296,(R u4 Z335 4)⟩,⟨(R u121 Z1280 121),(R (R Z4909 u15 15) u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2095 57),(R Z5369 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2982 121),Z6077,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4314 u27 27) u91 91),Z7469,(R u4 Z561 4)⟩,⟨(R u32 Z1501 32),(R Z5006 u15 15),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2290,(R (R Z5475 u27 27) u91 91),Z2290,Z2290⟩,⟨Z3339,(R (R Z6434 u46 46) u110 110),Z3339,Z3339⟩⟩,⟨⟨(R Z780 u15 15),Z4674,Z7676,(R Z780 u15 15)⟩,⟨Z1712,(R (R (R Z5101 u27 27) u86 86) u91 91),Z1712,Z1712⟩,⟨Z2645,Z5653,Z2645,Z2645⟩,⟨Z3613,Z6787,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3854,Z7107,(R u68 Z170 68)⟩,⟨Z1101,(R Z4838 u78 78),Z1101,Z1101⟩,⟨Z1973,(R Z5273 u120 120),Z1973,Z1973⟩,⟨(R u117 Z2845 117),Z5806,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4092 u15 15) u109 109),(R (R Z7366 u46 46) u110 110),(R u68 Z373 68)⟩,⟨Z1319,(R Z4930 u15 15),Z1319,Z1319⟩,⟨Z2166,(R (R Z5393 u109 109) u120 120),Z2166,Z2166⟩,⟨(R (R u60 Z3077 60) u64 64),Z6162,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z609,Z4394,Z7506,Z609⟩,⟨Z1517,(R Z5028 u15 15),Z1517,Z1517⟩,⟨(R u111 Z2445 111),(R (R Z5497 u27 27) u91 91),(R u111 Z2445 111),(R u111 Z2445 111)⟩,⟨Z3412,Z6513,Z3412,Z3412⟩⟩,⟨⟨Z864,(R (R (R (R Z4736 u15 15) u27 27) u78 78) u91 91),Z7703,Z864⟩,⟨Z1763,(R (R Z5140 u86 86) u109 109),Z1763,Z1763⟩,⟨(R u60 Z2680 60),(R (R Z5683 u109 109) u120 120),(R u60 Z2680 60),(R u60 Z2680 60)⟩,⟨Z3651,(R (R Z6844 u46 46) u110 110),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3719,Z6940,(R u65 Z25 65)⟩,⟨Z966,(R (R (R Z4760 u78 78) u86 86) u109 109),(R (R Z7755 u46 46) u110 110),Z966⟩,⟨(R u4 Z1827 4),(R Z5172 u86 86),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2734 53),(R Z5717 u109 109),(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨Z228,Z3883,(R Z7166 u64 64),Z228⟩,⟨Z1172,(R Z4866 u78 78),Z1172,Z1172⟩,⟨(R u111 Z2023 111),(R (R Z5318 u27 27) u91 91),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u121 Z2933 121),Z5855,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z440,(R Z4162 u86 86),Z7423,Z440⟩,⟨(R u60 (R u32 Z1413 32) 60),(R (R (R Z4959 u15 15) u27 27) u91 91),(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,⟨(R u111 Z2222 111),(R (R Z5429 u27 27) u91 91),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R Z3208 u110 110),(R (R Z6280 u46 46) u110 110),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z669,Z4549,(R Z7622 u64 64),Z669⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5062 u86 86),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2497,Z5541,Z2497,Z2497⟩,⟨Z3472,(R (R Z6659 u46 46) u110 110),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3761,(R Z7000 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4789 u78 78),(R Z7811 u64 64),(R u68 Z1002 68)⟩,⟨(R u68 Z1863 68),(R (R Z5213 u27 27) u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2753,(R Z5749 u120 120),Z2753,Z2753⟩⟩,⟨⟨Z304,(R Z3994 u78 78),(R (R Z7244 u46 46) u110 110),Z304⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R Z4889 u78 78),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨Z2060,Z5354,Z2060,Z2060⟩,⟨(R u60 (R u57 Z2950 57) 60),(R (R Z6014 u46 46) u110 110),(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨(R Z540 u91 91),Z4234,Z7444,(R Z540 u91 91)⟩,⟨Z1476,(R Z4992 u15 15),Z1476,Z1476⟩,⟨(R u60 Z2254 60),(R (R Z5462 u27 27) u91 91),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3293,Z6374,Z3293,Z3293⟩⟩,⟨⟨(R u111 Z746 111),Z4604,Z7654,(R u111 Z746 111)⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z5087 u86 86),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2598,(R (R Z5562 u109 109) u120 120),Z2598,Z2598⟩,⟨Z3550,Z6738,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3823,(R (R Z7064 u46 46) u110 110),(R u4 Z156 4)⟩,⟨(R u117 Z1064 117),(R (R (R Z4808 u27 27) u78 78) u91 91),(R (R (R Z7851 u46 46) u64 64) u110 110),(R u117 Z1064 117)⟩,⟨Z1931,Z5233,Z1931,Z1931⟩,⟨(R u53 Z2807 53),(R Z5784 u120 120),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4062 u15 15) u27 27) u91 91),(R Z7306 u64 64),(R u4 Z345 4)⟩,⟨Z1294,(R (R (R Z4913 u15 15) u86 86) u109 109),Z1294,Z1294⟩,⟨(R u121 Z2119 121),(R Z5374 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u60 (R u57 Z3002 57) 60),Z6094,(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4329 u27 27) u91 91),(R (R Z7475 u46 46) u110 110),(R u68 Z574 68)⟩,⟨Z1505,(R Z5012 u15 15),Z1505,Z1505⟩,⟨(R Z2294 u124 124),(R (R (R Z5481 u27 27) u91 91) u109 109),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3353,Z6466,Z3353,Z3353⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),Z4690,(R Z7681 u64 64),(R (R Z808 u78 78) u96 96)⟩,⟨Z1734,(R (R Z5107 u86 86) u109 109),Z1734,Z1734⟩,⟨Z2659,Z5662,Z2659,Z2659⟩,⟨Z3617,(R (R Z6802 u46 46) u110 110),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3861,(R Z7117 u64 64),(R u68 Z174 68)⟩,⟨Z1132,(R Z4844 u78 78),Z1132,Z1132⟩,⟨Z1977,Z5283,Z1977,Z1977⟩,⟨Z2878,(R Z5818 u109 109),Z2878,Z2878⟩⟩,⟨⟨Z387,(R Z4114 u15 15),Z7383,Z387⟩,⟨Z1326,(R Z4936 u15 15),Z1326,Z1326⟩,⟨Z2178,Z5401,Z2178,Z2178⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6182,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z639,Z4414,(R Z7521 u64 64),Z639⟩,⟨Z1533,(R (R Z5035 u15 15) u109 109),Z1533,Z1533⟩,⟨(R u111 (R Z2449 u109 109) 111),(R (R Z5502 u27 27) u91 91),(R u111 (R Z2449 u109 109) 111),(R u111 (R Z2449 u109 109) 111)⟩,⟨Z3422,Z6526,Z3422,Z3422⟩⟩,⟨⟨Z888,(R (R Z4741 u15 15) u78 78),(R (R Z7714 u46 46) u110 110),Z888⟩,⟨Z1782,(R Z5148 u86 86),Z1782,Z1782⟩,⟨Z2696,(R Z5689 u120 120),Z2696,Z2696⟩,⟨Z3675,Z6869,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3689,(R (R Z6879 u46 46) u110 110),(R u1 Z9 1)⟩,⟨Z914,(R (R Z4746 u15 15) u78 78),(R (R Z7723 u46 46) u110 110),Z914⟩,⟨Z1802,(R Z5156 u86 86),Z1802,Z1802⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z5698 u120 120),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z193 1),Z3868,Z7132,(R u1 Z193 1)⟩,⟨Z1151,(R Z4850 u78 78),Z1151,Z1151⟩,⟨(R Z2001 u47 47),(R Z5290 u109 109),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2914 57),(R (R Z5824 u109 109) u120 120),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4120 u15 15),(R (R Z7393 u46 46) u110 110),(R u1 Z404 1)⟩,⟨Z1331,(R Z4942 u15 15),Z1331,Z1331⟩,⟨Z2186,(R Z5408 u120 120),Z2186,Z2186⟩,⟨Z3158,(R (R Z6218 u46 46) u110 110),Z3158,Z3158⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4490,(R (R (R Z7563 u46 46) u64 64) u110 110),(R (R Z650 u78 78) u109 109)⟩,⟨Z1553,(R Z5042 u15 15),Z1553,Z1553⟩,⟨Z2472,Z5523,Z2472,Z2472⟩,⟨Z3430,(R (R Z6554 u46 46) u110 110),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3732,Z6964,(R u65 Z30 65)⟩,⟨(R u4 Z973 4),(R (R Z4767 u78 78) u86 86),(R (R (R Z7765 u46 46) u64 64) u110 110),(R u4 Z973 4)⟩,⟨(R u4 Z1836 4),(R Z5182 u86 86),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2739 117),(R Z5725 u109 109),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z248,Z3950,(R (R Z7184 u46 46) u110 110),Z248⟩,⟨Z1178,(R (R Z4872 u78 78) u120 120),Z1178,Z1178⟩,⟨Z2038,(R (R Z5326 u27 27) u91 91),Z2038,Z2038⟩,⟨(R u121 Z2939 121),Z5954,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z464,(R Z4186 u86 86),(R (R Z7430 u46 46) u110 110),Z464⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z4965 u15 15) u27 27) u91 91),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2230,(R (R (R Z5446 u27 27) u91 91) u109 109),Z2230,Z2230⟩,⟨(R (R Z3234 u47 47) u64 64),Z6306,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z734,Z4566,Z7637,Z734⟩,⟨(R u32 Z1609 32),(R (R Z5069 u86 86) u120 120),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5547 u120 120),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3500,(R (R Z6674 u46 46) u110 110),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3778,(R (R Z7023 u46 46) u110 110),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z4795 u78 78) u120 120),Z7825,(R u68 Z1012 68)⟩,⟨(R u53 Z1885 53),(R (R Z5220 u27 27) u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2758 53),(R (R Z5764 u109 109) u120 120),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z327,(R Z4025 u78 78),(R Z7264 u64 64),Z327⟩,⟨Z1235,(R (R Z4899 u78 78) u120 120),Z1235,Z1235⟩,⟨(R Z2079 u120 120),Z5362,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2955 57),Z6038,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z546,(R (R Z4254 u27 27) u91 91),(R Z7452 u64 64),Z546⟩,⟨Z1487,(R (R Z4998 u15 15) u120 120),Z1487,Z1487⟩,⟨Z2264,(R (R Z5467 u27 27) u91 91),Z2264,Z2264⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R Z6386 u46 46) u110 110),(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u111 Z751 111),(R (R Z4634 u109 109) u120 120),(R (R Z7663 u46 46) u110 110),(R u111 Z751 111)⟩,⟨(R u65 Z1689 65),(R (R (R Z5093 u27 27) u86 86) u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2609,Z5570,Z2609,Z2609⟩,⟨Z3570,Z6769,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3830,Z7076,(R u68 Z163 68)⟩,⟨Z1079,(R Z4816 u78 78),Z1079,Z1079⟩,⟨Z1954,Z5261,Z1954,Z1954⟩,⟨(R u53 Z2818 53),(R Z5795 u109 109),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4080 u15 15),Z7343,(R u4 Z353 4)⟩,⟨Z1305,(R Z4921 u15 15),Z1305,Z1305⟩,⟨Z2138,(R Z5382 u109 109),Z2138,Z2138⟩,⟨(R u121 Z3037 121),Z6118,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4350 u27 27) u91 91),(R Z7482 u64 64),(R u68 Z586 68)⟩,⟨Z1510,(R Z5020 u15 15),Z1510,Z1510⟩,⟨(R u111 Z2432 111),(R (R Z5488 u27 27) u91 91),(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3375,Z6486,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z819 1),(R Z4716 u120 120),Z7691,(R u1 Z819 1)⟩,⟨Z1746,(R Z5127 u86 86),Z1746,Z1746⟩,⟨Z2666,(R Z5672 u109 109),Z2666,Z2666⟩,⟨Z3637,Z6827,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3707,Z6895,(R u1 Z16 1)⟩,⟨(R Z938 u27 27),(R (R Z4752 u78 78) u86 86),(R Z7732 u64 64),(R Z938 u27 27)⟩,⟨Z1814,(R Z5163 u86 86),Z1814,Z1814⟩,⟨(R u53 Z2725 53),Z5708,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3876,(R (R Z7141 u46 46) u110 110),(R u65 Z208 65)⟩,⟨Z1160,(R Z4854 u78 78),Z1160,Z1160⟩,⟨Z2010,Z5302,Z2010,Z2010⟩,⟨(R u57 Z2921 57),Z5838,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4130 u27 27) u86 86) u91 91),Z7401,(R u65 Z422 65)⟩,⟨Z1337,(R Z4951 u15 15),Z1337,Z1337⟩,⟨Z2198,(R (R Z5421 u27 27) u91 91),Z2198,Z2198⟩,⟨(R (R Z3182 u46 46) u64 64),Z6246,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z655,Z4515,Z7586,Z655⟩,⟨Z1568,(R (R Z5052 u15 15) u120 120),Z1568,Z1568⟩,⟨(R (R Z2480 u46 46) u64 64),Z5531,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3451,Z6630,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3738,(R (R Z6978 u46 46) u110 110),(R u65 Z34 65)⟩,⟨(R u4 Z982 4),(R Z4775 u78 78),(R Z7786 u64 64),(R u4 Z982 4)⟩,⟨(R u68 Z1851 68),Z5194,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2744 117),Z5733,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z254,(R (R Z3979 u78 78) u86 86),Z7197,Z254⟩,⟨Z1182,(R (R Z4878 u78 78) u109 109),Z1182,Z1182⟩,⟨Z2050,Z5331,Z2050,Z2050⟩,⟨(R u121 Z2943 121),Z5974,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4206,Z7435,(R Z487 u78 78)⟩,⟨Z1464,(R (R Z4971 u15 15) u109 109),Z1464,Z1464⟩,⟨Z2235,(R (R Z5453 u27 27) u91 91),Z2235,Z2235⟩,⟨Z3244,(R (R Z6334 u46 46) u110 110),Z3244,Z3244⟩⟩,⟨⟨(R u111 Z738 111),(R Z4573 u120 120),(R Z7642 u64 64),(R u111 Z738 111)⟩,⟨(R u32 Z1617 32),(R Z5074 u86 86),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5552,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3527,(R (R (R Z6700 u46 46) u64 64) u110 110),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3784,(R Z7036 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1023,(R (R (R Z4801 u27 27) u78 78) u91 91),(R (R Z7833 u46 46) u110 110),Z1023⟩,⟨(R u117 Z1903 117),Z5225,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2762 53),Z5769,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z332,(R Z4031 u78 78),(R (R (R Z7289 u46 46) u64 64) u110 110),Z332⟩,⟨(R u121 Z1270 121),(R (R Z4905 u15 15) u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2083,Z5366,Z2083,Z2083⟩,⟨(R u121 Z2979 121),Z6054,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4291,(R Z7460 u64 64),(R u4 Z555 4)⟩,⟨Z1498,(R Z5003 u15 15),Z1498,Z1498⟩,⟨Z2279,(R (R Z5472 u27 27) u91 91),Z2279,Z2279⟩,⟨Z3331,Z6422,Z3331,Z3331⟩⟩,⟨⟨(R u32 Z774 32),(R Z4658 u120 120),(R Z7672 u64 64),(R u32 Z774 32)⟩,⟨(R u65 Z1700 65),(R (R (R Z5097 u27 27) u86 86) u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2623,(R Z5582 u120 120),Z2623,Z2623⟩,⟨Z3594,Z6781,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3835,(R Z7081 u64 64),(R u68 Z167 68)⟩,⟨Z1097,(R (R Z4822 u78 78) u120 120),Z1097,Z1097⟩,⟨Z1969,Z5267,Z1969,Z1969⟩,⟨(R u53 Z2822 53),Z5801,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4087 u15 15),Z7357,(R u68 Z367 68)⟩,⟨Z1314,(R Z4927 u15 15),Z1314,Z1314⟩,⟨(R Z2159 u46 46),Z5389,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R u60 Z3073 60) u64 64),Z6146,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4366 u27 27) u91 91),Z7495,(R u68 Z592 68)⟩,⟨(R u32 Z1514 32),(R Z5024 u15 15),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u111 Z2436 111),(R (R Z5493 u27 27) u91 91),(R u111 Z2436 111),(R u111 Z2436 111)⟩,⟨Z3385,(R Z6492 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4733 u15 15) u78 78) u86 86),Z7699,(R u65 Z849 65)⟩,⟨Z1760,(R Z5137 u86 86),Z1760,Z1760⟩,⟨(R u60 Z2671 60),(R Z5676 u120 120),(R u60 Z2671 60),(R u60 Z2671 60)⟩,⟨Z3645,(R Z6838 u64 64),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,(R Z6916 u64 64),(R u65 Z22 65)⟩,⟨Z944,(R (R Z4757 u78 78) u86 86),(R (R Z7744 u46 46) u110 110),Z944⟩,⟨Z1818,(R (R Z5167 u86 86) u109 109),Z1818,Z1818⟩,⟨(R u53 Z2729 53),(R Z5713 u120 120),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3880,(R (R Z7159 u46 46) u110 110),(R u65 Z218 65)⟩,⟨Z1165,(R Z4862 u78 78),Z1165,Z1165⟩,⟨(R u111 Z2014 111),(R (R Z5315 u27 27) u91 91),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u57 Z2929 57),(R Z5848 u120 120),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4150 u86 86),Z7411,(R u65 Z430 65)⟩,⟨Z1394,(R (R (R Z4956 u15 15) u27 27) u91 91),Z1394,Z1394⟩,⟨(R u111 Z2216 111),(R (R Z5425 u27 27) u91 91),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R Z3205 u110 110),Z6270,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z663,(R Z4538 u120 120),(R Z7617 u64 64),Z663⟩,⟨Z1599,(R (R (R Z5058 u27 27) u86 86) u91 91),Z1599,Z1599⟩,⟨(R u111 Z2488 111),Z5535,(R u111 Z2488 111),(R u111 Z2488 111)⟩,⟨Z3469,Z6654,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3758,(R Z6991 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z989 4),(R (R (R Z4784 u27 27) u78 78) u91 91),(R (R (R Z7793 u46 46) u64 64) u110 110),(R u4 Z989 4)⟩,⟨(R u68 Z1859 68),Z5207,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2749 117),(R Z5739 u120 120),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R (R Z3990 u27 27) u78 78) u91 91),Z7215,(R (R Z280 u78 78) u86 86)⟩,⟨(R u32 Z1197 32),(R (R Z4885 u78 78) u120 120),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2056,Z5338,Z2056,Z2056⟩,⟨(R u60 (R u57 Z2947 57) 60),Z6002,(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4220,(R (R Z7440 u46 46) u110 110),(R (R Z514 u15 15) u27 27)⟩,⟨Z1472,(R Z4977 u15 15),Z1472,Z1472⟩,⟨(R u60 Z2245 60),(R (R Z5457 u27 27) u91 91),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u111 Z3256 111),(R Z6348 u64 64),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨Z742,(R Z4590 u109 109),(R (R Z7648 u46 46) u110 110),Z742⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z5080 u86 86) u109 109),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2581,Z5558,Z2581,Z2581⟩,⟨Z3533,Z6725,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3801,Z7053,(R u4 Z152 4)⟩,⟨(R u53 Z1038 53),(R (R (R (R Z4805 u27 27) u78 78) u91 91) u109 109),(R Z7842 u64 64),(R u53 Z1038 53)⟩,⟨(R Z1919 u109 109),Z5229,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2787 117),Z5778,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4046 u78 78),Z7297,(R u4 Z339 4)⟩,⟨(R Z1282 u91 91),(R (R Z4910 u15 15) u86 86),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u57 Z2100 57),Z5371,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2999,Z6078,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4315 u27 27) u91 91),(R (R Z7470 u46 46) u110 110),(R u4 Z563 4)⟩,⟨(R u32 Z1502 32),(R (R Z5008 u15 15) u120 120),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R Z2291 u124 124),(R (R (R Z5477 u27 27) u91 91) u120 120),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3341,Z6442,Z3341,Z3341⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z4676,(R Z7677 u64 64),(R (R Z805 u78 78) u96 96)⟩,⟨Z1720,(R Z5104 u86 86),Z1720,Z1720⟩,⟨Z2648,Z5654,Z2648,Z2648⟩,⟨Z3614,(R (R Z6789 u46 46) u110 110),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3858,Z7109,(R u68 Z171 68)⟩,⟨Z1102,(R (R Z4841 u78 78) u109 109),Z1102,Z1102⟩,⟨(R Z1974 u110 110),Z5275,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2846 117),(R Z5813 u120 120),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4104 u15 15),(R Z7369 u64 64),(R u68 Z377 68)⟩,⟨Z1320,(R Z4931 u15 15),Z1320,Z1320⟩,⟨Z2171,(R Z5395 u109 109),Z2171,Z2171⟩,⟨(R (R u60 Z3078 60) u64 64),Z6170,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z619,Z4398,Z7510,Z619⟩,⟨Z1518,(R (R Z5029 u15 15) u109 109),Z1518,Z1518⟩,⟨(R u111 Z2446 111),(R (R Z5498 u27 27) u91 91),(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨Z3413,Z6514,Z3413,Z3413⟩⟩,⟨⟨Z879,(R (R Z4737 u15 15) u78 78),(R Z7704 u64 64),Z879⟩,⟨Z1764,(R Z5141 u86 86),Z1764,Z1764⟩,⟨(R u60 Z2681 60),(R Z5685 u109 109),(R u60 Z2681 60),(R u60 Z2681 60)⟩,⟨Z3671,(R (R Z6852 u46 46) u110 110),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3722,(R (R Z6942 u46 46) u110 110),(R u65 Z26 65)⟩,⟨(R Z967 u91 91),(R (R Z4761 u78 78) u86 86),(R Z7758 u64 64),(R Z967 u91 91)⟩,⟨(R u4 Z1828 4),(R (R Z5174 u86 86) u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2735 53),Z5718,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z238,Z3884,(R (R Z7168 u46 46) u110 110),Z238⟩,⟨Z1174,(R Z4867 u78 78),Z1174,Z1174⟩,⟨Z2026,(R (R (R Z5319 u27 27) u91 91) u109 109),Z2026,Z2026⟩,⟨(R u121 Z2934 121),Z5856,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z450,(R Z4166 u86 86),Z7424,Z450⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R (R Z4960 u15 15) u27 27) u91 91),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2223,(R (R Z5430 u27 27) u91 91),Z2223,Z2223⟩,⟨(R Z3209 u110 110),Z6286,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R Z675 u46 46),Z4551,(R (R (R Z7629 u46 46) u64 64) u110 110),(R Z675 u46 46)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5063 u86 86),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2498,Z5542,Z2498,Z2498⟩,⟨Z3475,Z6666,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3762,(R (R Z7005 u46 46) u110 110),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4790 u78 78),(R (R Z7813 u46 46) u110 110),(R u68 Z1004 68)⟩,⟨(R u68 Z1864 68),(R (R (R Z5214 u27 27) u91 91) u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2754 53),Z5754,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z310,(R Z4009 u78 78),(R Z7247 u64 64),Z310⟩,⟨(R (R Z1231 u86 86) u120 120),(R (R Z4890 u78 78) u120 120),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨Z2067,(R Z5355 u109 109),Z2067,Z2067⟩,⟨(R u57 Z2951 57),(R (R Z6016 u46 46) u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z541,(R Z4238 u120 120),Z7447,Z541⟩,⟨Z1478,(R Z4993 u15 15),Z1478,Z1478⟩,⟨(R u60 Z2256 60),(R (R Z5463 u27 27) u91 91),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R Z3311 u120 120) u124 124),Z6377,(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨(R u111 Z747 111),(R Z4606 u120 120),Z7655,(R u111 Z747 111)⟩,⟨(R u1 Z1663 1),(R (R (R Z5088 u27 27) u86 86) u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2600,(R Z5564 u109 109),Z2600,Z2600⟩,⟨Z3563,(R (R Z6744 u46 46) u110 110),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3826,(R Z7067 u64 64),(R u4 Z158 4)⟩,⟨(R u117 Z1065 117),(R (R (R (R Z4809 u27 27) u78 78) u91 91) u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1937,Z5234,Z1937,Z1937⟩,⟨(R u53 Z2808 53),(R Z5785 u120 120),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4064 u15 15) u27 27) u91 91),(R (R Z7316 u46 46) u110 110),(R u4 Z346 4)⟩,⟨Z1296,(R (R Z4914 u15 15) u86 86),Z1296,Z1296⟩,⟨(R u121 Z2123 121),Z5375,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3010 57),(R Z6098 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4330 u27 27) u91 91),Z7477,(R u68 Z577 68)⟩,⟨Z1506,(R Z5014 u15 15),Z1506,Z1506⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R (R Z5482 u27 27) u91 91) u109 109),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3355,Z6469,Z3355,Z3355⟩⟩,⟨⟨(R Z809 u96 96),Z4692,(R (R Z7683 u46 46) u110 110),(R Z809 u96 96)⟩,⟨Z1735,(R Z5108 u86 86),Z1735,Z1735⟩,⟨Z2660,Z5663,Z2660,Z2660⟩,⟨Z3619,(R (R Z6814 u46 46) u110 110),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z175,Z3862,Z7118,Z175⟩,⟨Z1134,(R (R Z4845 u78 78) u120 120),Z1134,Z1134⟩,⟨Z1978,Z5284,Z1978,Z1978⟩,⟨(R Z2880 u64 64),(R (R Z5819 u109 109) u120 120),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4116 u15 15),(R (R Z7384 u46 46) u110 110),(R u1 Z389 1)⟩,⟨Z1327,(R (R (R Z4937 u15 15) u27 27) u91 91),Z1327,Z1327⟩,⟨Z2182,Z5402,Z2182,Z2182⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6186,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z646 u78 78),Z4416,(R (R Z7527 u46 46) u110 110),(R Z646 u78 78)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),(R Z5036 u15 15),(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨(R u111 (R Z2450 u109 109) 111),(R (R (R Z5504 u27 27) u91 91) u120 120),(R u111 (R Z2450 u109 109) 111),(R u111 (R Z2450 u109 109) 111)⟩,⟨Z3424,(R Z6529 u64 64),Z3424,Z3424⟩⟩,⟨⟨Z894,(R (R Z4742 u15 15) u78 78),(R Z7717 u64 64),Z894⟩,⟨Z1787,(R (R Z5149 u86 86) u109 109),Z1787,Z1787⟩,⟨(R (R Z2713 u120 120) u124 124),Z5692,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,⟨Z3677,(R (R Z6870 u46 46) u110 110),Z3677,Z3677⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33842 ok33842)
