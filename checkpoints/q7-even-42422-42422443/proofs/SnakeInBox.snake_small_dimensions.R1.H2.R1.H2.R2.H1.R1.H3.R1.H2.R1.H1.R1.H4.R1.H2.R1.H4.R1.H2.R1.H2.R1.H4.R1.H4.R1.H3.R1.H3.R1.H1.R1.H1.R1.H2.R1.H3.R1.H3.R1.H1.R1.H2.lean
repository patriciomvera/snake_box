import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s32705 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3408225) (lf 8560118009296671146032) (lf 155655)) (node (lf 3288670245) (lf 1135030259721961500) (lf 3288670245) (lf 3288670245)) (node (lf 1679437) (lf 8486529217773582450784) (lf 1679437) (lf 1679437)) (node (lf 16980484325) (lf 6493920524759159963662) (lf 16980484325) (lf 16980484325))) (node (node (lf 1812045835) (lf 112159112134684) (lf 1153035867104346182) (lf 1812045835)) (node (lf 26941189349415) (lf 139649654702126) (lf 26941189349415) (lf 26941189349415)) (node (lf 1794259) (lf 140754333892628) (lf 1794259) (lf 1794259)) (node (lf 7986798679) (lf 1153009475469443092) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812111379) (lf 14362386518) (lf 1812111379) (lf 1812111379)) (node (lf 31339772796951) (lf 126456320278586) (lf 31339772796951) (lf 31339772796951)) (node (lf 17114603739) (lf 1022420481317765168) (lf 17114603739) (lf 17114603739)) (node (lf 9445881521099734106302) (lf 7674701301061115166742) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 33537050976269) (lf 11543085084) (lf 33537050976269) (lf 33537050976269)) (node (lf 55530505183301) (lf 14630649946) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870068535266394278) (lf 6936642381429482881036) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457327) (lf 1153022670414479392) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1204363) (lf 3359083) (lf 1153040263674527792) (lf 1204363)) (node (lf 1400875) (lf 1008900880973873196) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 1144040757645934694) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735087) (lf 7674566188674247294990) (lf 8523735087) (lf 8523735087))) (node (node (lf 81000834017446539126980612) (lf 11543814188) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 96218744414351) (lf 8486511175887282241582) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761367) (lf 1022407285701640218) (lf 1761367) (lf 1761367)) (node (lf 13872496543862660726840) (lf 1153022669609173012) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1220755) (lf 1106032) (lf 1220755) (lf 1220755)) (node (lf 16711622825) (lf 8043744288718243676218) (lf 16711622825) (lf 16711622825)) (node (lf 2089175) (lf 1044959920468590648) (lf 2089175) (lf 2089175)) (node (lf 3178761) (lf 87971265249306) (lf 3178761) (lf 3178761))) (node (node (lf 1564823) (lf 113254932594716) (lf 1564823) (lf 1564823)) (node (lf 98531217821732469624815622) (lf 136354877866086) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751488355205353373736) (lf 7674539165976971395084) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3473723) (lf 118757993938976) (lf 3473723) (lf 3473723)))) (node (node (node (lf 122887) (lf 3375481) (lf 127555697705016) (lf 122887)) (node (lf 26941055131661) (lf 126455380754476) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893197967) (lf 1022435872064864268) (lf 13893197967) (lf 13893197967)) (node (lf 958563) (lf 103363622961166) (lf 958563) (lf 958563))) (node (node (lf 9961593105863866925062) (lf 102263507337270) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 97318524526761) (lf 15435874358) (lf 97318524526761) (lf 97318524526761)) (node (lf 135804116066455) (lf 1022418281220735008) (lf 135804116066455) (lf 135804116066455)) (node (lf 1024123) (lf 17181081620) (lf 1024123) (lf 1024123))) (node (node (lf 5972959257) (lf 1135019265209892940) (lf 5972959257) (lf 5972959257)) (node (lf 9224227824150620029082) (lf 1144016568390123578) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345441441) (lf 15235317828) (lf 141302345441441) (lf 141302345441441)) (node (lf 3178773) (lf 101165404979226) (lf 3178773) (lf 3178773))) (node (node (lf 12013854883) (lf 1144016568389681180) (lf 12013854883) (lf 12013854883)) (node (lf 5973286981) (lf 9371954907919625748556) (lf 5973286981) (lf 5973286981)) (node (lf 909387) (lf 7674593209172499939340) (lf 909387) (lf 909387)) (node (lf 3342663) (lf 107763145932836) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1253511) (lf 3408255) (lf 107764890763326) (lf 1253511)) (node (lf 97318390243469) (lf 95665028251694) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553901350691461298454544) (lf 1022435872199081998) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2056371) (lf 82473304375316) (lf 2056371) (lf 2056371))) (node (node (lf 3288604689) (lf 12482723845) (lf 3288604689) (lf 3288604689)) (node (lf 12550824083) (lf 1144034160575987766) (lf 12550824083) (lf 12550824083)) (node (lf 15101272265) (lf 1022435873675477028) (lf 15101272265) (lf 15101272265)) (node (lf 140754468946156) (lf 6936723451720333836310) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 14698111123) (lf 1135026961791287386) (lf 14698111123) (lf 14698111123)) (node (lf 69823216705591) (lf 126457662455886) (lf 69823216705591) (lf 69823216705591)) (node (lf 128108474179749) (lf 15571116136) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244321) (lf 17181130778) (lf 3244321) (lf 3244321))) (node (node (lf 88858040197222780681601030) (lf 1026933971449659420) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663051) (lf 9372062995410194464846) (lf 1663051) (lf 1663051)) (node (lf 1859755) (lf 1153024868095590412) (lf 1859755) (lf 1859755)) (node (lf 3359063) (lf 103365233573926) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 286731) (lf 3375461) (lf 103365904662576) (lf 286731)) (node (lf 7046832169) (lf 1117018059967332380) (lf 7046832169) (lf 7046832169)) (node (lf 100344827885064449117683724) (lf 1035951067114553440) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16980484269) (lf 5903633721598635327502) (lf 16980484269) (lf 16980484269))) (node (node (lf 11476770955) (lf 119852807454725) (lf 8560262142076933308496) (lf 11476770955)) (node (lf 34637904994319) (lf 8043708253324154880046) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430134419) (lf 1022408384944848918) (lf 14430134419) (lf 14430134419)) (node (lf 16712130791) (lf 6789149498030877360148) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013707411) (lf 15033171973) (lf 12013707411) (lf 12013707411)) (node (lf 34638307680279) (lf 139650460008506) (lf 34638307680279) (lf 34638307680279)) (node (lf 1843415) (lf 1022435874480783408) (lf 1843415) (lf 1843415)) (node (lf 141304224751841) (lf 107762206408726) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 1319067) (lf 94565516541980) (lf 1319067) (lf 1319067)) (node (lf 13758931139) (lf 125359358771296) (lf 13758931139) (lf 13758931139)) (node (lf 62129454243941) (lf 8559955859918876213260) (lf 62129454243941) (lf 62129454243941)) (node (lf 3260721) (lf 104464342564896) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597587) (lf 3539307) (lf 103366441533496) (lf 1597587)) (node (lf 3959775243) (lf 7527109346167288709164) (lf 3959775243) (lf 3959775243)) (node (lf 1695823) (lf 1022398488668962828) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 7674593210272011567118) (lf 16040911023) (lf 16040911023))) (node (node (lf 112711552835723) (lf 981879285692973100) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781442908838841073806) (lf 9298194936729743179822) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12618104419007622332438) (lf 1022420479841370138) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 136905775456473) (lf 8560136008302017871892) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 84023517546404981246148614) (lf 16912449543) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638710399019) (lf 9150548933142830039098) (lf 34638710399019) (lf 34638710399019)) (node (lf 53332287299617) (lf 1022435875286089788) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293449) (lf 1153011674895384602) (lf 3293449) (lf 3293449))) (node (node (lf 53328528777241) (lf 125351036895260) (lf 53328528777241) (lf 53328528777241)) (node (lf 127008023044291) (lf 16912449648) (lf 127008023044291) (lf 127008023044291)) (node (lf 136904835899593) (lf 6493974566855176880140) (lf 136904835899593) (lf 136904835899593)) (node (lf 3309887) (lf 6494001601647080685604) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1171591) (lf 3473785) (lf 7674701321951836094524) (lf 1171591)) (node (lf 33538124849165) (lf 139649520484396) (lf 33538124849165) (lf 33538124849165)) (node (lf 1712209) (lf 140752723214348) (lf 1712209) (lf 1712209)) (node (lf 974931) (lf 1153030365788028942) (lf 974931) (lf 974931))) (node (node (lf 11745222795) (lf 112159112134710) (lf 11745222795) (lf 11745222795)) (node (lf 797232803100295312) (lf 17046683702) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 66526963769431) (lf 1022431475360464928) (lf 66526963769431) (lf 66526963769431)) (node (lf 2072827) (lf 84672461881366) (lf 2072827) (lf 2072827))) (node (node (lf 12416393367) (lf 1008923973201428566) (lf 12416393367) (lf 12416393367)) (node (lf 1548349) (lf 119860458373196) (lf 1548349) (lf 1548349)) (node (lf 827491) (lf 1022435875957178438) (lf 827491) (lf 827491)) (node (lf 3293461) (lf 103364428267546) (lf 3293461) (lf 3293461))) (node (node (lf 88255274378863047984037892) (lf 14630469660) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047159881) (lf 9150621000632472748108) (lf 7047159881) (lf 7047159881)) (node (lf 614443) (lf 7674638245168773726220) (lf 614443) (lf 614443)) (node (lf 3490125) (lf 6789194543922755797030) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1253509) (lf 3539327) (lf 114361960628286) (lf 1253509)) (node (lf 130304007577741) (lf 8264979110216524578862) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858316945) (lf 140754333843470) (lf 114912858316945) (lf 114912858316945)) (node (lf 1126035161941164210) (lf 6936669407425293664276) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10805715087) (lf 918836587491065914) (lf 10805715087) (lf 10805715087)) (node (lf 12685041829) (lf 1035953265466703926) (lf 12685041829) (lf 12685041829)) (node (lf 16711884953) (lf 1022413883576811558) (lf 16711884953) (lf 16711884953)) (node (lf 2089087) (lf 1153012774138593302) (lf 2089087) (lf 2089087))) (node (node (lf 120409073868947) (lf 1144037459715145824) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819325103) (lf 139651802185806) (lf 12819325103) (lf 12819325103)) (node (lf 1062975421309026468) (lf 140754334580840) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3195173) (lf 7674593220167616217120) (lf 3195173) (lf 3195173))) (node (node (lf 96218610196643) (lf 1008923970718318620) (lf 96218610196643) (lf 96218610196643)) (node (lf 6107521091) (lf 9298167937122211463254) (lf 6107521091) (lf 6107521091)) (node (lf 9224444023323630321834) (lf 7674728317161321299980) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3227993) (lf 1153025969352065062) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506533) (lf 104465416306736) (lf 77978150488493595035746308)) (node (lf 12416524455) (lf 1144040757645852700) (lf 12416524455) (lf 12416524455)) (node (lf 114912724082885) (lf 1144037459111051360) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584211047) (lf 7305586271203111387150) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624270987) (lf 125353386082332) (lf 1153049061915164752) (lf 13624270987)) (node (lf 105015240155307) (lf 9371873826633658515502) (lf 105015240155307) (lf 105015240155307)) (node (lf 14564352149) (lf 1022425977131155478) (lf 14564352149) (lf 14564352149)) (node (lf 16577781975) (lf 7010555462912068419604) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161207443) (lf 15301910628) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 8265060181606887161914) (lf 1515577) (lf 1515577)) (node (lf 14698602703) (lf 140752723509296) (lf 14698602703) (lf 14698602703)) (node (lf 141304291885280) (lf 8560226081394077073430) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 1319055) (lf 927837185984806940) (lf 1319055) (lf 1319055)) (node (lf 15369576645) (lf 138553498501216) (lf 15369576645) (lf 15369576645)) (node (lf 62129454243881) (lf 6936651388628737638412) (lf 62129454243881) (lf 62129454243881)) (node (lf 3178809) (lf 107762877497376) (lf 3178809) (lf 3178809)))) (node (node (node (lf 172037) (lf 3441009) (lf 1153025970560024632) (lf 172037)) (node (lf 11611234443) (lf 837764096207568940) (lf 11611234443) (lf 11611234443)) (node (lf 12322920481182758551566) (lf 1022407284762116108) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1144045712428351662) (lf 6936768483318561112078) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 7527046280383705464964) (lf 11678031918) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450033) (lf 1008908577555300406) (lf 1450033) (lf 1450033)) (node (lf 14564384919) (lf 15234973722) (lf 14564384919) (lf 14564384919)) (node (lf 141303956185273) (lf 1153025968144105492) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1677910037) (lf 17046683655) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124558541550600218) (lf 981886980865081402) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101272273) (lf 1044959920737026108) (lf 15101272273) (lf 15101272273)) (node (lf 3244301) (lf 6936768489915630878746) (lf 3244301) (lf 3244301))) (node (node (lf 1297089471455625232) (lf 138546787041308) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 8486466157489772093574) (lf 139654889193596) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1049465172316979368) (lf 8560009903114404757516) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3227973) (lf 96768029491236) (lf 3227973) (lf 3227973)))) (node (node (node (lf 139271) (lf 3391869) (lf 7674737350748855124028) (lf 139271)) (node (lf 90673421238059478307602444) (lf 981879284283686956) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 62128917192783) (lf 1022401787338113038) (lf 62128917192783) (lf 62128917192783)) (node (lf 679987) (lf 1153040261392826382) (lf 679987) (lf 679987))) (node (node (lf 1187857) (lf 119855827861558) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 1135020364117164086) (lf 1466419) (lf 1466419)) (node (lf 12691900403601495359512) (lf 1044959918857977888) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2072701) (lf 6789122477532624715798) (lf 2072701) (lf 2072701))) (node (node (lf 14563877013) (lf 1117010364258517078) (lf 14563877013) (lf 14563877013)) (node (lf 68723570745373) (lf 13691125836) (lf 68723570745373) (lf 68723570745373)) (node (lf 1859779) (lf 1022435876628267088) (lf 1859779) (lf 1859779)) (node (lf 3227927) (lf 1153025968546758682) (lf 3227927) (lf 3227927))) (node (node (lf 125905692565667) (lf 917532) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638012103) (lf 9371927887421373104206) (lf 15638012103) (lf 15638012103)) (node (lf 2056429) (lf 7010591487311040937996) (lf 2056429) (lf 2056429)) (node (lf 3440975) (lf 1153018272770555942) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1384593) (lf 126452897726469) (lf 17181425726) (lf 1384593)) (node (lf 130304812884109) (lf 117659421818926) (lf 130304812884109) (lf 130304812884109)) (node (lf 8265082710607389065360) (lf 1022408384810631188) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023543) (lf 1153006176934510612) (lf 2023543) (lf 2023543))) (node (node (lf 11879456909) (lf 102263641997370) (lf 11879456909) (lf 11879456909)) (node (lf 12685090965) (lf 139646433361974) (lf 12685090965) (lf 12685090965)) (node (lf 1558312547387064346) (lf 1022424878693253158) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 1720444884832075838) (lf 1153018271696814102) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 18143888236557) (lf 1117018060839911524) (lf 18143888236557) (lf 18143888236557)) (node (lf 139650796044462) (lf 126458199326806) (lf 139650796044462) (lf 139650796044462)) (node (lf 108203214782563847118798886) (lf 7010402336126691033100) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162407) (lf 6936768493214165762080) (lf 3162407) (lf 3162407))) (node (node (lf 1035920284480454790) (lf 1144031961552699420) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14698520779) (lf 9372062999808240975958) (lf 14698520779) (lf 14698520779)) (node (lf 7584194637) (lf 8560226075896518934540) (lf 7584194637) (lf 7584194637)) (node (lf 3359067) (lf 1153035864956862502) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597573) (lf 3457383) (lf 114361021104176) (lf 1597573)) (node (lf 15637749925) (lf 1144052852273938460) (lf 15637749925) (lf 15637749925)) (node (lf 130306155323533) (lf 9371981942711529554020) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735143) (lf 7010456380421731205134) (lf 8523735143) (lf 8523735143))) (node (node (lf 1155085) (lf 136347495137285) (lf 1155085) (lf 1155085)) (node (lf 131403519221927) (lf 8486484154289517969454) (lf 131403519221927) (lf 131403519221927)) (node (lf 14497235092) (lf 16845553686) (lf 14497235092) (lf 14497235092)) (node (lf 13872496543863466164312) (lf 7010591491709087449108) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10182728842672787832836) (lf 15436144742) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1405189058262908952) (lf 8043708259921224646714) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1794255) (lf 1022431476971077688) (lf 1794255) (lf 1794255)) (node (lf 3227907) (lf 17181098006) (lf 3227907) (lf 3227907))) (node (node (lf 1269903) (lf 1035923578652311580) (lf 1269903) (lf 1269903)) (node (lf 47834058006599) (lf 136354743648356) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454227497) (lf 1153003977374351372) (lf 62129454227497) (lf 62129454227497)) (node (lf 3309881) (lf 8560181050895361425440) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1220741) (lf 3539313) (lf 8560226100085774745656) (lf 1220741)) (node (lf 12550758563) (lf 117659287601196) (lf 12550758563) (lf 12550758563)) (node (lf 114912858267791) (lf 1022420478901846028) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312605488510992464) (lf 7305739393590442262542) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9961448974183116652550) (lf 963865986829303854) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11215841098488869093392) (lf 14362001462) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 118211661586583) (lf 140754333941786) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410315186360) (lf 114359142055956) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 2214797333) (lf 981896877879017548) (lf 2214797333) (lf 2214797333)) (node (lf 105016045559963) (lf 9298167921729048674362) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101206689) (lf 15235268670) (lf 15101206689) (lf 15101206689)) (node (lf 3211535) (lf 1153018271965249562) (lf 3211535) (lf 3211535))) (node (node (lf 11208532131) (lf 1008908577555300380) (lf 11208532131) (lf 11208532131)) (node (lf 5436416071) (lf 981896876469731404) (lf 5436416071) (lf 5436416071)) (node (lf 909421) (lf 90169349013516) (lf 909421) (lf 909421)) (node (lf 3162439) (lf 103365099356196) (lf 3162439) (lf 3162439)))) (node (node (node (lf 335889) (lf 3506557) (lf 1153035866433257532) (lf 335889)) (node (lf 103915460059301) (lf 9372062976718496792620) (lf 103915460059301) (lf 103915460059301)) (node (lf 62127843418129) (lf 1022413881966198798) (lf 62127843418129) (lf 62127843418129)) (node (lf 2023635) (lf 6124994653782087483412) (lf 2023635) (lf 2023635))) (node (node (lf 5435957263) (lf 136348368306230) (lf 5435957263) (lf 5435957263)) (node (lf 1532083) (lf 1035945568885194806) (lf 1532083) (lf 1532083)) (node (lf 14564384969) (lf 1022413883442593828) (lf 14564384969) (lf 14564384969)) (node (lf 1711436586065756220) (lf 8560009908611962896406) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1269787) (lf 1008926172358901850) (lf 1269787) (lf 1269787)) (node (lf 16980091053) (lf 117661569302606) (lf 16980091053) (lf 16980091053)) (node (lf 107598678076773038304280644) (lf 140752723771472) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3490077) (lf 1153035864151556122) (lf 3490077) (lf 3490077))) (node (node (lf 15369347237) (lf 927853678659469340) (lf 15369347237) (lf 15369347237)) (node (lf 14564335817) (lf 9298167932724164952142) (lf 14564335817) (lf 14564335817)) (node (lf 2056431) (lf 7010609501709550452748) (lf 2056431) (lf 2056431)) (node (lf 3211601) (lf 8560118003799113007142) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1646761) (lf 229381) (lf 8560181070686570725444) (lf 1646761)) (node (lf 8707709976289488486540) (lf 126455514972206) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1008921229187940496) (lf 1022431474555158548) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8121147447) (lf 7674566191972782178324) (lf 8121147447) (lf 8121147447))) (node (node (lf 14027202705) (lf 13825064965) (lf 14027202705) (lf 14027202705)) (node (lf 103366442500244) (lf 117660227125306) (lf 103366442500244) (lf 103366442500244)) (node (lf 14698504347) (lf 15235072038) (lf 14698504347) (lf 14698504347)) (node (lf 17249067199) (lf 1153022669743390742) (lf 17249067199) (lf 17249067199))) (node (node (lf 33537051025421) (lf 138547525812336) (lf 33537051025421) (lf 33537051025421)) (node (lf 13624729795) (lf 139652339056726) (lf 13624729795) (lf 13624729795)) (node (lf 135805726941351) (lf 5682263784414951669772) (lf 135805726941351) (lf 135805726941351)) (node (lf 3309863) (lf 1153018272367902752) (lf 3309863) (lf 3309863))) (node (node (lf 2751782949) (lf 1135026961187029020) (lf 2751782949) (lf 2751782949)) (node (lf 13893197963) (lf 9371954915616207143002) (lf 13893197963) (lf 13893197963)) (node (lf 7315693613) (lf 17181016076) (lf 7315693613) (lf 7315693613)) (node (lf 3490139) (lf 6936804530807277813808) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 286727) (lf 3473761) (lf 1153022671488221232) (lf 286727)) (node (lf 3825541157) (lf 1144037459110920220) (lf 3825541157) (lf 3825541157)) (node (lf 44535388872717) (lf 1026943867859796064) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676941) (lf 7010429358823966933006) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812062219) (lf 112159246352412) (lf 8560262136579375169606) (lf 1812062219)) (node (lf 26941189349391) (lf 7600977388355065577518) (lf 26941189349391) (lf 26941189349391)) (node (lf 1728707) (lf 1022401787874983958) (lf 1728707) (lf 1728707)) (node (lf 7986798647) (lf 6493992585651732906004) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812127763) (lf 14362402902) (lf 1812127763) (lf 1812127763)) (node (lf 34638441930791) (lf 12483166266) (lf 34638441930791) (lf 34638441930791)) (node (lf 1843419) (lf 1022421580829409328) (lf 1843419) (lf 1843419)) (node (lf 141304359002361) (lf 7969849206241004863510) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 10478020865789331144716) (lf 918828887084204060) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11953832472922519257092) (lf 136354072559706) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9076843046387410583718) (lf 7231790286609372577804) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3178801) (lf 103364830920736) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335435) (lf 3391851) (lf 17181311024) (lf 1335435)) (node (lf 3154485291) (lf 94565516623916) (lf 3154485291) (lf 3154485291)) (node (lf 1062963875027697804) (lf 9298276032309361573990) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7449731119) (lf 87970459942926) (lf 7449731119) (lf 7449731119))) (node (node (lf 81000834017453136398098436) (lf 11543830572) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 131403384938639) (lf 1008901981559586862) (lf 131403384938639) (lf 131403384938639)) (node (lf 48934106488855) (lf 1022408385213284378) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303956300009) (lf 7010609506107596963860) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1253525) (lf 16643981317) (lf 1253525) (lf 1253525)) (node (lf 16711622809) (lf 8265105217603160948794) (lf 16711622809) (lf 16711622809)) (node (lf 2089167) (lf 1022421581634715708) (lf 2089167) (lf 2089167)) (node (lf 3211529) (lf 8560009910810986151962) (lf 3211529) (lf 3211529))) (node (node (lf 1564815) (lf 117653515976732) (lf 1564815) (lf 1564815)) (node (lf 127007083520195) (lf 138553901154406) (lf 127007083520195) (lf 127007083520195)) (node (lf 136904835916005) (lf 84671790792716) (lf 136904835916005) (lf 136904835916005)) (node (lf 3506491) (lf 127554087092256) (lf 3506491) (lf 3506491)))) (node (node (node (lf 188423) (lf 3408249) (lf 17181376568) (lf 188423)) (node (lf 33538393350181) (lf 11543642156) (lf 33538393350181) (lf 33538393350181)) (node (lf 16040714439) (lf 15234859020) (lf 16040714439) (lf 16040714439)) (node (lf 958547) (lf 7969849201842958352398) (lf 958547) (lf 958547))) (node (node (lf 9731956875) (lf 102263641554998) (lf 9731956875) (lf 9731956875)) (node (lf 97318524526737) (lf 917558) (lf 97318524526737) (lf 97318524526737)) (node (lf 9076770979996205891734) (lf 1022421579755667488) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1040507) (lf 1153049057888632852) (lf 1040507) (lf 1040507))) (node (node (lf 5973155865) (lf 963883579015348302) (lf 5973155865) (lf 5973155865)) (node (lf 9224227824150619963546) (lf 9372062984415078187066) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 141302345375905) (lf 1044959921273897028) (lf 141302345375905) (lf 141302345375905)) (node (lf 3195157) (lf 1153022670011826202) (lf 3195157) (lf 3195157))) (node (node (lf 8338730055520019054755) (lf 13690830876) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047028805) (lf 8486529206778466173004) (lf 7047028805) (lf 7047028805)) (node (lf 909355) (lf 91268860657676) (lf 909355) (lf 909355)) (node (lf 3375437) (lf 127554355527716) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1384583) (lf 3441023) (lf 1153029269497610302) (lf 1384583)) (node (lf 130304007577765) (lf 1135002771930923054) (lf 130304007577765) (lf 130304007577765)) (node (lf 101553901350691461164236816) (lf 15234875406) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1859795) (lf 1153003977911222292) (lf 1859795) (lf 1859795))) (node (node (lf 5436088337) (lf 12483338298) (lf 5436088337) (lf 5436088337)) (node (lf 12685090995) (lf 123152819290166) (lf 12685090995) (lf 12685090995)) (node (lf 16711950553) (lf 15235055652) (lf 16711950553) (lf 16711950553)) (node (lf 1153060609606910140) (lf 7305658333195195957270) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 12550627467) (lf 1135026961925505114) (lf 12550627467) (lf 12550627467)) (node (lf 69823216705583) (lf 13825343566) (lf 69823216705583) (lf 69823216705583)) (node (lf 1062977070778040516) (lf 2097379) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3277089) (lf 1153049058291286042) (lf 3277089) (lf 3277089))) (node (node (lf 88859811084653856798556166) (lf 1035941170838618140) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302231115) (lf 981902374027870294) (lf 5302231115) (lf 5302231115)) (node (lf 2056395) (lf 7674701295563557027852) (lf 2056395) (lf 2056395)) (node (lf 3424599) (lf 7674701309857208188966) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548875) (lf 3391845) (lf 1153024870511509552) (lf 548875)) (node (lf 7046897705) (lf 1144039658134208540) (lf 7046897705) (lf 7046897705)) (node (lf 12249124497688531386380) (lf 9298194964217533874272) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15906480301) (lf 6051207674188580175886) (lf 15906480301) (lf 15906480301))) (node (node (lf 13624254603) (lf 119852807454727) (lf 1153040265822011472) (lf 13624254603)) (node (lf 34637770711055) (lf 8265069182209072152622) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698569923) (lf 1022418280549646358) (lf 14698569923) (lf 14698569923)) (node (lf 16712130775) (lf 7010510426915794632724) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161191059) (lf 15033475168) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 7600977394952135344186) (lf 34638307581975) (lf 34638307581975)) (node (lf 17114603727) (lf 15235153968) (lf 17114603727) (lf 17114603727)) (node (lf 1157564759124410592) (lf 7674737329858134196246) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 10805764239) (lf 1144008871808172060) (lf 10805764239) (lf 10805764239)) (node (lf 15369543875) (lf 126458870415456) (lf 15369543875) (lf 15369543875)) (node (lf 66527500755045) (lf 1153002877862707212) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309873) (lf 1153025968949411872) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597603) (lf 3285391) (lf 7674701319752812838968) (lf 1597603)) (node (lf 11745468587) (lf 7600896322462261133356) (lf 11745468587) (lf 11745468587)) (node (lf 44535523139599) (lf 1022399588180606988) (lf 44535523139599) (lf 44535523139599)) (node (lf 17114718415) (lf 7969741115451901263886) (lf 17114718415) (lf 17114718415))) (node (node (lf 112711552868493) (lf 1026915281966759980) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781505959783715651726) (lf 9298276001523035996206) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14564384979) (lf 1022425977399590938) (lf 14564384979) (lf 14564384979)) (node (lf 136905775456441) (lf 1153024868632461332) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10256777044238889312262) (lf 16912539772) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 34638710399003) (lf 9371909862027747311674) (lf 34638710399003) (lf 34638710399003)) (node (lf 193520556769360) (lf 12617277500) (lf 193520556769360) (lf 193520556769360)) (node (lf 3326217) (lf 6789149501329412243482) (lf 3326217) (lf 3326217))) (node (node (lf 53328528777233) (lf 126450682740764) (lf 53328528777233) (lf 53328528777233)) (node (lf 7896134315035445444742) (lf 17046683760) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835899561) (lf 6936696424625011425292) (lf 136904835899561) (lf 136904835899561)) (node (lf 3350935) (lf 7674593222366639472676) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1237127) (lf 3187075) (lf 104466221613116) (lf 1237127)) (node (lf 90671650296583557193433100) (lf 9298077842039919706156) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 53331750412365) (lf 140754333827084) (lf 53331750412365) (lf 53331750412365)) (node (lf 974899) (lf 114358739402766) (lf 974899) (lf 974899))) (node (node (lf 113811198697611) (lf 113258757996598) (lf 113811198697611) (lf 113811198697611)) (node (lf 97318457409680) (lf 1008918473160097846) (lf 97318457409680) (lf 97318457409680)) (node (lf 53332287348761) (lf 1022435873407041568) (lf 53332287348761) (lf 53332287348761)) (node (lf 2089211) (lf 1153006177068728342) (lf 2089211) (lf 2089211))) (node (node (lf 14563877015) (lf 1008923973335646294) (lf 14563877015) (lf 14563877015)) (node (lf 33539064438813) (lf 123158993305676) (lf 33539064438813) (lf 33539064438813)) (node (lf 843875) (lf 15235334214) (lf 843875) (lf 843875)) (node (lf 3326229) (lf 1153024869035114522) (lf 3326229) (lf 3326229))) (node (node (lf 10773348921001831055364) (lf 15033171996) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13490512069) (lf 8043744299713359953998) (lf 13490512069) (lf 13490512069)) (node (lf 109412288176133264657432618) (lf 96766418878476) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3539277) (lf 7674638259462424887334) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1384581) (lf 1105925) (lf 8560226103384309628990) (lf 1384581)) (node (lf 103915460010125) (lf 9297996778346138517550) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085556937) (lf 1022399588717477908) (lf 123709085556937) (lf 123709085556937)) (node (lf 8389599349) (lf 7674539170375017906196) (lf 8389599349) (lf 8389599349))) (node (node (lf 11879456911) (lf 1008908580172857402) (lf 11879456911) (lf 11879456911)) (node (lf 12685041813) (lf 1117018059967332406) (lf 12685041813) (lf 12685041813)) (node (lf 9150593986187843141784) (lf 1022418281623388198) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1720444884832141422) (lf 6936768487716607623190) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 120409073868939) (lf 1035953267547095140) (lf 120409073868939) (lf 120409073868939)) (node (lf 140200551866543) (lf 119861129461846) (lf 140200551866543) (lf 140200551866543)) (node (lf 1892455) (lf 5903597691702104670220) (lf 1892455) (lf 1892455)) (node (lf 3227941) (lf 91270202834976) (lf 3227941) (lf 3227941))) (node (node (lf 127005338427555) (lf 1035945568885194780) (lf 127005338427555) (lf 127005338427555)) (node (lf 6107521035) (lf 9371954913417183887446) (lf 6107521035) (lf 6107521035)) (node (lf 1941613) (lf 108861046964236) (lf 1941613) (lf 1941613)) (node (lf 3277145) (lf 1153030367398641702) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1138821) (lf 3359079) (lf 1153025970023153712) (lf 1138821)) (node (lf 15637749927) (lf 136347495825436) (lf 15637749927) (lf 15637749927)) (node (lf 114912724082829) (lf 9372081019704308629600) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523751535) (lf 82472901722126) (lf 8523751535) (lf 8523751535))) (node (node (lf 11476885643) (lf 126450682527751) (lf 127557845188696) (lf 11476885643)) (node (lf 97318524510351) (lf 8265105211006091182126) (lf 97318524510351) (lf 97318524510351)) (node (lf 14161584277) (lf 1022431474689376278) (lf 14161584277) (lf 14161584277)) (node (lf 1144050661371723990) (lf 7674638249566820237332) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 12013756563) (lf 15301640199) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136297) (lf 918836586081779770) (lf 66524279136297) (lf 66524279136297)) (node (lf 17114554583) (lf 1022420481854636088) (lf 17114554583) (lf 17114554583)) (node (lf 141304291852512) (lf 1153035863883120662) (lf 141304291852512) (lf 141304291852512))) (node (node (lf 1564833) (lf 963865983540641820) (lf 1564833) (lf 1564833)) (node (lf 15369609413) (lf 139653010145376) (lf 15369609413) (lf 15369609413)) (node (lf 66527500754985) (lf 7010438364923710062604) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211577) (lf 8560172043696106668064) (lf 3211577) (lf 3211577)))) (node (node (node (lf 303109) (lf 3457393) (lf 107764488110136) (lf 303109)) (node (lf 11745452195) (lf 9371783753541599313964) (lf 11745452195) (lf 11745452195)) (node (lf 12322920480632667160590) (lf 1022408384273760268) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 62129856716849) (lf 7674638246268285353998) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 918828891447050372) (lf 11677319175) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 62125695688749) (lf 102262098051126) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311441649815) (lf 16845586458) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956054201) (lf 107762072190996) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 2214797335) (lf 17046757502) (lf 2214797335) (lf 2214797335)) (node (lf 94905178115550791936065562) (lf 9371927876426256826426) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 17248821465) (lf 140752723607612) (lf 17248821465) (lf 17248821465)) (node (lf 3260685) (lf 7010555466210603302938) (lf 3260685) (lf 3260685))) (node (node (lf 10625756950164750401552) (lf 139646432886812) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 8486466157489704943750) (lf 8412643151291691417676) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9150634525732254580904) (lf 1153009474932572172) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3260741) (lf 1153018272636338212) (lf 3260741) (lf 3260741)))) (node (node (node (lf 204807) (lf 3416479) (lf 108864268189756) (lf 204807)) (node (lf 97318390292645) (lf 9298167914032467279916) (lf 97318390292645) (lf 97318390292645)) (node (lf 62127843434513) (lf 1022405085873045518) (lf 62127843434513) (lf 62127843434513)) (node (lf 111830139851395718072385586) (lf 17181032462) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1140973581) (lf 123154362794038) (lf 1140973581) (lf 1140973581)) (node (lf 3959873587) (lf 1144027563506122806) (lf 3959873587) (lf 3959873587)) (node (lf 103972048137830297584074776) (lf 140752723378208) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 68727329366077) (lf 7674566193072293806102) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12416458905) (lf 1135024762768031830) (lf 12416458905) (lf 12416458905)) (node (lf 12685107373) (lf 136353133035596) (lf 12685107373) (lf 12685107373)) (node (lf 1859747) (lf 13959454800) (lf 1859747) (lf 1859747)) (node (lf 3277079) (lf 107762474844186) (lf 3277079) (lf 3277079))) (node (node (lf 15369281699) (lf 16643981340) (lf 15369281699) (lf 15369281699)) (node (lf 14027399365) (lf 8412724217184495861838) (lf 14027399365) (lf 14027399365)) (node (lf 1941707) (lf 7674674273965792755724) (lf 1941707) (lf 1941707)) (node (lf 3457359) (lf 6936804525309719674918) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1646737) (lf 9060614149) (lf 1153049060707205182) (lf 1646737)) (node (lf 6936768500368374268044) (lf 119858445107246) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 941365585509941392) (lf 1022418280415428628) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523817079) (lf 6493974571253223391252) (lf 8523817079) (lf 8523817079))) (node (node (lf 14026940557) (lf 1116994971095728186) (lf 14026940557) (lf 14026940557)) (node (lf 12416491669) (lf 1135043453861691446) (lf 12416491669) (lf 12416491669)) (node (lf 1558312547386998810) (lf 1022425978204897318) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 14093884496544902529086) (lf 6936804516513626652694) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 33537319477275) (lf 1144039658604183652) (lf 33537319477275) (lf 33537319477275)) (node (lf 4765294659) (lf 14362214486) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563297027211302) (lf 7674485122781442850828) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211559) (lf 7674638256163890004000) (lf 3211559) (lf 3211559))) (node (node (lf 1035923583082487942) (lf 1008926169741606940) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13758980235) (lf 8412724223781565628506) (lf 13758980235) (lf 13758980235)) (node (lf 7584194605) (lf 1153035863212032012) (lf 7584194605) (lf 7584194605)) (node (lf 3391835) (lf 1153040263003439142) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138823) (lf 3506535) (lf 8560226095687728234544) (lf 1138823)) (node (lf 12416589993) (lf 95669054717996) (lf 12416589993) (lf 12416589993)) (node (lf 130305886822541) (lf 1144039658134306916) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449927759) (lf 84671925010446) (lf 7449927759) (lf 7449927759))) (node (node (lf 42334217805837) (lf 136347495137287) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015240155279) (lf 9298140893534214635566) (lf 105015240155279) (lf 105015240155279)) (node (lf 118761350267028) (lf 1044959918186889238) (lf 118761350267028) (lf 118761350267028)) (node (lf 13872496543863466164280) (lf 7674674278363839266836) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10182728842672787832836) (lf 917509) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11511308765289750265880) (lf 8265069188806141919290) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 2089179) (lf 1022435875017654328) (lf 2089179) (lf 2089179)) (node (lf 3416479) (lf 1153049058022850582) (lf 3416479) (lf 3416479))) (node (node (lf 1564827) (lf 102258474139676) (lf 1564827) (lf 1564827)) (node (lf 56630687948871) (lf 138553766936676) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500738601) (lf 5903651734897633214476) (lf 66527500738601) (lf 66527500738601)) (node (lf 3359035) (lf 114359947362336) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1351813) (lf 3359091) (lf 1153035866164822072) (lf 1351813)) (node (lf 12550758539) (lf 119858310889516) (lf 12550758539) (lf 12550758539)) (node (lf 16040730831) (lf 1022421578413490188) (lf 16040730831) (lf 16040730831)) (node (lf 13577312605488510992432) (lf 1153022669206519822) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9961593089371192508422) (lf 1026916381478387758) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 91882494582086001678942224) (lf 14630469686) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16577650887) (lf 1022407286104293408) (lf 16577650887) (lf 16577650887)) (node (lf 1153058410315055288) (lf 1153035863748902932) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 3825410069) (lf 1026932874152804428) (lf 3825410069) (lf 3825410069)) (node (lf 103916399648923) (lf 9371954898024021098554) (lf 103916399648923) (lf 103916399648923)) (node (lf 17248821409) (lf 16845881406) (lf 17248821409) (lf 17248821409)) (node (lf 3244303) (lf 6936804518712649908250) (lf 3244303) (lf 3244303))) (node (node (lf 11476967587) (lf 1026922976333217820) (lf 11476967587) (lf 11476967587)) (node (lf 5973286983) (lf 8412724216084984234060) (lf 5973286983) (lf 5973286983)) (node (lf 893003) (lf 1153011673955860492) (lf 893003) (lf 893003)) (node (lf 3211591) (lf 1153024869706203172) (lf 3211591) (lf 3211591)))) (node (node (node (lf 598033) (lf 3539325) (lf 118759872987196) (lf 598033)) (node (lf 95119232770189) (lf 11677384750) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192777) (lf 1022418280012775438) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023603) (lf 6789077440436839301140) (lf 2023603) (lf 2023603))) (node (node (lf 2214731789) (lf 138547391594550) (lf 2214731789) (lf 2214731789)) (node (lf 1466531) (lf 1144031961552699446) (lf 1466531) (lf 1466531)) (node (lf 16711885015) (lf 1022418281489170468) (lf 16711885015) (lf 16711885015)) (node (lf 1711436586065690684) (lf 1153009475603660822) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 50031738724379) (lf 1035947769988956250) (lf 50031738724379) (lf 50031738724379)) (node (lf 138551150198956) (lf 119860592590926) (lf 138551150198956) (lf 138551150198956)) (node (lf 107598678076773038304280612) (lf 15235481688) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522845) (lf 118757591285786) (lf 3522845) (lf 3522845))) (node (node (lf 8412490009117514285188) (lf 1008918473160097820) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15638077641) (lf 9371954909019137376334) (lf 15638077641) (lf 15638077641)) (node (lf 1958091) (lf 7674692288364302270476) (lf 1958091) (lf 1958091)) (node (lf 3244369) (lf 1153022670817132582) (lf 3244369) (lf 3244369)))) (node (node (node (lf 7379454317793767374980) (lf 1089564) (lf 17181474884) (lf 7379454317793767374980)) (node (lf 8707709974640019669132) (lf 11677859886) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728595) (lf 15234924564) (lf 1728595) (lf 1728595)) (node (lf 8523800679) (lf 7969714097152671875092) (lf 8523800679) (lf 8523800679))) (node (node (lf 7674638256168252850316) (lf 13825515598) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 101167016476820) (lf 119859250413626) (lf 101167016476820) (lf 101167016476820)) (node (lf 1126020317460381850) (lf 1044959919260631078) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 17114783983) (lf 7010609507207108591638) (lf 17114783983) (lf 17114783983))) (node (node (lf 18143888187405) (lf 139647037456496) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161600707) (lf 123159932829786) (lf 14161600707) (lf 14161600707)) (node (lf 131407143297191) (lf 5903624713299868942348) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375405) (lf 7674674284960909033504) (lf 3375405) (lf 3375405))) (node (node (lf 3288670247) (lf 1026943867054456860) (lf 3288670247) (lf 3288670247)) (node (lf 14698504387) (lf 8486529214475047567450) (lf 14698504387) (lf 14698504387)) (node (lf 8389501005) (lf 1153049057351761932) (lf 8389501005) (lf 8389501005)) (node (lf 3539291) (lf 7231952435987167510576) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 548871) (lf 3490145) (lf 7010609521500759752752) (lf 548871)) (node (lf 7046766629) (lf 1035953265466703900) (lf 7046766629) (lf 7046766629)) (node (lf 12249124497688531386436) (lf 9298185957018279116896) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906676909) (lf 81373390077966) (lf 15906676909) (lf 15906676909))) (node (node (lf 9597722763) (lf 113258757996572) (lf 17181491270) (lf 9597722763)) (node (lf 34637904994343) (lf 8265060175009817395246) (lf 34637904994343) (lf 34637904994343)) (node (lf 1728659) (lf 1022405086409916438) (lf 1728659) (lf 1728659)) (node (lf 7986667575) (lf 90169885884436) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134659219) (lf 14630469637) (lf 10134659219) (lf 10134659219)) (node (lf 34638441930775) (lf 136351925076026) (lf 34638441930775) (lf 34638441930775)) (node (lf 15101255887) (lf 1022425978875985968) (lf 15101255887) (lf 15101255887)) (node (lf 141304359002337) (lf 104463671476246) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 10478020867438799912972) (lf 927836086473162780) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 11953940559313576148996) (lf 138553095848026) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870067985174806694) (lf 7674512144379207122956) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211569) (lf 8560136014899087638560) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597579) (lf 3457387) (lf 7010609525898806263864) (lf 1597579)) (node (lf 3959791659) (lf 1144008871808253996) (lf 3959791659) (lf 3959791659)) (node (lf 1062962225558880396) (lf 9372063008604333998182) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17114718439) (lf 1153009475066789902) (lf 17114718439) (lf 17114718439))) (node (node (lf 95117487743115) (lf 918828890909671468) (lf 95117487743115) (lf 95117487743115)) (node (lf 7010555477762724118670) (lf 9298167915131978907694) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12618104419557713788998) (lf 1022413882771505178) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 141303956299993) (lf 7674692292762348781588) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 10256632912558071889926) (lf 16912449541) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 136351858360472) (lf 8412679170193105797178) (lf 136351858360472) (lf 136351858360472)) (node (lf 1144037465285902542) (lf 1130507972691607612) (lf 1144037465285902542) (lf 1144037465285902542)) (node (lf 3227913) (lf 1153009475872096282) (lf 3227913) (lf 3227913))) (node (node (lf 855771900466610318) (lf 119852807667740) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 127008023060679) (lf 139653412798566) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835915977) (lf 8559982881516640485388) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522875) (lf 17181179936) (lf 3522875) (lf 3522875)))) (node (node (node (lf 319495) (lf 3424633) (lf 1153049060304551992) (lf 319495)) (node (lf 26941055082509) (lf 136350985551916) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714383) (lf 16845471756) (lf 16040714383) (lf 16040714383)) (node (lf 958515) (lf 104463134605326) (lf 958515) (lf 958515))) (node (node (lf 96216999387275) (lf 1089590) (lf 96216999387275) (lf 96216999387275)) (node (lf 797232803100295312) (lf 16643981366) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1777753) (lf 1022424878290599968) (lf 1777753) (lf 1777753)) (node (lf 1007707) (lf 6789095455934860443670) (lf 1007707) (lf 1007707))) (node (node (lf 10268893333) (lf 1008919575289135182) (lf 10268893333) (lf 10268893333)) (node (lf 9224218816401005428890) (lf 113263388508236) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1153045214162190496) (lf 140752723673156) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3227925) (lf 7010609509406131847194) (lf 3227925) (lf 3227925))) (node (node (lf 1351717) (lf 13825064988) (lf 1351717) (lf 1351717)) (node (lf 5973352521) (lf 9150611993433217990732) (lf 5973352521) (lf 5973352521)) (node (lf 811083) (lf 6936768482219049484300) (lf 811083) (lf 811083)) (node (lf 3391821) (lf 17181212708) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1646727) (lf 3473791) (lf 108864402407486) (lf 1646727)) (node (lf 103915728511117) (lf 102266258800686) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912858317001) (lf 1044959917650018318) (lf 114912858317001) (lf 114912858317001)) (node (lf 1859763) (lf 5903651739295679725588) (lf 1859763) (lf 1859763))) (node (node (lf 5436219409) (lf 12482723847) (lf 5436219409) (lf 5436219409)) (node (lf 12416606373) (lf 1135030259721961526) (lf 12416606373) (lf 12416606373)) (node (lf 15101272217) (lf 1044959919126413348) (lf 15101272217) (lf 15101272217)) (node (lf 140754468946108) (lf 7674593214670058078230) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 14698111115) (lf 123154362925152) (lf 14698111115) (lf 14698111115)) (node (lf 69823216672815) (lf 136353267253326) (lf 69823216672815) (lf 69823216672815)) (node (lf 1062977070778040484) (lf 2097403) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3326241) (lf 90170691190816) (lf 3326241) (lf 3326241))) (node (node (lf 88859811120682653817520134) (lf 113257214492700) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6107537483) (lf 8486511197877514797142) (lf 6107537483) (lf 6107537483)) (node (lf 2056363) (lf 104463000387596) (lf 2056363) (lf 2056363)) (node (lf 3178841) (lf 7969849215037097885734) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 286739) (lf 3424613) (lf 7674701315354766327856) (lf 286739)) (node (lf 11342766245) (lf 126451354222620) (lf 11342766245) (lf 11342766245)) (node (lf 12249124496039062568972) (lf 9371981940512506298464) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1135037413527748780) (lf 6124994650483552600078) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10403045515) (lf 123154362794012) (lf 127557308317776) (lf 10403045515)) (node (lf 91277957943850287122169894) (lf 8486430111093989425198) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698569875) (lf 1022420479572934678) (lf 14698569875) (lf 14698569875)) (node (lf 17114783975) (lf 91269397528596) (lf 17114783975) (lf 17114783975))) (node (node (lf 10403111059) (lf 15033491552) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730989123407855654) (lf 7896125300132025040954) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1843407) (lf 16845766704) (lf 1843407) (lf 1843407)) (node (lf 141304291885304) (lf 1153030366324899862) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 1319063) (lf 11677319196) (lf 1319063) (lf 1319063)) (node (lf 13758963909) (lf 15033303136) (lf 13758963909) (lf 13758963909)) (node (lf 57731273498665) (lf 6124994649384040972300) (lf 57731273498665) (lf 57731273498665)) (node (lf 3424567) (lf 7305793446681575456800) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7158066364012550996100) (lf 3375473) (lf 7969849224932702535736) (lf 7158066364012550996100)) (node (lf 11611234467) (lf 8043618180232095678508) (lf 11611234467) (lf 11611234467)) (node (lf 44535523106831) (lf 1022401787203895308) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718383) (lf 91268994875406) (lf 17114718383) (lf 17114718383))) (node (node (lf 774698310208405636) (lf 837765197128482862) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781505959783715618958) (lf 9372080992216517935150) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14564384967) (lf 1022431474957811738) (lf 14564384967) (lf 14564384967)) (node (lf 136905775325369) (lf 7674701299961603538964) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 963853893275631750) (lf 17046683653) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94905178124558541550665770) (lf 8265123232001670463546) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 193520556769312) (lf 15235252284) (lf 193520556769312) (lf 193520556769312)) (node (lf 3178765) (lf 7010510430214329516058) (lf 3178765) (lf 3178765))) (node (node (lf 1297054836503805968) (lf 7516635164) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 8486430125394151096454) (lf 138555109113976) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117020816129425608) (lf 7674566187574735667212) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3547567) (lf 6789194542823244169252) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1368199) (lf 3219847) (lf 1153025970828460092) (lf 1368199)) (node (lf 90673421238059478307651596) (lf 8043708252224643252268) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62127843434573) (lf 1022398488803180558) (lf 62127843434573) (lf 62127843434573)) (node (lf 811091) (lf 1153035863346249742) (lf 811091) (lf 811091))) (node (node (lf 13892968591) (lf 117656670355510) (lf 13892968591) (lf 13892968591)) (node (lf 97318457376912) (lf 963883575726948406) (lf 97318457376912) (lf 97318457376912)) (node (lf 66526963769417) (lf 15235022880) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056411) (lf 6125039690877872898070) (lf 2056411) (lf 2056411))) (node (node (lf 10805780629) (lf 1026938371710943318) (lf 10805780629) (lf 10805780629)) (node (lf 68723570860077) (lf 125358016593996) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876195) (lf 1044959921408114758) (lf 1876195) (lf 1876195)) (node (lf 3162391) (lf 7674701303260138422298) (lf 3162391) (lf 3162391))) (node (node (lf 10773348923201055662084) (lf 15301640220) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 14027399367) (lf 963883577471844430) (lf 14027399367) (lf 14027399367)) (node (lf 1958125) (lf 1153018271025725452) (lf 1958125) (lf 1958125)) (node (lf 3359055) (lf 96768163708966) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1646725) (lf 113258757996549) (lf 118760007204926) (lf 1646725)) (node (lf 130304812884133) (lf 112161863598126) (lf 130304812884133) (lf 130304812884133)) (node (lf 123709085556881) (lf 1022401787740766228) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121131109) (lf 84672327663636) (lf 8121131109) (lf 8121131109))) (node (node (lf 14026940559) (lf 1026922978548154426) (lf 14026940559) (lf 14026940559)) (node (lf 12013838485) (lf 1117019159478976566) (lf 12013838485) (lf 12013838485)) (node (lf 1794139) (lf 1022420480646676518) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902529086) (lf 7674638250666331865110) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 981886983751221386) (lf 1035953267681312868) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 17114325179) (lf 123159664394326) (lf 17114325179) (lf 17114325179)) (node (lf 57731273252903) (lf 6493893502061884063756) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260709) (lf 1153012774809681952) (lf 3260709) (lf 3260709))) (node (node (lf 783718705347707014) (lf 1117010363385823260) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13893214411) (lf 8486529212276024311894) (lf 13893214411) (lf 13893214411)) (node (lf 7584194661) (lf 1153030365653811212) (lf 7584194661) (lf 7584194661)) (node (lf 3293529) (lf 114360350015526) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1204357) (lf 3408231) (lf 107763951239216) (lf 1204357)) (node (lf 11879653541) (lf 138546787516444) (lf 11879653541) (lf 11879653541)) (node (lf 112713566560397) (lf 9150621013826612281444) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584211023) (lf 1153003977508569102) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624369291) (lf 126452897726492) (lf 17181638744) (lf 13624369291)) (node (lf 105015240155303) (lf 9298122879135705120814) (lf 105015240155303) (lf 105015240155303)) (node (lf 14564237461) (lf 1022435872735952918) (lf 14564237461) (lf 14564237461)) (node (lf 2039929) (lf 96766955749396) (lf 2039929) (lf 2039929))) (node (node (lf 14161240211) (lf 15435874309) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136281) (lf 9371864826031473524794) (lf 66524279136281) (lf 66524279136281)) (node (lf 1794263) (lf 1022421581366280248) (lf 1794263) (lf 1794263)) (node (lf 141304157634784) (lf 1153040261929697302) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 1269911) (lf 981880382318559260) (lf 1269911) (lf 1269911)) (node (lf 8412634141899923931268) (lf 126459138850916) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642341) (lf 7674521151578461880332) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227961) (lf 7674737335355692335136) (lf 3227961) (lf 3227961)))) (node (node (node (lf 565253) (lf 3482023) (lf 8560172056890246201400) (lf 565253)) (node (lf 12550791339) (lf 112161729380396) (lf 12550791339) (lf 12550791339)) (node (lf 14027448523) (lf 1022413881831981068) (lf 14027448523) (lf 14027448523)) (node (lf 62129722695761) (lf 96766553096206) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 918828891648401540) (lf 11678048302) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 62125695672361) (lf 13690830902) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430134471) (lf 1044959918455324698) (lf 14430134471) (lf 14430134471)) (node (lf 136904835801273) (lf 108861583835156) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3825410071) (lf 927853682350473292) (lf 3825410071) (lf 3825410071)) (node (lf 94905178124557991190806554) (lf 8412724206189379584058) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101272225) (lf 140754334220348) (lf 15101272225) (lf 15101272225)) (node (lf 3326221) (lf 7674638252865355120666) (lf 3326221) (lf 3326221))) (node (node (lf 123156108083344) (lf 12482723868) (lf 123156108083344) (lf 123156108083344)) (node (lf 1646665) (lf 9150512914241415659596) (lf 1646665) (lf 1646665)) (node (lf 1117020816129196200) (lf 7231862344203410636812) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3293509) (lf 101166076067876) (lf 3293509) (lf 3293509)))) (node (node (node (lf 598023) (lf 3441021) (lf 114361826410556) (lf 598023)) (node (lf 103915728511147) (lf 9371954890327439704108) (lf 103915728511147) (lf 103915728511147)) (node (lf 62127843418185) (lf 1022407284896333838) (lf 62127843418185) (lf 62127843418185)) (node (lf 2056439) (lf 1153049057485979662) (lf 2056439) (lf 2056439))) (node (node (lf 2214731791) (lf 125353251864630) (lf 2214731791) (lf 2214731791)) (node (lf 3959840803) (lf 981902372551442486) (lf 3959840803) (lf 3959840803)) (node (lf 12691900407449987383320) (lf 140754333990944) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1711436586065756268) (lf 7969714098252183502870) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14563942553) (lf 1135024762902249558) (lf 14563942553) (lf 14563942553)) (node (lf 16980091067) (lf 138552156323916) (lf 16980091067) (lf 16980091067)) (node (lf 1876069) (lf 15235416144) (lf 1876069) (lf 1876069)) (node (lf 3293463) (lf 1153030366593335322) (lf 3293463) (lf 3293463))) (node (node (lf 11611218085) (lf 16912449564) (lf 11611218085) (lf 11611218085)) (node (lf 14564270277) (lf 8486511193479468286030) (lf 14564270277) (lf 14564270277)) (node (lf 1941675) (lf 101164465455116) (lf 1941675) (lf 1941675)) (node (lf 3490127) (lf 7674674288259443916838) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1384601) (lf 136348368306183) (lf 7674737355146901635140) (lf 1384601)) (node (lf 8707709976289488486564) (lf 123156980039726) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1008921229322190992) (lf 1022420479438716948) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8121147495) (lf 6789122476433113088020) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879587985) (lf 1135009369739460666) (lf 11879587985) (lf 11879587985)) (node (lf 12684927125) (lf 112162668904506) (lf 12684927125) (lf 12684927125)) (node (lf 12765696388194831515674) (lf 1022431475763118118) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17249067255) (lf 7674674279463350894614) (lf 17249067255) (lf 17249067255))) (node (node (lf 15944730714125) (lf 1144039658738401380) (lf 15944730714125) (lf 15944730714125)) (node (lf 13356277955) (lf 136353804124246) (lf 13356277955) (lf 13356277955)) (node (lf 135805324288167) (lf 78074720927756) (lf 135805324288167) (lf 135805324288167)) (node (lf 3227943) (lf 96767761055776) (lf 3227943) (lf 3227943))) (node (node (lf 1035923583015338118) (lf 1035947767908483100) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893198019) (lf 1008926170815397978) (lf 13893198019) (lf 13893198019)) (node (lf 8389501029) (lf 118756651761676) (lf 8389501029) (lf 8389501029)) (node (lf 3440987) (lf 17181229094) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1204359) (lf 3211625) (lf 1153035865627951152) (lf 1204359)) (node (lf 15637815465) (lf 9371729710346070769708) (lf 15637815465) (lf 15637815465)) (node (lf 1062963875027697860) (lf 9298276031209849946212) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7449927727) (lf 6125039686479826386958) (lf 7449927727) (lf 7449927727))) (node (node (lf 80999653353768227677749252) (lf 837764097616855084) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131404458762415) (lf 9371927869829187059758) (lf 131404458762415) (lf 131404458762415)) (node (lf 14094467220) (lf 140752723296278) (lf 14094467220) (lf 14094467220)) (node (lf 13872496543863466033208) (lf 101165002326036) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1243006692703223812) (lf 1089648) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11511308765289750265880) (lf 8412643141396086767674) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 17114521807) (lf 15235219512) (lf 17114521807) (lf 17114521807)) (node (lf 3514795) (lf 6493974574551758274586) (lf 3514795) (lf 3514795))) (node (node (lf 12819030159) (lf 442396) (lf 12819030159) (lf 12819030159)) (node (lf 98530627489893313900199942) (lf 139653278580836) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642281) (lf 6493947545257412608012) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391803) (lf 8560226086891635212320) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1613957) (lf 3424627) (lf 118759604551736) (lf 1613957)) (node (lf 1417261) (lf 123156845821996) (lf 1417261) (lf 1417261)) (node (lf 14027448463) (lf 1022425976460066828) (lf 14027448463) (lf 14027448463)) (node (lf 13577312605488510795824) (lf 7010609502809062080526) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 81605370723237347941498886) (lf 95665028186117) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11216124826914795094032) (lf 15033172022) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14430036119) (lf 1022408385615937568) (lf 14430036119) (lf 14430036119)) (node (lf 1121531562716496056) (lf 118757188632596) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 5972893717) (lf 112159112429644) (lf 5972893717) (lf 5972893717)) (node (lf 103916399583387) (lf 9371972912422530613306) (lf 103916399583387) (lf 103916399583387)) (node (lf 141302345441489) (lf 1044959920871243838) (lf 141302345441489) (lf 141302345441489)) (node (lf 3260687) (lf 7010591495007622332442) (lf 3260687) (lf 3260687))) (node (node (lf 12013838499) (lf 102262098051100) (lf 12013838499) (lf 12013838499)) (node (lf 7047028807) (lf 1008918474234003532) (lf 7047028807) (lf 7047028807)) (node (lf 892971) (lf 6494001588452941152268) (lf 892971) (lf 892971)) (node (lf 3260743) (lf 104464611000356) (lf 3260743) (lf 3260743)))) (node (node (node (lf 79791760605869320014184452) (lf 3359103) (lf 127555966140476) (lf 79791760605869320014184452)) (node (lf 103915460059277) (lf 918829986595913774) (lf 103915460059277) (lf 103915460059277)) (node (lf 101553310987325458780586000) (lf 1022425976594284558) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056419) (lf 7674521155976508391444) (lf 2056419) (lf 2056419))) (node (node (lf 3288473613) (lf 138547525812278) (lf 3288473613) (lf 3288473613)) (node (lf 1466515) (lf 1117012562409111606) (lf 1466515) (lf 1466515)) (node (lf 14564384921) (lf 1022425978070679588) (lf 14564384921) (lf 14564384921)) (node (lf 14020088513050675347516) (lf 6493992586751244533782) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 50031738707979) (lf 119855828041818) (lf 50031738707979) (lf 50031738707979)) (node (lf 1564735) (lf 123159127523406) (lf 1564735) (lf 1564735)) (node (lf 107598382910851810972958756) (lf 1044959922616074328) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3178785) (lf 1153040262198132762) (lf 3178785) (lf 3178785))) (node (node (lf 1368103) (lf 1144026463994478620) (lf 1368103) (lf 1368103)) (node (lf 15638143177) (lf 8486529207877977800782) (lf 15638143177) (lf 15638143177)) (node (lf 1958059) (lf 103363488743436) (lf 1958059) (lf 1958059)) (node (lf 3260753) (lf 7010609516003201613862) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1138699) (lf 229383) (lf 7969930297422576746566) (lf 1138699)) (node (lf 8707709976289488437388) (lf 136351119769646) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107619411) (lf 16845537300) (lf 6107619411) (lf 6107619411)) (node (lf 8523800663) (lf 87970862596116) (lf 8523800663) (lf 8523800663))) (node (node (lf 1204243) (lf 13825531982) (lf 1204243) (lf 1204243)) (node (lf 103366039732372) (lf 123157785346106) (lf 103366039732372) (lf 103366039732372)) (node (lf 15101288663) (lf 140752723427366) (lf 15101288663) (lf 15101288663)) (node (lf 17114783935) (lf 7674692293861860409366) (lf 17114783935) (lf 17114783935))) (node (node (lf 33537319477269) (lf 1135043454599921784) (lf 33537319477269) (lf 33537319477269)) (node (lf 8338874188302428700867) (lf 125358956118106) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805189808295) (lf 6124985642184786214924) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457325) (lf 101165807632416) (lf 3457325) (lf 3457325))) (node (node (lf 3825541159) (lf 1035951066443415580) (lf 3825541159) (lf 3825541159)) (node (lf 14698504331) (lf 1026940569324912730) (lf 14698504331) (lf 14698504331)) (node (lf 8389500973) (lf 6051198666989325418510) (lf 8389500973) (lf 8389500973)) (node (lf 3318163) (lf 7674674293757002055728) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155659) (lf 3514795) (lf 7674692308155511570480) (lf 155659)) (node (lf 3825606697) (lf 125351842578460) (lf 3825606697) (lf 3825606697)) (node (lf 12248998395249496195084) (lf 9371972933313251541088) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16980484301) (lf 1153002877996924942) (lf 16980484301) (lf 16980484301))) (node (node (lf 10403029131) (lf 117656804573212) (lf 1153049061244076102) (lf 10403029131)) (node (lf 26941189316623) (lf 9371864819434403758126) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134467) (lf 1022407285433204758) (lf 14430134467) (lf 14430134467)) (node (lf 17114800375) (lf 6494001592850987663380) (lf 17114800375) (lf 17114800375))) (node (node (lf 10403094675) (lf 14630821978) (lf 10403094675) (lf 10403094675)) (node (lf 31339772698647) (lf 138550948364346) (lf 31339772698647) (lf 31339772698647)) (node (lf 17114603735) (lf 1022431476434206768) (lf 17114603735) (lf 17114603735)) (node (lf 141304358969569) (lf 1153025968278323222) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 12819112091) (lf 1035922479140667420) (lf 12819112091) (lf 12819112091)) (node (lf 11953940561512800755716) (lf 139652607492186) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1908841) (lf 81373255860236) (lf 1908841) (lf 1908841)) (node (lf 3244337) (lf 7674701306558673305632) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335443) (lf 3506539) (lf 7674692312553558081592) (lf 1335443)) (node (lf 3959808043) (lf 102266124582956) (lf 3959808043) (lf 3959808043)) (node (lf 1062963875027648652) (lf 1022395190134030348) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16040911055) (lf 6789140487533087719438) (lf 16040911055) (lf 16040911055))) (node (node (lf 112709673787531) (lf 963864887183458348) (lf 112709673787531) (lf 112709673787531)) (node (lf 8781505959783715651750) (lf 9371954891426951331886) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12618104419557713788950) (lf 1022418280818081818) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 141303956299961) (lf 103364025614356) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10256777027746147745798) (lf 16912523388) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1531963) (lf 963872582355566650) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 1022431477239513148) (lf 1843297) (lf 1843297)) (node (lf 3260681) (lf 90170288537626) (lf 3260681) (lf 3260681))) (node (node (lf 1318945) (lf 123151745204252) (lf 1318945) (lf 1318945)) (node (lf 127007486173379) (lf 16643981424) (lf 127007486173379) (lf 127007486173379)) (node (lf 136904835915945) (lf 1153006176397639692) (lf 136904835915945) (lf 136904835915945)) (node (lf 3277119) (lf 1153049058693939232) (lf 3277119) (lf 3277119)))) (node (node (node (lf 581639) (lf 3449251) (lf 7231979464182001549372) (lf 581639)) (node (lf 33538393350157) (lf 138550008840236) (lf 33538393350157) (lf 33538393350157)) (node (lf 8781587041621250719886) (lf 1044959917515800588) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 974947) (lf 1153025967741452302) (lf 974947) (lf 974947))) (node (node (lf 11745239183) (lf 1105974) (lf 11745239183) (lf 11745239183)) (node (lf 97318457409704) (lf 16912449590) (lf 97318457409704) (lf 97318457409704)) (node (lf 53332287348809) (lf 1022425977802244128) (lf 53332287348809) (lf 53332287348809)) (node (lf 1007675) (lf 7010456384819777716246) (lf 1007675) (lf 1007675))) (node (node (lf 10805780631) (lf 981902375437156438) (lf 10805780631) (lf 10805780631)) (node (lf 9224227823600260169882) (lf 117661435084876) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1859683) (lf 1022431477910601798) (lf 1859683) (lf 1859683)) (node (lf 3277077) (lf 7674692296060883664922) (lf 3277077) (lf 3277077))) (node (node (lf 10773096719422698307588) (lf 14362001436) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 7047094345) (lf 9298185946023162839116) (lf 7047094345) (lf 7047094345)) (node (lf 811051) (lf 7010555458514021908492) (lf 811051) (lf 811051)) (node (lf 3457357) (lf 1153049058962374692) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1187973) (lf 3506559) (lf 1153030369009254462) (lf 1187973)) (node (lf 130304812916909) (lf 8043618181331607306286) (lf 130304812916909) (lf 130304812916909)) (node (lf 123709085573325) (lf 140752723230734) (lf 123709085573325) (lf 123709085573325)) (node (lf 1728691) (lf 6789095454835348815892) (lf 1728691) (lf 1728691))) (node (node (lf 9731956877) (lf 12483354682) (lf 9731956877) (lf 9731956877)) (node (lf 12416606357) (lf 1144037459110920246) (lf 12416606357) (lf 12416606357)) (node (lf 16711885001) (lf 140752723410980) (lf 16711885001) (lf 16711885001)) (node (lf 139105000063164) (lf 91269531746326) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 14698373275) (lf 1135030260460388448) (lf 14698373275) (lf 14698373275)) (node (lf 1432213954964701230) (lf 138552290541646) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 1044961022799544484) (lf 140753059471464) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3178789) (lf 6789149504627947126816) (lf 3178789) (lf 3178789))) (node (node (lf 88859811120685952419553286) (lf 1117005965339246620) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6107553867) (lf 1008923971792142422) (lf 6107553867) (lf 6107553867)) (node (lf 1663147) (lf 1153025967607234572) (lf 1663147) (lf 1663147)) (node (lf 3211609) (lf 104464745218086) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 548883) (lf 3457381) (lf 7969849220534656024624) (lf 548883)) (node (lf 11879653543) (lf 1117019159478976540) (lf 11879653543) (lf 11879653543)) (node (lf 12249124497688531337228) (lf 1135030259722092640) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1957999) (lf 6936651389728249266190) (lf 1957999) (lf 1957999))) (node (node (lf 11476787339) (lf 125351036682247) (lf 17181573200) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 9298086850338686091310) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14564352197) (lf 1022421579084578838) (lf 14564352197) (lf 14564352197)) (node (lf 17114783959) (lf 6789194534027151147028) (lf 17114783959) (lf 17114783959))) (node (node (lf 12013723795) (lf 15301640197) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730988573316399126) (lf 8043699252721969889338) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2089185) (lf 1044959919931719728) (lf 2089185) (lf 2089185)) (node (lf 1157564759124410592) (lf 114359276273686) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 12819112079) (lf 918829986595848220) (lf 12819112079) (lf 12819112079)) (node (lf 125907840344261) (lf 136354475212896) (lf 125907840344261) (lf 125907840344261)) (node (lf 66528037642343) (lf 6789077436038792790028) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473719) (lf 7674728328156437577760) (lf 3473719) (lf 3473719)))) (node (node (node (lf 106501) (lf 3408241) (lf 104465953177656) (lf 106501)) (node (lf 12550774955) (lf 8264979109117012951084) (lf 12550774955) (lf 12550774955)) (node (lf 12322920481182758551622) (lf 1022405085738827788) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16040714415) (lf 1153012773601722382) (lf 16040714415) (lf 16040714415))) (node (node (lf 918813498284261508) (lf 11677319173) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781505959233624260750) (lf 12482723894) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16577667287) (lf 1022435873004388378) (lf 16577667287) (lf 16577667287)) (node (lf 141303956185305) (lf 104463537258516) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1253401) (lf 17046741118) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665754) (lf 8412697184591615311930) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 193520556703776) (lf 16845865020) (lf 193520556703776) (lf 193520556703776)) (node (lf 3195149) (lf 91269800181786) (lf 3195149) (lf 3195149))) (node (node (lf 10625756950164750401552) (lf 136347495350300) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 8486466154191170060422) (lf 139654620758136) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117020816129425576) (lf 87970325725196) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3195205) (lf 7010555471708161441828) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1630343) (lf 3375485) (lf 107764756545596) (lf 1630343)) (node (lf 90673421238057828838834188) (lf 9298086849239174463532) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62127843434569) (lf 1022399588314824718) (lf 62127843434569) (lf 62127843434569)) (node (lf 811059) (lf 118756785979406) (lf 811059) (lf 811059))) (node (node (lf 7600842263877932630150) (lf 119855693643830) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97318323159184) (lf 1117005965339246646) (lf 97318323159184) (lf 97318323159184)) (node (lf 12691792317210438467608) (lf 16845635616) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2056379) (lf 6493974572352735019030) (lf 2056379) (lf 2056379))) (node (node (lf 12416393365) (lf 1035945570965700694) (lf 12416393365) (lf 12416393365)) (node (lf 68723570860061) (lf 126457528238156) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892579) (lf 140752723689542) (lf 1892579) (lf 1892579)) (node (lf 3211543) (lf 104463939911706) (lf 3211543) (lf 3211543))) (node (node (lf 11611185315) (lf 15435874332) (lf 11611185315) (lf 11611185315)) (node (lf 14564270279) (lf 8486484171881704013902) (lf 14564270279) (lf 14564270279)) (node (lf 1941731) (lf 6936804511016068513804) (lf 1941731) (lf 1941731)) (node (lf 3408207) (lf 8560081975002093977638) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1253521) (lf 125353386082309) (lf 1153040264614051902) (lf 1253521)) (node (lf 130303739076749) (lf 113261375242286) (lf 130303739076749) (lf 130303739076749)) (node (lf 1008921229322191048) (lf 1022405086275698708) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8389566565) (lf 8559982885914686996500) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805715085) (lf 102263507779642) (lf 10805715085) (lf 10805715085)) (node (lf 12685090981) (lf 1135033558256894006) (lf 12685090981) (lf 12685090981)) (node (lf 1558312547387064394) (lf 1022421580158320678) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 1720444884832141374) (lf 96767089967126) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 18143888236565) (lf 125353251962980) (lf 18143888236565) (lf 18143888236565)) (node (lf 17114325167) (lf 125358687682646) (lf 17114325167) (lf 17114325167)) (node (lf 108203214782563847118798918) (lf 6936615359831718608908) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309861) (lf 6789194540624220913696) (lf 3309861) (lf 3309861))) (node (node (lf 8486285992611741450374) (lf 1135024762163740700) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758980291) (lf 9150611998930776129622) (lf 13758980291) (lf 13758980291)) (node (lf 8389533805) (lf 114358605185036) (lf 8389533805) (lf 8389533805)) (node (lf 3342681) (lf 8560226090190170095654) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1335429) (lf 3424615) (lf 1153029268558086192) (lf 1335429)) (node (lf 12416524453) (lf 1135043453861691420) (lf 12416524453) (lf 12416524453)) (node (lf 114912724033677) (lf 9298194966416557129828) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584210991) (lf 6936669404126758780942) (lf 7584210991) (lf 7584210991))) (node (node (lf 7453250302387237781643) (lf 7516422151) (lf 17181769832) (lf 7453250302387237781643)) (node (lf 97318524477583) (lf 9371909855430677545006) (lf 97318524477583) (lf 97318524477583)) (node (lf 14497235140) (lf 15234940950) (lf 14497235140) (lf 14497235140)) (node (lf 66527500640313) (lf 1153018271562596372) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 7748434236364146507923) (lf 15436128358) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1405154423445192728) (lf 7896134307331279798330) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 17114554575) (lf 1022424879901212728) (lf 17114554575) (lf 17114554575)) (node (lf 3195139) (lf 127553416003606) (lf 3195139) (lf 3195139))) (node (node (lf 12819062927) (lf 1008901980485435420) (lf 12819062927) (lf 12819062927)) (node (lf 1630279) (lf 15301738596) (lf 1630279) (lf 1630279)) (node (lf 62129454227529) (lf 82472767504396) (lf 62129454227529) (lf 62129454227529)) (node (lf 3277113) (lf 108862389141536) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1155205) (lf 3506545) (lf 114361557975096) (lf 1155205)) (node (lf 11745452171) (lf 113261241024556) (lf 11745452171) (lf 11745452171)) (node (lf 14027448519) (lf 1022418279878557708) (lf 14027448519) (lf 14027448519)) (node (lf 62129454063665) (lf 1153018271159943182) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1171471) (lf 963865986695086126) (lf 1171471) (lf 1171471)) (node (lf 62125695672337) (lf 13825065014) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430134423) (lf 140752723329050) (lf 14430134423) (lf 14430134423)) (node (lf 1153058410315186392) (lf 1153030366190682132) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 5972893719) (lf 963882479369502796) (lf 5972893719) (lf 5972893719)) (node (lf 105016045559987) (lf 1008908578629353530) (lf 105016045559987) (lf 105016045559987)) (node (lf 17248821457) (lf 1022431477373730878) (lf 17248821457) (lf 17248821457)) (node (lf 3162383) (lf 96767358402586) (lf 3162383) (lf 3162383))) (node (node (lf 2617548835) (lf 918836583665713180) (lf 2617548835) (lf 2617548835)) (node (lf 4899528773) (lf 9371873843126332932172) (lf 4899528773) (lf 4899528773)) (node (lf 1117020815994978472) (lf 7674584201973245181964) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3342661) (lf 7674692301558441803812) (lf 3342661) (lf 3342661)))) (node (node (node (lf 204817) (lf 3473789) (lf 8560226102284798001212) (lf 204817)) (node (lf 97318390292621) (lf 1135001672419770412) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192781) (lf 1022408384407977998) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023651) (lf 5903633724897170210836) (lf 2023651) (lf 2023651))) (node (node (lf 3288473615) (lf 8926396470) (lf 3288473615) (lf 3288473615)) (node (lf 3959840787) (lf 1008923970718318646) (lf 3959840787) (lf 3959840787)) (node (lf 15101272279) (lf 1022408385884373028) (lf 15101272279) (lf 15101272279)) (node (lf 14020088513050675347516) (lf 87970996813846) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14564139161) (lf 1008926172224684122) (lf 14564139161) (lf 14564139161)) (node (lf 139100906021037) (lf 139651667968076) (lf 139100906021037) (lf 139100906021037)) (node (lf 57731139018789) (lf 1044959922079203408) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326231) (lf 114359544709146) (lf 3326231) (lf 3326231))) (node (node (lf 15369314469) (lf 17046683676) (lf 15369314469) (lf 15369314469)) (node (lf 15638012101) (lf 1008919573745631310) (lf 15638012101) (lf 15638012101)) (node (lf 1958115) (lf 1153022669072302092) (lf 1958115) (lf 1958115)) (node (lf 3178833) (lf 101166210285606) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1646745) (lf 102263507337244) (lf 108864805060676) (lf 1646745)) (node (lf 8707655931444491223180) (lf 125356003328046) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1008921229322158224) (lf 1022425976996937748) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8121147479) (lf 6936696429023057936404) (lf 8121147479) (lf 8121147479))) (node (node (lf 14027071633) (lf 13690830853) (lf 14027071633) (lf 14027071633)) (node (lf 103366442500260) (lf 113262180548666) (lf 103366442500260) (lf 103366442500260)) (node (lf 14698569883) (lf 1022435873809694758) (lf 14698569883) (lf 14698569883)) (node (lf 17249067247) (lf 101165136543766) (lf 17249067247) (lf 17249067247))) (node (node (lf 33537051025429) (lf 126452763590758) (lf 33537051025429) (lf 33537051025429)) (node (lf 13624713411) (lf 138552827412566) (lf 13624713411) (lf 13624713411)) (node (lf 128108608413863) (lf 1152999579327774732) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260711) (lf 8560081971703559094304) (lf 3260711) (lf 3260711))) (node (node (lf 1384489) (lf 1117012562409111580) (lf 1384489) (lf 1384489)) (node (lf 14698537163) (lf 9298167939321234718810) (lf 14698537163) (lf 14698537163)) (node (lf 7315693645) (lf 127552744914956) (lf 7315693645) (lf 7315693645)) (node (lf 3473755) (lf 1153049059096592422) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1597575) (lf 3309929) (lf 118759067680816) (lf 1597575)) (node (lf 15637881001) (lf 11543167020) (lf 15637881001) (lf 15637881001)) (node (lf 936861435992506508) (lf 9372063007504822370404) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8523735119) (lf 6493974567954688507918) (lf 8523735119) (lf 8523735119))) (node (node (lf 81000833945388945089052676) (lf 11543085061) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015105904807) (lf 8412724199592309817390) (lf 105015105904807) (lf 105015105904807)) (node (lf 14497120404) (lf 1022405086678351898) (lf 14497120404) (lf 14497120404)) (node (lf 113643491687329514818043960) (lf 8560117993903508357140) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1243008891927830532) (lf 917511) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 1405189058262794264) (lf 927843785336537146) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1761487) (lf 16845832248) (lf 1761487) (lf 1761487)) (node (lf 3383707) (lf 6936696432321592819738) (lf 3383707) (lf 3383707))) (node (node (lf 1237135) (lf 112155286749212) (lf 1237135) (lf 1237135)) (node (lf 98531217785703672605851654) (lf 15435956326) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751456828358694338600) (lf 6936669403027247153164) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440955) (lf 1153035864554209312) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1105927) (lf 3252619) (lf 1153040264211398712) (lf 1105927)) (node (lf 26941055131685) (lf 125355869110316) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893198023) (lf 1022431474018287628) (lf 13893198023) (lf 13893198023)) (node (lf 974965) (lf 7674692289463813898254) (lf 974965) (lf 974965))) (node (node (lf 9961593105863934074886) (lf 95666572230702) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 11216124826914660876304) (lf 15301640246) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16577650839) (lf 1022413883174158368) (lf 16577650839) (lf 16577650839)) (node (lf 1153058409375531192) (lf 127553281785876) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 3825475609) (lf 1117004866700378188) (lf 3825475609) (lf 3825475609)) (node (lf 9224227824150620029098) (lf 1135009369001164858) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709622460577) (lf 1022431477776384068) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293455) (lf 7674674281662374150170) (lf 3293455) (lf 3293455))) (node (node (lf 11476983971) (lf 1135009369000722460) (lf 11476983971) (lf 11476983971)) (node (lf 5436416069) (lf 9298167931624653324364) (lf 5436416069) (lf 5436416069)) (node (lf 909411) (lf 7010510422517748121612) (lf 909411) (lf 909411)) (node (lf 3293511) (lf 1153025969217847332) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1187975) (lf 3383707) (lf 17181409340) (lf 1187975)) (node (lf 103915728511141) (lf 1008901980485500974) (lf 103915728511141) (lf 103915728511141)) (node (lf 101553901283135817486237712) (lf 1022431474152505358) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056403) (lf 7969669061156398088212) (lf 2056403) (lf 2056403))) (node (node (lf 5435957261) (lf 139647037456438) (lf 5435957261) (lf 5435957261)) (node (lf 12550824099) (lf 1135026961187029046) (lf 12550824099) (lf 12550824099)) (node (lf 136904298930391) (lf 1022431475628900388) (lf 136904298930391) (lf 136904298930391)) (node (lf 141304224653501) (lf 90170020102166) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12550627475) (lf 1117012563281772634) (lf 12550627475) (lf 12550627475)) (node (lf 34638576148527) (lf 125358150811726) (lf 34638576148527) (lf 34638576148527)) (node (lf 107598678076771388835266596) (lf 140752723837016) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211553) (lf 127553684439066) (lf 3211553) (lf 3211553))) (node (node (lf 56628540203047) (lf 1008919572671741980) (lf 56628540203047) (lf 56628540203047)) (node (lf 8560262142083443769540) (lf 9371981930616901648462) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1859787) (lf 8560136003903971360780) (lf 1859787) (lf 1859787)) (node (lf 3342673) (lf 7674692302657953431590) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1006739467) (lf 1105948) (lf 8560226107782356140102) (lf 1006739467)) (node (lf 1433647) (lf 138550143057966) (lf 1433647) (lf 1433647)) (node (lf 1761491) (lf 1044959918052671508) (lf 1761491) (lf 1761491)) (node (lf 8523800631) (lf 8560009907512451268628) (lf 8523800631) (lf 8523800631))) (node (node (lf 1543675923) (lf 14362001413) (lf 1543675923) (lf 1543675923)) (node (lf 103366442385556) (lf 125356808634426) (lf 103366442385556) (lf 103366442385556)) (node (lf 15101288655) (lf 1022418282294476848) (lf 15101288655) (lf 15101288655)) (node (lf 17114718399) (lf 103364159832086) (lf 17114718399) (lf 17114718399))) (node (node (lf 33537319477261) (lf 1144052852877934716) (lf 33537319477261) (lf 33537319477261)) (node (lf 1613893) (lf 126458467762266) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394310) (lf 6789068428839538032652) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522861) (lf 8560118000500578123808) (lf 3522861) (lf 3522861))) (node (node (lf 7046766631) (lf 123152819290140) (lf 7046766631) (lf 7046766631)) (node (lf 8043708269824413548682) (lf 9372063002007264231514) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315497005) (lf 6124985643284297842702) (lf 7315497005) (lf 7315497005)) (node (lf 3375457) (lf 101166881374256) (lf 3375457) (lf 3375457)))))))
set_option maxRecDepth 524288 in
private def p32705 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b5c8eec80d108e21523f2c7e50e9b212c3a651c782a6471a8edc05d0e4a20fc3c382bca39f06bc8e7875091730a1c25188b88e8721343a151d9a39a1c8a8ebc761036547563c587fd0e7d442607f81268e5f4424397478d908e1e328e9c847107b20f432947e9907e1fa28e8c75d0e6f212c39b51cf907e1d828e2d1c5160d1bce33d8619088e0e5c379914f0add4736426872ea3970c1c88951c982aa471e07a807aa38b0d8456351c381ee01ea8e0c72f109a1d3a8dfc65f093146f626a872780ba1c9c3f551bb8fd220fc3ed51b98d9e0d6a8dbc049055d25d639d876b907e1daa4b9c97312ea01ea8dac0ed00f546ce0ab807a8ff319f423e84f10ff2201c3d188670662170c37950c38c4219f486151b18402071a8b5c6cb0c5a45aa8d7c7a50f5a1fea8d6c6cb0d1a189438051738d8e0d848b946e18d9a1b828d5c6c90dc11f8e42387e29047185422685cb104610ba3eac8070fa94296309867d214946a607c807aa1b71b1c0ad90daa24f1eb43d2478f8f1e206641a881890bb1b1c1b091268ddb21743cd864b8d861bb4325832ca34f434c42751a585620a9a8d1c0f908f2468603c82cea33f1f148cec8531001466e42787cd90be1f32897c54b225d46661248dc6a32f19ec30c86eaa32b177c33184faa3270e6c2b75179900a45e28c8c5ff0136432a8c7c3ed0839455e1eb807aa13b1b3c84d8345213a0b7c1709156a31b1d8c8c5c72700b9426e36785e7047208ec84d4795907e1e528c4c2190b69208e41188530f9d1fb63f687998ffa1e62253c47d094d1c7e38f877aa30f1fcc37551858c261baa412c8250b951c6e38d8850a253113431e47f38d8a2174430871f0e36213c3f991290b761b6a89fc6c507ca17ec89f51838e3e213c36b5181846a17a28bfc393083945f63338498a2f7217c3f851798d8a13cc27885c122991bc636186f0a2ef200429751758c3e1bc285fc6cf217d433686687cca2e719fc37748058d822174430871f0e36213c3f991728e3b1c74402511180ba444418f517389e613c42dd86430da945c6309867f0dd545b62fe916d0dd50b2e241848500590b1e1658071058d45be31086c30cfe0d9437643f587f20fd401645738a9615ca87dc3ed21f545b689986daa2d70dac3805169842608342b251678a9e154c0f750a5a14a1baa410c71f1042172a8b2c5cb109e217c41051638e3a1fe28b0c5fb22bf1b0c8ad86d522bb213c38f87f110ba42da8adc3e70c3e1b0c31f86430dd611d4277515990a61fca8abc3fd07f600b28aac3f307de00b223ac4750fe510ae215863ca2a70d5c3048274a2a316242b8514fa262218a8a6c6490dd5452e2a885530059452633e86ea8f8f20d43e351478be611341f1809b081545164288853105d450e84f882ca1f7182c87d514187ca1b0c89fc8610e361fcc42e871f109e1b5432184eea27b184c89dc6c30dd944e62a686010ac944de066823506d20aaa89ac235055544ce88d885ca263211c40b50a3a146172a897c39b0ae544b607882cca2331bcc88c828ca257172c3fb88351049430e362822706c6056c86186f2a2531b1427786430db1449e169832ca24b16f42e4863d050610c2891c22705a60cd2375c6c30dd54486277840b223f1fc442f87c2a23b1fc488dc85f109d1e0641a8780a2331e0441a8864a22f07b431481f0a22b01340f6862921b9444e18e805d22231e5c393c82b0e4d443e1ba83aca21b03d40da40ad806e0994056510b8e864426426875ea20f036c0d6410982160424334510585b20cfa255c4ab095e19a27bbd1051ede082c7bb5105840e08247bf51038072053c03d457b8a9e15ec2f451018372076a87fc04f06f20fb41d550fd8a9a15441ca4f93841e083413a4f8f9f1e3e4c1df8f9c9f1b3e347cc83b71f253e361de83c31f193e3e1e383c31f1d43ee367822f0bd143e631383ed0bd143be02690eea1ef0134108807aa1eb081c18b50f389f217a2878c22b0c160fc42f450ef83e200ac1d744b5897612d433450ed879a10dc23b50eb809e0f4403d50e99f4e18dc7cf50e784ca0b3a872c54f0d961a3433450e384d6437a870d0df015e182c13a50df806e02b23b4c84d0ed14376106804d037207c23dcc84b0f7111ae235807a8dbb1b043cd87a30e3e1c7442787f909e213cc32185bb0db9436e199865109e9436636486010dc5435e1ed807a904f1f242e5871d104d43560b081650059434e42f879aa1a31b0c169867f066a42c437650cfa16a14aa866c85f0ffd11d638d886088df11bc0398474a197112c864c3e30815411e8238dd908064122863c0cd05551e76361879d0f461c6c38e88610ff21bac2e084f2a15717fc85550c58d860d8c31082270de2430e8588330a1830b6417e45638a9a158a85fc3430baa1b9a85ec751107e1cea85dc48121731b341f884faa16f1b0c30f83e70dd6192427750b5a13e1ffa859c1d9215b15341c98568a1531b0c856871f109e42a43ce871b10c21bbc378863f0b721b5a854c32f0c8a42a2858c861215f214c3ce50ad8d861e6c42e832f0c961bba855c09b049d42a619885bd0dad429e36187f10fe61c7c38d884f10c21b542dc86eaa14b172c43090a390a6208a850c2d30665427e42f885ca13b13ec3338344a13713ec245848d005942661f1839b085d16be0378075059d16b62d680790b5d) (ReplayFast.packedGroup 6 0xcc2940c22f067d49fe16c8668a4fb19cc335926aa4f7218438d86d4a4f317d493bc66f0da949d61179104a4e708e411d82caa4e3022486f526f839e09d28b4c68922d149b62d19222a4d7429c27785bb0b821b5489986eaa4d3427c27785c10dd5499e2c386b6a4cb161c1cb857ea2d3168c8b45263a2c613c292dc3f10c060e4c9158531083945a62bf85830b9a18a48b4925b03d949862408496a4bf44cc36b525d8c5215fa92dc1b90ac949661ba83aaa4af1204915922307260f74275815109394956912844b23be2162929c6250d1a0f3c1ee857ea4a3189434685850afe493e10985b6a49b11fc24b40c5846e0314155524b842607b2924c1c103d9491e8ac84eea48b0e0c3d5805c871f180c1c78562a48708d4157524186220bda91fc6010ac548f638d8842a477087c2d852398fde1fd291bc2ab055a08cc0f85235894a1f8c3fa52338ef21c8a918c235067d48be0ec82f6a45b3c1c251906ea4571204914c393092d489e3a68718a2ff180c8bf52258bf61b52911c6030726158a910d11d0db1211e2258846a43f18048d5521d8cd6486e2fd91c7241f447436a51fb8fa61fda8f6c6070dc5479630391aaa3c712b427551df8e3a14aa8e3c47d23630f942775193843a16c28b6c3e709dd45061f284f2857f1c8c3bc82bea24b132434c5123844e0cd2890c21d0b6944663e887e3094944261ba83ae8de71b0c37950e7805e478a870c6c123bd429636190a490470f8c41150db8c464492868c6c3223142863629120a1331b048b64f1f87ca436a3fcc6c70ff1217e01b90e090a71a048c9484d8bde4502425c36121a1211e30d9098908b152c907483f8d9a47ea41dc6cf23c920d60be91ec9067010c884482b8436471a414c6c31e3d209601991b0903f0d7c891481381e2439a198c6c7066115662a485588adf152c2b741c9806607220e5c0330395071e01981c6870700d41c14385806a0e12050c02f01410276017809c813f00bc04f40a3805e028a094c0430251049e02181268257010c09541258086049208ec031023902e602080b8817b010405e40bb808202ea060c041018102fe02080be83c701140f141e5808a07920f0c04503c1047e018811e870f00d41c341cd806607320f3c04503cd046e018811a90171b1c850439f808e0e7a1d0c04707410e76023839c8ddf1b0c37745718a9615c23e2c8530f89201e429880a8ca7217c32947e190be204a3dec85f0fc11ece41587b28eef20ac3bb476d90561db2399c82b0e651e2641587888e7b20ac39e47b190561ef2008c83f00211eb641f87b08eeb20fc3ba4751907e1d423a2c83f0e891dfe3d6877e8eb71eb43ad47c9900e1f223acc8070eb1203641a88248ffb20d441947ef908e21123dbc84710191eae3d587b68fbf1eac3f747c18f561f7a3d7c7ab0f811ea63fe881e8f171ff43d447798ffa1e2a3b8c7fd0ef11dbe3fe876e8e2f213438b472b909a1eba394c84b0ee1194e41d86528b9720a42e5405d8e560172391c72900b91c86391805c8e331c8402e40118e32004238bc71700211e963d287ad10d244ea8a8c6110a9645428bac6c322e90cb6363832c866b1b1c19a432f8d8e0cba199c6c706651b5636086d48db71b0436d44f38d8a13ca277c6c509dd13c636284f089eb1b1427a455b8a92156a2aec5490ab9157e2a4855ea22b083488a5117809a445a056c0f1015945a62a69168a21f013c8875153845e454a89bc62f226d486630f9148a20b1b3c8825101841a44020f6c04d03d907be02681ee83e301340f841f5809a07d21d7c04f075d0ece02783b2875b013c1d643ab809e0eaa1d8c04f07611c06365870083e701340f941db8076076a1a3c6cf068d13ee36684fa8dcb1b2437240b3806e02ca057c037015d070e2a981c286fb15441be40cf8092033a2c2c54f0b0904b6025812c816300dc05840b5806e02d22b2c54d0ac9159e2a685668b07153c2c145818a9e16022bfc54f0afd0e5601e8394867f1b3c19f43418d9e0d021a1c6cf06850d1636783448ad315342b446e78d921b9a371c6c90dc546563669194a2cf01348b350fd807a43f26ddc247048636ea90bc0910bd1046602e81190e861c8a90acba914fe0acc5235213875e15441bd8668891319a408b9210890f121c244802ca42317842ef80972295483e30c8570a41b195c35b520b80920134154520987c6112c21852079c8e0a1c7f452058d16136c35d52039f22155c7b252019bca3abc0bd8f88a3ff05540da51fd82de05ec6d151fb890219a28fcc4e70d6d460e3609182a3ef465c84f8808a33b152c30e868323ed21468ce8850a3ef077c2b846ed8d821bb28f9c13b22251e6e01c803d23e51c7e38f879aa3eb19bc2fa86d78d821b5a3bec8350ef947ce271849ea3e305d464f51ef807200ec86046d98d821b62795cf2b1d1205bc7b3511b84aa17a278fc47d09e11bb636b911b0dd91f4e41a87d29b5747b46d581751e3d47b60b7817b1b3d460e8c1879aa3d71b1c113835f065947a63c087a0907b211c23d883ca3cf07e467d51d9a3b201728f2c29305360d1a8f1c05d23b2028a8f0c039007a12723f8c7f110be1ffc2954817902e211c3e8480f906a203a3eec4e30935118623081b10fba20ac3b14725907e1c9402e47658fbe06bc3d58764a3bf19bc2fa854905f60be40e283490ab6)) (q (ReplayFast.packedGroup 6 0x18142b14001808e392425e80451c5e011c7248001074a05240a590ef1c7639442bb86971ca900060008053074a048c02a8e070fce1d0c08e43a5874a011471780471c9231a463384c080ab014c02a814702963894728932109a90e961d280471c920f3c1e58077093611fc25cc48502590e9603b80471c9231a46338105074a38ec17384b8874b011c72483cf00f201dc03983a48f671ecc3f544c1825a00a4087857d075d0e960228e2f008e39246348c67074a07c401381c1097312e409643a59ca2011471780471c92012c6348c670aee15f49ff8e55021e1a5c0968875074a01ea25cc4b9098219a2a02c761036143be03b807521dd500e10881f0a80304140a2c14502594ffe2bb857d0d6d4c860238e490a4e14a472683cd264212f4014812d00de43b29fec0f121bd4fee107821d0b054c1623e9304a7f30b7c11c833ea7ef1614925857ea7eb15a410c85629507115c2288a82a73719b49cd53f38d4e19a29f8c0ef08454fbe07a91fea7db19fc89d53eb83360d129f4c54f0d224f9e23f8668a7cb19f423e926aa7c7497c37553e188fa4f7a429c54b10a5426e33384f721360d1a9efc6d5223a45b291ec67709921b5491e86988fc31f8442751d78e4a475a9eec3e3085d4f6e2ca8698a1f3153c87c4785a39a1e12421c8430d314f6616e810905f94f5e89d85c306594f5634d93d38fde20c29e8c6910afd4f3e410877aa79b156420293cb8f9220429e4c65909061adc9e3c3d707294f1624b849f0cb20bc435d53c38b461af29e0c39b243221943e9842ea77f45b49ded16310b21b6a9ddd11d09e14ee630985f108ae18e29dbc587056218ea9dac58724454ece10f8324a763184c3398595270a44ea9d7c467231d42ce30590b2a6f30fc41fd8394a4ef17bc93b9378a75b21944319241901e1fbc2ad869b038a49029bcd37927560d3c53253ab8bde1b6a9c9d39310c94de62f7937927530d2436d53a78726180c2b482f509394e9617a849ea747059c84e53798bde1b6c36a83510c7e286c2f78613045e44141ae913b10ca1ff49bc85870c760ac453b93a183b2181413a5379a6f2076453b5379a6f229da9cfc807105d4c1e9838862a73b11fc275539b8b2a1562421c807108520e63bf88388b53180c20e84250ac603cc2d585a900f54e6613e8279039e08c40165397869e1b6a9cac5890ab14e4e3fe863aa723196435e538f8bde1b529c6c16721754e2e8a186eaa713115c295538787261272953c605254d4e168a18638a707169c9248584822304b4087c111021e19a29c0c3ed0c5e4ae29bfc0ff02394aa62e685db0841109e2d892a90b6d107e21385d3083d1d96071876508b94df63cc8748a6f70a8c95c41e38ada078a9bcc6050ac94dde07191d6a6eb1d340925373805e037c38c537181b600bc02180ff0e421d0c9b5536f8baa179c211536d82f6028a9b5c17b02354da6080816f02354d9e3d78756a6cb0dcc1c142bb8e461de415d53638b6a4d8603a84eaa6bf0f6c1ec807900ee1adc192535d81f211e29adc06f09d54d660798476a59f01d49675357824a00340f0532381064c8c97f5355859a086c10e86bea6a7054c0da535184360b329a7c3d107614d3632c8498a69705549a2934980e606d29a3c5cd0bb6108a95cc60b25711d2e3d5874aa68b0554275534380f201c423b534181ea0b3403a81b4a67f03bc8ff533d877a1c9299dc07905994ce62e985e704e94cde30486e68827104c20c85e8a66b080c0198043026a462a999c4eb0d1219a2998c48f0cd14cbe0898087067605b2996c1130cd14cae07f811aa65308340f653278ac216da992c10102ea046a991d31701414c8621b84bd07554c7e04380aea63b1dbc3a4531b860e06dc0f2531980fe02ec04f9317a39a1ce298ac07f0179192e84f90d30c954c4e3639311101a1e84432864aa623191c327930fa2764c36858832ca617022407980aea2af00f48ab5309819a0dc2983c7ef0d354c1633b84c909494c0e8ee8558a603035c06a8f72a5ff020c05d52fd81c6036470f52fb878a355a97cc14f05f91ea66a48cf70ada35722d0c7230f52168297bc07125ed407e7ba901f0a52406297bc06f06490a3e113828ea5eb01dc192510987964422979c7ef10c54bc60db81c6a5df09840ed52ed804a437a85ad0b50a5d4bae5a8844b16c54ba61a892e78bfa1b6a972c6cf05b20d142f08668868708bc1a152e3a2661b6a970c0ef01694b7e08d87430e9d4b760e290aaa5b7188489d52d98f9a1f0a96bc20523154b561b5823522d6196c1a352d38cd61b62968c7330e8d4b3e03782cca59b08d41a352cb87ca1032963d18b258d4b263108aa2a58f1fac2684b13963e112c58952c58c121b8a961c67f1585434631090d0a5830f742db52bf8b920cd295ec5bd06654aee11582aaa57308ac2f452b78d0e138c35b52b5867619a2959c7870f2a0c7a958c6d522661bba36ec34f02b61b72957c5fb17794ab6042802ca55717f436a52a98d1216123fcc15b0ff14a9e0ec8564a54b453c8ce478f8f1e0c32951c2d906814a8640286eea31b46340d6529f8e4a1cea94ec66b24494a6e2f38278a5330b4c19746dd8dba0cba94bc60303b54a5610881f2a52711fc24c529182a60c92947c389092d4a360378478a5170b6417c528984da17a2943c1d9250b18142b45283844a) (ReplayFast.packedGroup 6 0x204a15ec0d7057a50ec3c155498e124792a47c085291d0a4e075829280030104000544781ce511a92cc3cb24b144560dc9114a21f0f2c887510180764402aa3c62f019a0abaaa2c3610f4a2172aa1c22506c20cb2aa0c68d27ed49ee93d93ecaa130b74a84553f82b613caa9ec22b054d54ee279953988ea44ea987c5b90b7a4c3a8d9c21b236502c61ca8025016154de10a8261059d54d610e85b68f6704dc1b984a3070a1ecc268553381e602d2a98c6070dcd54be1e68437076154b624986688253128c0818128aa57009c0965529808604dc39255278ac6076a0e4c1ff0aae06dc0e4552581d6033c1499216aa4708dc1519216aa4318bc223551f841654760a18724aa3700d43d68725000b00141c1551981e253c2a8bc0f70369545692885acaa2717342ee8274aa23007c1ca550f81ee47fa86bc21d21ad543604a80930bd1542e07b8478aa130b6c016532983724ca2a83c5fb07ca10128e1c147238549fe367927eaa0b18b41b78700aa070b6c16e83f4aa030f8c20254ffa28a18f2a67c6590d750eb61e683aca6b74bfc08194ce855b01cc9ad42a5855a177415254fd8c021b9aa7dd10529f3175437354f790d21bc2a7ac861215e4a62a73d4e7083953ce8a583750cd20b7c016455f90ae203c2af53958bda4e52a78c08721bd53be33593e2a9db02a4a75c231012d53a6113884aa9cf182c86f841ea9cb062427d52df81fe4b7a995c13126554cb6a328124822b045499654e380fe538a856c6032159381e03a8e06a9c7034c04f54e184b617a2a6fc1b703c1537620980aea9b70f3c03d54d981065252a54c171005e038c09994a8a86b50d45cf54d7a00a0c147fc54d587861c92a69c6a5021d53361e78155095a0ebc29a933284fb0f74a66427384e6175413e54d182524d9c1d054cfa17a0492a66c1552919532e1e68437075553260ab8324a98f05d4a6054c581de437aa61c41708e15306040809ea39f04cc8e78126a97f120427d54bd826a082ca5dc125063a51963cc8754a5bf04c496f9464a97301fc06980baa96f055c87b54b5879e0eaaa59c08501ce02ba875c21921d552c6082812ca95f011c99e4015802a007403d54ad8026006c03d54ab85ca19a29bed37d023d52a6021918ca94f0ddc1ca54a5800e027aa51c68b0d120ebaa50c04706e64912a4fc5af04564b3aa4ec37522120eaca4dc6270b014da609c9368a9330454240816ca92f022404585e88fdb13543f6831ea92b10b405d549380620462a48c07f08060282a47c0e721bd523601b80ef00f5522e1ec853d08f11eee39587baa9130dbc0f654878946049aa42c1010235518e12280a084a307f4a31424b849616f4128532787ae4c9aa41c7230f320c5a0f2c77103c95206019813700860f2496b547f84060c1418b547d87620ecc0398025019d51ee0fc81b7039551e610f82170ac951de23f84db093551d607094048527023c14980cea1af03e486b4d79810602e241ac8351af205cc6c04c39987205fc0b98c2ca80f09d413d80f1015d4db62518c9aa397036c9b64e49971216245c549fba80e27ea677d44d1c91323e69e8c3b1a2a33bc647820b005e036c09f91caa8e7012402f82af059951c657e946f86c22af2a36c0d518bd51ae31b8cc8a8d304ec08d54678262519607f8124a8c70c0c18b54518b1e2e526a1c7fd0fed2f262c48bc89a7f34fc6a183bf1aad479ea2891e719c932a600681c6987332a40b88c38a8c3344c0bf8c36a8bf00ec01b827aa8bb462c34b8797063d516e03b9348a8b3039406b8c5ea8af05340da545583220aba97ac54f0a9a087c97a85b2a8a718241ac86e6a5f34be41925451840a07fc66b4d3f878e0f0c69f4c7598ea05f40b98c6c98eb31d40b78ca8a89f036c0718c3ea89b006c02f80aea897283465a5449808a010462b5447810a033a7c9cf9303e15116a228d0f03f633eaa22c20903fe33a2a0cc3cf2831510e1438c64a88318dc68553b18bda4ec2a1fc589174d50f609387e5099d2e862c48ba0940b163c2ca8a0494271fac26a4a0d941a284aa1dc737017150de2a6854f286d50e668e86971ab550dea1a8c010b2a3022a1ac58b0b1e300a68bcd191a2e100c61b5433883a00840574cc58aae3312506c54f141a163c4e754318266049aa17c04700863242a16c663092d50ae7289194a853195c331854f0aa2130c21b83aca84f47fc0da814d284b198c24c4a0d8a9a153c506858b140d508e2a7855303e150862a6854f0b59507e6aa85291ab5507610c8276a83711f427850fda3ca43f2a0cc54f0aa212b41d75417a39a02726afcd5f1ab214a46695415860e3212728c0391ca1504e03380690369284e2a6854f141328245098589141d1eae291852107b24d6c23b438780ba1eac1c3541187a603cc20b8478a81f2184197d0af065d50369c29196a81715342a7806500c616c2a04cc4302f631ea66dccdb0aae345aa03c9fd0b1227faa02c725280948ce91982b8a643055c03d821b26414ffe0ef89a6a643085c13b52bd81e611c2877c16502c2452a72ac609235539460838e49810e452a71dc54d0a9e01dc03a85b09c0f01c40da4c698e0646aa43ac3e709e51f9e42b884f0ffa434c95e86388e4f0f6c2bbc0f908ed130630986732275000602180011c2912f639384ce874b1c8c3cc90f480ab17342ea82aa80a7))) (q (q (ReplayFast.packedGroup 6 0x59b61b086792cd959c689388690f46458c23e913b2cdf170427a566dac922d9ab35c5e70551599e33c866b10b9599606682a8acc3131424c540f86c20b4cb32966106920d644c08a43281e28eab30d66506c21ba434a85032cce1c4c8f286e1243e182451f8a432cc228d2b34c1710a5d599eb328359147959961a4965dacba550ab31ca5102b62622a07c15b281e1302b30c4572761597e32684f4ab5b56b427a558f82b6563ab2ed12710d245cab2dc5c322755966228852aacaf0894b2b56498c3e44ea42ec2d306c24c3c36b885d2c91595e309951eacab1a443148580aca7094c13185e8aca31e1c15c54e98c4253a2b27c22305660932b26c6f90e1d592e1a789caac934c3c92f485d909e170c869885ca7a318a49e85647a3060cb2b22c5db05514e7e2ca939eac8741c478c830b1fe95906309861f17ad58fe0258049034958f61a59542ac770894a8f563987c618e4932842eac6f01c40639236aabb08ccaae56358f4a0cd293dc61324f52086113882090871654421939aac671b1c112959d87c65672b18c21303e558be0ef95d4ac5b19cc8c2562b905258a623a9148ac4f184c8a45625aa1a05b2ad2c34b044a17ccad25623a1621302b10c54f0b5a359ab0fc47509e158762f382aa9043188c1f18820abb70f9caed561b8bba09e2b0cc61f0dd521162c588449803165460043a5840e0e92b0bc5ed101958562a6910105ed584e5df8bd9089a303aa2fc5e707f60ff4a2f802cac2302ccaaf808b09f5583e3478668ac1b0ba4334560b807600e417e56098c3e0f8c98956078e261b92b02c0ef26a5580e0b38f1e8ae7077c2b9448ba32a122c27d420d841a07bab00c47522d916fe2e385be814301fc06980a0a303083c162416b8d9618b48c0416982d605a48a5533b80e64ceaae5c6cb0c5a43c2246cfa51d8205ec6fc448b89161234ae585e8abff1be40d255fda44e049aadcd50d2b71366e0c08d9aabf74bdc9a955f986d648c2afbc6250afd209e4139500abeb1ff440155f38c0215a2194c329101957c601e803b0ad157be02f802cabdb0fc421155eb8a96186c1f3880cabd3525c05955a5ab4a0ccaaf3d5090cd155760f5955cabcb0b641a355e382ea36baaf0c2d91e3d577e344857eabbb196c35e55db8c462032aecc04d009e16123bbc5e704ed07860f087770ea5575e16c8f3eabab18442c786750ae1574e11981c2aba3116406d863d2b9f170420555cda3a206baad9c54b2b65572e11b8233005957262269500ab8f0ff41fd9509005a57160e782f6ab87455420e55c18c2a56d2adfc09107fd56f6043816c907320e431e55bb81c6473aadcc11502d956de2f685950c7156d62268638a73f4e6c9cf8638ab671a048e951a58c7646942b855b18b0e4a9aaa9c2db2aa556be312868d0b0156b636387f50ff6474c89385c70669554e1169552ab5708cc0f581c2ab5300ec01b8272978f17c42f68bc6ab4f119c1f68422ab4b193c40655a3a06e100c6ea424d813617fc12655a180ea01bc162559f9d4e37740bd8f82ab3b17fc406559b83023e0aaccc37707fd565e11782d906a60d1293ac35324e956561f384f4a25318548944c238b2a308a966ce951e6e05d46e54415882a106c2f44f3f86d64b326e9cf3f1ba605c47bd55939e823df40b88dd4ab2305f40bf8d88ab1f0f9427a558da92e02baa03d407010e09eaac5c21d059956262f6859527364e7c31d558781e202d2ac2c5cd0bb610729d7c607275d560e1bf939aab030dfc20e54f9a9f20d12abfc5a32af71a242c04f71aaf63dc2abec3692ab13c7678e81791b5155ee6e281711e6155e67ba8e9502de3cdaabbce9d1e8205d46ea5575809e0ea40165573842207ba8d2c1dd234944ae89584f4aae303cca78556fa2020a9c15782152ac155b610e82ce9833163c60c556b80e64682ab4c27929660a92ab3c0f9059d559620f8423007a4552ab1c2af2ac303ac1674f1f846a0da41a345cb87ca172c40691270fee3c7a923d14908fa491c430555f810e02ca937c22d24dd557631482a7276e1602aadc5870c75556611a9104aaaf17d4337855aaaab4be417b5553839e070a235c46d08d555462ca930709814e4e30985ed098216549c9554f87a20eaaaa6c6c30c42089c1b1880d0f421fdc19a865109e94f3e1598223279e09329ead3d50c755516011822d280d497e92f913a8f1f1a0c0ef878f0b1246723f6c1430fd94cce2a793328de7152c379527b8bde49eaa66d419299952861db94a0a97704d4a5d547380c651ca9e4c48f27914e0e32d9382a427013c90948238be2208a850c3e52141547e33f95448f670eec3d954ef8792547a8e7c103239d51fe099947ea78319cca77532381a64c8a9b8c13326e14d8e30f93c0a6230f749b145bf8b7e4c42aa1c2d32a8555063129540a7db184c9f64129826e04a2aa5c13b023d470e02591c2a90b04eca4254d981b25362a31c0dd28c5525606c9494a93b0f2ca4e5487826e521aa48c0d9292133be01b8ceea6d704e49b5531981a64c629b2c3bb26c954de09b937e83c707fc0f152b78406071a383c707256d53ee0789536a9db0d54a7d543b87e653b2993c219264d4bc60fc92f0a73717b49cd48538c36214a98ac0d326294bbe10a92eea603036498052fd81ca4bf2422c67b108920ce0988832903f1b1c40f48138436) (ReplayFast.packedGroup 6 0x6145d886a116120d5416c953116ae17dc2aa92b1228219b43fb92410fe906164eb866b0da21a8458486cf0d2a2eac38685ef030a092c524822f0c161b540e2885716d2206487c8ba50b1e58bcb0a9381150107165d585ef0cd61b5442b87fd175618543508b090496292411785ef038a0d249d8830084970d440e2cbab0bde19ac36b88550fde061433c81c50d3213141258301973a21543f78bab030a071433586790d360c443508b0905b24384090812310ae203c36886950e1a1b0441e9681060211fc0968f1884971b4434a870d274a417a0e2c58724464ac20c2cbab0bde19ac5ab922510ae1f1c3be87fd030a2e4c22b831314920d4404d840b081e092c2e4837f0b0e4ac485581c50acd0c4e34f8b56830b06145ab424bab9e18e20c2c527175619ac91288570ffa1df43e385ef126224b49d3831516d213fc5c3869f14920d4404d840d08160dfc22c8455030a161c95886370ace071412541858cd6489442c875910aa1fbc33c86990d360614189921b09791a7e335922510aa1fbc42b880f0d422c2433c919f0d360c4416c835305ee48bc0e2966d17390c565d591470c2a1134ae48a490c720dfc2c380532561061633c83150d3e050409e8184a3bb11f48b65059aaae477493c47e7a4ea066cacb46a1872241645c989d70d422ec41a7866b126224b416986792b8629245d585ef0dae215c42a884f0ffa1fbc86991eb2d46202c2e1919f0fce18ec34d8699078a039418a831324651de63bc82b8ab870d3c2fe86d7109e434cb5252dd86b6417a82cc3910d422ec45d585ef13ae0d3c33586d910ae1ff434a85270e1e0c9c96e815902b62e1c85d851916ae11bc5b4845720b2517c8cf835aa5bb0e443508bb1175617bc4eb834f0cd61b6442790d310aa1fbc42b87fd0cf2202c1128a49233e1a64a2f84c916d2147c5bc519f8b0e4a9c95846a18722275cae18a4925ba2e4c8cf87a10f461f1c8b196a916ae46445b486a10a322e1ab54c6950e264792b53c15b10e9467e1c895c3149208944eb834b25ba2e4c405815902b62e1c85d85190a2a2d5c5b48b792322112c264919eab87182496e86950e2646aa9d3c3e507c62e1c27f8b68a5bb0e445d58933125e275c16986c70cf2514c524834b044a5a943d0879f101e1f1c3be87fd107a2e74300921f29fa4b742c396a716ae4e9c8568393274a12140e9853d2b855a9e2f9809b215607142b4837f25962e1c27f95c116d14e96856839327494b76911913925ba2d5ab52c2250696202cb51c15b2d43140c5c3569fa216047ab4ec49f09060e52b10c0ff292558562a69620ab371994b0a525b82f6566a92bd25b24ad592633e9648ad37153493f4bc78bde2f1ab4cc54127dd4eb633693aca9e7013ca79569780e216daaccc3e50815560e40795829837162c60d409181225662afbc68d2bed171e3fa87fb23a6449c2e38332ad2b06fc0fa56938a362e02ae8c0e12ba15a1630095f0accf01ac01d803900d20c9417f519fa33e14aa238c06f08e1209e1f18826acc3112ca8055b78bda4f4e2ca93db27a6517aaa8c8010a5551e68d391eaa8bf18542288638a81f11445ad539386fe161c91f51eb85a647aa958cb9d0b2a2eaa8b9c227065944a62f89128a207185422895b69257174c3734391872245ca3ced1dd0da90e461c8879d05a619e41b088630f1a554443090af281e24ac29394fd0a06440cb1e889f1476290c9c98a3ea20721e44e489d127262732495c69507221ba4a0796068f3b503c99b83908d43056c8a043918722599cb42834f13020e44b33834f10c6219440783610cf20b4c36386a1139a20f44e846a18cd642cc95889c28d3b08b40f6439190c20d84169879d16ee0e445c2967308fa4afa1c8c861215e2754b1e8a471256249c43187ef281e19e434a84810d3a19b45cd92a7250e1814a2f83910b0e0c4497b94790d42440cb30469d8a0612043ce8b7710c242bc4ea963d148e24ac49388630fde503c33c8b9109921a74188945f17364f6c5d4479d93aa14545c282d30cf20d843ce554586fe125aa2fc1d9250e1814859838b245e551416e950928be08c4a0384faad230dd41ca52bfa15e456495f568fa54e3012a2ac19328a95a36228863cad17184c31c56898c3e56723c2c785057143c6366854f0c5243c29eec44b27b950f609b943cad0f114c2175551808a010c18753b78f5e0e7a9d8d2a7276e4e829c9c3610982218c3f78865101e19e416986c70a9219b49c9955127624e6c9ed91d301ca0c5418983c108fa12f2b3dc49709320e34b3d52bfa57e13d2958c5fb25615a161a69666907b1fbc41e56838bb6109241ec5490cda20f4b40553b8d8e08942f9880c8f3b056c3ce953aad034e6c9ed837f098a125ab3fcf8902fe37929edc66d27b52ece2288457176559f61ea849cac035804b24553b866a170c2e4953aacf7048c03d566d8cda17dc2ad56658c5e5992a07d66d06920d84b33940f22e6218485792992ce759cc4ea566d8a320d241b082d30cf259b4b33930f281e59ec30f913b10ca218443387c7215e1c7494c8159217627545aa9669889659a2b3dc3492cce503c5b356798c5e4aeab3bc4c90a5559a6b3490caacdb503c1a4966717221434b365675847a0d6ab36d66d0692599ca0789d4acdb0d24a07966706c2140cb368861215e4a64b39c15b1709)) (q (ReplayFast.packedGroup 6 0x5ae40b1834488db306c698803d0bbe198c2e7838d0932048487e846d2e36029c21150fd926601ea610cc1b030a173cb724c1b9a62306c610854d0aa20f2c1ca95310cc60bc4a0c8498984334c4b928d5f0a9e308487e83d307aa2e94b9787a90a522e4aa35cc070b12304287ecd31183615342a883952a6243f433182f109321acc0c24c21983634c4b928d5f0cc615342a88c2121fa0e54a9897312e564d4c17880712e4e1262610cc1b28a634c4b928d5f0a9e01cc03c83d3059e4d4cb95946b18415cbeb978d46ae575cac6634c1b8e22358a60ccc190a9a153c5d38c1b18414bee97d83c9078e354297dd2fb1ab95cce1de83bb1ab95cc62a78ba4ae5f355c2b68cf4ae5b054c886572b997a15b4668572983360aba97ad2f51acd157e2fa866f0abe49e2b93c1570d660c92b92c54f0aa6500a97accfd0ada353a699cbaf1e3d34c62a9854d1a62085c0ed945305de153c86e803b1abe178433292f50e22359c6998cfd2d720d145d2856d1a9e013c5d752f5a5ea5c8e6128baaa5eb154c2a68d31042e076ca2982f31abe198c6b387dd0e19351610d95669a632eac61289d71abe33943328d451a624bd4a2995312e3a0d2c1248b09062a311ab8ed45314914bd697a86630e1a1acc24b4d458cc60bc424e4ce79ace35142ab8ce6a5eb357c2a68d671a8a339c2ab8b9c975f057c0b1914a830b06145d74d5fa5ea1ac4b918d5f05e65c72b5ccb092d722ec2b8ec5cf0dc634cc2f085cf17625c744eb827b06a229226afd2f5043e38eca05970922ae357c33187dcae47502cb84821f1c76455c97a86631abe0bc43ee431386262b22b90cb0906be2b226afcb932e424bd435a86b10a9a153c6af83db24755c862a6854f247601cc9a951f1a95a437a636d1f102f605c4636571f8a9a154cb7f571d926617843328e51068a5ae458445b38a9a153c10f83d70b655c6e2a985512bdf019caf7571983b60bbc13c51f1a3e231bab8bc20f22cd5c56035806705895c4e6858ce3048a310ab88c203040e3362b87c27706b533c620b83948967153c2a884b3075d331666b855719e132ee6628cba8f3b1e742ac4bdf8c2218545ef570d81ce01eaa20d4411ac134466738d11048a3122b85c21322cd5c262a6854f2e0f01cc03885b09833153c60c4c258a9a153c5ce85891749307e54082b31491306660c85950b12309260cc54d0a9e306460f57058c6e3442b81c6570d721af42998710ae0315342a9825f2dff08540ed546b99a251ac65f56fd8a8247fab7dcce30aae3502b7cc3d509314dae003936aadef1aec1ee9192adeb1aecb79c3dd0b61510ea218cfaade30f6423b51b587b246d2b77c5ef22bd5bb653982b314755bae7d290950a52423ab74c6050b461592b73c4db0d6d5b9638491aaa4fb11f493e56e3944e026c4da56df88965546b6f9550adc3465c58056dfa2b21c6cb6ed1b10c864892b6dc3e326c548be30f922eadb3189434695d8adaf2b1c1af8a7ea1d700ec87554db809e536ab6ad04b1bca0604757528386964a0a9dbd3b700b95b060e796c0851b187414656d3869a08941b196718c421bb2b2dc34f21514afe23e9671257e0cd4430965aab2b11f4aca48398be2185c159883904995b461e683aeabcf191436b512f8d0244ba1fec6cd0bbe0ff4af356178a92585ab67c0eb059945962a485f522ca47d28c1c84f0db5103e8c18332880f103c2dd8406a61b153c2a685b28ddb1bb4b67864526195b3e89d863f0dd9550e1a69542ad9b0d849f653d78bde1b5a8f4c67f27ad16062c2858106f2553a146c35f23d6077c8f4828cad9708640ed42df85be08e41a356c9a2d60b1ab37d09f22f611f4b379148a25f186c89756c787f60df2b62c0870059448e328864906c61e9489156478ca2190c2e185b92c8d5b0e01d803905f55b060e983d1a20216141e88580ad7f16542c58b9e8007080415c87870ed61c9400181c6a34f469c8fa48218a92208441695b4ad7b1be47d251258cee4492adac6152b6920863638820ad77156c11f863aad730d3c4eb56b78bce10728c0c0eb052e46020c2c18515915ad61c88ab6ad670d8c1b28aaeab6b1654ada56b182ce42e2934d17b24d111d623a9618ad5f146457b44618282038c23052f38ce658b497993daad4b1884b5256ada2661bc2b55c22510153f868048e41050e3f82aedc2272bb55aa63b68796958b19fc562432986521fdab52c3630de15a8e30986f0abab1624429485d8cfe21723f0c1672b2d0f461e882190b6d1b562f795d50fc21b52a9cd53910514d5e1f39356a60f19cc983962cacdb185430b8a90ac5f450c89d4c1d8b1e162460e561589c61aeaae7c3cf075d570e34586bca41f17ec324863f241e46c2aabc0f5059d4e9e968932aa74710b478953578c3e491a958c613248d495e2ff809b2141490622885ef0a56214436a522f8ce61baa90dc6430da9467e011802702d9451e0668446a2834bcc8a447758ea21dd49ab50ab80fe02e2498c2652a3120f61ea803d009203ac8d9469f81e20b3a0e2c51f16d106160c28bb10d422c240e2869f170d1d662a69257095648aa34fc933125e0d549d141c5830a2ec43508b09038a2e74206c60106af0d5437343158166557c11d83448627077c5d2430186ae4cda125c09b149107163508b0905b206145d88355038a0564a7c41c58cf2) (q (ReplayFast.packedGroup 6 0x443c6789494905735045e785df0bae02dc2238d411056470c6a083d7247715342a785b0a38702dc2eb85e1043a084c6828cf305520a1c4c8482b816e175c2ef854d0a9e2f3c223882b1a9930ee2ef85cf08452f3e2a78bce828f1f5c05b8d410bae177c2a6854f072e5cecb9e923b028e111c6ab882b93c627842c489e4828f15342a883d3072a100498c8cf1188e20ac61a8189028d1dc60989620828f035c1e98cf1007a30b40a38c2b25fe1cec3a287512a95051e61680830412035c1de80f7008202dc02591c3028e484407e81051852524c09d8c3721ee085c6198c31050e06dc05e81e30ee21cfa415ccf107a602dc01e8189185a020c61d805701761cec3a287512a9630ac02592111056041461b813b185130ee678970b04fe5c5c619828b032630eab85ccf1016e00f4616808301821cec3a287512a9630ac025921101fa041408d8c28a4770e5c1eb923b01a6035cb9b8cf12e8230d291dc54d0aa20f5c1ca8401072e48ec398873b29c65cdc6789741186a5c2c05f573982aa1262b85c27f050e5c2c619573787ae02dc2eb85df2e6d48ee2a6855107ae0e542008397008202dc2eb85df263248ecb9bc447187e5cdc442948d043a084cb9c8d07050e33d291dccf12475552e99581031852521cba1523b8e8a15341eb854f0b6248ec0fb8219186e30c4019954b2e7e30a4ba1c49518815ce61eb85d70bbe17842238c3f110a5cdc4c8973929195d062a6854f23255cfe1dd951cae7b15342a88cc907a633c41ca8c2f08024c62b9dc7d72e755be6331854d0aa25be41ca573b8bbe0e5c2eb80b70892111c4e2573984260aa23ebc7d719994d2639b94d88faf35043eb9348ae0b359cb828d58ae3b01840da5349ae6e5c749a4853b1ac55c762ef854d0b9e15441ca842301ee5c7429f91feae3b198c24c85cf0bbe15342a883952e3a108ab9bc03d0cc615342a8807700ea018403781552e4759ec1ca57038a72545aa4ac5df0a9a173c2a883cb072a10dc21147d79a82153c3eb8bcfa21e147c88447d79a965c8c6a080ef0fae14d48ff47d78bbe33c42eb80b7088e5cdc0778bcf08025ce406c83b9031a5c0c0da852708ba1f6c3eb87510e6e5364a4a8caf1906001ca435703807a198c03a80612cf52f3e33185df09f603bc2a68551072a02d403c83d72b2e32c432b8663179e06342614bcf9ab62f3c0ad8b170946063464b4bcf9ac2153c2a99703179d5cdeb9b973999e23552b9bc54f0852443c2168d4aae6b1af429d935299e315342a883d319e1543e29f950e8f3b19bc2fa879ca87f012c086943eae631abc2d6572383123332b8ed6a90a86358ab81c56d03e233e298bd3170139585691d9614a903195c331804b009e130a956c0492559284ea408a12857b0a2415e570182a20f6427556f7820a452ab68c32b0616266ab62c12122955aa60a695169a47012469156478a9e1544b68543f8aa6154401b96c4a82b083c14b9166a41b1d7c3a1954aa36f198c24e51a580fe02728a8c0e3035d38ee02281ff0e41071e18d96a9038d34c6332970105f1046607f81189a4309941634d0384d6523a653c085015930661578d3305552ebe1b08a648a8f03540708c5888db162ca1f431380920134157419d959206741ae846d0bc21994b61831306be2c244998baf068d0c4e5408313033a0d742eb85e10a9e151c86e82a7055e5c7c16082c30092306438691510d5e38ec8ab942c8a8f11b433282f706920c4c2a68bb1173a17d43378ca705622eac2a3914527ad329e0ce835d08da199449982fb2d86175c2f085530aa20aac0648121005932361858c8a86270c4c6468355161132360ce835d0bc2199419f8b08984b34841818cfa86270674564835f28a60d7423685d70bc219942a6854f174a2e745408a490d0617e41128bab2ade309430882f70692275c189880b0f4220643fe91a48627177c331815902b634c20cecac906262a040ce892f1a05151e2a78ba5184a50520cec54f174a1a0c2a68b9d033a2ec433785f50d82329c1588c8d0692151c58482d323ea215c42a87fd23a6591c5d58c250c753066236854d0a9e46dc2d68c18a36f195c2a6854f2dee1ae2699c54f0aa6083c0f84d039a6601346814d5f9abe3302681c5d70bc20da48db8d32994f329c0ce85d70bc2340c1548ced22a345440c24d03994e5c8c0d18d02a2a311b4b814d338cca34ca691c0390aa6154404681070059340e2eb85e1054e33b469e4ca786262a020cecc8d28a60d540ce8371183e0b1c681419da41a32341aa9453069215342a78ba5173a29244eb8b0917561a0c2c4822505a60cb43d0881922a20774183819d1a4635820cec46d0bae178415382a9291e065c0ce818f1856329c0b88c84ae37173c8d5520d88da3472691d7092ad933b62a78553042607c2646d20d1a4633b40d08c8c9a271d740d64ced88da344c332854f060e33b486e82f6a41b0c4c9068a80a82b184431d520d93ae1784332920d16120da419f520d864e0d2cb8e96b8a1fb322464d856d1921329e6518c83060e329a6afd41519790c4e13f854f0aa607d41898cf89a6313ec5c34c1b9ca2017ca78446d9abe306c2368c191843138c9064c199832359a236cc210e1a0c8419186b308da34c260fcc1f175534c6698854d0aa20e540328c21007a198c2f0866509320bc4090914b1a5a) (ReplayFast.packedGroup 6 0xf48e7807d013e47346b08cf9079238ea267c4cf23b11fae33181f72cf51f06017854d21ce1c9411e82450e624404a608ca08f5315342e7854f2b4e27ea2cdc54d0a9e0104447889318ca162444b44d5805e153439290e70e6208f412294e322023152267cd410a9e470ca3644638a9a15446a0820d07a60e5420086630932017405b8c4101b6166c396873708c65d0468484cf18c2036c6768cf7050e42aa267c20d1a820f4c2318663093215342a883950802017462080b701b6166c8e6875f009203b4267812f273e087c8ab44cfa20e02da231c6631a8208341e984990a9a15441ca840100ba310405b80db0b364734231802f1aba133ca3687a919ee135471d459b813e538c0408c611a4632ba26acc410bc2173c2a7939f05e20bcc13d8d2919c209244c344cf841a017462084631aba352405b80db005e15342a88d4107a60e542008663093200f402684d518c203b46918caf0102027c39884cf2cf5135606d802f0a9e154ca71873103e2133e0fb8211273e52ba231cbcf1a8108366ad80b71aaa038c6a0854d0aa2173c02e85df08460e541e583b52df2507c0a0820d099e1fac3f4876108c645446218d4b005e05fc0238d2d23160bc41058d1c88c735042a685510b9e177c211839507ae3582106c0b71aaa35042a685510b9e01742ef8423072a0f2c1eb83b500f201dcb7c8d61041a082c68e854f0aa60bcc0f891e6841b1284231941f041a00bc61882f3186e1a5c3f64463a96250ba106c14101c6507c8c587630fd61354106846318720bc4a1c446381c6507c0d7420d9a96128c0ca8c9680bb02dc6a08cf100ba038c6aa405d8cc6017424c4105996205bc63d405d994a350467880b70bae177c0828d23287e39440279481289a111c200805d18ca327c415894280bb013ca1f943d25f6507c106886d00ba1f043ef84631aa2351c64985938946133a02ec03f0a9a166c2c5859310de01722cdc03f0a9a153c4b688710b360172436c54d0a9e16542c7896c841b013ca1f943d25f6507c10687c10fbe13546a88c611a9210b422e420d8bbe175c0278447009a00fca1f943d25f6507c2a7820d288a0174436887310e250dcb97420da87e50f42a6855325de284a082c20d016e0bc40828a0d996205cc6964105841a0bcc6a08cf1194a4bec05b941f0a9e154c0828cb5195e328450681410066081419081f1194601148eb4105841a0bcc91d8d4119e2329405b941f007a15342a78553020a28344fd832103e2479c67591cf287a5b14024803f18dd473e02596f699d7479c6a08cf1016e0084042944918de50f4284812c98df4bec05b936d2a963152082cd4119e24bec05b803d0aa615446ae8ceb0282012c082936d005a0214632420d9a8233c465292fb016e507c01e86570a9a153c2a985510d7a4e7c63791cf141a012c0828cb5005a0214632932526da09fc9778d0f041a510a637c0b7273e35046788ca525f632c40b98d551ac234746968c6f04160bd4056826519c60214163803318c609fc020929f1af1473ea258a0d19d702dc6a0854f193633ac8e784a1221148ee6a0803d0cc615342a8807700ea018403797229427356c6718a13192d32962a685511a820f5c1ca8401016e33c4a0f854f1ab60504652910f221210a42508d5523770f1422e91bb099d32966a58d5b0a9a35041eb9425016e33c4a0f854f247616c41dd80470282018c0fb8219043a39446528ca1006651d291dcd5b0776011c05b81411a820f5ca128cf1283e4ddc0b98d2d05ea338c019923b03ee50129bbc3bb008e02dc0a0854d1a820f5c678854f26ee16c40fb82192a96337a9bbc0b7077605042a6854f0b5a1a5426a87e926ed552e01991d6a92b038406d8c34a8db5ccc6a483c91a9950f60a08133192950de31b8c59085a34129f8c047008a33ca9cfc141027e346a618c033005e30c29b6c041016e35042a79325035e09fc3ae87630e6e4bfc214910f22ce462c0198cdf29b233728b3c1f722ce479a992d5cd1af13456071946c99d732d46ab8c9b193e56ea575caed0b122baa64fcd5d26da3532646cceb191a3452637c6570d7a50e4a208ba68a87150c38a453b99360ef464840b79a8202dc29d8ccc98cf0c1496f453b98de319c29d86632e7131be6378c678a9a15440398c6698df053429dc53b036916ce081943c828f1ac42d940b7816e051c6694c67872a177c2e780f727e11f5e21c910e8a7f50dc5c741478322319a05bcd410fae051c29f80b6984317b49cf453f9a82177c2a685cf0aa2134429f814d193e0e5421180ef036a327c2a78429221e153429d8c6f0cae15342a796151841327e29f84950a9e10a488783d71056283403986572e6a47e229fc6630a7e1262637c5ad141a20ae6ab842d1a9914fe29a85df0b9e15342a883d5072a4cfc21144d189a2198c24c80f70a7e198c8ff849889a30534b8140b78a9e10a4887803d0cae198c2a68551198e10b466483d319e20e546178401005e034ca7187310e8a1fa4415849519960eec05b8c850986128ca94813713d607dc26885930d2a4c3466840b7816e012c0828195242120ae32b85d70bbe198c6378499265614c4642814b096206542758c9f09f64c94292813b034233043598700828f1f5c0a3882aa38710dc887482b9a8215342a8882b07a633c41ca8401179e4c6461e4bcf8a9e))))) (q (q (q (ReplayFast.packedGroup 6 0x1fb425996cb1a2112ce2a6854f2e61051e2a6854f18925cc462341059a8201742c680b719e2051ca1f8cb126d21d1c082809f0e720f542598d4b008e052c0258139006200f46aa83b929b2462c63181f72e19051e6a08cf1016e163409c8031036601742cd87471aaa342c64b80431ac650646a583b9231608241038d61028e34722cdc0b70b1a04e49bf8c96813f350402e858d016e1d0c9b484952df2100404f932b0b3632c4a1f8c968b3730b40ca8c2a813f47343a1809e89ab06cc05b80e301c2341a0d9cd4100ba1254b7c83d5007a177c2e781b3084603e4ba087a918fe135463b859b041607fc63994b718e113560d98d4100ba12543d48c290b9e5be42ef842309aa10042a7910f0fae10a4397459b816e1ea46a0805d092a1fac639813f036630a406d802f07aa5d0463f859b09aa011c1de91d68fd702dc0d98d4100ba12543d48c2901b600bc1ea85cf2df2177c211974118fe03e426a8401007a20f48d98c4d009600fc02794e318d631dc398813326791ea66a0805d092a06cc05b86650f52036c06a8c27107a34c417d47a9816e04e426a87a9023f1cc43a2811e8f53166c6a0805d092a5be40d984d50a9e20ac3f5886f187a1ea4887486f90561fac05b8d4100ba173c24a96f90bbe06cc21184d508021f04a71886d80ba35042a7886d0fae0664655486da8323172415cd4100ba0f5424a96f903665d0426a8401016e311c3e094e30fdb32d40cc8c648fd7011c05b8139006213541de87eb0e421d0c08f47eb8b9e350402e84952df2177c0d9842301f20f5401e820b040a07fc3f58c37296e30ca3f5cd4100ba0f5424a96f92e82135420080b729c6472c11e971f23ce505462a459b9a8201741ea85cf092a5be42ef81b30846166c29380f90e9310f423b459b816e1d240d98d4100ba1254b7c840128321fac2cd8c2718a21f0606d936925a208322cdcd410b9e017424a96f90bbe06cc21184d507aa5d0405b859b0e9204e407c8401007a03543e0804b0296484403d80fd03ee046ca4987470e66538c62383bd18791fae3a48d4100ba0f542e784952df2177c0d984232e8203e405b803d283206543e08c2718ca317462783bd26e2082c0ff8c5b296e315a3e0c7490a4e350402e83d50b9e1254b7c85df0366108cba080f909aa100405b80d50f824c6421484768f8350bc6238c3d18560ef43b881ff0f0b34cc61947498a4e173c6a0805d092a5be42ef81b3084603e426a840107aa30a423b8429087a1cbe98c8c4c8367350402e849518f61e14498805d016e1cbc0d98c6319624da4a0c87412692352a0d9c0b71a8233c43978d1502721e1449885530a9a4bbc02e83d519be317c656804128325d046a58d57040a0ef40d9472f816e04e43c2893101e2350467884d500ba0f5424a803d0cc619940248085282a452c07e8117029612cc03d93f11a9607dc10e872f29260ee41de8d568e5f02dc09c84d51a820174024803d010a452c07e811b0e921e6441e872e8f0b154c2a692ef1a82017424a866505f91cbe6a08cf1016e01640718d151a32505418b8cf50606068c69b458d9a82017424a8c7a89ab350402e8495016e5024082893118f602dc0be8d2c820b350402e8495020a02da267c54d0aa6511497791e688cf17842a685cf0aa65c6466c409fa6d6027a231c721239a08360b894c083eb5c949f841b382de0404a49405d816e198c02e84990366310c0bf8d2d05e208340d980b703ea06a40d58663093200bc0b88d5b1ac2347465883c90d2e082c6918c63008244420fac1b30cc6126405b81f5005e036c0b8817f1ab632c469681411a460bc46318d1d008208346b083c90d2e082c8de420d816e06cc3318d41041a0f4c24c81711962348c631807f02fe34b41788d1d01b615342a8839508025d0467682f51a1633e4b888ce3050e09143c2946283eb017462141b380ba310c05b805d041a35041e981f52e8252546768463028215342a883950802153c2d885ad03ee08640d985272686342c67c8ce3008a091421b90e70776352a0d9c5e10b9e09dc34a802f016e52540a0854d0aa235041e983950802153c26a8045099e46f44fe83bb08ce443c0d944d599d2335c1228980899f00bc05b9495028215342a88d4107a60e5420085cf0a9e01148de83bb0366443c26795a727fd133e2a6855107a60e542eb85e10b9e153c88787d72b4e0aa44cb41b39a0a337412281b30e5e028a0fac20d00ba153c2a981f500e203e40f887ea83eb02dc23181410a9a15446a0820d07a60e542008663093201742a785530b1a52543f681f103ee310c68581f528524424a36942f0f82348c26a41f5816e0174106854d0aa235041e9839508c61fb4621854f21ba30c42a981f103ee07d42c69495028210043318499007a473c03e80c9013e166c26747ed8b1a01743f5cc43288a02dc02e949508c605042a685511a8208341e983950802198c24c803d0a9e00bc3f69429221251b49f88721239a027ca71807d2d8a0124631458d88c601742a6854f1a661fac025804f29022254448888721fa327c251858d105630f23f5cd41041a0f4c2a68551072a017401e87eb188620ae69980b708c605042a685511a8208341e983950802198c24c854f005e036c3f69429221251b49f88721239a027ca71808118c6348c65847ed816e036c01781411a82) (ReplayFast.packedGroup 6 0x109239cc92f0a1e1ce23a2c48109391ce63a28069007200f403685210e711d1601c803d28ee1a1c28d95050a46143c381803b007a240448388fb12162474493847d0bde47749ef87f70cde1ff4488945f0b0e159a3a0c47d277d1ce6275849e8e5f115caa84717807200f4b61859f8cce12722cdc039007a163632c849c8a8f199c24d454389e213cc23e83e5126d14ee73e95e31e4113869018fa289ab0fb423b44b386aa47ba1e5cd811cee05c473443ad8bea17f445543458cd648f2170c07f01a64c5c855429b807200f426b849e83cb013402485e70bb60aba0c7c0ed031d078e1e5969083c3057c1708f1e8367023c2f44197852e083cb67418f879a10e4239415da56e4c74a42411b850e0ae204fd117257607b202cc4910cd1003602c800d0a7201640689426801b016c006809f0b9e177c02e837f01a250cc02e837f0bbe19942a685cf0aa6015c08d92ef05ee099420e9586813f01640a6800d01a201741bf8663013e015c08d821b26a6125c02e837f0bbe173c270841d295a02ba08dd45918b20364683409f801a034402e837f0bbe173ca19405b80ba0dfc8db405980a2333202bc0370aa61544956400d813e003406e80d318b201440c88cbe801b0a6c0d9811b2c8e027c069805101a201741bf854d0a9e047c0c7800d1a66078c6428c531996334465e972b198e0c2c2518cc317da32ec0cb82f318da27aa006c18f02ba027c069805101a20034a0a935318a500360c7829b023e06cc08d964700a2015c02d805901a201740f081e3199632f4b958cc706e6128c1d094d10f7e00340f241e38436175c2f094550599078604f80d300a232140c88c4e831f0a6c08f81b30236591c0ae809f01a60144699818f03c6195c35e81e11981078eb54942483c3153c6658cd12e561a5c576418f9a66195c08f86bd0236591c6af818f03c25c7ca298543193a0c1c67e41e18cae1af42a6854f068a325464d90fd03c607821a2c6570d7a0eb41a2418f9a66316c0c78c8c875b01741bf854d060e33cc67d8cc509461a5c5f7411b8cae198c08d84c2868b346c1838cf68537027c06980df00a233240c88c5e8367027c06f81b31ab2037c0288cc901ba5a6468341b381a205748ff81b283c701741bf8557198a336c1838c8683670f640ae809f01a60144068874918a5057604f81470a62037c0288cc90a8235620a3c05d06fe50b204fc09f187a01741bf86632832125a08dc3cd2851027e6158051185e034402e837f0bbe173c08d84a3188214d404f8c2701b230fc1ec842508f1046e08d8c3f01b2027c613411b80a230bc02e83731856015c02d809f184e035c61a811f188e06246168103024e1d4c3d883a10ada1e1204fc051032230ba028c05b01a2017406d80d5013e0144a278c27023e50546238c33028e30f41b9856d023630ac0cc8c2d020605741d09367286105760a38c3d0946310421e85312de1046e02880db01aa067c6134051813e038c0288d15282a33d408d81b3033e05720d9c5530a9a4bbc66f92f1047a54620aec0e300a2324c04f8d15282a33d46538d270bc21994656834502e6068cb688d368237038c028809f1a2a505467a8049006e02148a580fd194e015c06885e10cca1d9c3b687470236324c0ae8d370536065c0678523068a4c2208dc037287e473c63a811b18f1057602b830b26e9014604f8d3301aa01440d9815d18ba017404f811f18ca154c2a692ef18aa155c02d805918ae15b40f183ad0b3e20743b48d45047a07221d6c21b0aa6153497786650d2a204c97c41e398c2319432b854d0a9e1af462d81e18d2e30520d9c0d500a2057462e805d013e047c63285530a9a4bbc62a8557006e03442a783d90366313c6998c570ada25b48d98c5b060e2ba20d9c3d900ba0354028815d18ba0dcc04f811f18ca154c2a692ef18aa155c01b805b01a2012c0a5807b041e315c0d987b5070906ce3b7947a82bb10dc0d94147887206ca028c19900a1041633f82d3257d01460248037010a452c04f9415023e154c2a692ef00a203443328105087a033c13f883b02ba06cc0cf80fd00ba177c331854f1906321c6448c9121fa06dc1b981e3160213ec0a387728367153c2a883ac82bb027c04280d1087a033c14d827f020a012401b914b01fa505408f85530a9a4bbc02b8059193633ec65a8ce51a7a473c63f816f02361d043a387290eda537c9788c25047a35120a3c05d006a15342a781b70aae1c5c0ae8bfa823f0f6cba041058aa6027c2a692ef010a012401b914b01fa027ca0a805700b203446718cf9036e10f4067827f053634e418580b783c2049204fc0e10a8e038c683805d06fe198c24b83d901a210f4298847680bb350405b81b300ba525467884d480bb02dc6a0805d092a0414a04858d027206cc04f814708ce047c2cd446783ee0824105820508ce33fa04fc1050b1a350402e84952df2100405b809f0f82506461e409f816e350402e8495020a502404f874f0b9e5be42ef84230b1a10042a7886d096603fc995874728621ccc25094e3221230f2259c05d283232440ca8caa828f02dc6a0805d092a0414a04809f2df2163409c80310802011c1cb8721077a051c3e0859b0e621d14995872f096632d40ca853a8e5f32740ca8cb68b3702dc6a0805d092a5be4200858d028e1f04a0481b30a9a154ca7191cb047a)) (q (ReplayFast.packedGroup 6 0x471c8bd87ff2ced0a6e012802902d90a361a982f6819704dc09a903c812f182c11880a904ed01b601992d680d704dc0934069846e032c04b406788ae113458d403d8f46449c8b1885b09ea16ec36d403b802601ec8d9821d0d7100e61829466803341a46f2840320c1005e725828b1fd9004e00b829b0612004c48e892f11622314169835f0e2e0c443c789170a46006201bd1a723d5004e00988e2802f004c1848067006e005c01d803d00d600e445688ed0e92159c94381ed118223a444e82c911de0acc03488f30b4621dc580809b03be36f2034c013061200e4456803d11da4a1c44e803b0ad223bc15986170ace161c2f588c10e5e19ac33c93d506221c5a01cc03d00724a1c488403991420eb4397834d051a1cbc1a6882b0612005c03581ed0f3620bc03488d706be47ac893885b0dae19ac01c897080d30a6c034806700d601b430b82b30c761a642c3897312e256bc3b9479b8e5e42bc38d91eb0dae19ac46c428d802600ec01e89110ace168c146891c8f0b143c38a43ad8e5e00ec01e85eb0ad20eb200cc309002e006403687852a8100e601d803d0ace161c39786450cd645cc5d387a10b46206446b919d12ed004e14d892f007200ec86083530612004c458879b1141004e0358309002e07b401c803b21820d4cb8a8067006e004c036852306da033c287941308ee242c45888fb123a21ec22887dd1b9205ec7b947dd9c023a1c1458e908f370acc48e472f924e1cbc3cd830900ce01ac3718609059222c4450891d05661cbc3cd803700761efe8058dcd04923eca397c79b0e5e1c0cb33479b8e5e0c2400b801900da1efc312868d0f364fda3dfc7bf2d0a01ac03685b08f7f247439783590f7e0d541a4828d861222c445082b305191efe184801700d607b4ad747a98bda20823cdc5230f0b14841d5428d861222c448b88e3118a089c14647738f7e1ea2397c29b125d172e0ef912e89671b142e5429b905620f4415829b123a0c24033806b059a1884374803700761cbc45082b30966238c46283712c7646647d7472f90560a6c184806700d60b34310803700761824ad4915304ee0d2447182212a3e231234cc03b007a57c42b385eb2ab50a6e14d89268b370d8c41d4543a71e18fc8c2429b85361e142a18039007a127c262829b123a51dc24e84810b36589c4a4872f128d166e433913f0e3a4e244ab4543923a17bc01c803d0a86166ca3b849d126e199cb1388610e361b6c1a4960a8b370a6c3c24543807a00dc20f8449007642b414d891d0bde00e43c294770a865a2c2c3859a8a8720bc416871b213e49e42a1459b807a00e424e848105361e14a3b8067123a00dc036841f08ee0fb4212860b0b9a00ec856859b0d321dcc033830900d60b2401d88bb11560acc7d8469980ce2474184806b059200dc34c879b117622ac1598dca8f37247403387728d33247403386990ee719bc2c4877321da15fa3b9c94f27ca256a34cc91d0c262534455867d0492426214dc039006e00f424f84a7007200f424f84c505361e6c48e8613007624fc335869925e6161c2b3893a853721b448e85ef0c261dcc14d87eb271e19ac3cd895e85370a6c01c803d244a1b6c335834912a21f74b0544bd828612f2436c84f213e2474309829b0ee621b48a4894690db213c84f891d0c260c243f588b722de23323eec6670fb920f61b288c49077089cb3846ed869a1bb2415c30911611dc6899938e8e9300ec01e86030ad11ce6309863a8a8725bcb13894c8613150c184883b0e910c26184803d007251dc39c803b11aa233485688c911ae184c3f58773119d1d262a1891d0ee21d2448847718e7200f4184803928ee019c035823d059e249c3b896cd105644dc47147718be61ce443090af0e36550c47193a923dd1d2639c8613061200f401c9477007642b42b48605114e22943f5877311511d1602187708a87150c3cd83088a8721b41848739007200f4a3b8543119a19f424e847b0902233c46b962710c245648d888c90e92236c337926a8a87242c01e8309007251dc41e886110ce456438e92790e8a1d243b9849f093a1314483847b007200dc8d888810a5a150c0b8816f1b0d21c60b681a48e8b00e401e88710e8a2582438c03d061200e4a3b895322b2471c4a08039006e00f424f841f098a1124295483d8e7219fc41e486f8cde4892436c73910da19fc427909f107921b6184803d007251dc427909f0e722334b1388d6907b461448e483bad0a2442415c8fb24322402184c78505361dcc483883b10560c24480921d124d20ee01c803d093e1314b42882b12222474979873890570c243c28739007200f414d8951093a2e9c240895f103b184c3f5c3e5248d0c263c28039006e00f418487eb127d0c263c28739007600f4184881d12765a142b389410b0e24f433586130d3319cc01c803d093e0a6c262893722821a6240ec039006e00f43f543098f0a00e401b803d06121fae24f84a78a62107a184c66d0a921ce433987eb098a135c184884127b624f2184c9370e721b0c84f87bd243224d427f893908fa129c3778653061223223f6d13325391fae01c803d093d1f5e8e3923922491efe2c589168bef17dc309859508ae4e14b1647b58c9246123d4c58f12d51e160348039007a01b424f939d09391dce24091e08e93019c01b803d00da181c20f84d589aa) (ReplayFast.packedGroup 6 0xdfc30383ed0ffa1ef420e9305089211941cb863924a2184453c44598b2a17b4336838114fe0d14920883714e10e062aa838123ca29b21c0ca770b2a17b433688b3115e135c53f922520b21e7442b885507021ff43f788d914de17dc53a850b150219cc40e968b0e721a6c9ed8459040212f22fbc457068a5a2c538851d1501135e53b84d70bed20de28e8a6e8bef19b42ca8a750fae29c41f285ed0bee2a0428e8a6f220620bc41b91590f8a1c744c6966909e5135e53b85950bda19b48d5860914360b1c26b8909089a2414537490987ca4f341bf849708f6495c4c644d787ca17b43628549098a14c426b92f314e22a0423e850b09de29bc3fb8615089a567480c82412141241653d850b1502184c28284ff23ca29c453987eb14d919e633c8a5a8abf1854228855e91ff5acc5d78a5a91f72d441598a6c91f31c2490f48f78a9a19a244fd2630ddd21ae31f864911f51dd63fb87fb016f449c462400783f61dd439d80b9000e002405b4811861612a23acc65b0d9a1d6491186a924551f2e1b192da8ddf219c37788672d464b0a19ac2d302b60cd23e4c15b25051dfe1cb86b7098a12923add0bd297115d61ed84788adf15d486e455f8a5657d431c455d87160484016437d85960df2203c03300623a120c1c183122a248c2b788ff12121f244828407124a157447b8033006a157c487847f09b648a22aec407124a284c3e187c722f6215cb6e44079236157447b84070efe1f0c487909f0eb6487a2aec91b0c0e46ac3738703069224b48cb8865101e1574408890e8f9315bc28a88fe8eb71c0c8cb892c8adf24242b7890f0eb623dc48d877f8aba4f2c203475b9456249430391ab12361c0c2ae91f7125915be484856f124a18043ad8c6912591d6ea7e891b0692589c43287c7080e204447b4407805e00d4203456f921215bc482877f125a465c430871b0f9223e41fb886b0eb61f2c47b475b8bf61d6a3e4c8650fa6218c42387c911ed1dfe435877f11ee0fc43e5c393245613a42d447c9a2624ed4429477f806a17ec28b88f92cc24b64423456f8efe15bc47b8a13223e471a2b7c6cb0d0200d402e8603184a488c85683930b0e246c30885ef0db61d0442b88f910321ff41f6862b0ade18e42f483970892111c210808501ce096c86f477f88fa1a044968619248e49a42dd884f0eb7309436d41838f922c6c0178033006221e4515890f184a309c47b85fb14261f2c3ad877f030605640ad88e105b2565c78f889f115e088c1274c279456243c6128810942717ec5094c2590f20d241a7835111c2227c0ec90b3045e1814a03959697df18648a44bcf8d0e1aea58dc5031209261e1e98472902300d41c98987209d1f2648a892512461f243848e55113d1f263849549005e00d448d88f70be6487c487855d10221f2420488f909fe4b2c482455d8bda1572576c6872a091026017803507c617c4226840895d3214c8a79218949f59aca904a2b806600d42af4a13805e00d496549fd850e37f22aec033006a16242ae440788ae101a4fdc6510665261e01a8031072642b417a8eb2930b181411783532b2e0764859940692ef00ac0dd8415072925ce09a830511d2519487a4971860e4b7a4b7c6810736186c1f3847d223210ba009c013239d25b600991b487fb004c1fe496b8026536a4b0c0132cf5257e00990d48917004c245495b8026571a4abc0132ae911ae009846a92a7004ca814951802654224a7c01329e5253600990d69293004c877494780264c824a1c013213525060099398927f004c93945a9802616a2243c013090d12260098488927b004c908493b8026472249cc01321390fd600983f4926f004c8aa42cb80260b2a49ac01321ed00b6009802c80f7004c03d48d78c42235a497cdcb2032100c80a49278806365a48ec247048636da48bca2b149e0d3c4c249119bc209147dd490b812a0ffa483c6cb2c1d24060f9929504261afa47dd22109e123ce156948a91df5ab49eb41ef8c5a18940f748ed80260f648d448e9826a0492230c3c508c1238e2f895d09177185c45d411b81ae046a46dc6c122c923662f695b491af19f4a9c48d58d8a576a38bc44d0e2d16062ed8580911f188489146d58cd61b52080c101111d0a3616c828c80d30fe403448cf81aa35e2466c6132cd9232606990aa912711fc44948c58d8e5692460c22b2ad122ee2f993ce916f1854b4348b18d865a22421c66d108522b601a94a091570134a3948a98be25722453c01307ba08748e448a5840e51d2450c2612a310836201820c913b1a2c9f34169802605a48ca489788fe136c24c48958b9a174c2234893809e012c26d868b0985224690f86af247d11168e391fb108d05760db815c8883111422085e8910f038414288872ca1223e0bb9468910f0a140fd877491030d6c19d82fa90f71f5441b4463805e118a3d8c13b02f64834883439d8e7a1ec405d800b07390e161b983b7070921de01780d30e3121ce06d80e31be521b636782d927d120f603980710b69205e2b78817085d20ee00985af21ad20ae066862f06d2490a410d0651c8a10b483447dd8d4e04523cdc3d926b9083606d820c8f1f0efc1e390788ee717b433b84c927a51d2633b84c927b51cbe30a87fd0fa61134b1c471787c6185421746d785120a1c7f346999c6a38b41428e44875b1a2cb73430988ae))) (q (q (ReplayFast.packedGroup 6 0x2ee05d87371a2532d609981411cbd32be06b8e24995b1b2ca69812c995728f41598a749953123cb064005806a0c7c3c987970e5600148c54ca780c6076a652ce6b12e63ab2651c3c928b9328614282891bfd327e07984789937052c0964973820625ca64ac35d06060a9452d4c9391fe2a02648c14b09d5323618294ba99131b2c3648710990f0bac02c4c8385da19a263fc0450082387263dcc7b1ffe08047da4c7b8406081c7d84c7998f231ec10481fb1fb131ee63c8fc903fe400263cc1fd0416081c7e74c77835a474405c4c7598ea05fc8254c75834e59fc6ec412584060c14a3f87910f261d343b48ca9024931ce09883050072519418b4835879605fc41a4bb5974e115c2288bb498e31a442614c6f82ee05e46bd43cb9b560f2a003c287000d31b67628e5b02ea363a04ed3a7013931ae8478df9080641ea634c7030d0e46ac2e6891183261c023dfc7bf1b762442632c9db13be270a3f8c4c90fe247724d6c9c7238e27224cac521138d264e1c4802c8ee717f411186c107ce188c3b9880d0fee215c8b6864325551dce326864127bd0ca616c89b518ca148c28d85210ee6275436389c513a2271c4e486150bde11f41f393e1277e0ca48ee47738cb631944ca95050ee61c0c4e9477398ca143c290851b1326148c34a89c513a2272c4e389970ee6488c4e643298c820ca24ccc83128bd26564ce835f1319264e4ca82ed0cce264c24e499793a2274c4e589c713920c244e149938cb631942c38993132a148c2b0852124b231a24cac65b18ca161c2918993138a274c4e8851b0a42143c4e489c713961dcc18489cd215a270a4c9c99d0a460d7c4e2898d13a2143c28d85212a0a272c4e489c70e060f9c23e89d50bde517c6a184ee932326844d389ad134626944d5845112dd263e4ca8997131e26444c98445133131a61eb951498cb26741b089d698c304b40d24c5b85b226d262cc16d2d8e00b262bc47d246a477262ac34d044a17f4af3832c98a317c43fe87c7080a4e4c31c4c4f960e207c5634c4d8456153430285e88ddb08943764c49a1a6427c169836123d1311e1f3861511b531062fe96d2987f4a948b7496d809225b261ec6ad266130de33384969867177c2eb84469863023404982aa87a703cc1e994c2985b0f6c23b47af872a10043e04735876e0dcc2169491073e1ebc39a4c2b852e5492614d32904261162613c62f228d30963098848945718bc515482982b60ccc8d7882893bb3e24757816f1e9d26de0e081f0933f267c4ee8361136d30861af89b2975f38847b482871ee52c6e37085d3297d2b6633f867b0cfa2b62589c1a5019a1492558c0eb00f52a366c595331d7518ce3fb87fb0f8e1df4893840b049a18cc4624a69809a084c03d4a2b819a48da452c13f114919d604d867487031f1c8ac871d0701247686796a2922b247448a46118c2e18543088a8c93cb2a8c2268a8a93bf115c22589e493b727fc4ed844d13bd284e1b2898c8e3f1c7c40542498492155c51f49fb83e20aba496c07300f20b22492c06716262cda033c0671622114458549239e723d6431b8f62922b3edc1228dda921f033402a49098a92184c41cc34b10710c4e2ea85cd0625241601a8033005e36d2428c85116762b9c1af8aa690a321445348365156121461b1836114bd21260ad962a9083056c44f4015a95a00540b64839844a17fc2594825a15e45640ad953f09e217244fd482386fe11ec24b480985b20d54a7c47e58b76190c27747d788ae42d21c0c3e50be2115c1c084f28f7b0b6c0ed47b786c24a62198c22706c60cc23cec62f218d0ff61fd83fc8f0714bc42886da8ed719a424b837f00b91876a7a96cc8ae718742b9469d8d8a44aa34dc5f30d8a088c30b82b30c7a20bc8ac965f214519e611188388ceb181c3048ddd2a6641522fbc687235a5bd435c459380ee4a322adc219043e0bea2acc5fb277a471a2aac7712c4d145e934884e89af59f424c4437886e1492269c0d70f0e1e0c3b58737104a002600480b8897b08ac34e4459a4920bda229d49729b904a602181290776489a1e0c1370776164a035c13709a61f9403543818a5e05c4acc43458a960e6c411423f8b2a17b43368549116622bc22c861507022a043618673068a29cc1f3961910ca4bcc983880f0ffa20340a185590ab65a2c39c83c1040208fc2299232868b0e04540867308b212041a28a6d11b220c43db87ef2d010d1625e834507022a0422c84fd0c0e0fc4538853724321074ac18864897b0e04540845923ca29b4b16914311b10e061a287050a020e045394459868a29bc22c850b1501116653783450a4e165433686730c26116453984bd14da4ebc1bf884318424e6cac480e51012203c84f884922921a6c0a191ba897b0d1440e850514e1116627f834594ea16542f6845914fe12f45378345150219cc9799185099221944318a71101e1fbc23f9680868b14741a28a70897b440c417871b24f1116622c84bd14dd116653a869509ae29cc1c0871308b2132428e8a7089af144428b8a711502132497944bd94ea440c41887ef0f6e1dcc538847f0cf25a0222cca750aaa1a5422c8a6f07ce185422891030ee656dc610882d14e219d41bf87cd08fe29e4217849724a60e5c92844598d2a29d422c87150b2a17b433685550a3a29c433b87d7224a210c53688491082) (ReplayFast.packedGroup 6 0x107c5ee4f69832a067c49e4f238dee1be476584e70d4a1acc365805b1e460bfcb29825311560ddc2cf82f89e47016c273825f04ce09542f488ab1e3e0dde99894a706ee0fcc4a84f1f8b3e0bea708c5cf0bc209ea0e4c0db0391328e6da8f0b19462fb47cd89051c22462c3cb831f206d2f762378d611aaa5bec5d94bd38a9a1254788856885c327644c782e120352eeead783ab005607b24c8c9d91c5a2642575cbdd180238b45754bb397662f4c5d9844d17753c5e2e785e104f13c4617680589e173e8c6fb817f20b93c064c689b506be267277ad4e7015d3bce2e9929a9ddb1734b0d4e7f9cfe567c0bf817d1b0d39fe73e925b1b5d36c67c28e7f030236c2772c5950b1e2f0a75fcb991a673e8c7af816f1d7d0de69298378820334cc0804ecba8a63b92048d5ff0a3602424edc6cb022a146cb1249d993b6277c22889d894133b2c73f8db102ea3c8a502ca0514113b9629987149dc756fc2f443cf879e0ec276fc2592511331e998841e8973052c27584b909ad314e967933b09d530be20a858c8e6b0174b958c531992331c39a8c2e9db3021ca4c4ed584ba10546e443798d9656bcafb83790af53b3e30584229d9747f475f4eb382f635d253bc23112a108fe11f8a7699ef33dc5224bdf8c262f7a74fc2a5055601342f38233046e0df2623c225069a311a747ce8f20d53a6e31682a89d1f40e41828f109d0f008c0f84e798c6e417204ece4b1d7237bc7ab8f0f0106027252eca5d08ae297a73bcab5157a2adc2f8855e9ce72ad422b8abc9cd3535c7754e5f9de640941858fd291a723f4228890c9197234c22888ca9cbb09bca704e5595822aec55c896f156d1dde2e987769bfb0ffc241849c9b6f17bc2f68b9a9b5b2c0460bc58915fd2fee53782b3146d2ed66ed9057204e41447528e3f005e034c1de91f2972b2ed45c74b5f972a2dbc5af896f16f90df61be802c975f3da47ce8baf1f2a15b453c4bed87860ef483a4bdd982e16542c785ef0cd62fb45fd93e117b9334649e866898471abc68442e1a0d60a147f7428384820a0c1704c1d99a2442c9b44c17983a308c60b4b5596aa115c5c84a95951e2a54554896f1535365610a9563058d360e1ee91889a9348fc1ee8dfc9a8300c401a802f1b0534061848a3491e714f44794cd99a023362662c1991a712e860238cc48203040472b81351ce916de02380431e1501d61ee85b72a2a01d47194b99974251445cc4d3da4a63502687d3432acd30d62d78c34839336546db81c91be134060708d3c99b334f407280dd1b591d1669c8e7d1a923e747bd820b0e8930d615691a109d5092602e8273186a3404687824919b138ee5388a6d061229f25a2c45108ae2d12719c3cf23c51e3e1dc878e9b5336a4101820b1f8538b6712902b1e020c1c7f14e259c4a3bd41818ee49c4b0c141858fd49c433c2478b85571dbd387e182830b1fad387629194469c271754b5b4e11826604fc77a492d925a56842754ba18b2a2e826e0cdc11ff538360738085019e0dbca9e4e099d9e18dc76c4e019eea18dc7d14dab808636aa6fec5b50b5a0864af94db5808636d2694c0e11a5137a631692369b7b36f473c4d33827234ca6e4c37f00ba09ac138825d0aca529c2f44c7780fe441c63b875f0566505a6e0c6372069090e1218a3e9b7b39cc31b8e7e9b773a3c31b8e9e8ecf3dbc31b8f7e86f30de41d541c9827e37a46d08dc10392040c18393750ecd0e1e019855707860e1a43bc8770e6e4c523a2cf8f0e8a3b4a6dac047008a3b8a6d5c045008238326d4cfb5040a4102693c0431a4d363e026820f00f536062248f8f078e0ee4a4e8f989a93112469c8ed71f4635247be4d7b8082384a6b9c195098535b60a48325075a04b2693c0411c11328e10281ff1f5530561058ca29803349c399cc01171d040609d813902623b4206fd00b203a400c80b8e971b9a3ce408080df08061d1c39994c692e325c4749459d82ae084449a84e7064916662ce85990b2230526b5cdf3234a3932558c0491561357e0688d39009201ea646c1031919357617e82ff0cce055c24e84d72a2201ea6adc5230e210c6e183831a92e33ff477689711f95355e6ab9091077a42026abc3c70772421a6a8c0d301be38ca6a4c3c704161d126a3c21504360bfa6a0ccbd2bed34f669e80db01c6372269ecda901be3dca689cd131c3e034c6d44d399a7234f406f80d91ad534f66d680d31c4134e606d80e301aa35ca69bcecb1e263854a6c8f0c9a6704fc0998e5a9a630124073807a9a534c0497e8e329803163c6004d27976a16545d94d1b82725a7c0d64d15842a086c17d4d1381b603546b64d0987ba13aa56cc6132d162b64b1744d589aa11e267fc5d10bc6108a67ed1f50cde4c0a67dc8fb146933de1598a7c99eb22d415988a299e318a4aec4ced8cb25b64b6082ca99d7196c1eb95d912a20dd41c5924f0b09023e024808f03760b2a09ec139027933a609d937d063d339611b9217055133862268b5c994b081c95982b895073a6c6528e5c93cb2a0c4f28a8499bf337c51a844d146d337e15988fb089a29ba66dc3b92105115622a845b1695335e4db90dd05f9334609c81ac999742342949092998b01047084cbf81ae03746b54cbda4b20eac1bdc37b093932be0708cae9977012406795d3059532de51f82b314ed04f609e81311da9)) (q (ReplayFast.packedGroup 6 0x31cc16395591832276c78885670c1931ce49790111ffe3bbc1828ab48393004c35784e30d4a1c0c00b86f90dee242c24884c518e631d40e4887f07f931d6271846f192931ce27180170922125400986af0d661a9438186f90dee242c65184e90d96276478582631e22159c6568bb30b1231cc0d284e12b2638848c08c75060a56bc5604c738922138c63943fd87fa52fa651c6f908de1c0c35286b30d5e13140c696990a3631cc0e48c959eae41540bc8dee98e727649728c731249323e4b9900898e72d54739834f1cf239a2485c46f0d960d6c64385e12bca348c60c890b1aa930662f08c1892170b1ca2048cb93020acc4c6448f858e279466f869903af0a2c7e640398566260200bc4e308de1c0c35286b30d5e004c37c86f7002e062401c8e7f18e500e61ad833d11020ba40ca84e30312040423784e909ce1a5436584c500b632f4334883f266257dc24181991a8243744858d391b2a26442f4803901f631e4900860d04d2075c70f848f119601ea639c9d905f2317e34a83291d5a41ac815820b19d1158e1ad85630bc2579200bc51b0d96004c35786b30d4a1c0c37c805b0ac6138c26280172d3239fc4ec81c8802f1b2c00986af0d661a9438186f900b6158c27184c5002e01c48ff8e7f04a6072200bc0130d5e1acc35287030df2138c62f86cb00b6158c2738cbd2bee13a437b86f908de1c0c3598013098a335c65689911cfe47fc074963708de5b546378fed206e005c64a4c6f99be2d54492834f2011317e365805b2516158e1ad82d905be579493f933105f6175449f8563194d30e60bb8f2097db254417c4bc785f20bfc3328e5c91b70c1c00341198306236c6c08dbd1c12010c08c4bbb991e330a46dc8db08b6113c5ae4ba182f6276253bc0431741282616d82fa92b7494c5dd95f683df06e40f748db83064632455c267223521c67008f9a906b47f473681711b0d057673e8f651b5e3df47908f6b02ea05721e5c835079631bc6cd8e648ecf56446ef817b1d511d160be817f1b091b5e03c93608c230bac8724411843a2ac21bbc17f1b4509b66d781791e4109a66cb817b1cc1098e61c8ccc84b71b5c34c425985961272009c523002507a6a0c8c32839327244e589d52aa2270a009cecb0d5e4a9c00940379d2605dc79a40139d961c0c35286b309ce138c35786cb03921be437b801323fe0624a87818d00e2017c07480ef0a3600dc39a8057990e048449e4037a5761b2c2628cbd2bee07cc02b837f006e3bcc767928b178e26440f48bb300ce2d54739834f19fa18dc734403780b607cc262834906ee3b3c1a981e91766019c4f28b55006e39ca0f4ce2d156a2b1c55e95511575015e02d84c50b3e0be417d841f257618441a4825904da0d1c2f483e104c638b45af8ac10b1239da009c6f703923b2c35284e709c61b2c0098057092a21c202bc4e308de182c273847700be1b2c02d805708224cc41c48a770bd1015e237860b08ee017c9ac849d084a12143bb81cf126d00a60bd8dea8027072476584e90d4a139c365802900ae125439a81e90b9e17842ef841d04ea5134a598e512bfe004c0ea80a5295907a636586a50e6a1254274805902123c4416c8cad2672146c3a294b32b7a57fa02bcecb0d9607a426284e30d661c0c014805709ce1bdc28d805b05fe096c20a826883d3131476584e30e06072437c802900ae139c37b84e90b3e12742418485025a4a0476c963f2bfe387469880851c1a07a40164745815202aca7340579cfe272c4e289d5139a19bc920402983923b2c27486a50d9600a424a8c870b9e17842ef841d02420bd413b805719de16de09695fe874b014402e80351a0e346462f813f00820e92014c6f71d961acc27386af0d96016c014826b1daa3c7a247c5b7211a3c3c81b8bed060a444a014cecb09ce016c37c81c909d21a9435984e30d5e1b2c3a2848f266232b4b0687771d9e0e5401280290a361ddc767835302da094c4558dbd1eee3dec3b38ed29157094c66c88ab0652346c75648abaaf247f4541476798e63e1a3a2cecb00b61bdc27486a50d661b2c2cf849d083e20fc2418485025a1d1417d825904da3b8a3a2c41f0d9657fc4858edf05f500e60808d4119b236f47bb8d270e8a3e347cd8ed7231648043b38753007121c623793590c161cd421285df190d1cd61398f171e2109be23b846f26b2017c3058ef3084a4cc41c482dd128109a602d826f04b617a4a4b94a71bf9098e5d9806713ca089c46d8b5484a72764abc86371411072676584e90d4a1acc27384e30d5e1a5411e86cb2d3215dc37c86f71e4612547b781c904c6085478894fb04a60de45588d5f0aa6506469f88ab024249d403d8f6905863e4c6da8735191e3c0402e80351e1651841058257827e44420e4cecb0d5e1acc35296990df21bdc7918f6f09d2139c36581c901e2095c13488ab00f60b04438942b0212256c2f44871a88e1bdc37c86b310e2199417b48718d4a1b2c0849497195a49d443841c99d961abc3528f231ede384428d8ecb09c61abc35986a51e463dbc24a84e70aee13a434a823d0d9601646568ca32b5e0722651c20f1b1e0b0c22c41c98df2107cb4c84c5079e3dcc4c88f0b198a3dfc6518dd303923e6a662cf0b083e33146518f7f976616245c58457169d3dce10789b69edf125427184e70aee1b2c12f8265190e) (q (ReplayFast.packedGroup 6 0x57634387010b9a0574129d1ab06b5057634387010bba5792061c071003e138c007852308de1a1ca8284e70d960574b8480c303260db437f82c706b603ec05980250046525ca5a94890c02109a061c4e90d0e1b2c38085dd018623ca0aec071003e138c007852308de146c3439505098a05740c982c712b603ec04c81d1aa0a0b1c23789771276248c20d816f1519057634387010bba236c061cc69014b57941ad401f8d0e003ca82852309d2139c00f8049288e068c38085cd0bba029403d803b128e09dc10c86b8814b003c29191ad0d0e1c042ee85cd2a0a511c02480eb018609dc21197070ac2074412c401f932e029427484e70a36094c53486b5047a138c291846f0d96123c0d086ff003e08642d5855b0b3e4f1c01280af1a72057200fca69047a11bc03d94ad003e502ca2683ff1abe3b7c0ae448f89d2003c343848e932f029427191fe93273ae46f781751ead094e271800f0d0e1ae48ff852309d2139ca82832104a525de4ec8118927743a47bc425388de01ec166944d04a6423a46dc68709d2123e3658701034a0dde2eb8110814b236cb84800f091e1a1ca8285230d9624ec0d086ff0d6a01c42738cbd014a5c1c213938306ed029627197090d6a034402f8071047a11bc2d1928703b207cc998838b12a202940aec09d106a057249dc4e90d0e1b2c479c1110349236e00786870d72123c068805f00e208f4271852308de5414365869f03420b8c4ad92952aa6016c33482cb014a236c04ec9d90139236e41a96bc8d3f1a1c35c86cb0e0206942eb810f1ad9123e02f807109d2139c343948d122224ec2e685dd0c4a09dc21181d90b61108e17786b8839340240e48f74801f148c00743d187da181c2114377a6520bea18acf0f206e3fb472581b3826a236a047c48f19be4042009c2d90629003e299800f011e004c37c82ad21be0084a78948f23fe326c0d24145828a37740b88f48828b05cc1bb408f801e023c0a2849516be107a0a2c533011e003c15696f10d961c54303841f08460f541c483f309d601844a88992811f14cc04781b302890b867858c01074905160a8800f055a1b5c4b58c232bee048424a88f312ee1c546a481452e4e1be45cc8f0b13b23a3c4ce41b3811e0544611849505ea159c17584910d961bd45ee8668811f14cc04740918d3e3dd2047c51b011e1bdc37a86f9001e4d2c47980130e2a30d436b82ad1cfe1b9ca7e85d500ea3574ab7910107a22814170408f8a36016c37b86f5001e4d2c38a86df06aa276c4cb9311184601d40a5805b0dee1be436581a5012212742b4808f242e33b2048c6f9034a1bdc37a86cb01224cc40d98cea932f1b2c69e805b16c23afc4cb4b619a9232a489c4b5f8a7a5c023b3c7671b612a5692c839324a1264e37a856292ef15049a5496f9f3625bc6c281711cd525be0b7817b1b4122067598e048d3f372c0bd8e94802f0b7c1a3963f04760b2a007c0130d96138c27386a509d2005c007849511024d64485805902120b6c65684e309ce4d64709933f291e13a435786f90dee1a7c03894f12bfd1a7ea4791f10d3e017c05382ab126e0df44ad83b09217173c2ef841c9103004c00b800f09c6125420f934309d225b4b78805f0f1e1b2c352810900b20b6c49b8425190e5aa468784490d5e488c38186f900aa256c28d82d9098a046478587bd96be16245808a4116c22e8c6238b7e8f1f173c2ef84248e8b183417c469b8892046220dd5790c6e34ca08cc9cf139227144b789c6801f1abc00b87030d4a1acc27380130d961be437b8119001e1a6ca78805f0e8a3b6402d849d0836276a3a2c08727f2016c65e811506751a6e00986af0d661a9438180170df21bdc08c800f09c606240ca92230d2a0bfc17c860d220206640fb8d47268656bc1528dab079e1a6c4858e2d176a1d145d7469b8d5e004c00b86b30d4a1c0c37c86f70232003c27181891cfe047219dc93713260df208ec9cb08a22712007c4e3031206540ac92230802139c34a86cb098a0d241ad8881067a0cec880956f2b5e36541e787bd29e201c406881db0aa625dc41f869b1b6a31e4080878f0306462c3cb8747063e37046dd9245001e04723ded22311024404ad7835b06760d2427181590d9613142b184492686076c2a9883f0d372d7c3de8b8516ce2a5452383e70d351ef68fa90e110b2477c724456380b6331a08cc6a500261ef463087bd02321b2c00986af0d661a9438186f90ac6005c91184e30796242e17c8c5f268618323dec4e3002e004c35786b30d4a1c0c37c91ff2a1e01c407786cb0f790466352801312160464630d48f2bfe13a4365805b0221046648586cb00261abc35986a50e061be42b183cb0892005c37b922309ce016c20f936f197a4cc408c82c72ade0bfa08cc6af2bee112400b922309d21a9435984e30d2a004c66c82ff0c1a32b488081f7020236d408c490b89c647fc0778071002e112436580130d5e1acc35287030df21ef62b1922300b6107c998860d8f7a0bfa00bc013002e02cc01092e1291e557c37c84e918c10e967cd905502fe37ba0e4c17f1b95005e00b84950922138c23787030d4a1acc35780130df21bdc48581c9032a0624306959b1a4630641638c731a7e332471683a498e71be400981890dee11bc4ec8f0b0c6e31ca306c6cb1e2249fc2b3860d13b531ce0ca86cb0332) (ReplayFast.packedGroup 6 0x1a1c00f86cb012e12544858c86812f139c29180a708ee24bc00786872a0a13a400f91e50d96025c37f81a103460db41ad81010d6a29a410b958b0141085e135825d05f6199420a859e8143554c35a90b32876139c34384010d9633642b1866505ba02841e785b103cf018c19d41018d0e1ae419082cd12dd025e343950509d2139c8f286cb2c7e1c0401d807b0bba175c0808219014a025c06788f282031a1c38085dd09d2139cb1f807b007654148f286b9042e236c0528097019d029e27486870d96079cb84811103ce161c4978101001e007c4b6805f00e21a1ca8284e90a46479426281a506ba0db405388ed01e20954137c495083d09561e589d5139627142f7855e814f5c242c3805f0d0e42ec00791e50d961314053849500b23c4408482d105b642b449b8255015603cc20e81f98bd607e41379023242a5bb415986dd14c909be51e855f146d095639a808f03f327344ea89b5139227146238980814f1ad403881f90156029c9368744814f029c02f83cf2e0e42b417c81d304a907e6b8486b500e2139c34390bb0d9613141e580fb023249b4137874483cf1b2c00f8687001e1ae40fc892f020225b402f80712a0a13a4291895b252a0f3c0f388ed01e20b1c2b1943b2aa6095616e833a83f312545ee890b01e61e3a0f3c0710d0e003ca82895b217613140f380f3023b30ac08cc11d0231079e26283cb0d3603ea080c4e90d0e003c00f86cb06ee5c2408886cb0d0e003c00f83772e12321c35a896d01a2017c038950509d2139c29191e50802069437f836d06b6182c05590b30b62040447682550ac617a487f93828203028425e932904ed02862b5823d0d0e1a5436585811dbe028408081fb03fa07e47d6410183ce081c1018fa88143040424480a103ce1ca43b1874726fe39d46bf8e6702e206b2394c7890eda4bc47d6811b1c4d079e7958f671a363a22050c31f0f221e4c39491cd0e864dfc05083072636079c4fe8e82814337fc0508d7c891304042448e5b1da23b146368c1c89130c7c3c987970ed21e2424492f11dba046c70544899d9a39643d88d8c86ef25b427486870a461b2c24481a106ee1c024b6c07109d21a1c4b681a301ce1a7e9a3870089131a1c35c805f00e254148f286cb0d3e0db417182f112b607cc1ad9553287602ac1658488925f003c343801f122247fc07b80ef268d001e80e8ff120763c4c0038e4c91ef406418a80d71c95001e06b8135000d18161858307206116ae7838ee906063be22d3cce116950516078912d00c600ea047c1451f49007e287808f055a47fc2918b61003e003c7d2905f1ec2423c0b989d884db3e9410dd05f02e63d82047c4e909ce138c343801f001e148ca82846f011e24bc9a0848f042705141368f82811f138c007852308de1a1ca82821b0d6a13a4273801f0dca23dca00808f235a5b642d381a306da01ec61480d1062a18144ec408f801e23dca00801f0a36148c10d86b509c61a1c262808f12ee1b94271852308de1a1ca8286b509ce1b2c7d2814529660694694836d0b5616c410983150c0b27940338fe1069e2d522d5c4e308de3e9469486e50d6a16ac5e981f30c0a31bc18a48f7803e003c27185230d0e541410d86b509ce32f447b86251852161247bc51b003e003c262808f02ba25da047c46f2a0a47fc0c681910326244499f807101a23bb40f9808f062b0c5480c42e585ca23da5eec2e700b1086e00f800f09d2139c5ee86870d72086c55884e326ba1b2c2919505225a4d04166805f18be124409082e719a1317e73f848e85cb0b942b34c2b9276248c0b9816f1d552f7600784e306f3148c237896e813b3d7c0b88df6803f2f7400f8b61013a148c28d850f06f12baea0081a486f305442759253076a34241568495001e1b2c61a8c5305e2099413380532a0a18b41b791ab0cae50048ff837918562bac7fb8f631e3637ec84890451f4e07f4a544bdd8a1e2f72600cdcd1bf618dc6f94bdd801e007c5b0809d176b05445d7cd0912dd2dfe032806109d50de636b8c3518a6099c12a862d06de0abc1bc81a503e2052ca954a8d951a3a5a04ec50f003e003c04e8b7f16c2148c41a8423091d2dfe29a8b7f0c5a314a04ec50f001e027400f8b61243e01d44b74b7f96fe0f542c6891096ff14d49a24b6187b214c45afc59309d52a3676186371d750276287801f055a003c54686ff0d32016c3658523032606840d1836d06b608f404e80af04e2525a04ec1d119b20272546c2ad0d32003c8d6931112dd265e0998df918ee394a4b8c2f10d71007e00f8687001e1b2c4a3496fa11e408c31b9096928f358c643492f81e2513401d483584ca561a34cc3d908f1156e2a7854d2de65c1229dc5db09f5123e4ec908e81870d6cb4d927f05b2153c0614423906a14ea20dcf571d7205bc7cd41d1906a3e920aecec11f4a05bc7b040c3ae0a156c2d840398bb652fa00fc51b0a4613a427384e30d0e007c06180b503a21ad4534815d0326068437f803887ff169c03d4039801e54142378cbd0b0a0ffc4b79505058e11bc4c7803912e10ffe1638c6519be55e20aec01f02b9096e4f281d784b61a640eb901083a302d4271800f0a4611bc343950509d2139c36584c50d7224d48ff95af058e248c49d970505c60c84998807b19ea074449787c11d2d0576007815c8187007c00780c30346)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d67b08ec102ea37e200fc46f0971003e00786cb003e01d407d80a1092a05142878495020e021c1568b7f2e023bd4a788e512b0a174c27c819b24ea58920a2c68709c6139c12d95850289028607d80750142125425380de8143003c00f80750d0e03ec24a80a1028b066c38040fb803e03ec0a2931f0a1e0ab20a2c5230a3603ec00781450a9a506425e854d0a9e2e646b3414581f6007c007837904921bf437d8145001e007c03a868d0dfa125407d8b610312143c13d856705c2123a13dc49516c2065426290dd05e626444b782e100a630d20a2c50f003e03ec03a810716c2003c365814524ea5894133896e849301d424886cb0cd2321c287807501f62d8400f8151001e0ab436b8d090336541438085cd0bba0bb413d82c912dd03ee00f8075020e1b2c34380fb010e33bcaaf8bdd1e220a3428d816c81f7007c0cc801f033603ea0dec34b069e291a08ccf131fe20c1c81d40fb82321ad42738075092212542718687003e05440ca800f0d9646b438085cd0bae18ac3168669037a464c0c4846f01f506f6176856882330464273807509221254271868702a2003c36586b905e20b9417982e717ba5c949999213037a4d746358ce725ea2f0a0dec5e104923a6c0de4119801e007c03a819b02321ad427386870d9646b438085cd0bba2f4c2fb91932839046634386cb0d720bc45ee82f31c2101d6007801f023201d41bcc19b0a1e46b498842fd92a20bf218ac1e3294e111a03ac119003e003c0cd851b0a1e1eac1bc80750712046400f831507aa13ac0ab805b16fe0ab404390df17da0f54365932f1daa1bec99843798232143c00f82ad263e0c5618a81190a1e1eac007801f032a148c0cd8189235a4c4491183cf2622425c2cc8378897b0f74a8a43158a1e0c521bccdf91f4a3c647608d5726e10c56007801f0232148c0c48b610971051661a896e8233138c0a283d90232096e291935883df035406d8d768233046435a81450d0e007c0078523033611bc9a187010bee0e4c05041bd99ce32da08cc145001e1a1c35c81bd003e0f6422486cb098a148c0cd81890a3611bc23b91ad0e024794911805f2a5e175c08a81ef05b60b8c19d816302321ef43b341ef8bae30f405041bd837a1ad40a2801f001e148c0cd846f268642cc2fb41bd801e05141ec801f0d0e1ae4291819b08de15dc380860b1dda17741778276828b007c1bc825b0336003c0a2955f0d0e1c042ed91ad22fe5c1ca78414589d21a1c007801f03361c042eb8523235a0f3c1bc86b5032a541428d825b07ba1b2c2628145037a4cc403a82f9263e09ac9429706837b1a1c36587010bae04542ed91ad010e4cbca89821903de06f42fb83150ac2234c1be448988a2116c9db43159c5a395212dc687001e007c0cd81890a461c049a384b881f734e407d8a6904b60c521bcc379003e066c28d8489001e01d404386870e02175c2ee86cb26620454997910502d912261bc801f001e066c343869e86f3122400786872a0a47e4274814506f112260078523091212e67d28df9211e2e8476044898312007e287801e88c73e0476d83071ed90f2e452904286ef46b46f4426f9bf63e9c76187af1ec509860df81ec84ab182c12e85e8827704c409d8ef8842f0fb4a9040dfae0209ba053c0e1197d025e0ba81771bc101d6ac2858d0e01007e04b8075003e0dbc629401f80ea037c04b87ab0dae007c00780a702a21254ac2841f28021c0432d934b034a523c130832505ed047673781811b49029e04b80df0dae029c32d94c905f1040632b8c2e80eb003c04b807502a21eac5d74075801e025c36b87ab0ab6037c1568523003e42ec36581010dfa1bfc0c9836f023a494c54a895b00ea42b430193290b0a16041d584211cba4bb208ec4c526220472080c0df012e1eac36b8523003e42ec00784c5235a4c44080862d246e064408e4101801e46b408041f98c1609e206fc0970f561b5c00f86cb01be1254248890b1c26561420f8611190e1bf40fc80ad04ca008c04289fb125907e606f80970f56003c5da40df812e1b5c00f800f23ca037c32d81f918a64b541ad825f29920bea0fcc01f012e037c3468523079e1bf437d86590cb62dfc36b82ad03f248dc0cf80c9022e0cec11982a721ba167417d41f981be1a3437e8101812e003c98887ab1246007c91182ad080247fc49d81011c3a30040b887c1140a3b0a080c4b90349037e04b87ab16fe1b5c291800f003e47943659505014e068c1b68c5306b6156ca1d90b300ea256c1e781f32aa60b2c19d82dd0cd1029e04b934b003e025c00791ad2622148c1e787012a0a1eac36b840118a6355c49d8923014e04bc0a58157034a38740f98873180236d463c8462814f175c36584eb07aa4aa470e88f281431734b414097801e1a1ca8284e909ce148c00f90bb23ca1b2c262892f014e11dc04b80a1092a12444858e13083e50045ee86691e2238740a286b905a242b497281a510be161c1ae86ff287607e4a4b40a1812e029c497800f0d0e541427484e70a46007c85d84c501421bfc080958b0d6a139c23b84e9001e085c17f82f90432183403d91f1072633d406f421789d2139c53486b521660bfc8758219084d040623b86870d7224d4ad79351023902860078687098a46b4b1f803b00f6028435a821905fd028623b811c812f139c29180a708ee) (ReplayFast.packedGroup 6 0x3e9484a8525028214a4214908f086e10f48428e530776035405d81ad0016020c3ae8763100a1ee41ce8bef073d28965128a338e22417a512cafd2c962e42502cb2316764f9459649e593ca2e3a2bfc57f167127f602e8387115a33724fdca2d01362c3a4f2cabd0d422bf24eccae10d422cca4dccba716821a8457849a7999e05c4622426984d23b5a4cbcb0302b62e0219dc0a9067522064408e2293232cec3508ae692ef061457d8abb07222e0a4bacdc31d1a05ec7b5492d9d5e3d3c0ba8de48aff15fc60948f39782026c52a48ef98222cdc1c88ae28fcb280c4d3839113711d7e6508e8b050e380a3adc7152d9117d660985f5180d103e112840e87730ee41df90768e6f1cdc7ba80dd1b5d1cde07080db1b951cb602e83c3076e3532318cb030d422b0a2bfc39115c9158e89394f689bb0d8456144b38db61f9436c44ad96722a94a748ae488230c8403d433786c22ada176cac9224e202a07dd15b22ba1b6201dd09f216d007e00f803b0a9e136c176854d0a9e2e646b0403b8a3e148425684af00761b244bb801f098a136426d8c8727de1c4c90f91ab23ca54d42e68835066e15fc07d4337972a1eac9798bb285c3089c25942c198d62d2a14ec6292b7106bea388b9281f742446f98f9f1d7605ec50240a38df21c4201dc51f095a12bc00f84db0e2a137426c8521014601240758293034606642088ab1014a085416093fb04ce00ea051c4ad095e12c400f84db0e2a25dc25080a30eb63594643829c8147007c9f784db0e2a25dc0cd80fb01460b8207dc2651a420da41ad40a38802066c25684af0962007c9f784db0e2a25dc25084b919fe321c2b180a3066e59d201dc03b0c625492051cd3911de03ec39b875f0e5a06bc05188f28f5725d43d58451176d1d6e498933f0289028e6b580a3077211446c58d99125a35da14ece53210a423c216875a85230a4414e85e892ef007c1ec851f0aed15962f794ff275500ee6b4803b0aca2e624bac4570f5525b69038285051238ba4adc5a72039253e3cc873e928f3d346f181751d591cde07d87370e9a34dc0938833020639c210fc21f299124ee47f9721192523ce7aa8eb7298e37b23afc75d0ebe1d348e6893b29c623cc70a493b9b1620cc6cc492f8f720e82477ce811b663c944778eda924705d4491492d90660e743a948f38eba1d7c3a691cd294a049a477c8332382531a469c103286121ce21e88d2902f184c47744618a521182362c6c52bd517d62fa8cfc8f8317bca2f411b83f6046a3cdc5d7183104e609c8cb48a7b14f43cd40038066000a3dec61b102d071e10181c68f631b3c4a747ab97b611345e047298e7602fa36ecda7048a3ca2348cc7d0e52333a247c171188509562c48abe8233525c12a401f803e0bc408c42e18972123a08cc01f08fe136c02d811900b6007c1718d650955046638982e3120d030e19c8370803f12bc00f88731aca251a00fc01f267e030c43981191f4a1eac07080e3203109be1ac948e8187007c1ec851f26b1007e00f88731aca358c3d8401f803e21cc08c80c309b2542c28f87bc8187007c43984db08fe4e1c06191ff00e24b044b740c3aa1e007e28f811909b2136c43988f3003e108c23f8401083e47949c383890f820b8431b826f0dba16b434880c291e7148408c88f30a3e11ba479c42309b611fc262938713a6275c97989cc8f833de46e68e970f823ce2476c5a713251ef6847807513b1079e07b8476828b12c40d24119833214544398145023247948d582712abd046628f8145010e13649ac8119020e12540b68353016612bc2f14119828a079c08c45d185120ae208cd32f0232557a0f3c4d9028a4d640a28087265e136c26c84dd08fe21cc25784ad01860b94135825d0156057c0f3896e828b147c0c48873028a46ac2e786c90ba21ec62578c868ba321cc0a291e5003d051623f8873095e05146b185d0828b06240cd80a7032a12343d881450f790ae606b80bf23aa0ae23adcdf91d82394c78c875b1065236e13f837091a703b4b78487389b621ca452c6cf256921ce290871290bf0c141818ee68f7b3a047c08edb18ce3e2a3d8d0031d2e404c6338ef085c33e7c75d82e11eb11ebe0eb898c8f573b047d2815d183a3d822e8c2f5190e49fc2e885e52e1d095612a90de8f270fb4a7347898cc21994643476d8c5e5874a90448bac3a122a0f3d0ad14d24b040e181e68ed303540708e34805300a475a476794661a84512474784d6438c03881da894f3b942534739a27a450c39c45b18b623d5a3a1c5cd0baa0a9a394c16f19651b76305841f26de4c9c13b469f85860b0403d469b8d361a7c73e81731cd91a7e34d817d18711a6e7538f8302de3d22308c13f02663bda269c4d30571178e4858c870ba2178c20e460d9a5e05cc65945f787da225420e45b19e6e18dc7af45a7968a169a2cec2150e891666a8c8e7e8b1b16347cd43f987f253aa0e0c04d03820cea2c6ceb902f637ba2c2ca3d15fa595c55e4581a71618f22b5c5ed0be628fa2b0c9c308ae272a2adce051aea05d470d44bd804606fc42f44b99f4a37e40b88f60894f2f245e24379820e05b2176c3dd22410b961ad811984d60bea003c119000d0b860708c1c851b0f645af427b81ba35420e6c9750399092604d8a36814f029c6894145932e3c6207dc1390266398a050c44d1389)) (q (ReplayFast.packedGroup 6 0x34415683650a4a248c6ad90bf2a621b9c99b94fd0bd6227a491c6b90cb61a241a08a2b03e621441fed0131e0e391c81881b31fd10d968ff82ad267e4fbc01c81890322146c1b286a923fe017c24083fc8a77169c5c6436592561c4424086b90cb60be424a853b06c91ccea358c0c8bcb208427d457b9bca05e47a74039aa1e00e2245c66f17e50dee4ac8967129625944b487f32c4d094e5c78733286906fe2f792e282772fe40ad8b3a80af2a344918c008073015c9f7818903224cfc09d857b007232240df8525090214ea0dfc191054a01340c4862f0eda01a4155837b037e0e9c1658951299900e69f78191054a013402a818904a6149436680390915094e9f7819100aa44dc31792bb04a515ee0c8818900ae15ec9f78155092214ec29285e50eda297c719453b854a013402a86cd0a76122a2f2c495083e15ec29291370c5e1db41558e330bca321c354896f18222ef459b8ae306c2006209dc1910312015c2bd813b07f65bf41568a5f99121a94643457ba32a10fe0f4852486cb107c354896f18222a8c5de8ae306ca00621fdc18927de0ba60c68261a0e23c64821902312e63d8209dd33f00ae4fbc0c48191031a055409d96fd184601cc03882ad0d4a016c1308525297e42ec240883f07f612741ca871105d244e2130c6a51912356c36f826103e6272c49681d72aee217c52f437bab9e44241bd4261a936189caef843f04c215ea09dd33f00ae062409d852527de47fc03994bf09022c6c2e985e7093a02949bc81d904ed04ee99f8189032206342148ec11ca637e478c90431ec241c409d830501a5208636685d30bb60fc4ac64057a67e146c291800f03120644262882117ae1b2cb7e86f500be015a410c51b0a46003c0c48191098a2f5cb4c96fd0dee20841569135257631a41ad4bd7a35a2f9c5fa8bd7181230be340839b18ad208600796fd00e627fc5eb8aa3197a20842ad82892599034e069935a985704e409e8e7a984b169c9754c1d927e0d1a60cd69d09312e665cc8b972d7e2e9a60acf17190609ca5f7c6650cc61daa5eec07700de11da5ead5671a8a087435e4bc981060af25e2c3d714d12f0e0fd92328aeb17bc95740f981f215d25dbc6ab0cd123a618288e8976b0b2c947802c86f3021c1bc4a2f8b2a4eb2510d6410dd51f963f28351069e28ba3f2ca5306962ce23c5ca5514420d84517410597ee2fa459c8ae502b6041239fc7e5171d1676b29859c842b1e2c39f41bb842a594cb7f9101059206ecaa34bb381e62ecca994ba19742393a5d9d27108252ebe84a8f19094642125d0ce4b0a52388a24bc659092d24ae49594be942b12044ded0bb2c2126264de8a15069a26225cacfa502fe37e25b0cfa502fa3b025afc6072bd9268e33e867f13451a8e351866896ab120424c4b4581e64c7a5a0c0732d2d2cb61de907c95e3332c7d14ab182863052512d0df082e008ca9349df84220982425c5291eb5207683690690a523e22005c1470015118633e867f15ad002e0058461109654c45b68b7b17262d2c40e8b8c9213184cb1484f4913f2db45bd8afd17262e2451e8b4b171a0f942a482252149212e117846100161b9c24093370ba613ec0ac8afd17262e3451e8613044a212c55e482788fa227a230c00b08c21fa64048675833653b2230c00b104e118457d8af9161254c457a881d16051186a9893370fd24cdca9894fd13be1494214846116d62dbc51c8b4716e624244e344618dce17ac99b953129fa2ac41128af1144a19d423e83e520b63e0c1ce846124ae274233acb811392115c33a4af19692270c6128b5095c3184cb154ab194762ac451a4a95acae2ae2512cb7d172e0f9469590a493bf2a544ef8a2514762ac640e8a42944b08941a589c9139a27441f2839c904f209c5849337149254c4512834b13ad209ea9893372c0e28944138af913bf28e41a589c6904f1b9c2f585cd29fa209c57a8b032c4e21943fe93b91b5a1a2439796ae904f289437385eb0ba61b0ca7e8519297e4984237955f06fe2a545588225069627444e689c513be184c2a48826956328dc521898108a20e9254aca350696270a512c51908de11723f4cb7917562e1c5ab8a4908fa115c92b89d68c235c1c2ba400b801608bc3088a248fb70d3c82f46118c221c44b75800b0fd21464237905f1f4a5ae43ed89d1138e48ac2aa866f139924e61b0899c8fd31c4400596eb13aa417c7d287db82fe37e4a0892608ecb187c5ea4611845e002a065c61101963b5a208c323082106f63b281bd144e0d445834765936a26041a689d488e3577417b445da0b63e0c2949054888701dc238422f82ce24e205dc22d0059002e05d87111f4a417c00587b90e2208bc5b68b7b17262e445c68b4b227e589a117c22f212a050436784010c161494220842921f6394c21d844301aa423c84283c50eca117410d87db032a1fa41e08f1880173e9484a905f0a52423c292843b0016086c0bf81631bf203cc86f90fb263d28ce387905e8f732e4451e83511395002e4e489d7001627523b1c6210fd510de294903c873f19bc9f140bb81762c1c05d8a33170a2ddcb5c967303590e762a485ed214906b68e28105158d02ee51280bb14661c445848afb15f24f943378aff24fa2c147d290950a52423c005843702e645a440296e0817728cc1a789d7069e27241a787110017) (ReplayFast.packedGroup 6 0xda456b84612276218438d8b8924f22e421e5c6190ec90e2e2f8872e86630e6c3de403980722bf217ec15b1052170cb15428d8d8e171a129c15b2b29086e23e958e807300e43708b930072514c10d422d8cae2fba01ccb9300720d741298b37164623ac59c86130bde19f489d886510c21ff438d93ab24f20d243f28b3527624a1c0ec822d04620e2c2ae82fc84a72e445c6834f00720d740df8958820b1c6c9d54039820a00e44c88b8e82d30d8cb118330820b00e45c788ef00722e3c0828b39027719ac3b8962c820b00e45c7857f0c2600e45c785ef069e4f0201cc039020a2fac59d8c1318221b1c1a7813b181a2b9c169816914be304c28c922b17b62f041cd93ab23361c5a0b4cc0d17d61ccc603866f23ea215c42a881910ee214c23e8bdb0a322fe209dc1051676304c1a78c110bde1b1c0ce8beb12d200e43448253180e152433791f510ae213c3fe90d315ce0b4c34291eb0276194c553847d0c5255745fc8519107e2f6c16e872f178242ec0b28bb482772cec2e1861506662f6c28c813a820b041459b8b232c4e218438d8a7527562ce2082c169079600e40828c0f173e0d3c30c9197230e21845fa871b23ea300c9158574820b05a41e586130dd62184857828d17d2302c57283612c7a0414529851917b22ba42c385892d1d0a361e5828c82d300e40b48b3716462ce4b1388610e36094c93c8b3482d300e40b48c0f15c60d3c42e866f04a6300a0b4c4610d1200e430986eb10ca2184857825307aa2b94602836105a658f42f6810514a614645ec8169095a2a940ac90bb151905a631490f102d10f56230828d8c261bac430871b069e4eaa129c6890b46070638886b682d31cbc5df40d18d124f0a01cc0d1007100a60148f968073272c0e08169055a00e412983d523ca0a321eac1c10e250a3625c91ab0c1202d2129c1c102d20ab401c82530e264794146931f0a4a06648d5848d112a0b060a88e3284a705a40e082ad00721464b78871323ca0b020b4c1c1171e05a450189e913fe280430985ef07aa4f04129816724fa27ca1eac16903821cfa129d5970f7105a60b482530fce1ee20b4c03903822dfc156870b04a605a436b852507aa12e40ae9701092a05444b583f50f2602142fb43f58fce02d21eac03903822e3c5bf82ad0e16094c3d5816982ce05a4491425383821c2c5c782ad16fe1b5c01c84c507aa20842928a1520be12e40ae812105ea0d6c12e82652e0212540a892851a1225ac24590972cca309c12981eb07e9122e502889f09164bcc6024a058276281250ac3d503822e3c41087ab82b2281450a8be90f56303a50ac6730cd64b4c853884f22f2427cb168bf4940b2fac6098bf925a611f49dd482183822e3c2bf866b069e28121eac1c10e160ab401c85192de220840e082ad16fe00e40b284f90582539c24a83d507122594275895f02ae2a8a160d31f0581208625c8d631041248e25c8821904252fa0e0c0d10382272a448c68505a6474a2c2cf9b1eae05c46f7449da17614920e0c1c11725123e666848f19610f2e33e867b17c90dee6558b8c838312740e083cb069254c45c6861306f50f2e0e087e911210efe56b837b96f62db43f58b4a843716145c641c196c21c4424e852509d2070401c837b20be2244367821b17220fb41df835d06d22b5c37885a9102d0efe3f380a50bc208d449f927f15ae19c48c38b7a8437139c10d84b91ac605748118fa52966327c24a8c870002423c83d86ad006a0efc1e54891893a297a40bc8610fe61c6c448448b913e122c31f867d102e2c8c1b18a928917227c56b85ef230e122c9f1449d89ce070401c86cd217612044918b1b12561abc3529195297e321c2ed8423093a372450a49238382146485d892314422d863dc87e714e9288628c964106ba1bc4430871b172242ec2ba492392462e44510834906861ee2510ca2116d9248e5b68b911246288633e8a2110c21c6c2ba4ad78c264b22546c86510c21f1c857917302f20d3c6078bd9177e584c2f890c88aeb15d436d41c18382272a53acb9112470d3c57e48f3951a59220e0cb8d17262db40e0861302b2248a448d1f517e516a61c985a88f5719f4309962b0dd606fc5fb41c1971a059c57e8b610a321b34273803903820ac42bb8ad716be29d40ce87ab074a163424a8c871122514c34486a911e61ccc6f84a7588c2288443287fd12932d748948b4a83832d843708b9303822db2370c34906964cdc51e41c18cfa14640b281610d9a139c0cc819b02b228848628861215e29d402a82a50dc21b9c02686af0d4a252441f8c8705a232f419981c124ba17242d38b8b26c62d725b0c16715fa2e440b38159172606bcb2d485ba24e216c9d54ad7926203c4a98931e843712e47d2883504352a8e1ad82db039e0bea160c48d092a0b02546d0b10661297e5b68b9316f62bf40d787f892cb2d8482f4959a27a4fb433e8ad6895b12b4609489f93fe2f9c44f8c1090ef152c8e995b30cf62faa01cd34b27de543c01c86b50d6621da4a5c667183921de4b78b8c8073064c01c43fd808221da06ecde7202603741fe41b381ae06ca062d1170189248eb158b7a913f2cdc5fa90c315450fee32c86b88073543c01c43659e8a3a8c0ba8dd8807300e40aa8c2307f50ba60c482e8807300e4068c00f171900e60c68191031200e49f791ff00e2))) (q (q (ReplayFast.packedGroup 6 0x564245880522e9122e5ac88d714dd10ae973847d0cfa145a1ebd35716cd0e762818b84865f18a4aef428f909e427c90c8b6a84a718a415540b188c21434058421b8be608940ad821b07ca026c319423f87ca20e41a5828c845302dc53d41ad869628ea06ec2b314e102de11f8a7c8163118428780b1160611840d680b115ee02dc06e825323ca08a2129c461035a02c457b80dd016e08a458480b115f202c425286150dd621943fe880f035a54c41f38461160a094c1978a27051e2bfa197c53327490a3e2f9866d0b2a5aec1ce425386b254c2114c3e70c2a08a45a18b15165611348ee87f70ffa314446c8b3c8453185425286eb10ca08a43fe83e70c2a2c34594844d11b231445924229894a1854375886122b211f48d88af481bb140c57d40b795ee1b24b7287090a06138caa488f90dca17342e785d50c124f141a480dd279202dc24c82eb05e254b435f86890b0e2c0457c8853102a45648ee40b79666299c58789fb165e28b436183e3091502c6230850f08c206b405880b70452067412989b8845302c4a29828f23ca487cb8d82530a062e9c3398b6304525862147c70902d108a630f886510c24564b538bb914a22ff42a4963282d318c45d340b788c206b405880b7033a514c12985030e5e08a40b442538d925b94384954911f21b942e685d501b908a6350861528a627640ad83e70ece1dd41298ada82d318545ff8bf114b2056c1f3877504a502de0d680b708c1037627193c527921264175812305e254b435f86892e0e261c5e294550a8902de058850301ba1b948d585d50b9a5c6c90f91e528a61b2405b84e3278a4f2424c82eb02460bc4a9686bf0d124f1cb83829b016a2f14a2a84b881bb514c38480b7816e2d645b5815b07ce184c5ba8a392c5a219443090af118902de05b921910c245641298976816f5ad45b240b18162140c5d58a7b016e0d241a59337148502de5b18b73132e08a2058c8cd0162552428180dd16d22de45c3815b07ce094ca2987f70ff602dc52440dd919a03745398a6f065e29c206ed5310692233411383630b7e192c41683d702d213040ad88650f02514cb76828f14762d6c2f9842b2a7502c605885030b8e164406e8a91152e2a1c54e844d08fa495ca298a1c81bb2d5ca2980dc8b8f0d241a594fd266e28d451b8a4514361ea451f4591919a16445368a6f07c629cc9238a708b23089c1b1945307ae05a40ad864b0ef62d242f896092c9e29321ebd0c502b62e0a06ecb691492113433c40cf844e0d8c98940b18d925b94384850309c623e437285cf0c124f14163837127921264a0082eb02460bc4a9686bf0d120f5cb838a69278e02c4012829b019e037460f8b8702b63cda06ec8ff01b90a36320828c8a974b3c4a644a98a1a11820d6c4610a1a06b2126c4110d750526112871f049904460a48110894b19cc33e8b28889f0d8455d428d8c9a191c327828c8867298c1c88aaa85fb48bc89992d284530d8c47941ad88c2143c0d68b79035a2ddc0d684610a0608a45938b172dde2c82114c503069e2d6407d8b6a837f0e6c30d86810a9611f41f382530fee1fd43e988190fc610cc21788b710a612942548635089e1644a9488d50d8a1cec11480b8835b06b45d88461035a2eac5848503069e17bc17e834f17a211f40ad93ab007a213c8bd84f50b92202c56941ad837e06b45d4432fac52094a0d6c461035a06fc5838bdf0a0619f432941bf8cfa06b40df8b01065e171c5988b1f156611f41cd91dd2c021fdc3fa88190fc6204489745c78c32452443288610fa620648ac85c70736477457487172baa161c5879223165d171e8a488610e362c643f587f324f22c2c1a8891721662c72197c50308c106fe0d68461069e140c0df8b8109ba1fe20dfc34f17be0cbc0df9218865f21245ad41ad88c206b42818b7916ee0cbc5f18b27179a0d3c07d432f8bde0cbc590915f162d0cbe1a7832f01f62b5433f85c6865f0d3c5668bcb06c219fc0ad832e835b11840d686e117611cbe5f086a115a51b86b5c8bab16d217bc28182fd8e822e1a0d6c46105fa2c1c2819673035a2e12329c6eb10c245645b3825317090bf623082fd0a062c0c309914910c2456457b91dd15f50bf623082fd0a06194c5d3927d1701194e1a785ef0c2621249e08b82865f17bc309913d24be2184322832e85fb1184281834f0ca60d8455d93e50c8a0bf2329c4610a060d3c3298b5b243242a443090af0e3631548fa93ab2cc62ff4342c1d92dd1194e33e815b2541171e1b082d3069e166e624930f230515fe1a785ef227a166c2aec8610e3649da230c9cb007300e4230855d06da53b22bad1e5159515765b680390a4600e4230851b171a2bf45bd8b5d02b611f41f3861509ea1fdc3fd9127118a12b6a298a3c8917152445d4461971a2e44245803906da118493a87b888c317bc01c85230a361182245cb91095a00e453a852309162e32256c51b0071122e2f7846196da2dec3a08b5c87eb196c35d428d851a13d201cc9cb00722e4a1eac16712550efe1bf926080732e3401c83d5077e181c1ab43bf80720f541aa957d077e0d54abe82d902ce54c4acb834106f611841ae913d10ca1ff428c894887ab2db45c683d50f7200e41ea867d07ea184c5bd918717210fd616c81672c0642ec28c8711058e0dec237895a87ab00e493a898506ba) (ReplayFast.packedGroup 6 0x149421485d106b33f148388e531bf23e9482183591e311796152857d0ed91746a789571067516ae00185ab06b60b6424694f12ae220a419d45aba3561e4c2464289851220722bcc0390a4a20ccb7545298cd618ca15cc491092a0ae425582c1217217dc2924045808a010463f8e290a5238aa092c4a52b261ee4407813512e63c846d18f27048a049221ec43d08dd134e2d58305116d07be0008fa503de097a254c3051e310d66a5c894f28fd097e6fc9043212a097c84b433b90ba00e215cc4ab2e01097e0178ab082af179ca5f410182e2370a001c3590e2a0d4c1ac825f00064cfc0779605036a05348be82e48007097c132827104ba000c1358353047a0404178851b0a420de401c815720463f147d28c7b20e20ae4130819f1ca50ae606a828909a5055e36586ff0dfa114c48b41018d96057428d85212b7a00e408a88d70df6040209ec1570dae0c92001c25f04ca000c0c49605031a032e0c982608007097c135826506a608f409e82f105d60cec6b282b9094212d425590231f4a410c7e28c7b1ec2421484a80330776032c070813f000641c4b5981848197421484a83bb1f4a06840d18a7701963c6408188cd28e910767b09085212a12a478c42b9847a0d4c12f826504d609c412e813d05e20cec6b2841d0a4a10a422090231ca631ec2e890712046394c63d88db0571107601c8519083a5bac1e99260883b124415685e4867704f4178825f04d623e209ec25f04d6099411e815d033606640ca87691aca0d4c12f815d027a56f401c852511ae0974138811521f21a4a09ec15d04be097413883530d9a13dc28a88eb0072235c09e82db2aa619a42bc8692827b02ac28c851502c213e427b89092dd610745bf813d06752426043841726b243b40328c588ed312843b448d7a63e2d1442ec2ad2dd5097e46b885d04be2424886972d029a0bec32d95052681245e64396ea90bb235c48481891c0e06340c8819306ee46b403a82f103e62172484c4b91246123246bc94511ae062448b48d7928a097c1ac823d0972242446b49498a3214ea4a2c945097206340c9807505e209824a2c18906b2235c491c2f505e223e611e88f8922f44340a6807482271984089962492130bc447cc19b032a23ce8218fc51e323e9483888ef82660492475c6cd21e5221e49d90708f13196c3c445f5981a301c2c585f4885710ac7b8475f972a417a34bc8ad13fa3532302c697212d0afe7f486051e0d05d637a86f713b500c60728887057e00c43af405780ae2e9c34b8dfb1ec605d476148d78e16123246ac3c7078a336a45ec01f001d1b1602d86c4837306e404f4887917a476a419c43b17651de618588868ed33b047298fa520e23c648118fc510661da414482010ef21d52466c1ab035257f2462cf3d1d3205dc81247d78fae061245dc20304163f1a45bc30b1fb51dee8f29586873b25dc0c2877b0fae0e7219fd3eb067d2156152893a870f215472f8efb060e3f72102cfbf070e0814839489f83c6126a44acec11ec205dc82f47e580aa1f9243bcc81197205bc66a485f9e06390c8168fe50366403a1c3d0731f7e0e1c831428b92da404c7e8828b1c6d0bf64b3894505fa25a20a4c34b0291156e2ad957690bb3c647fa9043204606cc729411d823a05dc0bc8d8890ab397c18283031dc1213601a80331f811ef649d87bc907324ec900482989564a4a410ce1f10be3bda219c4331559114e07984528ab724b4966855b040e2f2415e807f1b4520468148f4102f23752407ced71b2e05c47644805860a1a5ca5e476792760dd68128767200904f6027837512bd04e609c813c8ff314ec25e47f584ba09c42f4476b8d16136c3b547f399ee2e9a38fcddd0e3e3d223f2c22b087209da3ebc67315891ef68088e45205e3c140d98fe68f733d3c3d8cf8902e237923d5cf5b0f5337d40b88fa08f271824303955e879b03b41e6413d827a30ac09b8e5688734aec88a82a4879b10e41e647819e9a05e46f1477b95ee2d943508ab687ff0ffcabd429d8a9e0a723bac0430082383a1ffc5a507fd1cfe8138efd200e1cfc71f477182b6598c2288a4c8ecf38f477d81b31fb912f67a38ea502ea376a0dcc1b909791d9649d83648e7f06cc7ef473389b611fc3458d7302c61ec229dcc250a751cbe02380411c710f361e684768e3f05d475346e19d423d0c0ba8dd6812f025c7a546c5882a127a04bc0971d55110e22195168cf3017cb8e466da32e2e7a01dc4510a5e20043ff91590075164e2c995168ca744c42dd89988c971f5cb134635a35e5a9a0bdcebd1f4205ec6fa46338b1e4e3c8a287c08c6311443f8456386c6158c8b9461b8b0e1f022e3cb6907362e922dfd6ed170110ce2198a6a85c3185c17045b3952a2be22cad17115710e0643288610702219a2c8c1ab2465145e426920f2309130623e890889530eec2d9444d96b611345a444a59eea3cdc0b88dca89173a747be817b1ba910ae78e817302fe3672147c4a908c2143c14743d786a21d02147c42b176210ac5bb828f08560f5a23ac66b271d10ae14780b10856122c058439d88ea21d2147c461073a1184b5084610162140c5ad87e7051e4ba451d428f88c2140c147448b96d22de48ee916310b249e45ce898525d22922215c48b094a28dc5ac8351085512961f380fb0c3e0d449238a38891749d4acb835d06d2)) (q (ReplayFast.packedGroup 6 0x7d66858cf9050e318a0cec05d06fe15346738a06823f17842e7827500ba0dfc2a68d2d1a16358467196fb0485046e30c940c80df153c2a8814709b6573c002805d006a33346a58051008e0edc6b186b30d5e34746b0820b027e463202bc5e10b9e09dc02e837f0a9a01ba003ccf51241001600281a100b65aa402d8007000a051c02b96fd00be03a409081891279015e0a381a1000a195c02b86b92e1247fa02bc005028e06849f784db0a9e1544ae785530d6a500cb828260800f00140a381a1267d00160a381a100ba0dfc32b85df0cc6199432e85cf0aa6015c1ec805b000a001c212811b0d661abc29e82f7182a549c03884d4823700143af8007800a016c1748e511126016c002814700ae0ba469180f3263e1004a1f800d183608f4728804d00ba19942a785512b9e047c35986af000e0bdc39684cf2a3622b4450878718ba33cc08d8d04823f051c02d80570342153c2a895cf01e60014174931f080250fc0068e51009a00fc02e819d1142047c2678cd3007206a434b419d80b600141748e51009a175c2f0854f2416231c48c88b503be33e2002c14700b6054426d8121025a01742a78551028e136cae7805b00ae00146a583b705ea0bc41bf85df0b9e109401a800d285e001c0ce86af0a7a358423381f504b71c84395838483eb01741bf96fa833b016c002854f0342017402b837f0bbe173c21286570a9a18444b8400580b6051c0a8805707b2136c079854f0aa2573c34a8d630d661abc396819d28a6523c05a91f1080207dc17a8d61280200340038004833b051c6b1805707b2068412d8710800b01744fe80050e5d015e0a384db0a9e15440a395cf00b601741bf825f1a7e068434a85df0bc219942e781f50d6600e4137842100ae0cfc17b8263032a348c0cd942f03d20e943cd90dd1776067400792ea833b23fc0ce405780ba0dfc0a386b300b6097c69f8695006a0bd424780571a46066c006942f000e1e6c8b387231a961e64456831f1a2d09be02d82b904de0ba65068ccc857301741bf8107057109be12f814700b60ba40d082f503ea1acc02e837f1a7e1a5401a854d04de003c6858d611a3a5bec6668d551b52039409f89130b4109be331871128a609bc4de843e85d301741bf86570bc620d20fac54f0aa2051cae7805b04be068432b85530d720bcc0fa80392802500c8f392f505d10bf60078b9e85d3003402e80350a9e2e7c64e8d4f1ab2334c099837309110ae64858cee84c34bd45cf425f828e1abc6b141ef8a4e142405841a18cba138c11641758c5e293a0a2c06500be11e2092ca5d14c104660018212821f183466740b7aa6206f2053d67f209501be6738d11147d000e001854d0a9e16b45cc8d6080af0654247401780ca018c9864007800e330409a8c84800f04cc09f8c8a8007000c00b800700060624703818d0326015c290955725221c4c1304057800e064c0c8818d1c0e516c33c81890006555c948805705d60bd4b54814d036a5234037852304c21c5437b86f50dbe0424a968669083e15a42418b41075657dc74f81f3011714ec47b406f800e064c70380032aae4a4438982e880af001c00181930312043c02b80ef25c25314938808b014a181c08c86f723c9015e003945b0a46079c70392910006555c9a58193032206340c480570e2a1bdc037936f0556029c9d2855b03ae02da02bd1ad0b6a015a087c0070006064c0c48713021e03bc970927123ca0292087c0070e26062403a406f8a76264a02bc05700dd029e9948a0903d901be7ae8f1520de40fc4b9902080af015c37040078006001c00bc6c92371001e00381450df21bd40018017291e029c21182f105d60bd4334819f0a46049416380eb2302032465d4017802e001c23f806f05b20d54483870e80df005c003800306b61b7c037871308fe1bdc48395e9292e0b6c16e82eb0b3e0e24af790de80df001c00b847f014e108c17589070e25005e053800700de0b641aa964d0e1e1bd400b927e80df001c001835b0dbe029c0a286f70dea57fc0878175292e01bc86f4175800e051405395ff2802108a0a2c713000d037e5af919f2ac9029e0538355000e1b7c0ba8712814f1c54003c003000e523c06f4007814e001c0d081ef028a12fc25b866905d645f20f7c1ef000d01be037812c83df029ca00815c800f037c0f7851f000e029c00191e508fe0d6c93f84af0976128492683d32dd610720f7c007014e069400181ef01be001c0538003217647941ad82d902ba0ae42bc41ef86da47941ad4007814e000c0f7851f02ba0bc417584b9016620d405a9533004601c49f481f10a76001a0f7c00301be02d4a99833a838754dc3a5936481bf12e4053c15901be148428f8515014e0d541ce40a781be16ac175819b0a2a147c2908195033212d4255800306b6058c53b810705ea0bac17881ef06b60cf41a493e727d24934856867106fe0e340e196eb2ae2029a0e1d0ad171e070c1e585f4814f16b42bb80a704bd070e8568b8f05fa17d45da86eb0386219440b81dd1032302c4228c0483df557c2fb40df86b2066c0cc85ab032a0bd41788003235a17442fb80df215a16b40f745f7a0e237e48218f1911e60c1404d8ab486b316ac0ca82f505e2000c2fb91e52abe06640cd83590a4a11bc4a4908e86b310a41ac45f78332066c2d5819505ea0bc4001835b02ce) (q (ReplayFast.packedGroup 6 0x7bc33c818d0322025c069d72d221a4d0407a814d0c5e0bfc17c81d90cc2254c0dd40978cf2381ca2d92a32cf2022c0a9948d04e60bcc3b2408b858a020e16d95c480ff064c0c492a303de164c703818d03224b84aab808b022e025c041827b048a14ec214807f1ff239a47188f311dd604d4069407f8eea3bfc017833d1e76385c1038305026a01fc15e845529050cf64b98810848b409c7a3900712e63bf204bc19303220624951802503de381caab8117012e06f208bc19303124b842bd904a812f1b9c02a893a8117064c0c492a303de381caab92e1004a164c0c681910116025c122893b0a76015482a81bd08a624ac35986b10d4e045c2924245a5460914173833d0796149449581bd0e22413219ec6c9037a3492122c53b128d045e364847f07960dcc26182e72272227a04bc193031a022c0c492a303de381caab92e1004a164c33c81910852025c38886a70d92045c49d857b06ca09141738388822f1b24152876d145607ac03483a7005a25442428109022d09168238dd91e8a38f480288fb2645025e9518245209a34d404b893b05e60b9c3b68a2b2b5601a42f283a7067a00b2122c1bd08a6015449d8de702f23d42045c19303124a8c0f795fa804b064c0c492a303de06340c8851b0a42148c01c80251c0e555c97085932546022c12282f3080606f438f42459c0e555c970859325460914201cc69252109160de90551e9240246ee8fb9124a09143b8408ba546100c373805508b2022a201c1bd0a764152012c6791c0e516c20184d501de4cfc057948d26a60094044814d27420be41ca854689ab100c2c986791c0e3bcc1398eed29d6073c95d82cb03da022c3658153064a1a1c1b944038d96516c9f7972d221a4d040a6862d05fe0be40ec84030cce1346a53849a8887134426a81791e663b1c70c81b31e590b160f6876681833a440bb8f328107381c9708dd91b2235bc6cf8dcf020625cc04188e91b8a1d4c88680f5058a1cf40a6827f1af2030406c8429088612f226acdc71b2635c40d98dbe89a337440bc8f3c88b34ca422c4231901202c205dc231017509864eb82611391113e2278afa899f1a2c24381e8897f17c42ff8a4289770acc532445386921b8a198c6810661092e1258b56800b00142294113800a044a25bc0050fe904460028110837700140dd44b5800a1a8a258c005176512be00293f2895700142ce4291800a0a42253c005190d123e00288a489130014ac64479800a22aa233c0052b71117e0028f10888300144ed443f800a3392210c0052c49107600287dc882b001420a4413800a1102201c0052ca50f4e002890680b3001402c43cb800a22721dbc0052a1905ae002816a87430014ae5439d800a4e021c6c0052a450e26002952c87070014a4b4115800a04521b9c00529550d6600293e6867b00149ec433b800a4dea18dc00525710ba600284128573001441f4109800a0422143c005096909e600285e884ef0014334426f8bde5a2a131c34f160909864e896ef1389097e509899c84872614521423f869e2bea116c3730741086e0ad823e841b4a9c0ec86b105fd082e4298a9883ff274c4da86a1133907ee2938509051d07d600282e7176d07a6002927e82bf02d4ac3807102bd076e1049232839b49e44e641a18fca23fa0cec34f1605037606e8a3882bf52cc05980b5054a008c0624013ab2e004a0a3c9a30dd504a655a8a6d187e2d3a08fc15f0e65033e1a5821a80df1884067405d8c42158a02dc1fb0ef1003609a800c80af14c44394051826e04a201fc743118100d62cc869a802f17f4376400d83fa0c6a002c14700de06746b08d63000a5a6402b80050a9a154ca298e07267e076c0d04005999a0144002806f0cba08b45bf84a1000a005c027872d00960034026803f00ba00d464b8cf91a96358409981ff06e615b4497871880a3051c037800500ba00d41bf8ccd00a2016c0a8819d1ac20f0c08f890b0f1e0f64b8080f31ca2128403d8cb103ee12c464b80430266489c469411f828e016c0a8819d1ac23334037811f07b207d40e681e883eb14f46b141e9823e051c0ce8d6100de06840f480710d3107a602d854d0b9e154c2a881db02420bd44a041cd80a201741bf80f3168a4af4a59953300f632c42148c63047a07dc0ea92ff2df6073467141a180ba0dfcb7d820a823f051c02d8d55033a3584666806f000a01742a6854f034250646a581e90896100c62182b92966047c61989e313ce162c4f041e980ba0dcc6aa8d6107860144002854d0a9e129c1c1872b0f5a1f64398845f085a318c0cc94b31962083462141a19ac2001429f419d800a508208fc00500062832037c1470a66358a02bc715000b051c037950f00ba0dfc48580570092051c0f4800509c6223444288830896355202bc06f028e543c0a3805700de195c0ce81f5028e138c02b806f03421abc02e837f0bc2173c2a9933f1c0e09e4a93811e8343051c2718057033a01bc0aa86570d725c240da419d834206720fad699114e1ae20cec06f2e5a1ad435997050b9e01bc00285e10a9a154c99f8e0704f2076c0ce405780de13440a3825f00ae01bc32b86b90a824cfc61d854f09b600142eb85df0cc61784b7e93ef1c0e03a4a72942303d20aa40fa898e80af097c0a386b305de01bc0d0933f27de015a105c5e10a9a173c13b9713147d) (ReplayFast.packedGroup 6 0x8be003822e842f001c208400b800e002a0f2c0070d3d05d6003956482d7001c5f64157800e0df20a2c0071075028e003896080f7001c2354065800e2542031c00729190186003827c80bf001c4a1404f800e2502026c007127d012e00384868093001c49b402d800e0b2a00ec0070059006e003807a802b506c27983e5168d001e0ba8007002a006c0a2801d03ca0c4a003c049002a001c1b84049802a066c1b7801b10fe028c0a2801d009e012425c944d042e127200ac007003621fc051814500720074030805f009e018c03285312c7e005428d96eb09d641c449d84c10a7a4212003c7e700c6017c02582c90036001c811404b85b20514051804d02d60b3a00dc14501460134025815705b205d400d82cf9056580c2924175828a19e200dc87f02ae1f9c031805f0592006c86f804b028a05d40cd8711000e0d54215417582ae0b6402581450146007402780492c7e059c292871106aa0cfc2ee85e7088d055e025805f00c60e441678157000e0dc449d901082af012c0a2839100be018c16780a3003a013c026804902ea0a94292819b0902055cb2284fa8723012c0a294530e21012e0a2806100be06d437a86f910fe146c05181450072018402f801b0092012c03180652bfe00540b581e924ea437c1648007003a21fc0488491203d051643f814503f619d40f741458a4e028c03f887e8147142444985210e2621fc00186e5014605142908390828b21fc05187db11cd028e43f86790ebe018402f806300ca1f9c8f8401d803a028c02f80650a3e11da00ec0a30a6e007402f80650a0a479423940a3803a028c43f806100be01940a28477098606d4298c06100be0124025806300ca069428c80148987028ca76801c828b149ca7680b0803b051443f806100be018c03284770986148c00e897b11e225e41a78519002a2574298815b10d616e48c3401d80be019423b84c30a4600744bf861311ea21fc28f851912aa21244b1401d8986239c43f834f0986017c03284770bde007400d85310a3205b2298c05f00ca11dc051844910fe58fc28f81a70f0600e2261c05f00ca11dc291805f0146013402480630e2249d416782a5204625b467a88be8147066c05185390cf2028e26180a3028b07ec43f40a380c221fc261854700be018c0328477028a028c25c8d6523e20e7429183708987151c1ae887f00be01940f78477028a148c28c860728a61b9c1a485311266130c473454786da0da43f384491266248446388a319ea19fc2f984de8a7f10ec002453d9232240c1cd88fc8a6321fc46188df035e23421c8c39112fd137e309858089ab04cc0a08f1489a33ba47f584a31fe50e4646e88f5072225f2261c8a32cae2482216d0cf0dd505ae1b5816a8627148c47e41e59242130c216890d08a2013c84080491ca6017c031852106de003c16690231172422a0b5c1e5062605aa261c0491ca6013c02593a31e1910b60248e53009e01347f5842d1fe113063448cf0897b1ac49d944ad8f8221ec38b44ab8c2a5a32236c6830ae5116634387030d75115634387030d6d110e1638c1f2045098e4e98263175910e693c834f15fd100e2df83f91c750c264e189d3138e0c244e443f999ee03741598d010b7d0f4e557834f13390f3e4a8827686e70d3ca3c9396869b08941a6885b06590d963f98298867b041c2104319879e4d3c35b43158fee21943da84ee80d30e0c03442c5917a274215ec00303fd0a66163902284f71fdc43290b684b3136c007424587ca1302118d2152045081e1e2937283b30bac13b41bb822a56f20dcd4b30636523a0d7c15b10821bbc324865122c654fc2e485c12c6905de1b0867f0dde458ca9f85c90b821e9419a415582b6506a0a9c363184104be26d95c2825318b4380411d89be003a08bc20f08b1034e23f83d28183148423040978a3e142404b80c10a1214545bd40c1ac8251bc4e5815b2cb61bc443090af17221f2425640978a1214845c9408ba1b24b1451f407f84620a3a01fc1872b2d00de9158bd3270d00c609a932d063100960c98189031a4a8c0f78e070b26009401884610a3e00dc9709557007e14ec9519049200e12f412282f3122a1e2a01fd2a30a7601fa01bc19303124a8c0f7803108c2147c0128593031a064401f853b006e5cb4886814d05fe53ec03fc1af0f0100de33c8e0728b64a8c03f80ef291a4d4c0a682ff006e10e449d8117150501fe776878125762142018c0250326062495181ef0b2619e4703945b031a064403f803f011614ec04b803102a652341398eed07f207640e782f3062a0962018d679254600c4a468273265224ec2214031acf208f4951812f029a055417f82f90cc2254c994893b1b56217c06088c508860f141038bc70062189c31b845702522d5a04bc67901a5022e2c9945b01164fbcb96910d26820534a4f82ff05f20764a7d86610cb6199c04b829909a212aa04bc781055e38943148abf23262b0435e846d0239022e33c8e0728b64a8c045809701de52340a6803703722a0c42a811782ee3d3204bd2a304e61e040e7809f10a9022e33c8e0728b64a8c0a9948d1dda1e0495d893a807f00940c98189254607bc2c986791c0e516c0c68191012e045c01f8153291a09cc17987f8807f022c115803f00aa094c93781f0822f164cb96910d029a0bfca7d87f8812f00940c981892546))))) (q (q (q (ReplayFast.packedGroup 6 0xbc4ac94051850601ac0c8825b134e1e2402c86a50a66000a017c25b020201ac0c8959302f209ec08187b111d21d3409a8043040e1614076802f041e0a5c166402f80d6064412d827b0086564c09a81030f6223a43a791cd02f202040b8874d040e161417a8281005e0c14252873728c60144200818f1f2d05e610182f50501049e08181350942049c3ab87df05c20a1c18283c120c901ae109818b00d604040bc8117852e045a035c25b04260534074810105064d4c10882e7126a062c293854106820ed413780b104ea040c17984a100d61a5497c4179902209bc12a8179191e412a180c3011fcd04060c88100860320847828307205d040612d821302020bc4ac9830106061ec2180c25b04260bd414082f12b26080c170819f04f50b8608194bb0d2a000c0f7880903f50a0e0c884b8820304047b542819eca05c46dc427b9b2e05c476b4031860a00c213acdf502f2416a137cd9702f23bfa12dc191084509566cb8dcb1b4637944b98dd481b303646bc414584aa2b0a07cc2cb028a03e41ce8726848f0f6c234801a8437180c1c993f524460fb4212918f01e60f6c8f885b509d2048c24f41e58a2a11820eac3c304ad070604c80a6823f54c445e93a4819f066c40e408b823a056c25f83e5019e0d2c50d808b183e55341b1864d0c82191c32795ac81170474067834b1486286c19381bd06921004276811f01161c0c382837b0a420fe2067c11d0382086c0ea86170c26033c30a8a81106e03720eac11d0382086c53d86210c46307c2918b6283830f940ad828d097e290c1708a1a823f089c30b83e502b61b1cb0b87a1103e287a08ec8cb13a103860f2822b0c1607e413a80ab03aa006a050d6a5111e587a023c06f13aa011c4e980a10fda48bc4e240a1823a275a023c11d13ae01bc4ea89c5008e4584029c5031391011e08e89c50c2a02841168047098a136c0298461085a18fc92a40538d820f8c30a85f1140627c4260805324aa14ac2af8a11072e190440185870d12497440687d30ffa047a023c22d023a01bc4e280a1008e280c1f185f100a603844f8868b08fe07a40e088572d721b6a0e0c47f0be21f1c1c8405387c618542f8842f095a1f3c3e685870f8a1c6c41688a9081621bc36d863d06fe282c1238053131503861cb839b1422038442b886f22d2282a070c6890c2a17c43fe86390b0e0702023c22d138a028407084a108c217c433e84df243221943fe826f04120f8c30a87d30862035c2178399008e1f1c20488610e3610b443788a90996096a070c9c7045a11fc28a89c522c20f8c2f8888b111227cc1c880e10f8e427c42b8542845b01bc08e840108de27141f180a11432272c3618d530506219418a962713f214544f7411d823a08b412c89c5014217c414087070b0e570441791590f8a09ea140c51b01422714200846f0a421b046a980c105061fdc4d6427b87c614044e49507104613ba116c22d113622640378a17138a0f8c30a80a10be20a044c6852113da09ec3e787d30f9a45643e2871b100620b48e386390c7a27dc2808b8f0a5614bc36d840b11c6132c263824703b509ee31683e30c2a10bc1cd8a0f0d1a09ea140c2810a4227b2140c6c107c618542f88301141e0d141cd842f0fa21f34898882d225e0a0431e43018d1a189413dc38b0fee471c28d89f6845b01bc4ea89c507c6185405085f10cd609ec24e929d24aa14a442b84cd0f8e1f4c3fe9501085e440c11687bb070909ee05089c513960f8c30a85f10a02141c94e8857109e1f4c3fe917b085e18e41cb85870b1e57dc4f591c713e904764ea806f80de271413d811d0802143c4e58521061109ee4e2806f0a3604764e989d7245e21943fe88d9139a18041ab81fe80df271430a80a1080204748d586e72dca1c0c23789cb13ae1b0c18093dd072e01bc4e4827b1aa60a0a180c7d308b101be2f8806f0b0e517c416909f08a901be1a483e30be214544e3867d2db6137c037832f139d01be465898d060201bc4da428387c618542f887c70fa61ff4406840b24120a0c255411fa1b6263208ec6091302271430089cd0a9204744eb837d09ea08944da86c90a6214941e584db1012047c61b45318c1226044e28601139a152408e89d709ea08944da85d302ce52fa27ac8b108b3219422ad17113390df608e86010c1226044e286150e1214244e685490a06275c4e386e5139211f41be964906aa101649c89b486fb27241f1886510c258cc8ac89b509ea0564404411d8c0210043818c690a620474202845508b215141ed837c8a6310042378531139514de1639557041e5152298c70318d2101445e96ea828f0d54abe413b8c26051a070c13b08ae17c430987ff105a14ac297863d0c720f240a080e104124b1a282c711088513ee29189d6899f1fdc432914d09e1104620883148987115c26f411b88a2046a260c44b108e4334295449d8cd6132492a44878aba589a239c25d26dd02a612e82e8809f02a4027446b9a8612aa02fc36b00bd10461f2845718a1101638186e487ff16fc14c43c58e062bb21d6c3c5079241fa0fac1f507590cb6169832c879f012418d439188ae551420241f588fe48140fa889686fb0bc460c433f82824b1a003c007079d02ee00380ba8627001c267424d800e093206fc00701bd0b3e00383fe8597001c2a542c9800e16a213ec0071295) (ReplayFast.packedGroup 6 0xe4c301917f084a0f6c9ac40b79302272428180b68277162439c40b79392146c01b90bb02b227440cf9531016e417c385938d0276282c4dd8117135104ee2f986cd02760f2c0d889a30c26070c0c789b0827717cc168813b14322704337840e82770b440e1899b044a0ccc893851510d204ea0e1c6130cfe595c0c789be816f4e3405b403789021b343ac8603006d067e4e889c9271a067c4e441b987960bac44b41b19432282c4d989c10cde0b4c207419f8692146c09989d6831f17e41cf4057869254c402b418b86fe0fb4315918f096210920c0c4490de505e61b082d30cfe166a0b8c67d08fa49a442786db0b7216ec923415fa4da086a0a8d22f2286440a0a4c3f1059213a491541378d0e1ada08ec2c7046101be14882c680cf01bc03386e506aa07ba037d1e513862744372806f28a60d241aa8981136a089408e89d70c26547c4ce411d8a16019e03391ab0dca0d548f294530d92047409b815f02e207d41b885d50b9a064c0cd81a30292057425c96eb05d605442488835016a02cc2739333055201c4743417182be04dc08e806723ca1b94364868718d2148c0cd846f02ba129cb75415f88c2047436481f4829354cc0cd84b8826f0474a2980ed078a274437283550692514c4eb898102672674b2b89b4823b1b941aa82bd0dca000c033945306de03b6163811d2045019e372834906aa4794a29813302e204dc15885af234620d4886908f097212340ac80ed18d61254b758b8d157a019c0a4811714a9019e033851f08c103b6a2981370b5e05c488686e523ca20d425c815902660d241aa80ed0aea2ef45e08117162103b60768170826f04cc3728355110e46ac2ea85cd23ca514c0af82ab02e204dc0cc84b882e305e4a2991e50dca0d548d585cd0baa04cc4e5813702e207fc90f86c9058e468c41a956f20e2267c1948c6b2792125413b86ad05f505e6a2991e50dca0d548d581330da2408c08e9071133e2744487822c82e35bac8d1843d0556221a09fcb0309ba2eaa076d4530dca47948d58527026604fc1aa80ed02e25baa076c6c928a61b948f291ab0ba6149c099813f01da0d540bc90711276057c25c848d211e066417580590a76139c28c95210536528a0bcc6e523ca46ac293813328a60d540b8d1a308de243c443413f8a4e04dea2991ab23ca04cc37283551c0e555c2c99071211e24ec487853a826746ac2ea85cd0dca4794a2991ad0e02148c060868708de000c16296eb0a6e381c0c8837703e61eba098c6c71121049e06e8b72822f0d8430e405780ae2622034c3b700d1043e2e2828c820312440f440e787760eb2072c50f0181037e30380de81c703cc51240e1894e1cd2051d1bf0d89027625b8bc68137139c274801a810b4814a004081a0e212a4821407f89a60afa03dc821060101ae6f381811d61016e82186052129015e02b834f0696295a02bca3106a22cfa028c39322fe180c9fa807a805f067c0d1802f291e49d402b82651a0606440f780030d2a014428f852109b6511c13f805b1e9e34ec78289dd1f7a404404d906d05e20bac1008127205d016e017944700ae000c26d868b291e068ca29826504ba021407394b300b601fc03582e3042e020414382a305d210541ef86b102b901fe178806b8e22481202dc02f291e015c132869105e201aa028c1a3005e523c93a81ef0322014436586cd1a762c4c49d4051834600bca47805700fe49d40f780030d2a0644132825d047a52cc3058413288e09fc04d805b1d923b5c777816f035606a47308ca500a1016e017948f00ae0974a59860b0826511c13f81a301ce01fc93a81ef000606441328d0300b60bc410b9579080e02741008f271eca05bc742409d876a010ca47823d296602740998590813b0ed4021823d1cfa04c404e8f9b01ca0aec43886b11f4902762008417079a0f647c88f9703863e8202dc02f291e015c12e94b30c16104ca2381a300fe49d40f780030d2a06441328d0318f6016c79b8c8d1ffd016e017948f00ae09946818c7b04fe097411e805b026a25cc65281ab1e41016e021827f291e08f4a598f7d1f6a04cc0d5803300b648cc7eb83b505460cec174841521fe0ee481b409b805e523c02b8265034608f47c48f0513ba404409981ab05e232948174081aaa60a9c02585d904ed01ae659806b1a1901e6032835880d732644b98d1e80af015c017948f03460d0c0c8819f1e423e247c18ed7065601e403582a31ed60c2c557406ba91e52cc305834300f202040c8869b021e04841e74057805e523c0d183432966182c04281a70c1a1a6c02b81ef00f20334035862d03720fbc04081210039020693782972aa501ae017948f03460d0c02b8079034e1a6ca59806b0a4a002c24890b880d7523ca5980e7024611fc03580e080f3387449d406b80f2136405140579e9e05cc825405185e23bda017c1a3005e0644790825b04260bc47a0813f05ea3c9c1018da301b63d3c03583170f2e1e543b081b1033e3b24028933511de131c04d8f5b156a125402b841e80d70c140cf8ec880a30c4409a812b0eaa1e6487a831704a23cdc02881171e5d014610182f51e4d00be0d1819f00d6040412d819104f6040c3d880510f5204dc04082f12b2600bc18288e91b5e1d543a687990eba201418e809d0d2a03b40d8873701c60a5c165858481db149c001408182f2)) (q (ReplayFast.packedGroup 6 0x289c51d818102ee29220c0d453002628ec52187030a46291451b86310a4228e208cc1810e06047c05881188303047ca29801303022bec5c38b81035a0946b2b8aba8303047c0c0834b04a106060588713022e047c21186c916122c0c30985f305662994557917110ca0e043fe8af50c0e01dc34481090302161c31c945f08920f4457b41818c5255ec0f5804904f20a8411b829f03fe2baa03bc11f16122c0c557917107022bd4580818100ee046c28f8af683032c04058811f16122c0c557917107022bd443287fd00262be4a00935725622c4c57b83e106ba4c24317818100ef161c91180768303184c0c0863884a3047c1288bab027e06ba128c251023e056c13d8ae1152909ee08f815b044a2de40aa82ed0ff5094608f815b044a0944564880b0f46458c43a81c484a3047c0ad810f0c2606bc267851f2a760f9c19b4117823e514c00980b1018228f457e8b8d16f62e4c1a5815b022e2af2123c11f03a2023c17a86dc848b02c445e8bce8483023c08f40b5a8a61b2405a90df0c0e0e0a107d4530ef5080600986c9067905de0bb8a1e823f047ca298980823f080408f89c70a42275a100c9d10dd2047c05886c9138e08044e180670e2606e4a984201848a08044ce917110ca1f1c33f86130be61b0c1f2825108ae130cacc89cd0482585a0c5c2c704f5051e05882ba8267116c2cb8638823f062c08f89d70026272409989c307ca491c310898d028e083a0c5c11f026654c41aa820e823f019c05889cb0942514c00986c90e0627444e983090cee1324303811f139a56dc421818b13890796a29956a8267004c4e481e5048e274409980471386471c8b186ef09f5091ea298981044a088c4da8c5b131a0d54918413381622744a29898113962674a98834906aa26d4099832d13ae1e7c3f791e5023e1c0c4e6874913a50796a2981e504021bbc8b191c71302270c303953106ae0d244da965d1339080600989c883cb275c37c8066830b004c55d4165873a14920b0c6c90ed50516acb81630625025e04b8afc80f300ac011807880ef36b45814057816214ea009c51500ae004c4e34057830a015c009851500ee2d1c303953128a60d5c1a485b3147101de009851500ee514c51c40778a32004c28a8b59030a079402b91910f86427c2ca4057802614545b94013802627440c28077028a514c100801300ae187c5218b032c762b0a0a2d45300ee004c0f28185243221943e38a4323222d4203bc0130a322d8a009c2bf002654c41f88145030a079433e918510ca1ff4250851901621b241aa8af728a6289c2f984ab28be0acc2c38a65090242ec0cf816502c201dc6d64013828a14640098af704030d541ea401383ca05140c2867d230a219c38e88650f8e1464023801311520804b2c401395ea0a041aa81470026565c1638cfb004a10aa0a2c18503ca19f48c28861215e21943e38519028a091c023963d059a464455a42cd830a19f48c28861215e091c28c8145008e58f455b42478a320b3c0a28519016214ec023818503ca19f48c288670e3a218485788650f8e514c1238a35143e0d242f896690f6d051616681450a320b3ea298a36859b0514a988349030a1464b2e8ab6828b0afca98834907e206140f2867d230a218485788650ffa146405886c908a2120485d819f02b2045c16682250be60cccb4582d1028a09dc3448ac0859b54c41a481852176056408b9453143d0afe0c286e9057d0b2e0588002830b02c40c280c10595079605881e4859702c45c98185830a146c4eb424b85c60fd20c2c51901621b2412586070a2a54c41ab94530692146c5b48b79161229241128481217600dc165815902ca05845ce8ac90bf22eac405818508a21e8440c87fd2baa12ac31c8ba5183e161c03bc6890c52577c03b81d91979092e28d851901622da45ab844b0902514c125961108de37ba165c4ed000602da164c5c716f100169858004858b12bc17c42bf81620af6389806685771c4c81142a981621b9c303846e854f2bdc537835f156d0a8e2278b86827719ec09d422f88a208ba14bc70300cd0a4621b8f7c848b02c44e5422f87ce0cc2114d5a3206502c6058806683ff59549e881eb12ad061630a861316d102c62878709030a02c428481ff16e610341aa953116a255f411782290ec62e020ffc50901621c2428787d7030a514c1aa880929da0b6420695310ad605641ae913d03fe28bc5a98b75048a08bc5c141ff82b22dbc5a68245045e2df2058c5090e12143c29380b103fd0a3636483ca850f1e143864283837a4b72140c16715e900f636c86db0c8619142de803d066509ee093902284230b6caa981cf05ee0844aaa42758c5a44d2137c02f1c45097ea6292e100464a5c1c141cb8d12160a004c04100661c8c392876f0e7600240e5425b85c609da03bc5a500ee01cc314832f059e0e8c0f5801c84ab16fc60f8827024d09461f286130821091e240892b0a3258440c4846f074908ee7a3955f1bb508e61a588248463067c123917e80d318bc034422d8f0a46b210dca812d4629ea0abc5e7047608e40ab421781de1222107c40513ad081e12f89d6840717bc1f386150f82114425591dd086210bc295852f0412035c1de833e840313141df41ef846e10fc1c682aa80c3086403041c38d124372023c0471385038e20c80e28363010c6bd419fa446) (q (ReplayFast.packedGroup 6 0x11240d3852f0ffe1c7484f86ef230a04fa014c0b10012516c0f3852308c211240d38b0900262e1c08f94530a5e200411c8a48801300cc14b8033002600248cf94530d92019c0148035291e5464a7881bb00e21a2435281f100ee01ba01ac029006a019c019811f002600248cf80b10d9239fc2c686df0082015c29281750d160452020c11f0012004c0338035233e0a6c01980291cfe01f436f8041032a066c9008269033234e4440827f0d9210a4317851f017e1084022873b01fa122c3a888e88053514c0049571005201f601a811f0012066c41c402980ce047c01a9453001255c473f86df002602c40cc80290122343cab3862f02263452014c009032a047ca2980092ae200d444082b10e6e019c73f86df0082004c8cf80b104d200a49a181f1056201de0cd82a4805301dc13f8067023e00d4a2980092ae239fc36f803300260a6c36484290c5e119405f842108ce528c39d80fd0d4a00a43a8948702f501de033811f006a514c00495711cfe1b7c0208033002602c4364846f23460334317809111021084089810d083a09a424582fb036643744ba403580ce047c009800902b2514c058810706f205b4049808d006a08042f586070dbe01dc22491a3039201f40cd82aa80fb514c0098cfb0b7e0f9427987f70f8e566404596e280ef002401a820100ce1b7c08f801306f2066c03b893b014d01de004811f0026041c0b68077011a00d404a819b04fe0de403382010dbe0e9401980b10a3e002c3578f0b078e181c300844703c61a94364845f120a1acc26281951a7210a408b869502b236a40d8807d03820a8c00a917b0ffe14b40d4817f07fa390203ecdd504ae36ba03bc067001200d410086df0c0e004c1bc811f0552015c1d24035802600cc05886c90b9a1b9c17580350796149201ac06700661734373827b0c5e147c01a806f822e002449d80ce808b18bc190940314560abc0f285e7075e309a020c0330012004c3648689053900d600980b108761492019c11f0162000c08f800928a602c401980450a4601046878035074a041c06f80568083047c0048033039254c403380130012011429180b101820564364807700822e9c290806f016211bca29811f002614ec2df8cfb024e08ec3f8824880ef011429080b100260024a2980450182019c364840300df18b4037816d0dea0452037c36f1861011605896068067004c14d945306f2021ca7892f702d500260048033023e514c10986e70c0e561a019c6c9006601140dc80b108c1011605880c1057900ce058811f000600cca2980b100120b1c08f80130d92011403384230dbe4ff4078881300d255b40978524808b00cc004811f0e06083c0e8403380660a5c1404033801202c408f800305d60a3417882f50d92019c36f827b006612d4a0082f52272019c36f82f128a602c4163827f03ca047c00986c90a4a2c4c0d1842900d201bc14a80ad086a0fb4a5380452b2624143d58d3917422bc4a7787288067514c058828d03ca0b1c00986c90cb2042c9c88389090615a48c985252b5601a400e4009823e514c00980b10d9200248118033028e01dc252957905e209ec03e901f01e612c421d8525185a570a03ec00900ee00cc0a380b10d9206e42304077823e00247ba8f3702e64022019c009204600cc08f8077085601f404cc521001d01f605880c128a61b2437b84b1203d01de05880bd023d010608f945316060d2c52140338012047c00989971e6d0026004811f28a6004c0588b03132e290c1a580671e9200cc0018703027d00ce033811f00262e040d78f4f0df22eaa004c0090082004c03b80d900ce047ca298077291e02c4004804101321c0c08b86c902b6289c58485f3006612c4a9980f30c5e18a49ac8c2d15ee2c041c78c17023500ce08f8009022e514c03b948f008202640ad8a27056e0ad447288e104fe00cc34a8067023e05cc0b781a900fa1cec4678e051c8209ec5d0407d823e1e54392831f08b640dc20d82f120a9010608f9453002616fc0ad80118976289a004c11f28a601dca4780b1021e019c08b8e1b1e42035c0d480090142286c53288af056a0d2c7a480110232000a008c5f328a6523c70d804101621b2422484b101e6504430790df1ea6004403e87a101721ff439d94d50c71002608f8f210352514ca478e1b01ae019c05886c904fe026408c84b12a6603cca08862f08ee3d4c6169343076a038c7af8f270412155c00441198b623d5c357884a8143045ca2982b3144e06040508a48821f01dca2980130b7e036657d811f28a6004c0d68a3b291e019c04c870304a10266033811f0162026438940bd8e06000a04cc36f00aa000c373403380ce047c13788711f36036435786b108b60a4439d951d1f410046020811f0696056c087822501320ccc32882d705aa1a741f583e707d202f4278873b0fee00443be8033049d01de03b8119023e514c0098177132e091c52141778482047c0e882f128a602c414f815b048e05dc5248245000505dea298177023d0a7e120811f03a20d24a29801314760a7c128c251170d023ea298a492d562b22045d453002616fc0458cfa80ef046408f808f0162514c513811900262c0c1598a65023e07442f98afb15fa1b24178829f000601dc34484a70d750a7e178824505030b2c08f427b8d921a942534119823e514c00981170232) (ReplayFast.packedGroup 6 0x1744e986d302921a144e8856115b1014e02980e7816e26344da809701ba275c33e87cb10c21c6c8ac91c7138642cc0e640b781ba275c04b89b5016e272423e89d12c4e145c43189c301ce42cc4e685490cde04c44ce40e781ba02dc4e489d7012e01140b840b781ba275c04b80e70d9a033c4e880b70052589c31783f70636313443089c3139a1c6c43740e789fe02de4e880dd09da275c4e28047016e4864432881921e2273c57495d52b62273206ec523138a148c04b89d10bde011c28d89c901ba1d0433780452166273206ec5ef27c2265205cc0d120bd02c68ac871b0965015e46a805701ce4222049c0dd01b216fc9de941a8123143c01ac68f08c20494346813d006a02444d5851b0a46269461789a0812304f401a817b143e1a1c28d8003024a1a34291818506a202e40588c2f012500d609e817b143e049434384c9135e02441a88035109e45ec0c5851b15b9062e26491dd0a462b3a0adc15b0169061637a905e830303441b2413d8d0e1bd437e868f0cb6060479f818b027a065404041818d0e1bd437e868d0d1e196c0c083472d2a0614b2141818d0e1bd437e868d0d1e062c09e86d7032a06020c5c6f5024a1a343478497269a4424a008bae830b1964a00934d09ae32420bdc36d24e9049634781250a1e2db2092c1250d1e1a1c5ba868d16e22ae40bd8a7102ee2dca0bdc5270d0e1a3c32d95f90006271a0bbc1df0da90496347807681ef03440c540f5842a232203cc6cf00f1038607a935480cf1af409386b6807f00fc93a4019831a049407780670a82125415680f701c2033c3598229001e1be40bb8019060a2b0a070c0670a82125409280ef01ee107c067800f16a1019e0928073029a019c29a84ea80cf049407780f7092a107c07a817b020231ac6b280e1094e117c82f87bf130628a41a7806682f7049407b86a901de125420f8c6b02f506060f9807e82f703d407b896f16a105de78789271e11049629a945680f723dc03d81d7024905be06c829882c309349af86ba82b7296c55b8abb0ee6287a0a3c451054d04fe28d8515001504be27b825a824f1acc35382b905ce2d5208fc08b014202d42e5807680130024519411d801208b208dc0090a0904660048262822f00240fd4113801210ca087c009051d0436004875a8217002417240a58012029207ec0091b6d03c60048c4e81c70024b5c40df80125b5a06cc0092429035e00491c481a3002414340cf80121c42066c00917350316004835a817f002452340bd801224a205cc00915dd02d60048ac68163002456f40ad80122a6a053c009155102860048a7e812f00244ea409580122e8a049c00915a102460048af2811f0024583408d80122a92045c00916cd01f60048a8e80ef00245bb406f80122ec2034c0091751019e0048a4a80af0f1c1e48b2c80970024056826501120292022c009037901060048b90807700245c24035a5ce4eac511403383325ca2014c0090505008e0048af9069e2dda009c0090e220472004c7e90012064c019811f0162002470394532aae008c2908189002600a409f89971e6500a601a8033023e02c40048e0728a6555c0118521022e147c0c48029002600ec5b48b8708a2056c79a403b806a00cc08f80b10012381ca2995570046148408b851f0052004c022900d035e503a01ac0090046148408b851f034e004c5818af715f600ec5844033804602c404b8009004602c429080330322381ca2995570d9200d4152804100ad00d601a80090046047c29080330a3e514c0098c1f0b7e06bc3778a6522c6012c0b0847b22da2bda025c0090162064470394532aae0b6c0f681d68083008c00480b10a4200cc34581910082381ca2995570d920a940f58253046e012c00383a909b631c201ac0410012008c058852100661a2c0c88e0728a6555c364893b054a00d403381eb04a608dc0258161000e0b741d481ff0d5e31c2033c0b10012381ca29955703220a94011852100661b2402bc9b7079500d608f80b10012381ca2995570322008c290803312760a940ee801305460154345851f28b61b2426d824d0dc6114c902824b0d6e096c177858708f600d4ad596370c1e015c584815b09e21fec893808e80af0114580867b0ae244c443191850cd9011600982a30012069c19b803b027d00ce0588032808306340044035809603140f640238046011405880091c0e516c0a680630082064c63480130a4a064401494532aae1b241e8812100ce00d4487805680cf02c40048e0728a6555c80840578c5e1db415581ef145608cc1d3801c806b00240208c69023e02c423081a728a6004c67d8c1f024e0954325899680470024058818d0082064c63480130a4a064470394532aae1b2402b92e1298a03bc01a8607004601a49a991170f79015e004811f032606244968045801202c4020819318d2004c29281910052381ca2995570d9224ec31782a50eda243c15581ef145608cc2be83a7005a001a020c11f016200240019531004900d607780b480671c4c058811f000647b40124029823e02c4004945b0b26079c29180290e26000c8f6402981620024a2d81e70a3e0024058811f01ee4d4ca29945b03ce148cb54950f0892381caab81a708c200a401981850a5e200438e86ef06ba24ec51580d10e8a0d244128aae806700a433f80b10012516c0f3852308c2)))) (q (q (ReplayFast.packedGroup 6 0xb1c008902280bb0da4026805d06d2005c2938509021e26d2009c01700260da40474013809a004c293805f021e025a02fc5090025005e026832700ba005c026806f00be08942f98017064e0d74309806d0076143404583e7008a4c4a036c32701ce13f4029405f817e005e026801680bb033c014401780ba184c1ae8017143e0c9c022817880bb0c9c01480cf022e275a02bd3ed10c61e3443288190cfe30fc0ef846d0c6e0c3c251891c809b00d437c8028800b1a6c21180a904e20012025c035007a263454080a10096121c538404b80962634050927514360d4401e80351502184c28a8a5b14e619fc8c3404b806a00f41ae804b131a02842ae821a80972a0401ac04d01260dac93a808d06d6143c11a862d009a012c01a85af2346148c29b852103c214ec02b85b70dd20c9caaf90691c9637bc07a836680af0dac02e404d809a148c28d95d701590136291851b009a02b2025c0b72bae012c026c1990111012e05b850f2bae062401e836b009a22f404680d1006a0244025805f02f603749c8847f032a2f540cc82f105de04e420f81b11a721ba4193852301824964578881d1742015c1b387a70e7a01b44648db880bf02dc2c3836b009a0d2402f82350c5a024401e8159091e11ec0cc82af01b2143c0f585230a42030406a803b011601dc117809481b3058c01640d58bde4eac42b884f0ffa45ec2788b7b28be2d6a05bc0910262148c056c035131a02b4072803514e600f42f78035116622bc537861507ce114405b87cf100220bc21784310a5614bc25587c10a420eec06a814103b60f5c53840ad806a028202fc09106d60e8402f80dd009b024402681e8806b00d413f809382f60b1a01ac035007e146c01e80ad04fe03642f7850f06f600d40d382b31476148c51b8451016e45da01ac0350df2024a058c87910fa080c4e24093815a02c49fc82df0692056413f851b0a4249d401e80d90bde024a058c0b100bb0664048805d2bc902c601e80ad0a1e09fc2918521001e11840eb80b1268607b2058c289174102b6056850f007a148c28d836d0182148404881e901620d24026c04d220902c62f786170db61594427845122f62d6c5ac941b02b209f2056c50f01820db428d8523012200f40f4927508f6022c01d80bf22da17cc2354035806a0db401540358a1e148413f809103d205ec291803d030203dc01a816f204617bc3358bfb27c212041ff40a78a0604fa04dc5ed0275012e498804a81130dac13a406986ba2152028c261012d01260ec8c14806b00d4086403d809200f42908051007a022443689d1173e01a404d83510fce290a04dcba700d24b4c427909f232e2eaa044c16900a300f45d5847f0d1607a4028806913a2067407d851f16c500f602884ed00d211840448523007a0db448f891b16e62d8c8ee87f722c645ec3e388590ffe49e45cb801b16a214ec0a285fb0ab25b7c865852f0c4a04741a484c70996036c0bf918d2afe55f49fc81f703d900f60298069033a01442768b731606265c01e815481132eac028806916e64f940b8866f172e27440ce8351048501465c0805109025ac40444051814e01442308b8101362e9c02880690a322dcc5a8849d16c5029e2818b80813702245c0851b00a212049c685030a322dcc0f48bab0a762d445b186892db62e7a044c0892d262c0c0348ac302f22eaa044c06900a2067402940518a2a2e02024c11713a1006e85681d3244608641c9860300a24e1c24f865f090a00b41ee804922fe109407980890136006c6c184e521f22f72028d0ad03a6488c10c8121024601240288230811b02448b5407d85b20bda015c02b0a421a1c380862b16b201f40078b7280fb00ac2908b7300561484343850f16da146c03b85ef16d602dc417861b0d6d00ae01586870a361484380862b001e131403e8b63185e2e0203ed1ad0a420bf4015c02b0d0e1aec072807d0a421c043158129235a143c36589010222029c0469023050a1342046c6b70e4e0384b75402b80fa148434387010c5604a48d6947d07660ec49a7802b0d7e55cc99d828a80fb14840ab800f0d0e143c03e81290e0217342ed808d235a2a843158a8b026e214c40a88070736206c3ea8717150a183c2f79131106218e422480ad033e2a7a056c66f2b024e5203ec07d0d0e04a42908157001e46b435b858714f21144198865310a501f6343812900fa14840ab800f0e0218ac8d686cb06321aec1538111014f48b4833407d8a42055c00786870e0218ac30785dd0252146c053845100fa2a242f78137015a20bc31d86870e0218ac094927517f502b6058807c814f146c2908157001e1a1c380862b0c1e177409491ad014e17bc0568a89026e18e441780b181620d2488241378b0e04da056d2670bde1f04418882f226202dc10540a7814e01f405683e724ce0cc20abc687025229ea05dc0bb03f105260a4815f0a49054e0ab9104828b2dcc5b18b8d173e2e042228b50827b1ad410f4131890207a2092c6350669039e29384fd021d03760f480c480f305143458078816f456438d921b22d900f688e803c80bb01340f4405380a6271a027c60b24de013c00e405381ba26d404b89d7016e26340298c411301014e05b898d136a025c06e89d70cfa1f2c430871b02a6128407389c924f22734029805d0aaa274202ed2a70b0e025c4da86450cd6) (ReplayFast.packedGroup 6 0x3406792050d7e01340c480c5019e1184b7580f903320f6c0cd87e50112004a006c00b05e2065417a800b092a213426d80190d2a023478c8d651f4a410c83d804300ae22ec230909703560752005c025007e0034007803500461a2c356800a804704040f4847f0015003e01f800d029e0bcc01282e7001e024c365868704ee01641c4847f0906500482f8695097a159c82e904f20b63ee477f855717121ecc22e94cb20a5003e006803f05ce053c1798025001e049c06786a7097a1b2c13b8389079611ec0118045254e00cc020834f08722bfc42784e122f605cc2784041909a03f4047804102aa1fdc37b8523011606fc1f380910129003e006803f05ce0094007817300921b2c34382b90ebe06ec7b04049801e05fc0b9800d007e0b9c071861300920ae4019962b004611fc13b8cb906f2312a024c61302e6011411e83110d2a19c434586890d5a1aac23094010046060c26a92a70356589c07e886510c621843fe878d215e1c6c21c808f017a02d407880d7012a0334169830d013604cc5e1400f804a3e92006c00f0126003402483d301690126007803f019e0214012826d03360202019c23f0075003601f800f019e0214abe807d2652003403f87e70021003600780930d2a009401f80cf010a00340b9957d0096185c05a8351143e01e43f0803315710036abe804b0c2e01f499480cf1db63e042318f6d026a07f400694bb0f22040c3a68f250256059c019cac92c562aea007c0330d0e00d401f801704b21af4291800f0e4e030436580250a36148402e86f72802069422081bb0092182c022845c8093169c1d240338d0e00fc12c86bd001e087429186cb02120094ab081972d9e03ac14980830c5a03241e78033015e084a007c00f033200ba007c0490a4600d434386cb004a00fc28d85212802003c35d86bd00ba1bdcaff92bb012e30a4237807a809300d4008802b0a4600fc36586870212009412c86bd008a146c37b8521280206940b68c3118520e1c0ad4025807e0534886945b1c0e5aa40da806301d2013c01280530d9600d43438523018201541528049008a06341ba81470e7d0126365814d036a03a4a2d8e0700c644340418049005a062402f4055830e0044041805f005a0122029c025009e00fc0a681b501d244340678085032601fc152828b14b50096027803f029a06d4074945b1c0e018c88682f3004a09cc04980cf0022011414582a50095013ea2d803f029a381c031910d009e0bcc1398011004a024c02291052afa277a012c03f029a516c703806305ce5aa436586870712107c012404f807e05340da80e928b6381c03196a9221a014c3658687021209640278c2906de37a402a802503d605d2029c03f019e014c26d801880a70fd435d86bf0ade0bda027c6bd038611c201fc06d01620274029803f0162013c036945b1c0e02ec0da910d00c603a428d80cf01c6064c0d0806a81770c8c17c80250cce42e2058c18900a502ae01a804480a7013c5aa82590155013e0278053006a02ae067896480a702c4036804f0156014a058c06d009e02ac32d8659058a2592055c6cb019e33540be8c80809f0624027409d80224a8c022404f83264a8c44b806d008a516c44a820d011a45f424c849f05f2120c24283952e5a013a04bc115053606ec05d406d80da024c01a86cb0d0e146c0298189032600940c8871f005650ec05586f726a602741f7816a80db024c01a86870d96146c290800f00a6516c70381890e3e03bc9a982ff049a1bdc12f40538d3606ec73f4051ac0a042a023c9e50a4200e201bc24b04ed006e01e803700a601b400d83690fce03b200dc097006e014c93a8037138e014c01a89d700da03b4aac82d92bc20d24b0181591392145cb3789c3109e47d400d4037806e148428f8050806f02c428884fd13961b340368047138a00dc4e681f502a2274a058c51313ad01b6036803500a6144c036803501a2143c4e48695017e014c4da89cb012e034c1688329069a260485989cd24f2215c42788590fa61ff48bd871d0a4602c205fc06d006a014c28e804680db275c0678503018e014c05f957d0fce081c4c680d1018e014c16c86cf012e232c03640bf81a2033c30980c700a60d241a989c71302138c4e487eb017e4e944e140c78a12033a05fc9a30c26025c0c789cc8037006c4e640b792de00f2056c26b2ae102a6068875e8127033c82f409188a218543e987fd085e4994a2f408d801e033a039c035018a096434380730d96076417a82f108fe12042498483250a4e44a0083ab2e0e55048cf85a7203241a481b8f0f12e63d5a044d679073a0b0c98f405f9de653aa02ec6f9019d015e35484a6809b195435d40178d0e096435d4013a6b211dc06387e48023013400b801300ba0dc400880570096017c28180d105b21b3c293835d00da1424087406d8bde26044eb89c9133a0f2c111867f27da137c39c90d1227e11242c381dd03be270c4e78689039655eca4e958480bf015c06882d900961b3c29382b30796043c4c0405785b2012c36782c706ba110c81182b3143e4fb4430871b00ae0f2c23a818080af149c08780ec80230b1c1ae80cf0236408c655801100960acc50f867f27da218c43087e30e36017c51c927b24f211d43218645196e0d9402b8a410d12168c3bf916880bf0b64367886d079629040bb81808023)) (q (ReplayFast.packedGroup 5 0x560028001001609ac6818011034a052c096802700421d1c0a480b2801f003ca08849a80270bec135801124e20292007c4612dd6003600280ce800f002c175865b0cc2001400080cf006e057499f8074800b0014a2d852303ce00d400580c50d0e1b2c006860b08e6003c13c83ef07e601940038013002a1ddc886972d029a0bea00ac1cf0059004e703945b00c60534028400d801e0014a2d852303ce381c01a800b018a22f434386cb00022444006801305e2053417582f503b204241c486bd221a06d41e5877709064a1caa7970701d253ac00e842703d60174039401380161b2c01a80c5000a0034002945b0a46079c00088ec801b09c410b4005806a002c0628523117a1b2c000800d0a42003c0098423000a106c12e80a30b4d004ea0082f12bfe005a007c6f70dfe00aa006c02f0003003c37480cf001a002c0008189091a004c356813d002a1b3409740159262359405b81bb06a655c2009c00d001e1ba4067819b032a1a547608f1920e2410c07f80308003062400786e9019e002c125801308c2184c00683492dd612340ca819b033255c44988b45282203cc056813900020d4c811840102c20bec65786710d561bac1028861020a035a009c00d112d003e00785210016003c067806f0bde007c34583490d6e161c9d588570ffa2e4ca2f81c4801f003c037800f0d0e00d400580c5117a056429180c10026023c05a808b0142037c07882270f42049440c87fd0076047c03380950b0e168c07e945e801f00e4007800b117a17bc1a486db109e45ec00a835d0d0e00d406285ef06921b6c42790d322f6215c3fe81590a46004c00c8ab725322bda00cc5ef28be21d42c3806715f62aec1b98a72802b1a1c005800d005606242918035018a1b2c0ac86f70a3611040dd860b08de0054226858c801f00e42f7800b06921b6c42790d322f605645648b7928362e1c00781670bde0d2436d884f22f62de4a0d8b870d9a2b2486988570ffa1f4c0628b0906e6202c54082210b86172400c83f70c5e11e43ce401996d21144a2f842f0b0e0e5c19782c8801f05641a4835d06724a64584400d8016003c19c927500160bc4006800f006a033ca6780dd0d1619c41a4803500324eac037807702b22b840b3803a803300d40ac884f22f6427c0b3918516f2506c5c3400f801a002c178869505ea031411e800f0032033c061893b010a1aec35f906f20623efc34481432c6201fc7f481b7038d0066007800b018a00341788687002e1af4291805d0dee146c0ca8441233e099c305924b08de066403d400f8016031400780138c5a1a1c365822b0a360dbc0cc846704ce0aaa007c00b05e2) (q (ReplayFast.packedGroup 4 0x400180050326001c01a80010012034408c905e8013000405c80070a46002c05a8009000e001400080d12bf6381c108818d023a07c403f400b800e00d41a78af70002001c01a804708ea216438e8005034e114429740098156001e00380050312064c0008003254600240c887131c0e00a4108811901c6027c33982a5051601a4532857f0225001e00080050312000c389910d029a2252002c007000a0004006800b001e1f9c01a95710e265baa007c001000600340538007000a0de44b287130d961bd40dd400d800a066c0008003000e021c0068965020e1254160815306f213e428a82ad2e023bd2006c0990e25002e00380050002011c5c7803901821b3c3f382d925264fa438994f1024601c441e832500b5001e0008003000202a2002c001000a034413640058006000600380050002002c0678667001a0feca67849102ba01d403082fa801b0bc40ae960500e9001e003800d0d1609dc00280cf1ac90036007800d28020534886800b000a033c178800101950036002800b08c2003c0069401000212e4009801106a60974138826506e2359400a80170a7e11ba00bd6eb00ae25ba00ad0b902c9004e01781a4801f0014067800f000201d2007c0070002002c00780ef2c0a004a007c007000a0004007801505f6033c356887704ed) (ReplayFast.packedGroup 0 0xd803d022e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32705 : (runProg 6 (evenMask 217) (s32705,get4 s32705 0) p32705).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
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
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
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
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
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
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h90 h91 h96 h106 h110 h111 h120 h122
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u26 := (R u90 Z1288 90)
  have u42 := (R u106 Z2136 106)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32705 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3759,Z7641,(R u1 Z9 1)⟩,⟨(R u4 Z982 4),(R Z4887 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1924,Z5838,Z1924,Z1924⟩,⟨(R u117 Z2784 117),Z6889,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4002 u78 78),(R Z7822 u64 64),(R u1 Z180 1)⟩,⟨Z1130,(R (R Z5246 u32 32) u96 96),Z1130,Z1130⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6168 u64 64),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z3013 57),(R Z7081 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4434 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1344,(R (R Z5516 u32 32) u96 96),Z1344,Z1344⟩,⟨(R u111 Z2430 111),Z6454,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3259,Z7259,Z3259,Z3259⟩⟩,⟨⟨Z669,(R (R (R Z4755 u32 32) u78 78) u96 96),Z669,Z669⟩,⟨Z1724,(R (R (R Z5628 u32 32) u96 96) u120 120),Z1724,Z1724⟩,⟨Z2661,Z6738,Z2661,Z2661⟩,⟨Z3540,(R Z7443 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3801,(R Z7681 u64 64),(R u65 Z28 65)⟩,⟨Z1023,(R Z5095 u91 91),Z1023,Z1023⟩,⟨Z1973,(R Z5865 u120 120),Z1973,Z1973⟩,⟨(R u53 Z2821 53),Z6940,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z251,(R (R Z4138 u32 32) u96 96),Z251,Z251⟩,⟨Z1167,Z5293,Z1167,Z1167⟩,⟨Z2189,Z6238,Z2189,Z2189⟩,⟨(R Z3077 u64 64),(R Z7127 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u106 (R u90 Z476 90) 106),(R (R (R Z4456 u32 32) u96 96) u120 120),(R u106 (R u90 Z476 90) 106),(R u106 (R u90 Z476 90) 106)⟩,⟨(R u90 Z1435 90),Z5551,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u111 (R u79 Z2446 79) 111),Z6526,(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,⟨Z3351,(R (R Z7303 u46 46) u110 110),Z3351,Z3351⟩⟩,⟨⟨(R u111 (R u79 Z750 79) 111),(R (R Z4802 u78 78) u91 91),(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨Z1789,(R (R Z5644 u32 32) u96 96),Z1789,Z1789⟩,⟨Z2692,Z6773,Z2692,Z2692⟩,⟨Z3594,(R (R Z7479 u46 46) u110 110),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3858,(R (R Z7728 u46 46) u110 110),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1079,(R (R Z5122 u32 32) u96 96),Z1079,Z1079⟩,⟨(R u111 Z2018 111),Z6010,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u57 Z2916 57),(R (R Z6997 u46 46) u110 110),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z307 u15 15),(R Z4314 u91 91),(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1209,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1209,Z1209⟩,⟨Z2235,Z6306,Z2235,Z2235⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R (R Z7169 u46 46) u64 64) u110 110),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4506,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1496,(R Z5583 u120 120),Z1496,Z1496⟩,⟨Z2499,(R (R Z6614 u46 46) u110 110),Z2499,Z2499⟩,⟨Z3412,(R (R Z7349 u46 46) u110 110),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z851 65),(R Z4825 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1833 4),Z5692,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2728 53),Z6812,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3651,(R (R Z7542 u46 46) u110 110),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3882,(R (R Z7772 u46 46) u110 110),(R u68 Z161 68)⟩,⟨Z1114,(R (R Z5218 u91 91) u120 120),Z1114,Z1114⟩,⟨Z2055,Z6082,Z2055,Z2055⟩,⟨(R u121 Z2941 121),(R (R Z7049 u46 46) u110 110),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4369 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1280 121),(R Z5487 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2279 106),Z6382,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R (R Z3205 u110 110) u122 122),Z7217,(R (R Z3205 u110 110) u122 122),(R (R Z3205 u110 110) u122 122)⟩⟩,⟨⟨(R u79 Z638 79),Z4642,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1566,(R (R Z5603 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2602,(R (R Z6694 u46 46) u110 110),Z2602,Z2602⟩,⟨Z3471,(R (R (R Z7394 u46 46) u64 64) u110 110),Z3471,Z3471⟩⟩,⟨⟨Z938,(R Z4853 u78 78),Z938,Z938⟩,⟨Z1871,Z5751,Z1871,Z1871⟩,⟨(R u117 Z2748 117),(R Z6847 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3716,(R (R Z7593 u46 46) u110 110),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3775,(R (R Z7648 u46 46) u110 110),(R u1 Z13 1)⟩,⟨(R u4 Z989 4),(R Z4891 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1947,(R Z5843 u120 120),Z1947,Z1947⟩,⟨(R u117 Z2788 117),Z6902,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4017 u78 78),Z7835,(R u65 Z207 65)⟩,⟨Z1137,Z5260,Z1137,Z1137⟩,⟨(R u121 Z2125 121),Z6182,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3027 121),Z7096,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4441 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1353,(R (R Z5520 u32 32) u96 96),Z1353,Z1353⟩,⟨(R u111 (R u79 Z2434 79) 111),Z6474,(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,⟨Z3302,(R (R Z7268 u46 46) u110 110),Z3302,Z3302⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R (R Z4764 u78 78) u120 120),(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨(R u106 Z1743 106),(R (R Z5632 u32 32) u96 96),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2667,Z6746,Z2667,Z2667⟩,⟨Z3548,(R (R Z7457 u46 46) u110 110),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3809,(R (R Z7693 u46 46) u110 110),(R u65 Z32 65)⟩,⟨(R u53 Z1043 53),Z5103,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1977,Z5958,Z1977,Z1977⟩,⟨(R u117 Z2845 117),Z6965,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z264,Z4158,Z264,Z264⟩,⟨Z1178,Z5305,Z1178,Z1178⟩,⟨(R Z2215 u47 47),Z6254,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3086,Z7135,Z3086,Z3086⟩⟩,⟨⟨Z517,(R (R Z4463 u32 32) u96 96),Z517,Z517⟩,⟨Z1449,Z5556,Z1449,Z1449⟩,⟨Z2472,Z6550,Z2472,Z2472⟩,⟨Z3357,(R Z7319 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z771,(R (R Z4807 u78 78) u91 91),Z771,Z771⟩,⟨Z1805,(R (R (R Z5648 u32 32) u96 96) u120 120),Z1805,Z1805⟩,⟨Z2706,Z6781,Z2706,Z2706⟩,⟨Z3611,Z7489,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3862,Z7735,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1093,(R (R Z5126 u32 32) u96 96),Z1093,Z1093⟩,⟨Z2030,(R Z6026 u64 64),Z2030,Z2030⟩,⟨(R u57 Z2921 57),(R Z7021 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u79 Z321 79),(R Z4322 u91 91),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R Z1231 u120 120),(R (R (R Z5442 u32 32) u91 91) u96 96),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2248,Z6326,Z2248,Z2248⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7184 u46 46) u110 110),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4594,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1500,(R (R Z5590 u32 32) u96 96),Z1500,Z1500⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6634,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3418,(R (R Z7358 u46 46) u110 110),Z3418,Z3418⟩⟩,⟨⟨Z887,(R (R (R Z4830 u32 32) u78 78) u96 96),Z887,Z887⟩,⟨(R u4 Z1838 4),Z5699,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2735 53),Z6823,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3677,Z7567,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3886,(R (R Z7783 u46 46) u110 110),(R u68 Z165 68)⟩,⟨Z1118,Z5228,Z1118,Z1118⟩,⟨Z2060,(R Z6100 u64 64),Z2060,Z2060⟩,⟨(R (R u121 Z2945 121) u122 122),Z7058,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u68 Z365 68),Z4374,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u90 Z1319 90),(R Z5494 u91 91),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u106 Z2284 106),Z6402,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3211,(R Z7226 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z644,Z4672,Z644,Z644⟩,⟨(R u79 Z1593 79),(R (R Z5607 u32 32) u96 96),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R Z2611 u122 122),(R Z6712 u64 64),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3489,Z7417,Z3489,Z3489⟩⟩,⟨⟨Z944,(R Z4869 u78 78),Z944,Z944⟩,⟨(R u53 Z1888 53),Z5800,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2752 117),Z6857,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3727,(R Z7604 u64 64),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3782,(R (R Z7656 u46 46) u110 110),(R u1 Z18 1)⟩,⟨(R u68 Z1004 68),(R Z4897 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1951,(R Z5849 u120 120),Z1951,Z1951⟩,⟨(R u53 Z2807 53),Z6910,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4028 u78 78),(R Z7842 u64 64),(R u65 Z214 65)⟩,⟨Z1157,Z5267,Z1157,Z1157⟩,⟨(R u106 Z2166 106),Z6206,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z3039 121),Z7109,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4446 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1394,Z5525,Z1394,Z1394⟩,⟨(R u111 Z2438 111),(R Z6490 u64 64),(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨(R (R Z3314 u96 96) u120 120),Z7281,(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R Z4773 u78 78),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨(R u106 Z1752 106),(R (R Z5636 u32 32) u96 96),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2673,Z6754,Z2673,Z2673⟩,⟨Z3581,(R (R Z7464 u46 46) u110 110),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3828,(R Z7704 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1059 117),(R Z5111 u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z2001 u47 47),Z5974,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R Z2857 u120 120),Z6972,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z277,(R (R Z4202 u32 32) u96 96),Z277,Z277⟩,⟨Z1182,(R Z5424 u91 91),Z1182,Z1182⟩,⟨(R u111 Z2222 111),(R (R Z6278 u46 46) u110 110),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3096,(R Z7144 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4467 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1471,(R Z5562 u120 120),Z1471,Z1471⟩,⟨(R u111 Z2485 111),Z6562,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3375,Z7333,Z3375,Z3375⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4811 u78 78) u91 91),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1816,(R (R Z5652 u32 32) u96 96),Z1816,Z1816⟩,⟨(R Z2715 u120 120),Z6791,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3635,(R (R Z7508 u46 46) u110 110),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3874,Z7748,(R u4 Z144 4)⟩,⟨Z1102,(R Z5168 u120 120),Z1102,Z1102⟩,⟨Z2038,Z6038,Z2038,Z2038⟩,⟨(R u57 Z2928 57),(R Z7030 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z334,(R Z4340 u91 91),Z334,Z334⟩,⟨Z1235,(R Z5462 u91 91),Z1235,Z1235⟩,⟨(R Z2266 u42 42),Z6342,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3158,Z7191,Z3158,Z3158⟩⟩,⟨⟨(R u68 Z587 68),Z4610,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1520,(R (R (R Z5594 u32 32) u96 96) u120 120),Z1520,Z1520⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6654,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3425,(R Z7369 u64 64),Z3425,Z3425⟩⟩,⟨⟨Z897,(R (R (R (R Z4834 u32 32) u78 78) u96 96) u120 120),Z897,Z897⟩,⟨(R u68 Z1854 68),Z5731,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2739 117),Z6830,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3683,(R Z7577 u64 64),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3954,(R (R (R Z7793 u46 46) u64 64) u110 110),(R u68 Z169 68)⟩,⟨Z1122,(R (R Z5238 u32 32) u96 96),Z1122,Z1122⟩,⟨Z2078,Z6118,Z2078,Z2078⟩,⟨Z2999,(R Z7067 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z372 68),(R Z4408 u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u90 Z1326 90),(R (R Z5505 u91 91) u120 120),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R (R Z2318 u46 46) u47 47),Z6418,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7237 u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z654,Z4682,Z654,Z654⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5620 u32 32) u96 96),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2635,Z6722,Z2635,Z2635⟩,⟨Z3498,Z7424,Z3498,Z3498⟩⟩,⟨⟨(R Z967 u91 91),(R Z4875 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1905 117),Z5815,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2756 53),Z6872,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3733,(R Z7622 u64 64),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3789,(R (R Z7674 u46 46) u110 110),(R u65 Z23 65)⟩,⟨(R u68 Z1012 68),(R Z4903 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1966,Z5856,Z1966,Z1966⟩,⟨(R u53 Z2817 53),Z6923,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z228,(R Z4037 u78 78),Z228,Z228⟩,⟨Z1162,Z5287,Z1162,Z1162⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R Z6220 u46 46) u110 110),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨(R Z3073 u64 64),Z7119,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4452 u32 32) u96 96),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R Z1417 u26 26) u32 32),Z5534,(R (R Z1417 u26 26) u32 32),(R (R Z1417 u26 26) u32 32)⟩,⟨(R u111 (R u79 Z2442 79) 111),Z6510,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,⟨Z3321,(R (R (R Z7289 u46 46) u64 64) u110 110),Z3321,Z3321⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R Z4779 u78 78),(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨Z1770,(R (R Z5640 u32 32) u96 96),Z1770,Z1770⟩,⟨Z2679,(R Z6763 u64 64),Z2679,Z2679⟩,⟨Z3586,Z7472,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3832,Z7721,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z5118 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2010,Z5990,Z2010,Z2010⟩,⟨(R Z2880 u64 64),Z6985,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z302 u15 15),Z4220,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R Z1203 u32 32),(R (R (R Z5434 u32 32) u91 91) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2230,(R Z6292 u64 64),Z2230,Z2230⟩,⟨(R Z3100 u122 122),(R (R Z7159 u46 46) u110 110),(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨(R u4 Z557 4),Z4482,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1476,Z5570,Z1476,Z1476⟩,⟨(R u111 Z2489 111),(R (R Z6586 u46 46) u110 110),(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3384,(R Z7342 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z840 65),(R Z4819 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1825 4),(R Z5683 u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2721 53),(R (R Z6802 u46 46) u110 110),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3642,(R (R Z7527 u46 46) u110 110),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3878,(R Z7758 u64 64),(R u4 Z153 4)⟩,⟨Z1107,Z5191,Z1107,Z1107⟩,⟨Z2046,Z6054,Z2046,Z2046⟩,⟨(R u121 Z2937 121),Z7040,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4358 u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5476 u91 91),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u106 Z2270 106),Z6354,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7200,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z599,Z4624,Z599,Z599⟩,⟨(R u90 Z1544 90),(R (R Z5599 u32 32) u96 96),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨Z2581,(R Z6670 u64 64),Z2581,Z2581⟩,⟨Z3456,(R Z7387 u64 64),Z3456,Z3456⟩⟩,⟨⟨(R u90 Z908 90),(R Z4838 u78 78),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u68 Z1862 68),Z5736,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2743 117),Z6839,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3690,Z7586,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z3997 u32 32) u78 78) u96 96),Z7801,(R u68 Z173 68)⟩,⟨Z1126,(R (R Z5242 u32 32) u96 96),Z1126,Z1126⟩,⟨(R Z2082 u120 120),Z6146,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3003 57),Z7076,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4425 u32 32) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R u90 Z1337 90) u122 122),(R (R Z5512 u32 32) u96 96),(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨(R u111 Z2336 111),(R (R Z6434 u46 46) u110 110),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨(R u111 Z3247 111),(R Z7247 u64 64),(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨Z660,(R Z4716 u120 120),Z660,Z660⟩,⟨(R u65 Z1698 65),(R (R Z5624 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2657,Z6732,Z2657,Z2657⟩,⟨Z3505,(R Z7433 u64 64),Z3505,Z3505⟩⟩,⟨⟨(R u4 Z973 4),(R Z4881 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1913 117),Z5822,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2760 53),(R (R (R Z6880 u46 46) u64 64) u110 110),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3739,Z7633,Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3761,(R Z7642 u64 64),(R u1 Z10 1)⟩,⟨(R u4 Z984 4),(R Z4888 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1937,(R Z5839 u120 120),Z1937,Z1937⟩,⟨(R u117 Z2785 117),Z6892,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4004 u78 78),Z7825,(R u1 Z186 1)⟩,⟨Z1132,Z5247,Z1132,Z1132⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6170,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z3014 57),Z7083,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4436 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1346,(R (R (R Z5517 u32 32) u96 96) u120 120),Z1346,Z1346⟩,⟨(R u111 (R u79 Z2431 79) 111),Z6458,(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,⟨Z3291,Z7260,Z3291,Z3291⟩⟩,⟨⟨(R Z677 u46 46),(R Z4756 u78 78),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R Z1734 u42 42),(R (R Z5629 u32 32) u96 96),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2663,Z6740,Z2663,Z2663⟩,⟨Z3545,(R (R Z7449 u46 46) u110 110),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3803,(R (R (R Z7684 u46 46) u64 64) u110 110),(R u65 Z29 65)⟩,⟨(R u53 Z1027 53),(R (R Z5098 u91 91) u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1974 u110 110),Z5866,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2822 53),(R (R Z6942 u46 46) u110 110),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z254,(R (R Z4140 u32 32) u96 96),Z254,Z254⟩,⟨Z1174,(R Z5294 u120 120),Z1174,Z1174⟩,⟨Z2198,Z6242,Z2198,Z2198⟩,⟨Z3083,Z7128,Z3083,Z3083⟩⟩,⟨⟨(R u106 (R u90 Z482 90) 106),(R (R Z4457 u32 32) u96 96),(R u106 (R u90 Z482 90) 106),(R u106 (R u90 Z482 90) 106)⟩,⟨(R u90 Z1436 90),Z5552,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u111 (R u79 Z2447 79) 111),Z6534,(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,⟨Z3352,Z7305,Z3352,Z3352⟩⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R (R Z4804 u78 78) u91 91),(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨Z1794,(R (R Z5645 u32 32) u96 96),Z1794,Z1794⟩,⟨Z2694,(R (R Z6775 u46 46) u110 110),Z2694,Z2694⟩,⟨Z3595,(R (R Z7484 u46 46) u110 110),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3859,(R (R (R Z7729 u46 46) u64 64) u110 110),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1087,(R (R (R Z5123 u32 32) u96 96) u120 120),Z1087,Z1087⟩,⟨(R u111 Z2020 111),(R (R Z6014 u46 46) u110 110),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u57 Z2917 57),Z7004,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u79 Z309 79),(R Z4316 u91 91),(R u79 Z309 79),(R u79 Z309 79)⟩,⟨Z1211,(R (R (R (R Z5439 u32 32) u91 91) u96 96) u120 120),Z1211,Z1211⟩,⟨Z2239,Z6314,Z2239,Z2239⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7172 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4520,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1497,Z5585,Z1497,Z1497⟩,⟨Z2500,Z6622,Z2500,Z2500⟩,⟨Z3413,(R Z7352 u64 64),Z3413,Z3413⟩⟩,⟨⟨Z859,(R (R (R Z4826 u32 32) u78 78) u96 96),Z859,Z859⟩,⟨(R u4 Z1834 4),Z5693,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2729 53),(R (R Z6814 u46 46) u110 110),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3671,(R (R Z7562 u46 46) u110 110),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3883,(R Z7775 u64 64),(R u68 Z162 68)⟩,⟨Z1115,(R Z5220 u91 91),Z1115,Z1115⟩,⟨Z2056,(R (R Z6086 u46 46) u110 110),Z2056,Z2056⟩,⟨(R u121 Z2942 121),(R Z7052 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4370 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u90 Z1315 90),(R (R Z5490 u91 91) u120 120),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u106 Z2280 106),(R (R Z6386 u46 46) u110 110),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R Z3206 u122 122),Z7220,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R u79 Z639 79),Z4644,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1568,(R (R (R Z5604 u32 32) u96 96) u120 120),Z1568,Z1568⟩,⟨(R Z2607 u122 122),(R (R (R Z6698 u46 46) u64 64) u110 110),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3472,(R Z7397 u64 64),Z3472,Z3472⟩⟩,⟨⟨Z940,(R Z4854 u78 78),Z940,Z940⟩,⟨(R u53 Z1874 53),(R Z5792 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2749 117),Z6850,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3719,Z7599,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3776,(R Z7651 u64 64),(R u1 Z14 1)⟩,⟨(R u4 Z990 4),(R Z4893 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1948 u46 46),Z5845,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2789 117),Z6903,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4019 u78 78),(R Z7836 u64 64),(R u65 Z208 65)⟩,⟨Z1146,Z5261,Z1146,Z1146⟩,⟨(R u121 Z2126 121),Z6190,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3028 121),Z7098,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4442 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,Z5521,Z1358,Z1358⟩,⟨(R u111 Z2435 111),(R (R Z6478 u46 46) u110 110),(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨(R Z3311 u120 120),Z7272,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R u79 Z736 79),(R Z4767 u78 78),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u106 Z1746 106),(R (R Z5633 u32 32) u96 96),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2668,(R Z6747 u64 64),Z2668,Z2668⟩,⟨Z3550,(R Z7460 u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3823,Z7699,(R u65 Z33 65)⟩,⟨(R u117 Z1053 117),Z5104,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1981,Z5962,Z1981,Z1981⟩,⟨(R u117 Z2846 117),Z6966,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z270,Z4166,Z270,Z270⟩,⟨Z1179,Z5310,Z1179,Z1179⟩,⟨(R u111 Z2216 111),Z6266,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨Z3087,(R Z7136 u64 64),Z3087,Z3087⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4464 u32 32) u96 96),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1450,Z5558,Z1450,Z1450⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z6553 u46 46) u110 110),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3359,Z7321,Z3359,Z3359⟩⟩,⟨⟨Z773,(R (R Z4808 u78 78) u91 91),Z773,Z773⟩,⟨Z1813,(R (R (R Z5649 u32 32) u96 96) u120 120),Z1813,Z1813⟩,⟨Z2707,Z6783,Z2707,Z2707⟩,⟨Z3613,Z7495,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3866,(R (R Z7737 u46 46) u110 110),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1097,Z5136,Z1097,Z1097⟩,⟨Z2032,(R Z6028 u64 64),Z2032,Z2032⟩,⟨(R u57 Z2922 57),(R (R Z7023 u46 46) u110 110),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z323,(R Z4328 u91 91),Z323,Z323⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5447 u91 91),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2249,Z6330,Z2249,Z2249⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7187 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4596,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1508,(R (R Z5591 u32 32) u96 96),Z1508,Z1508⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6638 u46 46) u110 110),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3420,(R Z7361 u64 64),Z3420,Z3420⟩⟩,⟨⟨(R Z888 u26 26),(R (R (R Z4831 u32 32) u78 78) u96 96),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u68 Z1848 68),Z5717,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2736 53),(R (R Z6825 u46 46) u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3679,Z7572,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z3922 u32 32) u96 96),Z7785,(R u68 Z166 68)⟩,⟨Z1119,Z5233,Z1119,Z1119⟩,⟨Z2067,Z6102,Z2067,Z2067⟩,⟨(R u57 Z2947 57),Z7062,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4396,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u90 Z1320 90),(R Z5496 u91 91),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2293,Z6406,Z2293,Z2293⟩,⟨(R (R Z3232 u47 47) u64 64),Z7228,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z645,Z4674,Z645,Z645⟩,⟨Z1594,(R (R Z5617 u32 32) u96 96),Z1594,Z1594⟩,⟨Z2613,Z6716,Z2613,Z2613⟩,⟨Z3491,(R (R Z7419 u46 46) u110 110),Z3491,Z3491⟩⟩,⟨⟨Z956,(R Z4871 u78 78),Z956,Z956⟩,⟨(R u53 Z1891 53),Z5801,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2753,(R (R Z6865 u46 46) u110 110),Z2753,Z2753⟩,⟨Z3729,(R Z7617 u64 64),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3784,(R Z7659 u64 64),(R u65 Z20 65)⟩,⟨(R u68 Z1006 68),(R (R Z4898 u78 78) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1954,Z5852,Z1954,Z1954⟩,⟨(R u53 Z2808 53),(R (R Z6913 u46 46) u110 110),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4031 u78 78),(R (R Z7844 u46 46) u110 110),(R u65 Z218 65)⟩,⟨Z1158,Z5278,Z1158,Z1158⟩,⟨(R u106 Z2171 106),Z6210,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3050 u91 91),Z7112,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4447 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1403,(R Z5528 u120 120),Z1403,Z1403⟩,⟨(R u111 Z2439 111),Z6494,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨(R (R Z3315 u96 96) u120 120),(R Z7282 u64 64),(R (R Z3315 u96 96) u120 120),(R (R Z3315 u96 96) u120 120)⟩⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R Z4775 u78 78),(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨(R u106 Z1755 106),(R (R Z5637 u32 32) u96 96),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2675,Z6755,Z2675,Z2675⟩,⟨Z3582,Z7466,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3829,(R (R Z7708 u46 46) u110 110),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1062 117),Z5114,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2003 u47 47),Z5978,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2869,Z6976,Z2869,Z2869⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4203 u32 32) u96 96),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1186,(R (R Z5427 u91 91) u120 120),Z1186,Z1186⟩,⟨Z2224,(R (R Z6280 u46 46) u110 110),Z2224,Z2224⟩,⟨Z3097,(R (R Z7148 u46 46) u110 110),Z3097,Z3097⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4468 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1472,Z5565,Z1472,Z1472⟩,⟨(R u111 Z2486 111),(R Z6566 u64 64),(R u111 Z2486 111),(R u111 Z2486 111)⟩,⟨Z3376,Z7334,Z3376,Z3376⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4812 u78 78) u91 91),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1817,Z5657,Z1817,Z1817⟩,⟨Z2716,(R Z6792 u64 64),Z2716,Z2716⟩,⟨Z3637,(R Z7511 u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3875,(R (R Z7750 u46 46) u110 110),(R u4 Z145 4)⟩,⟨Z1103,Z5176,Z1103,Z1103⟩,⟨Z2040,Z6042,Z2040,Z2040⟩,⟨(R u57 Z2929 57),(R (R (R Z7033 u46 46) u64 64) u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4344 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1248 57),(R Z5463 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2267,(R Z6346 u64 64),Z2267,Z2267⟩,⟨Z3176,Z7196,Z3176,Z3176⟩⟩,⟨⟨(R u68 Z589 68),Z4614,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u90 Z1531 90),(R (R Z5595 u32 32) u96 96),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6657 u46 46) u110 110),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3427,(R (R Z7373 u46 46) u110 110),Z3427,Z3427⟩⟩,⟨⟨(R u90 Z899 90),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u68 Z1857 68),Z5732,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2740 117),Z6833,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3684,Z7578,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z3958 u120 120),(R Z7796 u64 64),(R u68 Z170 68)⟩,⟨Z1123,(R (R Z5239 u32 32) u96 96),Z1123,Z1123⟩,⟨(R Z2079 u120 120),Z6126,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3000 57),Z7070,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4410,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u90 Z1328 90),(R Z5506 u91 91),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R (R Z2319 u46 46) u47 47),Z6422,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R Z3237 u47 47),Z7238,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z655,Z4690,Z655,Z655⟩,⟨(R u1 Z1663 1),(R (R (R Z5621 u32 32) u96 96) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2639,Z6725,Z2639,Z2639⟩,⟨Z3500,Z7428,Z3500,Z3500⟩⟩,⟨⟨(R Z968 u91 91),(R Z4876 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 Z1907 117),Z5817,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2757 53),(R Z6873 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3735,(R Z7626 u64 64),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3791,Z7676,(R u65 Z24 65)⟩,⟨(R u68 Z1013 68),(R (R Z5060 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1969,(R Z5859 u120 120),Z1969,Z1969⟩,⟨(R u53 Z2818 53),(R (R Z6928 u46 46) u110 110),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z248,(R Z4039 u78 78),Z248,Z248⟩,⟨Z1163,Z5290,Z1163,Z1163⟩,⟨(R (R u106 Z2186 106) u122 122),Z6226,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R Z3074 u64 64),Z7122,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z462 u42 42),(R (R (R Z4453 u32 32) u96 96) u120 120),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1418 u26 26),Z5535,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u111 (R u79 Z2443 79) 111),Z6514,(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,⟨Z3331,(R Z7292 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R (R Z4799 u78 78) u91 91),(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨Z1782,(R (R Z5641 u32 32) u96 96),Z1782,Z1782⟩,⟨Z2681,Z6764,Z2681,Z2681⟩,⟨Z3589,(R (R Z7475 u46 46) u110 110),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3833,(R Z7722 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z5119 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u111 Z2011 111),Z5994,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R Z2881 u64 64),(R Z6991 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z303 u15 15),Z4230,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1205,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1205,Z1205⟩,⟨(R u111 Z2232 111),Z6294,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R Z3101 u122 122),(R Z7162 u64 64),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R u4 Z560 4),Z4490,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1479,Z5571,Z1479,Z1479⟩,⟨(R u111 Z2490 111),(R (R Z6588 u46 46) u110 110),(R u111 Z2490 111),(R u111 Z2490 111)⟩,⟨Z3385,Z7343,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z843 65),(R Z4820 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1827 4),Z5687,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2724 53),(R Z6805 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3644,(R Z7530 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3879,(R (R Z7759 u46 46) u110 110),(R u4 Z154 4)⟩,⟨Z1108,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1108,Z1108⟩,⟨Z2047,Z6058,Z2047,Z2047⟩,⟨(R u121 Z2938 121),Z7042,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4362 u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5480 u91 91),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u106 Z2271 106),Z6358,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7201 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z609,Z4630,Z609,Z609⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5600 u32 32) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2582,(R (R Z6674 u46 46) u110 110),Z2582,Z2582⟩,⟨Z3458,(R (R Z7388 u46 46) u110 110),Z3458,Z3458⟩⟩,⟨⟨Z913,(R Z4842 u78 78),Z913,Z913⟩,⟨(R u68 Z1863 68),Z5737,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2744 117),Z6842,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3691,(R Z7587 u64 64),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z3998 u32 32) u78 78) u96 96),(R (R (R Z7814 u46 46) u64 64) u110 110),(R u68 Z174 68)⟩,⟨Z1127,(R (R (R Z5243 u32 32) u96 96) u120 120),Z1127,Z1127⟩,⟨Z2083,(R (R Z6154 u46 46) u110 110),Z2083,Z2083⟩,⟨(R u57 Z3010 57),Z7077,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z384,(R (R Z4426 u32 32) u96 96),Z384,Z384⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5513 u32 32) u96 96),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R Z2346 u110 110),Z6442,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u111 Z3254 111),Z7248,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨Z663,(R Z4720 u120 120),Z663,Z663⟩,⟨(R u65 Z1700 65),(R (R Z5625 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2658,Z6733,Z2658,Z2658⟩,⟨Z3527,Z7438,Z3527,Z3527⟩⟩,⟨⟨(R u4 Z976 4),(R Z4883 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1914 117),Z5823,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2761 53),(R Z6883 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3741,Z7635,Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3762,Z7643,(R u1 Z11 1)⟩,⟨(R u4 Z986 4),(R Z4889 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1945 u46 46),Z5841,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2786 117),(R (R Z6897 u46 46) u110 110),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4008 u78 78),(R (R (R Z7829 u46 46) u64 64) u110 110),(R u65 Z202 65)⟩,⟨Z1134,Z5251,Z1134,Z1134⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6174,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3015 57),(R (R Z7091 u46 46) u110 110),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4437 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1347,(R (R Z5518 u32 32) u96 96),Z1347,Z1347⟩,⟨(R u111 Z2432 111),Z6466,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3293,(R (R Z7261 u46 46) u110 110),Z3293,Z3293⟩⟩,⟨⟨(R Z678 u46 46),(R Z4757 u78 78),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R Z1736 u42 42),(R (R Z5630 u32 32) u96 96),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2665,Z6742,Z2665,Z2665⟩,⟨Z3546,Z7451,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3806,Z7688,(R u65 Z30 65)⟩,⟨(R u53 Z1032 53),(R Z5101 u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1975 u110 110),Z5867,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2843 117),(R Z6945 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z257,Z4142,Z257,Z257⟩,⟨Z1176,Z5296,Z1176,Z1176⟩,⟨(R Z2210 u47 47),Z6246,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3084,Z7131,Z3084,Z3084⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4461 u32 32) u96 96),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R (R Z1445 u91 91) u96 96),Z5553,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u111 Z2448 111),Z6536,(R u111 Z2448 111),(R u111 Z2448 111)⟩,⟨Z3353,(R Z7306 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4805 u78 78) u91 91),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1799,(R (R Z5646 u32 32) u96 96),Z1799,Z1799⟩,⟨Z2700,Z6777,Z2700,Z2700⟩,⟨Z3596,(R (R (R Z7485 u46 46) u64 64) u110 110),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3860,(R Z7732 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1088,(R (R Z5124 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u111 Z2023 111),(R (R Z6016 u46 46) u110 110),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u57 Z2918 57),(R (R Z7005 u46 46) u110 110),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z310,(R (R (R Z4318 u32 32) u91 91) u96 96),Z310,Z310⟩,⟨(R Z1229 u96 96),(R (R (R Z5440 u32 32) u91 91) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2242,Z6318,Z2242,Z2242⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7177,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4528,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1498,(R (R Z5587 u32 32) u96 96),Z1498,Z1498⟩,⟨(R Z2506 u110 110),(R Z6626 u64 64),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3415,Z7353,Z3415,Z3415⟩⟩,⟨⟨Z864,(R (R (R Z4827 u32 32) u78 78) u96 96),Z864,Z864⟩,⟨(R u4 Z1836 4),Z5695,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2731 53),Z6819,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3672,(R (R (R Z7563 u46 46) u64 64) u110 110),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3884,(R (R Z7778 u46 46) u110 110),(R u68 Z163 68)⟩,⟨Z1116,(R (R Z5222 u32 32) u96 96),Z1116,Z1116⟩,⟨Z2057,Z6094,Z2057,Z2057⟩,⟨(R u121 Z2943 121),Z7053,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4371 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u90 Z1316 90),(R Z5492 u91 91),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u106 Z2281 106),Z6394,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R (R Z3207 u110 110) u122 122),Z7221,(R (R Z3207 u110 110) u122 122),(R (R Z3207 u110 110) u122 122)⟩⟩,⟨⟨(R u79 Z640 79),(R Z4660 u120 120),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1571,(R (R Z5605 u32 32) u96 96),Z1571,Z1571⟩,⟨(R Z2608 u122 122),(R (R (R Z6700 u46 46) u64 64) u110 110),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3475,(R (R Z7407 u46 46) u110 110),Z3475,Z3475⟩⟩,⟨⟨Z941,(R (R Z4855 u78 78) u120 120),Z941,Z941⟩,⟨(R u53 Z1879 53),Z5797,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2750 117),(R (R Z6852 u46 46) u110 110),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3725,Z7600,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3778,Z7654,(R u1 Z15 1)⟩,⟨(R u68 Z999 68),(R (R Z4894 u78 78) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1949 u46 46),Z5846,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2805 u120 120),Z6904,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4024 u78 78),(R (R Z7838 u46 46) u110 110),(R u65 Z212 65)⟩,⟨Z1151,Z5263,Z1151,Z1151⟩,⟨(R u121 Z2128 121),Z6194,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3036 121),(R (R Z7103 u46 46) u110 110),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4444 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1363,Z5523,Z1363,Z1363⟩,⟨(R u111 (R u79 Z2436 79) 111),(R (R Z6480 u46 46) u110 110),(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,⟨(R (R Z3312 u96 96) u120 120),(R Z7277 u64 64),(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨(R u106 Z1749 106),(R (R (R Z5634 u32 32) u96 96) u120 120),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2670,Z6751,Z2670,Z2670⟩,⟨Z3575,Z7461,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3826,Z7700,(R u65 Z34 65)⟩,⟨(R u117 Z1056 117),Z5107,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1984,Z5966,Z1984,Z1984⟩,⟨(R u117 Z2847 117),(R (R Z6967 u46 46) u110 110),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z275 u78 78),Z4198,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1180,Z5312,Z1180,Z1180⟩,⟨(R u111 Z2220 111),Z6270,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3088,Z7139,Z3088,Z3088⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4465 u32 32) u96 96),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1469,Z5559,Z1469,Z1469⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z6554 u46 46) u110 110),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3372,Z7323,Z3372,Z3372⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R (R Z4809 u78 78) u91 91) u120 120),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1814,(R (R Z5650 u32 32) u96 96),Z1814,Z1814⟩,⟨(R Z2713 u120 120),Z6787,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3620,Z7501,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3868,(R Z7740 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1100,Z5140,Z1100,Z1100⟩,⟨Z2033,Z6030,Z2033,Z2033⟩,⟨(R u57 Z2926 57),(R Z7026 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u79 Z327 79),(R Z4334 u91 91),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5455 u91 91),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2259,(R (R Z6334 u46 46) u110 110),Z2259,Z2259⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7189,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4598,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1509,(R (R Z5592 u32 32) u96 96),Z1509,Z1509⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6646,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3422,Z7364,Z3422,Z3422⟩⟩,⟨⟨(R Z890 u26 26),(R (R (R Z4832 u32 32) u78 78) u96 96),(R Z890 u26 26),(R Z890 u26 26)⟩,⟨(R u68 Z1851 68),(R Z5721 u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2737 117),(R Z6828 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3680,(R (R Z7574 u46 46) u110 110),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3930,(R (R Z7787 u46 46) u110 110),(R u68 Z167 68)⟩,⟨Z1120,(R (R Z5235 u32 32) u96 96),Z1120,Z1120⟩,⟨Z2071,Z6106,Z2071,Z2071⟩,⟨(R u57 Z2948 57),(R (R Z7064 u46 46) u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4398,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u90 Z1322 90),(R Z5500 u91 91),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2295,Z6410,Z2295,Z2295⟩,⟨(R Z3233 u64 64),Z7232,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z650 u78 78),Z4676,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u79 Z1595 79),(R (R Z5618 u32 32) u96 96),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2623,Z6719,Z2623,Z2623⟩,⟨Z3493,(R Z7422 u64 64),Z3493,Z3493⟩⟩,⟨⟨(R Z964 u91 91),(R Z4873 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 Z1900 117),Z5802,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2754 53),(R Z6868 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3730,(R (R Z7619 u46 46) u110 110),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3786,(R (R Z7663 u46 46) u110 110),(R u65 Z21 65)⟩,⟨(R u68 Z1008 68),(R (R Z4899 u78 78) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1957,Z5854,Z1957,Z1957⟩,⟨(R u53 Z2809 53),(R Z6916 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4032 u78 78),(R (R (R Z7845 u46 46) u64 64) u110 110),(R u65 Z219 65)⟩,⟨Z1160,Z5283,Z1160,Z1160⟩,⟨(R u106 Z2177 106),Z6214,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3052,(R (R Z7114 u46 46) u110 110),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4449 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1404,Z5531,Z1404,Z1404⟩,⟨(R u111 (R u79 Z2440 79) 111),Z6498,(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,⟨(R (R Z3316 u96 96) u120 120),(R Z7286 u64 64),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),(R Z4776 u78 78),(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨Z1761,(R (R Z5638 u32 32) u96 96),Z1761,Z1761⟩,⟨Z2677,Z6758,Z2677,Z2677⟩,⟨Z3583,Z7468,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3830,Z7710,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1064 117),(R (R Z5115 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u111 Z2005 111),Z5982,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨Z2871,(R (R Z6978 u46 46) u110 110),Z2871,Z2871⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4204 u32 32) u96 96),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1195,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1195,Z1195⟩,⟨(R u111 Z2226 111),Z6286,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3098,(R (R Z7154 u46 46) u110 110),Z3098,Z3098⟩⟩,⟨⟨(R u4 Z554 4),Z4470,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1473,Z5566,Z1473,Z1473⟩,⟨(R u111 Z2487 111),(R Z6568 u64 64),(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3380,Z7337,Z3380,Z3380⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R (R Z4813 u32 32) u78 78) u96 96),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1818,Z5660,Z1818,Z1818⟩,⟨(R Z2717 u120 120),Z6798,(R Z2717 u120 120),(R Z2717 u120 120)⟩,⟨Z3639,(R (R Z7518 u46 46) u110 110),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3876,(R (R Z7755 u46 46) u110 110),(R u4 Z147 4)⟩,⟨Z1104,Z5177,Z1104,Z1104⟩,⟨Z2042,Z6046,Z2042,Z2042⟩,⟨(R u121 Z2935 121),(R Z7036 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4346 u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1253 57),(R Z5473 u91 91),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2268 u42 42),(R Z6348 u64 64),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7197,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z590 68),Z4616,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u90 Z1533 90),(R (R Z5596 u32 32) u96 96),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2560,(R (R Z6658 u46 46) u110 110),Z2560,Z2560⟩,⟨Z3428,(R Z7382 u64 64),Z3428,Z3428⟩⟩,⟨⟨(R u90 Z901 90),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u68 Z1859 68),Z5733,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2741 117),(R (R Z6835 u46 46) u110 110),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3686,Z7582,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3963,Z7797,(R u68 Z171 68)⟩,⟨Z1124,(R (R Z5240 u32 32) u96 96),Z1124,Z1124⟩,⟨(R Z2080 u120 120),Z6130,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3001 57),Z7071,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4416,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u90 Z1331 90),(R (R Z5509 u32 32) u96 96),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R Z2320 u46 46),Z6426,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u111 Z3243 111),Z7242,(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩,⟨⟨Z657,Z4692,Z657,Z657⟩,⟨(R u65 Z1689 65),(R (R Z5622 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2648,(R (R Z6727 u46 46) u110 110),Z2648,Z2648⟩,⟨Z3501,(R (R Z7430 u46 46) u110 110),Z3501,Z3501⟩⟩,⟨⟨(R Z969 u91 91),(R Z4878 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1909 117),(R Z5819 u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2758 53),(R (R Z6874 u46 46) u110 110),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3737,(R (R (R Z7629 u46 46) u64 64) u110 110),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3794,(R Z7677 u64 64),(R u65 Z25 65)⟩,⟨(R u68 Z1015 68),Z5072,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1971 u110 110),Z5860,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2819 53),Z6933,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z249,Z4134,Z249,Z249⟩,⟨Z1164,Z5291,Z1164,Z1164⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z6230 u64 64),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R Z3075 u64 64),(R (R Z7124 u46 46) u110 110),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z464 u26 26) u42 42),(R (R (R Z4454 u32 32) u96 96) u120 120),(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,⟨(R Z1419 u32 32),Z5536,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u111 Z2444 111),(R (R Z6518 u46 46) u110 110),(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3337,Z7295,Z3337,Z3337⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1787,(R (R Z5642 u32 32) u96 96),Z1787,Z1787⟩,⟨Z2684,Z6767,Z2684,Z2684⟩,⟨Z3591,Z7477,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3837,(R (R Z7723 u46 46) u110 110),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1076,(R (R Z5120 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u111 Z2012 111),Z6002,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R Z2883 u64 64),Z6992,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z304,(R Z4237 u120 120),Z304,Z304⟩,⟨(R Z1207 u32 32),(R (R (R Z5436 u32 32) u91 91) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u111 Z2233 111),Z6298,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R Z3102 u122 122),(R (R Z7163 u46 46) u110 110),(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4498 u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1481,Z5576,Z1481,Z1481⟩,⟨Z2497,Z6594,Z2497,Z2497⟩,⟨Z3386,Z7344,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4822 u78 78) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1828 4),(R Z5689 u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2725 53),Z6806,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3647,(R (R Z7535 u46 46) u110 110),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3880,(R (R Z7764 u46 46) u110 110),(R u4 Z158 4)⟩,⟨Z1110,(R Z5210 u91 91),Z1110,Z1110⟩,⟨Z2052,Z6074,Z2052,Z2052⟩,⟨(R u121 Z2939 121),Z7047,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4364 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5485 u91 91),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u106 Z2272 106),Z6374,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3183 u46 46),Z7203,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z619,(R Z4636 u120 120),Z619,Z619⟩,⟨Z1553,(R (R Z5601 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2583,Z6682,Z2583,Z2583⟩,⟨Z3469,(R Z7391 u64 64),Z3469,Z3469⟩⟩,⟨⟨Z917,(R Z4848 u78 78),Z917,Z917⟩,⟨(R u68 Z1864 68),Z5738,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2745 117),(R (R Z6844 u46 46) u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3692,Z7588,Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z175,(R (R (R Z3999 u32 32) u78 78) u96 96),Z7818,Z175⟩,⟨Z1128,(R (R Z5244 u32 32) u96 96),Z1128,Z1128⟩,⟨(R u57 Z2095 57),(R (R Z6156 u46 46) u110 110),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3011 57),(R (R Z7078 u46 46) u110 110),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z387,(R (R Z4428 u32 32) u96 96),Z387,Z387⟩,⟨(R (R u90 Z1339 90) u122 122),(R (R Z5514 u32 32) u96 96),(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨(R u111 Z2428 111),(R Z6446 u64 64),(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨(R u111 Z3256 111),Z7251,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨Z664,Z4724,Z664,Z664⟩,⟨Z1706,(R (R Z5626 u32 32) u96 96),Z1706,Z1706⟩,⟨Z2659,Z6735,Z2659,Z2659⟩,⟨Z3531,(R (R Z7440 u46 46) u110 110),Z3531,Z3531⟩⟩,⟨⟨(R u4 Z978 4),(R Z4884 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1917 117),(R Z5824 u120 120),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2762 53),Z6887,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3756,Z7637,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3763,Z7646,(R u1 Z12 1)⟩,⟨(R u4 Z987 4),(R (R Z4890 u78 78) u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1946 u46 46),Z5842,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2787 117),(R Z6900 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4016 u78 78),(R Z7832 u64 64),(R u65 Z206 65)⟩,⟨Z1135,Z5257,Z1135,Z1135⟩,⟨(R u121 Z2123 121),Z6178,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3026 121),Z7095,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4438 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1349,(R (R Z5519 u32 32) u96 96),Z1349,Z1349⟩,⟨(R u111 Z2433 111),Z6470,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3296,(R Z7264 u64 64),Z3296,Z3296⟩⟩,⟨⟨(R u79 Z734 79),(R Z4763 u78 78),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R Z1738 u42 42),(R (R Z5631 u32 32) u96 96),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2666,(R (R Z6744 u46 46) u110 110),Z2666,Z2666⟩,⟨Z3547,Z7455,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3808,Z7691,(R u65 Z31 65)⟩,⟨(R u53 Z1038 53),(R (R Z5102 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1976 u110 110),Z5954,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2844 117),Z6948,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z258,Z4154,Z258,Z258⟩,⟨Z1177,Z5297,Z1177,Z1177⟩,⟨(R Z2212 u47 47),Z6250,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3085,(R (R Z7133 u46 46) u110 110),Z3085,Z3085⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4462 u32 32) u96 96),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1447,(R Z5555 u120 120),Z1447,Z1447⟩,⟨Z2454,Z6546,Z2454,Z2454⟩,⟨Z3355,(R (R Z7316 u46 46) u110 110),Z3355,Z3355⟩⟩,⟨⟨Z758,(R (R Z4806 u78 78) u91 91),Z758,Z758⟩,⟨Z1803,(R (R (R Z5647 u32 32) u96 96) u120 120),Z1803,Z1803⟩,⟨Z2701,(R Z6778 u64 64),Z2701,Z2701⟩,⟨Z3610,(R Z7488 u64 64),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3861,Z7733,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1090,(R (R Z5125 u32 32) u96 96),Z1090,Z1090⟩,⟨Z2026,Z6022,Z2026,Z2026⟩,⟨(R u57 Z2920 57),(R Z7008 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u79 Z315 79),(R (R (R Z4320 u32 32) u91 91) u96 96),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R (R Z5441 u32 32) u91 91) u96 96),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2247,Z6322,Z2247,Z2247⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7179,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4590,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1499,(R (R Z5589 u32 32) u96 96),Z1499,Z1499⟩,⟨Z2507,Z6630,Z2507,Z2507⟩,⟨Z3417,Z7356,Z3417,Z3417⟩⟩,⟨⟨(R Z885 u26 26),(R (R (R Z4829 u32 32) u78 78) u96 96),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u4 Z1837 4),Z5696,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2732 53),Z6820,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3675,(R Z7566 u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3885,(R Z7781 u64 64),(R u68 Z164 68)⟩,⟨Z1117,Z5227,Z1117,Z1117⟩,⟨Z2058,(R Z6098 u64 64),Z2058,Z2058⟩,⟨(R u121 Z2944 121),Z7057,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4372 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u90 Z1317 90),(R Z5493 u91 91),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u106 Z2282 106),(R Z6398 u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R (R Z3209 u110 110) u122 122),(R (R Z7223 u46 46) u110 110),(R (R Z3209 u110 110) u122 122),(R (R Z3209 u110 110) u122 122)⟩⟩,⟨⟨(R u79 Z641 79),Z4668,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R (R Z1577 u15 15) u32 32),(R (R Z5606 u32 32) u96 96),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨(R Z2610 u122 122),(R Z6710 u64 64),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3488,Z7412,Z3488,Z3488⟩⟩,⟨⟨Z942,(R Z4856 u78 78),Z942,Z942⟩,⟨(R u53 Z1885 53),(R Z5798 u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2751 117),(R Z6855 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3726,(R (R Z7601 u46 46) u110 110),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3780,Z7655,(R u1 Z16 1)⟩,⟨(R u68 Z1002 68),(R Z4895 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1950 u46 46),(R Z5848 u120 120),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2806,Z6907,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z213 65),(R Z4027 u78 78),(R (R (R Z7839 u46 46) u64 64) u110 110),(R u65 Z213 65)⟩,⟨Z1153,Z5266,Z1153,Z1153⟩,⟨(R u106 Z2164 106),Z6198,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z3037 121),Z7107,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4445 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1367,Z5524,Z1367,Z1367⟩,⟨(R u111 (R u79 Z2437 79) 111),Z6486,(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,⟨(R Z3313 u96 96),(R (R Z7279 u46 46) u110 110),(R Z3313 u96 96),(R Z3313 u96 96)⟩⟩,⟨⟨(R u79 Z739 79),(R Z4772 u78 78),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1750,(R (R Z5635 u32 32) u96 96),Z1750,Z1750⟩,⟨Z2671,Z6753,Z2671,Z2671⟩,⟨Z3577,Z7462,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3827,(R (R Z7701 u46 46) u110 110),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1058 117),Z5108,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1998 u47 47),Z5970,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2848 117),(R Z6970 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4201 u32 32) u96 96),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1181,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1181,Z1181⟩,⟨(R u111 Z2221 111),Z6274,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨Z3095,(R (R Z7141 u46 46) u110 110),Z3095,Z3095⟩⟩,⟨⟨Z546,(R (R Z4466 u32 32) u96 96),Z546,Z546⟩,⟨Z1470,Z5560,Z1470,Z1470⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z6556 u46 46) u110 110),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3373,(R (R Z7328 u46 46) u110 110),Z3373,Z3373⟩⟩,⟨⟨(R Z780 u15 15),(R (R Z4810 u78 78) u91 91),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1815,(R (R Z5651 u32 32) u96 96),Z1815,Z1815⟩,⟨(R Z2714 u120 120),(R (R Z6789 u46 46) u110 110),(R Z2714 u120 120),(R Z2714 u120 120)⟩,⟨Z3633,Z7503,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3873,(R (R Z7744 u46 46) u110 110),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1101,Z5146,Z1101,Z1101⟩,⟨Z2036,Z6034,Z2036,Z2036⟩,⟨(R u57 Z2927 57),(R (R Z7027 u46 46) u110 110),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z330,(R Z4338 u91 91),Z330,Z330⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5461 u91 91),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R Z2264 u42 42),(R (R Z6336 u46 46) u110 110),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7190,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4602,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1510,(R (R Z5593 u32 32) u96 96),Z1510,Z1510⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6650 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3424,(R (R Z7366 u46 46) u110 110),Z3424,Z3424⟩⟩,⟨⟨(R u90 Z895 90),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u68 Z1853 68),Z5727,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2738 117),Z6829,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3682,Z7576,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3950,(R Z7790 u64 64),(R u68 Z168 68)⟩,⟨Z1121,(R (R Z5236 u32 32) u96 96),Z1121,Z1121⟩,⟨(R Z2077 u120 120),Z6110,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z2951 57),Z7066,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4406 u120 120),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u90 Z1325 90),(R Z5501 u91 91),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R (R Z2316 u46 46) u47 47),Z6414,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7234 u46 46) u110 110),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z653,(R Z4678 u120 120),Z653,Z653⟩,⟨(R u79 Z1599 79),(R (R Z5619 u32 32) u96 96),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2634,Z6721,Z2634,Z2634⟩,⟨Z3495,Z7423,Z3495,Z3495⟩⟩,⟨⟨Z966,(R Z4874 u78 78),Z966,Z966⟩,⟨(R u117 Z1903 117),Z5804,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2755 53),(R (R Z6870 u46 46) u110 110),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3732,Z7621,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3787,(R Z7666 u64 64),(R u65 Z22 65)⟩,⟨(R u68 Z1010 68),(R Z4901 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1963,Z5855,Z1963,Z1963⟩,⟨(R u53 Z2810 53),Z6922,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z225,(R (R Z4035 u78 78) u120 120),(R (R (R Z7851 u46 46) u64 64) u110 110),Z225⟩,⟨Z1161,Z5284,Z1161,Z1161⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R Z6218 u46 46) u110 110),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3072,(R Z7117 u64 64),Z3072,Z3072⟩⟩,⟨⟨Z436,(R (R Z4450 u32 32) u96 96),Z436,Z436⟩,⟨(R (R Z1415 u26 26) u32 32),Z5533,(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R u111 Z2441 111),Z6502,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3319,(R (R Z7288 u46 46) u110 110),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z745 79),(R Z4777 u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1765,(R (R (R Z5639 u32 32) u96 96) u120 120),Z1765,Z1765⟩,⟨Z2678,(R (R Z6760 u46 46) u110 110),Z2678,Z2678⟩,⟨Z3585,(R (R Z7470 u46 46) u110 110),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3831,(R (R Z7719 u46 46) u110 110),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z5116 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u111 Z2008 111),Z5986,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨Z2878,(R Z6981 u64 64),Z2878,Z2878⟩⟩,⟨⟨Z281,Z4218,Z281,Z281⟩,⟨Z1198,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1198,Z1198⟩,⟨(R u111 Z2228 111),(R Z6290 u64 64),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R Z3099 u122 122),(R Z7157 u64 64),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨(R u4 Z555 4),Z4478,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1474,(R Z5568 u120 120),Z1474,Z1474⟩,⟨(R u111 Z2488 111),Z6578,(R u111 Z2488 111),(R u111 Z2488 111)⟩,⟨Z3382,(R (R Z7339 u46 46) u110 110),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z814 1),(R Z4814 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1822 4),Z5662,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2718 u120 120),Z6800,(R Z2718 u120 120),(R Z2718 u120 120)⟩,⟨Z3641,Z7525,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3877,Z7757,(R u4 Z152 4)⟩,⟨Z1105,(R Z5188 u120 120),Z1105,Z1105⟩,⟨Z2044,Z6050,Z2044,Z2044⟩,⟨(R u121 Z2936 121),Z7038,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4354 u91 91) u120 120),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1254 57),(R Z5474 u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u106 Z2269 106),Z6350,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z3180 u64 64),(R (R Z7198 u46 46) u110 110),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),Z4622,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1535,(R (R Z5597 u32 32) u96 96),Z1535,Z1535⟩,⟨Z2576,Z6666,Z2576,Z2576⟩,⟨Z3430,(R (R Z7384 u46 46) u110 110),Z3430,Z3430⟩⟩,⟨⟨(R u90 Z905 90),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u68 Z1860 68),(R Z5734 u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2742 117),(R Z6838 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3689,(R (R Z7584 u46 46) u110 110),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z3994 u78 78),(R (R Z7799 u46 46) u110 110),(R u68 Z172 68)⟩,⟨Z1125,(R (R Z5241 u32 32) u96 96),Z1125,Z1125⟩,⟨(R Z2081 u120 120),Z6142,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3002 57),Z7072,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4421 u32 32) u96 96),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R u90 Z1336 90) u122 122),(R (R Z5510 u32 32) u96 96),(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨(R u111 Z2334 111),Z6430,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R u111 Z3245 111),(R (R Z7244 u46 46) u110 110),(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨Z658,(R Z4694 u120 120),Z658,Z658⟩,⟨(R u65 Z1692 65),(R (R Z5623 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2649,(R Z6730 u64 64),Z2649,Z2649⟩,⟨Z3503,Z7432,Z3503,Z3503⟩⟩,⟨⟨Z970,(R Z4880 u78 78),Z970,Z970⟩,⟨(R u117 Z1911 117),Z5821,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2759 53),(R (R Z6879 u46 46) u110 110),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3738,(R Z7632 u64 64),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3799,(R (R Z7678 u46 46) u110 110),(R u65 Z27 65)⟩,⟨(R u68 Z1016 68),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1972 u110 110),Z5861,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2820 53),Z6934,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z250,(R (R Z4137 u32 32) u96 96),Z250,Z250⟩,⟨Z1166,Z5292,Z1166,Z1166⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6234,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3076,Z7126,Z3076,Z3076⟩⟩,⟨⟨(R (R Z466 u26 26) u42 42),(R (R (R Z4455 u32 32) u96 96) u120 120),(R (R Z466 u26 26) u42 42),(R (R Z466 u26 26) u42 42)⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z5538 u120 120),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R u111 (R u79 Z2445 79) 111),(R (R Z6520 u46 46) u110 110),(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,⟨Z3341,Z7297,Z3341,Z3341⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R (R Z4801 u78 78) u91 91),(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨Z1788,(R (R (R Z5643 u32 32) u96 96) u120 120),Z1788,Z1788⟩,⟨Z2690,Z6769,Z2690,Z2690⟩,⟨Z3593,(R Z7478 u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z88,Z3854,(R Z7726 u64 64),Z88⟩,⟨Z1077,(R (R Z5121 u32 32) u96 96),Z1077,Z1077⟩,⟨(R u111 Z2014 111),Z6006,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u57 Z2914 57),Z6995,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4240 u120 120),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R Z1208 u32 32),(R (R (R Z5437 u32 32) u91 91) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u111 Z2234 111),Z6302,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R Z3104 u122 122),(R (R Z7168 u46 46) u110 110),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R u4 Z563 4),Z4502,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1495,(R Z5582 u120 120),Z1495,Z1495⟩,⟨Z2498,Z6606,Z2498,Z2498⟩,⟨Z3388,Z7347,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z849 65),(R Z4824 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1831 4),Z5691,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2726 53),Z6809,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3649,(R Z7538 u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3881,(R (R (R Z7765 u46 46) u64 64) u110 110),(R u68 Z160 68)⟩,⟨Z1113,(R Z5215 u91 91),Z1113,Z1113⟩,⟨Z2053,Z6078,Z2053,Z2053⟩,⟨(R u121 Z2940 121),Z7048,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4368 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1279 121),(R Z5486 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2274,Z6378,Z2274,Z2274⟩,⟨Z3199,(R (R Z7211 u46 46) u110 110),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z637 79),Z4638,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1564,(R (R Z5602 u32 32) u96 96),Z1564,Z1564⟩,⟨Z2585,(R Z6686 u64 64),Z2585,Z2585⟩,⟨Z3470,(R (R Z7393 u46 46) u110 110),Z3470,Z3470⟩⟩,⟨⟨Z935,(R Z4852 u78 78),Z935,Z935⟩,⟨Z1865,Z5746,Z1865,Z1865⟩,⟨(R u117 Z2747 117),Z6846,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3696,Z7591,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z4000 u32 32) u78 78) u96 96),Z7821,(R u1 Z176 1)⟩,⟨Z1129,(R (R Z5245 u32 32) u96 96),Z1129,Z1129⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6162,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z3012 57),Z7080,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4433 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u90 Z1340 90) u122 122),(R (R Z5515 u32 32) u96 96),(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨(R u111 Z2429 111),Z6450,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨(R u111 Z3257 111),(R (R Z7253 u46 46) u110 110),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨Z666,Z4732,Z666,Z666⟩,⟨Z1712,(R (R Z5627 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2660,Z6737,Z2660,Z2660⟩,⟨Z3534,Z7442,Z3534,Z3534⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z4885 u78 78) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1919,Z5836,Z1919,Z1919⟩,⟨(R u53 Z2763 53),Z6888,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3758,(R (R Z7639 u46 46) u110 110),Z3758,Z3758⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32705 ok32705)
