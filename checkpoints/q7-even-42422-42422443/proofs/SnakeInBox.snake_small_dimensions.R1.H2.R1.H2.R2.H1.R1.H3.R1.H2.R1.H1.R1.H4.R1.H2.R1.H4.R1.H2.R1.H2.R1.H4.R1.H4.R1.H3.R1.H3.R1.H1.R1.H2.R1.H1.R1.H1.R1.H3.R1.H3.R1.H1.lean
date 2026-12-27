import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s30637 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490125) (lf 8560117990604973473806) (lf 90117)) (node (lf 1433771) (lf 1080981567373705302) (lf 1433771) (lf 1433771)) (node (lf 121509793849485) (lf 9298086853637220974644) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958115) (lf 9371981940512506298464) (lf 1958115) (lf 1958115))) (node (node (lf 1384593) (lf 3473785) (lf 120956345647126) (lf 1384593)) (node (lf 16174686353) (lf 98959670804508) (lf 16174686353) (lf 16174686353)) (node (lf 8855446076609906966728) (lf 117653516222518) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 958563) (lf 1022431474689376278) (lf 958563) (lf 958563))) (node (node (lf 7748434236364146507923) (lf 1026916381478387758) (lf 96768163708966) (lf 7748434236364146507923)) (node (lf 12416622761) (lf 1117010363385823260) (lf 12416622761) (lf 12416622761)) (node (lf 123709622509721) (lf 136351925076026) (lf 123709622509721) (lf 123709622509721)) (node (lf 13872496543863466033208) (lf 16845766704) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14899429526) (lf 1008908577555300357) (lf 990910678431367236) (lf 14899429526)) (node (lf 125907840344261) (lf 9150512897748741242926) (lf 125907840344261) (lf 125907840344261)) (node (lf 8707908163813707907236) (lf 14362001492) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3293455) (lf 990869992742436876) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1204363) (lf 3473751) (lf 675621310113693716) (lf 1204363)) (node (lf 12685025421) (lf 16912449541) (lf 12685025421) (lf 12685025421)) (node (lf 12322920481182758551622) (lf 9371909858729212428340) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16175177957) (lf 9372063008604333998182) (lf 16175177957) (lf 16175177957))) (node (node (lf 11476885643) (lf 3473791) (lf 120956614082586) (lf 11476885643)) (node (lf 31339638579221) (lf 5637586972) (lf 31339638579221) (lf 31339638579221)) (node (lf 12544308436063486623812) (lf 15435874358) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023635) (lf 15234973722) (lf 2023635) (lf 2023635))) (node (node (lf 10256632912558071889926) (lf 98961684070405) (lf 103365904662576) (lf 10256632912558071889926)) (node (lf 103916399583387) (lf 1117018059967332380) (lf 103916399583387) (lf 103916399583387)) (node (lf 16913244364) (lf 963882476215369804) (lf 16913244364) (lf 16913244364)) (node (lf 1024123) (lf 1022435875286089788) (lf 1024123) (lf 1024123))) (node (node (lf 12013854883) (lf 1008918475777507404) (lf 14899937368) (lf 12013854883)) (node (lf 127007486173379) (lf 9371909855430677545006) (lf 127007486173379) (lf 127007486173379)) (node (lf 1908841) (lf 1117024657037197396) (lf 1908841) (lf 1908841)) (node (lf 3211553) (lf 84671790792716) (lf 3211553) (lf 3211553)))) (node (node (node (lf 188423) (lf 3506533) (lf 90169885884436) (lf 188423)) (node (lf 34637904994319) (lf 1080989262411497479) (lf 34637904994319) (lf 34637904994319)) (node (lf 8191291231262545068174) (lf 9371972909123995729972) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449927759) (lf 124809334849548) (lf 7449927759) (lf 7449927759))) (node (node (lf 1187857) (lf 117656804573212) (lf 936845484885409824) (lf 1187857)) (node (lf 134702591025317) (lf 1116994970222805020) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441748119) (lf 1144046255204073526) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566517) (lf 1022420480512458788) (lf 8389566517) (lf 8389566517))) (node (node (lf 5972959257) (lf 1116991671687872519) (lf 107764488110136) (lf 5972959257)) (node (lf 16980091067) (lf 98967723868206) (lf 16980091067) (lf 16980091067)) (node (lf 193520556769312) (lf 9298194953222417596492) (lf 193520556769312) (lf 193520556769312)) (node (lf 9335178535360133824700) (lf 1022431477910601798) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 56628540203047) (lf 1026933973664432206) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973352521) (lf 9298194936729743179822) (lf 5973352521) (lf 5973352521)) (node (lf 136905372803303) (lf 9150621006130030886998) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260721) (lf 120955674804236) (lf 3260721) (lf 3260721)))) (node (node (node (lf 204817) (lf 3375473) (lf 7969876226739257507860) (lf 204817)) (node (lf 1071952929991475342) (lf 1135039055815114757) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 114912858317001) (lf 1116994970222805046) (lf 114912858317001) (lf 114912858317001)) (node (lf 1974385) (lf 1022418280415428628) (lf 1974385) (lf 1974385))) (node (node (lf 14027202705) (lf 138547525812252) (lf 7674593222366639472676) (lf 14027202705)) (node (lf 30239992635415) (lf 1117005965339246620) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348821) (lf 1026922976333430842) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523800679) (lf 1022431475763118118) (lf 8523800679) (lf 8523800679))) (node (node (lf 18143888236565) (lf 126452763508790) (lf 127555966140476) (lf 18143888236565)) (node (lf 4765294659) (lf 7896044228741662457902) (lf 4765294659) (lf 4765294659)) (node (lf 1876195) (lf 9298122896727891165262) (lf 1876195) (lf 1876195)) (node (lf 3514795) (lf 122060287205464) (lf 3514795) (lf 3514795))) (node (node (lf 7046766629) (lf 131950321729620) (lf 7046766629) (lf 7046766629)) (node (lf 5302214667) (lf 837768492375031860) (lf 5302214667) (lf 5302214667)) (node (lf 9150666052578913616040) (lf 139653278580836) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3391803) (lf 82472901722126) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548875) (lf 3260753) (lf 103363622961166) (lf 548875)) (node (lf 11745452195) (lf 1144031962157006934) (lf 11745452195) (lf 11745452195)) (node (lf 121510062301325) (lf 1026919677798547508) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859787) (lf 9372081019704308629600) (lf 1859787) (lf 1859787))) (node (node (lf 1646761) (lf 3219847) (lf 990895282181341206) (lf 1646761)) (node (lf 3691421747) (lf 963869282075574300) (lf 3691421747) (lf 3691421747)) (node (lf 8855446076609906933904) (lf 131948912214070) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 974931) (lf 1044959918186889238) (lf 974931) (lf 974931))) (node (node (lf 46732801187861) (lf 1116988374025961518) (lf 103365233573926) (lf 46732801187861)) (node (lf 136901614280857) (lf 15435874332) (lf 136901614280857) (lf 136901614280857)) (node (lf 136904298930329) (lf 8855446063959214129210) (lf 136904298930329) (lf 136904298930329)) (node (lf 136905775456441) (lf 1022431476971077688) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 53328528777233) (lf 1080966172666970117) (lf 8560226107782356140102) (lf 53328528777233)) (node (lf 1026932878448541828) (lf 1026916379263664174) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 57731273252903) (lf 15435874388) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293461) (lf 6051198665889813790732) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597587) (lf 3227993) (lf 6936669407425293664276) (lf 1597587)) (node (lf 15906152589) (lf 17046683653) (lf 15906152589) (lf 15906152589)) (node (lf 114912858300615) (lf 131953475846196) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980484325) (lf 1022395190134030348) (lf 16980484325) (lf 16980484325))) (node (node (lf 9887797112474236461060) (lf 95666437472284) (lf 96767358402586) (lf 9887797112474236461060)) (node (lf 33538661720085) (lf 131948911968284) (lf 33538661720085) (lf 33538661720085)) (node (lf 12544308434414017740820) (lf 17046683702) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056371) (lf 124807186710560) (lf 2056371) (lf 2056371))) (node (node (lf 14429659287) (lf 12080021509) (lf 990899681972748336) (lf 14429659287)) (node (lf 9224218816401005428890) (lf 1117019159478976540) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101321431) (lf 1135019264605585484) (lf 15101321431) (lf 15101321431)) (node (lf 2089211) (lf 12617277500) (lf 2089211) (lf 2089211))) (node (node (lf 55528894308389) (lf 1117004865827602437) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486430125394151096454) (lf 131953073193006) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454243913) (lf 1144052852273938516) (lf 62129454243913) (lf 62129454243913)) (node (lf 3195173) (lf 936825693675978764) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1237127) (lf 3424615) (lf 96766955749396) (lf 1237127)) (node (lf 91277957943850287122169894) (lf 1135032458745249797) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8781650092016033906830) (lf 9371981916323250487348) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449731119) (lf 15234859020) (lf 7449731119) (lf 7449731119))) (node (node (lf 5435957263) (lf 123151744991237) (lf 120958896013344) (lf 5435957263)) (node (lf 6936804533563976614036) (lf 112155823800348) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441649815) (lf 8265060181606887161914) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980582645) (lf 1022435873675477028) (lf 16980582645) (lf 16980582645))) (node (node (lf 12416393365) (lf 1144013269854748679) (lf 122058407657532) (lf 12416393365)) (node (lf 34638576148527) (lf 9297969756748374245422) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025212113) (lf 963883575726997582) (lf 123710025212113) (lf 123710025212113)) (node (lf 1720444884832075838) (lf 1044959921408114758) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 783718705347707014) (lf 1135020364117164037) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14027399367) (lf 9298276001523035996206) (lf 14027399367) (lf 14027399367)) (node (lf 136904835915945) (lf 9298276023513268551766) (lf 136904835915945) (lf 136904835915945)) (node (lf 3424565) (lf 990900779068473356) (lf 3424565) (lf 3424565)))) (node (node (node (lf 598041) (lf 3482023) (lf 8560181044298291658772) (lf 598041)) (node (lf 11216124826914795094032) (lf 1135043453861691397) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 123709085573321) (lf 13690830902) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577312605488510795824) (lf 1022431474555158548) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1812127763) (lf 95666437537838) (lf 999900283352317988) (lf 1812127763)) (node (lf 93696104703966975552176150) (lf 688156) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332287348761) (lf 1135009369000935482) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986798647) (lf 138003608813606) (lf 7986798647) (lf 7986798647))) (node (node (lf 33537051025429) (lf 136348368306230) (lf 13959299134) (lf 33537051025429)) (node (lf 14161584323) (lf 9150422825756193669166) (lf 14161584323) (lf 14161584323)) (node (lf 1876069) (lf 126457662455886) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 16846094424) (lf 3211529) (lf 3211529))) (node (node (lf 11342766245) (lf 138546787287045) (lf 11342766245) (lf 11342766245)) (node (lf 13893198019) (lf 9297996781644673400884) (lf 13893198019) (lf 13893198019)) (node (lf 892971) (lf 139653412798566) (lf 892971) (lf 892971)) (node (lf 3244351) (lf 120955808776206) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375445) (lf 8560172033800502018062) (lf 77978150488493595035746308)) (node (lf 11879669925) (lf 15436128358) (lf 11879669925) (lf 11879669925)) (node (lf 8117504253868195217548) (lf 1144013269855010868) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9224444023323630321834) (lf 9298240002412830916708) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1812045835) (lf 3441021) (lf 108861718052886) (lf 1812045835)) (node (lf 3959840803) (lf 1035926877187244060) (lf 3959840803) (lf 3959840803)) (node (lf 5839151171) (lf 1008923970718318646) (lf 5839151171) (lf 5839151171)) (node (lf 111830139851395718072385586) (lf 124804904779802) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 83418980840616371656237060) (lf 1144009971924451374) (lf 8560172046994641551398) (lf 83418980840616371656237060)) (node (lf 1531963) (lf 17046683676) (lf 1531963) (lf 1531963)) (node (lf 1117012018962432152) (lf 9298194943326812946490) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 136905641107641) (lf 1044959920468590648) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1297089471455658000) (lf 1135009369000722437) (lf 14899789894) (lf 1297089471455658000)) (node (lf 56630687948871) (lf 1135002771931168814) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608413863) (lf 17046683732) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227927) (lf 7231790286609372577804) (lf 3227927) (lf 3227927)))) (node (node (node (lf 172037) (lf 3408225) (lf 846758097832902676) (lf 172037)) (node (lf 1062952877965000844) (lf 1026943869403299936) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 114912858267791) (lf 8412724202890844700724) (lf 114912858267791) (lf 114912858267791)) (node (lf 2072813) (lf 124803965255692) (lf 2072813) (lf 2072813))) (node (node (lf 1171471) (lf 112155286536197) (lf 108861986488346) (lf 1171471)) (node (lf 93091568025196665124454420) (lf 918836583665713180) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48934106587159) (lf 1135030259721961526) (lf 48934106587159) (lf 48934106587159)) (node (lf 9224480056518695862450) (lf 15235514400) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1677910037) (lf 1026919677798285317) (lf 114361021104176) (lf 1677910037)) (node (lf 68723570860085) (lf 1135039055815114780) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699579599) (lf 131955086458956) (lf 140202699579599) (lf 140202699579599)) (node (lf 14020088513050675347516) (lf 124808529051710) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12148056227) (lf 1144026464464650316) (lf 12148056227) (lf 12148056227)) (node (lf 1646665) (lf 8412724199592309817390) (lf 1646665) (lf 1646665)) (node (lf 66527500738601) (lf 131955757547606) (lf 66527500738601) (lf 66527500738601)) (node (lf 3227943) (lf 990883186882166796) (lf 3227943) (lf 3227943)))) (node (node (node (lf 139271) (lf 3228009) (lf 101165002326036) (lf 139271)) (node (lf 97318524510351) (lf 1144039658738401380) (lf 97318524510351) (lf 97318524510351)) (node (lf 62128917192783) (lf 9372080995515052818484) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194287) (lf 1022435872199081998) (lf 16175194287) (lf 16175194287))) (node (node (lf 3288604689) (lf 126452763508764) (lf 13153894432) (lf 3288604689)) (node (lf 9002857884217955877012) (lf 1080976068271767580) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804653068439) (lf 113262180548666) (lf 135804653068439) (lf 135804653068439)) (node (lf 16980549813) (lf 15235055652) (lf 16980549813) (lf 16980549813))) (node (node (lf 1269787) (lf 113254932594695) (lf 108864268189756) (lf 1269787)) (node (lf 1432179320012849198) (lf 963865983540707374) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 123709958095064) (lf 1080977167783460942) (lf 123709958095064) (lf 123709958095064)) (node (lf 140204511772894) (lf 124809335406672) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 1035923583015338118) (lf 117653516222471) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14564270277) (lf 927840484519755828) (lf 14564270277) (lf 14564270277)) (node (lf 136904835899561) (lf 126458870415456) (lf 136904835899561) (lf 136904835899561)) (node (lf 3408183) (lf 118756651761676) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1253511) (lf 3424627) (lf 8560262109091584475156) (lf 1253511)) (node (lf 16174686383) (lf 1144052852743716988) (lf 16174686383) (lf 16174686383)) (node (lf 132505178595473) (lf 963883575726948406) (lf 132505178595473) (lf 132505178595473)) (node (lf 132506789224625) (lf 124809469132820) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10403094675) (lf 927837189676056622) (lf 11006361636) (lf 10403094675)) (node (lf 66524279136309) (lf 131948912214044) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526963769417) (lf 8855401027962940342330) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712130775) (lf 11141079078) (lf 16712130775) (lf 16712130775))) (node (node (lf 33537319477261) (lf 139646903238710) (lf 1802302) (lf 33537319477261)) (node (lf 1613893) (lf 112161863598126) (lf 1613893) (lf 1613893)) (node (lf 107598382910851810972958756) (lf 139651802185806) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3326217) (lf 2056412) (lf 3326217) (lf 3326217))) (node (node (lf 11879653541) (lf 139647037456468) (lf 11879653541) (lf 11879653541)) (node (lf 44535388872717) (lf 112162266251316) (lf 44535388872717) (lf 44535388872717)) (node (lf 811051) (lf 138555109113976) (lf 811051) (lf 811051)) (node (lf 3195205) (lf 7305658328797149446158) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597573) (lf 3490133) (lf 118756785979406) (lf 1597573)) (node (lf 12684976269) (lf 16643981317) (lf 12684976269) (lf 12684976269)) (node (lf 8707854109071898083468) (lf 8486466143189543338036) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584194637) (lf 9372081021903331885156) (lf 7584194637) (lf 7584194637))) (node (node (lf 10403029131) (lf 3359103) (lf 14765178902) (lf 10403029131)) (node (lf 12550824099) (lf 1144013269854748700) (lf 12550824099) (lf 12550824099)) (node (lf 48933972369477) (lf 1135024762163740726) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007251) (lf 1022431474957811738) (lf 2007251) (lf 2007251))) (node (node (lf 98966046916740) (lf 837768495663366196) (lf 14765309990) (lf 98966046916740)) (node (lf 94905178124558541550600218) (lf 1135030259721961500) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138553499295948) (lf 9372080998813587701818) (lf 138553499295948) (lf 138553499295948)) (node (lf 1121531563521802424) (lf 124807186726972) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 11208532131) (lf 112159112200268) (lf 14899871824) (lf 11208532131)) (node (lf 118210990497987) (lf 8486466139891008454702) (lf 118210990497987) (lf 118210990497987)) (node (lf 9076870068535266394278) (lf 1135032458745249876) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162395) (lf 82472767504396) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1220741) (lf 3375461) (lf 9932374036) (lf 1220741)) (node (lf 26941189349415) (lf 1144037459580928096) (lf 26941189349415) (lf 26941189349415)) (node (lf 122609439695047) (lf 8486529193584326639668) (lf 122609439695047) (lf 122609439695047)) (node (lf 8523751535) (lf 1022420478901846028) (lf 8523751535) (lf 8523751535))) (node (node (lf 13892722831) (lf 8926167068) (lf 14765211674) (lf 13892722831)) (node (lf 103916265447589) (lf 12482723868) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511405016791359471638) (lf 1080990361923141686) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8121131093) (lf 1859616) (lf 8121131093) (lf 8121131093))) (node (node (lf 2214797333) (lf 1080962874132037637) (lf 127555160834096) (lf 2214797333)) (node (lf 1548475) (lf 1144052852273938460) (lf 1548475) (lf 1548475)) (node (lf 1144037465621446862) (lf 8412724216084984234060) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 1711436585663037500) (lf 1859646) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 8412526037914533249156) (lf 13825064965) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047028807) (lf 9371954891426951331886) (lf 7047028807) (lf 7047028807)) (node (lf 108807751456828358694338600) (lf 8486511197877514797142) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440943) (lf 96766418878476) (lf 3440943) (lf 3440943)))) (node (node (node (lf 139269) (lf 3359083) (lf 103364025614356) (lf 139269)) (node (lf 1071953480082866342) (lf 1135033558861054054) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 62128917192721) (lf 963872580610506806) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114718415) (lf 1022401787740766228) (lf 17114718415) (lf 17114718415))) (node (node (lf 11879456911) (lf 136348368306204) (lf 14496235552) (lf 11879456911)) (node (lf 34638441930791) (lf 113255335444508) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076770979996205891734) (lf 9298086856935755857978) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523817079) (lf 124805710331942) (lf 8523817079) (lf 8523817079))) (node (node (lf 1270030489893355530) (lf 117653515976711) (lf 999917877149237308) (lf 1270030489893355530)) (node (lf 1540280) (lf 1116988373153005614) (lf 1540280) (lf 1540280)) (node (lf 827491) (lf 8412679181188222074958) (lf 827491) (lf 827491)) (node (lf 3195139) (lf 15235416144) (lf 3195139) (lf 3195139))) (node (node (lf 3825541159) (lf 125351037140999) (lf 3825541159) (lf 3825541159)) (node (lf 15638143177) (lf 1080962874132054068) (lf 15638143177) (lf 15638143177)) (node (lf 9150666052579048063144) (lf 139653010145376) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3211577) (lf 127552744914956) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1253509) (lf 3375481) (lf 1044957169273602068) (lf 1253509)) (node (lf 1450153) (lf 1008901980485435420) (lf 1450153) (lf 1450153)) (node (lf 123709085556881) (lf 1080977167783411766) (lf 123709085556881) (lf 123709085556881)) (node (lf 1085498367919390896) (lf 124804636344342) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12013723795) (lf 963865986829303854) (lf 118758262374436) (lf 12013723795)) (node (lf 66524279119897) (lf 14362001436) (lf 66524279119897) (lf 66524279119897)) (node (lf 103972048137830297584074776) (lf 123157785346106) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2039929) (lf 124809335144496) (lf 2039929) (lf 2039929))) (node (node (lf 14966546575) (lf 927843786745823290) (lf 8560181070686570725444) (lf 14966546575)) (node (lf 97926681079912863791333380) (lf 7896134300734210031662) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108474179749) (lf 9298194954321929224270) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162383) (lf 15571116136) (lf 3162383) (lf 3162383))) (node (node (lf 15637815465) (lf 1008923973335646294) (lf 15637815465) (lf 15637815465)) (node (lf 12249124496039062568972) (lf 9371864822732938641460) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1941731) (lf 8855464099248444571744) (lf 1941731) (lf 1941731)) (node (lf 3211591) (lf 91268994875406) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 90119) (lf 3440975) (lf 101164599672846) (lf 90119)) (node (lf 1400995) (lf 1117010363385823237) (lf 1400995) (lf 1400995)) (node (lf 121510062301381) (lf 963869282075836468) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056431) (lf 9298240000213807661152) (lf 2056431) (lf 2056431))) (node (node (lf 1646737) (lf 3506553) (lf 10066591766) (lf 1646737)) (node (lf 16174686377) (lf 837768490630152220) (lf 16174686377) (lf 16174686377)) (node (lf 8265082710607389065360) (lf 688182) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 958547) (lf 1022435872735952918) (lf 958547) (lf 958547))) (node (node (lf 1220629) (lf 1035923580733145134) (lf 999900283486535718) (lf 1220629)) (node (lf 12416622745) (lf 1144031961552699420) (lf 12416622745) (lf 12416622745)) (node (lf 136903762043081) (lf 138550948364346) (lf 136903762043081) (lf 136903762043081)) (node (lf 113643491687329514818043960) (lf 1022420481854636088) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14899429518) (lf 1026922976333217797) (lf 14765555780) (lf 14899429518)) (node (lf 918844288368394372) (lf 9371873826633658515502) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9003056068993060733092) (lf 1144031961552699476) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178773) (lf 78074720927756) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335435) (lf 3490135) (lf 6789077440436839301140) (lf 1335435)) (node (lf 15906349233) (lf 16912523388) (lf 15906349233) (lf 15906349233)) (node (lf 100949364581849158054887438) (lf 123157382692916) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16980517101) (lf 9372081023002843512934) (lf 16980517101) (lf 16980517101))) (node (node (lf 13624369291) (lf 3506559) (lf 10335027226) (lf 13624369291)) (node (lf 33538930286629) (lf 117653515976732) (lf 33538930286629) (lf 33538930286629)) (node (lf 12544182333624451366932) (lf 16107044918) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2023603) (lf 124805575901216) (lf 2023603) (lf 2023603))) (node (node (lf 10256777027746147745798) (lf 98964972666932) (lf 120958090723376) (lf 10256777027746147745798)) (node (lf 1126003273486450858) (lf 1135032458745249820) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 138553499295948) (lf 13690896460) (lf 138553499295948) (lf 138553499295948)) (node (lf 1040507) (lf 124809335242812) (lf 1040507) (lf 1040507))) (node (node (lf 8338730055520019054755) (lf 1026932874152804428) (lf 1818844) (lf 8338730055520019054755)) (node (lf 127008023044291) (lf 123156980039726) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454243941) (lf 1135039055815114836) (lf 62129454243941) (lf 62129454243941)) (node (lf 3244321) (lf 792710503452639244) (lf 3244321) (lf 3244321)))) (node (node (node (lf 319495) (lf 3539301) (lf 990883187419037716) (lf 319495)) (node (lf 25841409253391) (lf 1080989263955099748) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781587041621250719886) (lf 8855473082258443518004) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7449927727) (lf 138003474382860) (lf 7449927727) (lf 7449927727))) (node (node (lf 1140973581) (lf 229381) (lf 120958090608672) (lf 1140973581)) (node (lf 134702591025301) (lf 1135009369000722460) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610110881991) (lf 1144050653250650166) (lf 122610110881991) (lf 122610110881991)) (node (lf 7852564565) (lf 1022424878559035428) (lf 7852564565) (lf 7852564565))) (node (node (lf 10268893333) (lf 1135006070465789957) (lf 14765457464) (lf 10268893333)) (node (lf 1548469) (lf 8264952088618760306734) (lf 1548469) (lf 1548469)) (node (lf 193520556703776) (lf 9372026965513663807564) (lf 193520556703776) (lf 193520556703776)) (node (lf 1720444884832141422) (lf 1022435875957178438) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 88858040197222780681601030) (lf 1035941172919189582) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047094345) (lf 9371981913024715604014) (lf 7047094345) (lf 7047094345)) (node (lf 132506789404873) (lf 9298194958719975735382) (lf 132506789404873) (lf 132506789404873)) (node (lf 3309873) (lf 9395748876) (lf 3309873) (lf 3309873)))) (node (node (node (lf 335889) (lf 3408241) (lf 990899680093700116) (lf 335889)) (node (lf 1450033) (lf 1135039056419192944) (lf 1450033) (lf 1450033)) (node (lf 123709085573325) (lf 1135009369000722486) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129454063665) (lf 1022420479438716948) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1204243) (lf 139646903238684) (lf 7674638258362913259556) (lf 1204243)) (node (lf 34638307581975) (lf 1135020364117164060) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882133) (lf 1035930175722389562) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523800663) (lf 1022435873809694758) (lf 8523800663) (lf 8523800663))) (node (node (lf 18143888236557) (lf 131948911968261) (lf 120959567183934) (lf 18143888236557)) (node (lf 5570601027) (lf 102266258800686) (lf 5570601027) (lf 5570601027)) (node (lf 1892579) (lf 9371909873022863589454) (lf 1892579) (lf 1892579)) (node (lf 3547567) (lf 1044959922616074328) (lf 3547567) (lf 3547567))) (node (node (lf 3825606697) (lf 131950455947348) (lf 3825606697) (lf 3825606697)) (node (lf 13893214411) (lf 102266661453876) (lf 13893214411) (lf 13893214411)) (node (lf 909421) (lf 131956831289446) (lf 909421) (lf 909421)) (node (lf 3440955) (lf 84671925010446) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 286739) (lf 3293521) (lf 120955809021966) (lf 286739)) (node (lf 12550791339) (lf 15033491552) (lf 12550791339) (lf 12550791339)) (node (lf 130306155323533) (lf 1080962874132299828) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859755) (lf 9150621013826612281444) (lf 1859755) (lf 1859755))) (node (node (lf 7379454317793767374980) (lf 3375485) (lf 103364159832086) (lf 7379454317793767374980)) (node (lf 3959857203) (lf 12080021532) (lf 3959857203) (lf 3959857203)) (node (lf 8855446076609772716176) (lf 138546787287094) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 974899) (lf 10067140630) (lf 974899) (lf 974899))) (node (node (lf 83417800140907063963435012) (lf 1135002771930857477) (lf 120957419634726) (lf 83417800140907063963435012)) (node (lf 16711622825) (lf 16107044892) (lf 16711622825) (lf 16711622825)) (node (lf 1117015867454570696) (lf 9298167921729048674362) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136905775325369) (lf 1022435875017654328) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1297054836503805968) (lf 1080966174076698682) (lf 114362497499206) (lf 1297054836503805968)) (node (lf 1026932878649892996) (lf 1035923578652622894) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 108203214782563847118798918) (lf 16107044948) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3326229) (lf 6789068428839538032652) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597603) (lf 3277145) (lf 990876590349172756) (lf 1597603)) (node (lf 846773498378748044) (lf 17046741118) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 122609573945547) (lf 136351522422836) (lf 122609573945547) (lf 122609573945547)) (node (lf 15906676941) (lf 1022398488668962828) (lf 15906676941) (lf 15906676941))) (node (node (lf 13758472331) (lf 98959536390149) (lf 990895282449776666) (lf 13758472331)) (node (lf 93091568025198314593337380) (lf 136347495350300) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308436063486509076) (lf 1026943867054456886) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1859795) (lf 124807857881120) (lf 1859795) (lf 1859795))) (node (node (lf 14429642899) (lf 12080685108) (lf 107763951239216) (lf 14429642899)) (node (lf 1126002723126591642) (lf 1135033558256893980) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 140202833862863) (lf 1144026463994544204) (lf 140202833862863) (lf 140202833862863)) (node (lf 2056379) (lf 15235252284) (lf 2056379) (lf 2056379))) (node (node (lf 10773132748219717271556) (lf 1117004866700378188) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8486466154191170060422) (lf 136351119769646) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642341) (lf 123159664394326) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260709) (lf 120955674558476) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1368199) (lf 3457383) (lf 6936804515414115024916) (lf 1368199)) (node (lf 91277957943850287122169870) (lf 1135032459349426276) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1712209) (lf 9150666023434607001652) (lf 1712209) (lf 1712209)) (node (lf 16175194343) (lf 1022398488803180558) (lf 16175194343) (lf 16175194343))) (node (node (lf 2214731789) (lf 125351036682245) (lf 12616957984) (lf 2214731789)) (node (lf 9002857885867424759972) (lf 13690830876) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415255) (lf 9298077849736501100602) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712114405) (lf 124809335046180) (lf 16712114405) (lf 16712114405))) (node (node (lf 14563877013) (lf 102258474139653) (lf 12616974396) (lf 14563877013)) (node (lf 69823216705591) (lf 9371756733043346669614) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025179345) (lf 13825114190) (lf 123710025179345) (lf 123710025179345)) (node (lf 14093884496544902529086) (lf 15235334214) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8486285992611741450374) (lf 1135020364721520718) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564270279) (lf 9372062977818008420398) (lf 14564270279) (lf 14564270279)) (node (lf 136905372803301) (lf 9372062999808240975958) (lf 136905372803301) (lf 136905372803301)) (node (lf 3473717) (lf 108861046964236) (lf 3473717) (lf 3473717)))) (node (node (node (lf 79791760605869320014184452) (lf 3506545) (lf 108861583835156) (lf 79791760605869320014184452)) (node (lf 1369155862660448272) (lf 1135043454465704056) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 132505178595529) (lf 1135019264605519926) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192074449) (lf 1022435872601735188) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5570224147) (lf 95666571755566) (lf 101166076067876) (lf 5570224147)) (node (lf 93696104730988573316399126) (lf 123151745450012) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66526963769429) (lf 1144016568389894202) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986667575) (lf 1044959919260631078) (lf 7986667575) (lf 7986667575))) (node (node (lf 33537051025421) (lf 138546787041285) (lf 120960775290942) (lf 33537051025421)) (node (lf 13624729795) (lf 9297996778346138517550) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 131955220676686) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227913) (lf 15235530972) (lf 3227913) (lf 3227913))) (node (node (lf 11879653543) (lf 138547391594580) (lf 11879653543) (lf 11879653543)) (node (lf 13893197963) (lf 9371783757939645825076) (lf 13893197963) (lf 13893197963)) (node (lf 909411) (lf 136355548954736) (lf 909411) (lf 909411)) (node (lf 3350935) (lf 9529720846) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3391829) (lf 107761669537806) (lf 1138821)) (node (lf 12685025451) (lf 15435874311) (lf 12685025451) (lf 12685025451)) (node (lf 8707800064226900869260) (lf 117659824472116) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941613) (lf 9372026978707803340900) (lf 1941613) (lf 1941613))) (node (node (lf 1812062219) (lf 3473789) (lf 114359276273686) (lf 1812062219)) (node (lf 12550840499) (lf 1080962874132037660) (lf 12550840499) (lf 12550840499)) (node (lf 12470386349580669698066) (lf 1035945568885194806) (lf 12470386349580669698066) (lf 12470386349580669698066)) (node (lf 2023669) (lf 1022418280818081818) (lf 2023669) (lf 2023669))) (node (node (lf 810731505810817156) (lf 98959670804485) (lf 108862791794726) (lf 810731505810817156)) (node (lf 34638710399003) (lf 1026943867054456860) (lf 34638710399003) (lf 34638710399003)) (node (lf 9150593986187843141784) (lf 9298239979323086733370) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 136904835801273) (lf 12348842040) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1297089471455625232) (lf 1135009369605242938) (lf 127556637229126) (lf 1297089471455625232)) (node (lf 98530627489893313900199942) (lf 1144009971320127534) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143297191) (lf 1135030259721961556) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277079) (lf 990873291277369356) (lf 3277079) (lf 3277079)))) (node (node (node (lf 303109) (lf 3440993) (lf 81368021467156) (lf 303109)) (node (lf 1062952877562298508) (lf 1035951068658057312) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 131406606508239) (lf 8855446060660679245876) (lf 131406606508239) (lf 131406606508239)) (node (lf 1941709) (lf 1022407284762116108) (lf 1941709) (lf 1941709))) (node (node (lf 9961448974183116652550) (lf 112159112134684) (lf 990906277566218266) (lf 9961448974183116652550)) (node (lf 101716973740197) (lf 927843783054671900) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106488855) (lf 1144037459110920246) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007157) (lf 15235530784) (lf 2007157) (lf 2007157))) (node (node (lf 2214797335) (lf 1026919680013271092) (lf 118759067680816) (lf 2214797335)) (node (lf 68723570860061) (lf 1144046255204073500) (lf 68723570860061) (lf 68723570860061)) (node (lf 14967038159) (lf 136353133035596) (lf 14967038159) (lf 14967038159)) (node (lf 1711436586065756220) (lf 15235514430) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 12148088997) (lf 113258623828046) (lf 12148088997) (lf 12148088997)) (node (lf 4899528773) (lf 8486511175887282241582) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642313) (lf 136353804124246) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260711) (lf 91268860657676) (lf 3260711) (lf 3260711)))) (node (node (node (lf 204807) (lf 3260777) (lf 846758097967349780) (lf 204807)) (node (lf 97318524477583) (lf 1080990363332509798) (lf 97318524477583) (lf 97318524477583)) (node (lf 53331750412305) (lf 918836583665713206) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114718439) (lf 138003608616974) (lf 17114718439) (lf 17114718439))) (node (node (lf 5436088337) (lf 126452897726492) (lf 13288128544) (lf 5436088337)) (node (lf 9002857885867424645268) (lf 1117004865827602460) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571270) (lf 8265069188806141919290) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443547829) (lf 1022413883576811558) (lf 16443547829) (lf 16443547829))) (node (node (lf 32437539397651) (lf 113258757996598) (lf 990906279847919676) (lf 32437539397651)) (node (lf 12685090993) (lf 11677384750) (lf 12685090993) (lf 12685090993)) (node (lf 123709958095056) (lf 1117005965339295822) (lf 123709958095056) (lf 123709958095056)) (node (lf 140204511707358) (lf 124809469624400) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 1384489) (lf 688133) (lf 1384489) (lf 1384489)) (node (lf 15638012101) (lf 12080037940) (lf 15638012101) (lf 15638012101)) (node (lf 136905372803273) (lf 131956428636256) (lf 136905372803273) (lf 136905372803273)) (node (lf 3424567) (lf 1044956069225103372) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1384583) (lf 3506547) (lf 118757188632596) (lf 1384583)) (node (lf 11879702697) (lf 95661135872028) (lf 11879702697) (lf 11879702697)) (node (lf 123709085556937) (lf 13825065014) (lf 123709085556937) (lf 123709085556937)) (node (lf 1085498367919587536) (lf 1044959918052671508) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12013707411) (lf 95663149137925) (lf 990899681167441956) (lf 12013707411)) (node (lf 66524279136297) (lf 136347495596060) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526963769369) (lf 9150548933142830039098) (lf 66526963769369) (lf 66526963769369)) (node (lf 17114783975) (lf 16845684774) (lf 17114783975) (lf 17114783975))) (node (node (lf 33537050976269) (lf 139647037456438) (lf 1818686) (lf 33537050976269)) (node (lf 55531042054213) (lf 8265060175009817395246) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678058756990325784612) (lf 8412724217184495861838) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3195149) (lf 127558584352872) (lf 3195149) (lf 3195149))) (node (node (lf 12416524453) (lf 14362001413) (lf 12416524453) (lf 12416524453)) (node (lf 12249124497688531386436) (lf 8265060178308352278580) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 614443) (lf 139654620758136) (lf 614443) (lf 614443)) (node (lf 3293509) (lf 7674593210272011567118) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 14765113358) (lf 1138823)) (node (lf 12685025445) (lf 16644087928) (lf 12685025445) (lf 12685025445)) (node (lf 1695823) (lf 8855401024664405458996) (lf 1695823) (lf 1695823)) (node (lf 8389501029) (lf 9298240003512342544486) (lf 8389501029) (lf 8389501029))) (node (node (lf 11476770955) (lf 3383707) (lf 14899396630) (lf 11476770955)) (node (lf 12550824083) (lf 102258474139676) (lf 12550824083) (lf 12550824083)) (node (lf 48933972369429) (lf 1144031961552699446) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007219) (lf 1022435873004388378) (lf 2007219) (lf 2007219))) (node (node (lf 98966248267908) (lf 918833285130780677) (lf 14899527718) (lf 98966248267908)) (node (lf 94905178115550791936065562) (lf 1144037459110920220) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15034196172) (lf 7896134317226884448332) (lf 15034196172) (lf 15034196172)) (node (lf 9187586568371679461560) (lf 1022425979681292348) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 11476967587) (lf 963882479369502796) (lf 127557308317776) (lf 11476967587)) (node (lf 118211393167559) (lf 8855401021365870575662) (lf 118211393167559) (lf 118211393167559)) (node (lf 8781695141208057757862) (lf 1144039658134208596) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3195163) (lf 693631310576697356) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1351813) (lf 3391845) (lf 7231862348601457147924) (lf 1351813)) (node (lf 26941189349391) (lf 1035953267547095140) (lf 26941189349391) (lf 26941189349391)) (node (lf 131406606491847) (lf 8855464075059188760628) (lf 131406606491847) (lf 131406606491847)) (node (lf 7584211023) (lf 1022425976460066828) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892706443) (lf 5637373959) (lf 127553684439066) (lf 13892706443)) (node (lf 103916265447573) (lf 1008908577555300380) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104419557713690646) (lf 1135033558256894006) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 8121131061) (lf 1022408385884373028) (lf 8121131061) (lf 8121131061))) (node (node (lf 3825410069) (lf 1080962875541815348) (lf 990895284463042616) (lf 3825410069)) (node (lf 16980091067) (lf 6862999539014284247086) (lf 16980091067) (lf 16980091067)) (node (lf 1843297) (lf 9298167931624653324364) (lf 1843297) (lf 1843297)) (node (lf 1139548161054703836) (lf 1022431477776384068) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1368103) (lf 13825515598) (lf 1368103) (lf 1368103)) (node (lf 5436416069) (lf 9298185929530488422446) (lf 5436416069) (lf 5436416069)) (node (lf 108807751488355205353373736) (lf 8855446079352376918102) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3457327) (lf 846753699920838668) (lf 3457327) (lf 3457327)))) (node (node (node (lf 204805) (lf 3457387) (lf 882786895388983316) (lf 204805)) (node (lf 8781442908838841073806) (lf 1135033558995271782) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 101553310987325458780586000) (lf 12482723894) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114718383) (lf 124804502126612) (lf 17114718383) (lf 17114718383))) (node (node (lf 14026940559) (lf 136347495137287) (lf 1802272) (lf 14026940559)) (node (lf 34638441930775) (lf 13825064988) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076798002144061472918) (lf 963872580610719802) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147495) (lf 1022424878693253158) (lf 8121147495) (lf 8121147495))) (node (node (lf 12550627475) (lf 1089590) (lf 118759872987196) (lf 12550627475)) (node (lf 1540272) (lf 1135002771930923054) (lf 1540272) (lf 1540272)) (node (lf 843875) (lf 8486466157483194499150) (lf 843875) (lf 843875)) (node (lf 3260675) (lf 120960775381080) (lf 3260675) (lf 3260675))) (node (node (lf 7046766631) (lf 125353386082388) (lf 7046766631) (lf 7046766631)) (node (lf 8560262142083443769540) (lf 1135006070465806388) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8855486620552901755048) (lf 126459138850916) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3277113) (lf 990873291411587086) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1384581) (lf 3408249) (lf 14899380244) (lf 1384581)) (node (lf 16174686377) (lf 1116988373152940060) (lf 16174686377) (lf 16174686377)) (node (lf 132505178579089) (lf 1117005965339246646) (lf 132505178579089) (lf 132505178579089)) (node (lf 1085498367650955440) (lf 1022407285433204758) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14161207443) (lf 11678031918) (lf 14765293604) (lf 14161207443)) (node (lf 11511025036863824265240) (lf 1008923970718318620) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 103972048137830297449857048) (lf 125356808634426) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 66527500640313) (lf 138003608895536) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14966513807) (lf 102263507550266) (lf 990906280384790596) (lf 14966513807)) (node (lf 97926681115941660810297348) (lf 113261375242286) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 134705543946405) (lf 9371981930616901648462) (lf 134705543946405) (lf 134705543946405)) (node (lf 3211535) (lf 639588115048153100) (lf 3211535) (lf 3211535))) (node (node (lf 15637881001) (lf 1026938369496236039) (lf 15637881001) (lf 15637881001)) (node (lf 12249124497688531337228) (lf 927840484922605620) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2056429) (lf 9298185957018279116896) (lf 2056429) (lf 2056429)) (node (lf 3260743) (lf 990888684574605326) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 155659) (lf 3457359) (lf 990895281644470286) (lf 155659)) (node (lf 1532075) (lf 1117010363385823239) (lf 1532075) (lf 1532075)) (node (lf 130306155323589) (lf 12080283700) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958091) (lf 9372026976508780085344) (lf 1958091) (lf 1958091))) (node (node (lf 1384601) (lf 3539321) (lf 91269531746326) (lf 1384601)) (node (lf 16174686353) (lf 918833285130780700) (lf 16174686353) (lf 16174686353)) (node (lf 8855378520966094717072) (lf 123151745450038) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 958515) (lf 124809469149206) (lf 958515) (lf 958515))) (node (node (lf 46731190509587) (lf 1080959577006932014) (lf 101166210285606) (lf 46731190509587)) (node (lf 16711622837) (lf 15033171996) (lf 16711622837) (lf 16711622837)) (node (lf 136903762043033) (lf 139650460008506) (lf 136903762043033) (lf 136903762043033)) (node (lf 13872496542763149099064) (lf 101161714040888) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 14899396750) (lf 1026922978548154426) (lf 1044957172494827588) (lf 14899396750)) (node (lf 8412634141899923931268) (lf 963865983540953134) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074083391570215076) (lf 15033172052) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195157) (lf 5682263784414951669772) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597579) (lf 3178841) (lf 990874391325884436) (lf 1597579)) (node (lf 15906250893) (lf 16912449543) (lf 15906250893) (lf 15906250893)) (node (lf 12322920481182758518798) (lf 125356405981236) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16175177933) (lf 9298276037806919712880) (lf 16175177933) (lf 16175177933))) (node (node (lf 9887580933094851559428) (lf 3539327) (lf 990883187821690906) (lf 9887580933094851559428)) (node (lf 33538930286613) (lf 442396) (lf 33538930286613) (lf 33538930286613)) (node (lf 12544308436063486623764) (lf 16643981366) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2056419) (lf 124805710135328) (lf 2056419) (lf 2056419))) (node (node (lf 10256777044238889312262) (lf 98965106884660) (lf 11811668016) (lf 10256777044238889312262)) (node (lf 1126003273486450842) (lf 1144039658134208540) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 123710025162959) (lf 1008918473160163404) (lf 123710025162959) (lf 123710025162959)) (node (lf 1007675) (lf 124809469460540) (lf 1007675) (lf 1007675))) (node (node (lf 1351717) (lf 1035940073407561804) (lf 15571058792) (lf 1351717)) (node (lf 127008023109831) (lf 125356003328046) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500755045) (lf 1144046255204073556) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277089) (lf 846753699786391564) (lf 3277089) (lf 3277089)))) (node (node (node (lf 581639) (lf 3359079) (lf 91269397528596) (lf 581639)) (node (lf 34637770743823) (lf 1117018060839911524) (lf 34637770743823) (lf 34637770743823)) (node (lf 8781650092566125297806) (lf 9150620987438333214772) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523735119) (lf 124809469067276) (lf 8523735119) (lf 8523735119))) (node (node (lf 2214731791) (lf 1089564) (lf 11811553312) (lf 2214731791)) (node (lf 103915996881045) (lf 1144016568389681180) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804653084887) (lf 1144052852273938486) (lf 135804653084887) (lf 135804653084887)) (node (lf 7852564533) (lf 1022425978070679588) (lf 7852564533) (lf 7852564533))) (node (node (lf 12416393367) (lf 1135006071070359604) (lf 14899675192) (lf 12416393367)) (node (lf 16980091061) (lf 8412526041208705155118) (lf 16980091061) (lf 16980091061)) (node (lf 1585320401054597152) (lf 9372062994310682837068) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 14093884496544902529086) (lf 124809335324742) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88859811084653856798556166) (lf 1080977169192976462) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047159881) (lf 9298239972726016966702) (lf 7047159881) (lf 7047159881)) (node (lf 132506789404841) (lf 9298239994716249522262) (lf 132506789404841) (lf 132506789404841)) (node (lf 3375413) (lf 990899679556829196) (lf 3375413) (lf 3375413)))) (node (node (node (lf 598033) (lf 3441009) (lf 8560172037099036901396) (lf 598033)) (node (lf 62125695688721) (lf 1144046255673950320) (lf 62125695688721) (lf 62125695688721)) (node (lf 132505178595533) (lf 1144016568389681206) (lf 132505178595533) (lf 132505178595533)) (node (lf 13577312605488510992464) (lf 81370504740884) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1543675923) (lf 139647037456412) (lf 96768029491236) (lf 1543675923)) (node (lf 93696104730989123407855654) (lf 1144027563506122780) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287348809) (lf 1080966172667183162) (lf 53332287348809) (lf 53332287348809)) (node (lf 8523800631) (lf 124809335062566) (lf 8523800631) (lf 8523800631))) (node (node (lf 33537319477275) (lf 131950321729590) (lf 13288128574) (lf 33537319477275)) (node (lf 13356277955) (lf 8264979110216524578862) (lf 13356277955) (lf 13356277955)) (node (lf 1859779) (lf 123159127523406) (lf 1859779) (lf 1859779)) (node (lf 3383707) (lf 14496325720) (lf 3383707) (lf 3383707))) (node (node (lf 7046832169) (lf 136348368306260) (lf 7046832169) (lf 7046832169)) (node (lf 13758980291) (lf 8264979113515059462196) (lf 13758980291) (lf 13758980291)) (node (lf 893027) (lf 136354877866086) (lf 893027) (lf 893027)) (node (lf 3473723) (lf 792711602964267022) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 548883) (lf 3342673) (lf 1044913185855356942) (lf 548883)) (node (lf 12550758563) (lf 15301640197) (lf 12550758563) (lf 12550758563)) (node (lf 121509793800333) (lf 1116991671688134708) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056363) (lf 9298194966416557129828) (lf 2056363) (lf 2056363))) (node (node (lf 1138699) (lf 3391869) (lf 120956345892886) (lf 1138699)) (node (lf 3959873587) (lf 1008905279020367900) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 139646433132598) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 15234940950) (lf 811091) (lf 811091))) (node (node (lf 83418980732527781374738436) (lf 1135002772535476270) (lf 11140579366) (lf 83418980732527781374738436)) (node (lf 16711622809) (lf 16643981340) (lf 16711622809) (lf 16711622809)) (node (lf 1008925627905540248) (lf 9371954898024021098554) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 136905641238745) (lf 124809469427768) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10625756950164750401552) (lf 1116994970222804997) (lf 118760544075846) (lf 10625756950164750401552)) (node (lf 1630279) (lf 1080959575597416494) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798886) (lf 16643981396) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162391) (lf 6936642381429482881036) (lf 3162391) (lf 3162391)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 84672327663636) (lf 7158066364012550996100)) (node (lf 1062952877965000868) (lf 17046757502) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 114912858300559) (lf 138550545711156) (lf 114912858300559) (lf 114912858300559)) (node (lf 1941733) (lf 1022399588180606988) (lf 1941733) (lf 1941733))) (node (node (lf 13758505101) (lf 8925921308) (lf 103364428267546) (lf 13758505101)) (node (lf 93091568025198314593337364) (lf 138546787041308) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 1035951066443415606) (lf 1761367) (lf 1761367)) (node (lf 1859763) (lf 124808529051680) (lf 1859763) (lf 1859763))) (node (node (lf 963853893275631750) (lf 1008905279020367877) (lf 108863462883376) (lf 963853893275631750)) (node (lf 1548349) (lf 1144040757645852700) (lf 1548349) (lf 1548349)) (node (lf 15101321423) (lf 117661435084876) (lf 15101321423) (lf 15101321423)) (node (lf 2072701) (lf 12617474108) (lf 2072701) (lf 2072701))) (node (node (lf 10773348921001831055364) (lf 1135019264605519877) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8486466157489772093574) (lf 138550143057966) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129454227529) (lf 125358687682646) (lf 62129454227529) (lf 62129454227529)) (node (lf 3309861) (lf 9395503116) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1630343) (lf 3539303) (lf 990893083023835156) (lf 1630343)) (node (lf 91277957943849737030778894) (lf 1144039658604183652) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53331750412365) (lf 9298239976024551850036) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114734831) (lf 936826794463068174) (lf 17114734831) (lf 17114734831))) (node (node (lf 3288473613) (lf 125353251864604) (lf 14764458016) (lf 3288473613)) (node (lf 9002857885867424759956) (lf 1008918473160097820) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976631447) (lf 927843783457488954) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712114357) (lf 124809469263908) (lf 16712114357) (lf 16712114357))) (node (node (lf 14564139161) (lf 102263507337270) (lf 8560172059089269456956) (lf 14564139161)) (node (lf 69823216705583) (lf 927837185984872494) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709890961617) (lf 1008919572671791182) (lf 123709890961617) (lf 123709890961617)) (node (lf 1148555360443678942) (lf 16845946950) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1035920284480454790) (lf 1144027564110495822) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638012103) (lf 9372080992216517935150) (lf 15638012103) (lf 15638012103)) (node (lf 132506789388489) (lf 9372081014206750490710) (lf 132506789388489) (lf 132506789388489)) (node (lf 3506485) (lf 114358605185036) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1106053) (lf 3359091) (lf 114359142055956) (lf 1106053)) (node (lf 1450159) (lf 1144050653720461432) (lf 1450159) (lf 1450159)) (node (lf 132506252353743) (lf 1144026463994478646) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507191877809) (lf 120956211978260) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5570256915) (lf 837765197128482862) (lf 990895283120865316) (lf 5570256915)) (node (lf 1515577) (lf 125351037141020) (lf 1515577) (lf 1515577)) (node (lf 66526426865737) (lf 117660227125306) (lf 66526426865737) (lf 66526426865737)) (node (lf 17114800375) (lf 11140882470) (lf 17114800375) (lf 17114800375))) (node (node (lf 18143888187405) (lf 138547391594550) (lf 1044953867785797694) (lf 18143888187405)) (node (lf 14161600707) (lf 9371783754641110941742) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304280644) (lf 136353267253326) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260681) (lf 1802339) (lf 3260681) (lf 3260681))) (node (node (lf 12416524455) (lf 138547525812308) (lf 12416524455) (lf 12416524455)) (node (lf 1679437) (lf 918833285667848244) (lf 1679437) (lf 1679437)) (node (lf 909387) (lf 138554572243056) (lf 909387) (lf 909387)) (node (lf 3547567) (lf 8560027918612425900046) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3424597) (lf 108861181181966) (lf 1204357)) (node (lf 11879669901) (lf 16107044869) (lf 11879669901) (lf 11879669901)) (node (lf 8707854109071898132620) (lf 8265105214304626065460) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584194661) (lf 9298276031209849946212) (lf 7584194661) (lf 7584194661))) (node (node (lf 5033385995) (lf 3506557) (lf 990910675344359446) (lf 5033385995)) (node (lf 12148170915) (lf 1116991671687872540) (lf 12148170915) (lf 12148170915)) (node (lf 14430134467) (lf 1080981565829988406) (lf 14430134467) (lf 14430134467)) (node (lf 2056437) (lf 1022420479841370138) (lf 2056437) (lf 2056437))) (node (node (lf 83572884127876) (lf 98964972421172) (lf 114360350015526) (lf 83572884127876)) (node (lf 94905178124558541550665770) (lf 1035951066443415580) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1117015867454455960) (lf 9372026955618059157562) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1121531563521933528) (lf 15235219512) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10625756950164750401552) (lf 1144016568860000314) (lf 118761215164496) (lf 10625756950164750401552)) (node (lf 98531217785703672605851654) (lf 117659421818926) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805189808295) (lf 1144037459110920276) (lf 135805189808295) (lf 135805189808295)) (node (lf 3293463) (lf 81373255860236) (lf 3293463) (lf 3293463)))) (node (node (node (lf 565253) (lf 3490145) (lf 120956211429396) (lf 565253)) (node (lf 1062952877964951692) (lf 1117015860944044039) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 122609573945487) (lf 9298167918430513791028) (lf 122609573945487) (lf 122609573945487)) (node (lf 1957999) (lf 1022408384273760268) (lf 1957999) (lf 1957999))) (node (node (lf 9961593089371192508422) (lf 112159246352412) (lf 114359544709146) (lf 9961593089371192508422)) (node (lf 101716973740181) (lf 102260219002908) (lf 101716973740181) (lf 101716973740181)) (node (lf 12618104419557713788998) (lf 1080989262411497526) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8389599349) (lf 127558583386144) (lf 8389599349) (lf 8389599349))) (node (node (lf 3825410071) (lf 1026919677798285319) (lf 14765391920) (lf 3825410071)) (node (lf 68723570810909) (lf 1135043453861691420) (lf 68723570810909) (lf 68723570810909)) (node (lf 17114587351) (lf 138552156323916) (lf 17114587351) (lf 17114587351)) (node (lf 1711436586065690684) (lf 16846127166) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 15369314469) (lf 113258758045774) (lf 15369314469) (lf 15369314469)) (node (lf 5436416071) (lf 8855446057362144362542) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642281) (lf 138552827412566) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309863) (lf 7674638245168773726220) (lf 3309863) (lf 3309863)))) (node (node (node (lf 335879) (lf 3309929) (lf 990895282047123476) (lf 335879)) (node (lf 131403519221903) (lf 1080990363466727526) (lf 131403519221903) (lf 131403519221903)) (node (lf 62128917192781) (lf 927843783054671926) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040911055) (lf 15234875406) (lf 16040911055) (lf 16040911055))) (node (node (lf 5436219409) (lf 131950321729564) (lf 13959299104) (lf 5436219409)) (node (lf 34638441930803) (lf 1135019264605519900) (lf 34638441930803) (lf 34638441930803)) (node (lf 8191327264458147414166) (lf 8412643141396086767674) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135043461982748852) (lf 1022418281623388198) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 32437539397643) (lf 5637586949) (lf 114361826410556) (lf 32437539397643)) (node (lf 12617973936) (lf 1008901980485500974) (lf 12617973936) (lf 12617973936)) (node (lf 123709958062288) (lf 1135020364117213262) (lf 123709958062288) (lf 123709958062288)) (node (lf 1148555360443678942) (lf 1044959922079203408) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 2751782949) (lf 1089620) (lf 2751782949) (lf 2751782949)) (node (lf 14564335817) (lf 1008905279020384308) (lf 14564335817) (lf 14564335817)) (node (lf 136905372803241) (lf 136354475212896) (lf 136905372803241) (lf 136905372803241)) (node (lf 3473719) (lf 14765096972) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1646727) (lf 3539315) (lf 1044956069761974292) (lf 1646727)) (node (lf 11879702673) (lf 95663149137948) (lf 11879702673) (lf 11879702673)) (node (lf 132505178579145) (lf 1008919572671742006) (lf 132505178579145) (lf 132505178579145)) (node (lf 1085498367919587504) (lf 9932922900) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14161191059) (lf 95666437783598) (lf 8560172045895129923620) (lf 14161191059)) (node (lf 66524279136281) (lf 138546787287068) (lf 66524279136281) (lf 66524279136281)) (node (lf 103971162662587912732344344) (lf 9298122885732774887482) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17114783959) (lf 1022418282294476848) (lf 17114783959) (lf 17114783959))) (node (node (lf 10403111055) (lf 918836583665713157) (lf 15570108478) (lf 10403111055)) (node (lf 55531042086981) (lf 9298077843139431333934) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076771388835266596) (lf 9298185947122674466894) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244301) (lf 1859806) (lf 3244301) (lf 3244301))) (node (node (lf 15637749925) (lf 14362386518) (lf 15637749925) (lf 15637749925)) (node (lf 12248998395249496195084) (lf 8486421107193269551156) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 109412288176133264657432618) (lf 139654889193596) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3342661) (lf 990883187016384526) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204359) (lf 3408215) (lf 14899331086) (lf 1204359)) (node (lf 11879620749) (lf 16643981319) (lf 11879620749) (lf 11879620749)) (node (lf 44535523106831) (lf 9150548929844295155764) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315693645) (lf 9372026979807314968678) (lf 7315693645) (lf 7315693645))) (node (node (lf 13624254603) (lf 3408255) (lf 127553416003606) (lf 13624254603)) (node (lf 837768498751226002) (lf 112155286749212) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 46734814781461) (lf 15033172022) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056439) (lf 124809334964250) (lf 2056439) (lf 2056439))) (node (node (lf 1237015) (lf 918833288956182580) (lf 127554489745446) (lf 1237015)) (node (lf 94905178124557991190806554) (lf 1035953265466703900) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16913268957) (lf 113263388508236) (lf 16913268957) (lf 16913268957)) (node (lf 1121531562716496056) (lf 1022431477239513148) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 12013838499) (lf 963882479503720524) (lf 1044956074325377112) (lf 12013838499)) (node (lf 127008023060679) (lf 9150548926545760272430) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076843046387410583718) (lf 1080990361923141716) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3244315) (lf 6936669403027247153164) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1613957) (lf 3424613) (lf 990882087907393556) (lf 1613957)) (node (lf 34637904994343) (lf 1035953267681312868) (lf 34637904994343) (lf 34637904994343)) (node (lf 122609439662223) (lf 9150611980239078457396) (lf 122609439662223) (lf 122609439662223)) (node (lf 7584210991) (lf 1022431474018287628) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892968591) (lf 9060384796) (lf 120957419438112) (lf 13892968591)) (node (lf 134702859493557) (lf 1026922976333217820) (lf 134702859493557) (lf 134702859493557)) (node (lf 12618104419007622332438) (lf 1144040757645852726) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389566565) (lf 1022413883442593828) (lf 8389566565) (lf 8389566565))) (node (node (lf 5972893717) (lf 1116991671687872517) (lf 103366441533496) (lf 5972893717)) (node (lf 12685107381) (lf 810743596075876398) (lf 12685107381) (lf 12685107381)) (node (lf 53332287299617) (lf 9298185946023162839116) (lf 53332287299617) (lf 53332287299617)) (node (lf 1139548161054703804) (lf 1044942873944719428) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 56628540153895) (lf 13825064967) (lf 56628540153895) (lf 56628540153895)) (node (lf 5973286981) (lf 9371972905825460846638) (lf 5973286981) (lf 5973286981)) (node (lf 132506789404901) (lf 9298167937122211463254) (lf 132506789404901) (lf 132506789404901)) (node (lf 3522863) (lf 990895281510252556) (lf 3522863) (lf 3522863)))) (node (node (node (lf 335877) (lf 3506539) (lf 120956211675156) (lf 335877)) (node (lf 1071953480082866318) (lf 1144040758115811430) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 101553901283135817486237712) (lf 1008908577555300406) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16040714415) (lf 1022407285298987028) (lf 16040714415) (lf 16040714415))) (node (node (lf 11879456909) (lf 136348502523932) (lf 1818656) (lf 11879456909)) (node (lf 31339772698647) (lf 1008919572671741980) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798001593970114710) (lf 12482936890) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147479) (lf 1022425978204897318) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550627467) (lf 1105974) (lf 14765490236) (lf 12550627467)) (node (lf 1507504) (lf 1144009971319881774) (lf 1507504) (lf 1507504)) (node (lf 811075) (lf 8855401038958056620110) (lf 811075) (lf 811075)) (node (lf 3416479) (lf 122060287008856) (lf 3416479) (lf 3416479))) (node (node (lf 3288670245) (lf 126452763508820) (lf 3288670245) (lf 3288670245)) (node (lf 1663051) (lf 1144013269854765108) (lf 1663051) (lf 1663051)) (node (lf 9150634525732254580904) (lf 136354743648356) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3309881) (lf 8559955861018387841038) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1646725) (lf 3424633) (lf 127553281785876) (lf 1646725)) (node (lf 1450129) (lf 1135002771930857500) (lf 1450129) (lf 1450129)) (node (lf 132506252353737) (lf 1135020364117164086) (lf 132506252353737) (lf 132506252353737)) (node (lf 1085497268139327664) (lf 1022408384944848918) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12013756563) (lf 11677319175) (lf 127554355527716) (lf 12013756563)) (node (lf 11511308765289750265880) (lf 1026938369496236060) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 123709622509769) (lf 126456320278586) (lf 123709622509769) (lf 123709622509769)) (node (lf 13872496543863466164312) (lf 1044959919931719728) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10335993998) (lf 12483338298) (lf 8560226106682844512324) (lf 10335993998)) (node (lf 112713432342723) (lf 8265069182209072152622) (lf 112713432342723) (lf 112713432342723)) (node (lf 9003074085041039229124) (lf 9298239990318203011150) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3244303) (lf 6493893502061884063756) (lf 3244303) (lf 3244303))) (node (node (lf 1400875) (lf 1035945571099918422) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 113261777895476) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941707) (lf 9371972933313251541088) (lf 1941707) (lf 1941707)) (node (lf 3342663) (lf 8560081961807954444302) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 286731) (lf 3244369) (lf 8560136005003482988558) (lf 286731)) (node (lf 1400971) (lf 1135024762163740677) (lf 1400971) (lf 1400971)) (node (lf 114912724033677) (lf 1008905279020630068) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958059) (lf 9372063005305799114848) (lf 1958059) (lf 1958059))) (node (node (lf 1646745) (lf 3187075) (lf 96767089967126) (lf 1646745)) (node (lf 1466419) (lf 98961684070428) (lf 1466419) (lf 1466419)) (node (lf 8855446076609906966672) (lf 126450682986550) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 974947) (lf 138003608682518) (lf 974947) (lf 974947))) (node (node (lf 46731190542357) (lf 1116988373152940037) (lf 990895283255083046) (lf 46731190542357)) (node (lf 136901614280873) (lf 15301640220) (lf 136901614280873) (lf 136901614280873)) (node (lf 136904298930377) (lf 8412724206189379584058) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905775456473) (lf 1022425979412856888) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 53328528777241) (lf 1035930177802911802) (lf 127556503011396) (lf 53328528777241)) (node (lf 1026930679425286276) (lf 11677630510) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892455) (lf 15301640276) (lf 1892455) (lf 1892455)) (node (lf 3277077) (lf 666609712812425228) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335443) (lf 3211609) (lf 693635708623208468) (lf 1335443)) (node (lf 12684927117) (lf 16912539772) (lf 12684927117) (lf 12684927117)) (node (lf 12322920480632667160590) (lf 126455917625396) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1974509) (lf 9372081028500401651824) (lf 1974509) (lf 1974509))) (node (node (lf 81000833945388945089052676) (lf 9060384773) (lf 91269800181786) (lf 81000833945388945089052676)) (node (lf 31339638464533) (lf 123151745204252) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974708232082422267924) (lf 16912449590) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056403) (lf 124806381305888) (lf 2056403) (lf 2056403))) (node (node (lf 118207768879251) (lf 963869285229969460) (lf 7674728336952530599984) (lf 118207768879251)) (node (lf 1126003273486385306) (lf 1080990361923141660) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 140202833862871) (lf 1035940071327039564) (lf 140202833862871) (lf 140202833862871)) (node (lf 2072827) (lf 1044959920737026108) (lf 2072827) (lf 2072827))) (node (node (lf 55528894275619) (lf 1080976069681348684) (lf 15571075176) (lf 55528894275619)) (node (lf 7896134315035445444742) (lf 126455514972206) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642343) (lf 1144050653250650196) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178789) (lf 76969974956044) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1171591) (lf 3408231) (lf 990888684977258516) (lf 1171591)) (node (lf 34637770711055) (lf 1117018059967332359) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781650092566125265038) (lf 9298194940028278063156) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523735087) (lf 1044959917515800588) (lf 8523735087) (lf 8523735087))) (node (node (lf 3288473615) (lf 1105948) (lf 103358254252064) (lf 3288473615)) (node (lf 134702322458773) (lf 927853678659469340) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610110881943) (lf 112162668904506) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852433461) (lf 1022431475628900388) (lf 7852433461) (lf 7852433461))) (node (node (lf 14563877015) (lf 1144013270325116980) (lf 120958896029756) (lf 14563877015)) (node (lf 2072765) (lf 8855247898978539700270) (lf 2072765) (lf 2072765)) (node (lf 123710025212121) (lf 9372081008709192351820) (lf 123710025212121) (lf 123710025212121)) (node (lf 1720444884832141374) (lf 124809469542470) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 127005338427555) (lf 1080977169327194190) (lf 127005338427555) (lf 127005338427555)) (node (lf 13490512069) (lf 9372026949020989390894) (lf 13490512069) (lf 13490512069)) (node (lf 136904835915977) (lf 9372026971011221946454) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391797) (lf 8560172032700990390284) (lf 3391797) (lf 3391797)))) (node (node (node (lf 335897) (lf 3457393) (lf 107762072190996) (lf 335897)) (node (lf 1369121227842846736) (lf 1144046255204073479) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 114912858316945) (lf 963882476215304246) (lf 114912858316945) (lf 114912858316945)) (node (lf 13577312605488510992432) (lf 1022425976996937748) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1812111379) (lf 810743599364210734) (lf 990893084097576996) (lf 1812111379)) (node (lf 93696104730989123407855638) (lf 117653516222492) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526963769431) (lf 1116994970223018042) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986798679) (lf 124809469280294) (lf 7986798679) (lf 7986798679))) (node (node (lf 15944730714125) (lf 136347495350277) (lf 120960238354494) (lf 15944730714125)) (node (lf 13624713411) (lf 8855274920576303972398) (lf 13624713411) (lf 13624713411)) (node (lf 1859747) (lf 125358150811726) (lf 1859747) (lf 1859747)) (node (lf 3178761) (lf 15235481688) (lf 3178761) (lf 3178761))) (node (node (lf 7046897705) (lf 136347495596039) (lf 7046897705) (lf 7046897705)) (node (lf 13758980235) (lf 8855274923874838855732) (lf 13758980235) (lf 13758980235)) (node (lf 893003) (lf 138553901154406) (lf 893003) (lf 893003)) (node (lf 3522875) (lf 936826793187606542) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548899) (lf 3342675) (lf 9529966606) (lf 548899)) (node (lf 12550758539) (lf 15435874309) (lf 12550758539) (lf 12550758539)) (node (lf 8707854109071898132676) (lf 1135006070466052148) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1663147) (lf 9371981942711529554020) (lf 1663147) (lf 1663147))) (node (node (lf 1006739467) (lf 3416479) (lf 10066837526) (lf 1006739467)) (node (lf 3691405347) (lf 1026919677798285340) (lf 3691405347) (lf 3691405347)) (node (lf 5839167571) (lf 14362001462) (lf 5839167571) (lf 5839167571)) (node (lf 811059) (lf 16845553686) (lf 811059) (lf 811059))) (node (node (lf 83418980840614172431630340) (lf 1144009971790233646) (lf 999906880556400678) (lf 83418980840614172431630340)) (node (lf 1116994424494424216) (lf 16912449564) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1117015867454570648) (lf 9371972912422530613306) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 136905641238713) (lf 138003608961080) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1297089471455658008) (lf 1116994971095728186) (lf 14765572166) (lf 1297089471455658008)) (node (lf 47834057990211) (lf 1116988373153251374) (lf 47834057990211) (lf 47834057990211)) (node (lf 108203214782563297027211302) (lf 16912449620) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211543) (lf 666609714825691148) (lf 3211543) (lf 3211543)))) (node (node (node (lf 106501) (lf 3375457) (lf 828743699054985236) (lf 106501)) (node (lf 1062946280492531852) (lf 1026943869269082208) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 122609573945543) (lf 139650057355316) (lf 122609573945543) (lf 122609573945543)) (node (lf 16980484301) (lf 1022401787203895308) (lf 16980484301) (lf 16980484301))) (node (node (lf 918813498284261508) (lf 102258473926661) (lf 120956614328346) (lf 918813498284261508)) (node (lf 93091568007182266614972436) (lf 139646432886812) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 48934106587207) (lf 1080987063388209206) (lf 48934106587207) (lf 48934106587207)) (node (lf 1728691) (lf 124809065988128) (lf 1728691) (lf 1728691))) (node (node (lf 1253401) (lf 1008905281503756340) (lf 8560226095687728234544) (lf 1253401)) (node (lf 33539064504349) (lf 1117024657037197340) (lf 33539064504349) (lf 33539064504349)) (node (lf 17114603743) (lf 8412679180088710447180) (lf 17114603743) (lf 17114603743)) (node (lf 1711436586065756268) (lf 16845865020) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 88255274414891845003001860) (lf 1135019265209892940) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466157489704943750) (lf 139649654702126) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500738633) (lf 126458199326806) (lf 66527500738633) (lf 66527500738633)) (node (lf 3162407) (lf 990882087370522636) (lf 3162407) (lf 3162407)))) (node (node (node (lf 57349) (lf 3178857) (lf 999900282278576148) (lf 57349)) (node (lf 97318524510375) (lf 1144039658134208519) (lf 97318524510375) (lf 97318524510375)) (node (lf 62127843434573) (lf 9372026952319524274228) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194319) (lf 1022431474152505358) (lf 16175194319) (lf 16175194319))) (node (node (lf 5435957261) (lf 125353386082332) (lf 507936) (lf 5435957261)) (node (lf 9002839869819446395028) (lf 1026932871938015260) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609976533143) (lf 7896134307331279798330) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549861) (lf 1044959919126413348) (lf 16980549861) (lf 16980549861))) (node (node (lf 972878684850667668) (lf 112159112134710) (lf 107764756545596) (lf 972878684850667668)) (node (lf 69823216672815) (lf 95663149203502) (lf 69823216672815) (lf 69823216672815)) (node (lf 1013431976714764496) (lf 1026933971449708622) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 140204511772910) (lf 1022435876628267088) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 1035923583082487942) (lf 117656670355540) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14027399365) (lf 837768490630168628) (lf 14027399365) (lf 14027399365)) (node (lf 136904835899593) (lf 125359358771296) (lf 136904835899593) (lf 136904835899593)) (node (lf 3522869) (lf 990910674673270796) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1187975) (lf 3391859) (lf 990910675210141716) (lf 1187975)) (node (lf 11879702673) (lf 1144052852273938437) (lf 11879702673) (lf 11879702673)) (node (lf 123709085573265) (lf 113255335444534) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507057660081) (lf 124809334915092) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10134659219) (lf 918829990421299246) (lf 103365099356196) (lf 10134659219)) (node (lf 31339772813353) (lf 126450682986524) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526426865689) (lf 8265105217603160948794) (lf 66526426865689) (lf 66526426865689)) (node (lf 16712130791) (lf 15235072038) (lf 16712130791) (lf 16712130791))) (node (node (lf 33537319477269) (lf 138547525812278) (lf 14496235582) (lf 33537319477269)) (node (lf 8338874188302428700867) (lf 918829987132964910) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280612) (lf 138552290541646) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293449) (lf 1859804) (lf 3293449) (lf 3293449))) (node (node (lf 15637749927) (lf 139646903238740) (lf 15637749927) (lf 15637749927)) (node (lf 44535388921869) (lf 7896125296833490157620) (lf 44535388921869) (lf 44535388921869)) (node (lf 909355) (lf 139654083887216) (lf 909355) (lf 909355)) (node (lf 3178821) (lf 90169483231246) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335429) (lf 3473749) (lf 114358739402766) (lf 1335429)) (node (lf 11476967565) (lf 16107217008) (lf 11476967565) (lf 11476967565)) (node (lf 8707854107422429315212) (lf 8412679166894570913844) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389533805) (lf 9372063007504822370404) (lf 8389533805) (lf 8389533805))) (node (node (lf 9597722763) (lf 3539325) (lf 118757322850326) (lf 9597722763)) (node (lf 12148170899) (lf 1135006070465789980) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 1117010363385823286) (lf 14430134419) (lf 14430134419)) (node (lf 2007267) (lf 1022425977399590938) (lf 2007267) (lf 2007267))) (node (node (lf 810731505810817156) (lf 837768490630152197) (lf 118758396592166) (lf 810731505810817156)) (node (lf 94905178124558541550665754) (lf 1080987063388209180) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103322218701) (lf 9372062984415078187066) (lf 139103322218701) (lf 139103322218701)) (node (lf 1121531563521933496) (lf 16845832248) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 2617548835) (lf 112155823800325) (lf 14765654096) (lf 2617548835)) (node (lf 98531217821732469624815622) (lf 8412679163596036030510) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266394310) (lf 1080989262411497556) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3326231) (lf 990874390789013516) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1155205) (lf 3514795) (lf 122055723057172) (lf 1155205)) (node (lf 1433647) (lf 1135030259721961477) (lf 1433647) (lf 1433647)) (node (lf 131405666967695) (lf 9371954894725486215220) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584211047) (lf 1022418279878557708) (lf 7584211047) (lf 7584211047))) (node (node (lf 9961593105863934074886) (lf 113258757996572) (lf 118757591285786) (lf 9961593105863934074886)) (node (lf 99517816152213) (lf 963872580610506780) (lf 99517816152213) (lf 99517816152213)) (node (lf 12618104419557713788950) (lf 1144039658134208566) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8121131109) (lf 811040) (lf 8121131109) (lf 8121131109))) (node (node (lf 5972893719) (lf 1035926879268028468) (lf 14899609648) (lf 5972893719)) (node (lf 12685107381) (lf 1144050653250650140) (lf 12685107381) (lf 12685107381)) (node (lf 17114587343) (lf 139651667968076) (lf 17114587343) (lf 17114587343)) (node (lf 14020088513050675347516) (lf 811070) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 15369412773) (lf 963883579015348302) (lf 15369412773) (lf 15369412773)) (node (lf 5973286983) (lf 9298167915131978907694) (lf 5973286983) (lf 5973286983)) (node (lf 108807456308923179341512744) (lf 139652339056726) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3408175) (lf 990888684440387596) (lf 3408175) (lf 3408175)))) (node (node (node (lf 598023) (lf 3342697) (lf 8560136008302017871892) (lf 598023)) (node (lf 792729753094504590) (lf 1117019160351539302) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 62128917192777) (lf 102260219002934) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040911023) (lf 16845488142) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956877) (lf 136347495137285) (lf 120960775290912) (lf 9731956877)) (node (lf 31339772796951) (lf 1144026463994478620) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076798002144061571222) (lf 9150512904345811009594) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023543) (lf 1022420480646676518) (lf 2023543) (lf 2023543))) (node (node (lf 10404224881745549475850) (lf 8926167094) (lf 990910677894496316) (lf 10404224881745549475850)) (node (lf 12617973936) (lf 1080959575597170734) (lf 12617973936) (lf 12617973936)) (node (lf 123709823844560) (lf 117661569302606) (lf 123709823844560) (lf 123709823844560)) (node (lf 3162371) (lf 13959454800) (lf 3162371) (lf 3162371))) (node (node (lf 3288670247) (lf 125353251864660) (lf 3288670247) (lf 3288670247)) (node (lf 15638077641) (lf 1035926877187260468) (lf 15638077641) (lf 15638077641)) (node (lf 9150666052579048063176) (lf 138553498501216) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3522871) (lf 14899314700) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1187973) (lf 3252619) (lf 14765162516) (lf 1187973)) (node (lf 16174686383) (lf 11677319196) (lf 16174686383) (lf 16174686383)) (node (lf 132506252353741) (lf 1026933971449659446) (lf 132506252353741) (lf 132506252353741)) (node (lf 8892402629997261095088) (lf 15234924564) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10403111059) (lf 95666572001326) (lf 8560181053094384680996) (lf 10403111059)) (node (lf 66524279119913) (lf 139646433132572) (lf 66524279119913) (lf 66524279119913)) (node (lf 103972048106303450790821912) (lf 9371909862027747311674) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16577781975) (lf 1022431476434206768) (lf 16577781975) (lf 16577781975))) (node (node (lf 14966546583) (lf 918836587491065914) (lf 7674737355146901635140) (lf 14966546583)) (node (lf 97926090784102505085681668) (lf 927837186387722286) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130307766132933) (lf 9150621001731984375886) (lf 130307766132933) (lf 130307766132933)) (node (lf 3326221) (lf 2056414) (lf 3326221) (lf 3326221))) (node (node (lf 12416589993) (lf 14362001415) (lf 12416589993) (lf 12416589993)) (node (lf 12249124497688531386380) (lf 9298077846437966217268) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1958125) (lf 8486529217773582450784) (lf 1958125) (lf 1958125)) (node (lf 3162439) (lf 8560036925811680657422) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335431) (lf 3424599) (lf 127552879132686) (lf 1335431)) (node (lf 15906250917) (lf 16644104312) (lf 15906250917) (lf 15906250917)) (node (lf 43435743043599) (lf 9298122882434240004148) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389501005) (lf 9298276032309361573990) (lf 8389501005) (lf 8389501005))) (node (node (lf 10403045515) (lf 3441023) (lf 846761396367786010) (lf 10403045515)) (node (lf 1482805) (lf 113254932594716) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 15301640246) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023651) (lf 1044959918455324698) (lf 2023651) (lf 2023651))) (node (node (lf 47832447000599) (lf 927840488210939956) (lf 101166881374256) (lf 47832447000599)) (node (lf 103916399648923) (lf 1080989262411497500) (lf 103916399648923) (lf 103916399648923)) (node (lf 138553499295948) (lf 9298086866831360507980) (lf 138553499295948) (lf 138553499295948)) (node (lf 1121530463204868280) (lf 972880880249536572) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 11476983971) (lf 13691297868) (lf 14765719640) (lf 11476983971)) (node (lf 118211393151171) (lf 9298122879135705120814) (lf 118211393151171) (lf 118211393151171)) (node (lf 9076870067985174806694) (lf 1135033558256894036) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178785) (lf 990876589812301836) (lf 3178785) (lf 3178785)))) (node (node (node (lf 122887) (lf 3457381) (lf 8560027921910960783380) (lf 122887)) (node (lf 26941189316623) (lf 1080989263820882020) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092566125297862) (lf 9298185932829023305780) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523735143) (lf 1022435872064864268) (lf 8523735143) (lf 8523735143))) (node (node (lf 7600842263877932630150) (lf 117656670355484) (lf 11140382752) (lf 7600842263877932630150)) (node (lf 101716973625493) (lf 1080966172666970140) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110882003) (lf 1135039055815114806) (lf 122610110882003) (lf 122610110882003)) (node (lf 8389566549) (lf 1022418281489170468) (lf 8389566549) (lf 8389566549))) (node (node (lf 3825475609) (lf 1116991672560844852) (lf 999906881764360248) (lf 3825475609)) (node (lf 139100906021045) (lf 7896017207143898185774) (lf 139100906021045) (lf 139100906021045)) (node (lf 193520556769360) (lf 9371972922318135263308) (lf 193520556769360) (lf 193520556769360)) (node (lf 1139548160517701820) (lf 15235317828) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 30239724199971) (lf 1008919575154917454) (lf 30239724199971) (lf 30239724199971)) (node (lf 7047028805) (lf 8855473078959908634670) (lf 7047028805) (lf 7047028805)) (node (lf 136904835916005) (lf 9371954913417183887446) (lf 136904835916005) (lf 136904835916005)) (node (lf 3244337) (lf 103363488743436) (lf 3244337) (lf 3244337)))) (node (node (node (lf 598021) (lf 3285391) (lf 9932619796) (lf 598021)) (node (lf 1071953480082833550) (lf 1144040758250029158) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 101553901350691461164236816) (lf 1080966172666970166) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 9372026984762097385646) (lf 1022408384810631188) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14026940557) (lf 138547391594524) (lf 15570108448) (lf 14026940557)) (node (lf 34638307680295) (lf 1080977167783411740) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777753) (lf 1008908577555513402) (lf 1777753) (lf 1777753)) (node (lf 8121147447) (lf 936839988602601510) (lf 8121147447) (lf 8121147447))) (node (node (lf 102264984453258) (lf 125353251864630) (lf 14899707964) (lf 102264984453258)) (node (lf 12617973936) (lf 7600896323561772761134) (lf 12617973936) (lf 12617973936)) (node (lf 811043) (lf 9150548944137946316878) (lf 811043) (lf 811043)) (node (lf 3482023) (lf 124809469689944) (lf 3482023) (lf 3482023))) (node (node (lf 3825541157) (lf 126452897726548) (lf 3825541157) (lf 3825541157)) (node (lf 5302231115) (lf 7600896326860307644468) (lf 5302231115) (lf 5302231115)) (node (lf 9150666052579047833768) (lf 138553766936676) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3359035) (lf 81373390077966) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1253521) (lf 3449251) (lf 828744798566613014) (lf 1253521)) (node (lf 1974449) (lf 1144009971319816220) (lf 1974449) (lf 1974449)) (node (lf 132506252353681) (lf 1144027563506122806) (lf 132506252353681) (lf 132506252353681)) (node (lf 974965) (lf 1022425977131155478) (lf 974965) (lf 974965))) (node (node (lf 14161240211) (lf 11678048302) (lf 990888686185218086) (lf 14161240211)) (node (lf 11511308765289616048152) (lf 1080981565829988380) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136904298930391) (lf 131953878499386) (lf 136904298930391) (lf 136904298930391)) (node (lf 13872496543863466164280) (lf 15235153968) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 122056126677134) (lf 12483354682) (lf 114362363281476) (lf 122056126677134)) (node (lf 125907840311491) (lf 8486430111093989425198) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074085041039229092) (lf 9298276019115222040654) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260687) (lf 7674485122781442850828) (lf 3260687) (lf 3260687))) (node (node (lf 3959808043) (lf 1080981567239487574) (lf 3959808043) (lf 3959808043)) (node (lf 114912724082829) (lf 9150512901047276126260) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941675) (lf 9298194964217533874272) (lf 1941675) (lf 1941675)) (node (lf 3457357) (lf 96766553096206) (lf 3457357) (lf 3457357)))))))
set_option maxRecDepth 524288 in
private def p30637 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x200a306c6cb0b9615f2301c6a7006e00ec961860d0c0619c4117483f90d220fa301c6031e993dde31f858a9ed321dc3b5806a900f201c03546a78c061a9c7a6c27f0cf13c5e03592b503553c3e41e887f11213bce0a2808a9ca7130c2648184904b20943c6c8870f1923ae284808a90df223c43786908d4f4b0c95f8e530d3a1a5447587190ce21a9c8f84e8f831a23e696687908d4f3da478086a70d3a18343018049008e012c0268e8f1cae3bcc12d8f4d09b208fc25988f89df73bec0868827904e1e1644487849df70ef427d4ee9a58e1da2743c7a3032923ae4758e5388fe11ec95d47818f8620b43c048eb8e2619c42ea8f170a964b640248e87008e394c774804b0c061834023825b1e1e23ac77d4ee980963ba278bd2bb08ca3ddc30180470c1a012c12d80491e2e3c047478e571de623ae16e823f11d54b6e07281229eef1ca404585051eed488e0c58773a4461dca96cc50925af11fc04552d58dc21ba46624bdb85160a345ed47d390fe1f4a969c6c510e321fc43886908f8f223c3e3482990ee20a2968c79f0ef3221c3bc52cf831a20a4966c8770f454b2e94d87e4a5930d2466248218dce12d4410858aa58f22243b952c586960d345ad52c38c064b0613f8674a57f1a7430186950ba619cc95ec3d50e294aee28c8f709eef14e47bb52b990221292517ca2f1462022a95bc06b035a4ad63d487688fa346ec3e8476d89f601ac3b6882a900f1dac43b8806a5670d4c33a52b1808e0982528ca4d14a2022a957c0db01154ab60a6808aa5570a14141808aa3ef1ca48fb52a98e521bcc329874e906b1c941a58834a5074a0c3a7481f90fe207a953c14d03ee4a96070808aa5471fb43f352a184da096294fc26d04b94a763ea929b90d2212a94cc52f235948d6392834b2469226644c87df0e8b1c8c3a2868b06294a5e8f0888a86471cac1915295911e20c2949c3911e9548de2ad9236a5231b8431f8742a3b70e442c54323a3b60c8a39ec6230e794a3e2328442a51b0f4c0454799910e1e62945c7a525131db403547dd905a1f723a9c72b0ea54a1e2c885dca50b189433952838d460c8a940c6390e8549fe328867890b7216c2fa474d8dea1d3293ec6bf18191d763ae888ca4f7113c33452798e56082c19352778416184293ac0bd08891d263918748a4e719143a4522b8c9a1d4a41ac6e50e8d1d863b0883485ff01ac91582fea49718e492552718a3e468a287c2ed04c60d52285c50b010e143a937c72b0ea90cae395832aa4db1cac37a875089b70d3c93444d589b61a8426a526b8c8e1c8c372834f0e890fae0e0910a87d30fac1f4802ca4d31c8c397875f24cf1c8c370863f0e89163e2ad858ea4cb0f8c90747398d7e1ce2931c1ef03d215fa42cc5630ace072a3b2c76510b217d239bc73724c317d4445889b10b1497e13b835aa4bb189c90a822d04e2072a1f3c3e707ca00b292dc20524b31cac19152578b46163292ad23d113d494e2b28567005949463718742a49f224c3ffc8690ffd493628b862f0e7d492e3728742a493199c923c88d111e218a922c5d910c1483e319920ea48718e4920c7230e893f0e867905f02da3f0a91fc1a103a11f8605e87bd841609723dbc5610c5a483a3afd2311131107e30386030f7909362ad87e10fca1d743af87b7108e216c126841f0b1d1ef619c8322883f107c2fa47638ec61ef23dcc7b9247b21fc424523b83fe092291cc34723e548de1c8858e9043212c4348820a46b0a3418a523383fe0a3418e47438e461d0a918c89b11151eee43487baa45f072432b81cca45b012c0e4865723f948ae3ed876d90be1db2914c36507510b4e01d81e9033206e2164c2c90d360b4a913c13901ce042c0c792258f0a488e44487a0a443032c0c540f581ea03cc358521f85260c8a90ec0390d9a046a90dc6a30d5e134a25fc4bf098a1ac290cc0390292022a902c591079a481290bc04d06d60f8c1d3521583d607a4116521388720dac1d35211878e0f24207520f8e560814308520d829a0f64904520b8caa0f8c308520580964812904c04b03da022a089c0f10225481e0788149022548160e6802b0755480e1e4842f0911480686f866321a947fe057863304591ea644487a88007012c00151fd83d2012c0cc81cc8007073400b808a80030024001800100d60e4c3b387f7910e1fda8fdc7290dda47da8fcc76511161cda8fbc65b0e9d47d61028233045a0ca404c80dd015d47ce39386290d9e1cf28f8c30b061a022a8f7c3d7011547b68f6873711161d943ef886d062a17c434851ed8bca17a4348831510e221fc3f151eb81de04628f4c07f0a19479e40085f50ec221728f2c48f09c212d28f1c65d0891478644d87dea3bf1c8c14686e5063a46f43a24487a38a14fa240c4810106121a8eec44d07be0fda8edc69b0e794766395820506720c9a8ebc631068e08c28eac723069a191c0ff8749237a0c628e9c62f0a35474614982d0a39f138429f51cd8ac215f28e5c79110ee1df28e4c3050599471e1e88714a38b176441751c18d921c9c8e051c38d9246c28e0c6310e7946fe39187470e9219fc2f18730a37b22748ddc88f0fc146e61458314a36f1c9c39e51b5889a14fa8d9c6d123631c9c3188740a35f0f4c2ef51ad8e521d4a8d5c28d063546a61b283c70d960e1a2ecc89b1131175e2eb80890bb1) (ReplayFast.packedGroup 6 0x1a8497e486d82de3e72434c7252371219e02092da90bf156c7bb485d8c4e4c0242dc62725ed214e1a4923286331c9418c456d8ab215b2085c0310215162e2ad858a835b00cc0d641af806606ba0d5c03303550de601a837886ef00d41bb437b806a0dea052c02f0149029e01780a6815300bc05441238082048a092c041024904860208120821f00c408740b3807e02ca05ac03f016902de01f80b6838b010c0e241c38086070a088c03102210436018810c90a31c948d54395808a0e521cbc045072d0e4e02283928e8f1c8c3a3458d8ab61632409c88f102520ee447883a8edf226c3b748459136211240dc89b1035004642f80108f67217c3d947ab90be1eaa41bc85f10a51f0642f87c08eff217c3bf480990be20223fdc85f0ff51fb643b88508f6321dc3d8479190ee1e423ebc7ed0fad1f3e3f687ce904720dc4114819906e2062400c8371001215e434885a90ab21a4433483d90fe21f23e4c87f0f91205643f88148fd721fc41e44938fd6124a3fac7eb0fe920b63f58856901b1fac40647fd8fd61ff2407c82d10a91f0e41687c28f6b20b43da47ad905a1eb23acc8890eb11fc644487f08f3722243cd4757910e1d5a3d7c8870f5d1a4643a86908ee321cc348476f90da1a422fac85d0be9124e407849280d71dc403547698ede01aa3b3c76900d51d6e3b3806a80231d6c00847598eb200423f3c7e70fda229492052578c6e156c92b52738e4649ca18ac72506290c76392831c862f1c9418b431b8e4a0c6a397c7210e5d1cd639087348adf15642b745738ab215ca2b8c5590ae115d62ac857486d701341b542818c4e0a02985c56526154bd639492f4a5771ca495d48498ac6212297fc62525fd1e6631287988c071c9c301522b8e5248aa39ec7270e791d4e32d87528e9b1ca43a6523f809648fa916c1e9245948be025922ea4c715849315229809a48a23f0c65d0fc14936393924ca64f1914928521f8e56487a909c04d2425481e01c9206a40b07bc90241138072044a0e4c04b0391072e02581ca839b012c0e641d1809607421d5c04d07550ebe02683ae875301341d443a7809a0e9a1d6c04d07591d4639487508e9f1ca43a747558e521d520e7c04b039d02be01b80ae8347159c0d1436f8aca0dba08cc0390231045601c8114817f011c05f459f8ac6167a8f5c03923d504b6024812c822f00e408b411b8072046a2bfc5610afd160e2b085828b3b158c2ce459b8ac6166a2ccc5630b31165e2b18596837300ec0dc4385807a0e121c1c03d07050e2601e8388870f00f41c3438b807a0e2a192c72b06490c9e395832686531cac19445818ac216022c2c5610b091d0639387408e7f1c9c39f473b8e4e1cea98bc721262d4c4e39093128c1b188430652e58c4e4b9242cc04b10b146a601e91a88eaf1d5c008476b80d61dac43b87bf04d54c961a1835ea64707042d3911c86db0eac2b2836d0d614c8624a849700594c7e86591550a7a456a77dc13d006a3bea98ec63f0b1910a610080db01be096c8fe822e86d710a41b583a8a6371a5c34f8714a633011c025825aa62f1c9468153158d96172c38a53138e4637d23a5c6430dc21d2a988c5670c1606e411751c78ab2156c7064281850211c2807d00f047e44322bec6cb238e15f2987d0a902c63ee238fc6470c7e2f0238ec71d0d261c7a986c8eb0aad41767e0905d02da4332985c3cb07a20dba475c50711d54c260b0816d1f3d4c1e2848554a60b14842ab52ff8c9e119433c44718c9e11c433c52fb8c9e174c235867280db4b9403652e78fce1fb497347df8e421f7a8fcc5d9107101b601c803b25c601b24c3c34d069225c2425c55b0c861ba4982406d8c06288c97d803d0c1a4c0c97a806d11ce24cc48c89470c361af40ff884a80db180c511930300d9212e1a692fe80db4bd497d8721007a18340368901130a293413f92b5069a191c91885a1237228ec3f2855b0dc221a4425858d0382257a036c6c125ea4bec01b806d002e00ec03d861b23f20724978898711da243c481827f045e0d2c31f81fd213d261e97d898706920d3c4ca498780da01ec00b81c925e24bec01b803b130d47e68fc88e8a52b1514446d295111947e697a92fb23f225341a68970a3f3186c36092f525f600dc01d91f90c8e09fc11781fd213e4bec4a64987a3f209fc11781fd0c8e186c360909f130d4c160e0858c930f49a44c35303806e00ec196930184fe08d297fc647213f1c8484f52fd8d32130438c51f9807a18348fc8a4ca5f700ec01b92f68f731ee412452f98d7a186c398c7210e614bc62b192f0a5ef09fc102822ea5eb1bb495d52f3a1de4164153913c8f3300dc01e84770831055e3cc81568e671c8439951b983fe46e2978c5c10dde2122109c2130c214bbe81c8fad02ce428a976c64f08da19e2918c5c10c9619d284fc731113348c444c480590d220127d2cf9d1f4a059c84f4f9d82c205b47ce51f98c361b043908995121e07fc14583150fbf47e43ef4efb893e3bea975c29d0d614ba639281ff06920c52973c8a524cd4b9601b803b04e2080411752e3860a4b861a182c8a5bf1eec3f252dd83aa3baa774c06b1dd202a2966c03d230d4b0e327846d0ce54afe08488dea57719343a752b5806e00ec33a8607045d3d3632692c09093192c2cc48038ca209dc33a460d8ac21832353c84910fe)) (q (ReplayFast.packedGroup 6 0x185ca4cc6c10e5d525e319840ea92b16248d2549388aa14fa9dbc62d276d52461a58b4ea91f4914332548d8d7e1cbaa45c5d500da022a093c0270042049c9905489848e070aa43c12d01f303ec07c86b0a90b0f8c32e946a838f071c32b8258821f039408744198bee18142094411883217f420854838b120712a40c14503da0c3aa3fc78d024151f62ff860f082951ee013802302bd51e607381610219519615f81168f2f1c4c1ec85dd0b0a1c4ca3286210bb9111e3fe87968883110422352b78a7a46823d7c0430066065c95b81c50f5e1e9c3ad85ad03591dde1bb87f50eed51de070848aa8eb01fc28954738812122aa38c0df0911002e090800b038551be1e683aca8db17dc3028414a8d718cc99b478b8fea1e2aa34c663234d4ade01985a90b464adaa33c5a306f1519638985dea863185ca18546387723da2a30c5fd0c1e08b2a2fc6d10e8151761ff840b0c21516e0ef8033008204d4944545981fa026418f815ea8af03f4358545581ca0432a29c19d037151462a6850c83d307a40e4544f82160014052544d899204b2a25c4ad0a1951260788114a88f1c4c1875445885e133c1d35443813202baa20c7af0f4d1dee04780b5014e4b1c3bd479d81d2056409187910f391d162ec91e10e8950fe392943b287b215c3f288a10e8950ee343868f28734904a1bd1bd062950d604d80df015d50ce0f881b8a8634924397540387d2500a946c03d251950be41e86fea85b123c6c7542b8d6e1b6437f888110f220fc2ec856d2853178c92054278ede21e2a12c28d08511a2e3458314a847075c0ea90e2a843024c05a541f81a603247f2541d87823d52a0dc769101e16eaa0cc48f1b21505e9a48732a6434c8426b53678d824d9aa0ac1ff0495476e1e391daa82720f444f5411832e06aaa07d1cd0702476aa06c14b0235502e3af8734a81313840849407891e1292a02c7850f1d500e32a8610a803474c8db53ff8c8e49029fec10905594fee0f09288a7f3082c8fb86a306554fde35a8732864f0c9419386a30c0e1d3a9fac61d27b94fce3648714a7e3181c19553ef834a15ba9f6c6550dee0e942cb53eb866221a29f4c26d06860d6a9f3c33924b54f9635f8732a7c71b448db539986764e5c9cc91b6a7c31b441a291b6a7bf080412e53dd86ea15d29edc3e90c214cf6369933ca7b31cbc3af8746a7af08cc2068584a7ab204c44e53c789fe4f1a9cac751235a1a8c9ca443f88c60f8c32a843ea7a718ac36991cca6c71b2c9b153d19026207220fc751235a1a8c20f53cf8dda1d429e6c4e70e012efe3238bbea7971bbc9dd53c984da0d6a9e3c6f127754d563609354a78b1ccc9d5832d18524f0e149925aa7831bb49dd53bf89c612da9d0c28d27414ef627184a0a7771b341828718a773181c9bc53b7836e15fa9dad25510954a760e0884b253a0b929d9c55b0dd221c29d8c20f064d4ebe2d08598a75b082c9bc53ab866a4ea63608732a74f1dbc445528ba516062a9d2c089010a14529d1c1c122194e861448be6a3931b348e4539f8c1e08c29ced39d189a0cbc689539d866a0ccc5f3539b83da073a9ccc5f70bfe21f29cbc6930d361d3c9cac60724b14e4e03f848aa7230a4c166534f891e4d3a9c7c1b7271b18b42c2538b8cba18429c4c2ed0e014e1e37184e10e8e47142a0538585261ac29c1c815107a21c425282a10e01201e403845ca70322743ae872ea6ff186c35e872ea6fb08149bc41b1836208b29b1c6ef26c510fe1d2843ea6f720bc2a05379866e487a9bbc5bf0e294dd61b48382a6e71bcc9b8c6530ea94dbe1828716905f20c4417875d0bb21cbc2f18742a6db0e3425a481b80460a7240bc6c3091e128440b8811107e206c2b684b526d716841c68596a6c716fc931c5970b3a17dc32b926326c607229b4c75f0e614d9e084833509521cc49b2c81911294d8e0cc857ea6c30d941d3535fa65211349aed2f711294cd628b93348b8f141c2e38714a6b74354869841d1fd54d660f781c8a6af0ad408b5355866a1cc29a9c6bf26514d461bb87f500d54d3e27184b48e7718a4367873aa69b0f2c1e68714a69721fc37e9083908a21e22e7d0d921a612cc841457d8b9e15f21c0c62b0702473299cc62926714b6e36492db07b21c629a4c75d10f51cde1ef8736a68f11bc2aa534583f6176a9a1c6b70b4a1bfa3e1c6312655082612e825f04120732134c7690f8609a29a0c5a524671874919533f88c6145c2a9533d836e0b2a8efd1df234d423e84784b322dd4cee3c6875aa6731b3c8e653378402184299ac62f0e754cce23183e3087d4cc613a827301154cbe32d91aca65b128440c8840a6570d1c8db53298c3e1cba98ec6f523ed4c4619d91f2a60319643a652fd89ce468297bc7610a7d14ae32c852b0ea91cde39081ff06661cda96dc6c90e2d4b660fc85daa3db09f48f652838d7213ac37e525d8f8609aa919c3750ad9489e27386fc863b07fc18e51ff83f2177a8fac6ed0cb21d52220c605088147b613c808aa3bf451437d91a0a3b70d941d551b98eae1d6a8d5c4e30df90936324824c9dd300bc7744f9d8e5647d2214c72123d909be13784289eef158498848218ab6208244dc47d25b1223e025925c911305849134887806e47fa2bec5610af921fe37391da90fb1ca494148778696477a43ac55b26391d2e391874a90e7) (ReplayFast.packedGroup 6 0x5947c655578da21b3c0dc532b8c621a5c9954e399c7205c40b28e2eaaab182c2b085672a9202bc04080dd2aa706e4116555189663a2241dc56f1076211aaa7c09f24a5400e8018b12aa9b3a6c29e8e98aa93182caa44f038a7a3c2a72ece5d1d7e3c0c1548e60aa9703147275549846650cc1185287893e4a1aaa3ce5b027a3abaaa2c2a50276042aa9ac13101ca048296ec2d905f530f62b08563187230f42d38c3a9d9f54d496e8eceaa870aa4a085541828204e47354e95a5121e1c0864e399d2a058c71c553f807600dc11940a58196024405254338ac2159ca19553d82961452a9dc32f19c9312e0a180ef022931166258c449cbb54ec73182a31cb954ee15282a71d8154e606d80972a6f1024057553583c2076c75d4ec3806a00cc7614f17832e3c5aa99d53302de059472c55339cc6058474a411182221d9aa98c0cb01a638f2a27c785289d04463c28110aa5f10341c44efd9dfa38e40b68e629dfb05bc77e552d803601bc057552b845a54a615f8a34aa4f3d5429e8f62a42b025c05f4f5fa42a073277ec1711c553b4e7698efd03ae3baa769c1e503b63b4a7a9cf530a7a3d7aa92ce6b0a7a39a2a91c671268954860b080e71df5547e9738f78a91f1854a4752e78ac2158c973551d8246209427a550d81e20462973d2e72a1a546e2d385ab1639312e2d18c4aaa3351fc3cf4a358ac2159c51a5517a3c21f12a8ac1330245544e02280411cfd544634f86ab0ac6159426c84d7085e0ea2a87cf791ece1bec78a550d8ac2158c59385a5163d111605c8444aa17158c2b381ccaa1315842b381f50371541e79f849f1ecd54162b08565070d540603b808101be03847bb5481847e09a2a39d2c7014951367b38f590a7a3ae29dbc403070b0f3c1c2534d84f607ec33a49e78072279a973c5610ac62cbe5908b2f0b462ca295ec14902354a1e2b0856315e22bbc2d18aeca4070f3c06f84070915405e2b0856300ea01cc2ed5013869a4b9c4344e419c8205b47375003962a168c58b4fef81be51ca7f1cf6900a93a1606f84829caf1a7c34b83d72579291e34f8697269928d60f981b8940b3d1c7af84b31d09279e078809924a527662b08563010e02142ed49d19c9205b473b494187ae19c449ac0e1091116e631c86d92481164e36993b681f30f3407c404f8082013c7f045918bee17fc12e457b8c5a4732160c147289903ee0a384c90796144207cc1ef250d01461b28386809f011480a80fb00a2010c7fc8045202a013c902901f01f24064160808701120f1c0969013004e03dc07781cd1fc63f7c2c8849f13ce274437d84e72006520414f88891fd50b0607c9019008a40540218ff9240a407c160812d028605147ef90030e3a1bec4f38a05093e1384809901b146a0d949b083830a5a100c2aa42c180a2011480a8029004e03bc1d58fdf0b2215ec36983872026127c4f389d90df615ac80182c11fdd15ee02880431ff2520480186fb13ce250424f82a720263fbc2bd83868b23011480a80431ff2164c34986cd23521b2ca8090131fde127c2b589d881f3011480a80431ff2481480f8051028e0f2c096851101de1b348d487110d963f7c809900305a63fbc153856b126901460218ff9008a405472b8e5500a2051c26483cb025a00a407c8595075501467f58051008a405407dc4cf2039015e3d087850215014680c80431ff2011480a8a470b0e16442ca920300a2407a02ac7a30325014672a8e5701f2405c0218ff9008a4054028805300ae015407d90030df6279c096808702863f7c0c9849f0f46404c3f683650b7215a41c340fb828a5204096829701f61ac2523d01900863fe4022901523b6404ca8291fd240a3fbc2c1901f0ad627644fd84e3148d54169029505028a1c72a82c12d240a009c38e944583da0732909c0ef028604b2901c5910b2a1c5280bc0431ff2011480a8e571caa14ec29e9017203a0f242179445099e484c1d68029005616442c9812d010a01fc0e492030906189433a824f0cd9540e36086bd168954060dc82d303ea1662a7fc6a30d3647341b29262a9fb0a641069258a6b3167c9ac8596a9f718cc11941138296044aa52c6b7294953e6376874ea9ef03841ad54f581ba0384209466d8cde19b430854f3a3e2022c2ea871ca9e31b9492054ef804e06e2a76c64b0b8219ca9f1c33f27c553ae9b4874286470814191467da55619ee33e85f70cf553a631284770ce521fe2ad887ea9cf4aeca72c6a327cd538e364873ca9c31b7427394df8e5e53769a486fca9b70a24375876e8f5f07843d7534b8c76156c2d3934aa9b3211444554d79126215433254d5874a1bdc2694e879ed23a1aa69d381264d53462d08664a99f16ac37e520b8ac6482aa66c6590e9d532e44f883d0df95326a5186fc8f8f1f1c43d54c7868e18c439f54c5a48217bc18a449b8f9220f443882ad09361c02a61c6ff298320f443254bf8dee165aa5ec5bd0c9619caa5dc5010aa91d36326874ca973504c92054b78ada0fcca5ac80110810a86150876ea96718bc9f0548f8c721b642d5948f248152c6116823304fa02baa57c6a3059552b630b8734a943528445054ab836e18b411654a99076218aa17d42f113d529e2d5856f29461bfaa52c5ab0ad9528e41d887aa7df20fc9f754a190aa199aa4fc6170e5d527636083310e6149169228742a937))) (q (q (ReplayFast.packedGroup 6 0x384670885a51c35387e2d58e1ea94f1854a535655813602bab29c76f107149d61f19274aca317dc302840eac9f1bbc2cc436786ce0e0ab26c1a5078f1b2c2df93630afe160c1e383650c560e0ab25cb371606592636e84e30e01591e02683a300594676271919cac8b168c7115643908a2182b20c5a71c1d58fe0248047030958f636d86370b4e163484186feab9f1ae4ae7563b8a5a02f40c152758cba49d2b1cc20b065558de36887c2a7df16ac35b8615294216e413188a127de08b2b1ac27f2c67189c33c47d583fe0a340e082e504921eec3ea54af8d2652ba0d8c203036158c605c8440ac5f194413886270cea08b42d081a52c5b186c35e856eac5704740bf56298c4e081411656278b565896a1785b88f7307043dc960cac4707ec2f054a18c7218542dc85ab294158862d2884aac3f194410082710c4e0964169822cac3b08043138610ac371b142d59608ac3317dc349874eac2f0d6c1ac826305da530ea618666ac2b008c10194b0864718c419156138b56584241dc6150b4620ecb065611869e58249b4d4130b714b5e9b4924088fb11f496b560fa93a4a5c9f5560d8b46212ab05c2ed06ad582617886df0dfd57c61db95f0a917174ca4554038ac6500ab00c6172c0157fe30b95fea7af18ac9eb56078d364f9aab0c1392ac113de09e84f6aaef0eccabb42c382920b0a9a5c6e726950db6026836c8fcf1b943f34e8f81d23a3aae6c6d92b9908d60998234aaab17e4aaa412780f2049a3cbc1fb0f2d503e315940ea87717aca1d4f778bf23dda444c031111153c631c94f0aad70324ab54395877e0e52ab4c1372ad1550e0ea9542a69b189c9a6477b81861deaa41c1db290552ee29494baa68f14b49a345c78dde171ab02c33927914d0e36d9342ac070f4428853718de64dc2afcc1472bf110161eb8404856707cc159556f8a9655baa23c1fb288d55ee1e8957aa8230754a0855018bf25402a52c615294955262fc9548814b058c05254658292519243fc64110fd52f631094bca83f0354a0f48758dc221d2433c13110cd217e370885e90a71c94429404f807e013a028c3c700a1485606b9214a71f0f44a8253618da64e3a301c3c726c10dae1e4836a8bf717ec301522d833248b2914c3c724511f9e1a587e7246958069c094f0abd30a5caf455ffa6d253c2afed2a3112e1cca2e6c5cd0701178e2f185e928714dc629a9370abf70f6428a52ad83ee4ab2afcc4cb02593e160a48f84ab830e0cae08386abef0f0406a875aabeb0f2421783ac9f0b3e14ac155f1806a011409b95f12ab61df43c980b3000a55a22cec6f70b3957ce04480870392009c09655f1808204dc7b455ef83b615ac0cb81acabdb1b2c2bf460f8c4e19da224c6070c1e1122af5c0df0812510a2bbc5f70c0e08b2202c4050aee0e2a8f7c0db017d028e0fc91ee8143028c0508610ab67037cad955e9852a00b20f4c19903d155661b29558abcf10d4af2c0db0905578e32783e30c4a1842a8bd51705591f4614682eb0fa20c52af0c6f525754e163959384abbf0a5414b83e8abbb0f7c1f948738d924cd2350c6990d421c6226ac4d50de221cc26955db87920ea2a3ac7790f1a02d4002812084bf020ca3a425784be181c12b424b8c7a092aaecc55b0c6e1d92aebc20104da164411855d5914a1d22ae9c6c129d55746449883f0ae9573e37384e32695573635a94eaab9707fc43b55c98c96165a410c3910b4a2082a2ac13128a9571e944882b09f157160698e86aae318842bf5457874e55c41d540ff81fe515aae1c08f0186029aae0c62b0afd56fe10b8610ab7b003c0d655bba8ba02baadcc03507764a22adbc53d032556d61e5808aaad7024cab5558182c600bc06981332b0103d6385871101e9209e0228e8689ef043441384f6ab67101c057553781be54da11ac161031908ae11585ff046956c62238396ab5f05b4a27c195289e1e82a23c14d288d015e02b818cab5b0f4c1c3457b8af606e2ad5c40d015d56a60a6871307b21442a8cd5190315489608592250315569e1b283c7070556962038482ab470f4428655a1819e0fc4053559f8122029aacec3b507253a3e0998e8f0245566e0fd808aab3304d40f3812105fa1f743ca55978bfa1122acac08f018602d2ac9c5cb2b23188433a558f81ee04b2ac6c09701ae02baac5c0ef0581562632c91acaac703c4ab15463808a518aac3c015003a022aac2c0130036022a90ed21d0229560e07a8114a89f4b1ca27558180824a2aabfc005014d55f608b921da43a03d2abdc40d070555e637886ef075555de022836126a10ace15981b8aaeb07ec2ee42c3822e0ad416186b0aae711bc47555718caa1662a3cc13928f1027615d92068137026c04e8610aadf0f540a384c70a1955b612380b2aad7107405a5301847e02ca74ac0311d292af655e8a8f06622c8a1cac3610b120e52216c42d086e18423fcc3b306c20e4c1bb87f10ff14b0e35a87308a6314c498042558c424b0a128c25104aa1842ab4c4b302454b760ec92dcaacf1da43ee82faaacb020c0408387005606e29fdc033026e01041e293fa875f0eb41d78083004a02faab1c14b022947a604191e8835f07540cb81ae9fc703447f15561831a557e912810caabb0f1c21e9360a3df03848f7555b806a0ef49445559879e100c1c14f8585864af2436c86d1f0a) (ReplayFast.packedGroup 6 0x44623a0cdd92e720644b62833b2e1218c49f39607050e1d04b6e851b0c621d0410293d71ba60694b8f86b9113e1f246118b0505e2042415756dd83225c249f382871ba65b74b8f57398322487cb62573786060c04955808b08f619e2b99c559274e4dfab91c2f105120cd49fe56df873e0dbab62c1910a3a2c149be8c2305e25b128b6c34f27fd064664e8191247245b2b52c4e30d725a92a1dc26d2e45498e8e695a724c54cde32e9336a2db33e414686df2e6e5ccc39286b90df250ecb9c850b1bb2373c5da8dab255215642d5886f09c6175c423887b22da5b7c16c8702ae735cdc6ec96bf8dea5afab29d6532ce15cde64e8cf903225cdc1968345235e308ab9bc19123e633e4146943b069616e4b6ed70d1b9d50eeb998dd2a35f0bc41a5828d0db21c94b66943b09350f4e9b083d30b2606dc8d78025010207e4b6e5735ae1a16e2b99c1912e130d1cb84572f83e615dc9a656c983821f8c3e982e4a6d716844014bb5891e36aa5d9c89f24812bee247971f113e207c41e96e084bb14cc05e825c8ee30f7c332936b0841064664e8dd72d9233e43b881912e5e2ecc98e86f90a160a3436f87250d722bec4488bb5091e138c438851d1eb52ece35c8bb2ae5f1ae49b886530de6374c30b872f11225ba46d54771851a064439286610ee15b8636f84e32c920b6c25b4191993a0d2c6ec418f831e01840c851e38ab65cba428d68510a12ed6448883d11264a6c6dc8dbb0b1a0b64b704afb8e4a1ae4b758afb0ab62c525d9c349176a2ecc30b872f1126224494d883d2e651126232928484bb19749f683a523c6112422083e304ba0f5c13b9476ae6759ec16c858cae6304a4afd4afb95f62c5c58a972f8b4e5ac2b7cc3332df25baab96c3332d115cae401825703de0822b94c14502595c2e310970aae4f18e4b00572583fe1d92b91c2012955208e32786788ee34aa436f86b91ba63744af0922b0ab636ac24784e30ee2208c29b84b5072235922f5c5eb10e15a1e35c85ab2d0d53262d594c929494f8ea86811905360c9290fc33f243e17fc9f153418d724d02b90c1c10b195c7e36c9280ae3b2064252571b8c724942b8cc27f25fd5ac635c848f2d615c5e2b185d71ef15a9e24796a6ae2b0a2c15856a58ede204443c96a4a3030dd48c0527f84ee49fab89c6dd25715c4614586d928730d3432381ff28714ae635c848f09c61dbc95c570f90121f6ab86c5ab0ab21b6439186b91142227c41f883d2d0e21c29eec61d27ba48cc0d285a10aee19d239fc6230e7d5c2e2de86748ecb19241ef8764ae1309fc1ad5707817a0612b82c8f902495c0e0f3928aae03181c11856ff8c4e08baa14d4290e5d5bf61bf836eadf71ae427782f90e015be644585d923c25312b7bc6450e855bd631382308b1f18fc2c756f3869a4ffab78d6e911215bbe145969aaddb0a2c0ff831a9bef16ac6fb56eb86661ccab74c6dd09c6123c40f883d096a4dac8d556e78d72123c27186dd1e3e21c2afec3312bf95b9614593a729395b8e30a8856adc31ae4b24967b1b715b7e6e9858d1ba15b76057822aadb71b3c2bf56d9807600e4168543f8c8a0f7ca1f56d7874a4d628fcc5b923f259c2b6ad077233e127c8c156d3836e15da348c7230d215af639291bb2d795b4644585d90b715b3e31c861725ad5b363f196cc8d2350ec348887125465b3644f94c4a87717c4a1d56cb830a060404f80bead9314748b855fdabfa21a293bc65124ed5b1e8ad914f093e4162b0ec6512c395b1608496c3a2864af483b56c1a1b641dc0b68fd4ad7f14d43a856bdad3221ba937c6f50a6a49bab5dc6f310915ae623296b787c6104a1c5c3cf07155ad6397937f0c3e34e2b35d37f1a0d4cee99d812281430284b354f9b82e63e6ab59c6530b2d5ac636e942723554cde318932b266d5abe1e8838aa3cf479caee488189d61ae4b3885ab2d5620fc34488810df95ab601e803b0b095aa61b896a8ad571ae41ba932d2ce1597e247965eacff0584b3f53bf891e4efab54c81509415a9e27196a5a3565a3eb4784a0ad47168433b56a18e665a7e3e78896ad3b08741645689851a1afcb4452758a5a49d2b4dc6bf0e42123cb3256998be21a3c18a5689891e5a22b4bc44b0a9d5a562b58378ad270dd4aee56918212251ab47c5a106e2473293ac46324e95a363778596ad170f7c42b47378c3e192439b56898dd610a2b43c6fd09325292b42c1610949167e025804d0b3d1eceb4089008387070c3d98792a84b1b7ca12449b8dbe0a2424d458d8c6e169c36d858cad0720fcb3856818c5a1602b3fc0e70272015ab3ec031006a12a2b3dc5a70db61bfab32c55b2cc94bae014802b25d559e622795dc802300443c95677894259d640c8770a3571ae48d556498d7259229dec48f277959ce31d9666ace30dd4a52566f8132057ab36d1e1102146ae36e91aaacd703fc0af56698c2a16ac3325667889e1992a54c63b0b5618541ba844f294a52a433254b1836e0f4c01294b0accb1b9c43853af8f762154124866703764ebab31c5a10b25598632986f30b31597e27184a489371ae424d565d87a20e0ab2dc03b006e08aa9dfc6dd277d0f4e9b0859307a60e0a69ec6190c2a34f21fcc3df07f1596682a8fbd02da4322b2bc173219158f60a49448867b0814149833d065149ee31d927a9c4b0704b1e4e1b9c4a)) (q (ReplayFast.packedGroup 6 0x64427586b90dbe0d2c2dc889f107a1c0417886fd0b4e16844518761102a0a34b9a84b10e4a5b4c8eb85930322205437c8ddb1ace4fb42858dad270e1d040b796e6a3af309c6128bfd0c621b3cb5393ed18251cfe8d784b10696475c8d8819109d61ae436f8b0b15161cfc178827f0a361c0497f887915b6176493951d7a35e46c40c884eb09620d2c36f96cd1852475c28d873ea3af13ac35c827f25fe2ff4939889f107a4e241af51af896247cc8d791d72c6e0d2c2dc889f107a5d7e6c3961b1809475eb1b834b051a5cd42dc889f0f9212c48f98c252a2e2c1a8d7d1d71b1658dc61491af065e2c2a8ebc4b1249a1be48eb54cf8d6e533ab66c34b0dbe0a3417886bb065e1c0441e96cca66f1c9c99b5557a8722e328ebc62327c21cf413f943506be5cbc57d95570046080c05791d6aebb0b4cb5a91fcaeb71adc30e856eae7f189ca1a573984fe5cfaa1ac27f045615dc11694352c695bee226973889630cb4ba883472eaa0cb41a5828d0dbe12c4b66883d0fa61f24a1c82f10d76582415682ab05ce0b9438081db09ce5bec3ca88668cbb02f4136865d27bd5bee0cb96faaeb3139c29f5739ae724772babc3c51ed112c6196975109620d1cbaac34318595d4e100865104e2096243bc47710ed5d4636f86b5285512c635d84b0ae97169c43f573f8c464bb2b9cc1630a855bee3da87ad038a4d0c0d6562588aa523a258c32d0dbe0d2c14686912d9a20f43e987c92c4a0bc4b0482ad0e020b9c0728131078a12c4a8e43a5874a1372224c64f08915be63138802ada7114429f567b8c46200ab12c343068e0cb435c9625235e30b2b12c6df2855585e3229240aa2f1ae414697388b8b58d433a85c508f950ae146834b0bc61cc4a8b974aa3a7416481c816502e240b4a218f94a2db080412d4bb5865e2d2257dc08100fe0c3a43bc62524fd1e76108821f0c2116760b58fac84eb589437f42738b4219ea125c1910496340c13a82730b3a0d3c9e48b628b3b2f8c36f86b92ea233fc13f862725da33443229241113e227441e875d2c124ca42d084b5198d09d636f8afb19da497c5b1916d113e20f43ce964884e7340c1398cff04ea0d3c92f8b6284eb340c1398cff0dbe1ae413a8b6322da22743ae9329198e11dc9bf8cfb04fe5b4cb1a427584ee0d7c13b897d12fe0bb4181830108fa49fc33d86210c4a168467d8cc706ea50aa139c97d12fe1b7c35c86390c2e5d441a78b6306b609cc13a83592c2e0c0c2d085a7011633f41ce94be84971b7c35c828d069616741258bb52df22a2a25ac4770cf5092e1a5828d0e461b7c35c8c2d05e2092c6da848f09c621dc6f6925f175a191c920889f0fa6207c41e966505ca12d43818de703760e342d0864b0b3521de2dc94130b31092e61682f106960a3435c824b1bda497c5d691d3161d167636f81910d72167443b828d06965be4ba9827f0c4e4bb456d86452482228444e929b0eba4ca4565847724fe19ecb1a8a770b42192c4258b0890ef21dc6f655f78a524cf4afb84770a0214842a856258b4211f433d55f7850611f499ec5292976155427e92aa90ef0a3436f86b9161e4cf42d0925f175a191c0ff943910ee05940b590db1f5a09fc29084090cf54cf636f925f175a45b444f883d0dfe1e7613f960a8b6b1944b1a459d8696064435c9727069616e444f828d2e6a1c8c36f86b91bbe16746da848f1e6e21c22cec34b0b72227c41e86df0b2606dc2d096250dfa0bb426f933d295e0b243578c4b0a52135a2cccdb52e7e30b2125c34b0d725c9c1a585b9113a46ec44f883d0fa6228440287bb0c7212b414686df0d7228945108c2d05e246bc19796092df60b9cb3d870105ca16842da8de703761bdc9f6859d0b3235bc1c68657175a07fc42980e90f3a048c04983e10f1a092cafb8422aea75be458556778ab20dd4b3b55cb8f7e099a292c6472b9510fe292843e95f733fc6818ced15f65d4635c97268a1f185c3978891107a1bfc2879430851f157c147876ead2f1bf433284df2d2d0dfe31583e706fe00b2b25c6b90df22a64178964aae9f59c4a51961aae9b1b4cb53437f86fe103ab53c6b92d4d594e35c85592ca55a1e41e86b90ab25a1aba5c5e325ad545e44585ef23c248d2a12c333284946c61a291b0a3a70424197951710d146c636893e123a646c2ba4c10305915d1e13f94aaae471ae4b9157458c361f7ab43d68710e15d0e0db9361081a08aaa5fc657297d498e37b9262ae830694b6d573f85e25922b9ec64b0dee16f42cb573b8ebe4dfab85c5e32e155ce61788109065e0ab295cc1ff051a1b7c35c848f10e21f8c429831502d24ae2b85d2d70bde1f7ab6bc6f72dad5b7631386748fbf1f7c18a56b58c965c2ab2fcf65274d532635c8375299157fe30b87210d721cbcb998893112220fc41e9686a53f18e4aff4bb5866246ba3dbc64b2dd106460c88c9c8e831ae4b2f419183220ce40c887412732375c3a08191272a06443a093990a3a476410294fd02f24a7c0bb97390e8214d45da86f90a16064410293e705364e6428e87210d464aec143869b26fa53f436f87b70bfa54fc50583e72d6a36ac2718f5b2d491ede0c8874127ce1a8c95d86ad26fa1edc90796b4a53f196c94f56b58d725ad4448883d2db95ce632981d127ad5b766118dd32c36373ab62c1f724314f5e8b8909905c6) (ReplayFast.packedGroup 6 0x4dfaa2fc6292d5906de13f834326c206dca55857710ba081cad99634a82f0dd4a0b54358b7a1602a14c5a52682528c94152638b4a498aa13c34528bd479e1ef91e6a82f1134aee54118c2a22162d594cf29824fba2f5c07f0909096e31686b90686096a2b9d29710f103eeb5f80eb16221ae436f80fb04ea064427587c7185e153c6fa83332dd62244445883d23c21c0443c82ed175e09dc992427581d628b451586b90dbe153c6fa83332dd6224444587c9107a4784a8b8879185e2ebc13b827506b9153e07586b90c464f84617832f2a2e1f143e791e1110a21e4b048baf0b4259ea07dc0eb16221ae436f86f91bde15cc6fa83332dd62244445883d23c221e45d7854f032214742759283233e45c438085a10b4e0b6c6f4909901f652fa2a7c0eb162215cc6fa86b92dd622443e49517185e224c42a87ff1bde1b7c14695ff1bc2185c3928529282234dc2909663107a1ae437e96970a9e17aaa08c0eb1bde1b7c14685731bea57fc6f08b1106661ae4b75888b23c221e45d788910f92545c61792751ae218ecb3183430a1d15ce2b980eb1622064427587c7236230ba3e3c6b90dbe0bc4a8b87c70e014fbe31d84510cc915ce0758def0c6203ac35c933b1a6e2c449f08c2f2a2e5d3c3e78de1110a1b3c2b99608a6770d1c92652e986922d2a93dc62927c1498e9a49282a107420c941473f8c521b3c27586b9102a20f439f51dd86e2168499c4d438dbe0bc41988bf9a82e1c022f6c70105e231422a7c48d0d72137c24c854f08960fccaee85ed1ae25a5ca6a85a71bd121e614692e88ed31cbc99486171a851d363b7887b10221cfeb4792828c1f3104b3b8bf88ae716842d392631bd112c635c85ab2cee350a249cc4f1882115e2ac9427299d114e293874c87a707fc18a43a58c3249ea1b1c63b08a259a218bc6f7074909ceb1b8c2884b71be40db859326c252c41e996150b42569c30382010dfe4d6417694ae849736142738d808407080c0e441b18b42164c6ef41878c721992076c0cb251503ae43c824b0e7e0d2c36f828d0e4a50a412d8835175a377c450889f1146191c0ff94390a4a156435b883f0f764a6c3e9883d10e21d84076962104e612340c383ed01d6582494186ff0dfa0bd417984df09e2139c58781651442379c6da845723ae35bc2a1845300d61dac3b4849304921eb41b194110ae503ae14686df06961cfc125887904b62eb4a148ddf106a228494d96210e4a1adc2ac889f10e216ac6f6827f036203ac6f341b18e7e21e45874187851a1b7c1a5873f049621e412d8835113e1f4c1398bad2852377c450929b2c421c9435b855910e220f4a1c84b12a3a37b413f8627161e0cbc6f38d35185a192c30e81b1062e03ac6b786fd2dae139c6da40eb8c9628842d885af0b42183c22586df113e1f4c13988a30ec2589c2a1853f05ce061c0c484e701d64cea18bc8a10ffe477422688a30ec222748dd96fb0a8605c418b425b906a1b7c1a5873f049621e4a148ddf04da0804258889f114620f43b0825b0c664fbc6f686511b1e13ac9ed96a32505096e14686df0696227c3e9827311461d8441e88a1107e1cfc12588792852377c1368201096254746f686270ca208c4116958d034a096c0dd82e52c4e4a0ca1a56278b421becb12d3db0c1d547643c824b0e7e0d2c14696252e6a26b422b5435aeb634a2a14c87904961cfc36f9429106a227c41e8bad286a30b42c985a12506363aa1ac8790e7e1b7c1469439065e2c3aa14c8790e7e12c4a1d8c2d0c5a12c4100826d045a069443c824b0e7e1b7c14682f12852227c41a54298d761f2441e82ab0e020cbc2758af4959f187c30d8ace90f350a4ba883330d6a092c1a586df10f22ba427586fd0b42164c583861b27b150a6ba8833106662a2a43cc87b10f21d742ec9428a7b7112c29f53898c9e4f6a9c3c34b2e4d4dae136835485d704dca8e427380860104175424b869609cc39f84b10622092c9b586b52c5e4a7a9b5c73f1b1d4d4630f968a84eb0bb4180830304e9364e325963484e7364c39f84b10622092c6c293510e7e12c41a586df27124dac30386350c96194492088a1253609ccba8833306625d1c54342739a52367c5c8827f08ee09cc425535187da1cfc25893890c42363cba8833306622a1c0db94349b274d4439f84b10622092c9c393892c4e4dac6c9562786961b7c31a864b0ca24904450929b2c4e5d44b17c33315d1589e6cf962117214dae39f96272ea20ccc9b58ac8ac4f34a49b5c4772c694d4639f84b10622092c39f938726d6364e6c9935115d54e266d1935115e14dae30e86b70ab21cfc258834b0dbe1c949b5975106662bc413f862725da2b6432283df2482228441f885724e607f4b178a74a6d718742ac83ed1b4609fc313943525da06946aa864507be4904450883f24e615bc9b58b90a70f3664576935186665d42939c7250c8e07fc42b51d78a6653528d7c6bb2c111cfe1a591d70b72227c41e873f235e12c49394457869616e4450883f113e1b7c14687250ab21adca509627291e529443880d505ea0bcc22b836326a149ce8f991b12ebd475e39f84b106962ba46c5862327c23014197914a8e7f46bc1a586df051a1ae40c884eb0e7e16e4b9a889f1146205441e87610dfa1c042d085a705e2475c5458b0716121b4431496d32d4e2b6c9f68af8a3af)))) (q (q (q (ReplayFast.packedGroup 6 0x1b7c1468725051e22444458815103e20f443893b323c217c424984e32356350c2d0854f1d6e2144548428fa6525bac399872f0662185c5428a9308ee1934b1a41058d721b7c392828d04ea5ccc396825b01f61be414781910a1613ac25885f10ab617942ae855f1eb61cbc2918891111622541f68815103e20f48f087612cfa129425092830e020dc41df85a105ea0bcc1bc87f30fde1fc440785b727a604143b4854f0ece2c740c484590a89041657e89fb020912c635c87252e6621c4437889110f65bac39792830c26185c2d0862f1e9a2c7a147c27504b603ec35c86df051a14ec14785f10ab6179439788911116205440f883d23c259f47b6849309c61da4b2491ab1eca128417a82f30a9a0efc75b8f5710a25712249c25b01f64aa46d7428f8d721c94b99887110de1dbc448887b10225bac39786130c2e0a3cb5885a12e9a185c567860f163d0a3e57e81b715fd09d607d86f9051e12c4249828f0ab6096c07d8f6d04ea36d42718f650a8e4dcc62387c7165509d6147825b1eda156c2ac80fb0df209d42718f650a8e4cbc9b98ddb0b3202140a68147039e3c4c74582dd1dd91666b01851107b24ce213ac28f04b6156c07d82751b5d124e14780fb0df2124c258c1910a1613ac7b24493851e156c12d80fb1eda115c2718f650a8e4cbc9b9963717820d2479b4457ac6e36d2147c25b01f61ae436f86f9051a1c94437876f10f6204422b81910a1613ac941870109420bc43ab828f0b321ae4437887b25061684275881d10e220cca57854f0926193431193db0ce5124e2588492851f0dc42d086df051a1c942f69339182e0a3c2d2856b18321d3487c475781f6115c0c884eb0df2142c8d886298a3a467a22bc28d0d721c9436f886f10f6096c31496b12c920bc422b875704ea311c2d38b3f18991d5e392828d0dbe096c35c886f103a5ac443d964905e21d5c2d094af151e213cb3d8b4506924ae2427c4b104ea30e23abc5a109c61ae42b496770b4a153c249860f17e9115e12d8b3f0e4a0a3436f825b0c525ac4b1b84570da61d5cb52445789c61b7c146872504ea115a314c25b051a1ae439286df0ede1f14437887b01f625244278a4f0c52545c609462995fa2a2431491f305e2582419685a12e820aaa527c0fb04b61c9414686b90dbe213c3b787c51606293c59fc64d25312c0e39286df051a1ae4437887b10e21f8c07d96532c362fbc9269335065a1a4c43c91f7167d293e60d951715fd252639286df051a21bc42392990a5e4cbc954864d173e370cb908dc4909f4f843abc5f725311d3616996ba8c1f1934a7445ed8dbe0a343928c1f05e21c0443d8f6510dd115e35c8e1123c6115c706454f8de64db4b5944b18b4e169461d44939872115c621428f9836115c60b42758ca64a6212dc0fb01d6528c12d86610d7203ac36f828d0e4a09d424984b12e66350c2a788911116205441e887127664784147967d094a128438086fd0be215741b883bf05e616842db884f0bda18848e686d31532252408245ed964a293c082c333020a0c6c0aa87568a9f4ca4b758ad68963124c13a825b0d7203ac36f828d0e4a153c2f68b391a8e12c43e396770ab6314470c8e230b7a164a2f6c49304b603ec07586f90bda15642ad8f651eda142c2a68de1297a37a22f6c25b0c464f84249827501f61ae407586df051a1c94437876f10f61f14b2595172472183a2a7c0fb01d62c0c6e687c70c46509a258c25b01d61ae436f872509c60a3413a8d472cee3864310886f2d4a21ec36985ec84eb096c07d86b901d61b7c37c828d0e4a189424984b10a9e350c13a850b0e9a1ae4b998a99164a1b4cb52855b0bca2cb4a4685bd11225aa48e642758d72124c2a78d430dbe1c94146973304b603ac13a8a99036e2c922a7c54f01d637d22a7c49304b6189407d86b901d61b7c37c828d0e4a4f84610850b1eca21bc43d854f2c95308612d862527c203ec35c80eb0dbe0a343928877249a145c1968f6d10e221bc3b787e310f61f1443c964b2a2e2d2a258c49304b6189407d86b901d61b7c37c828d0e4a2c0c3e38c210962142c9f08dcd0e9b597cb7544b18c4a03ac43b93e1174237341a49424892703ec07584e31b6d096e07d80eb29461ae407586df051a1c94249887104b62244a5544938926064427586f901f6142c7b2425b8926064427586b901d61b7c146872510de21ec38082f10962389c62884571c32096c315862f8da61d32258c493032213ac35c86df0e4a0a34438883329625ac4075862f096234fc36786290e9934fe69f94931c2518be14686b90e4a1b7c3b7881110de21eca588493032218bca5f86cf2d4d52fe27586b90dbe03ac1468725297e115c6f054bf81d637baa58c0fb01d636da3a6c4eb0d7221bc3a654af8d9e18a4b5248518666214212dce1904b63142a55c72f2dd6185c599450f8c7a143a3b4c045008212e2249c0fb0d7203ac36f828d0e4a528c249872d29561da429088911eda21c2a55c6b90dbe03ac07d94a30e4a0a34b998db71622378427196eb0f8e18ac4488c2f0da6205441e96a6892703ac2498df501f603ac36f8db71bde34dc58884e329921f1c6f0927b185d509e9f08c20892703ac6fa80eb01f6528c35c86df051a1c9428b862f0e76509c7b6886f0ede21ec3e2964b2a2e30842718492a947123c6db5263a4c6) (ReplayFast.packedGroup 6 0x367632386d90ab203ac1a68c6b1932490430e88a1107e49cc9a0859907be32ec2d093ed18f935e6a0b8dc5170e191c41886d91dda1b4440b8d8e99c7191c40bd73b0e8519de41886d91dda1b343688699102e19dc6c7937f1116176494887430c8a191c6bc93ad106a0c5c67180eb190d35e65bb8317171519de40b86771a3b1b446c74677902e505c41886d91dda1acc9bf8891111620f42ec87430c6a19143238d850cee2e149d68cdb01d6320233bc6d9105e139c5c38d4b0a7e1bf413b80bd0896168433b483590621b643a18645199a03ac637481790621b6477686d30d9a1b4414f86b30d26509440b861b2746501c44893d9105e205441e8f170e0220d428586d903224e8c44585d90e8618d4448883d2506168440f94250a323474b7485971a5a01448c04d1d8db24a0c6d78a13091e5b847b6483590621b640c88eed102e4e8c44585d90e86191c3228635182e1acca128891107a1c0409f882f0a7e034ca0394171a3a32845d388351b3934764188eed032220f494185b10b5e16843599425102a3c5c36986cd0da21a643498597062e01443308519137a34745bd826906ea09dc894481790620644a1294170cc21b6477686cd0da21a643499427285618741ba94291ade379c6bc8817062e36d2a15c6d11a69509e41886d90da219143a188a30ec246d469a4cd999b203ac63e542589d60642a0bc8311dda1b44a0b971f0b56228441f94251b1e166469a542590624dec7765417a82e362c4188eed0c361b643598693280e378c698937f06ea224c448888b107e17642b687430b4218d432296e91ad64fb46d854178da237b2a03d73b25214fd65b18cc710ee33fa9f0c89126fd4f76322864716bd171632586272cb617129edc0eb15594deeb9d971ea5731d749bf4b4fa75a2d3a6bec6d92e3e504ca674d799af2192c32a8d7c9af3378c3278d7890634ae4776883126f61b349bf888b0bb220d4652537ba7b64eb495c88311dda4dfc44585d90d9a4dea9edc6cd1a010c5e2998316a467191c91947498ebe1d229d1c61b29194e5ea5a9416a7171384a0348318d9a20c46f953838bda36ca5b4ceed0d664e0a5accb5906962da29c1c62704fe0d0c9ee537b994a49ac5d550f994f649ac555468b8e921d1c2f7868a9063434487c4813902620c28f3c3750c3a479a9b6c7230c8a0f7ca1e51e7889a479a99ac5a3286143e687c86cd266a2eac9b6834f19494db636692b9194a1b346f590f90d665c9a99ac6cd1bd64ae487c86b3266a5c9c6525335a66a4eb468053358696329295cc6cd0da237c2953c34328c149de15e835aa3c718541ba91e326a5493e1a79726a4670d343a452258b4621fa8e7c451291a22348e751f58b4645f28f1d24f2cf146c62cc8f0f0e6143e636686d11be23bb4366869321f253346a191b0a3af04e491251b18c3636346ea8deb1ada5234228863b1126225442a87610cca168c6f29371239e36ca87cc6cd1be537166e2925e9ddb1b4c77686cd1bb94366372942a9ddb1b4c7768d86a1a31a4c95d4f6d83ce13ac29f83c31d6d3d5e30b948c9e9b22343994317a7da475cb9883169133191c0ff834d066622643a64f37808a010c2c74f17806200d42554eeda6fa3bb2789c34f27453bb63698cfb01f61b4c64f4eb78a8214fc09f80d32acd3a2e62582c88eab4de430387548f070cdc192415782ae1e0a70ac337272d38461eb85dc9b8b0af413b835c9b430cdcafb835a9b3b4eb467e4d978db6185c2d394de8b1b185c2c694d90e5d353e3ed82fa8cef164433b4d438a5e1d4269fc6d9285e5c7a69ec63b0c7a2e0a623cd971b4216946ce4c3b9aa2354c2d58d4e98732ae407d8aa49843169c2d18e1498335c7c22a8486982f1afc27586d926f52fd61e583aa97df09fcb7a4b458c42172cac993150afa19cc953871696070f5cacd4afd8cb24a62567c53723e92a462e58a8f84fe19ea544c4510c2e14fc446872e950b1b643a14a4f86ea419a39ec3470e7927ee36487c29293222c2ec9280849f0a24363886e833f07ac0cf824f03911e460ea8f1680171e443d8800a90a344cc824849f2255213e86890d9093e40e23e6d71d0f9920ce105938a903b58b4787937e84b7189412d480f84f65cba3e3c5612e2d1d5e39592768e9b1afcb75462f877e5a52307c16d2cad049e03881268be30d0ca1d45ed8dc6585a2f5c6c327e9163e370858e8bcb1894b5c45998d8648ca1a0c6171a790c8e1a083228567188c9f0419d833a0aca2afc6bb2705153e2d28e1289635b2c06c818489370a34b64887888af14bc22b4493ac6e2fc2241c12d004203dc05f8182873b1bdc32593ed0cea19cc2cb8285073a120a22cc3d50905115e3a891ad0d2617dc8db44158de65aca13ac477082a1044a3683e52b5a53a212dc4770cf109361a49688820b070412640fb84ea1cb4082848f04b603ec35c86f915f25bac199888b23c221e45ca865b25320644285851d09d6467a179c0870bd509d6179819109d609d4082848f01f6304c3e38af885e709d4082848f01f62be4082848f0d1a096c07d872518260bc4197849b0fc621e45ca828f8cb64a6213ac0fb020a123c22b410584b603ec35c86df0df20a3413a8105051e064428584eb1a863d9435c872510e221bc448887b2dd61cbc94186130c2e16847a68a92851f041413a825b0d72)) (q (ReplayFast.packedGroup 6 0x4a0c38281a50d120bb4ba484a4858f3bb436988070c3620c4163948d112620fcb1681a50d665094448883d0e0a0bb440a86fd0d12129408192e0858f19dc41880fb001e3bb436882c710f61d749be937f1a310b1e41880fb0dbe0b1c369800f0da21acc8d586fd0dfe137c17684ef19ee14a42a885550a1f11dc29042c78da6003c4188eed0da21acc163878319821b7c07d86ff1a2a0bb4277c33706b10b1e4038eed058e3bb440393e10d663bb436988070c361fac2b781a5106213bc2878529001e1a6434987d90dfa1bfc26f82ed09ae19dc07d8d05066e3a2a3ecc6df1951143e2778eed100e186c369800f10621b34359869903225094a4688931122365c42a883d27de533c36f8cbd062e31fa277c831001e1f6440384ef19361b7c36986b3275a0cdc2878ba08f0721ec3ae8782900f003c41886d1100d1f6600788310da21f64403ccc501f64df468c47d99dda20c436982c723551e0e9bf8e268da720c477685ab001e37bc77688310b4a003c6f48831001e1e0c3698d050f6f03ec65446d38da61a4c2d08849001e1a6c19b93ad03d228ac3138f9c8f07003c6c846d39dda20c42d5800f1bde20c433b8eed0b4a168400786970d2636446f480fb0c9621246828337275a07a413f9461241d19de0078ca88b2f44ac2b590e489e7330407d8d1489e31b749a744ef99ee03ec64d44eda6924b0a22ec0fb18d90dde69183771062331c1f5c0fb18d10dde36883770d26003c6a386530e9e351a1bbc00f1a6e348c77688310d26194c9bf88912dd249bc69642bd8db20af217ac0eb18e10b5663980eb19a10af69b494ce84bb1764935420d869e4b5a07cc34f07d501a666f80eb1909014e2d59666801f19dc00780f91062083436c8eed26fe222c2ec971f0e8619143238d8b2e3221dc5bb400f9062083436c8eed001e191440b400f90621b641068eed01f2003c359861b27b20d3c0758cdd275a2e1a007c831041a3bb49bd820d1dda4dfc41886d9041a222c2ec88950ec2224441e8893107e03e433b83ed1dda0a7c35980531b0a003c9e6405390621b643a1864701f22d3c94880f90d9a1a6441a8c87062e3202007c1ab001e01a4029805b09e63ada0d5c5b103be58b2007c61b05f61f643ed87a90fe2202412e86fd2c5a15b42788377001e06aa12ec5af0df614fc2a080d308b903e6418820d1dda186c33b83ed0db20a7c35980f904ba5c7c3a18645057a0644a12948d182e2244417853f107a034c38086fd027e16bc2d882fb2e1e117215ec8310db209743a186470c8a03e433b8c7324ea2d4a12eceed2e76083207cc831041a3bb435980f92e3e18e42d5970d2c020b5469f40f9841a20c436c8eed102e19dc12e80f9106203ac1068eed280e0fb431a864710623bb434993f5275a4dfc5ca96f1174d097607c8831041a1b64776861b0cee0fb43598191284a523460b8d7d1122222c9ec882f0a7e205440f883d0bb2034c78b92830e021d0c2d785b105ea0b6c32293bf13ee201a07cc831041a1b643598eed280e186c33b83ed01f20644a12948d182e35f4448888b27b220bc29f8815107a17641a780d31e2e4a0c38087430b5e16c417a8645100e284c47e825d137903e64188eed0d6603e417682bd0b5634fa15ec0f9057a19dc41880eb041a1b643598eed280e186c1f6937f27b2222c1a785d90e864fd431a8645275a53f45bd96d7174d03e61068eed01f20b1e95c887a81f314a407c88311dda35f433b883101d6083436c86b31dda186c1f693d9069e4df49fa40f990620834776861b0db21b4c36686b30d321a4c26f84d300a20b1c37d84ed0ada461441c80f90bb2443c16c874689db186c39184992e660b549ec42c790623bb435986ff227e127c2b5904f058e43a221fc52909a508363688d8f0cee20c436886970d2a10fc1068d6f2bc60814107c96f1a05083621f8eed106213b40c886d90c8a1d0c44f883d250616942d086d10d361a4c5118de70c961edc2cb8db5194e03ac681878326f2083c106815b2c8d13b633b86d108ee288c51384ed1b6a4cf452d44ed8cee1b4423b864510623bb4271848f1042364c6f3443f90623bb436886b30d321a4c21f864518d614ec5128a211bda5c7c30a85ab1afa34fc45084df09da13bc271883f10aa36d4a52856f0cce14a426b849f03be3f8c094812b022a40da635c8311dda1b44635443f90623bb4368843f18d750946be8dec887f19dc4188eed0da61b3436886990d2637b46b7971f0b5635f429688a109be138c41f8db5294a10fc26b849f0bae312c83c4a5ba4ee0d7233bc8310db23bb433b8ce31062505c6e28a5b16d303ac5a94a5b9b8a4df45b14677a82e371441886d10cee2d6c075937d16d519de41886d10cee25be0758ca68cef35e433b848f1062138c32394171b8a1b643918eed0ab21b443598693194e0d3c92088a1113e31ac40f883d10e212dc9a782d705c20e3438185a112de572467e496f8da21a4c19b937929fa0d64290860726b24e6c88546779af2505c33b88311dda1b446ce8a5b069e318c4b6896f1b42326252dc6d11dda20c46bc8d9d1b6a1b4477688311af21b643239241114231ac33b941716d2296a635d29b107e58849a08c6a94b7344452c8a5b1b412da633b8d79282e1b44349864b0b3e2da44d78da119952da641886d90c8e4904450883f16d1) (ReplayFast.packedGroup 6 0x7045048ee31cfa12cc76e447fa1060c1486885d31c0218042fc867908fe158c2b381fb039a48648f8897114ba243c4f781c11a8e397a868c6010ac6159c0fd81cd0c160962700c6011c02182c2b1856703f60734950509f8ac2158c1eb95229c03420c38985630ace07ec0e68561060a0c3470090d107ae4d14874909f22523ce284fc90f213d44a62b0856307ae4d14338910f847a3bfa876d1b7291543a62b1856703f607347774e018d5a158c7008bb91966070476c834927ce3432868d0830e26513284fc9112a0253ca841c5630ac2175c0fd8d3f0c0258d283cc1f9102d418e30085f906a619e2827c6010bf24aca81bc60b0bf209fc116501d8c3646c27f1d5071ced3eeea6c887e89db13b437f4f9d83d6216275ec1df03c63af27b6c69f0d2e1c6278bc1e301a209aa76dcebb0ad63b6a13dc27104f62162776d6451c313ade2b085631882168c6244d7b8c6e18ec6bd44af9e3a3c84390853b1d52034c0a087312b8e224425796649d170a2c19882aa9c4307bc42c4e178ac2158c04180810bb50f362b18565079938562b18e150b56168c7104e158ac2158cb208e169c0f198c77f4dc58b4a1f1a6d0c71907b24b626cec0f72a9d365e34f85610ac61a5c2eb81ef0e32364e1ec85da9af30a9415390ec9a9b0f542444cf799ee37526a3d69111c534fe1eb88169a5b13fc9f94d2798a22ce40848da89a4b17fc30386749a3b149c3a84d11819604e40b6818a99ef06446ca4ce387aa4aba2c7d29124aa163a66fc1911ba9332e86d919f0a7a465a25fc711097d32fea1287009973187c35a85a729ae4ca264ac5d30baa022a643c5f72b2d3206231844098db1ad46cb4c6ba332464420e901c982f01d4038850c96df193c026804707c64a3a441d2f711052a163228a84969f168c67e4a5b8b825a32512c3350ea9288e19a93ab2d3e0ac2509c3cb0582132401483a693ef07b40e444dd8092013426e49c7938e2714016484986ea21224dec0af0c4e026a4acc04d2b6923f606e80e128f9221657d83548493190c124467f8c8e19fa42bc34b2d1121260849062906b05b47dd483186920a3491d887905ca098c196960a90431f9434283d28b7b16f4b6d46918dce1b42346c48f0dc61a4224dc6e909351a1e2ac96e28d03156430d926125f110a6445873487f71a3434086870d1e10a21fac3fb0bce0fd240bc5630ac21772404c25d111519fe84f867f0d0a50da33fd2410cfe427a3fcc34b29e11d5630b87308da71b94a6245f58ab218741ef85f484930d2443c81c125be0922207c201081d1b46320923689df1b84a7544b78d8e042415844458c3e4d52207c65b25410dde04c802c86e7509470384e11b950b5e0c0809f030906ae233844480a71904410400f801e1a4c95d883100a6350c0c881ab299a1b742718eed0da20a7c35982d71bda18544428d6e85af123c36e84e30e42186c9d197331126224444a883f102a207c41e876106e63c5c3b484b7235659242d882d71d6d06ae029800f10623bb43498377102e06440d586d3081e03ec3aa937119f9103e776883100a6205c0d58377001e1acc34992bb03221b4c9b88cb90b5613ba0d5c83100a6205ca12819106ee003c77686d10d2606ac18880fb0ff231f495d93710e0a103ca0848078ab2479a3fcc3770a62003a0d5c377001e1b4434981ab18c61d5629a875483570ddc00786930a6a1d541bb800f1dda20c402981ab102e06443fc86d126e234423fcc6df0b4a420cb10440f8db61b7c65d4377881e014c418880906ee1fe464a437786ee014c4188eed0d6616ac40b84ef868613ba3ecc0fb191d0dde368883100a620241bb41ab801e1a4c95d81ab0fb11fe607d8cf08fb3003c34991f717510dde1bb8c988e0b32fc07d8d12835706ac029800f10621b4434991f716b603ec70a8b6a86ef03ec67a41ab9dda20c402985ab0c2a06ac382819106ee4e8a382c053001e20c434991f7172a2d4c29380fb0eaa2d8a0d5c00f03561a4c29591f716f506ae4188eed0b561854029800f053e1acc0c894252746224c4488895107e205441e876106e63c5c94187050dbe06ac75b89590a6225422d7c0430f210dce1b985af0ad91b363269284881f4344007405380a6003c34992bb1b150c5e19987de80a7003c34994cd1a3a20c40298eed0b56186c9bf889310aa4fbc35994e1001e0c5c98e8d4886ef491c9f740539dda20c42d58d1d26fe224c41f962d034a014c40b800f062e196c35986970d2a5214a358d4d0c7650c413192a680a7205c6928d1d10623bb430d800f0d264dfc449885500a653346a64317902e36143598eed1062202468e8817100e16ac30d800f062e3334a70853119b50c5e3598eed1062347440b88070b56186c3668699081e4dfc4498891107e4a6c42a883d294a0b1c18b866508aa2dbc1bb8d270ff21f62207c6b30da23bb44188d1d102e201c2d5861b0e42156436686990c6614749bf8893112220fc42a883d294a0b1c1b883170cca112c20783dd07c6215c0ff8b76862f18dc31e8b8b16ee0c5c5c248078b56186c6c2880727dd205e00786931a85202670a800e900f4ae443142c78dba489a007c00f058e3642029c63b00a50f361e683a88fb31b6c321858a8f0718749cb85988da71b6c93146778a3a468a277d4250322186ca468893112220fc40a883d2c5a))) (q (q (ReplayFast.packedGroup 6 0x37942d18ddc9dd339a4a248e989c4f1bec7138eb894bf1dcc75c80cb005e1a7c34b871b1d6e3cfc7b78a6716da05b470c8a5f0df6389e46d8e8694bf389c7a147739d723adc79f8f6f14ce2db42b095270ee6549452f8f0b1c4e01447a14e2783ce3ae40b680cb1e7e01142b0856507120fb47744a5f9d723cfc7b78a672a4e1dcca92816d1ea6032c017869f0d2e1c6c75b8b6d007a1aac2b1853d1e121bec0f38e511db23d0402294630ece1dd43c28eed09c2389ca828e4f00ea02246ce950b09b2297c6e04eeda8aa05dc7404ed99c323cfa728ceb902da3cfc7b78a67019655347288e191e813946048802f0ac21594a3187751d12029a3b9ceb9019600bc75b8f3f1ede299c2b085652a0a0e24028808707da5124aa6809102c6029c3ba877328c63d0c29e8f408ee73b640f38f0281531dcc0544c49814e570c0488e5118923a6a76ece332a5238da76cc1e703c23c24a948ec69d3b3a740b08e6e9daf3a740b28f229b2f01246cb4ec5828204cc7414ec3808a010c76e4eb7828204fc785485983a621647674c4581a6552a621cf632aa23d2261ec563187a31142a785ab18853aae07482ea9d130fb41c44c458ac6311461e4e7f8ce6547a4fec9cd13f9389e2b0856507123d441f6840d2b8638f2711c5610ac619c496c44a9891e12a2710c5610aca54ba70ed50f1bd6381e7bc8e071eb138662b080509c2f18042b085f90ac6175c83c86789c2b0b6cacc4e13809203dc1bb4e0f81e2541404381149c031a7c3558049009a13626e2c0e90245368620485229b2f03bc9294d3f86260b8c54d4cbd88124cac28f4c49808e312227ac4f5284a13e21bbc5670aca00dc1bb4bc383d6094c42c42858d5a1a5c10d82cd286509ee30085f904f60a147108674850b0a142fc880324fe07bc69f42858d3e1a5c504828496bb1a7c34b8d970e2d153e2d285a31bd50a165de8716837b06f478a8b5d1e720b642b18567050a06f42a78f790c02182c2b08563177a096413b8d0f0bad2d766d085630ace32f40e88bc316b932f60de869f0c02182c2fc869704b22ef438b8675197936860de8da104fe343a6d0c27f197b158c65e8561196e37146614d0f8d3e15842b186971b421c5a627c5630ace07ac0e6497392e6012c300860b256225ce3568972989300e42b38565013e03c4016454f837a1a7c2fc86970b42200c38b854e977b158c2b381ef03992d3e3cf818a92231e446288beb06662a623c8c791066a0cbc68c479196720cc456246439cfa3a242c48e7e850b074477741bd837a3de45de81bd0c02182c2fc8b4f050a1e445de82ed0c161ab42b1826324b209fc70e8cc11a2a1ba432183490fa90a163c88bbd189205340de86010d5a17e434b8c4f03ee343c18296d90a9e19cc401828507aa24440454d0f83ee31240a6830f1a1e09b45e34d0f8d2e17e45de91b7189206f4300867310060a1403683d5122247c2627c5f9177a06f4300860b169f15842b386750a9e0c2c18295528f2338541828eb70ac21a5c2fc8bbd236e1e4430586ad0ac649646278331169e343a627cf2b177b06f47bc8a09198a0d4c0de904f177a2f0e777910f1e712ef62b0856317862f1c2d18bbc989306f434f86970e2a313c6244cc58c02182c1a98258989f06f42fc8601258131262a78f7894bf297c7a0454f9c2a15842b18deb0a9e38725b6cb6d078a0f0c7a74b6da83a3d8a533c5610aca4eda52fcf550b123b824e6c9cd1ef1297630d86bd2ba24dfa504c5630ace51124e6ceef0b123d2a4b9c3cd2c711e462b085631dd912be15d92bc88873de479f856b1da10f360ad815d24a508b6361901c837b420c18295091da206f42b1856703f6073484187130ac20f349a283d71c020c14a848a4700fa405c70b89d9251a3ddc08d932b0aaa3b0c29d86f90ace159498283ed015600b425780f702f23a341168ee11dee508c221422da83e3bfc0ee822c895f3d9c79f8eb908ff39dca908ea088873d3c7568f411e7639a40688141093e55da116cf671dde3ce47a58f3f1caa08f4af841d58c1617e411641bd879a405c70b81fb13b24a3484183052a123b0c2b08563268a291c1eb83b11c0214ec38986f90ace07342d0860b0d5a17e434b835324b246dc22181bd1dc63b8476e8ebb1db23a9476b80450282034c13681d5095e11fc5e683491a3112be9748bea88ff0cc419a8d0f03523a1a0eaccc517ba0cc463241bd8d2e17e48db86ad0c1649642b08563008606f465b8cbd198a2f7463286150d7a0a2c1988ec11e36075425741bd8d2e17e48db85610ac61e447078e19188206f430b86c108fd1e4634b85f9236e1e4436286bd18a11e4630a86970bf246dc3c881bd08fd1e46356860b24b2158c7118c4919fa0cc478c826d06922f0a23fc0430d2e17e48db853b0c6e0704374897308fe162c7a08f431d8a3aac423814101a61d7474393550f2125ce1368bcc88ff0704356860b24b211fc1368b6d06622d2a23fc0431e320b7c25744438d2e17e48db85610ac638745338e131982313c9d08e271a2a1b14198861b1dae3c6c0de84ae879b420c38985f90d2e0f3484f8443061a0a1483190ec88871a7c30086090d56158c0248047009a297c22184d9139a4a4c50443cda106174c70087130ac6159c0fd81cd0c0217e433c92ed079a434423f8563009225cc52f89112a22) (ReplayFast.packedGroup 6 0xc2074aeb92da03ec4c94753930a1eac4c9426195d61d4c13093f89787256c49582f11435098603d865b0416005c0bc8261255207325b6c96d128a0bc45354aeb92e229b44f793ad128e0bc403d8079061e238c6a38339007200dc7c5904b02e240ba533c97113de29b407d8994940700ec01e862b2d5a160436585de91f3113c8fa488984da596a3d5c6cf28bd1e9e10086312a7d1e5e2b595bd0c5d1e1e06d87868f13056c14d96388f0f0f2421884848eeb48bc9ef81c88df70324adc4643a81a003cac1454b8266546222dc8f90315111e66f8aea84b70a9c82b41ad88da58d2032c22104b5018e75c806180ca000406580c508b60184a988e290ee62f0c7238e350df638ec1b0858900c638b43ba8e2f01d206b42a58397088e54522a5c6fb1c7612b42598e451c7e152c1ea814b0a1906b603080cb00c638b40329531018a38a422d8bc31c6a1dcc72386fb1c7616240d6800106c2011c06086ad0ac61a5c7158643096638fc1ea92ad050a38dc1678e33054e0b745eb477582f23912321d5b110cd06b600085610ac600ec51d856b1c65018e03080cb018a38a40bd8e4480c3116c069806100020dc42b18697006e08743218c4504423b1c023809717863c749298ee101c6018c2b58f55035a1e9c74c87871b2e1dd47348f310f120aa43ee888925ba05ec78487971ea51e9e10e8ec713ce550c734478781a6190c740845b188a2f0c77082211e3a182c3568e990652059469f8f30835b034c321845b043a3b1c6228bc31dc2011c01b809724a6038c11080610f4e1eac3c387751d0206b479847759e3a00dc3ba406381a6116c10e86431d8e31145e18ee1008e00dc04b925301c6088478e80611e62018c3d387ab0f0e06b474087759c26365ca998e690552042a0d6c06105c651fa031c19700c606b2321c0c50c86395237dc4311891190e32195eb02f23daa321c45b17861dcc10e86fb0eea299c624864316da3b42321ce7b0c86280a624c5630aca576a5b6ca67012e116c01b8d9702f631247388097000215ac023803724a6038c5e18b6d055208847924c49844254ca5b6c06102161e1c3d581af1dcd299e22d87731ef11dd622d8773043a10d42188774940700042b085630ad6376a3bac45b178600042b085631dce3b347a38f730ad616246ed477387ae388a37dc45b012e011c01b9253043a038ca9b845b1786018403180c11d963b940cb86fb017e08dc79982e30387070c09046fb886a3daa22dc0d11dfd000679f938f00010e261da928880cf0ee494440019e7e15842b295ad0df600040338f6303b62824771406780021bec22d8066832b3b4c10e8ece80cf00040ca81db07121bec79f8f6f14ce3ae43b98ee10a7a019a3b9ca090df5019e03380631412397c71a8ecf146a0a7cad741958712000403380630df63cfc7b78a671d72549c7398195146a0a7c15c8f2702de1dcca278e468ee71bec000845b832a08745048ed28713000437d9529032b282476740018df63cfc7b78a6716da3ae42b0856500023d3c0ca952f029238fca248e9b2b02312c741419580023b647a1845b1d723cfc7b78a671e9e034c7b185610aca5504735803128c61e8c1c4840d032a38fa22dcf3f1ede299ca2640019e7e3dbc5338eb90eea3ae400086fb1e7e3dbc5338b6d1db2209c3b981410ac2159422d80310ece4b1c1c48f3f1ede299c75c853d1ea605041f6840d1c7a05b472895c302f2393a22dceb9000214f437d8f3f1ede299c5b68ed9104e050417685610aca5494a97814907123ba45018e3d07da1d9c9638a5e80033cfc2b085651d123cfc7b78a671d721dd47b78f3f14ce2db437d8ed90002209c75c814105da116c6248a031c921d9c9638a5f1b3a399cb1e8e969b3b299c6ce814928923a826cece691cb2107472581791ce131267108f3e88b73dbc79f8a6716da1bec76c88271d7205042b0856500623da43d181952a5e39220caceb902da0652000c8271d7205041768f3f14ce00f42b085652a0a0e2403a8087081a54c4501876700d64b1c406845b1e8238f452f8ee91d3205b405395c30002393c2598d9d1d01297e0b1959e940700c4019802f1dba38aa413ca091d851c6e0b0871a8eeb03046229531012e56aa3b9cf3f0ac2014475c8f3f1ede299c7aa80d32a4e05045b68f49008a1dcc723802f14be3a1a3b9cf3f1c423dba37dcf3f1ede15842b287750ee61beca978e468e37039c74a46fb9e7e3dbc3ba87730d3e1a5c38d8eb91d6e299c5b685610aca0e2402883ed081a38ec71f8e3d1c6e011437d853d01a6209c6258e2b00623bb2413ce3b008a38fc34f86ab09b238b42598a032b8d1dd630585f90ac6159c3ba81e503ce07840ed8ef51d7e3b5410d8f5e8eeb074c2b185671e2207640e68eea8ee71dcc75c8eb71e7e3dbc5338b6d0eea297c75c80cb005e3cfc2b08051104e3d2252fceb91e7e05b40b18e731c1e3a7a3baceb91e7e1dd452f816d02c639847078e9294bf3cfc7b78a670eea1dcc75c80cb005e3adc5b68e19104e3c1a3bac7731d72032c017869f0d2e1c6c75b8f3f1ede299c5b685610aca297c7138e6b2a0a0e24028808707da3d0ca2494631d361dd40b18c489c4f3ae4065802f1e7e158437d8e2702c6014453385610aca54141c4808707da3ba477680452a26312c7334eed8ac2158c035880d08be)) (q (ReplayFast.packedGroup 6 0x161449f8647115221a436b86e10fca4ebc52b425b84ba096c19d86311c7d096e12e858504c2096c131849c84c31b6403682a1131624ec454832f11a9096e12e87ab0db216141508261068e096c3a9893311520cbc466425b80f601b403e825d0f561be42f086d90542191c01c86b70c2a16aca50866729860d3443289190fd6096c2b74585ac6e097612e82a104c200ec4b6834f21e1097613082a100720974131965b06720d0c46f8993128a0d344f5810920bd09762c282a10c8e098401c803b04ba2514707830512da264c16481ff065a1f9a12ec58504c201b453182a10006005c03d8bd71496185412e81fd03fe264c19c953f039225b42fb926b11424a6c42a960d1c4e29642d0964e84bb09840368a630b0a2f5c5258615007200f43a2825d10c2389c2b5906705520a9c8a7835322811d16130806d14c616145eb8a4b0c2a0a843238039007600f4824965b0b2e0aa419c8667132621841a687448b0b0984535826100da298c1508585149623a4a50458580da098453182a1007600f431693610b0a16044a286b30b4258444b649578c66104a12ec261054209744b648e9869e25b245cc07900f60a96152830f11710a9601c803b05460a9482048b9807200ec87582a920a122a6145943880db00dc01d885d04c20d1c31388a900da29aa454c261006e00ec454885b132522a636c832d05420984a1c828b06862512150c2a100060984b1b890c85430984001890d11ce0a844828623117223a445448b98006239c01c895711ea22e482c4957800609841a3890c8543000c15088f491d3000c196832f2a7e0814476449d868e596a150c00311ce000c130890d0f56240430a86390cc21b1401c8037007601ec03e83470456098c4fd89090bc20a8436c85ab2986096e151825a8543000c130890d0f56240430a86610d8a15643918039007600f403d807d1212178436c85ab294e15bc81f90f51072127415048b9821222a22f2c3310c2509864ab85e512c2098400188b911da4e1c47448b992ae22e24b0c6b30d7e1af471589d692af22b42f2494f8b4250c2456c0370076081419c94fa8bcb391c2f2834f12b517962f2826112ae22b44a789692da24d4a456c5e5115a5c9c13049578bca22b413086392c02255a456c6b50d7e27922f2c5e51c1e38ec71e86c104c2185c01d949f24d25c9c445896112ae17641e3924312be1a241ba9367115938ee13089991c76253a723c00311f517961308003117223bc47a88ed26a6222c2ec85e49173098445c897b129a391635f924e9173098430b834d0c260ccc45c82610c721afcb0088ac9c7b098448a89231c771afcb93467f82121d02309c34d0cfd17963fc88e889b711548cb42619c8a38ec01b803b04c20cb442e426189b638f430986470bca098430f92d70dca255a71ec6c11245184e2f282610006239c36086270c3e00dc01d885b04fe4c0c476822f051607f43ef45e5800617941a688fa8bcb000c01b803b0bca216c47645e5869e38f44a6426189b6098472286130bc938f601b803b10b5184e0018037007623d41a6885b12f517963138003007600f42f2861b11ea275c2c086130b42277493388a12536212c4ab45e592561b0471e93810bc938f639686d91c79296e3258a5a9c8b136c4f04e3f840a54fa71ec62700da2792130c2611c770d0c71b467f83fe19fa71bc03700762172130c03900760d0c4b282c9060a098226dc4db12b538d6313806c9c67188430945e5800600dc01e93ff248223bc32285e511e138be1a693ea9c5b00ec01e86210b02184c2d0884b14ad383e01c803b001e0cdc8e84613807600f4a1a44db806e00ec50b84db143603ac42d897c89b701ec001801703921cb4978806d0c261afc00188fb09b62842130c00f007200dc01d826101d60d0c8e8885d1315098601b803b1bd60d0c42e400392b6098470786bf00061b949728a17135f4a04468c75f293d104628e8410916723440848936911322cc084891c8f4f00e4970426184c222243d38992911322243d3896c9113000c1a5888892ef003c9b748899c1e25dc01c8037007600f410087a7111209b45eb8a4b0686237c1178945021218cc4d7837520b538ae01d803d0c561612714c93b02122352713c6390ccd2f5e01d803d17ad383e7078977007600f45eb89d69c47058c0b08f949c1f383c44487a7065a4be44f54e0f91161764001895725ca27843fc8e0e95d7275c4af80fb130925de50d800312ee09844bd80eb12ad25de1308977065a22224bbcaeb14361ad401b803b1c460804972826d131608bc3aa86330c5a224c4bb96831309388e0018aeb14361ad436c8723006e00ec075820125ca22241368965068608bc3aa89150c5a224c448828b12be20fcb434e218c2e53aa70cc5d915092bae3d38aea9c1f09844bd4aeb93d629ac57593ad16da01ec03c830f128a00e495f90509bb724cc2d5893a9b3b00dc01e8fd9230e0fc48cd4d97a36a47145424d3f8c8a53aa66fc5a7147513b635a82a9054e13b2624c55925a5098619c88888007000c8fd8260988b185c8e747a7868e1e9a130c26111c52f5e365938c84c32f5c4f78201128e042401c8037007600f41369067045e18b4319826114992f5e0018a67807200ec971426186ea26c2001c2610006299a207cf8d2062058c814400380f201dc03d807d2552) (q (ReplayFast.packedGroup 6 0x41f427690fc839700ec01e85832c321602009c261002e01ec00185852552072c150801284c31614954826100f601f421185da854345d4123911c84771614954801504720984150823b0032295c2d18a44803316142958261003108ee4d285a31345004e0098077000614ac05f900d002e01ec00185852552072c00980770a5602fc24e803900763fdc7f68fdd047a0aa41538ffd200e0d4c800401584c200541d28a3f0b0a16841a2856f1bd608e44d3852b003301dc01b803d00fa4f3ca7c85f70c0a106420b85490911005613081fd14c60e9451f861b002e004c00a852b0032271c00189050b0a127403c807b00fa08ec15281cb0752176c52986811bd61cbc4ff852712ca0c3c0e082f122051cbe24e86c1007200ec43f8391108e41a487b875d05521cc2340c58504b608ee13083a5147e005c00980150a5600644e38003120a192403b807d091208ea1d2c23904c2269c2c2807b00fa4aa4501423b807a00dc11c8261134e07f453187210006241424e88ad0c66262c209833103fe0f7434042398a5608e413089c5047611544df8585054a0e9429582610b0a0a94211c03b007a01ec03e8bd70c5a177c2c043a58a5608e44e18261138a01dc03e83ed090a01ec2ed89c10b46367211dc1fd0a5608e44e5861f093a1b04130800311e201dc03e83ed090a161400980bf002e01ec11d82632cb60cb419c8979051607fc3ef8241047a4aa43a2423b847214ac0fe89cb093a08ec431875d074908ee11c852b000623c413089c50c7a07f44e5861f0cd108e6001826104722414227863b03fa243430f83df00ee01f429583ed090a161424e8017007601ec21183a51126201442a84210cca0e342d0823b082a072c481858921c1108e01e917e874b187ca4c423b800600ec01e85a10ad61eca11cc261142e01dc03e82610a560fb4242844f047208ea122c619048209141d2876510c108ee01c906d03fa00dc46f8fcd02da435211cc619093a1c84360872f089e186432483df00ee01f4130852b07da12142c28013000602fc00b807b1126222c40288550cd219942d0823b084639341c68765082a08e43a2c1cb1fe508ee22786190006005c03d823b047e1d940e48ede8a5701b42958a2a8d6f0f8c4ab46678692583a295d4cd0dda1bcc2958261093a1b0400188fb142e2f0c50d895b1c4a28422eec6e90fa914ae13081fd14c6000c486849d0a6e4f3c9b9896d14d62db452c86bb1c491276130893b00da251c03b801900fa1274295892f0bba249ca6692a90912247c1d3893708a20e448c545dd80da5afc4a3452b893a01b46a18946893b098449d800311ce01b44a3801700f601f437986ed039624dc49f85df26462452152c003002e006403e849c84c3098471b83390a560a9471b832d12b617740018909131e291443c92cb1c59177614482f10dbe1774001803b007a275c4bd88f50c4238cc2c0834913ba168494e45dd81f625f2295c52b0b0b01b4515456980da000c48785a10b4a5984481452b8ad201ec03e862704fe4ad42ee84578de64aea152c03700762454130893f10b6246407d892284c338d40fec34723820a941a381fd007200ec22b82c9127e4e64130891888af58dc03c807b061d0a961a38079007601ec14f89fb054a115c87782a7061e44f222bc9fb053e22e2152c9fb053e0d1c03c803900f60a9482c43ef898614321a2c003002e01ec0e49660849307fc12442a18ade337a130c92301f624520fec26100da27ec53681fd147201e401c807d13de14542758d4720e5098603689fb14da07f43d58a4d00ee01ec03e82b3296617842458a65136216ac6ce41fd80da07f4515425d83821a420fec1fd25ea09740fe88730f5601b403b801900f601f415089ef13322784376852b04c226cc24289dd0752176c22785a31a5a46241c889ce854301b451581fd0dda14ac4dd807b0f5601f40fe86ed04c2176c03b88730a56121412e803d133e285c508837511f109862958003002e006403e8653054109760fe87ab00da01e403b807b00fa294412dc6ed1a8507f63d581fd148a01b403d807900ee01f43d58a5127322baa0fece4703fa236401c803d13ca58dc49f81092676293c4d541fd80da07f44f78243868e115a0fec1fd04b601b447187ab007200dc01e807b00fa178453285ab048609848328fc71a8e05cc1a2914c848701b401c94b30a2e351c83a41fdac6e1eac0fe837504861614462424386ea18741f6800300ee00e401b8013002e00f403d807d0bc209742988527017e12149b981cb0ade16648328f3d1f8e40448be9111107238a445983ef048657622b7c5ab0b4a294a12ec07b00fa17841ba8079007200f4288825d0b5638a42b789fe84bb0dd496641fd8f5601e403d807d04ba1784b5f851103fa376c48e89270a2e46720fec07b00fa1eac12e85e1007207f44ff88bf133616ac084851720e907f603e80790a2201ec3d5825d0bc2138c99d8039134e07f42d5907084bb09744cf458593aa01e401c803d00fa114c495851113ea04242b7c4e320c1127632986f305434dcc29383a726b1098603689b106ea27ba12ec5170f31096e13f849c83fb22244cc406d84ba27ec12d8585127e0d1c318953f040a263c036832f11b101b6150825d13f6096c1a386312a7e08144c7834d0f5629140368deb0c2a181c0fe965b04c6) (ReplayFast.packedGroup 6 0x1c6417687150b420abc94888d10d7e1b0449042af8c7e1b84390855b006600c44b189390d820a2415787cb0f8a4a6c3b7858b091a0e3421f42df8d7e129a16cca1905be283c47c82d8894f00d401884a885b323d416c86e912d50b6647a896b05b21b0c4f442d98c3a00cc01a85751082206416c84a713d10b6630e8035006615d442187cf0da220e442285d90e3a1684425890b23f629bc31f82d910e91b46019803105da0c1447d8942894f00d401884df09fe129c2478a0685bf283c47a88eb11f226b44b586d123f629bc43b8a610c2a15c441c88450dc2495c42187cf0bb218fc16cd241006600c416f834b05b226449d689430d8a0aba368c90b107614bc53786e10a5214b450389c90e96240c368474ba47a227c3a5483b9076096c537483b921600cc4828a0709fe4f1c4a186c512d620ec53084770aa92416485874b11424a6c482896b0382212cb0687af0b42298422489c88e971d2c482c34f12d5240e0e0896a918700d401888c326aa12a44f993c7125123ee14482ae91f300cc01a8a5c91d726a450788f514d2186c47587eb112220e442288f9127a23ec4838967109616842a78477151d2406019803106625c5247dc87711ae1d146f548f991ea29a430d88eb0fd6224497c88f514d24df44c6833311ad23d64fd8a188ae300cc01a85a30ae123c622a83f491df00cc01a86c50ae920ce360828b14450fe6017803507f106d613f806d0b9606d433d883308fa23b6186871c91d700cc01a88e98d7a15d2473c137027a4092001c00319c5238e0018972879b000c1e648df8006325246cc00312b123560018b448cfb000c33e48cd80064e221bfc00306fd2316001973688fb000c23e48bf8006577a45cc0032bd122ce00192ac915b000cab940a38006028a44dc00328052226001932090df000c9984863800647b242ec0032619216e00188ea9067000c44d480980064aaa1f4c00307d10f9e00183e68ff7000c92947e7800648223eac003241900b6001802c8117000c04547b983821eba3d9cb59069e0d3463047af8d2249542f641ef839e4e6c0f7871c8f571564362828910dd1d263a487548f4f000c1ea92a48b8b09fc2e24389808a0e222a5c0e90a951e5e0f087968b5f00cc2d747998c3a5a4a034c19100d1190e35e86428ee34a1c000449da71e1272150c44f05411d9639588328df700fc37d47538d823a2a3a2c6c114491cbe35c93bc83570f8c0d5458d8d6a163224dc3490935042e098810a806f0f2c01b46f58dea347224ac4952dbd1c0e31c8d3c8dab003c9c846a7801e4e12165c00f05950b4600782d0859b003c1664681801e1b520a4c14902961c72336c27f067258a213ac62504e9190e39097328497509412546218e424d42302c6c727f917a636095fc8bbb1aecb0945db8c3259e2085c0e502150e2606983888b870fc41d245858eba46ec145949d0bd20c522c1c8092651160636394088adf0dd48bd456d8d261a6426c45699eae14ae3af971a89db034411e95cb047a075c00542cf801e0b3a264d2cf09e9067e00791ea8027189452d92f10ac617ec91894ed0026067c90b866c8957000c8f8439380062c0a134c1d7008204dc1e287af04d100263bf87fb016a00241c942fb82760a9c17d437b86c20ecc1bd44a382924d5a15fc1f3057e53bca32449d82960f4428a850d0e221c2c38980f50586519424a95c0893302bc112809a8847162c3538420882f1ad435f8d8c87571ad4360927c874b032c52f434587760f0c8bc43178296190a160c6dd09ce533a152c63b10aa2014227877085430f7c31d8420852f090411f910a850f3fec7fa823d2015098613693df04ae48b42bb423ba0b205b47df4239804a00a40af423382de55120fec0030d461abc26e96df0059015e09e80d30a7a05bc02b41cb801e0a5c168419b826e048a03ec4ab0d06128a03dc631045608c40cd81b880f3000c04592ad03f21c5a03bc00301c2028c956871680db18842e595ec8077000c0248ef28073032420e80b6806f132416080290755005e16d95348027189432584750b8619ca001c01300060a1c00783432db1000e0368013000625c41a18036800701e40e580390d7a186c0368003002e243c4c381ff0fbe0ccc4714017802e0cb401bc013001e5b64351803700761d3c00cc5f70c0e08ca00bc0790072072c97c888b23c20064448883d00ee0bb403d8003002e072435e88790dbe15a437f40198032000c484887912d101e603c81cb26fe00e203cc239129a00644c786df000623b4036899500ee0bb403d80170392072c01c86bd0c3615643908893112220fc94d883d10e2588467e96610b4215b4381849912f501de009803b0f4d00f61a48316807308e4009803d00724d844c24039802601b4001807900ee00e401b8017007600f403d807d04764d84528834303fa07244af82c910ba098c1a482ed060a588c51f96610c7a177451d423b8026000c01e9361120108e670780128397072c0fec2390025072e00981fd007a4d840e5827f14c5072e00981cb04c608e61a1965a839707f4525866100f601f400c85e103fa000c486863d00da29c4009801700f6383c4c981c912da07fc1a496610f72296200cca6700250056150901e802708e42c2849d03fa000c01c803b002a4aa413081cb0476004c48688ef1206185c00c89090db6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24de047922128e61e82499c5670d6124c61dd8e8689a7134c26c41118062044245fc8bf261524a64948dd4925f04ec09c813120fd206e023881a8b8742a47dc85c3225506ce0d983010591249e493919b0772462a493c3c3076a464a067c0cf0196034c7da40cf9f46033c86040c3924e3f940618fa2819324bc49880cf01923dea498cfa901863f9a497c0cb01a603147bf492d827e04cc811492b808e035c04549298b4e37da493c0cb018a3df2491c1390315248606380cd1ef5247e0a2958e923b02d43bc8b4e80cf0114033491b81be122a48cc62d0d96473248bc80304ee164248ac867280a5152489c2d51ad90d5e1808356921f0d2c1a68b52921b17e43048412856f003c15b86b08f1744140eb911e8167062c96880b286f71e2c1bd44d382ee134a485d3b1005921b6006817110d924261a393c8881f05a40b58f86801b3e942074007847e001a005c24105c6001a002cefb093e0014006800a920b3ffc20e912c92073e0c20e8fca92033f7c20e906a91eb077c0f190e491e303ac5994293852623c455c458d838216320a7c129029d219643293ee91e323c447a88fb860a0d0c1ac48f98a6a4f3a47ac6a3154a0d2447a80fb23ee29d247ad1f714f523ce182835891e30a4c3e742b5856a481a46ac6cb11a91eae3d5889c91c70fcc450476591c61d921f9c61910aa1ffc1f991dd0cc923be10085610c5a1842369d1e10bb20a341a586d291db4ed49354003808e000a475c0e907823aaca12819a91d3079c018813b28c5232e20694428ce3037c1e795a4890b038433883d70909232625980e509ed230e39096e4916316049b293aa8f9b0a2c08487cd096d22beb8d93d5271522ae131835c890f1384243971a839b1424437835c8023004409041a183420732453c349155d2236145828d17b92116044848a90871b9437086e31925210629e90b4906f0a2c41b481b81b2022a07fc0ff103520ee29e907290730d34a48483785123172408d4db102120d68a7838b22a9206e40d815e8c5718f431d863716fd17362e68fa7218e05cc81945cd8c5605bc2e64833a56e4662415c455089a2b7a411cb17159a113c56e47eb869e29da3e7cb1115720d2c55247cb81ca38523dcd0a9216a198c85d46c5817a16422ccc5991a1a32cc1a48bb88b3316645b2834f18b916661a6834b16a90b9637282e4862b1b14145861d0b320dd441c94b723c217cc18a477787661daa3b7d5852b0e057a3a5c56b077e506a374cc6505122faa368c6c106624362361c32f11511a3683b940d233d18ae41a90528c2b14a42a8431983fe0d3418c45438a86223439a432582de3eb214dc29b02b60c922f5c6b9197d173681981711f1d16ee17886df0e01163e1ba932d0bd5162e363828b0d19161604393928aff07d40fd82ce8af32344b8d4575851631222b8c42f0a7113ee31f8639177d080e1008202897b032c0b1854a842f037c10b84bb813656ea1f8c137076e12cc27a419b826e13e4412819a83870cc42c2400bab420fc43bb400783ae002c3be80b3000a001c0e144b58296568a1abc35703e20b2a253c6ef0b7e1b2c38b4431879210c4af244458dca32ea1fac6230cf10e7e8e59594856300bc0198035006240f47c4840d207505269dc94f880b3016419c89fb065a00cc0188149068628841cf88af122e1b041fa935511221f2425382b087eb283c017861b0c2e260c1fa8988873f27ec1a18a21065a0e7c45586c12d420e021cfc9fb068628840198031073e24a41fcc6c114450fd6b8c8a910c1a172c20183f8873f0a2c14689128737160436384b4855f185ca05971a82930d0c4fd84bb055e147c0a443818d822402157ca37125a260422288c88293283c4fd84bb07ea0cb40a484bd055e13ec1c08a608293283c01a8001005e00c4365862d0aea15c48e6857f23fa089c7d88e431f263f4c2c481491f9255f48ed839b073e55e22b8c0330ae115d6507802f00660fe42b8c571044e43ea2b8c02f006600d47d785791f890fe631686cb239a15fc91491fd044e3f247d885891fa50fd61968a0f005e09fc31383f5097a183403685cb2b2647f4113864f1f623f4c91485891f910fd601780350c3a13ec42087eb100222441fa83f925f2112c41189c8897b232c25e898289f710fc30e88ef128512f65248931088b1b04222969f120112ee0198031135a22c448d883312e912d62479674894f0a244a542af855e52d4017803511e110fe01980350c3623a21c0cf0f25f10b862e5859285bf3e647e884b31f950b661e78484855f18542b8425590fe4954993405991ea0164510405d8a5a4d1c02e855480b3286402c825b1451017623484aa80b3016402e89b880bf1b2c2e584b50b9a202428488ec80bb286416c8a0d13a6017450a8a0f0dc24a0444f889d102a1d7430b86bf118501762e5825480b30b645068a0f143210fc993805912aa227c40a82de80b3283c50c843f072218fc370932711424a6c2c585a1113e207c402858f055e1b2c16c802f0062123402c82a100b6265c453862b0702503c8e68fcb20d6101c0a4918b0cc644b443788f280b7207c24782e12d35016629d805900b6017c02e85bb0fda20dc3d1882b094e0b8c0c990ce8953137c176871c85c30b8425e44a780b6017c25e84bb091e13ea246c34f0f7110fe4f982af89fe1bc49e393150d96) (ReplayFast.packedGroup 6 0x3e544338f9892e325c486f493790ce00243c94397808a1d9c03587f10ffa0d84a33839692431e5c893491b8f3e1e843c692c72afe048a462c133031522364fd851c8f7303a4a8a474989863d2a374c6390e9116ce34f85b28c83056c4c646378a5e2482311c88d0dd1016637c8058894703cc25142fb8c2e4fba0efc1df05f5043e098810e83670d0c0d945bd8c4616f21f2c3e52df909a6019826880ef0f5403b44958c4a2312211c6410845086631b8cb881ff0d74257835d029a264c1ae80ff008e140c25589fb01b61c4c3dc40ff81fe0d740a689f301fe26941ae40ff86ba053433083d501fe037c901891b07fe51c43f384950a6627bc04c9459044e08640d180f7830a58fc07b802c81ff0d740a683d50a2a1c4438589ef126e061402484c113ca5b048b88f711ede03fa49bc177126d264eafd851507aa264a4f9d5fb1325174636585d10e2d27be0be84c7030527ae29991a293d337540348cf68f03031c05b878104cd0e7e7ea9077203642641cf8866926f030cb60893721b5132e892908705b6447a149c4c50996061207fc6b1052603fa4f2c72b063e0f3435849e190ce1e343cf89228ef73fac3bd8fac93bb0f64383851093af4664a3491368f97426c83d914522e61f2c8d3496b92d6406a3d9c7b313ae345c1a48cc293af1ecc5e549d581d6327a2ffd1eb030109662fb85ff04b1179658c86170bc9274e909817e939f2a940758ab88547415482682a32079272e37188a8939318e442192450cd1179658d8a7916322aec2f28a8c938f436c7ea81632171271604c80f102bd270e182835e93830f648ff49b98d9246da28ccd0b065e30d2289c3d50a25120e4dc8519265e142c4ba8afd2d96051c241423b8476432a4cdc99b12d926a69778e23135240b2490cd43235a1a8c9f840c39242030a4dfc17102de3e524ddc54d090124de49b9098937314649e749b386b2208e0fb840e8a331464ab18822917322e416849979fb2437c0b6907c8a3314644cb499b933605b44c845198a5e1462498c0011d0e24c41d98f409357053428645198a3219848f48acf1a9916ce34b89d90e2d14662d985190e26269e4d383588b671bb43a789fb1356147c2d949b182da3ee24c6c15d053200b22d9c6ed0a6e1d3ca3685b28a331bb43a78519135627ec60b851d0f72594411083d1131926b60b7906c935727ec4d54519904614648f494428a3314dc4fd85190b6525ee86a894d9f9a05b483645b3a1b63f548cb897b20ed0d161a28e87129a16ca104d2a90411208e29788230cc247a46a68acf0a1526260b0816f2159184631982190c21208e28586ed23d2305c41191f7135a250c4fd874f136612ac1e889b08b13162489c47b98a3a264a14bc96d0f720a5c0b089889367142c376874f02fa051c28683d125b626c628e9650935b142c376882313f61d3c4d5c51d28d92486068892082cf059c0b48fbe935305b47d049a784420d72331d09d210e198c8494589a20216248964203840607a4117498d86b60d6406e88b292d71dec7ea48238a5e19848f4848b0a162634567851b238625ac4118359064e42cc8a99167060a0c4c4b38d03156a2acc6228ab692d7146c8f4898d12d65634057802106b205f40a6812c934b1c4c4c949a3a1b645740b290b880f3037403c499f804209b405f499b9f723f643318fcc93232644824498d931a265e297850a8a2716142894991a0fa198c836498d931a1bb44cb899093330d4c68749978296151c257850d25b6148a49bc1331faa24dc80d499583c64a2a4c8c98d0dda1ca44c84993a32e44d433191a493233dbc18b498f8b2e44e2245c3d5091526362978acf0a36198424089811046465a4c5c0d900f12626824866320f9261e4c290c490db21b486d4981a0ee436c0b090b8852f1ee44b6816120d90a1e14b82871302448a4c2d04902c242a24b6d201218925ae4b5896d1f7a058c855496d82ca25b20d0d1fd03420b3a4c1c9832185256e4ad8fda93073edc0b69046921753f414d890a9303091c87f41018d5a1aac08042cd91720b324bec6ad0f3925ee0b68822929b0d144a68e8692f30a541674975810601fc28842138446084a436d3092056058c7c9440f829a0c3a006c86d001a103c7cd902692e70cbc19a8c6292e324cc4948617252a1cd24b6c1711f3d25ae8648fab02d642824b4cf9702da4092054c0a92441259e5468b1906622aea4b2cb3515820cc454a49639c723ac214bc297050d0bfe0f3813f05fd258601181b892bf085411286108bfb17f49cf492d8bee5c02307c92d0c1e40d2496d65902e205bc7c9460f8c1e3eaa415c66112bd04d6496813490471984411882b08a22b1a4afd51b165d0eb61e583ac92b705b47c04959ab1e06124abc6391af508a611495be92ab04e4945494d877e0ee48bb494b828e563a4a3c61729ae24ba499cc211c3e383238dc1390e3524be36087548af70114021803f1fe100be0188035005e3e42067c57b28a624ca066c0cf019916ce8c483b322f904d64979021026a40ba067c0d1019d033606780d5019a3ea22d4c5ad0b6616a4705494585b6152a4a1c53724291fee049891c820304043fd493f8aca4baa1a2c0d3031a1e8c3d28f6907120d12498c03501a624c249ec0d101a644ba104c65b041124b609c892c927704ccb82818a927315ec015819928ad)) (q (ReplayFast.packedGroup 6 0x7a064c9fb003e141428180c90372278c43141b981920cb46f78ded19fe1afc86c8ca280fb58fc431405999fe2ea443c8ca2807b1b04603402f8c3e184a015c3070115007eb5f83390686007c01e86f10e9217ec18b832d005600bc28186f100fa189c91889fb0a46141402c96f90706106202cc9fb0a461684389831520ee450c0dc822d167a01645c4422d869a184c2f4861f17d906e65f08ce100b30a9c40e402f8a061bc403e8627246227ec29185051a5233a457a89ed1b32471c1c188df0c3a0c541408b911aaa0d340ff936c8057007c28186f10e9201f4b5789fb0c4e48c429185fb062e032402c867b1a4a19d432784591d0a020406080db045e0b4c0dc802f00560ea42bd9135230641dc8d2901b21b644640f283bf0272520203ec5fb0d9618349ba893f2cb901663a489fb0c4e48c400f8523007a1bc42fd83170a0a140c064832d0b42172cb57831500fa0164135829d05fa0a042228b73045a2ec2222c6bf069a0fec2228d390e6e35ca222c61b045a583c5f942fd8b9617542d088df145e08b44d0429d959a08b4589426b999208b468340598d7e1c4c31392310df20cb426f93e5226a460c83b91431126225402c813b03c64a6c3b0829d21b20bf43ed87c104d63c5c06a8544853b16844bf8cfd11be3cdc42f80c10eed01f62e596af13f6148c37885fb062e01f414e43158c4e48c432882012632239446f429d963234ec61a88491bf501f64fd871f0b965abc2d085230de217ec18b8d0300fa58d4327829d088a0c545ba8bbb089a15ba222cd1f180221246ba431583fe0d34391831524ce22748dd886917ee201c61f43159a82201c706429d95aa2c8c3c18ae280fb16842e58d03089601f4282866b0e1a189c2fd829d0502289c46f429d8a461bc418b85031d0a0284436407d95aa2a5c5918a7d069a0c5200fc749007a007c1a185050de2140c19684df00fa0a7433d96f9089611ec6c28445097e1c5c2558839124a17a447b44bf8d6616a2222c4df17c21b042d44419950e2ad4577901314e90a76312923125fe172c20c89b513b6277c322861b0d7a13ba03ec625246227ec6078ce913da367c14584190dc25be4a1c8b90803f0d0c22287490c4a48c401e85fb0a0a140c196868d0cf65be423d807d061612acac3801f053a12fcb1f407d90561bc426f87170d96112c47f859900fa2e8c35f81ff106e2f54618828d2e8920deb07861b1b9d01f667e8be518ba341c5b28109106e070497c889311224a6c40a87c910ea01f42b584b691ff4d749f2482b95721afc9f290d911162a0453991e11c5d1a3622286bf0e92189491892ff007a141419684df0b9610644bf868d141618949f28899112a1d8429f844b24fe23fa346c8b7119e234c322861b09dd11163a48625246200f44fd85050686289c20c96f913f60cb41a18bad1a062f6c1a683d32546229493384452de500f619c83430d1a1bc43a485fb062e0cb401e882a91cb189c328826f24fd20ae4fd8523105617441c1c6270a0619ec69286750c9e1164742808110da08bc11c83830c1a51ec0dc45d18e260d7201ec32d0a0614143a4868d1056189c378803d19d627c460884190cf6200c23d8b930956022c2e88d9b0c36199c646403d8c4e1bc46828a2d083219ec401847b0956022c2e886230d7e23946208b4b17ba186c0ff803c91cb32a45d786670c363782415c6270a0a140c57b8ac5153223944158ad68833189c2e588df08f602b4b1a84190c0e559411748e5a4622cb42ad86bf0e42187c398888b11ca19d4401864f14fe5c9457248e58b42172c1168b2490572394378882b0cf6200c23d8a7f0956022c2e88b250c36199c557482b91ca172c46f8b2508f6186c93f8aaf0cce29fa346c34313f6137c693868c8e930ce43a4477b851218123a4c3430e920324196940d0ef620ac605890119c920ae4fd86bf123620ac35f90d912062aa248dcbe7157e240e084851d20ed240636090d9191120ae86c8bd88f8f0a2c35f93e521b2224455487c90c091a3628e868c8ef727ec0648dec8e9303246f745a99e9a14fa1cbccff0696328a07fc9cd1479032607f80c9043615842b18661065a0d4c68787c70b520e5c3bd8f6e872f000401a85610ac619842568ed11e2a3ae43e38f5903c204fc030892908aa0e5c3a48f748ef719842b18d0f1382137c22583d51fde54f499585610ac620ac4e88970826b04d486e40c9868e03222a5c0471315104630b8612819303fc1a989b1082203fc0648221136212b472989ef0ef6131c28f95630a951dee06492708a97406c8c79197083a0e7a064c0ff13620d4c06484118cee131c26281790a3a426486d9143232e45c485c8f7101a60b6c18b89810a9504d683d816d1fad03264d880c907a203fc1108410819327cc263817d2ac603fc4d882210192130c26383ed06a612b409a89010ef61474b60477b92361dea480c0c926b6246c4a6890102da240a4f9c9f3030927d630b9249295927ce07f81470092218a28ac6c90a2926c633080ff07aa24d4a3b89b113e614cc39383e3030a10dc10949f381fe19841ea89350a3a27aa4d8c0ff028e01241ea8862905715842b1866110561f1a4d2d00f047a09047fc499395ca2b8455980eb153d03fe07f83470a39246e48d818a931b26c4824491b8f3e1e843c692c7131a570c48d8fe0931b) (ReplayFast.packedGroup 6 0x268c1a18519086d0fa698790c4863322743ae8318879b0d3c360929e859b2c1403e8539059a193c21942cd859a3762183c3330c2e1ce2166c9fb059a01f460b83cd02ba056c395888d0a72558c8f4937d040a197419c94fd0c1e0fa443a9443241e0dfc319920b0c6a0c1c3ed889d0eba4eac61142cd911a558c4fd8437065a14643078305059910de6e982c91b550b3619685192d3a0b32219c27f0ba20fc210fc21f0bd90c6697c8dce859b0cb44e1851885931b8c31c874308c2375a14ac70b06b901f69e7807c843f46f418c4213931a4312108c82b22b901f62cd827f00fa1c4c2cd89fb0422051c4d3814b06b212c4b838339068610cc2cc8fc2842301f42cd83d90e0e1c342a580bb92b2060a03ec59b04fe1c7c2cd963f13f602ec1ea80e128ee12ac1f1807d028e052c0c29707086e0844109832b241d084e2cc85fd08d60b24354897c8423266410986950d3a1c5a03ec0bb07aa01f42cd40bb8e3e166cb1f89fb042205343858711060a17941a9854b017a02ec10f8223853653f49f383e9091200b210fc5990bf9084610891d904220d644a586f9066e1c22108c71f0b3658fc4fd8223028e052c0c097070b320b342fe846b0592164c35480fd052a087410f82111136173424c42cd8b3227ec11083431f8610ca111c71f0b36088c0c08183242602f43ce835884471c7c2cd963f13f6252c16b81852e0e1664286944907a2088c2fe846b059a1abc45f45fd8a324522111c2210686088c21996b70bf91e764fd822106861e74219471f8b361c7c0c08183028e04b406c899e8f3b1474436471f8b36252c258c26d09611c2608987ca8b3717441ae814d06161794001859a8bfb5634291905c8bcb060c48f81848b3719ec4eb8dd289131abc985446589064bd46e944618c2e502a21dc88d0a1510e64fb835883c707640f1910087e309fcb6e438580020dc448643679aa6139c6a4407f810e01fc244435586aa13ac2708c1c86ab300c2738c0c84f32104851422b90664372114c3cf06cd072e04880931f050676232864f2b220e12078c70f0e121ac205bcc0f09c2307a004cf6f0012468a046c72b04da496c1aa822b0bfa24b4477819c801302341918009011a02d64fd89e8811b023400491d9016a14e40bd865d0b32166a05ac08d001214e420d80b52156455c8649005028203140c992d1284102d60048b051bae0ccc67c408d82f205dc0048261011a1caca7e937d0536057429c802d07d2106c6eb80b706b609e40e480b5220e4224171871e816b02d4078834f08c22c6a078ca79066a2d0a05bc41b22d64334846900b018a05040c9879f0f461de44149595016e0fc47e0916308760e844af81d1050d02d6553833517a9023600482610b3245ac866908d2016451c06281410a32064c3cf87a30ef220a41f891630a723cd420d84390876565405a947b04723f04046802d01e208a40e5451992ce179428c471fa2ae43240a090c92112401406287c1032517964b38333066a2f922cdc435087a459c857916b211a458c25988ea8ae3050484b449996362a9c8018a7911da2c52183c3071c1111ae8e489e8860f380c6ff83070b4637ea230c335186d10ce2f28b1688230cc4208442b89c22c021cfc39f15e50026a638008873f139c5734393849636321a0c849031500268d18ccb073e0d640a285390ae20d6c2158433242603841c98009134607dc01d846b079e04b414d802100523dc4230849905da112c131817b2bae1e74af988b92d02166c3e3834122ba272438f439fa34600240be8539086a332a004c00902ee468a004d1a319960e7c078853902f215c420d835929ee0d6cb6283b1106e0022078c0f10132057c9be950c90eb10cc90787fa873f468c29c817908360e7c1f688750c1e25aa43ac539073e332c219835b042a3dc4a2e439f999621d429c841b02f215c48cf9099231e12cc1cf48758ff6332a42fc4b3126d21260a08133212902a606580a88013436c8cf901b2132463c0a080c5031612cc00487a4908b0d3418e47c7900e2afc5788b3116661f1c5494839810e0c3a233c46708c212aa41bd15d21b605c47ea482ba1b605bc83b44f389e637aa40ec6e30dca2a8a3c8c79117d60ccc628481392e62f3a403d39d15262cc41988abe8ff7037ca2147db90861d0a3e0d4750f3d1e0e062891c8eef1ddc27584e117391dde5c784e717091d2e35f86bd0d8230222c2c58515f62114187474984fe270a38fc79115310dbe1e783c906dd0e0e561838316691a3653e8bb516d519d6aaa80992a9119ae37186e5192115d6392857488f713ac6cb4373902614fa184c3731b06139c2708da680570c24015447588f611d4045461d83c21d2a306c0c50ff516a69be8a8a8af714e48d041919baa06446c242818502342a279c4f31b490bf617e8b368657182c35683cd065515be5e692c91a3113be2778dea8a8b25a484044ef957e23c455444bf92b63fa222cc9cf161911160758aa485a70b4cb9e91fc88833ec4821816d21790e0e9ed8b3885030a0470443159c0a34240758cae85fb0bf457b4307996237fc4768bb685fb2b1407d8aae854f18042fc8e170ce50a76328972a841f37c41078df4850303ac658426b9a2631344548bc4803f27ec00f851d1edd08b695195d48373011c02684408193463ca4a9118803f0ce4b5f80c904fe))) (q (q (ReplayFast.packedGroup 6 0x169c6508879174d041630b83330e4205244458307194a354c6f281051755052619991e1194a21e45d5410583fe0d24082887880b7016c6db805b1b6a152c02dc05b029237d20d8cda918a2349c3bd84a90949052602d81491a0a37a4373855b1b2217341468ca880b7016c6f6814900b606c429b8de704aa169c6f841b19a06255c371874311424a6c150832f1ade379c6168255244a06c2150c6e30e862274450929b100a1c8c6b78de70ab60e4412a9225054216846ef8d350d96503ca168d8f194e4544127975480b705241cb8cfd0c7e1b8c92888a1113e4a6c66883910d22316c02d8cdc872f052419984611ad612643228de319460e5c1c887af0bda06ec450889d100a46ec91a85f304da10cc213459b86962d5a24ccde3194612345d4446186661264230932689330ccc24c8c72829305246db8db50a97152c67645759b6603ac647454b991e1b942a54149829201b22b5c96f1be114de66c8d7e8a330ccc44591e1096f21e45d742d5985a1b0c5d64149829212dc16a8df50a6e340a16ac2d51a0a146416ac6eb0a96340467f86b505aa2344993454b851a0ccc1a584298da6178c214453781d637c228ccdf301f6364225bcca7029232a462d8ca30666185c31c95cd1949115e0849712849b36441268bae836f218c1ae414982921a0c344848f036e363c47d848f039a115c19a84b186662f8222bc48f0d121a0c22b8ce119d6333430d8d3e88af1a0c86c9418836f322c6378c8d18ae322432283331c41052647d8149039a4c4c37581b71bea35bc6168ddf0f564c9a0dbc1b708ca115c6148def096233fa232c33506662f8a22bc63b0c2e1bac22b8d052ba62f8a22bc617093230bc6f085590bc906de5fe8d7119a20cd425841498292329c47d81cd08ae06dc6608c5f19122f6465a86e3051615642e644578666204a0e6c6ef0d964d8c2df83c7094e171c30181f3127106de31d86170e961d54448888b0f9217649938c8d0c462f7465b93670c0a12dc2b582ed115650c20a4cc7d18fe315463c895318de1b8c1998899060e2d34448814917a2003c18293cb0b8e07320a4c7c918de0a2c2ba84b72c9a31da036c03d160901a629b9588807b11946eb8149007a01a422b86a30dda01b4196925b065a193428c835704fe0fc40db8e112c6501b603682a500790a0630f87de80db01a401e806d0a6e48aa036c06908ae1bb46ea86b5029200f4399889311164a6c6d5806d1aca09646e8406da3c2152c036828118b9115e01e92bb00d10a0667e825d16c905260348457007901b61408cd2807b06446e98dd7007a01a40a485f10c2e01a437694cd00da166c2d096070e2917c6034865329f1166e6d58c231aca37447dd93548abb48540bc89a8807b00f40c844918aba1244438403d807a01a403693c08b33590c332403d9bae33e40c880690a3247ec01e888b0a9747845d1887919390b264fd844680d32c140348dd88463189c102827f0672152c11842a584fe0ce41ad4069854a4df4034403d807a1cca152c069064601a4164872b00da081431393e704fe0ce435682310a96578c29c82a522bd152e28f952d00110b26164846593f60642164c06926fa0b246dd8dbd182a18e401e8617066a152a164cdd305920a966eb833518450836360820c816b18641524069816a01a218cc39108450a7605e86c50539096613b869110fe06ec2d0825910050a065be887918e901a667c8dd700d236fc199828119660a343758cf71b2a123cb4486430b3237f4170c65105c10c560d2957085c309c4ac94069862a0b84140806904ee0c141ae406980d2375218ac333062a166c01e889121b21d3464243158cd60a041708651066627a401e92f10dde43640258c91190a2f543a6848f112215d446a8caa85c30ccc140866b0b320c540c8833306322d5486c86bd05c22ec218cc8991b090c5618a828b051a2f5218ad4392e161b045a142819bb20c646ea8315063237541408d0b0d6a2344b8f42818632375414083191baa1ad41998464886702c412b43199bb20c642198d0919de342c67e971b1142227494d875d0e8a2f9462e86a91a0e17c42c98b650b4223b2354d60d244a2d9432e8cd28867374c18c8dd7086618e43a1869d913a1d742fec33329590c6603683191a1233bc685971b113a1d743a28be50d3a59aa18cc06d0632380c657833321b21b0435e8c330d3a37e218cc06d0bfa1a746eb866b0c720c643a1469d801e1bbc9bb431986660c622fec66b0c721d0c44e875d1bae1d143a68c068bcb1b0446145cd8e421afc24793a70e99166e01e90d919222f5465696ef1909152e33594ea807b1afc01e44b18d82436224cc6d3111652b2232c6390cd63882192c3fb0e6d0b3635a94dd27ed01b6036850a80fb05cc192406d88ca2c144fd807d1b7e0b3426f851d1b2a123c70486bf0e4212c40368d0d26fa30dca068109196639b440884a480db123c35f849900d912c62478e090d7e38148ec8d0d060e12664488815094a04244d18343186d01b635f833325f237f403682e1034a1f3461b433d8dd60a34438407d93f601f419e85390a3a193c166862723d217ec97d850d029621b44d1822125fe26f474e8eb0891354cc754446ba0b2432c0b090ac88671b8c3708db8867b10cc16689fb0a3a0cf4a068980886727ec1668432886f14744c044338a3a) (ReplayFast.packedGroup 6 0x1b41218010835b1c945e98ca5194206b46474249970e320c1248d88852303ec6394011804e00440364281856613ca11cc4e30dba532210fc7b71be506e627197131cda50347ad41b19b1a03ac64141ad8ab60c92008c9090021041e0758ca280b7113c1f940478db21b9464b401180222ebc4fd8b69175500460238011267636440ff8d710c9227eca5187251bde36dc69b8df30566138c21386b9185e378419783250f9a156c0d285bd1bd1004699d80470c8e07fc3928011065a0cbc8f9849300b6041c0d681b11b620acc60941b1884e09cc1598c24835b27ec6f582b31855041e6b582b317f900460d680eb0db206c40dc8c8f0d721b64075834d091e087c27185ed02aa054c44f889d102a207cb5e87412cfa13c49df87690522041c1c7801083730d346ab8d6b05662ff408488692cda1d020d8cd8b05661b0c60241ad93f637ac1598db3139630aa023d33b13f6011c5d7870316e22e1c5d58b7b29520f7c2278a8511c62e92023c703008e07fc39282811b2235c46db8df3084e48e46f04047808e0cbc249832f065a47cc02d8619069a06b41ef844f036216e49c141b1869a228444e87ff24e646ec1fb868f02d60c720d6cd6d23f2359a02dd6371809011e1a681ff00b61864a1f81ad1ada47e4023927b1acd06b630c943f1a95016e69183eb1a65011e6a58bfd0b16355a013c0471a06016c0368afd004d06ae8658fbf02c642b2013c05b0cba009a03ed1d300fa08ea015c00f0055009e0138047086502e64998e1a804f01b402d80470a5a06ac05c846f08c614840d68ca7175a379c0ff92d50382009c0f79118804f14240d881b9022a009c01081d1214a42f40b180af1f6106e64d1886d065a5634b1587d0836351ec3fd944903a211020d6d2c50add02e6036805b008e06ac6538bad0a5a154c29081ad0aaa141c98381b9036202e4255885b047207e42d0835f065a21e43f2929b1096379a11cc24d0236218c14b8dec817302e4b18803702fd06c61a4852d0aaa141c0dc81510472214c5fa87e526663204b1887bb0c6a02c425588ab282906ae32a86ef0b3e14b40d5846f08c611a42558521194e15445d688ad0b921c5c359800f06b20cb443c87e3102a1f241c38dcd283206c21c3c8792546229493541ab8a5a1954377859f0ac6154c2aa85210a0e0f8c0d593330956216c1d084a70b920e1c38b869506b2184435b44339be225bc6fa404780da016c57e8046835b193c29681ab0c4a11b40dc930729161122082c6b50df9011e02d80470c9e06b40364047808e04146f7402b80561c62082c04700b60414682424d8686218c4e141058666041464d8d83060e222c8f088790499041632e810485b70514a43424d8cba2e82023c05b008e33fc6d8865d049a1b8c19982db051a5cb4aab42db96ae2264644424d869a166a023c06d00b6011c676852d0dc610cc22b949f18b6337468088912e4e123c2718815103e20f41a794cf0e0209345b18cfb05b6003c05e96a709720e346434433894a0aba023c06d0c2e14b41998613093210ccb1d970708c2252c0238416894b0cb447984648933185c19986130bfa222c369865d16a1118637183332d9e197448740478c2e14b42aa9347089611a4a56889310aa061c2d0871d00ba0c34185803b008e1dbc0bf445d8db21b8c67944578d7e1ad4673424d97c6340433f8cdc80bf22643618c0a80b701b402d8b3f00b601b402f925f04ee21dc12642f585ea357a126c34304990e5e4ea8ddc849b194431382012ea64f7cac6975d045d017e02f8d0300be37d402d8db5175a1b8c16a856b049a0cb43a4424d8dc65bcc44e91bb03fe48d4653405f80da016c02f824d1a0a4f746768cd116c6340437186b50e8622743ae9329198e11dcb1a864b072d09361268df306664fdc28c8ca8849b244c2ba8333049a06d45d5424d8dc60cccb79889d237621e40da8ca480bf01b402d805f1a0a017c676805f04990e5e67e848d18b509366688c5b16c6123467e864b0b820fc202fc05f1b6e0416199824d1951017e1cb8d57172a0414009884300bd0e5e371839700be10ce4878b532e5a2e1a02fc645066607fc1a696f3114222748dd875d10f25a644ae862118d24be402f8c9e872f0e5c1a68c732e5a352a213c3750bea206439743fb96b603ac5e442819a8a117469541b5950a1d7c9fb410583fe0ccc1a68281036a187c1ef810507f649cc41041b5866626746908c670d7e0a343ef861b036a34ba140c33318e2352468d828d0d7e0a021cbc33317062ddc42b8b4c843f0d3410f43258516115a150cb83170203ac5a6410586660c9202dc06d00b604146818ded051e14bc12d93731b6a18ac5d68d6f1be2379c36e974b108e21348dd87630fae329c0e08830820b01b402d8105072e33c412d8cf30d6a527c449929b05420a3c5b042a199e633c4297937305410e5e12d8db10a5e0a3c9b9862b0a5e4dcc147861709060ccc2aa844b072e4fdc44988550cca169c6d74397973a37041248c96854333f4b908c58820b01b402d810504b633fc147852f26e633f41508d010d6a5d2ca6c949e8543335c5af858d18a909563658714820b01b402d825b066614bc94c8d430c6a194c32d86d7020a328c6f18ba90493092424d826302930bb41ae41058666120c30b85550896041435a87311126222c42a91e10cca)) (q (ReplayFast.packedGroup 6 0x18cc1f18027056a1cac1028765241602dc07c8db0816f13ec3718743113a1d741c782d5016e30b435a8578871f13ec6f580b7185501f601382b500fa0e3c6db8347185e14ec184850b1a0a1c94197828b1e3e37cc36e839b1b210e3e01382b51b6e14ec6f984e7070f142c314407d86460e3a02fc027056a017c03e865d070e0f32157cdeb18361b6415743cd99da304c6d986d90d862e521c3c387074333fc61486e30d862ea21c3c3871856139c60c8bf0870f5c6c44f883d0dc60c7427386bb0b76306462986c316e10c763718d010d862eaa157ccf10d862e6a139c48f0e7d080e6f58cf31b9210445ce405f804e0ad402f82031b6e30bc682832f068e14ec6f984e70a16146c8ab4203804e0ad46db853b0a3e14ec6f984e7233e37bc69b851309b5017e19182b50a76147c19c831d22b9009e013971900be36c44fd865d040503e615a853b0cba18cc39582050672482c92c8843247e0f3428e80f88407304c6da949b04e6222a02fc203004e0ad432e89fb00be19744fd86330dc61cac102920b09f61d0c44e875d055e0b5661493ab1bd90abe3958633040a482c27d833929fa07444fd80b717a62d047898c26816f1b8c3a1889d0eba227c40a8581070d017e02f80b70d1a0cd41998b3a816f1b8c05b826b16922e4408486c7115d02de1578b4711622e3202fc6e30c8e1d0c44f889d114620548dd875d0ec20b5402f939d0742303c5f480b70a8205940b788450d0a4e2a1d0cf570961017e37186470e86228c3b0889f102a0b5402f8c0f17d202dc24791d528721504342968480bf1b8c3238743113a1d74157805f27ca339216ac6e30c8e1d0c44e875d113e20543618581275633a2013c9fb056a009c29d851f0c9e106c313865d2c6a09fc1f892fb246217540e791a3226a4464af381d7203608fc3c0402793f6080c01382d51b6219746098db52936222c8f08b951c5e33b216ac0270406197416a8ded069f30a437193ab111617645d496f319fd0b5616a8465055d0b56371829985aa340a013c2b50a76147c10180270cba47649f38299069e074442180f9079a0e8460d43cd879a304a07ccc991b8603e45cf43cd8d8226ba139c5d904e5009e15a853b0a3e080c32e91d927ce0a641a781d109f6009c5a08bd301f2309a013c0271bda0e863608d311752160c6514027ae36009c44e84550eba121c1c3c7451b1d080e4fd82b50cba0e8432786272e3209fc23883f10baa06f42fd89bd0c4e09fc91882030a76147c1c3911887430e8432e87911bea37bca56888b23c2341425b8ca8874327ec1c7c31d06720ad429d851d22b90e1e5d78de9038232a21a7c6a30caa167c9ac83a10c810c766fa8335185d011e0238742856b0174111c32300210176008937d039a0044036852d2c7e017411182b484731b8c11c405d8a5a58fc19c835906b6017413e850711650ad615a85548447476419c815d02260d641ad822311650ad6231807c808f1b8c02342b38d6a1b0460e42739b6e09cc5ca41cd80da00440e6852f083d093e12e8de28473191c1a7828927662eca0e6c01100da08e49be9605185a37d46da86e31ade4c4c5d68ca7069e0a2424685ed1bce227c44e8d8f285a0424624824f1bbe39940e692bd1be20bc4782423980224df411c4281950a36ca11cc23900da004415982812c0a2eba159d3ab185d0a066db8ca9185e0a243758d711126224494d87c904ba37a46c894192e46190c6f981cd1bc109d619c91d906b2481c1084239802208e413a8645067258145a9835b16821b9413f83350d8238845d4427586720d6c13f8275182636c46478335079909d6993889d0eba4eac5e98c291c8a3012139d26b191d01f619c91d924b60d6c1ac815d056a09f4057807c8473004419c960517fa31cc1ad8b7b066a1b041a7827f253e35aa106c6e5191d06e631c86170e8a573461541ad821206e2089c27d1109016e6db8c8f1b662e5460985dd1b59009e69a8d3717e22dc463486170dc60cd4106401180da009c008805b19da14b44fd87c3068e4cfc35986cf1a02331c66e8cfb091e138c2c796ab034a5cfc67f405b802201a402d4065991e360407d8db280b70044013806d0472016c392852d13f601946db8def050237cc2368c2f0aaa0424192940d1ce901964fd80650a5a4cfc3928727265618c43e183472c6e1b3c08981ad001a50342aa839708da15646d88deb064a09ca11cc05b0471090e3618b8684735ce46c5405b847227ec02d87d91b6508e6b1b805b13f60194296933f0e4e4cac31887c3068e1b3c08982431be634dc11c8de08487019429681ad001a312c0c041adab1a59544e9865508d606b419780eb1855044ea86944300f901964ba934680b727ec0d88d9080a75b0408989c6802301b4008805300b614bc9158cfe80b7096c297937319fa33446768d012b9e3372029c0111a0a016c008802700da27ec6768cd108ba33742478cff0486145c926873b1a0209d467d84e300a633f432580648487123c6808cc70d72138c993889f102a20f425086fd06e20dd42d0933919f5016e0088d05002201b4013824300b633b428b8cdd1a02138c6be873b19f5016e03680270022090c6688ced0c724c9c450883f198e0f7c66e8d012ce2016c67d42439a0a3344676863910e64c9c45087ff19ba331c1ef844f00b61e6467d4011804e) (ReplayFast.packedGroup 6 0x37cc22884871b1905b629d853913f6142c27386dd1ec206241918d05051605b46c8418989ce2a1444f8815107a160402f8c8282a7004c191801313f6011c29d80270a72142c97e8d01065e37cc37186c302a505b62708f5d073505566c68de50ab60e6a0a9c9fb0a76142c1a3915923e6587c3bb40b58ca61bcc05a4059802601640238027273227ec0a98bff17f62f7c07d8bd082a74aa49cc89fb02a635a46688d4b0ab61c9419241539aa6335c6bb87250516083202cc027008e14ec29c801313f6142c02c91a081f341bc86b816d1f9d01662708366808f088c009c0471826011c61680470026009c0e680590a7603e41aa838681f34bd407c8c2880b3009c5fe8047808e36d40098027008e355c0e68059066a1b040a98db31b624fdc95d889125521a4c64787c9107a36bc14482f1235e4d0c15585a1062a36b20a9c6c10a7636cc1258a8880b30cd401381cd0026011c6ab92f529f24aa431a86ed1b6236bc2418451128e16842d187150d9636b2023c013004e011c02c815302aa06240e6410789c2041a0c4c53b262e340c6f8828b1b1e14740d64155839a054c6f886bb09ce05546f3934b29ce37b20aac6f3257637b422884e70d76329c44185ba82a7073497a93cf23f64aa46f68bad194e379c241845103820e440f78105a22a57d48894059866a1b0401381cd0026011c9d588931122222c44a929b107a47843b0815502a6016408283352756222c8f0889100b220f40e34059a3f64bd402c4153a756222c44888150b0222543b091e11126215440283350d8218ec30b845105f62a2433497590a86168427284e903ca06240d38d01143a28640a98f691bca1efc20a838d084a099c12093ea834f47ec954824919b9054e131929b100a0e443488153084a010c0dd877d016208fc7b48257120d05560e693ab112220542c088950ec220f4449929b066a1b040aa81a7038e041610192bb0dae082c273810526be14fc2dd85a108961b34634420b9bca329412c825d1755080e9d58891102a16046c541c78d821bcc95d8deb09ce16ec65141a7a5ea47ec5d48ca32552093a0aac855100a073429d84830c76185c22882fb151219a4bac85430b420f14274826303ca06240aa8a1f143a2864195875b0ef2054c6f286530de602d420a8d33071a10841ee920e82ab1ca437693cf23f60d74954931b061a4e6cabe851d170e15741434153a53620141c88691084210941f09300808f009c6b78027039a4eac44888150b02352a009c0131826004c6168013004e07345fe8047264e22743ae815308ca4f94602415381f20a9461440f9988a3012023cc2f002703e46da8027002603e40a98db72756222c2ec804705ea333a0a9c1cd2756222c2ec815302aa069c023c645008d069e94889b71abe356c19586d92e3e1d0c6ae86470c4a2de43ab820b0f1209dc0e383e682ab07340a993ab1116176414081cd054a346c29d8d5d0902147c26d41539ac61b049d581531b8e372c44887c9066a1b0464d828905e20aac0d2866c82a714ec1848a8881f3009c0e6820301f2004c6b78df10d764c9c44f883d09ce16ec65340f98026009c0e687210d820cd407c86e30af220bc9d5889111161f2441e85d923c24c9c94887430e8e17bc323822d0462139c16387010b76150429f82f705f206241e18c5505160e0418d849102a605540b083f912a201ac3b3882d0eb2069c2db423199ae436463d422d8d824eac448883d112620fc1888d6d09ce0b1c38085bb0a8214fc17b82f906a206241e187e90fda16dc21f89511ed1085e1a6822d07a508362ad86e70735004e0138217046236d401382170462073429d93ab1116176429c80130c8a08343a14013839a4eac44585d9252236bc29d824300263572121d24b18e108c61188243039a4c9c44f88150b02363a121cd6f04631b042bc93ab1116176494893271ad2073429d8539002635aa10bcdb7040703e46fa4013802649c2083c3730b0103e601381cd2756224440a85811b2102de2c093d123c901f6084907280f74e745f38b4717b221e494b93f6804f01a4013405f8d7616ea02dc39719f500be0838cfe804f016c313864f004e1c9c995827f0e7a0d1c1fa86cf07e25c64b9f821703ea01ea013c07d00b6193c01382b504fe19740178b6f00be0f3431380f9185630b437186b5016e080cb798b4080bf0cac932402f8cba09fc32782b50a76017c1e6862701f230ac1018c2d06662fc40178b4081f31b8c18e80f90531017e8ec83390cea017a101c6e317d22cec35a8647016e1d0a0dcc3fb16d502de273889f114620f43b080b681f31aec27386e3275620bc448853f107a112cb5182c6816f0b1c2d0962480bf193c395820524ca08c419c8bef04be26f202dc07d00be0f8c01382b5016e4cdc07c83cd07c64cdc988805b1b6103e61f1933703720e84371971b113e080c41e881501f230141398c2a84075c6c44f88150dc616041218cdc83731b8c99587270c6608149329311241618d43ed889f102a20f407c8d8b0b0230a207cc53b01f2160461282c1185503e61c98d8d299e361a05bc07d004e02dc32e80f9055e06e460e8c1f0db20acc4d741b984061aec36c89af19ea1b0c5cf40f98dc603e4403834f04d503e6371971b113a1d7407c8be305320ccc0dc40f9ae3622743ae86e30e8a0a6205bc07d00be)))) (q (q (q (ReplayFast.packedGroup 6 0x8e011801b0042081c466407f88d606dc121903880fb58d433d864b2ae901ee204848080b310247424053849e06aa016d2110751004e485815d0059003636c94b90e01001e00994c7029e001c006801313f6208c029814d0a2e0164a06813480b327ec3938afb061e02bc0f98347265618c42bb809a80a7004c006814f13f6053418780890a2a1f0a009c013000e014c02c800d09fe007c10880530026003427f851c80a7053c0298067257a01ec0ba898080f7053c003800d104601f402980670aa64af40a6800303da074c061406780ce00340a7882300fa153495e853b029a511c18781d30a420fb44cd80cd0426265c4bd83c308be49744054067801a004c0a7882300fa153402992bd09fa14ecb5f814d09be0bb42568249125656340fd81f307da10341ad832d0672019c14b896d132205d409c807f0f2a1e3c3c687ad0fe21e7c0c980d101a624f449090e280cf37ac27980b70db20eac5fc4053801a031c02980c700ce05440a7800d029a004c003830f03e6208c03e84fd15f61f9ca238127257a153433d899b06b606141498e5304ae0cb4260807b02ba0c844f2831f0a421a040d183e501ed031e0a7800d029a004c003830f03e6208c03e9447024e03c42a981830ff6101c06340f1801a004c0a780071046019c0a6812715f6511c18788cb03e6031eb40868106b6071c0c240c3a2e241dc84c90db226a446409882e309d901f60a7800d029a4e94187400d829e001c006807d240e04d203ec00d1352001c2ff4067800e060a006c007001a15542a895eb081256340c1400d800e004c006806702ea0622033c26700ce27ec21b4067801a5634133806708122602033d1d900265afc003820c801b001c0a78013001a1bc4186806723b2081419c807d2c7e07341ad84d30732218a033c013000e06b2006c013029e001c00696bf04ce019c4f483390421019e0a78afb00265afc003806723b20ce41529443119610040d34067829e004c003800d2d7e27a2006d1a3045657ac6d0840902fe0d1c2c28129101e0c3a005c1db00cd001e005800d02f205dc0a79207002614a44fd830b018e1474307905d06a6007c0618983000e0ce4a3d8774800f151400382e30881031e00589fb002614a4063851d04e9031e005814f13f6004c006817902ee481c294947b2cde03f424b851d04223dc47b7901b21b642641a9801f044e03c40628203226a467c87d91a5050e09a488c400b801a053c903800b018e0d1c12c40c7801600340bc814f240e004c299853504b20cb41a9833901f251ec10182131f8626943d981b9045e06d45d7400b829e2bec0068179240e004c29985290a6a0bb4a21809900161c9c191932b2e12531c3e1834728f627a4af595ab08021b3c130835b0872257c13981f70c6a103c98f80c704d626b486a426b88a208bc00a8c3b109e05bc41d40c789e637ac36c8743113e20f42f5953b1815002e006817902ee053c90380130a520bb428e821106a60ce4a3d82032d8644d480d90db22e2426488c8139018e002a006c013029e09ac95e8533068e27ec006835b03ee09b41879215025205f2139c1fb10721782135c0130a5210dc133d2bd029d097e37886c91372007c38c424f849e1674851424f82ca05c47d0424b81a656e2124d58d10ee4bfc90a423fabd609620a7c249029d06de4c481692145053e127823f06ba004c125950d06b20884b1f96c1029e13f42808862829f54340a7963f0aaa06dc239852084b3097411d424b847e0d741ac85ff0495093e11f801304b2093a12ec9bf1f5a05cc81c4259a3d650340c4c1890f8619da127c9a70269092e11089a8847f08fc124c34706b1090e0b2902c847f004c294835d0a3a0d6411f950d134e5b0211fc221138d08c683b90b902d2457207cc59101f101fe4c888670cc501ee03f807a845f0a845af422d934a449488082471ffd088e37886a109b1083611589e8841700d401990f2840707b43ba41b983722f320fec0df09750166378805883a31764b7b41898d261a6426b40f984020624117400781f2239c2a284bf000e11020e6c64127cd069e04c8185035a04ac70994fd27ce07f4b1f809929fa0a6c0d393e7241e00b40ba921b0746098432f407d8d5e125c03e41c7825657e426089e52cdd06b60c28183025659ba0d3d63f05ae0ce49f394fd0d4622220c4d3df245a095a0b6c1d1039e008c04080be80ab20a402a415f810e045a0aac5050a06022a089c1132885054e71c8ea8824f01cc038830e820f14f4475407b989a01ec6f5407f9bd601fc05b93ab1122222c3e491e12dda3394b918c5e816f1c146d1407f96ce2e3407d8b5680fb026492c815e80b3046c08c940d024d011e1e084f8804f48f42f388648027009cb848012804f011c00989fb00b236cc0098059004e02dc9cc8d571b6227ec29d850b020e01fc08d8c131b02092c03e410788a227ec29d850b232a0d542758cdb065e0d1c8aa40b7804e14ec29c801313f6142c12591a080b302dc02c801313f630aa05bc059002602dc9cc8c0517c603ec5e940b7808e004c4fd853b0a16139c013857a80b3004c023815300b24aa49cc89fb1a021c941458de50dce055202cc01302a64aa402380592e121b740838d8b02da02da083c6bb09ce1144083934b1b1105b61c88de282a7004c4fd8059008e009c0a9816d1bd6) (ReplayFast.packedGroup 6 0x3ae479581651d410266030805700ce4af414f85610ace08740d380630c1605ac00285630bae223c05b40678c1617e4a9580fe80af018402b86ad1c2605a4033821d05a20264055c0050c0217e473f40998ac200142b180cd0bad019e00280010c0215842fc85630cf2175c9738e071ec639cc24f8af080af0184055837701c614ec02b821d013218042fc86730d5a08741688063029e05ac002826d1f3a216403381ab035a044204cc6ad05a2018c0a7816b000a182c2b085630ace175c067888f1cba02da02bc00500020dc430085610bf2158c33c80ff0bae381c04c8a35053e015c7f180050ac2158c6234057800a158c2b086010bf219e42eb8f271ec63ad47aa80571ce5026604c80050c161ab41688afb110d02ae030860b0d5a05a41948101000a180435685f901560874168813b1cfe033e0028e17010e033a09dc6ad05a2001472e8a83150e2a0407d8a94819f07e4002830e815702ac067406180c204be1c28520819f001430085610bf2158c33c85d702750186067806081ff001430085610bf2158c33c85d71c39033e00286010ac217e42b182210cf2175c7038deb095e543a030c52104420fb40a7816b0a76001400083710c0215842fc85630cf2175c7038deb2a1e033c504819500c2010c5208edb1dd5018600285630ac218042fc86790bae381c0308001006a01ac406845f1eb101e603c81e703b63b5203ccf1103b23baa002c12f035200143568079059608743058bef1a1d01e60d480051a1e04bca19903680ef00041b885610ac6110c07f4005800a06247b781a90ace04bc35681b705a208742b194450bf21a5c00281f70e26053403c800106e21a7c30481bd29ea104c03b88d9038d06f609786970bf246dc0de8522838f158c4e688d2836f001438985f9025e06a4a198697236e01e400083710d5a15849f38f2b08862af20d4c12f06be0c140978a3503a904ee703813a825f04bc7b7413b800215845788b1f06ea2b42097c005003e1a7c34b812f029612bc0de813a803f13fc00f413b8a1a0f6438b412f800a04bc4fd854d0a3904be0e3869f0d2e1c5c00281c707b204bc00083710c1217e41108413027627ec00083710c1217e411084130a3d04ee687800500f200042b08509036e2022097c005038e04bc30085610bf2158c14281f50cf2364a097c3d90c0217e433c81a900c2276409781c716ba001403c85630aca14ec27f854717ea3b0c00080351d663c34738813b1261071e0de85630aca001400f8bf50e26033c03c800106e2158450489cd08862c720dec00501ab151c7ba40cf80020dc434f86ab0d4a158434b81f30572033a002cf6f13f6001428e406180c23ab406a8ea6800b00147b641b9800200d476787672b8e1ea47648ee32bde3d8a002c005061a112c03c869f0ac217e42b186970e2a395c2d0877303f64d14976847708fa234c70088c1116e22d4373839107be108a0dbc8cf117a0dd445a40058d2e1a7c0028718827b14a490940058392001205bced10b5e3bba002c53b016e0012088cf211e4e1dc473140b7a63618042b085f90ac606dc7098111043a19e405b93448223044429d86ad05a204f20dbc6f90a763ae4000847f1ecd06b600080350ece3a1c3d48e5b1d4a550c75141a9836e3af40ee8ebe834f3b140d6416b80020eec1de8f4e829f5504aa341118d3e1a5c38c8353022100160008f67077a01e437c80011ece3d6473b80051c9104f603c86f9000200d41b885611ece3f8c75c8ed11cee0ef409e8a8711762bb403081a90ed9044634b869f0e321c5403c86010ac217e42b18679268a0ec45238827029e0a7c15d82b9177a00041b88f671fc63d6477f8e77027a03540b58110829f1a7c34b8719257a1a7c34b87150c0217e433c90170e320cb403c8a0929f233140de832b00020dc42b18fe3083102de52383b100f21be400083711ece3f8c7a58e7711923a3203cc1c7016e053c0f6814f016e01e40e381a7197a558c0e6414f816e071c0a5807907aa069c097c01f0a1902de03c80b7018605a4af58f231d6205bc73740b7838e069c03c83d5003e06e44d580b7044e053c77c80010ac615945fa8f45076614340a3951300c604bc00080350b66198413d81e30ed507b6ab1815283130c14a064079800e01e434f869726dd01e60f681c70e26069c00083710c1217e403c84130406097c00f85230312258a101c1c703da052c1ec81a70a1901e60e3814b07b21c4c0d3869f0c021ab42b085f90ac61a5c101801d0a1a01e400f8679059607d46c94203a81a071a0f6c1c70e26180435685610bf2158c003857f059e364c142867883c705ac0db41cd9dae3ac20e4c3052579071e34f93bb000d06e64fd81a70a3906de75e8ef4836b1ea43f88796834f069c7ba41ad9d5e04dc73c41ab8086010473e41a78346182c35692590672068a0b4c4892a663a440b48e5a82d707740eb8eba82a738e40a98e3102d63a420d1c53b0a5200420c4c69f0d2e558cb1e8718803b0074038811482eb03c44d1417384fe05ca004c50b001105ce078835a82bb375451885a51465053e11080b6826b01d40398816824f07a44bc81c8821f45a429e916e81fb501408740f9850611d207bc4d1242503c61a18006819b180481b827f2a125b72063c1e30f15030e77e8e311d5205cc72d40b79c823ac204dc279216d)) (q (ReplayFast.packedGroup 6 0x32c0fd91390102022404287e7220207cc0e98049038a41244c681d903150716872803300860124780849d22560efc3b387a92bdd00de0659101008644e404782472ada1df43d89489038a0b8c2c38589210e00dc89981412ead0136378871923521352024d13503da0134843804909be00aa026d135009a44c42a49136809b078c0269135003a00aa0f1c1e32269013689a804d03db44cc0f1c547226d013682490c501a6112c89a853b09be0f042aa81e3215205e40158fff009a44b4482885e83c7137c82480e501a608d40b0879f1d1e55843bc84ad09662144896955d0c063ffca0f841b28410776ac68ffe83b31e7c3c6944b10cd07560a685470e2657ea0cec3c1076a0eec899912d225610f4261860281bf3c0406f840703390006a9b8fef00b2189c00041d18c7a169c2cc9720817321cc42e885b0171015602a84f4833347f40cc922f2d19073607482e302410726120801a838f1c6438e86b3129d06f627f8482837300ac2a840fd81fa219a0dbc483278106c6b5f806c82270a7c00340cda7322ae44fd8b0d154a03ec574405b860a016a05bc54700550236396802b09fe02dc089848303620334046872d016e2c42046c81d12920232089c113005613fc39680b7161506d60da8a7f114e2b120dac7eb15360d3453941b1805614242838863022600ac284850709fe15342a3872d04b602dc12681b10e5a2aa45998abf15fe2bc4403885683630d7438989d6822700ac2a685070a1220242e8867c8223329c6f880fb1a0500ae01580e30a5e48ac28b8111154a2ba4297855513f6044c58680fb15710446297853b000e0444b5f801081c700ac0718b11154a0c8c55c80eb02b727ec586412d83623372089c28f0a5e5afc31b958902b6027c179812d030903fe07f8ab082230cfc9ca40e38056021eb1b800680bb08fc03f402f85e22a82015c0b90a9200ac91580b9005600bc147854926e614ec9e796bf15fa004404380db23de5b2c010805d0259021e29d80110a9202ec0c2805d810e02140a285df06b2017419691df15562b0453d834901c5027e04f91ee81c72cd45558ac12d122bca02ecb0115462b9c07d8ab6805f152420f402b805e2c3c01780b90a760174003852108f211cc01580c3041d02be373831880b709fc992402f8172143c05c81b50a42118c088802f16162c4456d8b0d01321b640e8888a805f02e40da85210222100c00384630896105c08980af1126215406180e3005e185c0c385a10b564f4c02d41139bde35c46f986170c76527c44988550cca16842d58112822311cc23c844b005606dc5858b110c2e04444498855030e1684255871c836f11e4239802b000d06d605c853b0a42118c02e8b0b15f22ba45888adb0c2e1afca69402386a64962000c001004506b600081fc8357000416d41a980020ada050c0010141069e0008316833b00044de4195800258720c9c0011f09062600086a682d700042164169800209420aec001058503d600080f482a7000490e414f80021ac209ec617030d00ae378802a825f0c04181847c817314840978b0f017204f455c8b110aaa14b42948adb15f204045748ab916221afc3e78aa50bda0a34b93889f2d362c2c31294ed161104f65888ae90e421554296852915b62be4371848f027a2c3454284e3113e3d942af85a8827b2ba42aa852915f2123c35f8721019a2a2c0a78b0b027a2a920a7c52b011904f6312887729da29dc11c8b0882772bdc059c0b315e502be09d80af005e37aa09dd49f278904d631c89f4825f03542aa4113a7a63782088d49f29361afc6024101888a2c3207fca9d01d62b4a071cdeb194a340434e87f880c70ce4031927881ab14ec294805c819f0cdc36a40cd866e23ca009d4fd002500be0178dee81874df400340b98a5e155205bc53b00b902ce55080eb156902bea5680af293d018e9d683390226018a057c33308ad02ae92396728133527c35f86b515e50236a4f949b0d7e2a1a03cc133032501de323821680cf067433d40638672023202bc3fd0451012e0a084c880370314059400580661872000cf6f26560014000801b009654dc0314005800200142b0856311c2237446788d300ae1ad49bf86db0b4a137ca6e4063800201c4037807300ea182c35680f102a649643b740579c02001409a804d009215842b188c111ba233c46985a51885012e0258005000204d403a80ab01e2015ca9e806306b5015e0028135009a01242b085631c0251344fc815d1885012e0028001026a013402580490d3e1aac2b1805709ba019c2a68a0513f9019e00080570d561a7c26e807100ea0014288855480af00140008135009a012c03a85470a920a9c0338e0700f201dc7bc8f2b043a015c97340798a92001400081350a8e01d415380671c0e0134025821b00ed019e7008005026a013402485610ac628045218a550a9e310a030c0e100c1018e356800701860874168406187aa22ca000d32b0a3a00042a48f7480030354995800080af3ae40b88e48800304bc02b8555027a015c030816b0a76001400080350d3e180435686a50ac217e42b1869700c6069c033821d01ba02641658c4f035602dc339950f00f21d9c08d8119010e008405781b907da12b41b68c4301724b9c61e81b5066a3b0205bc0051c2e021c08d409980c2015c4f380050c0217e404c86732a3e) (ReplayFast.packedGroup 6 0x1b6428084fd09be2a8405987eb01421f849d68ad9150e5bdca09805e80b343ec0f49118803b007402c40b9803a02e205bc01d016d04be00e81b8824f007409740e3803a038a015c01d0055023600e808c802700740094061803a018207cc01d01f1002600e8008824b00740aa4121803a119a087c01d0f4d03de00e85c4818f00741bf40b1803a1252052c01d1165028e00e80a281430074437408b803a218a03ac01d07cd01ce00e808a80e30074255406f800e035490f81a2803b231c07880a1118e01c4037807300ea00743b7807e81434f0c00388c680bb0174108409d826615c204bd085222612cc88b408fa2120b7489e40858db2532c2dc40818ae61cca03bd425085501ae1d6946f0e2901662a380e280ab043c867404980ee29da01fc3cb0a8e0fba01cc37b0219001629d8361006a01140f0806b0ffa1fd43178455089a0014ace86f9095a142a01bd537000200840af400380723ffc0f180391ffe016489890c5007e3ee40658037258e000c8998055210e04cc02480e902c60e941f68431225a116cab44059807e00dc96380032266015484380391ffe431402480592152170c08384ad096644dcaae912c807f000c89990c5010244c429e803e810300e47ff8081000644cc02a9087096644b40248085086100fe024803f010300e47ff958d000644cc8628055210e012402c90a9020e06ba02cc03900b100de01c8fff006e025c3d080032266431402a9087026644d4a9b913101a656da01bc7a1218a00e47ff8fb9019600dc0ec83e8806f431402a81c48007431402a9087026600e47ff913702f202043d080031f720fa4910400380723ffc8628003226244dc02a908702f242a4074813301021e3c09084cb029a44940e691010f4206740698041006e035c49587d507a244e489580350ece078487281650315020689b80491e0202040d384c5052a142a040c7f10f36015484380391ffe43140019131226e05e485480e9224a44d40698987128a447c0ea913901023ee404881588103431401c8fff000644c489b81792152034c02a9087224a251488f814d006e035c49588d907a244b4895836106b6563411383ed0c5e4392001d0c500aa421c01c8fff006e000c0a5814d2092447c07291250996005c3ca878f0f1a1f743c2879f03be08cc68890e52242089c7dc4055807207e47ff4039814a42a402a90c52ac6412401c80c5010212b489b817713c2421a040c055226a012421d406788b6219a02ac35b00aa12b405290a9226e05dc84390c52266050401c80c5031624ec3cf84cb0f1a0274433904880ab029485490c5226a015489895eb1f72023c899814100721e0c89b9125007202c401b8049083614e41048a772552091c0e7910080ab43148998039018a012429e83c1009600fe256806c807302948548039210e05dc89b4039a18a029485480392266558c824816f01ed00e605290a9218a44d401c911f03da57ac8988133018a012429e83c1007a12b402a4039a18a04cc003829f226a029485480c5007e01240a780392ac644cc03391312bd63ee40b89121058a439447a8d4f28b6556c1db912b2ab244b2033c1330a7a0f0401e84ad024a209427a4039814a42a40a782ed218a04cc89a9049131a00c4a9a95eb0f2644c43bf80670072031a033c03f0712020437d8067225900e605290a9218a44d44c695eb2262001c00780b1006e3c0409381a1046e195c01c912d0b2a16443de80a0829f0bb408e84ca81ef03c489040a5814a05440588f01030605f41ae80f701de053a052c151218a03148248987014a037e3c287a11245029682490c5027205444c3860d218a41240a88987018a248c20d9049218a51e40a8819f210e02c43d092c70306077448291312ade214406f80a483bb012426785390c064aa41d68850833f0544058811d02f902960528fb8829f128cb9484cd033e053a0e2c8c5210d05960a890c5000e26140b282c5224105260038b32806f052401b41afa26a10248984085881244d2040c409081a44c4125912a80cf569c895405983b23ffa01bc0850102022488f87e703e607ec88090e52272065c862803700ce016489881af225a07141f69135081a44ac4c7836106f21fcc3f787b50fee520c1ca82370836485448241c5a26207ec03381f321ca020404480850fce44040e98081288642a40e280d30066010c3ad87792ad607720d7d11f218a016489880d303f600dc03381f321ca00cc0408089010a1f9c880804303a607f43b387a9035e569c89c90e52bde44aa0d7d11f03e607ec01b9135227206bc2068596835f447c0fd803700ce07cc87280330102022404287e72202010c86280592262034c0e981fd0ece1ea40d7829f000e4a2a0fec133028204e484391332b16412202cc037011201240fe8059226907f688f8037011201240fe8fef226907f6327934c81bf012433892030c9e037a033d13900920f0c1df83b9226244ac896867124060d940334037806e447a0f6cfb9218a26341f48171013a44820e2c133027207b48434037a18a3ee40f990e50066020404480850fce44040cb81fb03a6449401b8fff038a421c0fcc17b226d07b66259048838b074c0408089010a1f9c0fd81f321ca44040cb8033218a3ee489280371ffe032c89c8133038a44cc9fd8793039a078e85481d982f244da0e2c1331f72))) (q (q (ReplayFast.packedGroup 6 0x2c1ea908b00524164072813113562314aaf80178016422c014905901ca005c8eb403981be043201bc0d3018a45548048435007100a68af8029016e4572014c099215a01fc01f915b22be432c005908b1e5e4574582931f006e3efc05584ad096601dc8a895f5085e0f2437783a703261c64014800f023102ae3dc878f258e0e941f6851a813358f41ac407fa2be01fca868099016e46cc06a409980fe5434007915d011f500428e407f807e3cbc856805322ba00ac03f80379b4258dc01b407fa1964574015800b2116456c8aa931f016a041a01fd15f2196002c84580411e5e052c03f811b022a558c0d3915d053e00a40108053098a27742a3803f2af654dc2859161124e453c37c80f500c200d417f913c80ff457c03f854722b901fe582915d219601840a5915f0016422c09980411e5e00fc8a8808f0a1a12d4285809907620f648a7915522c200d400290ef00fe5c0c89e408fa2be3cbc26281a680ff03d4a3240638016422cad49205011d00ee069803b22a9018606580cf1f7d012e2a6915c8077034406580c5007244847df900908c6035a01ccf2f01a2032c06291211f7e4024ac6921507fe102c0b4400b8016457a019c00102cd002e865807f0066002c01c915b263e0d640bb90ad229605ec0a090090126072489081f701c200ec00d8237048e57cc884403982f605dc85690cb00fe4024049803922a2018c82c81390096452c0e4912100c2455420e860c809700e48a88177215a40240a3807f0096452a01cc147001614ec01983cb0a19002e01990cb025a01fc005915102ee42b401c817b201202ac09c8102815706343cf87792842106c509400b801644f401c8177215a018c82c90cb027200c40a38045025a01fcb3f818d25e61e7c3d1877911d255bc8b0915507b207d41da956b00e6265480480d92241002e01c8177215a018c82c90cb027200c40a38033025a01fc0c6879f0f4a1de4ab795a922aa4584ab583890016079480481d32212448440d82532be5018e01992128097024c865913d027e183400d81c9083a091c890915500c6442201cc07f01dd00ce01c803320b200c4865812d0252042201cc039098e456c2679151076e432c0a084ad025a01fc0bb817b0a6614a4856914b2012012c8ae8093263e01ec0e4827f224100e60a2803320b2131c8ad84cf22a20edc02290cb028212b4096807f02ee05ec29490ad229640240e5804b01ce072498f91210156028c8a796c722c200e438d85b109ed03be8ae802b160900ce07784cd09a23cbc865812d0066057408740339e5e00cc87781a923d504b6062817b2011043e0a18109a27a131c8ad84cf22a20edc02290cb028212b403f85290096265498f912101464a2c0f3916080ff312c0bb807e8207484c82c40e3a3e6148a06bc0d71e5e087410a822521de05ac90a8485046e09c4129916105b21e1c884914f22a2065caf794412905033e06980c522ba4554a9c9008802f040c89e813f25e604248a580170f1a1e7c462922101a23efc10e9120816b12b401e40ab83ee0f3c070803a81330f54a28406383d6043a00ed6bf0131004e096801d01562c3c30c83ed016a2c3455280eb1572018c55280eb1572081419c8a770fd649ac0e8948f11422c24583829b10aa18b492c8013027a1684a7f40b5816a2c42055c01d161e2ba437c8adb025a18648f180ab26a6168444987ff2bba0dc406740b5803a0fb429080b4815718640559352816b04b41f6866102a202d400e80e3166a1bb457a872915b604b40de863b0c320fb4330919705e6054cb6a83710716577436588010e2a21aca6840e3816a2b6c31d812d0c32053c071935311261ffc42a85db0cca0dc42d08b0d0e521bb40de871d03265b52071c14f016a096c57940cf961a246458340b5803a2b6c09686f9016a1ae40678447284a4d7c58740cf825a2b6c00e80b5019e149c241919f09c62be2067c12d003a4cbc9b98a770c32033c59581d11559033e10c8b08816b2bd435a821926522bbc05a8892803b03344fd8b0d025a0fb433080cf298e038c00e9198819f2b6c1ef863b025a033c1f988a1150a2c42067c72d019e2b6c0aa8aed08f62c920aac88106c62bdc70c886082a312048cb414f87da1984240812d232d038e24089bb01c504b62278ada819f0b2458c40b395f22c3403686dd0c9a0fc42d084e705990266241852f01321542050c29b0025023613882012dfd0216294812e80ef064403b839e80fb0fc41eb963480bf01f402f80851b1e3374b17915d010a147402f808501423644096808d1b1d028604c8b3f1b150266b5f8483005502160438ae880fb03c4574405fa6fa001c574402f810a00bc588852724d900be01782a5010900be27f80a100fa1b6401786b9010a1cac26f8b0b01321c0437e82ed0b4e2c2437b81a7019e2a2c02f8aa481332c3c585887b0eba0262050c0852c6e13fc059408580fa30e4017407d89fe2c32017c4ff09be2bcc0178af70a4e114c57880cd15ea4dcc6368aee805f13fc579807d15ea1ad405086d90a0213f426f808b005e2bc431392ed15b21914920889f113a20f43ae86fd0b4219ec23b9329159100be35a8639057a02140068aed0b42164c0178a8680fb028427f8af30a0213f426f87c3068e022ca6386cf0a9a2bb41af82bd00fa2bc2059c33b13660d6a050c4ff15e6) (ReplayFast.packedGroup 6 0x227c41e80eb0d6a0d7c176800d0dfe137c047803b024e13ba01ecab9006629dc1a686e30c8e490444e802d00f2070c545875d11422154131827f09de185c71385a10b26013a004c04704fe1b8c55c803314ee0d343239241113a1d7401684ad00f2070c545834302764e8c9a98009009a5d0c01e404fa6fe013664f80eb1641011e016807909de15a409d403595722a2c454804d01fd00ce0168079157200cc02393e9151500ce3e7802d9572039c01680330dda47dc53b8b0b095a185c0db8a8b0cce2a92019c04f161900b6019864d005a4a6406584ad006900ce326802d01ce12b455c929901660cb41988359151601f4058402d8dda005e07392f51572005c53b81b511f617a45454017802e2be402d865104fe17ecb7c85d30baa170431385b5032a00cc137836b05a601c4092916d09aa05ec1114017a5ea00b40288b2515724dfc97a80171121014697a8aaf04fe2ae436582e10b965ad453b871712ee2cb41768103093500b697a8ab900a200b444e91bb0eba4dfc64f82e10b9629dc0da897727d62a2a016d32724662a7c0168a7680a31b4402d8a8a805f00bc042404f9872017a026c0611572039407d80e2808f070c44e83310d164a5c8df4041a1f22cda00ec28f00390086083805e803b14ec37a852f0ea25394008922b25522bf400e812f004215341d68a7700822c9c0e08adf18d605b488d40418a7600445544021825e154c01080ab0175008604f91ef03020084afc40358a1601dc8cf40338ca2189c10085b5035a023200bcaaf051a2bdc24780d50d7e1f2401980172d3615645968b250b7e0f1c36581a50e2e0bb43a98977151500ce06a86ef165a2abc146969a805b09fc05e829d0b82245a00dc01f233e006c29d86f12776001c66591a30a661bc49dd81370082047425690db005a250400180d10682019c3cf90770f1a3714a8690b8805b1bc438e8715234a15b48d483c50792460c038803501820384019928a803742640958129018a1bc430a93bb000e467c86d8141005a332c8d181770a6605ec26790b922e2013c80d918f01260edc0e4801b000608dc12380a304fe44648d2848103d2045c1588058805b436c8cf8141018a1bc437c9099095a04243d1882909f2011c1e283b7077a465c8d2918f2306101402b84cf009a569c1b28051024216fc01640c5a132031430a8190818b467c29d81291996468c86d81770a6605ec2678141217245c4027901b231e024c1db817521b607240018941234a03e400d8237048e24d488c83cf03d2082c02cc0c500364a2c11b824703c2016207cd0db02e6072400d8003046e091c141894101f219bc88c839d039d04269dd8007031d01e603c8382820f01e4088410380f22442005c079001503fe03c896481fb01e45e040f580f22e7a077c0791ac1039e03c8b0e81cb01e455640e380f22bd206fc0791661035e03c8df081ab01e459c40d380f231f2067c0791bd9033603c8bba819701e428f40b580f2148201fc03f054502ae0a38184814f039c0ab810c813307c4a29409199fe03ec02f408f8b4216ac2c98c9e80f7001403d40898a7601fe28e8079ac6e001c03c807f0646273a03fc32300fe0224682407f80fe0226b1b80070199021e0038b1080ff27ec10f805e80f3021c0ad40139596004c58540638dae4a02030c3311571012e0f281d7223901160038a8a808703f40898914807f35e487382a9227500f607f8ad6807700ac2ab403986960a343728428806f13fc09740318dda0952014c0450086444a00bc7250679002e05b851c800b153401540018002018486540018002002c98f80048017001429d800b211600a482c80e50262005c865805d0071005e225800122b600a482c96c7093e457420180e31069001600b8005095a457c0148211016e00f200bc0050002456c005908b00524164072803105d60014018800122b6002c845802920b203948ae819b002e5092019c1e5000500c6000915b00520f0402e9154800b03bc000c00b211600a482c80e502623cb479480010a76432c01d8005006255840c6879f0f421e343c288672a6a042c256848f0d8e0a2417794db227a1f14ad482ab03c24582018c0010052084400bc0b722bd001600090cb007614ec005908b0052416409880310082005c02e9155000a3da43d18078802f0004865803b0a76002c845802920b204c401880411d0e00140259154800b0004865803b0a76002c845802920b204c41da83c3077645448b0914f06ca00140c6879f0f1a219ca9a84ad00c50016014823b2af60842000c00500024554005908b0052416407281312196034c01b8038800b00048aa800b211600a482c801701120ec41e883cb07b2457403f8867095a142c01f8001219600cc8b09151229e4554005908b0052416409880310082023c884819921de07840028344811f00c402081db12a901fe8aa802920b21e343cf803f219600cc491403f81a6432a00bc029002e00de1088033811e003c00340178002455486580d322ba023c28e8515029a005a000d0cb07aa00dc0198061215a002c8458f2f22ba00047df80910052416409880ab095a47a42859223014e0fb429194e3091500ce856802920b23cbc0198230806f00dc256800b211600a482c80e50262048c3c6879f219600fc6888fbe807f57ac8ae4037805201748af90cb006e)) (q (ReplayFast.packedGroup 6 0x2c1403f801b0025005e0078ab9002e040458840179572039c2988016803b003c0064017803a007c00b805f01f6003c03295cf19421bcc32996e911220c1c006401f802e0a4402f401d802e017c07d801d26e2017c00b9425003e31b4650401f801e008200bc0d7001e01a46b696bf1b6600cc622805e80130d0c19c8001800e01140068001065a5afc0048b1101ce1b043e786e880130034b5f832d002e29dc32e8ab90012000c00f8079132606ec011889111161f243e985d9004a2abc5428aaa804b1b0414590d9166e03ec36f82f105d2010c156402380064ea403c4017957208dc0da88692546225c452801700062ae411b81b510d24a8c45280412e220bf2001c0030019005e49780d529e20392000c001000e011455c833101cd000e37880170005007eba9800280335784001400fa6fa0ce4003835b0672003a00ac529006d000e02f8015000637ac651809101862c2a00ac015019e00649be8cff06662c2a00cc007161500565858015019e4f9444585d9000e0064651926b1751006600a93ad194600e4067401582924df468a80cf16660ccc00a830506861afc660808126d62f1a00ad37d09e5004e1ad800f802a007403f801905360284a7e827f002a01a400e801300ea003c01a86af24b5003e00c94fd0536004c03a80a1004a0054a72801d0362031ca4b837d06d206240078a8b003e081492c8099007e0294665401f81ba23f4a36887c8027005413f80690025006600a96bf001900561368015005e01fc53b801522e206d48b894fd014210e40129119048e406c06c89eb017d00561ac800d0e5653f400a8aa504da4f9c21c869b0d4606ac9eb401580fe00ac0a68005016e02d40fb80bb01b202e49be840e801f4df49f1400b842220dc4e289a280074bd447c8003001e120c00583050029003e97a88f90006003c37693bb002b001c57f400f91f2009c00e801f06b20c3418586ed23ee4aa40f782632776000c47c874f0cb218d42fb93cf25ea09f4045857d000e01b40078943017e258400c400f802a003c0778d5b1ab21af499a401581ea2e64a819335172d003e6478daf08a2156c0e08ef1221a3fe485f9115222e09140a09119015201ec7d94003801e000c027804911f21bb48fb93cf255207bc00a80230382445c88684e909c212cc1a49085242605dc0bd9045214e42fc7fc81610079008e00180150722003c37691f7255207bc024874f0cb24eec5e880290002007c011822c80531d3c32c80d3066a2a7a011d3cf0dda1d3c32c8003002a0e4400788f927762f440118027808e0d6a011c0d302f2007c00083270662315200ac00f0dda47dc95481ef0052000c027804911f24f3c013801522ca444c0e08247202a05e44a1817b21623f2c86984bd2121005600786ed23ee4aa40f780290006013c02488f90e9e196430393cf2bea0ebc8ed946f00d608b448c871d002a1a6c01185a300aa31dc1a48cd4804f114401385a10b4600c464f81c1020900a60078003009e012447c86ed0e9e19648fb92f5255207bc01484e122de445c0e0824718f240641c883af231900a600786ed23ee4aa40f7800300921d3c32c92f5005a00a41c88d50805b003c37691f7255207bc027804911f21d3c32c8607279e4bd4afa83af28de01ac116871d0d363224011805506923392014d1130382328a007c8f900161bb48fb830b0e261d3c32c8003003a4aa40e783ad00a1002e1ac801f06b9000e47c800325524bd42418de28007002c02488f90dda47dc9548729001e00a4001835d0e1e00b40d5823d009900b638781ab03de025a014c6ed009e1d3c32c801d128200ea007c0310e3a1bb438a800b2552283c02780490e9e47dc9e792f5061a0c2c0f78029005a000c116804b001e01cc06d8055047a445c88a853d217d003e4a186ed0e2a003c1d8800702f6173c16f809d01d900b6007869b0c0e4aa400f802319fa022c02b8ccb005a4af402e4057803e000434d86070046196402b8019057e09740164057810601ec02a83db0626232c04d400b809e23e49e792a92bea002c665404f803a06c2024c6ed23ee00745d188f90092120c37691f72552013c02b80270b42168c01880cd188a2e2202bc0fd188a2e2a013c451015e009c43f404f8dda47dc3a7865916f50136847916480931bb48fb92f5175100d61b78934803f09fc026801f00920ce46f586d901e209b41a1803514ed012600f80f1065a18e407386172b9a2c3200fc04d009e18e41a98263065a012430b8057000e011436094eb0dae007c40e40578c2e098c1968735026a222c2d085d900c625da024c3430091014603f80c88093001c02280e505120cb419c826d00922ae2027c04d0672013c1968ca3007300e467f404f81e2037a026c04d0686021a00fc01f038d0136b5f8047867203c4006403d8126029a01dc089199500ce15a800d95f20026004802d162100260738aa500122ae436888fb1515002655c803314ee00345558525051a002401e834d0dc6191c920889d005a01e40e18a8b06861d7444f87d3114221540ff84ad0e4a000c1af82ed06060b9c172811f01d2075c0e081bf165203dc277861704ca011c0c3844b0076580c9bf93610099011e46b88db0b42164c59086bd0d0e16b4248809523710036004803d157200cc53b834d0dc6191c920889d005a01e40e18a8b0686) (q (ReplayFast.packedGroup 2 0x2140bf84fd00120d5c4958052801b312c000c00d0016030c000853b0022003c01584fd016a0014a5d80ad036601ca007c0050aa6002a002c00b000a05d4005806f025e0014ab180090421002e03f800f01e2002a006c00904b1000e007800d0026000c22c400d80262c4400780190019004e00e8017002a) (ReplayFast.packedGroup 0 0x1800b00de002c29d82b5001a002c00294bb000e0004a24811501e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30637 : (runProg 6 (evenMask 217) (s30637,get4 s30637 0) p30637).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h45 h46 h47 h64 h78 h79 h80 h86 h91 h95 h96 h106 h109 h128
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30637 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3677,Z6990,(R u1 Z4 1)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z4608,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1959,Z5371,Z1959,Z1959⟩,⟨(R u117 Z2742 117),Z5846,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z169 68),Z3862,(R (R Z7198 u46 46) u80 80),(R u68 Z169 68)⟩,⟨(R u86 Z1224 86),(R (R Z4784 u78 78) u91 91),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2077,(R (R Z5464 u91 91) u106 106),Z2077,Z2077⟩,⟨(R u57 Z2916 57),Z6210,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z436,Z4230,(R (R Z7577 u64 64) u128 128),Z436⟩,⟨(R u96 Z1431 96),(R Z4873 u78 78),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2275,(R (R Z5563 u45 45) u109 109),Z2275,Z2275⟩,⟨(R Z3075 u64 64),(R (R Z6492 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R (R u79 Z754 79) u80 80) u95 95),Z4393,(R Z7808 u46 46),(R (R (R u79 Z754 79) u80 80) u95 95)⟩,⟨Z1750,Z5265,Z1750,Z1750⟩,⟨Z2609,(R (R (R Z5753 u45 45) u106 106) u109 109),Z2609,Z2609⟩,⟨Z3388,(R Z6727 u46 46),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3721,(R Z7038 u80 80),(R u65 Z28 65)⟩,⟨(R u86 Z1116 86),(R (R Z4641 u45 45) u109 109),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R Z1998 u47 47),Z5389,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2780 117),Z5867,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3884,(R (R Z7303 u46 46) u80 80),(R u65 Z218 65)⟩,⟨Z1291,(R (R (R Z4803 u78 78) u91 91) u106 106),Z1291,Z1291⟩,⟨(R Z2157 u46 46),(R (R (R Z5483 u45 45) u91 91) u109 109),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2937 121),(R (R Z6290 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4273 u106 106),(R (R Z7651 u64 64) u128 128),(R Z514 u15 15)⟩,⟨Z1481,(R Z4891 u78 78),Z1481,Z1481⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R Z5663 u106 106),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6550,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z851 65),Z4488,(R (R (R Z7847 u47 47) u64 64) u128 128),(R u65 Z851 65)⟩,⟨Z1803,Z5284,Z1803,Z1803⟩,⟨Z2666,(R Z5783 u106 106),Z2666,Z2666⟩,⟨Z3470,(R (R Z6778 u64 64) u128 128),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3782,(R (R Z7094 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1137,Z4679,Z1137,Z1137⟩,⟨Z2025,Z5407,Z2025,Z2025⟩,⟨(R u53 Z2818 53),(R Z6014 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z334,(R Z4016 u78 78),(R Z7428 u80 80),Z334⟩,⟨Z1329,(R Z4823 u78 78),Z1329,Z1329⟩,⟨Z2219,(R Z5505 u91 91),Z2219,Z2219⟩,⟨(R u57 Z2953 57),Z6362,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4303,(R (R Z7711 u64 64) u128 128),(R u4 Z564 4)⟩,⟨(R u86 Z1535 86),(R (R Z5200 u45 45) u109 109),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z5700,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3209,Z6630,Z3209,Z3209⟩⟩,⟨⟨Z935,Z4530,Z935,Z935⟩,⟨(R u4 Z1836 4),Z5305,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2697,Z5808,Z2697,Z2697⟩,⟨Z3548,(R (R Z6852 u46 46) u95 95),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3826,Z7147,(R u4 Z152 4)⟩,⟨(R Z1181 u95 95),Z4713,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2057,(R Z5428 u91 91),Z2057,Z2057⟩,⟨Z2859,Z6126,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z379 68),(R Z4044 u78 78),Z7495,(R u68 Z379 68)⟩,⟨Z1355,(R Z4856 u78 78),Z1355,Z1355⟩,⟨Z2243,(R Z5545 u106 106),Z2243,Z2243⟩,⟨(R u57 Z3010 57),Z6426,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z653,(R Z4350 u91 91),(R (R Z7768 u64 64) u128 128),Z653⟩,⟨(R u1 Z1663 1),Z5226,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5723,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3337,(R Z6679 u47 47),Z3337,Z3337⟩⟩,⟨⟨(R u4 Z986 4),(R Z4574 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1887 53),(R Z5330 u106 106),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2718,(R (R Z5827 u45 45) u109 109),Z2718,Z2718⟩,⟨Z3591,(R (R Z6916 u64 64) u128 128),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3692,(R (R Z7000 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u117 Z1062 117),Z4620,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1965,(R Z5376 u106 106),Z1965,Z1965⟩,⟨(R u117 Z2747 117),Z5852,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3868,(R Z7253 u46 46),(R u68 Z173 68)⟩,⟨(R u57 Z1239 57),(R Z4790 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2081,(R (R Z5469 u91 91) u106 106),Z2081,Z2081⟩,⟨(R u57 Z2921 57),Z6226,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z459,Z4242,(R (R Z7596 u64 64) u128 128),Z459⟩,⟨Z1436,(R (R (R Z4878 u45 45) u78 78) u109 109),Z1436,Z1436⟩,⟨Z2287,Z5568,Z2287,Z2287⟩,⟨Z3087,Z6510,Z3087,Z3087⟩⟩,⟨⟨Z773,Z4405,Z7821,Z773⟩,⟨(R Z1763 u106 106),(R Z5271 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2623,(R (R (R Z5763 u45 45) u106 106) u109 109),Z2623,Z2623⟩,⟨Z3418,Z6734,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3727,Z7058,(R u65 Z32 65)⟩,⟨(R u86 Z1121 86),(R (R Z4645 u45 45) u109 109),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2004,(R (R Z5393 u45 45) u109 109),Z2004,Z2004⟩,⟨(R u117 Z2784 117),Z5954,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z254 u22 22),(R Z3982 u78 78),(R (R Z7342 u64 64) u128 128),(R Z254 u22 22)⟩,⟨Z1305,(R (R Z4809 u78 78) u91 91),Z1305,Z1305⟩,⟨(R Z2161 u46 46),(R (R (R Z5487 u45 45) u91 91) u109 109),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2941 121),(R Z6310 u80 80),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u79 Z526 79),(R (R Z4281 u45 45) u109 109),(R Z7663 u46 46),(R u79 Z526 79)⟩,⟨Z1498,(R Z4895 u78 78),Z1498,Z1498⟩,⟨(R u79 Z2434 79),(R Z5670 u106 106),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z6565 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z879,Z4501,Z879,Z879⟩,⟨Z1814,(R (R Z5288 u45 45) u109 109),Z1814,Z1814⟩,⟨Z2672,(R Z5788 u106 106),Z2672,Z2672⟩,⟨Z3489,(R Z6787 u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3787,(R (R Z7117 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1151,Z4685,Z1151,Z1151⟩,⟨Z2029,Z5411,Z2029,Z2029⟩,⟨(R u53 Z2822 53),(R (R Z6026 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4021 u78 78),(R (R Z7449 u46 46) u80 80),(R u4 Z341 4)⟩,⟨Z1335,(R (R Z4839 u78 78) u106 106),Z1335,Z1335⟩,⟨Z2224,Z5525,Z2224,Z2224⟩,⟨(R u121 Z2973 121),Z6382,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4311,(R (R Z7738 u47 47) u95 95),(R u68 Z586 68)⟩,⟨Z1564,Z5206,Z1564,Z1564⟩,⟨Z2482,(R Z5708 u106 106),Z2482,Z2482⟩,⟨(R (R Z3235 u47 47) u64 64),Z6646,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R Z964 u91 91),Z4545,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1851 68),Z5310,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2701,Z5814,Z2701,Z2701⟩,⟨Z3566,(R Z6865 u46 46),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3830,Z7156,(R u4 Z156 4)⟩,⟨(R Z1207 u32 32),Z4721,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2061,(R (R (R Z5446 u45 45) u91 91) u109 109),Z2061,Z2061⟩,⟨(R Z2883 u64 64),Z6146,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4194 u91 91),(R Z7519 u47 47),(R u1 Z398 1)⟩,⟨Z1365,(R (R (R (R Z4860 u45 45) u78 78) u106 106) u109 109),Z1365,Z1365⟩,⟨Z2249,(R Z5549 u106 106),Z2249,Z2249⟩,⟨(R u57 Z3014 57),(R Z6440 u47 47),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z658,(R Z4358 u91 91),(R (R (R Z7786 u64 64) u95 95) u128 128),Z658⟩,⟨(R u65 Z1694 65),Z5232,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2560,(R (R Z5727 u45 45) u109 109),Z2560,Z2560⟩,⟨Z3352,(R (R Z6688 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u68 Z999 68),(R Z4581 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1909 117),Z5338,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2725 53),(R (R Z5831 u45 45) u109 109),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3609,(R (R Z6942 u46 46) u80 80),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3707,Z7014,(R u1 Z18 1)⟩,⟨(R u86 Z1103 86),(R (R Z4630 u45 45) u109 109),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1972,(R Z5381 u106 106),Z1972,Z1972⟩,⟨(R u117 Z2752 117),Z5858,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3876,(R (R Z7277 u64 64) u128 128),(R u1 Z180 1)⟩,⟨(R u57 Z1253 57),(R Z4794 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2097 57),(R Z5474 u91 91),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2929 57),(R Z6234 u80 80),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z466,Z4252,Z7610,Z466⟩,⟨Z1447,(R (R (R Z4882 u45 45) u78 78) u109 109),Z1447,Z1447⟩,⟨(R Z2292 u106 106),Z5579,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3094,Z6526,Z3094,Z3094⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z4413,(R (R (R Z7831 u47 47) u64 64) u128 128),(R (R Z782 u15 15) u32 32)⟩,⟨Z1782,(R Z5275 u106 106),Z1782,Z1782⟩,⟨Z2649,(R (R (R Z5767 u45 45) u106 106) u109 109),Z2649,Z2649⟩,⟨Z3425,Z6740,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3759,(R Z7072 u80 80),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1126 86),Z4652,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2010,Z5397,Z2010,Z2010⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z5970 u80 80),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨Z281,(R Z4001 u78 78),(R (R Z7382 u64 64) u128 128),Z281⟩,⟨Z1313,(R Z4814 u78 78),Z1313,Z1313⟩,⟨Z2193,(R Z5492 u91 91),Z2193,Z2193⟩,⟨(R u121 Z2945 121),(R (R Z6334 u46 46) u80 80),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4289,(R (R Z7677 u64 64) u128 128),(R u4 Z548 4)⟩,⟨Z1507,(R Z4899 u78 78),Z1507,Z1507⟩,⟨Z2444,(R (R Z5683 u45 45) u109 109),Z2444,Z2444⟩,⟨(R Z3180 u64 64),(R Z6578 u95 95),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u86 Z895 86),Z4510,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1818,Z5292,Z1818,Z1818⟩,⟨Z2681,(R (R Z5792 u45 45) u109 109),Z2681,Z2681⟩,⟨Z3501,(R Z6814 u46 46),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3795,(R (R Z7127 u64 64) u128 128),(R u4 Z144 4)⟩,⟨Z1158,Z4692,Z1158,Z1158⟩,⟨Z2038,Z5417,Z2038,Z2038⟩,⟨(R u117 Z2836 117),Z6082,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4030 u78 78),(R (R (R Z7467 u64 64) u80 80) u128 128),(R u4 Z351 4)⟩,⟨Z1339,(R Z4845 u78 78),Z1339,Z1339⟩,⟨Z2234,(R (R Z5534 u45 45) u109 109),Z2234,Z2234⟩,⟨(R u121 Z2979 121),(R (R Z6398 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z599,(R Z4327 u91 91),(R (R Z7753 u64 64) u128 128),Z599⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z5213 u91 91),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z5713 u106 106),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨(R (R Z3260 u95 95) u128 128),(R Z6658 u46 46),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨(R Z969 u91 91),(R Z4555 u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1859 68),(R Z5316 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2707,(R (R Z5818 u45 45) u109 109),Z2707,Z2707⟩,⟨Z3574,(R (R Z6877 u64 64) u128 128),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3837,Z7165,(R u68 Z161 68)⟩,⟨(R u86 Z1212 86),Z4730,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2066,(R Z5455 u91 91),Z2066,Z2066⟩,⟨Z2904,(R Z6158 u47 47),Z2904,Z2904⟩⟩,⟨⟨(R u65 Z418 65),Z4210,(R (R (R Z7538 u64 64) u95 95) u128 128),(R u65 Z418 65)⟩,⟨Z1398,(R (R Z4864 u78 78) u106 106),Z1398,Z1398⟩,⟨Z2259,Z5555,Z2259,Z2259⟩,⟨(R u121 Z3028 121),(R (R Z6447 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z666,(R Z4366 u91 91),(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),Z666⟩,⟨Z1712,(R (R Z5250 u45 45) u109 109),Z1712,Z1712⟩,⟨Z2583,(R (R Z5731 u45 45) u109 109),Z2583,Z2583⟩,⟨Z3359,(R (R (R Z6700 u46 46) u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R u68 Z1008 68),(R Z4588 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1937,(R (R Z5355 u45 45) u109 109),Z1937,Z1937⟩,⟨(R u53 Z2732 53),(R (R Z5835 u45 45) u109 109),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3633,Z6964,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3713,(R (R Z7030 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u86 Z1110 86),(R (R Z4637 u45 45) u109 109),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1976,Z5385,Z1976,Z1976⟩,⟨(R u53 Z2756 53),Z5862,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3880,(R (R (R Z7289 u46 46) u64 64) u128 128),(R u65 Z206 65)⟩,⟨(R u121 Z1279 121),(R Z4798 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2138,(R Z5479 u91 91),Z2138,Z2138⟩,⟨(R u121 Z2933 121),Z6270,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4258,(R (R (R Z7629 u46 46) u64 64) u128 128),(R (R Z491 u78 78) u106 106)⟩,⟨Z1471,(R Z4887 u78 78),Z1471,Z1471⟩,⟨(R (R Z2395 u106 106) u109 109),Z5586,(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨(R Z3101 u128 128),(R Z6534 u95 95),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4474 u106 106),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u65 Z840 65)⟩,⟨Z1793,Z5280,Z1793,Z1793⟩,⟨Z2661,(R Z5777 u106 106),Z2661,Z2661⟩,⟨Z3441,(R (R Z6763 u64 64) u128 128),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3775,(R (R (R Z7081 u64 64) u80 80) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1130,Z4670,Z1130,Z1130⟩,⟨Z2014,Z5403,Z2014,Z2014⟩,⟨(R u53 Z2808 53),Z5990,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u79 Z316 79),(R (R Z4010 u78 78) u106 106),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u79 Z316 79)⟩,⟨Z1325,(R (R (R Z4818 u45 45) u78 78) u109 109),Z1325,Z1325⟩,⟨Z2213,(R Z5499 u91 91),Z2213,Z2213⟩,⟨(R u57 Z2949 57),(R (R (R Z6346 u64 64) u80 80) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4297,(R (R Z7687 u64 64) u128 128),(R u4 Z557 4)⟩,⟨(R u96 (R u86 Z1528 86) 96),(R Z4903 u78 78),(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨(R Z2448 u109 109),Z5687,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨(R (R Z3184 u46 46) u64 64),(R (R (R Z6598 u64 64) u95 95) u128 128),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨Z914,(R (R Z4521 u45 45) u109 109),Z914,Z914⟩,⟨(R u4 Z1828 4),Z5297,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2690,Z5797,Z2690,Z2690⟩,⟨Z3539,(R (R Z6828 u64 64) u128 128),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3801,(R (R Z7136 u64 64) u128 128),(R u4 Z148 4)⟩,⟨(R Z1177 u95 95),Z4702,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2050,(R Z5422 u91 91),Z2050,Z2050⟩,⟨(R u117 Z2846 117),Z6106,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4038 u78 78),(R (R (R Z7482 u64 64) u80 80) u128 128),(R u68 Z366 68)⟩,⟨Z1346,(R (R Z4849 u78 78) u106 106),Z1346,Z1346⟩,⟨Z2239,Z5540,Z2239,Z2239⟩,⟨(R u57 Z3000 57),(R Z6414 u95 95),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R Z621 u15 15) u45 45),(R Z4335 u91 91),(R Z7760 u47 47),(R (R Z621 u15 15) u45 45)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R Z5219 u91 91),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5719,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3319,(R (R Z6670 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R u4 Z978 4),(R Z4567 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1864 68),(R Z5323 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2714,(R (R Z5822 u45 45) u109 109),Z2714,Z2714⟩,⟨Z3582,(R (R Z6883 u64 64) u128 128),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3858,(R Z7170 u47 47),(R u68 Z165 68)⟩,⟨(R u96 (R u86 Z1219 86) 96),(R Z4777 u78 78),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨Z2071,(R Z5460 u91 91),Z2071,Z2071⟩,⟨(R Z2909 u128 128),(R Z6174 u80 80),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4220,(R (R Z7560 u64 64) u128 128),(R u65 Z427 65)⟩,⟨Z1410,(R (R (R Z4868 u45 45) u78 78) u109 109),Z1410,Z1410⟩,⟨Z2267,(R (R Z5559 u45 45) u109 109),Z2267,Z2267⟩,⟨Z3052,(R Z6478 u46 46),Z3052,Z3052⟩⟩,⟨⟨(R u79 Z746 79),Z4378,Z7801,(R u79 Z746 79)⟩,⟨Z1735,Z5259,Z1735,Z1735⟩,⟨Z2602,Z5745,Z2602,Z2602⟩,⟨Z3382,(R (R Z6710 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R u68 Z1015 68),Z4596,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1949 u46 46),Z5362,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2738 117),Z5839,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3644,(R (R Z6970 u64 64) u128 128),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3683,(R (R Z6991 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z4609,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1961,(R Z5373 u106 106),Z1961,Z1961⟩,⟨(R u117 Z2743 117),Z5848,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z170 68),Z3863,(R (R (R Z7201 u64 64) u80 80) u128 128),(R u68 Z170 68)⟩,⟨(R u96 Z1226 96),(R Z4785 u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2078,(R (R (R (R Z5465 u45 45) u91 91) u106 106) u109 109),Z2078,Z2078⟩,⟨(R u57 Z2917 57),Z6214,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z440,Z4234,(R Z7585 u47 47),Z440⟩,⟨(R u96 Z1432 96),(R Z4875 u78 78),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2276,(R (R Z5564 u45 45) u109 109),Z2276,Z2276⟩,⟨Z3076,Z6494,Z3076,Z3076⟩⟩,⟨⟨(R (R (R u79 Z755 79) u80 80) u95 95),Z4397,(R (R (R Z7814 u46 46) u64 64) u128 128),(R (R (R u79 Z755 79) u80 80) u95 95)⟩,⟨(R Z1760 u106 106),Z5267,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2610,(R Z5760 u106 106),Z2610,Z2610⟩,⟨Z3412,(R (R Z6730 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3722,Z7042,(R u65 Z29 65)⟩,⟨(R u86 Z1117 86),(R (R Z4642 u45 45) u109 109),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z2000,(R (R Z5390 u45 45) u109 109),Z2000,Z2000⟩,⟨(R u117 Z2781 117),Z5868,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3885,(R (R (R Z7306 u64 64) u80 80) u128 128),(R u65 Z219 65)⟩,⟨Z1299,(R (R Z4804 u78 78) u91 91),Z1299,Z1299⟩,⟨(R Z2158 u46 46),(R (R (R Z5484 u45 45) u91 91) u109 109),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2938 121),(R Z6294 u80 80),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4274 u106 106),(R (R Z7656 u46 46) u95 95),(R Z515 u15 15)⟩,⟨(R Z1495 u95 95),(R Z4892 u78 78),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R (R Z5664 u45 45) u106 106) u109 109),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6554 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z859,Z4490,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z859⟩,⟨Z1805,(R (R Z5285 u45 45) u109 109),Z1805,Z1805⟩,⟨Z2667,(R Z5784 u106 106),Z2667,Z2667⟩,⟨Z3471,(R Z6781 u80 80),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3783,(R Z7103 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1141,Z4680,Z1141,Z1141⟩,⟨Z2026,Z5408,Z2026,Z2026⟩,⟨(R u53 Z2819 53),(R Z6016 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4017 u45 45) u78 78) u109 109),(R (R Z7430 u46 46) u80 80),(R u4 Z335 4)⟩,⟨Z1330,(R Z4824 u78 78),Z1330,Z1330⟩,⟨Z2220,(R Z5507 u91 91),Z2220,Z2220⟩,⟨(R u57 Z2954 57),Z6370,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4305,(R (R (R Z7729 u46 46) u64 64) u128 128),(R u68 Z574 68)⟩,⟨(R u96 (R u86 Z1537 86) 96),Z5201,(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z5704,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨(R (R Z3232 u47 47) u64 64),Z6634,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z938,Z4534,Z938,Z938⟩,⟨(R u4 Z1837 4),Z5306,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2698,Z5809,Z2698,Z2698⟩,⟨Z3550,(R (R (R Z6855 u64 64) u95 95) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3827,(R Z7148 u46 46),(R u4 Z153 4)⟩,⟨Z1182,Z4714,Z1182,Z1182⟩,⟨Z2058,(R Z5429 u91 91),Z2058,Z2058⟩,⟨Z2878,Z6130,Z2878,Z2878⟩⟩,⟨⟨Z387,(R Z4046 u78 78),Z7506,Z387⟩,⟨Z1358,(R Z4857 u78 78),Z1358,Z1358⟩,⟨Z2245,(R Z5546 u106 106),Z2245,Z2245⟩,⟨(R u57 Z3011 57),Z6430,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z654,(R Z4353 u91 91),(R (R Z7778 u46 46) u95 95),Z654⟩,⟨(R u1 Z1668 1),(R (R Z5227 u45 45) u109 109),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5724,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3339,Z6682,Z3339,Z3339⟩⟩,⟨⟨(R u4 Z987 4),(R Z4576 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1900 117),(R (R Z5332 u45 45) u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2721 53),(R (R Z5828 u45 45) u109 109),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3593,(R (R Z6931 u64 64) u128 128),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3694,(R (R Z7005 u46 46) u95 95),(R u1 Z15 1)⟩,⟨(R u117 Z1064 117),(R (R Z4624 u45 45) u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1966,(R Z5378 u106 106),Z1966,Z1966⟩,⟨(R u117 Z2748 117),Z5854,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3873,(R (R Z7256 u64 64) u128 128),(R u68 Z174 68)⟩,⟨(R u57 Z1242 57),(R (R (R Z4791 u45 45) u78 78) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2082,(R (R Z5471 u91 91) u106 106),Z2082,Z2082⟩,⟨(R u57 Z2922 57),(R (R Z6229 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z461,Z4245,(R (R Z7601 u46 46) u95 95),Z461⟩,⟨(R u96 Z1438 96),(R (R (R Z4879 u45 45) u78 78) u109 109),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2289 u106 106),Z5570,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3088,Z6514,Z3088,Z3088⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4406,(R (R Z7822 u64 64) u128 128),(R (R Z779 u15 15) u32 32)⟩,⟨(R Z1764 u106 106),(R Z5272 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2634,(R (R (R Z5764 u45 45) u106 106) u109 109),Z2634,Z2634⟩,⟨Z3420,Z6737,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3729,(R Z7064 u46 46),(R u65 Z33 65)⟩,⟨(R u86 Z1123 86),(R (R Z4646 u45 45) u109 109),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2005,(R (R Z5394 u45 45) u109 109),Z2005,Z2005⟩,⟨(R u117 Z2785 117),Z5958,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u86 Z264 86),(R Z3985 u78 78),(R Z7358 u46 46),(R u86 Z264 86)⟩,⟨Z1310,(R (R Z4810 u78 78) u91 91),Z1310,Z1310⟩,⟨(R Z2162 u46 46),(R Z5488 u91 91),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2942 121),(R Z6322 u80 80),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4282 u45 45) u109 109),(R (R Z7666 u64 64) u128 128),(R u79 Z532 79)⟩,⟨(R Z1499 u95 95),(R Z4896 u78 78),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2435,(R Z5671 u106 106),Z2435,Z2435⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z6566 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z885 u22 22),Z4502,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1815,(R (R Z5289 u45 45) u109 109),Z1815,Z1815⟩,⟨Z2677,(R (R Z5789 u45 45) u109 109),Z2677,Z2677⟩,⟨Z3493,(R (R Z6789 u46 46) u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3789,Z7118,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1153,Z4686,Z1153,Z1153⟩,⟨Z2030,Z5412,Z2030,Z2030⟩,⟨(R u117 Z2833 117),Z6030,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4025 u78 78),(R (R (R Z7452 u64 64) u80 80) u128 128),(R u4 Z345 4)⟩,⟨Z1336,(R (R (R Z4841 u45 45) u78 78) u109 109),Z1336,Z1336⟩,⟨Z2225,Z5530,Z2225,Z2225⟩,⟨(R u121 Z2974 121),(R Z6386 u46 46),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4313 u91 91),(R (R (R Z7740 u64 64) u95 95) u128 128),(R u68 Z587 68)⟩,⟨Z1566,Z5207,Z1566,Z1566⟩,⟨Z2485,(R (R (R Z5709 u45 45) u106 106) u109 109),Z2485,Z2485⟩,⟨(R Z3237 u47 47),(R (R Z6650 u64 64) u128 128),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z966,Z4546,Z966,Z966⟩,⟨(R u68 Z1853 68),Z5311,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2703,Z5815,Z2703,Z2703⟩,⟨Z3568,(R (R Z6868 u64 64) u128 128),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3831,(R (R Z7157 u64 64) u128 128),(R u4 Z158 4)⟩,⟨(R (R Z1208 u22 22) u32 32),Z4722,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2062,(R Z5452 u91 91),Z2062,Z2062⟩,⟨Z2891,Z6150,Z2891,Z2891⟩⟩,⟨⟨(R u1 Z402 1),(R Z4196 u91 91),(R (R Z7521 u64 64) u128 128),(R u1 Z402 1)⟩,⟨Z1367,(R (R Z4861 u78 78) u106 106),Z1367,Z1367⟩,⟨Z2254,(R Z5550 u106 106),Z2254,Z2254⟩,⟨(R u57 Z3015 57),Z6442,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z660,(R Z4361 u91 91),(R (R Z7787 u46 46) u95 95),Z660⟩,⟨(R u65 Z1698 65),Z5233,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,(R (R Z5728 u45 45) u109 109),Z2576,Z2576⟩,⟨Z3353,(R (R Z6690 u46 46) u47 47),Z3353,Z3353⟩⟩,⟨⟨(R u68 Z1002 68),(R Z4582 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1913 117),Z5339,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2726 53),(R (R Z5832 u45 45) u109 109),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3613,(R (R (R Z6945 u64 64) u80 80) u128 128),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3708,(R (R Z7015 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u86 Z1104 86),(R (R Z4631 u45 45) u109 109),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z1973,(R (R Z5382 u45 45) u109 109),Z1973,Z1973⟩,⟨Z2753,Z5859,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z186 1),Z3877,(R (R Z7282 u64 64) u128 128),(R u1 Z186 1)⟩,⟨(R u121 Z1268 121),(R Z4795 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2105 u45 45),(R Z5476 u91 91),(R Z2105 u45 45),(R Z2105 u45 45)⟩,⟨(R u121 Z2930 121),Z6250,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4253 u91 91),(R (R Z7617 u64 64) u128 128),(R Z487 u78 78)⟩,⟨Z1450,(R Z4883 u78 78),Z1450,Z1450⟩,⟨Z2293,Z5582,Z2293,Z2293⟩,⟨Z3098,(R (R Z6529 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4414,(R (R Z7832 u64 64) u128 128),(R (R Z783 u15 15) u32 32)⟩,⟨Z1787,(R Z5276 u106 106),Z1787,Z1787⟩,⟨Z2658,(R Z5772 u106 106),Z2658,Z2658⟩,⟨Z3427,(R Z6744 u46 46),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3760,(R (R Z7073 u80 80) u95 95),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1127 86),Z4656,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2011,Z5399,Z2011,Z2011⟩,⟨(R u117 (R u86 Z2789 86) 117),Z5974,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4002 u78 78),(R Z7384 u46 46),(R Z302 u15 15)⟩,⟨Z1316,(R Z4815 u78 78),Z1316,Z1316⟩,⟨Z2198,(R Z5493 u91 91),Z2198,Z2198⟩,⟨Z2946,(R (R Z6338 u47 47) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z551 4),Z4290,(R (R Z7681 u64 64) u128 128),(R u4 Z551 4)⟩,⟨Z1510,(R Z4900 u78 78),Z1510,Z1510⟩,⟨(R u79 Z2445 79),(R (R Z5684 u45 45) u109 109),(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z6586 u46 46) u95 95),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u86 Z901 86),(R Z4514 u106 106),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u4 Z1822 4),Z5293,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2683,(R (R Z5793 u45 45) u109 109),Z2683,Z2683⟩,⟨Z3503,(R (R Z6817 u64 64) u128 128),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3797,(R Z7128 u95 95),(R u4 Z145 4)⟩,⟨Z1161,Z4694,Z1161,Z1161⟩,⟨Z2039,(R Z5419 u91 91),Z2039,Z2039⟩,⟨(R u117 Z2843 117),(R Z6092 u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4032 u78 78),(R (R (R Z7473 u64 64) u80 80) u128 128),(R u4 Z352 4)⟩,⟨Z1340,(R Z4846 u78 78),Z1340,Z1340⟩,⟨Z2236,Z5535,Z2236,Z2236⟩,⟨(R u121 Z2981 121),Z6402,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z605,(R Z4328 u91 91),(R Z7755 u46 46),Z605⟩,⟨(R u96 Z1643 96),(R (R (R Z5214 u45 45) u91 91) u109 109),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z5714 u106 106),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨(R (R Z3261 u95 95) u128 128),(R Z6662 u47 47),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨Z970,(R (R (R Z4557 u45 45) u106 106) u109 109),Z970,Z970⟩,⟨(R u68 Z1860 68),(R (R (R Z5319 u45 45) u91 91) u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2709,(R (R Z5819 u45 45) u109 109),Z2709,Z2709⟩,⟨Z3575,(R Z6879 u46 46),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3840,(R (R Z7166 u64 64) u128 128),(R u68 Z162 68)⟩,⟨(R u96 Z1213 96),(R (R Z4769 u78 78) u91 91),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2067,(R (R (R Z5456 u45 45) u91 91) u109 109),Z2067,Z2067⟩,⟨(R Z2906 u128 128),Z6162,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4213 u106 106),(R Z7542 u46 46),(R u65 Z421 65)⟩,⟨Z1403,(R (R Z4865 u78 78) u106 106),Z1403,Z1403⟩,⟨Z2261,Z5556,Z2261,Z2261⟩,⟨(R u121 Z3036 121),(R (R Z6448 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z669,(R Z4368 u91 91),(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),Z669⟩,⟨Z1726,Z5251,Z1726,Z1726⟩,⟨Z2584,Z5732,Z2584,Z2584⟩,⟨Z3373,(R Z6702 u47 47),Z3373,Z3373⟩⟩,⟨⟨(R u68 Z1010 68),(R (R Z4589 u45 45) u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1945 u46 46),Z5356,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2735 53),(R (R Z5836 u45 45) u109 109),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3639,Z6965,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,(R (R (R Z7033 u46 46) u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u86 Z1113 86),(R (R Z4638 u45 45) u109 109),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1977,Z5386,Z1977,Z1977⟩,⟨(R u53 Z2758 53),Z5864,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3881,(R (R (R Z7291 u47 47) u64 64) u128 128),(R u65 Z207 65)⟩,⟨(R u121 Z1280 121),(R (R Z4799 u78 78) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2140,(R Z5480 u91 91),Z2140,Z2140⟩,⟨(R u121 Z2934 121),Z6274,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4265,(R (R (R Z7631 u47 47) u64 64) u128 128),(R (R Z492 u78 78) u106 106)⟩,⟨Z1472,(R Z4888 u78 78),Z1472,Z1472⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),Z5654,(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨Z3102,Z6542,Z3102,Z3102⟩⟩,⟨⟨(R u65 Z843 65),Z4478,(R (R Z7842 u64 64) u128 128),(R u65 Z843 65)⟩,⟨Z1796,Z5281,Z1796,Z1796⟩,⟨Z2662,(R Z5778 u106 106),Z2662,Z2662⟩,⟨Z3443,(R Z6764 u80 80),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3776,Z7087,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1132,Z4674,Z1132,Z1132⟩,⟨Z2020,Z5404,Z2020,Z2020⟩,⟨(R u53 Z2809 53),Z6002,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u79 Z322 79),(R (R Z4011 u78 78) u106 106),(R (R Z7397 u64 64) u128 128),(R u79 Z322 79)⟩,⟨Z1326,(R Z4819 u78 78),Z1326,Z1326⟩,⟨(R Z2214 u47 47),(R Z5501 u91 91),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u57 Z2950 57),Z6350,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4298,(R Z7693 u46 46),(R u4 Z560 4)⟩,⟨(R u96 Z1530 96),Z5194,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2454,Z5691,Z2454,Z2454⟩,⟨(R Z3205 u128 128),Z6606,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z917,(R (R Z4522 u45 45) u109 109),Z917,Z917⟩,⟨(R u4 Z1831 4),Z5301,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2692,Z5798,Z2692,Z2692⟩,⟨Z3540,(R Z6839 u95 95),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3806,(R Z7137 u95 95),(R u4 Z149 4)⟩,⟨Z1178,Z4704,Z1178,Z1178⟩,⟨Z2052,(R (R (R Z5423 u45 45) u91 91) u109 109),Z2052,Z2052⟩,⟨(R u117 Z2847 117),(R Z6110 u80 80),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4039 u78 78),(R (R (R (R Z7485 u46 46) u64 64) u80 80) u128 128),(R u68 Z367 68)⟩,⟨Z1347,(R (R (R Z4851 u45 45) u78 78) u109 109),Z1347,Z1347⟩,⟨Z2240,(R Z5542 u106 106),Z2240,Z2240⟩,⟨(R u57 Z3001 57),Z6418,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u79 Z637 79),(R (R (R Z4338 u45 45) u91 91) u109 109),(R (R Z7762 u64 64) u128 128),(R u79 Z637 79)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R Z5220 u91 91),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5720,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3323,(R Z6673 u46 46),Z3323,Z3323⟩⟩,⟨⟨(R u4 Z980 4),(R Z4568 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1865,(R Z5325 u91 91),Z1865,Z1865⟩,⟨Z2715,(R (R Z5823 u45 45) u109 109),Z2715,Z2715⟩,⟨Z3585,(R Z6897 u46 46),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3859,(R (R (R Z7171 u47 47) u64 64) u128 128),(R u68 Z166 68)⟩,⟨(R u86 Z1221 86),(R Z4781 u78 78),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2072,(R Z5461 u91 91),Z2072,Z2072⟩,⟨(R Z2910 u128 128),Z6178,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4222 u45 45) u109 109),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u65 Z428 65)⟩,⟨(R Z1415 u32 32),(R Z4869 u78 78),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2268,(R (R Z5560 u45 45) u109 109),Z2268,Z2268⟩,⟨Z3072,(R Z6484 u47 47),Z3072,Z3072⟩⟩,⟨⟨(R u79 Z749 79),(R Z4382 u106 106),(R Z7804 u46 46),(R u79 Z749 79)⟩,⟨Z1736,(R (R Z5260 u45 45) u109 109),Z1736,Z1736⟩,⟨Z2606,Z5746,Z2606,Z2606⟩,⟨Z3384,(R Z6716 u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u68 Z1016 68),Z4599,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1950 u46 46),(R Z5363 u106 106),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2739 117),Z5841,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3647,(R Z6978 u46 46),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3684,(R Z6997 u46 46),(R u1 Z12 1)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z4611,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1962,(R (R (R Z5374 u45 45) u106 106) u109 109),Z1962,Z1962⟩,⟨(R u117 Z2744 117),Z5849,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z171 68),Z3864,(R (R Z7226 u64 64) u128 128),(R u68 Z171 68)⟩,⟨(R u96 Z1228 96),(R Z4787 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2079,(R (R Z5466 u91 91) u106 106),Z2079,Z2079⟩,⟨(R u57 Z2918 57),(R Z6222 u47 47),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z447,Z4238,(R (R Z7587 u64 64) u128 128),Z447⟩,⟨(R u96 Z1433 96),(R (R (R Z4876 u45 45) u78 78) u109 109),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2278,(R (R Z5565 u45 45) u109 109),Z2278,Z2278⟩,⟨(R Z3078 u64 64),(R Z6497 u95 95),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R (R u79 Z756 79) u80 80) u95 95),Z4398,(R Z7815 u47 47),(R (R (R u79 Z756 79) u80 80) u95 95)⟩,⟨Z1761,(R Z5268 u106 106),Z1761,Z1761⟩,⟨Z2611,(R (R (R Z5761 u45 45) u106 106) u109 109),Z2611,Z2611⟩,⟨Z3413,Z6732,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3725,(R Z7049 u46 46),(R u65 Z30 65)⟩,⟨(R u86 Z1118 86),(R (R Z4643 u45 45) u109 109),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R Z2002 u47 47),(R (R Z5391 u45 45) u109 109),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u117 Z2782 117),Z5869,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z249 u22 22),Z3886,(R Z7328 u46 46),(R Z249 u22 22)⟩,⟨Z1300,(R (R (R (R Z4805 u45 45) u78 78) u91 91) u109 109),Z1300,Z1300⟩,⟨(R Z2159 u46 46),(R (R (R Z5485 u45 45) u91 91) u109 109),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2939 121),(R Z6298 u80 80),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4276 u106 106),(R (R (R Z7659 u64 64) u95 95) u128 128),(R Z518 u15 15)⟩,⟨(R Z1496 u95 95),(R Z4893 u78 78),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2432,(R Z5665 u106 106),Z2432,Z2432⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6558 u47 47),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z864,Z4494,(R (R (R Z7851 u46 46) u64 64) u128 128),Z864⟩,⟨Z1808,(R (R Z5286 u45 45) u109 109),Z1808,Z1808⟩,⟨Z2668,(R Z5785 u106 106),Z2668,Z2668⟩,⟨Z3472,(R Z6783 u80 80),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3784,(R (R Z7106 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1143,Z4682,Z1143,Z1143⟩,⟨Z2027,Z5409,Z2027,Z2027⟩,⟨(R u53 Z2820 53),(R Z6018 u47 47),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4018 u45 45) u78 78) u109 109),(R (R (R Z7433 u64 64) u80 80) u128 128),(R u4 Z339 4)⟩,⟨Z1331,(R Z4825 u78 78),Z1331,Z1331⟩,⟨Z2221,(R Z5508 u91 91),Z2221,Z2221⟩,⟨(R u57 Z2955 57),Z6374,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4306,(R (R (R Z7731 u47 47) u64 64) u128 128),(R u68 Z580 68)⟩,⟨(R u96 Z1539 96),Z5202,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5706,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨(R Z3233 u64 64),(R Z6638 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z940,Z4538,Z940,Z940⟩,⟨(R u4 Z1838 4),Z5308,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2699,Z5812,Z2699,Z2699⟩,⟨Z3563,(R Z6859 u46 46),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3828,Z7150,(R u4 Z154 4)⟩,⟨Z1192,Z4718,Z1192,Z1192⟩,⟨Z2059,(R Z5430 u91 91),Z2059,Z2059⟩,⟨(R Z2880 u64 64),(R Z6133 u95 95),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4048 u78 78),(R (R Z7511 u64 64) u128 128),(R u1 Z389 1)⟩,⟨Z1363,(R Z4858 u78 78),Z1363,Z1363⟩,⟨Z2247,(R Z5547 u106 106),Z2247,Z2247⟩,⟨(R u57 Z3012 57),(R Z6434 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z655,(R Z4354 u91 91),(R (R (R Z7781 u64 64) u95 95) u128 128),Z655⟩,⟨(R u65 Z1689 65),Z5228,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5725 u45 45) u109 109),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3341,(R (R Z6685 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u4 Z989 4),(R Z4578 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1903 117),Z5333,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2722 53),(R (R Z5829 u45 45) u109 109),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3594,(R Z6934 u80 80),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3696,(R Z7007 u95 95),(R u1 Z16 1)⟩,⟨(R u117 Z1067 117),(R (R Z4625 u45 45) u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1968,(R Z5379 u106 106),Z1968,Z1968⟩,⟨(R u117 Z2750 117),Z5855,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z175,Z3874,(R (R Z7261 u46 46) u95 95),Z175⟩,⟨(R u57 Z1248 57),(R Z4792 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,(R (R Z5472 u91 91) u106 106),Z2083,Z2083⟩,⟨(R u57 Z2926 57),(R (R Z6230 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z462,Z4246,(R (R (R Z7604 u64 64) u95 95) u128 128),Z462⟩,⟨(R u96 Z1439 96),(R (R (R Z4880 u45 45) u78 78) u109 109),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2290 u106 106),Z5571,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3092,(R Z6522 u47 47),Z3092,Z3092⟩⟩,⟨⟨(R Z780 u15 15),Z4409,(R (R Z7826 u64 64) u128 128),(R Z780 u15 15)⟩,⟨Z1765,(R Z5273 u106 106),Z1765,Z1765⟩,⟨Z2635,(R (R (R Z5765 u45 45) u106 106) u109 109),Z2635,Z2635⟩,⟨Z3422,Z6738,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R (R Z7067 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u86 Z1124 86),(R (R Z4648 u45 45) u109 109),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2007,(R (R Z5395 u45 45) u109 109),Z2007,Z2007⟩,⟨(R u117 (R u86 Z2786 86) 117),Z5962,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u86 Z270 86),(R (R Z3990 u78 78) u91 91),(R (R Z7361 u64 64) u128 128),(R u86 Z270 86)⟩,⟨Z1311,(R (R Z4811 u78 78) u91 91),Z1311,Z1311⟩,⟨Z2189,(R Z5489 u91 91),Z2189,Z2189⟩,⟨(R u121 Z2943 121),(R Z6326 u80 80),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4285,(R (R Z7672 u64 64) u128 128),(R Z543 u91 91)⟩,⟨Z1500,(R Z4897 u78 78),Z1500,Z1500⟩,⟨(R u79 Z2436 79),(R (R Z5672 u45 45) u109 109),(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨Z3158,(R (R Z6567 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R Z887 u22 22),Z4505,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1816,(R (R Z5290 u45 45) u109 109),Z1816,Z1816⟩,⟨Z2678,(R (R Z5790 u45 45) u109 109),Z2678,Z2678⟩,⟨Z3495,(R (R (R Z6792 u64 64) u80 80) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3792,(R Z7124 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1155,Z4690,Z1155,Z1155⟩,⟨Z2032,Z5413,Z2032,Z2032⟩,⟨(R u117 Z2834 117),Z6077,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4026 u78 78),(R (R (R Z7457 u46 46) u80 80) u95 95),(R u4 Z346 4)⟩,⟨Z1337,(R Z4842 u78 78),Z1337,Z1337⟩,⟨Z2228,(R Z5532 u106 106),Z2228,Z2228⟩,⟨(R u121 Z2976 121),(R Z6390 u47 47),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4314 u91 91),Z7746,(R u68 Z592 68)⟩,⟨Z1568,(R Z5211 u91 91),Z1568,Z1568⟩,⟨Z2491,(R Z5710 u106 106),Z2491,Z2491⟩,⟨(R Z3258 u128 128),(R (R Z6652 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z967 u91 91),Z4552,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1854 68),Z5312,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2704,Z5816,Z2704,Z2704⟩,⟨Z3569,(R (R Z6873 u64 64) u128 128),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3833,(R (R Z7162 u64 64) u128 128),(R u68 Z159 68)⟩,⟨(R u96 (R u86 Z1210 86) 96),Z4726,(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨Z2064,(R Z5453 u91 91),Z2064,Z2064⟩,⟨Z2895,(R Z6153 u46 46),Z2895,Z2895⟩⟩,⟨⟨(R u1 Z405 1),Z4198,(R Z7527 u46 46),(R u1 Z405 1)⟩,⟨Z1394,(R (R Z4862 u78 78) u106 106),Z1394,Z1394⟩,⟨Z2256,(R (R Z5551 u45 45) u109 109),Z2256,Z2256⟩,⟨(R u121 Z3026 121),(R (R Z6445 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z663,(R Z4362 u91 91),(R Z7789 u95 95),Z663⟩,⟨(R u65 Z1700 65),Z5234,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2581,(R (R Z5729 u45 45) u109 109),Z2581,Z2581⟩,⟨Z3355,(R (R (R Z6697 u46 46) u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R u68 Z1004 68),(R Z4584 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1924,(R Z5353 u106 106),Z1924,Z1924⟩,⟨(R u53 Z2728 53),(R (R Z5833 u45 45) u109 109),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3620,Z6957,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3710,(R (R Z7021 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u86 Z1105 86),(R (R Z4633 u45 45) u109 109),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1974,Z5383,Z1974,Z1974⟩,⟨(R u53 Z2754 53),Z5860,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z193 1),Z3878,(R Z7283 u46 46),(R u1 Z193 1)⟩,⟨(R u121 Z1270 121),(R Z4796 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2123 121),(R Z5477 u91 91),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2931 121),Z6254,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4254 u91 91),(R (R Z7622 u64 64) u128 128),(R (R Z488 u78 78) u106 106)⟩,⟨Z1469,(R Z4884 u78 78),Z1469,Z1469⟩,⟨(R Z2294 u106 106),Z5583,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3099 u128 128),(R (R Z6530 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z784 u32 32),Z4418,(R (R Z7836 u64 64) u128 128),(R Z784 u32 32)⟩,⟨Z1788,(R (R Z5277 u45 45) u109 109),Z1788,Z1788⟩,⟨Z2659,(R Z5773 u106 106),Z2659,Z2659⟩,⟨Z3428,(R (R Z6747 u64 64) u128 128),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3762,(R (R Z7078 u46 46) u80 80),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1128 86),Z4663,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2012,Z5401,Z2012,Z2012⟩,⟨Z2806,Z5978,Z2806,Z2806⟩⟩,⟨⟨(R Z303 u15 15),(R Z4004 u78 78),(R (R Z7387 u64 64) u128 128),(R Z303 u15 15)⟩,⟨Z1317,(R (R Z4816 u78 78) u106 106),Z1317,Z1317⟩,⟨(R Z2210 u47 47),(R Z5495 u91 91),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2947 57),(R Z6342 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4291,(R (R (R Z7684 u46 46) u64 64) u128 128),(R u4 Z554 4)⟩,⟨Z1519,(R Z4901 u78 78),Z1519,Z1519⟩,⟨(R u79 Z2446 79),(R (R Z5685 u45 45) u109 109),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z6588 u46 46) u95 95),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u86 Z903 86),(R Z4516 u106 106),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u4 Z1825 4),Z5294,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2684,(R (R Z5794 u45 45) u109 109),Z2684,Z2684⟩,⟨Z3505,Z6823,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3799,(R Z7133 u46 46),(R u4 Z146 4)⟩,⟨Z1165,Z4696,Z1165,Z1165⟩,⟨Z2044,(R Z5420 u91 91),Z2044,Z2044⟩,⟨(R u117 Z2844 117),(R (R Z6098 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4034 u78 78),(R (R (R Z7478 u64 64) u80 80) u128 128),(R u4 Z353 4)⟩,⟨Z1342,(R Z4847 u78 78),Z1342,Z1342⟩,⟨Z2237,Z5536,Z2237,Z2237⟩,⟨(R Z2998 u106 106),Z6406,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z607,(R (R Z4329 u91 91) u106 106),(R (R Z7758 u64 64) u128 128),Z607⟩,⟨(R u96 (R (R Z1653 u80 80) u95 95) 96),(R Z5215 u91 91),(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u96 (R (R Z1653 u80 80) u95 95) 96)⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z5715 u106 106),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨(R Z3263 u95 95),Z6666,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u4 Z973 4),(R (R (R Z4558 u45 45) u106 106) u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1862 68),(R Z5320 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2710,(R (R Z5820 u45 45) u109 109),Z2710,Z2710⟩,⟨Z3577,(R (R (R Z6880 u46 46) u64 64) u128 128),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3841,(R Z7168 u46 46),(R u68 Z163 68)⟩,⟨(R u96 Z1216 96),(R (R Z4774 u78 78) u106 106),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2068,(R Z5457 u91 91),Z2068,Z2068⟩,⟨(R Z2907 u128 128),(R (R Z6165 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4214 u106 106),Z7544,(R u65 Z422 65)⟩,⟨Z1404,(R (R Z4866 u78 78) u106 106),Z1404,Z1404⟩,⟨Z2264,Z5557,Z2264,Z2264⟩,⟨(R u121 Z3037 121),Z6450,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u79 Z742 79),Z4373,(R (R (R Z7796 u64 64) u95 95) u128 128),(R u79 Z742 79)⟩,⟨Z1729,Z5256,Z1729,Z1729⟩,⟨Z2585,Z5741,Z2585,Z2585⟩,⟨Z3375,(R (R (R Z6706 u47 47) u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R u68 Z1012 68),(R (R Z4590 u45 45) u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1946 u46 46),Z5358,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2736 53),(R (R Z5837 u45 45) u109 109),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3641,(R Z6967 u46 46),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3718,(R (R (R Z7035 u47 47) u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u86 Z1114 86),(R (R Z4639 u45 45) u109 109),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1984,Z5387,Z1984,Z1984⟩,⟨(R u53 Z2759 53),Z5865,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3882,(R (R Z7292 u64 64) u128 128),(R u65 Z208 65)⟩,⟨(R Z1282 u91 91),(R (R Z4801 u78 78) u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2145,(R (R (R Z5481 u45 45) u91 91) u109 109),Z2145,Z2145⟩,⟨(R u121 Z2935 121),(R Z6278 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z493,Z4266,(R (R Z7632 u64 64) u128 128),Z493⟩,⟨Z1473,(R Z4889 u78 78),Z1473,Z1473⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R Z5655 u45 45) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨(R Z3103 u128 128),Z6546,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u65 Z845 65),Z4480,(R Z7844 u46 46),(R u65 Z845 65)⟩,⟨Z1799,Z5282,Z1799,Z1799⟩,⟨Z2663,(R Z5779 u106 106),Z2663,Z2663⟩,⟨Z3445,Z6769,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3778,(R Z7091 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1134,Z4676,Z1134,Z1134⟩,⟨Z2021,Z5405,Z2021,Z2021⟩,⟨(R u53 Z2810 53),Z6006,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u79 Z327 79),(R (R Z4012 u78 78) u106 106),(R (R Z7419 u46 46) u80 80),(R u79 Z327 79)⟩,⟨Z1327,(R Z4820 u78 78),Z1327,Z1327⟩,⟨(R Z2215 u47 47),(R Z5502 u91 91),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2951 57),Z6354,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4301,(R (R Z7696 u64 64) u128 128),(R u4 Z561 4)⟩,⟨(R u86 Z1531 86),(R Z5198 u106 106),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2472,Z5696,Z2472,Z2472⟩,⟨(R Z3206 u128 128),Z6623,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z926,(R (R Z4523 u45 45) u109 109),Z926,Z926⟩,⟨(R u4 Z1833 4),Z5302,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2693,Z5800,Z2693,Z2693⟩,⟨Z3543,(R Z6844 u46 46),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3808,(R (R Z7141 u46 46) u95 95),(R u4 Z150 4)⟩,⟨(R Z1179 u95 95),Z4706,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2053,(R Z5424 u91 91),Z2053,Z2053⟩,⟨(R u117 Z2848 117),Z6114,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4040 u78 78),(R (R (R (R Z7487 u47 47) u64 64) u80 80) u128 128),(R u68 Z372 68)⟩,⟨Z1349,(R Z4852 u78 78),Z1349,Z1349⟩,⟨Z2241,(R (R (R Z5543 u45 45) u106 106) u109 109),Z2241,Z2241⟩,⟨(R u57 Z3002 57),Z6422,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u79 Z639 79),(R (R (R Z4340 u45 45) u91 91) u109 109),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u79 Z639 79)⟩,⟨(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R Z5221 u91 91),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5721,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3331,(R Z6677 u47 47),Z3331,Z3331⟩⟩,⟨⟨(R u4 Z982 4),(R Z4570 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1871,(R Z5326 u91 91),Z1871,Z1871⟩,⟨Z2716,(R (R Z5825 u45 45) u109 109),Z2716,Z2716⟩,⟨Z3586,Z6899,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3860,(R (R Z7172 u64 64) u128 128),(R u68 Z167 68)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R Z4782 u78 78),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2073,(R Z5462 u91 91),Z2073,Z2073⟩,⟨(R Z2911 u128 128),Z6182,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4223 u45 45) u109 109),(R (R Z7566 u64 64) u128 128),(R u65 Z430 65)⟩,⟨(R Z1419 u32 32),(R Z4870 u78 78),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2273,(R (R Z5561 u45 45) u109 109),Z2273,Z2273⟩,⟨(R Z3073 u64 64),Z6486,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R (R u79 Z752 79) u80 80) u95 95),(R (R Z4390 u45 45) u109 109),Z7806,(R (R (R u79 Z752 79) u80 80) u95 95)⟩,⟨Z1739,Z5261,Z1739,Z1739⟩,⟨Z2607,Z5748,Z2607,Z2607⟩,⟨Z3385,Z6719,Z3385,Z3385⟩⟩,⟨⟨Z1023,Z4604,Z1023,Z1023⟩,⟨Z1951,(R (R Z5365 u45 45) u109 109),Z1951,Z1951⟩,⟨(R u117 Z2740 117),Z5842,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3651,Z6980,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3691,Z6999,(R u1 Z13 1)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z4613,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1963,(R Z5375 u106 106),Z1963,Z1963⟩,⟨(R u117 Z2745 117),Z5851,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z172 68),Z3866,(R (R Z7237 u64 64) u128 128),(R u68 Z172 68)⟩,⟨Z1235,(R (R Z4789 u78 78) u106 106),Z1235,Z1235⟩,⟨Z2080,(R (R Z5468 u91 91) u106 106),Z2080,Z2080⟩,⟨(R u57 Z2920 57),(R Z6224 u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z453,Z4241,(R Z7593 u46 46),Z453⟩,⟨Z1435,(R (R (R Z4877 u45 45) u78 78) u109 109),Z1435,Z1435⟩,⟨Z2285,Z5566,Z2285,Z2285⟩,⟨Z3086,Z6506,Z3086,Z3086⟩⟩,⟨⟨Z771,Z4402,(R (R Z7817 u64 64) u128 128),Z771⟩,⟨(R Z1762 u106 106),(R (R (R Z5269 u45 45) u106 106) u109 109),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2613,(R (R (R Z5762 u45 45) u106 106) u109 109),Z2613,Z2613⟩,⟨Z3417,(R Z6733 u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3726,(R Z7053 u80 80),(R u65 Z31 65)⟩,⟨(R u86 Z1119 86),(R (R Z4644 u45 45) u109 109),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R Z2003 u47 47),(R (R Z5392 u45 45) u109 109),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 (R u86 Z2783 86) 117),Z5871,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨Z250,(R Z3934 u106 106),(R (R Z7331 u64 64) u128 128),Z250⟩,⟨Z1302,(R (R Z4806 u78 78) u91 91),Z1302,Z1302⟩,⟨Z2160,(R (R (R Z5486 u45 45) u91 91) u109 109),Z2160,Z2160⟩,⟨(R u121 Z2940 121),(R Z6302 u80 80),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z523,Z4278,Z7661,Z523⟩,⟨(R Z1497 u95 95),(R Z4894 u78 78),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2433,(R Z5667 u106 106),Z2433,Z2433⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6562,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z873,Z4498,(R (R (R Z7852 u47 47) u64 64) u128 128),Z873⟩,⟨Z1813,(R (R Z5287 u45 45) u109 109),Z1813,Z1813⟩,⟨Z2671,(R Z5787 u106 106),Z2671,Z2671⟩,⟨Z3488,(R (R Z6784 u80 80) u95 95),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3786,(R Z7114 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1146,Z4683,Z1146,Z1146⟩,⟨Z2028,Z5410,Z2028,Z2028⟩,⟨(R u53 Z2821 53),Z6022,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4020 u45 45) u78 78) u109 109),(R (R Z7444 u80 80) u95 95),(R u4 Z340 4)⟩,⟨Z1334,(R Z4838 u78 78),Z1334,Z1334⟩,⟨Z2222,(R (R Z5524 u45 45) u109 109),Z2222,Z2222⟩,⟨(R u57 Z2956 57),Z6378,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4310,(R (R Z7737 u46 46) u95 95),(R u68 Z581 68)⟩,⟨(R u96 (R u86 Z1541 86) 96),Z5204,(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨Z2481,Z5707,Z2481,Z2481⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z6642 u47 47),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z956,Z4540,Z956,Z956⟩,⟨(R u68 Z1848 68),Z5309,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2700,Z5813,Z2700,Z2700⟩,⟨Z3564,Z6861,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3829,(R (R Z7151 u64 64) u128 128),(R u4 Z155 4)⟩,⟨(R (R Z1203 u22 22) u32 32),Z4719,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2060,(R Z5445 u91 91),Z2060,Z2060⟩,⟨(R Z2881 u64 64),Z6142,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4190,(R Z7518 u46 46),(R u1 Z392 1)⟩,⟨Z1364,(R (R Z4859 u78 78) u106 106),Z1364,Z1364⟩,⟨Z2248,(R Z5548 u106 106),Z2248,Z2248⟩,⟨(R u57 Z3013 57),(R Z6438 u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z657,(R Z4357 u91 91),(R (R Z7783 u46 46) u95 95),Z657⟩,⟨(R u65 Z1692 65),Z5231,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z5726 u45 45) u109 109),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3351,(R (R Z6686 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R u4 Z990 4),(R Z4579 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1907 117),Z5336,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2724 53),(R (R Z5830 u45 45) u109 109),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3596,(R Z6940 u80 80),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3706,(R (R (R Z7008 u64 64) u95 95) u128 128),(R u1 Z17 1)⟩,⟨(R u117 Z1069 117),(R (R Z4629 u45 45) u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1971,(R Z5380 u106 106),Z1971,Z1971⟩,⟨(R u117 Z2751 117),Z5856,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3875,(R (R (R Z7264 u64 64) u95 95) u128 128),(R u1 Z176 1)⟩,⟨(R u57 Z1250 57),(R Z4793 u78 78),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2086 57),(R (R (R Z5473 u45 45) u91 91) u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2927 57),(R (R Z6232 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z464,Z4250,(R Z7609 u47 47),Z464⟩,⟨(R Z1444 u91 91),(R (R (R Z4881 u45 45) u78 78) u109 109),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R Z2291 u106 106),Z5576,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3093,(R Z6524 u47 47),Z3093,Z3093⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z4410,(R (R (R Z7829 u46 46) u64 64) u128 128),(R (R Z781 u15 15) u32 32)⟩,⟨Z1776,(R Z5274 u106 106),Z1776,Z1776⟩,⟨Z2639,(R (R (R Z5766 u45 45) u106 106) u109 109),Z2639,Z2639⟩,⟨Z3424,(R Z6739 u95 95),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3758,(R Z7071 u80 80),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1125 86),Z4650,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2008,(R (R Z5396 u45 45) u109 109),Z2008,Z2008⟩,⟨(R u117 Z2787 117),Z5966,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z276 u78 78),(R Z3993 u78 78),(R (R Z7366 u46 46) u95 95),(R Z276 u78 78)⟩,⟨Z1312,(R (R Z4812 u78 78) u91 91),Z1312,Z1312⟩,⟨Z2191,(R Z5490 u91 91),Z2191,Z2191⟩,⟨(R u121 Z2944 121),(R Z6330 u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z546,Z4286,Z7676,Z546⟩,⟨Z1506,(R Z4898 u78 78),Z1506,Z1506⟩,⟨(R u79 Z2437 79),Z5674,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z6568 u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z888,Z4506,Z888,Z888⟩,⟨Z1817,(R (R Z5291 u45 45) u109 109),Z1817,Z1817⟩,⟨Z2680,(R (R Z5791 u45 45) u109 109),Z2680,Z2680⟩,⟨Z3498,(R Z6802 u46 46),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3793,(R Z7125 u47 47),(R u4 Z143 4)⟩,⟨Z1156,Z4691,Z1156,Z1156⟩,⟨Z2033,Z5414,Z2033,Z2033⟩,⟨(R u117 Z2835 117),Z6078,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4028 u78 78),(R (R (R (R Z7460 u64 64) u80 80) u95 95) u128 128),(R u4 Z347 4)⟩,⟨Z1338,(R Z4843 u78 78),Z1338,Z1338⟩,⟨Z2233,Z5533,Z2233,Z2233⟩,⟨(R u121 Z2977 121),Z6394,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z595 u80 80),(R Z4322 u91 91),(R (R Z7747 u64 64) u128 128),(R Z595 u80 80)⟩,⟨Z1571,(R (R Z5212 u91 91) u106 106),Z1571,Z1571⟩,⟨(R Z2502 u80 80),(R Z5711 u106 106),(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨(R (R Z3259 u95 95) u128 128),Z6654,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨(R Z968 u91 91),(R Z4554 u106 106),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1857 68),(R Z5313 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2706,(R (R Z5817 u45 45) u109 109),Z2706,Z2706⟩,⟨Z3570,(R Z6874 u46 46),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3835,(R Z7163 u46 46),(R u68 Z160 68)⟩,⟨(R u86 Z1211 86),Z4729,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2065,(R (R Z5454 u91 91) u106 106),Z2065,Z2065⟩,⟨Z2901,(R Z6154 u46 46),Z2901,Z2901⟩⟩,⟨⟨(R u65 Z415 65),Z4206,(R (R Z7530 u64 64) u128 128),(R u65 Z415 65)⟩,⟨Z1396,(R (R Z4863 u78 78) u106 106),Z1396,Z1396⟩,⟨Z2258,Z5552,Z2258,Z2258⟩,⟨(R u121 Z3027 121),(R (R Z6446 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z664,(R Z4364 u91 91),(R (R (R Z7790 u64 64) u95 95) u128 128),Z664⟩,⟨Z1706,(R Z5248 u106 106),Z1706,Z1706⟩,⟨Z2582,(R (R Z5730 u45 45) u109 109),Z2582,Z2582⟩,⟨Z3357,(R (R (R Z6698 u46 46) u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u68 Z1006 68),(R Z4586 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1928,Z5354,Z1928,Z1928⟩,⟨(R u53 Z2729 53),(R (R Z5834 u45 45) u109 109),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3632,(R (R Z6958 u64 64) u128 128),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3712,(R (R Z7026 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u86 Z1108 86),(R (R Z4634 u45 45) u109 109),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1975,Z5384,Z1975,Z1975⟩,⟨(R u53 Z2755 53),Z5861,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3879,(R (R Z7286 u64 64) u128 128),(R u65 Z202 65)⟩,⟨(R u121 Z1271 121),(R Z4797 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2125 121),(R Z5478 u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2932 121),Z6266,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4257,(R (R Z7626 u64 64) u128 128),(R Z490 u106 106)⟩,⟨Z1470,(R Z4885 u78 78),Z1470,Z1470⟩,⟨Z2388,Z5585,Z2388,Z2388⟩,⟨(R Z3100 u128 128),(R (R Z6532 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4473 u106 106),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u1 Z814 1)⟩,⟨Z1789,Z5279,Z1789,Z1789⟩,⟨Z2660,(R Z5775 u106 106),Z2660,Z2660⟩,⟨Z3430,(R Z6760 u46 46),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3763,(R (R Z7079 u47 47) u80 80),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1129,Z4665,Z1129,Z1129⟩,⟨Z2013,Z5402,Z2013,Z2013⟩,⟨(R u53 Z2807 53),Z5986,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4008 u78 78),(R (R Z7391 u64 64) u128 128),(R Z306 u15 15)⟩,⟨Z1322,(R Z4817 u78 78),Z1322,Z1322⟩,⟨(R Z2212 u47 47),(R Z5498 u91 91),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2948 57),(R (R (R Z6345 u64 64) u80 80) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4294,(R (R (R Z7686 u47 47) u64 64) u128 128),(R u4 Z555 4)⟩,⟨(R u96 Z1527 96),(R Z4902 u78 78),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u79 Z2447 79),(R (R Z5686 u45 45) u109 109),(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨(R Z3183 u46 46),(R (R (R Z6597 u64 64) u95 95) u128 128),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u86 Z908 86),Z4520,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u4 Z1827 4),Z5296,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2689,(R (R Z5795 u45 45) u109 109),Z2689,Z2689⟩,⟨Z3538,(R Z6825 u46 46),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3800,Z7135,(R u4 Z147 4)⟩,⟨(R Z1176 u95 95),Z4698,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2047,(R (R Z5421 u91 91) u106 106),Z2047,Z2047⟩,⟨(R u117 Z2845 117),(R (R Z6100 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4037 u78 78),(R (R Z7479 u46 46) u80 80),(R u68 Z361 68)⟩,⟨Z1344,(R Z4848 u78 78),Z1344,Z1344⟩,⟨Z2238,Z5539,Z2238,Z2238⟩,⟨Z2999,Z6410,Z2999,Z2999⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z4330 u91 91) u106 106),(R Z7759 u46 46),(R Z620 u15 15)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z5218 u91 91),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨(R (R Z2506 u80 80) u128 128),(R (R Z5717 u45 45) u109 109),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3317,(R (R Z6669 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u4 Z976 4),(R Z4566 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1863 68),(R Z5322 u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2713,(R (R Z5821 u45 45) u109 109),Z2713,Z2713⟩,⟨Z3579,(R (R (R Z6882 u47 47) u64 64) u128 128),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3854,(R (R (R Z7169 u46 46) u64 64) u128 128),(R u68 Z164 68)⟩,⟨(R u96 Z1217 96),(R (R (R Z4776 u45 45) u78 78) u109 109),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2070,(R Z5458 u91 91),Z2070,Z2070⟩,⟨Z2908,(R (R Z6166 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z424 65),(R Z4216 u106 106),Z7550,(R u65 Z424 65)⟩,⟨Z1409,(R (R Z4867 u78 78) u106 106),Z1409,Z1409⟩,⟨Z2266,Z5558,Z2266,Z2266⟩,⟨(R u121 Z3039 121),Z6470,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u79 Z744 79),Z4374,Z7797,(R u79 Z744 79)⟩,⟨Z1734,(R Z5258 u106 106),Z1734,Z1734⟩,⟨Z2598,Z5744,Z2598,Z2598⟩,⟨Z3380,(R (R (R Z6708 u47 47) u64 64) u128 128),Z3380,Z3380⟩⟩,⟨⟨(R u68 Z1013 68),(R (R Z4591 u45 45) u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1948 u46 46),Z5361,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2737 117),Z5838,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3642,Z6969,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3719,(R (R Z7036 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u86 Z1115 86),(R (R Z4640 u45 45) u109 109),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z1990,Z5388,Z1990,Z1990⟩,⟨(R u53 Z2761 53),Z5866,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3883,(R Z7297 u80 80),(R u65 Z212 65)⟩,⟨Z1288,(R (R Z4802 u78 78) u91 91),Z1288,Z1288⟩,⟨Z2151,(R (R (R Z5482 u45 45) u91 91) u109 109),Z2151,Z2151⟩,⟨(R u121 Z2936 121),Z6286,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z503,Z4270,(R (R Z7642 u64 64) u128 128),Z503⟩,⟨Z1479,(R Z4890 u78 78),Z1479,Z1479⟩,⟨(R (R Z2398 u78 78) u109 109),Z5661,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R Z3104 u128 128),Z6549,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4482 u45 45) u109 109),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u65 Z849 65)⟩,⟨Z1802,Z5283,Z1802,Z1802⟩,⟨Z2665,(R Z5781 u106 106),Z2665,Z2665⟩,⟨Z3469,(R Z6775 u46 46),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3780,Z7093,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1135,Z4678,Z1135,Z1135⟩,⟨Z2024,Z5406,Z2024,Z2024⟩,⟨(R u53 Z2817 53),Z6010,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z330,(R Z4014 u78 78),(R (R (R Z7422 u64 64) u80 80) u128 128),Z330⟩,⟨Z1328,(R Z4822 u78 78),Z1328,Z1328⟩,⟨Z2216,(R Z5504 u91 91),Z2216,Z2216⟩,⟨(R u57 Z2952 57),Z6358,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4302,(R Z7709 u47 47),(R u4 Z563 4)⟩,⟨Z1533,Z5199,Z1533,Z1533⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z5697,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R Z3208 u128 128),(R (R Z6626 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z928,Z4526,Z928,Z928⟩,⟨(R u4 Z1834 4),Z5303,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2694,Z5801,Z2694,Z2694⟩,⟨Z3547,(R (R Z6847 u64 64) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3823,(R (R (R Z7144 u64 64) u95 95) u128 128),(R u4 Z151 4)⟩,⟨(R Z1180 u95 95),Z4708,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2056,(R Z5427 u91 91),Z2056,Z2056⟩,⟨Z2857,Z6118,Z2857,Z2857⟩⟩,⟨⟨(R u68 Z373 68),(R Z4042 u78 78),(R (R (R Z7488 u64 64) u80 80) u128 128),(R u68 Z373 68)⟩,⟨Z1352,(R Z4855 u78 78),Z1352,Z1352⟩,⟨Z2242,(R Z5544 u106 106),Z2242,Z2242⟩,⟨(R u57 Z3003 57),Z6425,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4346 u91 91),(R (R (R Z7767 u47 47) u64 64) u128 128),(R (R Z650 u78 78) u109 109)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z5224,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5722,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3335,(R Z6678 u47 47),Z3335,Z3335⟩⟩,⟨⟨(R u4 Z984 4),(R Z4572 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1874 53),Z5329,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2717,(R (R Z5826 u45 45) u109 109),Z2717,Z2717⟩,⟨Z3589,(R (R Z6900 u64 64) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3861,(R Z7191 u80 80),(R u68 Z168 68)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R Z4783 u78 78),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2076,(R Z5463 u91 91),Z2076,Z2076⟩,⟨(R u57 Z2914 57),Z6206,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4224 u45 45) u109 109),(R Z7574 u46 46),(R u65 Z431 65)⟩,⟨(R Z1420 u32 32),(R Z4872 u78 78),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2274,(R (R Z5562 u45 45) u109 109),Z2274,Z2274⟩,⟨(R Z3074 u64 64),(R (R Z6490 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),(R (R Z4392 u45 45) u109 109),(R (R Z7807 u64 64) u128 128),(R (R u79 Z753 79) u80 80)⟩,⟨Z1744,Z5263,Z1744,Z1744⟩,⟨Z2608,Z5750,Z2608,Z2608⟩,⟨Z3386,Z6725,Z3386,Z3386⟩⟩,⟨⟨(R u53 Z1038 53),Z4606,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1954,Z5370,Z1954,Z1954⟩,⟨(R u117 Z2741 117),Z5845,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3675,(R (R Z6981 u64 64) u128 128),Z3675,Z3675⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30637 ok30637)
