import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s11520 : Store4 := (node (node (node (node (node (lf 155659) (lf 56630687948871) (lf 3408207) (lf 126450683117664)) (node (lf 14026940559) (lf 62127843434573) (lf 113258623778868) (lf 14496825432)) (node (lf 10846892702916925472774) (lf 1892455) (lf 963882476215304220) (lf 10846892702916925472774)) (node (lf 1515577) (lf 1024123) (lf 102261024358458) (lf 1515577))) (node (node (lf 1351813) (lf 5973286981) (lf 3457387) (lf 990906273875329104)) (node (lf 1252013892092182534) (lf 1810629) (lf 113258623926350) (lf 101166881374256)) (node (lf 11745468587) (lf 909355) (lf 783720901484331052) (lf 11745468587)) (node (lf 35738222026781) (lf 3195139) (lf 113256140750912) (lf 35738222026781))) (node (node (lf 1384581) (lf 13893197963) (lf 3375485) (lf 10738581518)) (node (lf 12416458905) (lf 53332287348761) (lf 1089660) (lf 8191345264005464424508)) (node (lf 8707709974640019669132) (lf 15906480301) (lf 837765196524503086) (lf 8707709974640019669132)) (node (lf 68723570745373) (lf 3227925) (lf 13690994764) (lf 68723570745373))) (node (node (lf 81000834017446539126980612) (lf 44535523106831) (lf 783720902088310828) (lf 8191291198819703324692)) (node (lf 12819112091) (lf 17114587351) (lf 94564442800156) (lf 12819112091)) (node (lf 62125695688749) (lf 16040714415) (lf 95665834033198) (lf 62125695688749)) (node (lf 17114325167) (lf 3309873) (lf 819296) (lf 17114325167)))) (node (node (node (lf 77978150488493595035746308) (lf 127008023044291) (lf 3277145) (lf 1144040757645852772)) (node (lf 14027071633) (lf 101553310987325458780586000) (lf 8926494772) (lf 7674593222366639472676)) (node (lf 15503581351) (lf 108203214782563297027211302) (lf 113256140750876) (lf 15503581351)) (node (lf 11511056563710483300376) (lf 1711436586065690684) (lf 963872581281824826) (lf 11511056563710483300376))) (node (node (lf 319495) (lf 13490512069) (lf 3441009) (lf 10738565132)) (node (lf 1237139) (lf 1761367) (lf 14362386518) (lf 108863462883376)) (node (lf 11745452171) (lf 1958091) (lf 837764092986343468) (lf 11745452171)) (node (lf 68723570860085) (lf 3383707) (lf 917568) (lf 68723570860085))) (node (node (lf 1646737) (lf 51132727140365) (lf 3473789) (lf 7674692289463813898254)) (node (lf 1270030489893355530) (lf 1810525) (lf 8926298208) (lf 7674737355146901635140)) (node (lf 26941189349391) (lf 7584211023) (lf 95665833639982) (lf 26941189349391)) (node (lf 1548460) (lf 3227927) (lf 13825441870) (lf 1548460))) (node (node (lf 9961448974183116652550) (lf 100949364581849158054887438) (lf 95666437521454) (lf 96767089967126)) (node (lf 14966595727) (lf 53332690051153) (lf 102258474123292) (lf 14966595727)) (node (lf 97318457409704) (lf 13577312605488510795824) (lf 102262903357492) (lf 97318457409704)) (node (lf 35738356260913) (lf 3391803) (lf 1015904) (lf 35738356260913)))) (node (node (node (lf 1597603) (lf 8486466154191170060422) (lf 3490145) (lf 139646433460336)) (node (lf 1812127763) (lf 114912791199888) (lf 112159112134720) (lf 7674728330355460833316)) (node (lf 3825606697) (lf 1908841) (lf 15435874332) (lf 3825606697)) (node (lf 103916399583387) (lf 14093884496544902529118) (lf 12483264570) (lf 103916399583387))) (node (node (lf 1368199) (lf 14564270277) (lf 3252619) (lf 107761535320076)) (node (lf 3825410071) (lf 52232641372183) (lf 117656670470230) (lf 122057602613296)) (node (lf 26941055131661) (lf 7584194661) (lf 117659287601196) (lf 26941055131661)) (node (lf 35738221977629) (lf 3326221) (lf 7516979264) (lf 35738221977629))) (node (node (lf 7379454317793767374980) (lf 121510062301325) (lf 3383707) (lf 7674728318260832927758)) (node (lf 33537051025429) (lf 68725718491165) (lf 9060712544) (lf 120959433146436)) (node (lf 34637770711055) (lf 8523735119) (lf 963865986091106350) (lf 34637770711055)) (node (lf 69823350956079) (lf 3162395) (lf 126458199326806) (lf 69823350956079))) (node (node (lf 1187857) (lf 131406606491847) (lf 963865986829303854) (lf 96767358402586)) (node (lf 14966513807) (lf 1585320401457348696) (lf 102258876825628) (lf 14966513807)) (node (lf 31339638464533) (lf 8121147495) (lf 786484) (lf 31339638464533)) (node (lf 1441187618913452080) (lf 3522881) (lf 15435956326) (lf 1441187618913452080)))) (node (node (node (lf 303109) (lf 5436416071) (lf 3359079) (lf 936838890701586468)) (node (lf 1220629) (lf 14832836805) (lf 13691297868) (lf 96768163708966)) (node (lf 15637881001) (lf 66528037642341) (lf 7516979228) (lf 15637881001)) (node (lf 104466155389082) (lf 115457101795695841518534718) (lf 1144016568389992506) (lf 104466155389082))) (node (node (lf 1187975) (lf 13893214411) (lf 3449251) (lf 120955675049996)) (node (lf 5973155865) (lf 999917878962077846) (lf 786439) (lf 107764756545596)) (node (lf 130304812916909) (lf 8389501029) (lf 94566322274348) (lf 130304812916909)) (node (lf 68723839311901) (lf 3260687) (lf 126451891093568) (lf 68723839311901))) (node (node (lf 10403029131) (lf 8707854107422429315212) (lf 3506559) (lf 7674638249566820237332)) (node (lf 51131384569877) (lf 69825498701911) (lf 8926494840) (lf 120960238452816)) (node (lf 8781505959233624260750) (lf 16040911055) (lf 95665028595758) (lf 8781505959233624260750)) (node (lf 17114325179) (lf 3260711) (lf 1035945568885276758) (lf 17114325179))) (node (node (lf 3288473613) (lf 8781650092566125265038) (lf 95666438012974) (lf 990895282852692028)) (node (lf 11208532131) (lf 57731139018789) (lf 524316) (lf 11208532131)) (node (lf 12819308711) (lf 7986798679) (lf 8322285620) (lf 12819308711)) (node (lf 13624729795) (lf 3211591) (lf 17046683760) (lf 13624729795))))) (node (node (node (node (lf 286731) (lf 98530627489893313900199942) (lf 3457359) (lf 8322416736)) (node (lf 10805715085) (lf 62127843434569) (lf 1089588) (lf 14765260892)) (node (lf 11745435815) (lf 57731273252903) (lf 13690830876) (lf 11745435815)) (node (lf 66524816023605) (lf 1040507) (lf 102262098100282) (lf 66524816023605))) (node (node (lf 1613957) (lf 7047028805) (lf 3285391) (lf 7674485122781442850828)) (node (lf 10256777027746147745798) (lf 14832672917) (lf 113258623959118) (lf 103365904662576)) (node (lf 12550774955) (lf 109412288176133264657432618) (lf 837764092583641132) (lf 12550774955)) (node (lf 68723839311931) (lf 3416479) (lf 14362001472) (lf 68723839311931))) (node (node (lf 1646725) (lf 1679437) (lf 3391869) (lf 7674584203072756809742)) (node (lf 14563942553) (lf 12691792317210438467608) (lf 17046741118) (lf 120958896275516)) (node (lf 8707709976289488437388) (lf 1957999) (lf 11677466670) (lf 8707709976289488437388)) (node (lf 12685099180) (lf 3277077) (lf 13691224140) (lf 12685099180))) (node (node (lf 774698310208405636) (lf 52232238784527) (lf 94566925991980) (lf 122055723565076)) (node (lf 14966595739) (lf 17114587343) (lf 95661001654300) (lf 14966595739)) (node (lf 62126769446959) (lf 62129454063665) (lf 102258876825652) (lf 62126769446959)) (node (lf 2089151) (lf 3424565) (lf 15435874400) (lf 2089151)))) (node (node (node (lf 1138821) (lf 127008023109831) (lf 3342681) (lf 139646433362020)) (node (lf 14027202705) (lf 114912791199944) (lf 139646903238708) (lf 96768029491236)) (node (lf 8486285992611741450374) (lf 130857454854342) (lf 113257214492700) (lf 8486285992611741450374)) (node (lf 12416516248) (lf 1711436586065559612) (lf 12483035194) (lf 12416516248))) (node (node (lf 581639) (lf 14027399367) (lf 3457393) (lf 7674584201973245181964)) (node (lf 14429642899) (lf 52232775721031) (lf 14362402902) (lf 114361021104176)) (node (lf 12550758563) (lf 1958059) (lf 837764097012875308) (lf 12550758563)) (node (lf 68723570860077) (lf 3260681) (lf 1015872) (lf 68723570860077))) (node (node (lf 1384601) (lf 51132458639373) (lf 3506557) (lf 8117414147233648443406)) (node (lf 12550627475) (lf 68725987057741) (lf 9060515936) (lf 8191246189211708604484)) (node (lf 26941189316623) (lf 7584210991) (lf 117659421818926) (lf 26941189316623)) (node (lf 1564735) (lf 3277079) (lf 139651802185806) (lf 1564735))) (node (node (lf 9961593089371192508422) (lf 100949364644900102929465358) (lf 95666437619758) (lf 8117414151631694954518)) (node (lf 14966841505) (lf 53332690018385) (lf 4295393308) (lf 14966841505)) (node (lf 97318457409680) (lf 974899) (lf 524340) (lf 97318457409680)) (node (lf 35738356228145) (lf 3350935) (lf 17046683744) (lf 35738356228145)))) (node (node (node (lf 7158066364012550996100) (lf 8486466157489772093574) (lf 3514795) (lf 936826794463068174)) (node (lf 10134659219) (lf 114912791167120) (lf 113258623778880) (lf 8191291207615796346916)) (node (lf 11342766245) (lf 62129454243941) (lf 917532) (lf 11342766245)) (node (lf 104466222637226) (lf 14093884496544902529086) (lf 139650460008506) (lf 104466222637226))) (node (node (lf 1630343) (lf 14564335817) (lf 3375481) (lf 7674737324360576057356)) (node (lf 5972893719) (lf 122610110881991) (lf 117656670568534) (lf 103366441533496)) (node (lf 90673421238059478307651620) (lf 8389533805) (lf 11543511084) (lf 90673421238059478307651620)) (node (lf 68723839311925) (lf 3162383) (lf 8322285632) (lf 68723839311925))) (node (node (lf 1006739467) (lf 8117504253868195217548) (lf 3408255) (lf 8191237152325639897102)) (node (lf 51129237069845) (lf 1810636) (lf 8926396516) (lf 127556503011396)) (node (lf 7010555477762724118670) (lf 8523735087) (lf 11677728814) (lf 7010555477762724118670)) (node (lf 69823216705583) (lf 3277083) (lf 14362214486) (lf 69823216705583))) (node (node (lf 1140973581) (lf 122609439662223) (lf 11678031918) (lf 8117414153830718210074)) (node (lf 999903581619536014) (lf 1585320401457348688) (lf 12482723868) (lf 999903581619536014)) (node (lf 33538661720085) (lf 8121147479) (lf 917556) (lf 33538661720085)) (node (lf 1597507) (lf 3547567) (lf 15436021862) (lf 1597507)))) (node (node (node (lf 565253) (lf 5973286983) (lf 3424615) (lf 936839988602601510)) (node (lf 10182728842672787832836) (lf 14832836757) (lf 112159112429644) (lf 103365233573926)) (node (lf 3154485291) (lf 128108541313192) (lf 8322285596) (lf 3154485291)) (node (lf 1548349) (lf 17114710206) (lf 1144016568390123578) (lf 1548349))) (node (node (lf 1253511) (lf 13758980291) (lf 3506553) (lf 122055186694156)) (node (lf 10805780631) (lf 122060220711062) (lf 1089636) (lf 108864268189756)) (node (lf 103915460010125) (lf 7315693613) (lf 94566322405420) (lf 103915460010125)) (node (lf 33538661785629) (lf 3326223) (lf 126452159529024) (lf 33538661785629))) (node (node (lf 1155085) (lf 8707854109071898083468) (lf 3539327) (lf 96766955749396)) (node (lf 10478164998020038606860) (lf 69825498701903) (lf 94561490010140) (lf 127557308317776)) (node (lf 1450033) (lf 16040911023) (lf 95665833902126) (lf 1450033)) (node (lf 12819325103) (lf 3440941) (lf 117656066457686) (lf 12819325103))) (node (node (lf 5435957261) (lf 8781650092016033906830) (lf 95666438078510) (lf 12617777212)) (node (lf 55528894341157) (lf 13134568226422340206660) (lf 6442975260) (lf 55528894341157)) (node (lf 12752191654) (lf 1693419988264484952) (lf 139646433230900) (lf 12752191654)) (node (lf 11953832472922519257092) (lf 3260743) (lf 1015928) (lf 11953832472922519257092))))) (node (node (node (node (lf 548875) (lf 98531217785703672605851654) (lf 3178833) (lf 139646433362016)) (node (lf 14026940557) (lf 62128917192783) (lf 8926265396) (lf 14899478622)) (node (lf 11745419427) (lf 108203214782563847118798918) (lf 112156629106716) (lf 11745419427)) (node (lf 66524279119913) (lf 1007675) (lf 102262903406650) (lf 66524279119913))) (node (node (lf 122887) (lf 5973352521) (lf 3375473) (lf 78074720927756)) (node (lf 1252047977019793414) (lf 1810581) (lf 113258624057422) (lf 104465416306736)) (node (lf 11745452195) (lf 1941707) (lf 94562295382060) (lf 11745452195)) (node (lf 33539064504365) (lf 3514795) (lf 117654187327552) (lf 33539064504365))) (node (node (lf 1253521) (lf 51132727140421) (lf 3416479) (lf 7674593210272011567118)) (node (lf 14564139161) (lf 14564384969) (lf 17046683655) (lf 122058407919676)) (node (lf 1433647) (lf 7584211047) (lf 95663954591790) (lf 1433647)) (node (lf 1548474) (lf 3162391) (lf 117661569302606) (lf 1548474))) (node (node (lf 918813498284261508) (lf 52232104501263) (lf 94566926385196) (lf 127553281785876)) (node (lf 10805764239) (lf 139652943757518) (lf 95661806960668) (lf 10805764239)) (node (lf 62126769446957) (lf 13577312605488510992464) (lf 12482723892) (lf 62126769446957)) (node (lf 17114325167) (lf 3309881) (lf 917600) (lf 17114325167)))) (node (node (node (lf 1335429) (lf 7896134315035445444742) (lf 3318163) (lf 1144040757645934694)) (node (lf 1543675923) (lf 941365585509941392) (lf 12483338298) (lf 103365099356196)) (node (lf 3288670247) (lf 130857454854310) (lf 14362001436) (lf 3288670247)) (node (lf 94905178124558541550665770) (lf 14020088513050138345532) (lf 126456320278586) (lf 94905178124558541550665770))) (node (node (lf 1171591) (lf 14564270279) (lf 3482023) (lf 96766418878476)) (node (lf 1761431) (lf 52232775720983) (lf 117654187327493) (lf 118759067680816)) (node (lf 12550758539) (lf 1663147) (lf 94564442964012) (lf 12550758539)) (node (lf 68723570860061) (lf 3326217) (lf 17046683712) (lf 68723570860061))) (node (node (lf 1646745) (lf 100344827939109294114947084) (lf 3539325) (lf 103363622961166)) (node (lf 12550627467) (lf 53332555702301) (lf 8926396512) (lf 8191291225207982391364)) (node (lf 34637904994319) (lf 8523735143) (lf 963865984212058158) (lf 34637904994319)) (node (lf 35738356244527) (lf 3293463) (lf 113258019946574) (lf 35738356244527))) (node (node (lf 13892968591) (lf 122609573945543) (lf 918829990421299246) (lf 103364159832086)) (node (lf 14966546583) (lf 53332555800657) (lf 426012) (lf 14966546583)) (node (lf 97318457376912) (lf 13651140118577370775602) (lf 8322023476) (lf 97318457376912)) (node (lf 35738222010417) (lf 3408193) (lf 15435874404) (lf 35738222010417)))) (node (node (node (lf 106501) (lf 1646665) (lf 3424613) (lf 936830092997951508)) (node (lf 10403094675) (lf 114912656949392) (lf 8926396480) (lf 122056797306916)) (node (lf 11879653543) (lf 66527500755045) (lf 1015836) (lf 11879653543)) (node (lf 104466222637210) (lf 14093884496544902398014) (lf 102262098362426) (lf 104466222637210))) (node (node (lf 598057) (lf 1663051) (lf 3408249) (lf 8191291194421656813580)) (node (lf 3825410069) (lf 122060287959190) (lf 117656670666838) (lf 122058139484216)) (node (lf 90673421238057828838834188) (lf 7584194637) (lf 139649520484396) (lf 90673421238057828838834188)) (node (lf 35738221912093) (lf 3211535) (lf 139646433230912) (lf 35738221912093))) (node (node (lf 1812045835) (lf 8707800064226900869260) (lf 3441023) (lf 122055320911886)) (node (lf 51129237069837) (lf 1826911) (lf 8926494820) (lf 114362497499206)) (node (lf 8781505959783715651726) (lf 7449731119) (lf 11677958190) (lf 8781505959783715651726)) (node (lf 12819325103) (lf 3490077) (lf 14362312790) (lf 12819325103))) (node (node (lf 3288473615) (lf 8191291231262545068174) (lf 95666437914670) (lf 103364428267546)) (node (lf 10805772432) (lf 827491) (lf 102261024309276) (lf 10805772432)) (node (lf 11363464596172608782372) (lf 8523800679) (lf 1015860) (lf 11363464596172608782372)) (node (lf 4765294659) (lf 3195205) (lf 983152) (lf 4765294659)))) (node (node (node (lf 1155205) (lf 7047028807) (lf 3457383) (lf 936849884207251512)) (node (lf 10182836929063844724740) (lf 14564237461) (lf 112159112527948) (lf 8191291208715307974694)) (node (lf 3959791659) (lf 15638003880) (lf 139646433361948) (lf 3959791659)) (node (lf 35738222026805) (lf 17114579134) (lf 13690830912) (lf 35738222026805))) (node (node (lf 1187973) (lf 13758980235) (lf 3187075) (lf 127552744914956)) (node (lf 10805780629) (lf 1777753) (lf 1089648) (lf 114361826410556)) (node (lf 6936768500368374268044) (lf 8389501005) (lf 11677368366) (lf 6936768500368374268044)) (node (lf 68723570810925) (lf 3178773) (lf 8322416704) (lf 68723570810925))) (node (node (lf 80999653353768227677749252) (lf 1695823) (lf 1089564) (lf 103364025614356)) (node (lf 10805797015) (lf 69825364418639) (lf 837764092583575580) (lf 122060555403356)) (node (lf 26941189365801) (lf 17114718415) (lf 1144009971320225838) (lf 26941189365801)) (node (lf 17114325179) (lf 3457325) (lf 1144031961552781398) (lf 17114325179))) (node (node (lf 5436219409) (lf 1712209) (lf 95666438111278) (lf 13288865862)) (node (lf 774711505958748292) (lf 13134568226422340206628) (lf 8322023452) (lf 774711505958748292)) (node (lf 12752191638) (lf 1693419988264484920) (lf 139646433361972) (lf 12752191638)) (node (lf 918844288368394372) (lf 3342663) (lf 17046683768) (lf 918844288368394372))))) (node (node (node (node (lf 286739) (lf 127007486173379) (lf 3178841) (lf 139646433460320)) (node (lf 11879587985) (lf 62128917192781) (lf 8926396468) (lf 15570567272)) (node (lf 15503515811) (lf 108203214782563847118798886) (lf 13825064988) (lf 15503515811)) (node (lf 66524279119897) (lf 1711436586065690716) (lf 117660227125306) (lf 66524279119897))) (node (node (lf 188423) (lf 7047094345) (lf 3408241) (lf 7674512144379207122956)) (node (lf 1252047976952643590) (lf 120960776175764) (lf 113258624155726) (lf 107763951239216)) (node (lf 12550791339) (lf 1941675) (lf 94566321913900) (lf 12550791339)) (node (lf 33539064504349) (lf 3547567) (lf 786496) (lf 33539064504349))) (node (node (lf 1384593) (lf 44535388872717) (lf 3441021) (lf 96766553096206)) (node (lf 1269787) (lf 119311374549144) (lf 17046757502) (lf 120959030493246)) (node (lf 26941189349415) (lf 8523751535) (lf 95665028333614) (lf 26941189349415)) (node (lf 12685099180) (lf 3211543) (lf 13825212494) (lf 12685099180))) (node (node (lf 1171471) (lf 100949364644900102929465414) (lf 94566926483500) (lf 10738647062)) (node (lf 14966595735) (lf 53332690051161) (lf 11677319196) (lf 14966595735)) (node (lf 91880723694654925561987088) (lf 13577312605488510992432) (lf 102261024309300) (lf 91880723694654925561987088)) (node (lf 35738356260921) (lf 3359035) (lf 983136) (lf 35738356260921)))) (node (node (node (lf 1597573) (lf 8486430125394151096454) (lf 3408225) (lf 1144040757646032998)) (node (lf 1812111379) (lf 941365585509941392) (lf 102263507779642) (lf 7674701308757696561188)) (node (lf 3825541159) (lf 130857387475110) (lf 786460) (lf 3825541159)) (node (lf 94905178115550791936065562) (lf 2089087) (lf 12483166266) (lf 94905178115550791936065562))) (node (node (lf 1237127) (lf 14027399365) (lf 3424627) (lf 103363488743436)) (node (lf 1677910037) (lf 48934106488855) (lf 117654187327495) (lf 120958090969136)) (node (lf 1417261) (lf 130857723052202) (lf 94566322012204) (lf 1417261)) (node (lf 35738221977645) (lf 3195149) (lf 126450683084864) (lf 35738221977645))) (node (node (lf 1646761) (lf 114912724033677) (lf 3359103) (lf 7305793436785970806798)) (node (lf 15944730714125) (lf 68725987057693) (lf 8926494816) (lf 114362363281476)) (node (lf 34637770743823) (lf 7449927759) (lf 8486466139891008454702) (lf 34637770743823)) (node (lf 69823350956091) (lf 3326231) (lf 14362083414) (lf 69823350956091))) (node (node (lf 7600842263877932630150) (lf 122609439695047) (lf 927837189676056622) (lf 122055857782806)) (node (lf 14966546575) (lf 12986944728738600517712) (lf 6442876956) (lf 14966546575)) (node (lf 3959857203) (lf 8523817079) (lf 14362001460) (lf 3959857203)) (node (lf 1441187619047702576) (lf 3473729) (lf 17046683748) (lf 1441187619047702576)))) (node (node (node (lf 172037) (lf 4899528773) (lf 3457381) (lf 936838889090973732)) (node (lf 84672462880915) (lf 5839151171) (lf 8926494784) (lf 127554355527716)) (node (lf 12416524455) (lf 66528037642343) (lf 17046683676) (lf 12416524455)) (node (lf 855787295844155546) (lf 14093884496544365527102) (lf 102262903668794) (lf 855787295844155546))) (node (node (lf 79791760605869320014184452) (lf 5302231115) (lf 3424633) (lf 114358605185036)) (node (lf 5972893717) (lf 118761685827734) (lf 1089632) (lf 104466221613116)) (node (lf 103915728511117) (lf 7584194605) (lf 94565516967980) (lf 103915728511117)) (node (lf 68723839311917) (lf 3244303) (lf 126451354222656) (lf 68723839311917))) (node (node (lf 1812062219) (lf 8707854109071898132620) (lf 3473791) (lf 10738630676)) (node (lf 51129237020685) (lf 53332690001999) (lf 8926494832) (lf 127556637229126)) (node (lf 8781505959783715618958) (lf 17114718439) (lf 139649654702126) (lf 8781505959783715618958)) (node (lf 1564859) (lf 3227943) (lf 139652339056726) (lf 1564859))) (node (node (lf 5435957263) (lf 8781650092566125297806) (lf 1035923580733145134) (lf 11812470832)) (node (lf 1335331) (lf 843875) (lf 102262634922012) (lf 1335331)) (node (lf 11363464594523139899412) (lf 8523800663) (lf 17046683700) (lf 11363464594523139899412)) (node (lf 13356277955) (lf 3342661) (lf 1015920) (lf 13356277955)))) (node (node (node (lf 1220741) (lf 5436416069) (lf 3359083) (lf 936853182742134846)) (node (lf 83572884127876) (lf 1777813) (lf 963883578881130574) (lf 7674674293757002055728)) (node (lf 3959808043) (lf 892971) (lf 783720899605282860) (lf 3959808043)) (node (lf 35738222026797) (lf 140203706269886) (lf 13825065024) (lf 35738222026797))) (node (node (lf 1253509) (lf 13893198019) (lf 3219847) (lf 7674512145478718750734)) (node (lf 12416393365) (lf 66526963769431) (lf 1089656) (lf 118759872987196)) (node (lf 8707655931444491223180) (lf 8389500973) (lf 837765195719196718) (lf 8707655931444491223180)) (node (lf 68723570810909) (lf 3195157) (lf 117661435084876) (lf 68723570810909))) (node (node (lf 81000833945388945089052676) (lf 52232238784583) (lf 1105948) (lf 7674728321559367811092)) (node (lf 10805797007) (lf 14967038159) (lf 94562295316508) (lf 10805797007)) (node (lf 35737416622125) (lf 17114718383) (lf 1035923579323858990) (lf 35737416622125)) (node (lf 1564847) (lf 3522861) (lf 117656066588758) (lf 1564847))) (node (node (lf 10805715087) (lf 53331750412365) (lf 8926003252) (lf 13959954512)) (node (lf 1368103) (lf 13134568224772871192612) (lf 927853678659469340) (lf 1368103)) (node (lf 12752044182) (lf 1693419988264353848) (lf 12482773050) (lf 12752044182)) (node (lf 1630279) (lf 3457357) (lf 17046683772) (lf 1630279))))))
set_option maxRecDepth 524288 in
private def p11520 : Prog := (q (q (ReplayFast.packedGroup 6 0x10323aac05700d11d4e057870d811a02821e1c70d0786026a3a8c021003a0502395c04d0e551d3e05e80f48e9b0f2c0514047808e01140c5404f809a013c0c5474b8146101c161474980e61c323a3c22f010a093c14a4251810a09423a2c04701e9022e045829286bb0d74171839e8e870d1c1b786f88e83161c16c858a87570eac16140fd81f203f239fc12b03251cf605e809e8e77021c22143d387720f4a182c41307210bde17b8304866f10ac37f83368e7311241fe83648e6f0c641bd473586fa10a61fb8428866f0cdc0b283668e67078c1cf4529823a0632271c4e30aa51396294845482030c6408044e386660e1c16784e306b61392398c3fd06cd1cbe0d483888777035438e427984720d84090425b87c20eea04ec08d0139094e12d832504a509d613a82788e5b0d5c1cf43b180360fac1d8425184a20a52340c04b0d01001e050800700511cae02480f48e530bac355412186820482393c08702da012c07a472583c60e721f7c08308850d6e19981b307110c361ad8109061907c60f8836707fa0fba391c08d01351c8604d86e704091c7e04780cf01351c76029806b00be0ed61d783b48e37011414644df89be0eda38cc6f90dca063238bc56d0a5e06942c2452987ee0df21b5c36b0319148e04880a089e3015c03544df8792028226ec3f708a906be0d7819d034a069c26f41af835e13740d88528835f06ec0d784f083571c5c0d581a30366148a38ac1b709d51c460df81b309bd1bbe09181968ddb1bd41c646e7877e0f1a1ccc353073111460ec84510abd0e6e0cb832b07351a06022816c8b7b075409381988ac304240bf455f83b20e6a228c32b03310bf607d82fc887f06a417d441f86be107a090c121065d10e60dc867a867f0cfc21c443b86a6157a21cc1bd071910de0df838a886b0e9421d4433808a0a52218c361065d10b619c838688570cfc0db838888470afc1784419862207fc18544138dea0e22206c1f70419102e33f867d04c219021fdc3fb0865100e340867d055e199a18dc3a308690c5618a837c8233046418d4395817e027a004c00907690de61658329867a0e1a13ac32904e90c161bc8710835706dc0d542fb870a100a102c0270e2907ee17b830482030bd417d401b803607ea030c01500c1017600a805c80bf005402f40a3804e028a053c027014d029601380a48143009c050409d802e0272034c02500d101ae012806a805300a4080409b802e026a015c02b0409080e015820287070e0c1ca430785ee0c1a1fdc45108310f6621183d88773108c1dc43f388460fea1ebc43107ad0f2621883c8878310c41e043df87e60f7a1eac41307a90c8e216832287fb10b421543f7887210da1f1c43907c50fae1f583f687eb0fac20543e187d60ff21d6c40d07c1002621f8008874310fc1fa4037875a00da004c3a1001106361c2818c831f0e140c7438787020e1a1c6c38107190e661c1839885fb0bd417e41f9806607e22a4c0330dd9076e1b081da84df00cc1374095803e025222dc01f08b5018e02c8062821700c4085421180660842107c033041d0836019820c842700cc1094065803a019204fc01f013d01be016806e81fb008407e41fd804607f229dc3810dcd148629d85210a920584297452182c60594290453b8b7a15840af853a83f307e410746e3867603ec099468d83ae1c1215cc033057109ae11b827f04d5110e06180f48727047c0e98392881f103c221439386a60e041c9443d86720e261c0838887bb10b41ee44158d1a19740b886b287170e041c54403823e1b8a1c9c3890dde0e4a1f6c42d080507be1f681ee87b703ec17a833b02be046c0d782fd0266105421c83da882f10b420b4305869a0c12203c407078b10f41e24717835614a40d48524835706ac0de8562877f10fc1df4715811a028a2e5c5c705ba173a2e2c5d705ae172a293c2d905b61712217c1b1036a149a1b6c439085e0db2265c5d505b20b742e643af887e0eba264c4c909960142204c08901e90eae01b83ab0811113e06080f481030204028441d86ae0e6a1f3c42d08390e4e22783e707060e4c1b5818c888b0a44220440f888a103a389c375069a0e42388c20106091c3e0db815f03dd0f4621e83d08e1b0eac01b43e5881a0f92210c34707210c8e210832287470e8c221470b85020da213bc06d04ed0e5e1c183968e130a1c1794411888611141f643a5874a1042383c1d7033105ae0eb819482d305ac02381688e0b02b40bf4241848208fc009470387060e1c37a870187060dd41a6839286130bdc18446fd84721bf220fc1e107350ea61d4841f064508f609186f2847708f411d80128837106c22a43ff885a0ffa37fc443088a109a37ec3410dd51bee1a386f987060e4a0edc06d024e076c0aa46f7815a05f237ac6ef089d106e21c841a8de7075c0c9439187060e42378c0c503151bbe22884408757108c1d546ed83ee083a137c26f03f20832375c123065d1ba61ac8239065d025604a80bf013d1a1e115826d05250d8e34383630cfd018e09d806288b7025404f4063803a018a13dc36104f50a4622883e685170a2c024829085ff0bd419d82fe87e30f2421883b6874f116c0f783a707e11b9e19f81bd07111b9622983e9888a0fa2371c16f03191016093819285ff03ec17f43b3876610f420246e183060dfa36fc451089d) (q (ReplayFast.packedGroup 6 0x35c0aac4bf097a0c6425d40d7897e00840208043063a1a5c00f866502aa0dbc17a84d709a60ce406b848685eb008434b801f0cca13040aa836f0666079c23f80d782e605c406b415582aa130a15fc2f506d905561858331007e007c011804301560b1c15382c9096e12fc1cf82d501560d0c25184b1057e05542694343885a112c1d283430846127a1a1c42d08920ff419c842909790cc626784a709b202ac25a82bf06e6135c19884d4865f0ccc1c6405d80a601cc02e873686370ccc3814315819616f2012c015004a1d22184c3090d9a0984365430984ca098c36442b783ea080a014c0290141082604783c283f3024439f41f781120a4a01dc03b01e907c62e382cf0b91066629385ca80bb0ed402e419187a603220bac5150596140a096c2cd059e170a095c5cf0a1a0b3c2ea4117817a102207fc3670dfe1bea06bc31b06f902fe0b781a902e9025e34681d70dee045c05f80970315033606b8656812f0ca40eb86f70d1a02b40628097019a032c10440bf83ae0e7405f85ad02561a340eb86f7022e03fc05686f1056a0adc16a81ff025902061198080825702fc2db81d70d1a1bdc08b8539033602fc0c080ad0b7216ec1b7834706661bec3b6844705aa0fdc1bf82bd056902fe194868d03ae1bdc08b818101fe02b41b5804d008a030406280bf012e033406582090a7211340cd819103ee0a9c15b82b503920b4c0ff82d505be04641a081f9065e1a1c1a1812b025a17cc2f884e5063217b2096c71308360c22095c5fd02561834304860f06660d8c18c81f082570dc41fd86110afa0c54305409783ae1bdc05f80c506521a3408b80ad033204ac04b812d0411035e06b86288413041c10482b6889b0b8415a436b8d1a075c37b811703150d760e881630d4904ae2de812b021506561ae819486a30724202432983ae1a3437b8117007e062a13dc1a3071907b619e83170e720ca2081c351020507a613b873304f5079e199834706de0dac0f681e703d211320f6c36b06660d1c1b787430abe115c0f6873086d70ccc1b583888a9306fc37d42718ba60b642f241fd8492098c38841f7856a0adc2a481f7039207140fe82710df91dbe019876e8f03011c22747338456084217ec41705f91c3e20e810a8df70ccc1c44321839e0c82095c12b03311b8e084877888571b7c37d441188561044387431b86360e221c1c1a3039e104a1b5c34706de1124223844107fa0fdc36f836706fa07ac3a14079826a01e40994321872e0e0c190836a86270d1c1cb42f786260bda105c0ad04151b861ab873289cb0dbc2728064884311241fe86e287af08b410843a7857e1b82177c2d906ee108213ac1d1074d0556142833305de103c1c3410386de0e42079c0ad05be01b40ef80f302aa0f5c08182b501860144116823304e90f5e0ef870482ab01b41b08089010e0552003c3c907ae001a39bc05300d110c605e845a86eb049c218430986ea0c2217ec33b05f910a618c878084f701b413d433186620c6439b84290f030d2414283648e170cd43854771850a0da23a5c34706c91cfe059874a85770c5c17b420b84160aea38cc1ad09f518061998386883308dc1b2841904cd01961b7842080b30164032455982de05da08fc1d306a6047c38c415584ee0cb40aa43a986aa08dc1d44309869a0c2229cc4050e7e042a270c3190c0106de0db85390372138229bc53702be156239ac1b90342165a28fc083089d146e28f85790362146a0dbc1b7036a146a27ac1df0e6913be27781b909e90186029807300c10e76170839c89df06740d084ee8a3f06e40d984ee86bb1dc40cc416582ca058c28f430b83ca0d720f0c357061502ae1af82e103c1025e05580968eff1c1c0b58771824607220cbc1c9032d0f660188033061d00a601483d907950d161a28770860f0d1418b8371060d1dde18b837106f915860918776864b077c2b0417b821205ea0a0c325065a05023bec021003a04f21cfc35f03c307841cf470b86921c2a3b8c31706cd10160ea8404841300cc104801287f70dc41a28317060e0fec1be427786c209da39ac109061a05ec188818106f91b8e1a587708abf13943a1432b8abe0cac3bb41938246064a1d3c35302c60e9c1cb444d8e6a0d9a1efc6e307be1132209c4130df111163978445087d14a60b781a50a511dc619987708edb0dbc182475780ee1d5a1ddc07307751d8603b876c8ebf01dc3b0471d80ee1d7a388c0730e390d3e0de871082030cc408042f7869e0bda102c0af040907ee1ba81fa8ef7078c1ae440d845210322a4c2290a911de61b0806d02b11dde0ec81928eeb0224221443d84ba13c218ac1b3030610f418d83148ee71bfc1b4477182c60d9a0abc4f10122137a0a9c1570656054a3b1c3330e5d132e26586068e1b02343864745843e07d412f87628e4702bc391404b80961d123b7c22d00a11db602b87608eaf09241dd43b1848e0ec43ab41438796028209ec13d064e050a3b5c4df0ea90a36061875c80cb020c032424f849e0a323abc07b048e017a1f2c3e507991c3605787570e191da6039824704c61c723b3c05300e601aa3b2c22d04191d8e15882028227054403440fd822603f23b0c26100d50f0e00b83c28ebf014c12380608ebb007404180508eb7085c0fa820300360e841fc4759833a073417d47578dce026a139c22904e6) (ReplayFast.packedGroup 6 0x3261e880c8831f198c0c786b48333143c28382db0a2d000e02b8002831f05c434a418d859e15520c5c1ab0e2d062603b807d0c8d05fe19987730df505d6076817c82b319b40ab867481a30d040ac829904a9033e06780d10c5d052e0bf814a800301d400040cd819a1a0a058c197038d02060408174800302c40004183864e0a520bfc1a1037206d4295417582ea143a040c12d01020b442e04179837e06c40d38584818b031402782c682ef069c0df85848263116c0ca81c4824b04c40e2410d821a049414284fe82b30d0412b414982b20ef2098c1d902f90176098814900b905b60b685e682e7087c1d84031806201420b7c16f0db6087436a416f844e086436b416d862e138207fc33301fd0596019822900a105860b2852d02c215120adc2cf0a2d05661e2875282ab09843b0825b0169053e057875307ca06220a5c1af09d2136c0cf84ea8003052c000406f8432097c03741478166055a0a0c141028e18e41228630828f091c12486d082831b3c31b824b0db104fe32382610d5104f60ad862c801700b40054135844a07e2015c2610ec2096c0154085810a08bc12741298a6614d416c8530824b0a1c13f850a821b146428282810a1104260cc85c50bd50416179840f071903ee0268432815307a40ef832d01f604143bc406982de0afa021c2d90bd1004e084801280530d341a3843a800f06a4021400381220322000c10d000e0edc0348001000600a2009c359061e081c03681df02b204a4092801301520c92099c1d30731049e1698620823b0ccc37682ee802f006400b81a90ab1020609685e88017002c040411b80161dba07dc00b048103ce005823a8027002c009405180160142078c00b01e5035e20f870e814302c405040bf84c60ba414483b30ecd0036112800c80830d7c02040b5842e0ada051c1d5024d01e6039873680df02bc04682b1000a1d32006c2eb001900fe01f81c1037206fc292404387460fa40b7872f063e0632020c1e3024a04140ac839f01e205fa01fc34f0e2a136a002c3b907e601ac0028202807b0d241fe83ed05021062011c07d075500860d2811d02de03ec19d8449088e110420b83dd07c60a4417f813300f204d405f8177031e088c08880cf016a082200fc2210035007605980a2801b02dc15682c3080e0812005c1550016046c006801f0936125400e846507b6134a00fc00d0016046c1a5801f092e1244199801d08c606f40b080fe803f0034005811b001e127400e846707b6135200ec0d7007a01040b6813f04a5003e210835a801b035c005825908fa11e4237846d08d60d2419b8461027e071409e400b84b2002c249825901ae002c23784a50696129c19e811b06b6058c22483fd06d20a1c250400b81ae00fc23c8281069211f419e8237007a010c12c8243051e060c08d800d0042010400582d5003e007422483ed07fa099c1b281ff0622003c0f0810b08ee0c0c344401f80461b3a005c1830dc2002a00ec33d07120e1c1258268801f035c17c84748017035c01f847905020d2423e833d023600f4021825904860a3c005806f003e0074006800f0042008c020810b041e11dc0a0814702e6099431a86610d261a74125814e82e7035c01f847905020d2423e833d023600f4021825904860a3c005806f003e0084321863f02f219140a7c173071a0c0c39c414781ae11f400e8633049607b423d403f897a00f4021825904860a3c0c1800b01ae01bc0108281028e00fc30b86190c86053c0f1868e829f0cd40a6814f0e160ea4212403f807e035c01e801f008205b424b81630cb100fe08d80d7007a01040b8803f02da125c0b1869e807f00fc020818a828f0a0419a803d00860964121828f0236007c01080230702051c1c4838704d2092c34881730cbd09a600f801d0042189c0b9862a82f3007401186510496188a0a3c281066a0d5411b803d00860964121828f0306002c06b806f02360034020844908820fb41fe836906ca0c440bc82690c2607fc1d481e1028e042c322417985020cd400f8021029a05240a583a90c36187c30a861702f205c430e4295865a095212cc77b0305046e08d848b0ef6121c06b846908fe058c01e804102da010c240848505260a143554253838a1df20c1c11b0985050618486510ca6097c327411b8236135c14a814102c6125a0adc0cf0ce105060a0811b09b200fc02084970912062c0c186a08283035c01e804102d9047e0b7811e827b0d04199801d0042008c09e814102b6096412a82c904fa1dcc300413f81ae00f400e802100820d04091816d027d046e25b811b06660a5422e8253091a06b41c9429581ae11ca129c25308821b7c08d82ef065212a2129c2530592180408d4253823600fc01e80410086094c1218295063a0bd419883390bcd0cc616582870db1094e24c811b068e007401180410086094c13e831d09060554198433986321322198c333003e00841b286650d2e109c0b9815f87461bea08dc48701ae11e41a9811b099a0de422086df05220cc4247809709660ddc1a1411b8236126c24384650682134c19c836302be0dbc2fa436381ae11e40e8849482bf035c23c8353088a104c247819b02461d4208dc0d708f2121c24a811b036614ec0af83df09a50d0e16c83908663074c21f430b839e14a217ac01d004618f436982470db5049e09386e281af))) (q (ReplayFast.packedGroup 6 0x164c2ff843708820a443ac855700420b4c361402184f2008202dc017038a004c011803d036217fc21b844b074a0bc417982c100b6097403082d30d8219e407480e301ce192c339866b00ee055a030c0170026008c2ff803d086e11041488061038a06c42ab867b0eb21c9c2cd81630d45018600b8013004607140d885ff007a10dc22583a500b60bcc178823904fa09dc036825d0582071433d864d01c6039c03b815880b706c405c404381c619d2011c043004615ba021c0170026008c0408043037204742b94043804615d2014c1a1037215a2011c017002606c401181c901f6008c00b801300520b5416c8129021212ac2ea853b033e11042a5829100360c2c3a04029802e008c0e481b1002600a402182cf086e112c1d283d505e609f40b586f3018e0c9c19680db00b6095c15082548087005c0098023039200a40d88405008500a60d88029059e10dc22086df05220c842c382cf036204742c7402983621b1433d80eb0d6e073c2c840238026008c096802905b217542df82d304e21a0c05483308053004c01180cd024604b416981ff0d06038c3834023819a048c00b8013068200a416c81090baa04ac01186e90a96174413881d1063500a600b81b10682090c0668123005204ac03080230dd2028c21b84410dbe075438981d10a9d028e2a882750bbd00a600b80130682090c066812306ee03fc051810100461ba4014839108a60e8c0d585fa8203005c0d880cd00c3048c17280b90d0a1c1c09780cb01be037439e86550cde198c3a983c7075e018431d813b0a3e063a07fc377059e06bc177845507ee0e9c2fd40cd802e07140d88013019a03ee169812d0d85033600b81b1002e0714009867b017209e439386a3019a174c0b1854a819b19ec16c86c501d61adc0e881cf0352063408e854081730b94103403b807200ea054c0fb0811028e1d384350845005e2b585a30b56005c00985a9037e0b3c16b8333050a041200bc59f0ef6005a040c2cf0ae900de16785aa802f168c00b80130b5a062c01b85aa808705a429086a2806f0b3c08e85a8802f005c0cd80370ada08f40bb4037833606fc0d6823d0ac5005e00985ad05b20ddc021803704f2005a01bc34105b20ddc11c812306ea1ba4014839108a60e8c2d582cf006d005e2bf80170a8501a62b181ad0ad9010e2d185ad002616a416c81bb05de11641d287090b39008601e85930bfe14d42bb84c5067e00842f7403d859e17fa00dc0a303ae065406581db06c2101405481c9047e04e4375400f8036003a01bc437065e15ca00bc0170ad5006e18c85ee802f069c09940138a1e17942f4801b0bce004c00b83330ef600dc1c4819b03821584299403788920f9c081401b8026005c0ee841c802f004c2f3819d002e17942f480130ef6067437d8571088e010c1fb84f506e6173a00bc5e703c61dec2f285e90aa615c42c586fb088e0f8c22483fd07ce0d2c19980170b9e12e408185c706e61cb41ab82d5007a02e40c38185010203fc1b2807d050600dc1f585e106e6112420b844700d2040414b801a81731bec22383f706fa020618c85e08087152422483e70b9e171c2f182f70bc1004e28780130bd5008e11c83748027004c02183510045010e00981b7039205a40b086a28027173c011812303ae064c2d3851b0086179c04082c90bca02e413c810903e2019422b845307ce0e8c15d86fb0026178a05cc55306ba1a04393813702620332040c5e70682146c04081bd03c20424374816c8103146c0408279021207b42f240818bd217942b8800f0aa5010e1bb802303ae169c28d808105a61b1c0e885e7037a154c0f08043021202e405185e2807b0cd401e41038b9e178c15d85c68027181c2ed837709a2004c26585cd0206137427a40238046043c0ef86070c0a0ccc2cc81cb0aba11142bd410f8046072c08785950b12165c1a3837703b21be2087c5e90bca06b401181cb06660e4c0ef854d09c60ddc2158440804717ac2f2811f0bce008c2cb858d062e079c2c040b986660d1c37d83050892111c1f383f702f5008e2f4811f0bce074c19981ad0712112422383e707fa0fdc0c084ad095e176418b8777060e0d140fd874b06f6043c05c821b004506060d683330712111c1fb844907ce0d1c18283830b5e05ee18b81fb05560dea08fc5e50bce047c2cb820f06660d1c0da876c823f179c104820f09a2074c2bc811f0ab60c340098311099613940c0817a8413179c0d68333068e0e4c0e9838304120d641ec80130aa50826199834704121db20ecc453074615242b341d386de07620dec5eb037a176c0f68602837b0e2c22086df00ca17920b0c161037904ce0e9813305f5085e0e2867a841f1cd42d981ad0b0107b61bb8347072207b42f442098b4a16d416e85a0840f042436241ff85a6020436e41ed86661bb20f4c05500ae1892001c00307a613c20f0c2710c0907661b985dc83ab00a41cb41bb89f20b342ce4069870a01a20c5c03f09fa14bc0dd856c8297052c0c541c7809a1c6a0dbc1b70b6614b40e084fa837b14dc2d841b58e8216620cec19d09de1c642c0419d8b2e15e40ce85b2835f0b3c2fb41ab859e10da0d4c1a9039e074c2a341a98b06074429f41338dca04ca010c44900420bf20d2c3c9040900ae10c802a827b04f432d4005840a00141e5419f83a2104204ec0af0139) (q (ReplayFast.packedGroup 6 0x1aa411586ab03121daa006c0490885002600186b101d2191c07186710096002c356800902160c040088233046208b400640118186001415482c68013002c35680c3000a0aa4030866900061ac40718671012203a43238027002203dc07c868b0032041c1eb86a9058e015c11982310d561a9c3b081f50011003635486ab0d4e07d4015400b80061ac4071867100c219a404880b30286001415480610cd20abc35480030d62038c33880e900960ee4006872b01d6002c06b82e4801b191c12e826d09e20624355400b8022041c108400580061ac4071867100c219a404880050d5a00741e583b901d2191c00586ab031203ac35280570eaa051400682e1026a01ac14280970352000428e400d80061ac4071867100c219a404880050d5a00741e3800b0d5604d4074864707960ee402b818900d609fc12e87610d520e84027872b0d4e1ab410681f3003d002e00186b101c619c400280450d59001600186b101c603ac35280e90c8e012c0618023000a022402880310d32054c00a400580061ac407180e9004619c407580610cd2012c355800500660acc146826f0c5a002c3538247007a03440c181970162052c351400b8566013c14e83b7034a196a002c0030d6203a4355818900c219a407186470d52016c03b8219000a00da001c0610cd2012c00686ad0186005c33880910006191c016807f0016046c02886ab0d5208c415886a70e8a0f841e780a68007005c338800d0d5a030c03086690096008415482b10d5200cc116811b051a01c404480130d560ba416b86af00060a6c09e402180ce005c00686ad0042008e1198231045a016a010c0610cd2005c338800d0d5a030c025802100a20a343ba80710c5a1aac13184f10eae0edc35783c9040a01b2010c01700c219a43388091006600e4354826500420f2c03d844f0d4100861dc83f30ece1d8405a80750c59005e00686ad0186012c06f8647002e1aac13180210cb60a6c357829d009a0ba43538013043e0aa416280230eb618b435480330eb9008606f8647002e1aac1318189001a1ab40308669009602bc046806f0d5200cc116828d0c5a137c3b3401781c21a9406f8647001a1ab406180610cd2012c0448233023600c402886a90d32054c158801582a21c14238400d80c219a415680630ce2037c3238015017a196c102800d078e0f2c35583af0772005c010862c802f014c039876704ba071c121800100bd0056395803b00c619c40308669055a02cc013804b005e00d407a875d022e01c431686ab002a005a031c0610cd20ab403186ab008b01843348091003a0f1c1df80c70e56045c034804480c70ab41758134806b00d40308669055a02cc01780a5079e0fd408b8729058500be07086a501be191c0308669055a0af416a804b0cb6023400686ab0112018c0288031005e1a640a9815108e101ee03080a10cd101de354813f04be03a4358404b809619da03ac6ab0e8e1a9a036c29b0cb501a6338865b01a604f412886ae80c7196c10a8233045e08ac35686a70d5202dc0fa82650556080c1fc83bf0002026a030c0e50c8e02ec07a80610cb6037433880e70d6201c404180890c5a04f4355826303fa1da427886af0d4e0edc14c83c10d5a02dc38f4061812602ec04f4059832201aa026c24304920132027c273081a191c0c4843c809b016431640458e46196a01bc29d0cb5008602682510d5e0b2406086a1017619a404c82bd008a013c01082af0d5209b404282a6804300dc01080d301b205c433886a300c61a2a027c2bd0d620b9c15a801280430084102402f805e0ae2023c2e1002500fe000850e807b00042804037816602343904029839e13ca011c24900f602fa010c6e70139006e01b85a6801f1b0c35f82ed0d7900060118781007a008c00d8001001e1cec15a401b801e00a400782df00020aa40118727010e1cac07180e901d6051407a808b004202f432e866d0c9a1af433a820500ee0182000c03f001e011c0278023001e0aa435986a30222006c06e80e10862037c33686b70cba19340f58205029e01d4000814d079a105434d83ad01fa04bc0b3401b801e02b415a83ef053e006a027c0230e56003c16f80e301d2039c07581f70052008433a866d0c9a1acc35186b7009e02440a680a100c30fc43aa4023801e00fc023867a80430084377802280b71aac35486470d4e0554338404f80ea01f4324401785d6005a023c097004100fe014800e807b02b40074029812e0712011c18b007e10ba010c179005201a200bc2250755003e0078725002e011c00781c503ba008c228802101da032c1ca8667007a195a00bc047002e008c21c8574808f003c3928047038a003c0718450808f003c39280170046003c07180eb073600a42b286b7039a107c29e403d82920272011c00f0e4a008c00b800f036200f40768047024a19ea023c017001e06c4011805b007a03b407782e3008e013c0628095083a084c08c82930cfa100c0b786670cae190433f840b00ee001202dc1dd042d00f60118017036219ec3bf81c48047039c07580228037006c33a40238f0205f2010c1750efd006e067865c801f008c2bb80230bae005c0098023004200f416a85c50bf2131c2ff801b0aae003c2fe403d8026008c01e805b086e112c1d284230bf9016e01185fe8043005c0098023007a06c40e2805b0b8a) (ReplayFast.packedGroup 5 0x800909f21454001800509da005c28b40058656072400380050002139c1af8121062a010400640078ef6000400c4005800a00240b1801a800b003c01f877b001200041a580050016001c1428506800b0004199860108920ff40028506801f000428a4007800e05fa004c0010a25001e0d981b909d9000e27c85150a1e144c2798003001e056c0e78009000e114a007c00309e60ccc0078014800f001c2764003803a000c279877b0a0e00441a4828509ce02ac2868013003e10041d1876309d9007e1af8121046a07941338201083a144200ec77b0031000e0e1814b0005006e00084f88033140c00c851280270b5c283400f80121bd413d40038002000c32e801b0e1a19b2001c67b0042003c33d801b0cda004c33a801d00e2021c03f808300061934317801f0d7e02cc112802304ba098435d840d0d72009c1e383cb075e0ee4012871d02ba1d52013c0130cea007c35f801b0cda02cc29140238036051c336401f802619d433d801d00fe020c0f4862f0c9a09f4007829d05361ae40a086c30776035412e826102e61aec0f98764803b1d3c33d40138cf6038c00e86c30d8a0ba40078012803b19ec007829b0d7e038c00982eb0d89003e33d84310cea0a9400d866d0122007435c829f0d7e0884154867b0e7e045c007401d853a0a8c00e86c50d7e1b0c173803e803b007c31786bf055219ec021801b0cda024402a801d07960ee433d80bd01d203ac32686b700e601e4089814d0d361a8c04381150062059411786bb0ebe1af200fc6bf003e008c154867b003619b40fc804280470a8c00782df0109007e11287470d79006e33d80ad01ba19d400f80e50c9a006c000865d011e1afc05b8057013603241de401b80361b1400f86bf00260bac010c1170d79007e056801b01ba039400f829f0cb9007e1f78675011e193402b86c50c5e033c039850f0a1a0b5c02c401b81ce19ea00cc0190a2a145c27c801709d90066121828b0e4a141c00c8515008e0e0416a824305960de42248127046e0d2419a83ff07da0ff4191824d04d6017400240198486043200bc35b0dea00261a38019001214341bb801680130d1c00d8009072e007c16a820a80130744004401f8e02144200dc01b00ca0c4c0e784f680370e3c0cc4019812e1434177850e802f00a437c40158002145a008c1a3039a058c0f781a302bd0026273800901e1003600480f28017006c27c40098002117a002c3490ee1000e33b80030d6203a407586470d4a001434c815302a200042734005800a002c00886ac800b00240a2800500c219a400186b101c619c404880e90c8e003435680b3055e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11520 : (runProg 5 (evenMask 217) (s11520,get4 s11520 0) p11520).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h16 h45 h64 h78 h79 h90 h91 h96 h106 h109 h112 h120 h122 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u128 := (R (R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124) u126 126)
  have good : Claims4 f s11520 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z1782,Z3682,(R (R Z5838 u112 112) u114 114)⟩,⟨(R u68 Z367 68),Z2033,(R Z4270 u90 90),(R (R (R Z7482 u16 16) u64 64) u128 128)⟩,⟨(R Z938 u27 27),Z2613,(R Z4840 u78 78),(R Z938 u27 27)⟩,⟨Z1394,(R u57 (R u53 Z3110 53) 57),(R (R Z5514 u96 96) u112 112),Z1394⟩⟩,⟨⟨(R u68 (R u65 Z64 65) 68),(R u4 Z1833 4),Z3806,Z6657⟩,⟨(R (R Z514 u15 15) u27 27),(R u122 (R u106 Z2179 106) 122),(R Z4526 u112 112),(R (R Z7642 u64 64) u128 128)⟩,⟨(R u117 Z1053 117),(R u53 Z2729 53),(R Z5071 u126 126),(R u117 Z1053 117)⟩,⟨Z1503,Z3319,(R (R Z5601 u96 96) u112 112),Z1503⟩⟩,⟨⟨(R u68 Z166 68),(R u117 Z1913 117),Z3873,(R (R (R Z6945 u16 16) u64 64) u128 128)⟩,⟨(R u68 Z589 68),Z2249,(R (R (R Z4642 u45 45) u109 109) u126 126),Z7763⟩,⟨Z1127,(R u117 Z2789 117),(R Z5233 u126 126),Z1127⟩,⟨Z1520,Z3415,(R (R (R Z5680 u45 45) u109 109) u112 112),Z1520⟩⟩,⟨⟨Z251,Z1984,Z4122,Z7160⟩,⟨(R u79 Z734 79),(R u79 Z2446 79),(R (R Z4761 u78 78) u112 112),(R u79 Z734 79)⟩,⟨Z1186,(R u117 Z2848 117),(R (R Z5308 u120 120) u126 126),Z1186⟩,⟨(R u91 Z1597 91),Z3550,(R (R (R (R Z5817 u45 45) u109 109) u112 112) u114 114),(R u91 Z1597 91)⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),Z1805,Z3729,(R Z5856 u114 114)⟩,⟨(R u68 Z378 68),Z2052,(R (R Z4306 u90 90) u126 126),Z7495⟩,⟨(R u91 Z961 91),Z2639,(R (R Z4852 u78 78) u112 112),(R u91 Z961 91)⟩,⟨(R Z1415 u27 27),(R (R Z3180 u58 58) u64 64),(R Z5552 u112 112),(R Z1415 u27 27)⟩⟩,⟨⟨(R u4 (R u1 Z91 1) 4),(R u68 Z1848 68),Z3828,(R (R (R Z6792 u16 16) u64 64) u128 128)⟩,⟨(R u91 (R u79 Z531 79) 91),Z2189,(R (R Z4590 u45 45) u109 109),(R (R Z7672 u64 64) u128 128)⟩,⟨(R u117 Z1065 117),(R u117 Z2744 117),(R Z5102 u96 96),(R u117 Z1065 117)⟩,⟨Z1507,Z3341,(R (R (R (R Z5628 u45 45) u96 96) u109 109) u120 120),Z1507⟩⟩,⟨⟨(R u68 Z170 68),Z1939,Z3877,Z6995⟩,⟨(R (R Z621 u15 15) u45 45),Z2348,(R (R Z4650 u112 112) u114 114),Z7797⟩,⟨Z1132,(R u53 Z2809 53),(R (R Z5245 u96 96) u126 126),Z1132⟩,⟨(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126),Z3425,(R (R (R Z5730 u45 45) u109 109) u126 126),(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126)⟩⟩,⟨⟨(R Z302 u15 15),Z2000,(R Z4190 u90 90),(R (R Z7237 u64 64) u128 128)⟩,⟨(R u79 Z740 79),Z2456,(R (R Z4785 u78 78) u90 90),(R u79 Z740 79)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z2883 u64 64),(R (R Z5338 u90 90) u126 126),(R (R Z1230 u96 96) u120 120)⟩,⟨Z1608,Z3591,(R (R (R (R Z5821 u45 45) u109 109) u112 112) u126 126),Z1608⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1815,Z3762,(R (R Z5871 u120 120) u126 126)⟩,⟨(R u1 Z398 1),(R (R Z2080 u112 112) u120 120),(R Z4422 u96 96),Z7540⟩,⟨(R u4 Z987 4),Z2666,(R (R (R Z4878 u45 45) u78 78) u109 109),(R u4 Z987 4)⟩,⟨Z1481,(R Z3232 u64 64),(R (R (R Z5564 u45 45) u109 109) u126 126),Z1481⟩⟩,⟨⟨(R u68 (R u65 Z117 65) 68),(R u68 Z1859 68),Z3854,(R (R Z6862 u64 64) u128 128)⟩,⟨(R u4 Z554 4),Z2207,(R Z4598 u114 114),(R (R Z7686 u64 64) u128 128)⟩,⟨Z1079,(R u53 Z2754 53),(R (R Z5157 u45 45) u109 109),Z1079⟩,⟨Z1512,Z3380,(R (R (R Z5634 u96 96) u112 112) u120 120),Z1512⟩⟩,⟨⟨(R u68 Z174 68),Z1965,Z3881,Z7010⟩,⟨Z658,Z2368,(R (R Z4668 u112 112) u126 126),(R (R Z7814 u64 64) u128 128)⟩,⟨Z1146,(R u53 Z2820 53),(R Z5283 u126 126),Z1146⟩,⟨Z1562,Z3441,(R (R Z5791 u45 45) u109 109),Z1562⟩⟩,⟨⟨Z334,Z2020,Z4220,(R (R Z7342 u64 64) u128 128)⟩,⟨(R u79 Z749 79),(R (R Z2477 u16 16) u64 64),(R (R Z4813 u78 78) u96 96),(R u79 Z749 79)⟩,⟨Z1302,(R u57 Z3001 57),(R (R (R (R Z5390 u45 45) u90 90) u109 109) u112 112),Z1302⟩,⟨(R (R Z1632 u16 16) u64 64),Z3619,(R (R (R Z5828 u45 45) u109 109) u120 120),(R (R Z1632 u16 16) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u4 Z1825 4),Z3784,Z6379⟩,⟨Z440,(R u106 Z2173 106),(R (R Z4482 u45 45) u109 109),(R (R Z7577 u64 64) u128 128)⟩,⟨(R u68 Z1016 68),Z2677,(R (R (R Z4885 u78 78) u112 112) u120 120),(R u68 Z1016 68)⟩,⟨(R (R Z1499 u89 89) u125 125),Z3237,(R Z5571 u112 112),(R (R Z1499 u89 89) u125 125)⟩⟩,⟨⟨(R u68 Z160 68),(R u117 Z1900 117),Z3861,(R (R Z6880 u64 64) u128 128)⟩,⟨(R u4 Z566 4),(R Z2240 u123 123),(R (R (R Z4623 u45 45) u109 109) u112 112),(R (R Z7747 u64 64) u128 128)⟩,⟨Z1117,(R u53 Z2758 53),(R (R Z5176 u112 112) u126 126),Z1117⟩,⟨Z1516,Z3386,(R (R Z5644 u96 96) u124 124),Z1516⟩⟩,⟨⟨(R u65 Z206 65),Z1975,Z3885,Z7112⟩,⟨Z671,Z2407,(R (R Z4722 u124 124) u126 126),(R (R Z7839 u64 64) u128 128)⟩,⟨Z1181,(R u117 Z2844 117),(R (R Z5294 u112 112) u120 120),Z1181⟩,⟨(R u91 Z1592 91),Z3503,(R Z5797 u112 112),(R u91 Z1592 91)⟩⟩,⟨⟨(R u4 Z346 4),Z2028,(R Z4238 u120 120),(R Z7449 u16 16)⟩,⟨(R u65 Z840 65),Z2576,(R (R (R (R Z4830 u45 45) u78 78) u96 96) u109 109),(R u65 Z840 65)⟩,⟨(R u91 Z1372 91),(R u57 Z3013 57),(R (R (R Z5401 u90 90) u112 112) u126 126),(R u91 Z1372 91)⟩,⟨(R u65 Z1698 65),Z3644,(R (R (R Z5834 u45 45) u109 109) u120 120),(R u65 Z1698 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z1787,Z3684,(R (R (R Z5848 u112 112) u120 120) u126 126)⟩,⟨(R u68 Z371 68),Z2036,(R (R (R Z4282 u45 45) u90 90) u109 109),(R (R (R Z7485 u16 16) u64 64) u128 128)⟩,⟨(R u91 Z948 91),Z2623,(R (R (R Z4841 u45 45) u78 78) u109 109),(R u91 Z948 91)⟩,⟨Z1407,(R u57 (R u53 Z3116 53) 57),(R (R Z5517 u96 96) u120 120),Z1407⟩⟩,⟨⟨(R u68 (R u65 Z65 65) 68),(R u4 Z1834 4),Z3823,Z6725⟩,⟨(R Z515 u15 15),(R u106 Z2180 106),(R Z4530 u114 114),(R (R Z7651 u64 64) u128 128)⟩,⟨(R u117 Z1058 117),(R u53 Z2736 53),(R Z5074 u90 90),(R u117 Z1058 117)⟩,⟨Z1504,Z3331,(R (R (R Z5617 u45 45) u96 96) u109 109),Z1504⟩⟩,⟨⟨(R u68 Z167 68),Z1924,Z3874,Z6953⟩,⟨(R u68 Z590 68),(R Z2264 u42 42),(R (R Z4646 u45 45) u109 109),(R (R Z7765 u64 64) u128 128)⟩,⟨Z1128,Z2806,(R (R (R Z5239 u45 45) u96 96) u109 109),Z1128⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z3417,(R (R (R Z5685 u45 45) u109 109) u126 126),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩⟩,⟨⟨(R Z275 u78 78),Z1986,(R Z4138 u96 96),(R (R Z7171 u64 64) u128 128)⟩,⟨(R u79 Z735 79),(R u79 Z2447 79),(R (R Z4768 u78 78) u90 90),(R u79 Z735 79)⟩,⟨Z1191,Z2878,(R (R Z5327 u90 90) u96 96),Z1191⟩,⟨(R u91 (R u79 Z1598 79) 91),Z3566,(R (R (R Z5818 u45 45) u109 109) u112 112),(R u91 (R u79 Z1598 79) 91)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),Z1808,Z3732,(R (R Z5859 u114 114) u120 120)⟩,⟨(R u68 Z379 68),(R (R Z2077 u112 112) u120 120),(R Z4310 u90 90),(R (R Z7511 u64 64) u128 128)⟩,⟨Z966,(R (R Z2660 u113 113) u123 123),(R (R Z4855 u78 78) u120 120),Z966⟩,⟨(R (R (R Z1446 u90 90) u96 96) u124 124),(R (R Z3181 u58 58) u64 64),(R (R (R Z5559 u45 45) u109 109) u112 112),(R (R (R Z1446 u90 90) u96 96) u124 124)⟩⟩,⟨⟨(R u4 (R u1 Z92 1) 4),(R u68 Z1851 68),Z3829,Z6800⟩,⟨(R u91 Z535 91),Z2194,(R (R Z4592 u45 45) u109 109),(R (R Z7677 u64 64) u128 128)⟩,⟨(R u117 Z1067 117),(R u117 Z2745 117),(R Z5113 u126 126),(R u117 Z1067 117)⟩,⟨Z1509,Z3355,(R (R (R (R Z5630 u45 45) u96 96) u109 109) u126 126),Z1509⟩⟩,⟨⟨(R u68 Z171 68),Z1942,Z3878,Z6997⟩,⟨(R u79 Z637 79),Z2362,(R (R Z4652 u112 112) u114 114),Z7800⟩,⟨Z1135,(R u53 Z2810 53),(R (R Z5277 u45 45) u109 109),Z1135⟩,⟨Z1553,Z3427,(R (R Z5731 u45 45) u109 109),Z1553⟩⟩,⟨⟨(R Z303 u15 15),Z2001,(R Z4202 u96 96),Z7253⟩,⟨(R u79 Z741 79),Z2459,(R (R (R Z4786 u78 78) u90 90) u96 96),(R u79 Z741 79)⟩,⟨(R (R Z1232 u96 96) u120 120),(R u57 Z2922 57),(R (R (R (R Z5344 u45 45) u90 90) u96 96) u109 109),(R (R Z1232 u96 96) u120 120)⟩,⟨Z1611,Z3613,(R (R (R Z5822 u45 45) u109 109) u112 112),Z1611⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z1816,Z3763,Z6077⟩,⟨(R u65 Z415 65),(R (R Z2081 u112 112) u120 120),(R Z4426 u96 96),Z7554⟩,⟨(R u68 Z999 68),Z2667,(R (R (R (R Z4879 u45 45) u78 78) u109 109) u120 120),(R u68 Z999 68)⟩,⟨(R (R Z1495 u89 89) u125 125),(R Z3233 u64 64),(R (R Z5565 u45 45) u109 109),(R (R Z1495 u89 89) u125 125)⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),(R u68 Z1862 68),Z3858,Z6863⟩,⟨(R u4 Z555 4),Z2220,(R Z4606 u120 120),(R (R Z7696 u64 64) u128 128)⟩,⟨Z1098,(R u53 Z2755 53),(R (R (R Z5165 u45 45) u109 109) u112 112),Z1098⟩,⟨Z1513,Z3382,(R (R (R Z5636 u96 96) u112 112) u126 126),Z1513⟩⟩,⟨⟨(R u1 Z176 1),Z1972,Z3882,Z7013⟩,⟨Z659,(R (R (R (R Z2398 u78 78) u109 109) u112 112) u126 126),(R (R Z4678 u114 114) u120 120),(R (R Z7817 u64 64) u128 128)⟩,⟨Z1176,(R u53 Z2821 53),(R (R (R Z5285 u45 45) u109 109) u112 112),Z1176⟩,⟨Z1568,Z3446,(R (R (R Z5792 u45 45) u109 109) u120 120),Z1568⟩⟩,⟨⟨(R u4 Z335 4),Z2021,(R (R Z4222 u45 45) u109 109),Z7358⟩,⟨(R u79 Z756 79),(R (R Z2478 u16 16) u64 64),(R (R (R Z4818 u45 45) u78 78) u109 109),(R u79 Z756 79)⟩,⟨Z1305,(R u57 Z3002 57),(R (R (R (R Z5393 u45 45) u90 90) u109 109) u120 120),Z1305⟩,⟨Z1659,Z3620,(R (R (R Z5829 u45 45) u109 109) u124 124),Z1659⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u4 Z1827 4),Z3787,Z6425⟩,⟨(R Z462 u42 42),(R u106 Z2175 106),(R Z4498 u120 120),(R (R Z7596 u64 64) u128 128)⟩,⟨(R u53 Z1027 53),(R (R Z2717 u120 120) u124 124),(R (R (R Z4887 u78 78) u112 112) u126 126),(R u53 Z1027 53)⟩,⟨Z1500,(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z5583 u120 120),Z1500⟩⟩,⟨⟨(R u68 Z161 68),(R u117 Z1903 117),Z3863,(R (R Z6882 u64 64) u128 128)⟩,⟨(R u68 Z577 68),(R (R Z2241 u105 105) u123 123),(R (R (R Z4626 u45 45) u109 109) u114 114),(R (R Z7753 u64 64) u128 128)⟩,⟨Z1119,(R u53 Z2760 53),(R (R Z5188 u120 120) u126 126),Z1119⟩,⟨Z1517,Z3390,(R (R Z5645 u96 96) u126 126),Z1517⟩⟩,⟨⟨Z228,Z1976,Z3886,(R (R Z7117 u64 64) u128 128)⟩,⟨(R Z676 u16 16),Z2409,(R (R Z4752 u78 78) u90 90),(R (R Z7842 u64 64) u128 128)⟩,⟨Z1182,(R u117 Z2845 117),(R (R Z5296 u112 112) u126 126),Z1182⟩,⟨(R u79 Z1593 79),Z3530,(R (R Z5800 u112 112) u126 126),(R u79 Z1593 79)⟩⟩,⟨⟨(R u4 Z347 4),Z2029,(R Z4242 u124 124),(R (R (R Z7452 u16 16) u64 64) u128 128)⟩,⟨Z882,(R Z2581 u58 58),(R (R (R Z4831 u78 78) u96 96) u112 112),Z882⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u123 123),(R (R Z3073 u58 58) u64 64),(R (R Z5402 u90 90) u112 112),(R (R u91 (R Z1389 u89 89) 91) u123 123)⟩,⟨(R Z1734 u42 42),Z3647,(R (R (R (R Z5835 u45 45) u109 109) u124 124) u126 126),(R Z1734 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z1788,Z3689,(R (R Z5849 u112 112) u120 120)⟩,⟨(R u68 Z373 68),Z2038,(R (R Z4286 u90 90) u112 112),(R (R (R Z7487 u16 16) u64 64) u128 128)⟩,⟨(R u91 Z954 91),Z2634,(R (R Z4842 u78 78) u112 112),(R u91 Z954 91)⟩,⟨Z1409,(R u57 (R u53 Z3123 53) 57),(R (R Z5519 u96 96) u126 126),Z1409⟩⟩,⟨⟨(R u4 (R u1 Z89 1) 4),(R u4 Z1836 4),Z3826,(R (R Z6730 u64 64) u128 128)⟩,⟨(R (R Z518 u15 15) u27 27),(R u122 (R u106 Z2181 106) 122),(R Z4538 u120 120),(R (R Z7659 u64 64) u128 128)⟩,⟨(R u117 Z1062 117),(R u117 Z2740 117),(R (R Z5075 u90 90) u96 96),(R u117 Z1062 117)⟩,⟨Z1505,Z3337,(R (R Z5618 u96 96) u112 112),Z1505⟩⟩,⟨⟨(R u68 Z168 68),Z1935,Z3875,Z6965⟩,⟨(R u68 Z592 68),(R u106 Z2270 106),(R (R Z4647 u45 45) u109 109),(R (R Z7767 u64 64) u128 128)⟩,⟨Z1129,(R u53 Z2807 53),(R (R Z5240 u96 96) u112 112),Z1129⟩,⟨(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126),Z3422,(R (R Z5717 u45 45) u109 109),(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126)⟩⟩,⟨⟨(R Z276 u78 78),Z1995,(R Z4174 u120 120),(R (R Z7172 u64 64) u128 128)⟩,⟨(R u79 Z736 79),(R (R Z2448 u109 109) u112 112),(R (R Z4771 u78 78) u96 96),(R u79 Z736 79)⟩,⟨Z1197,(R Z2880 u64 64),(R (R (R Z5332 u45 45) u90 90) u109 109),Z1197⟩,⟨(R u79 Z1599 79),Z3586,(R (R (R (R Z5819 u45 45) u109 109) u112 112) u120 120),(R u79 Z1599 79)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1813,Z3756,(R Z5865 u120 120)⟩,⟨(R u1 Z389 1),(R Z2078 u112 112),(R (R Z4390 u45 45) u109 109),(R (R Z7530 u64 64) u128 128)⟩,⟨(R u4 Z976 4),(R (R Z2661 u113 113) u123 123),(R (R (R Z4868 u45 45) u78 78) u109 109),(R u4 Z976 4)⟩,⟨Z1469,(R Z3182 u64 64),(R (R Z5561 u45 45) u109 109),Z1469⟩⟩,⟨⟨(R u68 (R u65 Z115 65) 68),(R u68 Z1853 68),Z3830,(R (R Z6828 u64 64) u128 128)⟩,⟨(R u91 (R u79 Z538 79) 91),Z2196,(R Z4593 u112 112),(R (R Z7681 u64 64) u128 128)⟩,⟨(R u117 Z1069 117),(R u117 Z2751 117),(R (R Z5120 u96 96) u112 112),(R u117 Z1069 117)⟩,⟨Z1510,Z3359,(R (R (R Z5631 u45 45) u96 96) u109 109),Z1510⟩⟩,⟨⟨(R u68 Z172 68),Z1948,Z3879,(R (R Z7000 u64 64) u128 128)⟩,⟨(R u79 Z639 79),Z2363,(R (R Z4658 u112 112) u120 120),Z7805⟩,⟨Z1137,(R u53 Z2817 53),(R Z5278 u112 112),Z1137⟩,⟨Z1555,Z3428,(R (R Z5736 u112 112) u126 126),Z1555⟩⟩,⟨⟨(R u79 Z327 79),Z2008,Z4206,(R (R Z7256 u64 64) u128 128)⟩,⟨(R u79 Z744 79),Z2465,(R (R (R (R Z4791 u45 45) u78 78) u90 90) u109 109),(R u79 Z744 79)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R u57 Z2929 57) u58 58),(R (R (R Z5350 u90 90) u96 96) u126 126),(R (R Z1233 u96 96) u120 120)⟩,⟨Z1617,Z3615,(R (R (R Z5823 u45 45) u109 109) u114 114),Z1617⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z1818,Z3778,Z6145⟩,⟨(R u65 Z418 65),(R (R Z2082 u112 112) u120 120),(R (R Z4454 u96 96) u120 120),(R (R Z7565 u64 64) u128 128)⟩,⟨(R u68 Z1002 68),Z2668,(R (R (R (R Z4881 u45 45) u78 78) u109 109) u126 126),(R u68 Z1002 68)⟩,⟨(R (R Z1496 u89 89) u125 125),(R Z3234 u64 64),(R (R Z5568 u112 112) u120 120),(R (R Z1496 u89 89) u125 125)⟩⟩,⟨⟨(R u4 Z157 4),Z1871,Z3859,Z6871⟩,⟨(R u4 Z560 4),(R (R Z2238 u105 105) u123 123),(R Z4614 u126 126),(R (R Z7731 u64 64) u128 128)⟩,⟨Z1101,(R u53 Z2756 53),(R (R Z5171 u45 45) u109 109),Z1101⟩,⟨Z1514,Z3384,(R (R Z5637 u96 96) u112 112),Z1514⟩⟩,⟨⟨(R u1 Z180 1),Z1973,Z3883,(R (R Z7035 u64 64) u128 128)⟩,⟨Z661,Z2401,(R (R Z4686 u114 114) u126 126),(R (R Z7822 u64 64) u128 128)⟩,⟨Z1179,(R u53 Z2822 53),(R (R (R Z5290 u45 45) u109 109) u126 126),Z1179⟩,⟨(R u91 Z1590 91),Z3456,(R (R (R Z5794 u45 45) u109 109) u126 126),(R u91 Z1590 91)⟩⟩,⟨⟨(R u4 Z340 4),Z2025,(R Z4230 u114 114),(R (R Z7361 u64 64) u128 128)⟩,⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R u57 (R u53 Z2512 53) 57),(R (R Z4819 u78 78) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R Z1310 u58 58),(R u57 Z3010 57),(R (R (R (R Z5395 u45 45) u90 90) u109 109) u126 126),(R Z1310 u58 58)⟩,⟨(R u1 Z1663 1),Z3633,(R (R (R (R Z5832 u45 45) u109 109) u120 120) u124 124),(R u1 Z1663 1)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u4 Z1828 4),Z3789,Z6509⟩,⟨(R Z464 u42 42),(R u106 Z2177 106),(R Z4506 u126 126),Z7620⟩,⟨(R u53 Z1032 53),(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R Z4900 u78 78) u120 120),(R u53 Z1032 53)⟩,⟨Z1501,(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R (R Z5590 u45 45) u96 96) u109 109),Z1501⟩⟩,⟨⟨(R u68 Z164 68),(R u117 Z1907 117),Z3866,(R (R Z6883 u64 64) u128 128)⟩,⟨(R u68 Z583 68),Z2242,(R (R (R Z4634 u45 45) u109 109) u120 120),(R (R Z7758 u64 64) u128 128)⟩,⟨Z1123,(R u53 Z2761 53),(R (R (R Z5200 u45 45) u90 90) u109 109),Z1123⟩,⟨Z1518,Z3412,(R (R (R Z5648 u96 96) u120 120) u126 126),Z1518⟩⟩,⟨⟨Z249,Z1977,(R (R (R Z4018 u45 45) u78 78) u109 109),(R (R Z7136 u64 64) u128 128)⟩,⟨(R u79 Z732 79),Z2418,(R Z4754 u78 78),(R (R Z7850 u64 64) u128 128)⟩,⟨Z1183,(R u117 Z2846 117),(R Z5297 u112 112),Z1183⟩,⟨(R u79 Z1595 79),Z3531,(R Z5801 u112 112),(R u79 Z1595 79)⟩⟩,⟨⟨(R u4 Z353 4),Z2030,(R Z4246 u126 126),(R (R (R Z7473 u16 16) u64 64) u128 128)⟩,⟨(R Z911 u90 90),(R Z2582 u58 58),(R (R (R Z4836 u78 78) u96 96) u126 126),(R Z911 u90 90)⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R Z3074 u58 58) u64 64),(R (R Z5414 u90 90) u120 120),(R (R u91 (R Z1390 u89 89) 91) u123 123)⟩,⟨(R Z1761 u114 114),Z3651,(R (R (R Z5836 u45 45) u109 109) u124 124),(R Z1761 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1803,Z3725,(R (R Z5852 u112 112) u126 126)⟩,⟨(R u68 Z377 68),Z2044,(R (R Z4298 u90 90) u120 120),(R (R (R Z7488 u16 16) u64 64) u128 128)⟩,⟨(R u91 Z958 91),Z2635,(R (R (R Z4851 u45 45) u78 78) u109 109),(R u91 Z958 91)⟩,⟨Z1410,(R (R Z3179 u58 58) u64 64),(R (R Z5551 u45 45) u109 109),Z1410⟩⟩,⟨⟨(R u4 (R u1 Z90 1) 4),(R u4 Z1837 4),Z3827,Z6742⟩,⟨(R (R Z519 u15 15) u27 27),(R u106 (R Z2184 u105 105) 106),(R Z4546 u126 126),(R (R Z7666 u64 64) u128 128)⟩,⟨(R u117 Z1064 117),(R u117 Z2741 117),(R (R Z5086 u90 90) u126 126),(R u117 Z1064 117)⟩,⟨Z1506,Z3339,(R (R (R (R Z5625 u45 45) u96 96) u109 109) u112 112),Z1506⟩⟩,⟨⟨(R u68 Z169 68),Z1937,Z3876,(R (R Z6981 u64 64) u128 128)⟩,⟨Z599,(R (R Z2293 u112 112) u124 124),(R (R Z4648 u45 45) u109 109),(R (R Z7793 u64 64) u128 128)⟩,⟨Z1130,(R u53 Z2808 53),(R (R Z5243 u96 96) u120 120),Z1130⟩,⟨(R (R (R Z1550 u78 78) u96 96) u126 126),Z3424,(R (R (R Z5725 u45 45) u109 109) u112 112),(R (R (R Z1550 u78 78) u96 96) u126 126)⟩⟩,⟨⟨Z281,Z1998,(R Z4182 u126 126),(R (R (R Z7201 u16 16) u64 64) u128 128)⟩,⟨(R u79 Z738 79),Z2455,(R (R (R Z4776 u45 45) u78 78) u109 109),(R u79 Z738 79)⟩,⟨Z1203,(R Z2881 u64 64),(R (R Z5333 u90 90) u112 112),Z1203⟩,⟨Z1607,Z3589,(R (R (R (R Z5820 u45 45) u109 109) u112 112) u124 124),Z1607⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1814,Z3759,(R Z5868 u126 126)⟩,⟨(R u1 Z392 1),(R Z2079 u120 120),(R Z4406 u120 120),Z7533⟩,⟨(R u4 Z978 4),(R (R Z2665 u113 113) u123 123),(R (R (R (R Z4876 u45 45) u78 78) u109 109) u112 112),(R u4 Z978 4)⟩,⟨Z1472,Z3211,(R (R (R Z5562 u45 45) u109 109) u120 120),Z1472⟩⟩,⟨⟨(R u68 (R u65 Z116 65) 68),(R u68 Z1857 68),Z3837,(R (R Z6847 u64 64) u128 128)⟩,⟨(R u4 Z548 4),Z2198,(R Z4595 u112 112),(R (R Z7684 u64 64) u128 128)⟩,⟨Z1076,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R Z5125 u96 96) u126 126),Z1076⟩,⟨Z1511,Z3373,(R (R Z5633 u96 96) u112 112),Z1511⟩⟩,⟨⟨(R u68 Z173 68),Z1963,Z3880,Z7009⟩,⟨Z657,Z2364,(R (R Z4666 u112 112) u126 126),(R (R Z7807 u64 64) u128 128)⟩,⟨Z1143,(R u53 Z2818 53),Z5280,Z1143⟩,⟨Z1557,Z3430,(R (R (R Z5789 u45 45) u109 109) u112 112),Z1557⟩⟩,⟨⟨Z330,Z2014,Z4210,(R (R Z7291 u64 64) u128 128)⟩,⟨(R u79 Z746 79),(R Z2475 u64 64),(R (R (R Z4792 u78 78) u90 90) u112 112),(R u79 Z746 79)⟩,⟨(R u57 Z1242 57),(R u57 Z3000 57),(R (R (R Z5382 u45 45) u90 90) u109 109),(R u57 Z1242 57)⟩,⟨(R (R Z1630 u16 16) u64 64),Z3617,(R (R (R Z5827 u45 45) u109 109) u114 114),(R (R Z1630 u16 16) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u4 Z1822 4),Z3780,Z6377⟩,⟨(R (R Z436 u89 89) u105 105),(R u57 Z2097 57),(R (R Z4462 u96 96) u126 126),(R (R Z7566 u64 64) u128 128)⟩,⟨(R u68 Z1004 68),Z2671,(R (R (R Z4882 u45 45) u78 78) u109 109),(R u68 Z1004 68)⟩,⟨(R Z1497 u125 125),(R Z3235 u64 64),(R (R Z5570 u112 112) u126 126),(R Z1497 u125 125)⟩⟩,⟨⟨(R u4 Z158 4),(R u53 Z1874 53),Z3860,(R (R Z6873 u64 64) u128 128)⟩,⟨(R u4 Z561 4),(R (R Z2239 u105 105) u123 123),(R (R (R Z4622 u45 45) u109 109) u112 112),(R (R Z7740 u64 64) u128 128)⟩,⟨Z1116,(R u53 Z2757 53),(R (R Z5174 u112 112) u120 120),Z1116⟩,⟨Z1515,Z3385,(R (R Z5643 u96 96) u120 120),Z1515⟩⟩,⟨⟨(R u1 Z186 1),Z1974,Z3884,(R (R (R Z7081 u16 16) u64 64) u128 128)⟩,⟨Z670,Z2406,(R (R Z4714 u120 120) u126 126),(R (R Z7832 u64 64) u128 128)⟩,⟨Z1180,(R u117 Z2843 117),(R (R Z5291 u45 45) u109 109),Z1180⟩,⟨(R u91 (R u79 Z1591 79) 91),Z3501,(R (R Z5795 u45 45) u109 109),(R u91 (R u79 Z1591 79) 91)⟩⟩,⟨⟨(R u4 Z341 4),Z2027,Z4234,(R (R (R Z7433 u16 16) u64 64) u128 128)⟩,⟨Z811,(R u57 (R u53 Z2518 53) 57),(R (R Z4823 u78 78) u124 124),Z811⟩,⟨(R Z1313 u58 58),(R u57 Z3011 57),(R (R (R Z5396 u45 45) u90 90) u109 109),(R Z1313 u58 58)⟩,⟨(R u65 Z1689 65),Z3641,(R (R (R (R Z5833 u45 45) u109 109) u120 120) u126 126),(R u65 Z1689 65)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u4 Z1831 4),Z3801,Z6577⟩,⟨(R (R Z487 u78 78) u90 90),(R u122 (R u106 Z2178 106) 122),Z4518,Z7637⟩,⟨(R u53 Z1038 53),(R u53 Z2725 53),(R Z5066 u112 112),(R u53 Z1038 53)⟩,⟨Z1502,(R (R Z3263 u123 123) u125 125),(R (R (R Z5600 u45 45) u96 96) u109 109),Z1502⟩⟩,⟨⟨(R u68 Z165 68),(R u117 Z1909 117),Z3868,Z6895⟩,⟨(R u68 Z586 68),Z2248,(R (R (R Z4638 u45 45) u109 109) u124 124),(R (R Z7762 u64 64) u128 128)⟩,⟨Z1125,(R u53 Z2762 53),(R Z5231 u120 120),Z1125⟩,⟨Z1519,Z3413,(R (R Z5672 u45 45) u109 109),Z1519⟩⟩,⟨⟨Z250,Z1982,(R (R (R Z4020 u45 45) u78 78) u109 109),Z7146⟩,⟨(R u79 Z733 79),(R u79 Z2445 79),(R (R Z4755 u78 78) u96 96),(R u79 Z733 79)⟩,⟨Z1184,(R u117 Z2847 117),(R Z5303 u120 120),Z1184⟩,⟨(R u91 (R u79 Z1596 79) 91),Z3534,(R (R Z5812 u120 120) u126 126),(R u91 (R u79 Z1596 79) 91)⟩⟩,⟨⟨(R u68 Z365 68),Z2032,(R (R Z4262 u90 90) u96 96),(R (R (R Z7478 u16 16) u64 64) u128 128)⟩,⟨Z917,(R Z2585 u58 58),(R Z4838 u78 78),Z917⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z3075 u58 58) u64 64),(R (R (R Z5513 u45 45) u96 96) u109 109),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z1765,Z3675,(R (R (R Z5837 u45 45) u109 109) u126 126),Z1765⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11520 ok11520)
