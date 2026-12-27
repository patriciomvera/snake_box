import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s32420 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3522863) (lf 6936768495413189017636) (lf 155659)) (node (lf 7046766629) (lf 963864885774172204) (lf 7046766629) (lf 7046766629)) (node (lf 118211393167559) (lf 9298276019115222040654) (lf 118211393167559) (lf 118211393167559)) (node (lf 9003074083391570215076) (lf 8117360102938608271372) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1171595) (lf 3514795) (lf 855787288662622268) (lf 1171595)) (node (lf 91277957943849737030778894) (lf 117659824472116) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707854107422429315212) (lf 9372063008604333998182) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194605) (lf 792711606051405838) (lf 7584194605) (lf 7584194605))) (node (node (lf 1237015) (lf 1116988374025961518) (lf 1237015) (lf 1237015)) (node (lf 134702322458773) (lf 136351925076026) (lf 134702322458773) (lf 134702322458773)) (node (lf 118761685926038) (lf 1022413883174158368) (lf 118761685926038) (lf 118761685926038)) (node (lf 7852564565) (lf 792714903646765076) (lf 7852564565) (lf 7852564565))) (node (node (lf 1288081174635397134) (lf 1008923973335646294) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 68723570860077) (lf 138553498501216) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690034767) (lf 1044942873944719428) (lf 53332690034767) (lf 53332690034767)) (node (lf 140204511707326) (lf 7305757412386998288406) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 1597603) (lf 3440955) (lf 846767994779959334) (lf 1597603)) (node (lf 3959791659) (lf 102266258800686) (lf 3959791659) (lf 3959791659)) (node (lf 7047028805) (lf 125351842578516) (lf 7047028805) (lf 7047028805)) (node (lf 66527500755045) (lf 8117450174931155845132) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 918828891648401540) (lf 3506539) (lf 990895278423507004) (lf 918828891648401540)) (node (lf 8781505959233624260750) (lf 1144013269855010868) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071970524325265550) (lf 124803965648908) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8523751535) (lf 7305793436785970806798) (lf 8523751535) (lf 8523751535))) (node (node (lf 5972893717) (lf 12483338298) (lf 5972893717) (lf 5972893717)) (node (lf 101717107957911) (lf 113263388508236) (lf 101717107957911) (lf 101717107957911)) (node (lf 136903762043081) (lf 1022418281489170468) (lf 136903762043081) (lf 136903762043081)) (node (lf 8523800631) (lf 8117414150532183326740) (lf 8523800631) (lf 8523800631))) (node (node (lf 11208532131) (lf 123154362925152) (lf 11208532131) (lf 11208532131)) (node (lf 1564735) (lf 139654889193596) (lf 1564735) (lf 1564735)) (node (lf 8523604055) (lf 5460875833932270125068) (lf 8523604055) (lf 8523604055)) (node (lf 3449251) (lf 990874387702579222) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1368199) (lf 3457357) (lf 855780692532379696) (lf 1368199)) (node (lf 33538393350157) (lf 8043699246124900122670) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107553867) (lf 1026938370301657174) (lf 6107553867) (lf 6107553867)) (node (lf 1049465172316979368) (lf 8117234003248553295886) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 2214731789) (lf 3391869) (lf 107758448410692) (lf 2214731789)) (node (lf 3691421747) (lf 9372080995515052818484) (lf 3691421747) (lf 3691421747)) (node (lf 6107603027) (lf 828743701940862996) (lf 6107603027) (lf 6107603027)) (node (lf 62129856913489) (lf 6493929535256949604372) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12483444874) (lf 15301927012) (lf 12483444874) (lf 12483444874)) (node (lf 11511308765289750265880) (lf 126457662455886) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 14832853203) (lf 1022418282294476848) (lf 14832853203) (lf 14832853203)) (node (lf 136904835801273) (lf 972858889681436692) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 99517413499043) (lf 783720900679024684) (lf 99517413499043) (lf 99517413499043)) (node (lf 1144019321196298414) (lf 8486511192379956658252) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 53332287299617) (lf 7305577262904345001996) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277077) (lf 7010591498306157215776) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1253509) (lf 3424599) (lf 846777891324133432) (lf 1253509)) (node (lf 130303739076749) (lf 9150593962542034059310) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947140) (lf 8486529217773582450784) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 109412288176133264657432618) (lf 7010483402019495477262) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1220755) (lf 11543814188) (lf 1220755) (lf 1220755)) (node (lf 33538661720085) (lf 9298077847537477845046) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762974726248130400632852) (lf 1022408384944848918) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007251) (lf 8560009907512451268628) (lf 2007251) (lf 2007251))) (node (node (lf 1279072875734892564) (lf 112159112429644) (lf 1279072875734892564) (lf 1279072875734892564)) (node (lf 11585104751533025091634) (lf 125358687682646) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6510321749) (lf 990893081346408504) (lf 6510321749) (lf 6510321749)) (node (lf 8389369917) (lf 6494001593950499291158) (lf 8389369917) (lf 8389369917))) (node (node (lf 100617059360931) (lf 125355869110316) (lf 100617059360931) (lf 100617059360931)) (node (lf 97926090784102505085681668) (lf 1135020364117213262) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 7231844329804901122060) (lf 1876069) (lf 1876069)) (node (lf 3178789) (lf 855771896439357472) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473717) (lf 8560081973902582349860) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 9371927868729675431980) (lf 11342766245) (lf 11342766245)) (node (lf 127008023109831) (lf 1008923970718318676) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563847118798886) (lf 828739303558807564) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1663115) (lf 3457381) (lf 8560145037491505184828) (lf 1663115)) (node (lf 97318524477583) (lf 12080513076) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535523106831) (lf 1022395190134030348) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389501005) (lf 828740402130911246) (lf 8389501005) (lf 8389501005))) (node (node (lf 118209782145171) (lf 918833288956182580) (lf 118209782145171) (lf 118209782145171)) (node (lf 9002839869819446395028) (lf 8265060181606887161914) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777753) (lf 1022421579755667488) (lf 1777753) (lf 1777753)) (node (lf 16712114405) (lf 6936804515414115024916) (lf 16712114405) (lf 16712114405))) (node (node (lf 794657) (lf 1117010363385823237) (lf 794657) (lf 794657)) (node (lf 8389107765) (lf 136354743648356) (lf 8389107765) (lf 8389107765)) (node (lf 69825498701911) (lf 124807858077766) (lf 69825498701911) (lf 69825498701911)) (node (lf 8523849841) (lf 846759199626461206) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 303109) (lf 3350935) (lf 8560172046994641551398) (lf 303109)) (node (lf 12550774955) (lf 113261375242286) (lf 12550774955) (lf 12550774955)) (node (lf 13490512069) (lf 1135033558256894036) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642341) (lf 990868890010124300) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 81605370723237347941498886) (lf 3359091) (lf 891817185193279550) (lf 81605370723237347941498886)) (node (lf 11215841098488869093392) (lf 9298122882434240004148) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 62128917192783) (lf 1044959917515800588) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449927759) (lf 8117459183229922230286) (lf 7449927759) (lf 7449927759))) (node (node (lf 10268893333) (lf 13825515598) (lf 10268893333) (lf 10268893333)) (node (lf 105015642841239) (lf 123158993305676) (lf 105015642841239) (lf 105015642841239)) (node (lf 1117015867454570696) (lf 124805576261668) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2039929) (lf 855765298430066708) (lf 2039929) (lf 2039929))) (node (node (lf 12013854883) (lf 126452763590758) (lf 12013854883) (lf 12013854883)) (node (lf 4228341807) (lf 981896874993287244) (lf 4228341807) (lf 4228341807)) (node (lf 53332690018385) (lf 6936615359831718608908) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178761) (lf 8117306070738196004896) (lf 3178761) (lf 3178761)))) (node (node (node (lf 204817) (lf 3457359) (lf 8560172052492199690288) (lf 204817)) (node (lf 90673421238059478307651596) (lf 7896134300734210031662) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758980235) (lf 1135024762163953750) (lf 13758980235) (lf 13758980235)) (node (lf 909421) (lf 6493929531958414721038) (lf 909421) (lf 909421))) (node (node (lf 5436088337) (lf 3506557) (lf 8560280149878373056580) (lf 5436088337)) (node (lf 12550840499) (lf 112162400469046) (lf 12550840499) (lf 12550840499)) (node (lf 6107586579) (lf 855765299705135124) (lf 6107586579) (lf 6107586579)) (node (lf 62129454063665) (lf 675621313334919188) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 119859250872458) (lf 917511) (lf 119859250872458) (lf 119859250872458)) (node (lf 136901614297257) (lf 139651802185806) (lf 136901614297257) (lf 136901614297257)) (node (lf 53332555817045) (lf 1022424879364341808) (lf 53332555817045) (lf 53332555817045)) (node (lf 1121530463204868280) (lf 6125039690877872898070) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 125906229502117) (lf 100067101294636) (lf 125906229502117) (lf 125906229502117)) (node (lf 1144019321196298414) (lf 9298185946023162839116) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 123709890961569) (lf 8559955859918876213260) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211543) (lf 828750298675085344) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1384593) (lf 3211609) (lf 8560145035292481929272) (lf 1384593)) (node (lf 8707655931444491223180) (lf 1135002771931398190) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114897932) (lf 1135030259722092640) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941675) (lf 8560009904213916385294) (lf 1941675) (lf 1941675))) (node (node (lf 12013723795) (lf 1008900883457245228) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025196665124454420) (lf 9371954895824997842998) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1761367) (lf 1130506870629826582) (lf 1761367) (lf 1761367)) (node (lf 1859795) (lf 738671708118220820) (lf 1859795) (lf 1859795))) (node (node (lf 4228128791) (lf 963883579015348302) (lf 4228128791) (lf 4228128791)) (node (lf 105016045559987) (lf 139652339056726) (lf 105016045559987) (lf 105016045559987)) (node (lf 68725718556749) (lf 1022435875286089788) (lf 68725718556749) (lf 68725718556749)) (node (lf 1139548161054703836) (lf 747680007824130070) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 6715398561535624495238) (lf 139649520484396) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 125907840344261) (lf 963883577471844430) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678076771388835266596) (lf 720652912501719052) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309861) (lf 882793494203629600) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 7969840206738331500580) (lf 1597573)) (node (lf 11879653541) (lf 9371981911925203976236) (lf 11879653541) (lf 11879653541)) (node (lf 8486466157489772093574) (lf 1117010363385823316) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 128108608413863) (lf 8117414146134136815628) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5167521805) (lf 3424615) (lf 7969885255928744820796) (lf 5167521805)) (node (lf 131403519221903) (lf 918833287546896436) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364581849158054887438) (lf 1022407284762116108) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 15906676941) (lf 846754800640425998) (lf 15906676941) (lf 15906676941))) (node (node (lf 963870385950048390) (lf 1035926879268028468) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 34638441930791) (lf 9371873833230728282170) (lf 34638441930791) (lf 34638441930791)) (node (lf 66526963769429) (lf 1022425977802244128) (lf 66526963769429) (lf 66526963769429)) (node (lf 16443547829) (lf 7969822183543728963604) (lf 16443547829) (lf 16443547829))) (node (node (lf 123156108083344) (lf 1144031962157006934) (lf 123156108083344) (lf 123156108083344)) (node (lf 139100906021037) (lf 136354877866086) (lf 139100906021037) (lf 139100906021037)) (node (lf 52232909938767) (lf 15234482256) (lf 52232909938767) (lf 52232909938767)) (node (lf 8523751521) (lf 855766398881218582) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 1351813) (lf 3260741) (lf 7231970450385677025328) (lf 1351813)) (node (lf 11745452171) (lf 123156980039726) (lf 11745452171) (lf 11745452171)) (node (lf 15638012101) (lf 1135043453861691476) (lf 15638012101) (lf 15638012101)) (node (lf 108807751488355205353373736) (lf 990868890144440332) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 7600842263877932630150) (lf 3506547) (lf 104459913527358) (lf 7600842263877932630150)) (node (lf 97318524526737) (lf 9371954894725486215220) (lf 97318524526737) (lf 97318524526737)) (node (lf 62128917192777) (lf 1022424877082640398) (lf 62128917192777) (lf 62128917192777)) (node (lf 7449731119) (lf 1044913185855504398) (lf 7449731119) (lf 7449731119))) (node (node (lf 10805780629) (lf 14362386518) (lf 10805780629) (lf 10805780629)) (node (lf 828762948696850582) (lf 136353133035596) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 9150593986187843141784) (lf 1022413883576811558) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8121032793) (lf 8117450179329202356244) (lf 8121032793) (lf 8121032793))) (node (node (lf 55528894275619) (lf 139646903238768) (lf 55528894275619) (lf 55528894275619)) (node (lf 69823216672815) (lf 1135019264605585484) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332689952801) (lf 639588119208902668) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293449) (lf 747685505382268960) (lf 3293449) (lf 3293449)))) (node (node (node (lf 598041) (lf 3260753) (lf 96763332132912) (lf 598041)) (node (lf 95119232770189) (lf 95665028497454) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698504387) (lf 9298167939321234718810) (lf 14698504387) (lf 14698504387)) (node (lf 892971) (lf 7305586271203111387150) (lf 892971) (lf 892971))) (node (node (lf 11879456911) (lf 3408255) (lf 990910671452045392) (lf 11879456911)) (node (lf 12282388643) (lf 119858981978166) (lf 12282388643) (lf 12282388643)) (node (lf 14698569923) (lf 124804502519828) (lf 14698569923) (lf 14698569923)) (node (lf 974947) (lf 6789122476433113088020) (lf 974947) (lf 974947))) (node (node (lf 6241394709) (lf 16643981319) (lf 6241394709) (lf 6241394709)) (node (lf 833265998702641304) (lf 15301640276) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 51133398294605) (lf 124806381682736) (lf 51133398294605) (lf 51133398294605)) (node (lf 1007707) (lf 7010483406417541988374) (lf 1007707) (lf 1007707))) (node (node (lf 8412526040113556504708) (lf 837764096207568940) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14161584323) (lf 1117004865827897420) (lf 14161584323) (lf 14161584323)) (node (lf 15101264032) (lf 7010438364923710062604) (lf 15101264032) (lf 15101264032)) (node (lf 3375389) (lf 8117414157129253093408) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1646761) (lf 3359067) (lf 891813887597920312) (lf 1646761)) (node (lf 1433647) (lf 100067638165556) (lf 1433647) (lf 1433647)) (node (lf 130306960629957) (lf 9371981942711529554020) (lf 130306960629957) (lf 130306960629957)) (node (lf 1859787) (lf 747675608838094862) (lf 1859787) (lf 1859787))) (node (node (lf 1220629) (lf 810743599364210734) (lf 1220629) (lf 1220629)) (node (lf 101716973740181) (lf 112162668904506) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232641372183) (lf 1022435872735952918) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007157) (lf 8560027921910960783380) (lf 2007157) (lf 2007157))) (node (node (lf 6375858209) (lf 113258758275150) (lf 6375858209) (lf 6375858209)) (node (lf 12685107371) (lf 14630649946) (lf 12685107371) (lf 12685107371)) (node (lf 123709890977997) (lf 124807321092158) (lf 123709890977997) (lf 123709890977997)) (node (lf 9335178535360133824700) (lf 8117360108436166410262) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8486322024707295297670) (lf 918828889500385324) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1026932878448541828) (lf 981897975981359182) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 134705812644005) (lf 6936714439023520940044) (lf 134705812644005) (lf 134705812644005)) (node (lf 3440941) (lf 990879885126402080) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1335435) (lf 3277113) (lf 972867685774458916) (lf 1335435)) (node (lf 15637815465) (lf 98967723868206) (lf 15637815465) (lf 15637815465)) (node (lf 5436416071) (lf 1135026961187029076) (lf 5436416071) (lf 5436416071)) (node (lf 1044962122311188646) (lf 855760900383555596) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 112711552868493) (lf 3309929) (lf 1044938474622943292) (lf 112711552868493)) (node (lf 8781505959783715651750) (lf 927840486801653812) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130855776895174) (lf 1022420478901846028) (lf 130855776895174) (lf 130855776895174)) (node (lf 15906480301) (lf 7305766415188206534670) (lf 15906480301) (lf 15906480301))) (node (node (lf 3825410071) (lf 1144013269854748679) (lf 3825410071) (lf 3825410071)) (node (lf 93696104730989123407855654) (lf 9371954898024021098554) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103972048137830297449857048) (lf 124805307940896) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8121147479) (lf 7010609506107596963860) (lf 8121147479) (lf 8121147479))) (node (node (lf 123156108083344) (lf 1026943869269082208) (lf 123156108083344) (lf 123156108083344)) (node (lf 138551150198964) (lf 16912449648) (lf 138551150198964) (lf 138551150198964)) (node (lf 6376087631) (lf 1044959922616074328) (lf 6376087631) (lf 6376087631)) (node (lf 8121098337) (lf 990874387568263190) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 319495) (lf 3342663) (lf 8117414165925346115632) (lf 319495)) (node (lf 33538124898341) (lf 136351119769646) (lf 33538124898341) (lf 33538124898341)) (node (lf 5302231115) (lf 9298140915524447191126) (lf 5302231115) (lf 5302231115)) (node (lf 136904835899593) (lf 6789068429939049660430) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1140973581) (lf 3473785) (lf 990896377935134782) (lf 1140973581)) (node (lf 97318457409680) (lf 9371981916323250487348) (lf 97318457409680) (lf 97318457409680)) (node (lf 101553901350691461298454544) (lf 1022399588717477908) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17114718415) (lf 8560280120191559106574) (lf 17114718415) (lf 17114718415))) (node (node (lf 14563942553) (lf 15033171975) (lf 14563942553) (lf 14563942553)) (node (lf 31339772813353) (lf 117661569302606) (lf 31339772813353) (lf 31339772813353)) (node (lf 12765696389844770185298) (lf 1022424878693253158) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 113643491687329514818043960) (lf 891794096388620308) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 88255274378863047984037892) (lf 1144050653854679160) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140200551866551) (lf 8265123241897275113548) (lf 140200551866551) (lf 140200551866551)) (node (lf 6510321745) (lf 6789068428839538032652) (lf 6510321745) (lf 6510321745)) (node (lf 3211535) (lf 7969786161343779700768) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1253511) (lf 3424597) (lf 7010609525898806263864) (lf 1253511)) (node (lf 103915728511117) (lf 8412697177994545545262) (lf 103915728511117) (lf 103915728511117)) (node (lf 51132727140421) (lf 1135026961187209306) (lf 51132727140421) (lf 51132727140421)) (node (lf 909355) (lf 8559964868217642598414) (lf 909355) (lf 909355))) (node (node (lf 792721505079378060) (lf 3539327) (lf 127550328914000) (lf 792721505079378060)) (node (lf 1482805) (lf 136351656640566) (lf 1482805) (lf 1482805)) (node (lf 51133264076821) (lf 81370505003028) (lf 51133264076821) (lf 51133264076821)) (node (lf 811059) (lf 7305631310497920057364) (lf 811059) (lf 811059))) (node (node (lf 4093812749) (lf 17046757502) (lf 4093812749) (lf 4093812749)) (node (lf 1116994424628641944) (lf 16912449620) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 6241869901) (lf 1022424879901212728) (lf 6241869901) (lf 6241869901)) (node (lf 2056411) (lf 8560009908611962896406) (lf 2056411) (lf 2056411))) (node (node (lf 56628540203047) (lf 11543412780) (lf 56628540203047) (lf 56628540203047)) (node (lf 8338874188302428700867) (lf 9372062994310682837068) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876195) (lf 6493974566855176880140) (lf 1876195) (lf 1876195)) (node (lf 3408159) (lf 7305766425083811184672) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9597722763) (lf 3490139) (lf 972878680890736696) (lf 9597722763)) (node (lf 91276186993368266130636814) (lf 9297996781644673400884) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1062970472097464516) (lf 9372063007504822370404) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1941613) (lf 7010555459613533536270) (lf 1941613) (lf 1941613))) (node (node (lf 83572884127876) (lf 981880385204600878) (lf 83572884127876) (lf 83572884127876)) (node (lf 101716973625493) (lf 123157785346106) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748167) (lf 124804636852246) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121131061) (lf 6789194534027151147028) (lf 8121131061) (lf 8121131061))) (node (node (lf 6375858191) (lf 125353251864660) (lf 6375858191) (lf 6375858191)) (node (lf 1548349) (lf 125359358771296) (lf 1548349) (lf 1548349)) (node (lf 123160135155916) (lf 1022435875822960708) (lf 123160135155916) (lf 123160135155916)) (node (lf 8523735135) (lf 8117396137233185439766) (lf 8523735135) (lf 8523735135))) (node (node (lf 3825541159) (lf 963864884029325356) (lf 3825541159) (lf 3825541159)) (node (lf 98530627489893313900199942) (lf 9371954909019137376334) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074085041039229124) (lf 6936768482219049484300) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3408175) (lf 972865486751203360) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 286731) (lf 3309873) (lf 792723699739787300) (lf 286731)) (node (lf 3825606697) (lf 9150548925446248644652) (lf 3825606697) (lf 3825606697)) (node (lf 118211393151171) (lf 9372062995410194464846) (lf 118211393151171) (lf 118211393151171)) (node (lf 1892455) (lf 792710506539778060) (lf 1892455) (lf 1892455))) (node (node (lf 11476787339) (lf 3375461) (lf 7969849227131725791292) (lf 11476787339)) (node (lf 105015240155307) (lf 119858847760436) (lf 105015240155307) (lf 105015240155307)) (node (lf 1062970472097415308) (lf 9372081023002843512934) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8389501029) (lf 8560081961807954444302) (lf 8389501029) (lf 8389501029))) (node (node (lf 5838921751) (lf 1144009971790233646) (lf 5838921751) (lf 5838921751)) (node (lf 6936804533563976614036) (lf 138550948364346) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 972895731106496662) (lf 1022418281220735008) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 7852564533) (lf 8117360107336654782484) (lf 7852564533) (lf 7852564533))) (node (node (lf 1318945) (lf 1026938371845161046) (lf 1318945) (lf 1318945)) (node (lf 8389107771) (lf 139653010145376) (lf 8389107771) (lf 8389107771)) (node (lf 69825498701915) (lf 124807857963078) (lf 69825498701915) (lf 69825498701915)) (node (lf 17114808510) (lf 846759198686937110) (lf 17114808510) (lf 17114808510)))) (node (node (node (lf 7158066364012550996100) (lf 3473723) (lf 8117414160427787976742) (lf 7158066364012550996100)) (node (lf 3959808043) (lf 8264979110216524578862) (lf 3959808043) (lf 3959808043)) (node (lf 5973352521) (lf 1117018059967332436) (lf 5973352521) (lf 5973352521)) (node (lf 57731273498665) (lf 882782499087351820) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1171471) (lf 3539307) (lf 8560280145480326545468) (lf 1171471)) (node (lf 1450033) (lf 8265105214304626065460) (lf 1450033) (lf 1450033)) (node (lf 53331750412365) (lf 1022435872064864268) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584211023) (lf 882783597659455502) (lf 7584211023) (lf 7584211023))) (node (node (lf 3825475609) (lf 13690830853) (lf 3825475609) (lf 3825475609)) (node (lf 105015777091751) (lf 13690896460) (lf 105015777091751) (lf 105015777091751)) (node (lf 136903762043033) (lf 1022420480512458788) (lf 136903762043033) (lf 136903762043033)) (node (lf 7986798679) (lf 846758100114833428) (lf 7986798679) (lf 7986798679))) (node (node (lf 11476967587) (lf 1117015861816655968) (lf 11476967587) (lf 11476967587)) (node (lf 34638576148527) (lf 927853680941187148) (lf 34638576148527) (lf 34638576148527)) (node (lf 8523604047) (lf 5903597691702104670220) (lf 8523604047) (lf 8523604047)) (node (lf 3514795) (lf 8560280124589605617686) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1630343) (lf 3490125) (lf 8560145030894435418160) (lf 1630343)) (node (lf 33538124849165) (lf 8265060175009817395246) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893214411) (lf 9298185951520720978006) (lf 13893214411) (lf 13893214411)) (node (lf 9150634525732254580904) (lf 666610816484802574) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 3288473613) (lf 3416479) (lf 1044942872669454404) (lf 3288473613)) (node (lf 3959857203) (lf 102266795671606) (lf 3959857203) (lf 3959857203)) (node (lf 5704933443) (lf 1022418280415428628) (lf 5704933443) (lf 5704933443)) (node (lf 62129856716849) (lf 6789077440436839301140) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14630928522) (lf 15436128358) (lf 14630928522) (lf 14630928522)) (node (lf 11511308765289616048152) (lf 13825343566) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14832853195) (lf 1022420481317765168) (lf 14832853195) (lf 14832853195)) (node (lf 136905574121688) (lf 8560262109091584475156) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 125905692565667) (lf 98967589650476) (lf 125905692565667) (lf 125905692565667)) (node (lf 139650796044470) (lf 9298167931624653324364) (lf 139650796044470) (lf 139650796044470)) (node (lf 6510288929) (lf 666609716033650700) (lf 6510288929) (lf 6510288929)) (node (lf 3293461) (lf 828750297735561248) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1384581) (lf 3473751) (lf 8560136028093227171896) (lf 1384581)) (node (lf 130304812884109) (lf 9298167915131978907694) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344237589254090412032012) (lf 1026943867859796064) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1958125) (lf 720654011073822734) (lf 1958125) (lf 1958125))) (node (node (lf 12013707411) (lf 918828890909671468) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337380) (lf 7896134305132256542774) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974708232082422267924) (lf 1022413882503069718) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2007219) (lf 6493992585651732906004) (lf 2007219) (lf 2007219))) (node (node (lf 1279072875734892556) (lf 112159246647372) (lf 1279072875734892556) (lf 1279072875734892556)) (node (lf 11585104751533025091626) (lf 14362214486) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 68725987057741) (lf 1044959920468590648) (lf 68725987057741) (lf 68725987057741)) (node (lf 114852565098911132447113276) (lf 6936723451720333836310) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 127005338427555) (lf 11543642156) (lf 127005338427555) (lf 127005338427555)) (node (lf 97926681115941660810297348) (lf 1144027563506171982) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731139018789) (lf 7305631306099873546252) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195173) (lf 8560145022098342395936) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138821) (lf 3506485) (lf 828752496758816804) (lf 1138821)) (node (lf 11879653543) (lf 9371954890327439704108) (lf 11879653543) (lf 11879653543)) (node (lf 7896134315035445444742) (lf 1026938369496236116) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108203214782563297027211302) (lf 7010609501709550452748) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1155085) (lf 3506533) (lf 7969876248729490063420) (lf 1155085)) (node (lf 131403519221927) (lf 136351522422836) (lf 131403519221927) (lf 131403519221927)) (node (lf 52232238784527) (lf 1022398488668962828) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389500973) (lf 828740403070435342) (lf 8389500973) (lf 8389500973))) (node (node (lf 819738705199775878) (lf 98964972666932) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9002857884217955877012) (lf 9298077849736501100602) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348821) (lf 855771898385514528) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712114357) (lf 7010591491709087449108) (lf 16712114357) (lf 16712114357))) (node (node (lf 6509830169) (lf 1117010364392734806) (lf 6509830169) (lf 6509830169)) (node (lf 8389107757) (lf 138553766936676) (lf 8389107757) (lf 8389107757)) (node (lf 6510338135) (lf 1044959921408114758) (lf 6510338135) (lf 6510338135)) (node (lf 8523849825) (lf 8560136009401529499670) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 565253) (lf 3547567) (lf 1044926379995037734) (lf 565253)) (node (lf 11611234443) (lf 11677630510) (lf 11611234443) (lf 11611234443)) (node (lf 14564270279) (lf 136347495825492) (lf 14564270279) (lf 14564270279)) (node (lf 62129454227529) (lf 76972122832908) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 113811198713999) (lf 3391859) (lf 891817186132803646) (lf 113811198713999)) (node (lf 11216124826914795094032) (lf 981883682330198068) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62127843434513) (lf 1022399588314824718) (lf 62127843434513) (lf 62127843434513)) (node (lf 7449927727) (lf 891790797853736974) (lf 7449927727) (lf 7449927727))) (node (node (lf 10805780631) (lf 13825531982) (lf 10805780631) (lf 10805780631)) (node (lf 100617327796375) (lf 125358016593996) (lf 100617327796375) (lf 100617327796375)) (node (lf 1008925627905540248) (lf 1022435873675477028) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8121147497) (lf 8117423157731438084116) (lf 8121147497) (lf 8121147497))) (node (node (lf 8338730055520019054755) (lf 126452897808486) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 69823216705583) (lf 1008918473160163404) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510338137) (lf 7010402336126691033100) (lf 6510338137) (lf 6510338137)) (node (lf 3211529) (lf 738678306127511584) (lf 3211529) (lf 3211529)))) (node (node (node (lf 335889) (lf 3490127) (lf 891809488611885104) (lf 335889)) (node (lf 90673421238057828838834188) (lf 8265069182209072152622) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13893198019) (lf 1144031961552912470) (lf 13893198019) (lf 13893198019)) (node (lf 893027) (lf 6789077437138304417806) (lf 893027) (lf 893027))) (node (node (lf 5436219409) (lf 3539325) (lf 990900775847329862) (lf 5436219409)) (node (lf 12148170915) (lf 113261912113206) (lf 12148170915) (lf 12148170915)) (node (lf 14698602707) (lf 1022421578950361108) (lf 14698602707) (lf 14698602707)) (node (lf 7583965233) (lf 8117243013746342936596) (lf 7583965233) (lf 7583965233))) (node (node (lf 119859250872458) (lf 1106032) (lf 119859250872458) (lf 119859250872458)) (node (lf 136901614297241) (lf 14362001492) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332555817037) (lf 124806381568048) (lf 53332555817037) (lf 53332555817037)) (node (lf 136904768684216) (lf 6493974572352735019030) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 6641602578041397330052) (lf 8264961094718503436332) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4765294659) (lf 9371972922318135263308) (lf 4765294659) (lf 4765294659)) (node (lf 15101296856) (lf 5903633720499123699724) (lf 15101296856) (lf 15101296856)) (node (lf 3277079) (lf 7010609512704666730528) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1646737) (lf 3227993) (lf 7969876246530466807864) (lf 1646737)) (node (lf 8707709976289488486540) (lf 1144009971320356910) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121509793849541) (lf 1144037459111051360) (lf 121509793849541) (lf 121509793849541)) (node (lf 1958115) (lf 6936714440123032567822) (lf 1958115) (lf 1958115))) (node (node (lf 14161207443) (lf 1026915281966759980) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593222676) (lf 9371972910223507357750) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 52232775721031) (lf 1022424877619511318) (lf 52232775721031) (lf 52232775721031)) (node (lf 1859763) (lf 7969732111551181389844) (lf 1859763) (lf 1859763))) (node (node (lf 6375612439) (lf 981897977524863054) (lf 6375612439) (lf 6375612439)) (node (lf 12819341499) (lf 123159932829786) (lf 12819341499) (lf 12819341499)) (node (lf 6241820749) (lf 124807186989116) (lf 6241820749) (lf 6241820749)) (node (lf 1139548161054703804) (lf 6936768487716607623190) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 8486285992611741450374) (lf 7600977387255553949740) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 918844288368394372) (lf 9298122896727891165262) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 130307766132933) (lf 8560009903114404757516) (lf 130307766132933) (lf 130307766132933)) (node (lf 3326245) (lf 8117459193125526880288) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138823) (lf 3473719) (lf 846766896207855652) (lf 1138823)) (node (lf 12416524453) (lf 1144008871808729132) (lf 12416524453) (lf 12416524453)) (node (lf 8486466157489704943750) (lf 1144031961552699476) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407143297191) (lf 846753702068322316) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5167751181) (lf 3457383) (lf 891816086621175868) (lf 5167751181)) (node (lf 105015105904807) (lf 9371864822732938641460) (lf 105015105904807) (lf 105015105904807)) (node (lf 100949364644900102929465358) (lf 1022408384273760268) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906676909) (lf 7969840194643703595022) (lf 15906676909) (lf 15906676909))) (node (node (lf 1253401) (lf 98964972896308) (lf 1253401) (lf 1253401)) (node (lf 34638441930775) (lf 1135009369000935482) (lf 34638441930775) (lf 34638441930775)) (node (lf 103971162662587912732344344) (lf 124805307826208) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1135043461982748852) (lf 8117396136133673811988) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 15033704600) (lf 119854284357637) (lf 15033704600) (lf 15033704600)) (node (lf 139100905971885) (lf 138553901154406) (lf 139100905971885) (lf 139100905971885)) (node (lf 69825364451415) (lf 127558583386192) (lf 69825364451415) (lf 69825364451415)) (node (lf 8389599345) (lf 8560145016600784257046) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 1613957) (lf 3162439) (lf 7305757426680649449520) (lf 1613957)) (node (lf 12550758563) (lf 125356003328046) (lf 12550758563) (lf 12550758563)) (node (lf 15638143177) (lf 1144050653250650196) (lf 15638143177) (lf 15638143177)) (node (lf 136904835916005) (lf 5534689832924518449166) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 927837190414786694) (lf 3539315) (lf 8117540274411494113342) (lf 927837190414786694)) (node (lf 797232803100295312) (lf 8486529193584326639668) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 101553901350691461298487368) (lf 124804099866638) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 17114718439) (lf 972855591146553358) (lf 17114718439) (lf 17114718439))) (node (node (lf 12416393365) (lf 14630821978) (lf 12416393365) (lf 12416393365)) (node (lf 855785096552431766) (lf 138552156323916) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1117015867454455960) (lf 1022418281623388198) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 8121032761) (lf 882786897133862932) (lf 8121032761) (lf 8121032761))) (node (node (lf 55528894308389) (lf 139647037456496) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523341879) (lf 8265105227498765598796) (lf 8523341879) (lf 8523341879)) (node (lf 6510338081) (lf 5903624713299868942348) (lf 6510338081) (lf 6510338081)) (node (lf 3326217) (lf 6936768493214165762080) (lf 3326217) (lf 3326217)))) (node (node (node (lf 598057) (lf 3293521) (lf 990888681353740336) (lf 598057)) (node (lf 103915460059277) (lf 1116988373153251374) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698504331) (lf 9371954915616207143002) (lf 14698504331) (lf 14698504331)) (node (lf 909411) (lf 675618014800035854) (lf 909411) (lf 909411))) (node (node (lf 10805715085) (lf 3441023) (lf 118753564754000) (lf 10805715085)) (node (lf 12282388627) (lf 123157516910646) (lf 12282388627) (lf 12282388627)) (node (lf 14698569875) (lf 972858890016981012) (lf 14698569875) (lf 14698569875)) (node (lf 974931) (lf 6936696429023057936404) (lf 974931) (lf 974931))) (node (node (lf 4093911053) (lf 16912523388) (lf 4093911053) (lf 4093911053)) (node (lf 1116994424628740264) (lf 15435874388) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 68725718605909) (lf 1044959919931719728) (lf 68725718605909) (lf 68725718605909)) (node (lf 1007675) (lf 720658409120333846) (lf 1007675) (lf 1007675))) (node (node (lf 8412526040113757855876) (lf 9371783753541599313964) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13624729795) (lf 1135019264605814860) (lf 13624729795) (lf 13624729795)) (node (lf 1859683) (lf 675616915288408076) (lf 1859683) (lf 1859683)) (node (lf 3490077) (lf 846764697184600096) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7379454317793767374980) (lf 3391835) (lf 972878680488017976) (lf 7379454317793767374980)) (node (lf 26941189316623) (lf 9150404814656219037748) (lf 26941189316623) (lf 26941189316623)) (node (lf 121509793800333) (lf 1135032458745348196) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859755) (lf 8117315068041846112270) (lf 1859755) (lf 1859755))) (node (node (lf 5704687637) (lf 11678031918) (lf 5704687637) (lf 5704687637)) (node (lf 103915996995749) (lf 113262180548666) (lf 103915996995749) (lf 103915996995749)) (node (lf 103367511432038939215151174) (lf 1022438071759241238) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389599349) (lf 6494001592850987663380) (lf 8389599349) (lf 8389599349))) (node (node (lf 4228046863) (lf 1144027564110495822) (lf 4228046863) (lf 4228046863)) (node (lf 12819325107) (lf 136354072559706) (lf 12819325107) (lf 12819325107)) (node (lf 139103322218715) (lf 1044959920871243838) (lf 139103322218715) (lf 139103322218715)) (node (lf 2089087) (lf 792716004097916950) (lf 2089087) (lf 2089087))) (node (node (lf 1384489) (lf 9298077842039919706156) (lf 1384489) (lf 1384489)) (node (lf 1026932878649892996) (lf 9298140911126400680014) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 128108474179749) (lf 7010501415318493364236) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457325) (lf 87967239110688) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597579) (lf 3309881) (lf 990882084283973668) (lf 1597579)) (node (lf 15637881001) (lf 8043591159733843034158) (lf 15637881001) (lf 15637881001)) (node (lf 5973286983) (lf 123152819290196) (lf 5973286983) (lf 5973286983)) (node (lf 1071983720075411622) (lf 8117423153333391573004) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 774698310208405636) (lf 3359083) (lf 8117540273311982485564) (lf 774698310208405636)) (node (lf 8781442908838841073806) (lf 963869282075836468) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 113813011087502) (lf 1022421578413490188) (lf 113813011087502) (lf 113813011087502)) (node (lf 1135037413527748780) (lf 855761999895183374) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 5972893719) (lf 12214902838) (lf 5972893719) (lf 5972893719)) (node (lf 93696104730988573316399126) (lf 1135009369001164858) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709622509769) (lf 1044959918857977888) (lf 123709622509769) (lf 123709622509769)) (node (lf 8121147447) (lf 7231970434992514236436) (lf 8121147447) (lf 8121147447))) (node (node (lf 1335331) (lf 1026943869403299936) (lf 1335331) (lf 1335331)) (node (lf 138551150198956) (lf 17046683760) (lf 138551150198956) (lf 138551150198956)) (node (lf 8523604059) (lf 124809334472796) (lf 8523604059) (lf 8523604059)) (node (lf 1729451534196801632) (lf 82469680971798) (lf 1729451534196801632) (lf 1729451534196801632)))) (node (node (node (lf 581639) (lf 3375437) (lf 846773493277622320) (lf 581639)) (node (lf 24741897609229) (lf 138550143057966) (lf 24741897609229) (lf 24741897609229)) (node (lf 5167996995) (lf 9371927891819419615318) (lf 5167996995) (lf 5167996995)) (node (lf 136904835899561) (lf 6936642382528994508814) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 2214731791) (lf 3187075) (lf 8560280146579838173246) (lf 2214731791)) (node (lf 97318457376912) (lf 1135006070466281524) (lf 97318457376912) (lf 97318457376912)) (node (lf 101553901350691461164236816) (lf 1022405086275698708) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 17114718383) (lf 1044913185855619086) (lf 17114718383) (lf 17114718383))) (node (node (lf 14564139161) (lf 15033491552) (lf 14564139161) (lf 14564139161)) (node (lf 66524279136309) (lf 119860592590926) (lf 66524279136309) (lf 66524279136309)) (node (lf 12765696389844770185290) (lf 1022425978204897318) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 136905641238745) (lf 990873288056635412) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 88255274414891845003001860) (lf 1144052852877934716) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140200551866543) (lf 981896876469731404) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332555735073) (lf 6936642381429482881036) (lf 53332555735073) (lf 53332555735073)) (node (lf 3244303) (lf 792721501656055840) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1384583) (lf 3473749) (lf 846777890384609336) (lf 1384583)) (node (lf 130304812916909) (lf 981880383795314734) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535388872717) (lf 1144034160576168026) (lf 44535388872717) (lf 44535388872717)) (node (lf 811083) (lf 6493974567954688507918) (lf 811083) (lf 811083))) (node (node (lf 1204243) (lf 3277185) (lf 8560280160873489334360) (lf 1204243)) (node (lf 33538930286629) (lf 138550679928886) (lf 33538930286629) (lf 33538930286629)) (node (lf 48933972254741) (lf 124804502634516) (lf 48933972254741) (lf 48933972254741)) (node (lf 679987) (lf 720657309608706068) (lf 679987) (lf 679987))) (node (node (lf 6241296397) (lf 112159112200268) (lf 6241296397) (lf 6241296397)) (node (lf 1116994424494424216) (lf 17046683732) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 8389369947) (lf 124806918438968) (lf 8389369947) (lf 8389369947)) (node (lf 2056379) (lf 6936714444521079078934) (lf 2056379) (lf 2056379))) (node (node (lf 88858040197222780681601030) (lf 117659287601196) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1613893) (lf 9372081008709192351820) (lf 1613893) (lf 1613893)) (node (lf 1892579) (lf 6789122472035066576908) (lf 1892579) (lf 1892579)) (node (lf 3473695) (lf 855771895499833376) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1155211) (lf 3539291) (lf 990893079400251448) (lf 1155211)) (node (lf 91277957943850287122169894) (lf 112162266251316) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 990904631520952460) (lf 9372081021903331885156) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584194661) (lf 7305703364793423233038) (lf 7584194661) (lf 7584194661))) (node (node (lf 810731505810817156) (lf 1008901982968873006) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702591025317) (lf 125356808634426) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441748119) (lf 1044959918186889238) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566565) (lf 6936768486617095995412) (lf 8389566565) (lf 8389566565))) (node (node (lf 1288081174635479062) (lf 9060614228) (lf 1288081174635479062) (lf 1288081174635479062)) (node (lf 4094124085) (lf 126458870415456) (lf 4094124085) (lf 4094124085)) (node (lf 138553499295962) (lf 1022438074846249028) (lf 138553499295962) (lf 138553499295962)) (node (lf 8523604031) (lf 828744801116946454) (lf 8523604031) (lf 8523604031))) (node (node (lf 7046766631) (lf 94565516869676) (lf 7046766631) (lf 7046766631)) (node (lf 98531217785703672605851654) (lf 1026933972255146062) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074085041039229092) (lf 7010555458514021908492) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440943) (lf 990879885260718112) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 286739) (lf 3375413) (lf 8117360116132747804708) (lf 286739)) (node (lf 7046832169) (lf 9371909854331165917228) (lf 7046832169) (lf 7046832169)) (node (lf 127007486173379) (lf 9372081009808703979598) (lf 127007486173379) (lf 127007486173379)) (node (lf 57731273252903) (lf 8560081960708442816524) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 13624270987) (lf 3391845) (lf 8117423179721670639676) (lf 13624270987)) (node (lf 97318524510351) (lf 123157382692916) (lf 97318524510351) (lf 97318524510351)) (node (lf 1695823) (lf 1135043453861691504) (lf 1695823) (lf 1695823)) (node (lf 7315693645) (lf 6936804512115580141582) (lf 7315693645) (lf 7315693645))) (node (node (lf 84023517546404981246148614) (lf 12080685108) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857885867424759972) (lf 139650460008506) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 118761685827734) (lf 1022420480244023328) (lf 118761685827734) (lf 118761685827734)) (node (lf 7852433461) (lf 792714904586289172) (lf 7852433461) (lf 7852433461))) (node (node (lf 270361) (lf 1035945571099918422) (lf 270361) (lf 270361)) (node (lf 4094074925) (lf 126459138850916) (lf 4094074925) (lf 4094074925)) (node (lf 6510338139) (lf 1022435875957178438) (lf 6510338139) (lf 6510338139)) (node (lf 140204511707326) (lf 7969840199041750106134) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 106501) (lf 3506491) (lf 846767995719483430) (lf 106501)) (node (lf 11745468587) (lf 9297996778346138517550) (lf 11745468587) (lf 11745468587)) (node (lf 7047094345) (lf 126451354222676) (lf 7047094345) (lf 7047094345)) (node (lf 66528037642343) (lf 8560172032700990390284) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5301739535) (lf 3285391) (lf 8117450202418946539582) (lf 5301739535)) (node (lf 62125695688749) (lf 963869283820683316) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843434573) (lf 1022438071088152588) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584210991) (lf 882783598598979598) (lf 7584210991) (lf 7584210991))) (node (node (lf 5972959257) (lf 13691297868) (lf 5972959257) (lf 5972959257)) (node (lf 105015777091735) (lf 117661435084876) (lf 105015777091735) (lf 105015777091735)) (node (lf 136904298930377) (lf 1022424878559035428) (lf 136904298930377) (lf 136904298930377)) (node (lf 7986798647) (lf 8560136008302017871892) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013838499) (lf 125353386180708) (lf 12013838499) (lf 12013838499)) (node (lf 4228341815) (lf 9371873843126332932172) (lf 4228341815) (lf 4228341815)) (node (lf 1843297) (lf 6493893502061884063756) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 1044917583902130198) (lf 3547567) (lf 3547567)))) (node (node (node (lf 598023) (lf 3408207) (lf 882802289357127728) (lf 598023)) (node (lf 90671650296583557193433100) (lf 918829989012013102) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13758980291) (lf 1035945569556414550) (lf 13758980291) (lf 13758980291)) (node (lf 1117020816129196200) (lf 5903633721598635327502) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 5435957261) (lf 3441021) (lf 8560262135479863541828) (lf 5435957261)) (node (lf 3959873587) (lf 8264979114614571089974) (lf 3959873587) (lf 3959873587)) (node (lf 5704933395) (lf 828743703551475732) (lf 5704933395) (lf 5704933395)) (node (lf 7584161873) (lf 6936651393026784149524) (lf 7584161873) (lf 7584161873))) (node (node (lf 14631256210) (lf 917509) (lf 14631256210) (lf 14631256210)) (node (lf 101717107974297) (lf 136353267253326) (lf 101717107974297) (lf 101717107974297)) (node (lf 1126020867820241098) (lf 1130506872374657072) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 136905574121656) (lf 990873288190951444) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 125906229436579) (lf 810742498443296812) (lf 125906229436579) (lf 125906229436579)) (node (lf 139650796044462) (lf 9371954907919625748556) (lf 139650796044462) (lf 139650796044462)) (node (lf 6510223393) (lf 8117234002149041668108) (lf 6510223393) (lf 6510223393)) (node (lf 3326229) (lf 7969822190140798730272) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1646725) (lf 3490135) (lf 7969849224932702535736) (lf 1646725)) (node (lf 6936768500368374268044) (lf 9371954891426951331886) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939109294114947084) (lf 9371972933313251541088) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941731) (lf 8117288046444081840142) (lf 1941731) (lf 1941731))) (node (node (lf 14161191059) (lf 94566926155820) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 9371873831031705026614) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726246480931749908) (lf 1022418280549646358) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056419) (lf 6936714443421567451156) (lf 2056419) (lf 2056419))) (node (node (lf 1279072875734794252) (lf 1117004866700378188) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 11585104750433446281258) (lf 136353804124246) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 6510321741) (lf 1022424880169648188) (lf 6510321741) (lf 6510321741)) (node (lf 139104664395965) (lf 747680006884605974) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 127005875298467) (lf 136350985551916) (lf 127005875298467) (lf 127005875298467)) (node (lf 97926681115943860034904068) (lf 8265105228598277226574) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 107598678076773038304280644) (lf 720652911562194956) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227941) (lf 882793493264105504) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204357) (lf 3522869) (lf 7010609514903689986084) (lf 1204357)) (node (lf 12416524455) (lf 1026915280557473836) (lf 12416524455) (lf 12416524455)) (node (lf 8486430125394151096454) (lf 1035945568885194836) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407277777095) (lf 7231970430594467725324) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5167489035) (lf 3359079) (lf 8117450201319434911804) (lf 5167489035)) (node (lf 105015240155279) (lf 138550545711156) (lf 105015240155279) (lf 105015240155279)) (node (lf 52232104501263) (lf 1022399588180606988) (lf 52232104501263) (lf 52232104501263)) (node (lf 7315497005) (lf 8560117990604973473806) (lf 7315497005) (lf 7315497005))) (node (node (lf 963853893275631750) (lf 1008905281503756340) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9002857885867424645268) (lf 8265069188806141919290) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526426882133) (lf 1130507970812559392) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980549861) (lf 7231952420594004721684) (lf 16980549861) (lf 16980549861))) (node (node (lf 6509830161) (lf 1135024762163740677) (lf 6509830161) (lf 6509830161)) (node (lf 103916399665325) (lf 139653278580836) (lf 103916399665325) (lf 103916399665325)) (node (lf 6510338127) (lf 124809065988176) (lf 6510338127) (lf 6510338127)) (node (lf 8523817073) (lf 855766397941694486) (lf 8523817073) (lf 8523817073)))) (node (node (node (lf 1155205) (lf 3178821) (lf 6936804530807277813808) (lf 1155205)) (node (lf 11745452195) (lf 117659421818926) (lf 11745452195) (lf 11745452195)) (node (lf 15638012103) (lf 138546787516500) (lf 15638012103) (lf 15638012103)) (node (lf 62129454227497) (lf 1044912086343876620) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 783705509597364358) (lf 3424627) (lf 972881979022901310) (lf 783705509597364358)) (node (lf 11216124826914660876304) (lf 9371927873127721943092) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62128917192781) (lf 1022405085873045518) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523735119) (lf 990869989521752078) (lf 8523735119) (lf 8523735119))) (node (node (lf 12416393367) (lf 1089620) (lf 12416393367) (lf 12416393367)) (node (lf 855785096552530086) (lf 126457528238156) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1117015867454570648) (lf 124805576376356) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8121147481) (lf 855765299369590804) (lf 8121147481) (lf 8121147481))) (node (node (lf 1351717) (lf 138547391594608) (lf 1351717) (lf 1351717)) (node (lf 8523341883) (lf 112157702914124) (lf 8523341883) (lf 8523341883)) (node (lf 53332690018337) (lf 639588118269378572) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227913) (lf 6789149504627947126816) (lf 3227913) (lf 3227913)))) (node (node (node (lf 598033) (lf 3178833) (lf 891809489551409200) (lf 598033)) (node (lf 90673421238059478307602444) (lf 8486430111093989425198) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14698537163) (lf 9298276023513268551766) (lf 14698537163) (lf 14698537163)) (node (lf 1007725) (lf 6936651389728249266190) (lf 1007725) (lf 1007725))) (node (node (lf 9731956877) (lf 3359103) (lf 972886377472131142) (lf 9731956877)) (node (lf 12148170899) (lf 12214501430) (lf 12148170899) (lf 12148170899)) (node (lf 14430134467) (lf 1022424877485293588) (lf 14430134467) (lf 14430134467)) (node (lf 958563) (lf 675621314274443284) (lf 958563) (lf 958563))) (node (node (lf 2214764557) (lf 16643981317) (lf 2214764557) (lf 2214764557)) (node (lf 136901614280873) (lf 14630469716) (lf 136901614280873) (lf 136901614280873)) (node (lf 68725987057755) (lf 1022435874480783408) (lf 68725987057755) (lf 68725987057755)) (node (lf 1024123) (lf 6789122477532624715798) (lf 1024123) (lf 1024123))) (node (node (lf 8412490009117514285188) (lf 9371765739143089799212) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13356277955) (lf 1035940071998275660) (lf 13356277955) (lf 13356277955)) (node (lf 123709823844512) (lf 6493929530858903093260) (lf 123709823844512) (lf 123709823844512)) (node (lf 3293463) (lf 7231970441589584003104) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1384601) (lf 3277145) (lf 8117450199120411656248) (lf 1384601)) (node (lf 8707709974640019669132) (lf 9298276001523035996206) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 112713566560397) (lf 9298276029010826690656) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958091) (lf 738668409583337486) (lf 1958091) (lf 1958091))) (node (node (lf 1466515) (lf 1116987274514333740) (lf 1466515) (lf 1466515)) (node (lf 103916265447603) (lf 1144014369366868022) (lf 103916265447603) (lf 103916265447603)) (node (lf 52232775720983) (lf 1022425977131155478) (lf 52232775720983) (lf 52232775720983)) (node (lf 1728691) (lf 8117306064141126238228) (lf 1728691) (lf 1728691))) (node (node (lf 4228128783) (lf 1008919575289135182) (lf 4228128783) (lf 4228128783)) (node (lf 103916399648939) (lf 125358956118106) (lf 103916399648939) (lf 103916399648939)) (node (lf 8389369941) (lf 1044959920737026108) (lf 8389369941) (lf 8389369941)) (node (lf 1139548161054572732) (lf 7010555464011580047382) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 8486322021408760414342) (lf 7896125292435443646508) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8412634141899923931268) (lf 9371909873022863589454) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307766132901) (lf 6493992581253686394892) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162407) (lf 891800693458386976) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204359) (lf 3178809) (lf 8117423166527531106340) (lf 1204359)) (node (lf 15637749925) (lf 9372080991117006307372) (lf 15637749925) (lf 15637749925)) (node (lf 1646665) (lf 1008926169741606996) (lf 1646665) (lf 1646665)) (node (lf 1071984270166999238) (lf 8560136003903971360780) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 81000834017446539126980612) (lf 3506535) (lf 972880879511273532) (lf 81000834017446539126980612)) (node (lf 105015105872015) (lf 7896134304032744914996) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364644899552838074382) (lf 1022413881831981068) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980484301) (lf 8117414147233648443406) (lf 16980484301) (lf 16980484301))) (node (node (lf 1677910037) (lf 1116991672560844852) (lf 1677910037) (lf 1677910037)) (node (lf 31339772698647) (lf 963872582355566650) (lf 31339772698647) (lf 31339772698647)) (node (lf 103972048106303450790821912) (lf 1022435873407041568) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8523817079) (lf 828743701605318676) (lf 8523817079) (lf 8523817079))) (node (node (lf 15033704592) (lf 119854284357639) (lf 15033704592) (lf 15033704592)) (node (lf 103916332548268) (lf 139653412798566) (lf 103916332548268) (lf 103916332548268)) (node (lf 6376087639) (lf 1022438076188426328) (lf 6376087639) (lf 6376087639)) (node (lf 8389599329) (lf 8117450180428713984022) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 122887) (lf 3211591) (lf 846773492338098224) (lf 122887)) (node (lf 12550758539) (lf 126455514972206) (lf 12550758539) (lf 12550758539)) (node (lf 1044953874296258756) (lf 1144052852273938516) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 128108608659625) (lf 5903624714399380570126) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 927837190347636870) (lf 3252619) (lf 972881979425620030) (lf 927837190347636870)) (node (lf 97318457409704) (lf 1026919678603984948) (lf 97318457409704) (lf 97318457409704)) (node (lf 101553310987325458780586000) (lf 1022438071222370318) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040911055) (lf 8560262105793049591822) (lf 16040911055) (lf 16040911055))) (node (node (lf 14563877013) (lf 15033171973) (lf 14563877013) (lf 14563877013)) (node (lf 855784546461073558) (lf 139651667968076) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1794139) (lf 1022420480646676518) (lf 1794139) (lf 1794139)) (node (lf 8120901689) (lf 8560172037099036901396) (lf 8120901689) (lf 8120901689))) (node (node (lf 55528894341157) (lf 1135043454599921784) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341871) (lf 963882477960216652) (lf 8523341871) (lf 8523341871)) (node (lf 6510321753) (lf 6051198665889813790732) (lf 6510321753) (lf 6510321753)) (node (lf 3244301) (lf 7010555469509138186272) (lf 3244301) (lf 3244301)))) (node (node (node (lf 79791760605869320014184452) (lf 3342673) (lf 8560280138883256778800) (lf 79791760605869320014184452)) (node (lf 103915728511141) (lf 1135002771931168814) (lf 103915728511141) (lf 103915728511141)) (node (lf 1679437) (lf 1026940569324912730) (lf 1679437) (lf 1679437)) (node (lf 1007727) (lf 8117243010447808053262) (lf 1007727) (lf 1007727))) (node (node (lf 11879456909) (lf 3473791) (lf 120952588042320) (lf 11879456909)) (node (lf 12550824099) (lf 126456051843126) (lf 12550824099) (lf 12550824099)) (node (lf 981902380672499858) (lf 1022435872601735188) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 974899) (lf 7010483405318030360596) (lf 974899) (lf 974899))) (node (node (lf 6241394701) (lf 16912539772) (lf 6241394701) (lf 6241394701)) (node (lf 1116994424628740248) (lf 917588) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 6241869909) (lf 846777891659677752) (lf 6241869909) (lf 6241869909)) (node (lf 2072827) (lf 8117288050842128351254) (lf 2072827) (lf 2072827))) (node (node (lf 1368103) (lf 112161729380396) (lf 1368103) (lf 1368103)) (node (lf 14161600707) (lf 1144026463994773580) (lf 14161600707) (lf 14161600707)) (node (lf 827491) (lf 8117243009348296425484) (lf 827491) (lf 827491)) (node (lf 3522845) (lf 8560136014899087638560) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1138699) (lf 3440987) (lf 101161378644024) (lf 1138699)) (node (lf 25841409253391) (lf 102266661453876) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886822541) (lf 1144039658134306916) (lf 130305886822541) (lf 130305886822541)) (node (lf 1663147) (lf 747675609777618958) (lf 1663147) (lf 1663147))) (node (node (lf 83418980840614172431630340) (lf 918829990421299246) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916265447589) (lf 12482936890) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038939215151126) (lf 1130524462816133142) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121131109) (lf 6789149498030877360148) (lf 8121131109) (lf 8121131109))) (node (node (lf 6375530511) (lf 123154228576340) (lf 6375530511) (lf 6375530511)) (node (lf 12819325099) (lf 138553095848026) (lf 12819325099) (lf 12819325099)) (node (lf 139103053766861) (lf 1022425980218163268) (lf 139103053766861) (lf 139103053766861)) (node (lf 8523800687) (lf 8560081966206000955414) (lf 8523800687) (lf 8523800687))) (node (node (lf 2751782949) (lf 8265069181109560524844) (lf 2751782949) (lf 2751782949)) (node (lf 1630279) (lf 9371927887421373104206) (lf 1630279) (lf 1630279)) (node (lf 134706081079461) (lf 8117306059743079727116) (lf 134706081079461) (lf 134706081079461)) (node (lf 3506477) (lf 1044923081460154400) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1335443) (lf 3359035) (lf 6936768496512700645414) (lf 1335443)) (node (lf 1400875) (lf 100067235512366) (lf 1400875) (lf 1400875)) (node (lf 7047028807) (lf 1135030259721961556) (lf 7047028807) (lf 7047028807)) (node (lf 1908841) (lf 855760901323079692) (lf 1908841) (lf 1908841))) (node (node (lf 918813498284261508) (lf 3391851) (lf 972880879913992252) (lf 918813498284261508)) (node (lf 8781505959783715651726) (lf 98963563380788) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130855776895118) (lf 1022424876948422668) (lf 130855776895118) (lf 130855776895118)) (node (lf 1957999) (lf 8117423154432903200782) (lf 1957999) (lf 1957999))) (node (node (lf 2214797333) (lf 12214919222) (lf 2214797333) (lf 2214797333)) (node (lf 105015777091763) (lf 1144016568390123578) (lf 105015777091763) (lf 105015777091763)) (node (lf 136904298930391) (lf 1022408385884373028) (lf 136904298930391) (lf 136904298930391)) (node (lf 8523800679) (lf 846758099175309332) (lf 8523800679) (lf 8523800679))) (node (node (lf 2617548835) (lf 1035951068658057312) (lf 2617548835) (lf 2617548835)) (node (lf 1135011022429913260) (lf 138555109113976) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 69825364418639) (lf 1044959922884509788) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162371) (lf 1044917583902015510) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1171591) (lf 3391821) (lf 8560136023695180660784) (lf 1171591)) (node (lf 33538393350181) (lf 139649654702126) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107537483) (lf 1008923971792142422) (lf 6107537483) (lf 6107537483)) (node (lf 1117020816129425608) (lf 7010429358823966933006) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 3288473615) (lf 3219847) (lf 891820483728162884) (lf 3288473615)) (node (lf 97318323159184) (lf 1144013269855240244) (lf 97318323159184) (lf 97318323159184)) (node (lf 1728595) (lf 1022407285298987028) (lf 1728595) (lf 1728595)) (node (lf 16040714415) (lf 5903633724897170210836) (lf 16040714415) (lf 16040714415))) (node (node (lf 14698373267) (lf 15301910628) (lf 14698373267) (lf 14698373267)) (node (lf 11511025036863824265240) (lf 123159127523406) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12765696388745191374922) (lf 124805710479398) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 136905641238713) (lf 81370169344020) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 88255274414894044227608580) (lf 95669054717996) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 140200551833775) (lf 9298140910026889052236) (lf 140200551833775) (lf 140200551833775)) (node (lf 6510321697) (lf 7010429357724455305228) (lf 6510321697) (lf 6510321697)) (node (lf 3178773) (lf 8560081971703559094304) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1646727) (lf 3490133) (lf 7969840217733447778360) (lf 1646727)) (node (lf 130304007577741) (lf 9150566940944269787182) (lf 130304007577741) (lf 130304007577741)) (node (lf 51132727140365) (lf 9372063002007264231514) (lf 51132727140365) (lf 51132727140365)) (node (lf 811051) (lf 6789122473134578204686) (lf 811051) (lf 811051))) (node (node (lf 1543675923) (lf 783720902088310828) (lf 1044953867785846872) (lf 1543675923)) (node (lf 33538930286613) (lf 139650191573046) (lf 33538930286613) (lf 33538930286613)) (node (lf 51132995510293) (lf 1044959918052671508) (lf 51132995510293) (lf 51132995510293)) (node (lf 111830139851395718072385586) (lf 8117288049742616723476) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6241624085) (lf 1008918475777507404) (lf 6241624085) (lf 6241624085)) (node (lf 1531963) (lf 119861129461846) (lf 1531963) (lf 1531963)) (node (lf 53332555767885) (lf 1022435875017654328) (lf 53332555767885) (lf 53332555767885)) (node (lf 2072701) (lf 7010501420816051503126) (lf 2072701) (lf 2072701))) (node (node (lf 88859811120682653817520134) (lf 119858310889516) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 55530505150531) (lf 963883575726997582) (lf 55530505150531) (lf 55530505150531)) (node (lf 1859779) (lf 6936696424625011425292) (lf 1859779) (lf 1859779)) (node (lf 3490079) (lf 7969849211738563002400) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11476770955) (lf 3318163) (lf 1044936275599802424) (lf 11476770955)) (node (lf 91277957943850287122169870) (lf 113261777895476) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062962225558880396) (lf 1135033558256975974) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8389533805) (lf 792711605111881742) (lf 8389533805) (lf 8389533805))) (node (node (lf 98966046916740) (lf 95666438012974) (lf 98966046916740) (lf 98966046916740)) (node (lf 134702591025301) (lf 126456320278586) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441649815) (lf 1022407286104293408) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566549) (lf 7010555462912068419604) (lf 8389566549) (lf 8389566549))) (node (node (lf 1288081174635479054) (lf 136348368306260) (lf 1288081174635479054) (lf 1288081174635479054)) (node (lf 68723570860085) (lf 15033303136) (lf 68723570860085) (lf 68723570860085)) (node (lf 138553297944780) (lf 124807723860036) (lf 138553297944780) (lf 138553297944780)) (node (lf 115457101795695841518534718) (lf 7010609507207108591638) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 3288670245) (lf 1116987273641623596) (lf 3288670245) (lf 3288670245)) (node (lf 98531217821732469624815622) (lf 1135020364117442638) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8707908163813707907236) (lf 7231916387398939181068) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3457327) (lf 1044923081460269088) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 548899) (lf 3424565) (lf 792723700679311396) (lf 548899)) (node (lf 7046897705) (lf 981879284283686956) (lf 7046897705) (lf 7046897705)) (node (lf 127008023044291) (lf 981902372551442516) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563847118798918) (lf 6936804511016068513804) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1400971) (lf 3424613) (lf 855787289602146364) (lf 1400971)) (node (lf 105015240155303) (lf 125356405981236) (lf 105015240155303) (lf 105015240155303)) (node (lf 52232238784583) (lf 1144052852273938544) (lf 52232238784583) (lf 52232238784583)) (node (lf 7315693613) (lf 7305739393590442262542) (lf 7315693613) (lf 7315693613))) (node (node (lf 118207768879251) (lf 12080701492) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857885867424759956) (lf 7600977394952135344186) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 118211594469526) (lf 855771896774901792) (lf 118211594469526) (lf 118211594469526)) (node (lf 16980582645) (lf 8560081965106489327636) (lf 16980582645) (lf 16980582645))) (node (node (lf 270353) (lf 117656804786262) (lf 270353) (lf 270353)) (node (lf 68723570810925) (lf 15301738596) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332690001999) (lf 1022438074980466758) (lf 53332690001999) (lf 53332690001999)) (node (lf 8523849849) (lf 8117414151631694954518) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 172037) (lf 3522875) (lf 855775194974240806) (lf 172037)) (node (lf 11611234467) (lf 112161863598126) (lf 11611234467) (lf 11611234467)) (node (lf 7047159881) (lf 1117019159478976596) (lf 7047159881) (lf 7047159881)) (node (lf 62129454243913) (lf 8117459182130410602508) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 5301985295) (lf 3482023) (lf 882809986878046270) (lf 5301985295)) (node (lf 62125695672337) (lf 9150548929844295155764) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843434569) (lf 124803965763596) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523735143) (lf 8560172033800502018062) (lf 8523735143) (lf 8523735143))) (node (node (lf 5973155865) (lf 13690830855) (lf 5973155865) (lf 5973155865)) (node (lf 101717107859607) (lf 119860458373196) (lf 101717107859607) (lf 101717107859607)) (node (lf 136904298930329) (lf 1022425978070679588) (lf 136904298930329) (lf 136904298930329)) (node (lf 7986667575) (lf 7231979442191768993812) (lf 7986667575) (lf 7986667575))) (node (node (lf 11476983971) (lf 1117018060839911524) (lf 11476983971) (lf 11476983971)) (node (lf 69823216705591) (lf 963882476215369804) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510338141) (lf 6789041407241773760524) (lf 6510338141) (lf 6510338141)) (node (lf 3383707) (lf 7010501426313609642016) (lf 3383707) (lf 3383707)))) (node (node (node (lf 598021) (lf 3440975) (lf 8117450194722365145136) (lf 598021)) (node (lf 90673421238059478307651620) (lf 9371864819434403758126) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698520779) (lf 9298194958719975735382) (lf 14698520779) (lf 14698520779)) (node (lf 1117020815994978472) (lf 6124994650483552600078) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 3288604689) (lf 3473789) (lf 990899676470018116) (lf 3288604689)) (node (lf 12282405043) (lf 9371783759039157452854) (lf 12282405043) (lf 12282405043)) (node (lf 6107619411) (lf 1022420479438716948) (lf 6107619411) (lf 6107619411)) (node (lf 7584161841) (lf 7010438369321756573716) (lf 7584161841) (lf 7584161841))) (node (node (lf 14631256202) (lf 1089648) (lf 14631256202) (lf 14631256202)) (node (lf 136901614297269) (lf 138552290541646) (lf 136901614297269) (lf 136901614297269)) (node (lf 1810525) (lf 1022421580829409328) (lf 1810525) (lf 1810525)) (node (lf 136905573990584) (lf 8560280123490093989908) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 99517413531813) (lf 9371756731943835041836) (lf 99517413531813) (lf 99517413531813)) (node (lf 139650796011694) (lf 1026932872743518284) (lf 139650796011694) (lf 139650796011694)) (node (lf 106389051217826615441096736) (lf 666609716973174796) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3162391) (lf 8117396142730743578656) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1253521) (lf 3178841) (lf 855785090578890808) (lf 1253521)) (node (lf 8707709976289488486564) (lf 1116988373153480750) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939107644646129676) (lf 1035951067114553440) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941707) (lf 720654012013346830) (lf 1941707) (lf 1941707))) (node (node (lf 1237139) (lf 981879285692973100) (lf 1237139) (lf 1237139)) (node (lf 93091568007182266614972436) (lf 9371909859828724056118) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 102762974726248130400518164) (lf 1022420479572934678) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056403) (lf 7231862348601457147924) (lf 2056403) (lf 2056403))) (node (node (lf 2214780943) (lf 1144026464598868044) (lf 2214780943) (lf 2214780943)) (node (lf 11585104751532957909034) (lf 138552827412566) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 8389402717) (lf 124807186874428) (lf 8389402717) (lf 8389402717)) (node (lf 139104127525053) (lf 8117315072439892623382) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 127005875364007) (lf 138550008840236) (lf 127005875364007) (lf 127005875364007)) (node (lf 125907840311491) (lf 8412679181188222074958) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678076773038304280612) (lf 8117288045344570212364) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260709) (lf 8117450185926272122912) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 846766895268331556) (lf 1335429)) (node (lf 15637749927) (lf 9150620983040286703660) (lf 15637749927) (lf 15637749927)) (node (lf 8486466154191170060422) (lf 117655261069396) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407277777063) (lf 846753701128798220) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 3020038157) (lf 3408231) (lf 882808887366418492) (lf 3020038157)) (node (lf 131404458762415) (lf 139650057355316) (lf 131404458762415) (lf 131404458762415)) (node (lf 100949364644900102929465414) (lf 1022405085738827788) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980484325) (lf 7010609502809062080526) (lf 16980484325) (lf 16980484325))) (node (node (lf 963870386017198214) (lf 1026919680013271092) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1499191) (lf 9298086856935755857978) (lf 1499191) (lf 1499191)) (node (lf 66526963769431) (lf 1022424878290599968) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980549813) (lf 828743700665794580) (lf 16980549813) (lf 16980549813))) (node (node (lf 10805772432) (lf 1135024762902249558) (lf 10805772432) (lf 10805772432)) (node (lf 139100906021045) (lf 15435956326) (lf 139100906021045) (lf 139100906021045)) (node (lf 8523620447) (lf 124809334456400) (lf 8523620447) (lf 8523620447)) (node (lf 8523817057) (lf 8117423158830949711894) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 1220741) (lf 3195205) (lf 7010609521500759752752) (lf 1220741)) (node (lf 12550791339) (lf 119858445107246) (lf 12550791339) (lf 12550791339)) (node (lf 14564270277) (lf 139646433362004) (lf 14564270277) (lf 14564270277)) (node (lf 66527500738633) (lf 972854491634925580) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 927820697673220230) (lf 3473779) (lf 990896377800818750) (lf 927820697673220230)) (node (lf 97318524526761) (lf 1008905280094470196) (lf 97318524526761) (lf 97318524526761)) (node (lf 62127843418129) (lf 1022413881966198798) (lf 62127843418129) (lf 62127843418129)) (node (lf 8523735087) (lf 78071634460686) (lf 8523735087) (lf 8523735087))) (node (node (lf 14563877015) (lf 1106004) (lf 14563877015) (lf 14563877015)) (node (lf 855785096552530070) (lf 13691125836) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1117012018962432152) (lf 1044959919126413348) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 66528440164409) (lf 8560145015501272629268) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 55528357404707) (lf 138547525812336) (lf 55528357404707) (lf 55528357404707)) (node (lf 4228309039) (lf 1117004865827668044) (lf 4228309039) (lf 4228309039)) (node (lf 6510338129) (lf 8117206980551277395980) (lf 6510338129) (lf 6510338129)) (node (lf 3260681) (lf 7010510433512864399392) (lf 3260681) (lf 3260681)))) (node (node (node (lf 335897) (lf 3244369) (lf 990888681219424304) (lf 335897)) (node (lf 103915728511147) (lf 927837188266770478) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893197963) (lf 9372081014206750490710) (lf 13893197963) (lf 13893197963)) (node (lf 893003) (lf 7010438366023221690382) (lf 893003) (lf 893003))) (node (node (lf 10805715087) (lf 3383707) (lf 990900775981645894) (lf 10805715087)) (node (lf 12550856883) (lf 117659958689846) (lf 12550856883) (lf 12550856883)) (node (lf 14430134419) (lf 1022425976996937748) (lf 14430134419) (lf 14430134419)) (node (lf 958547) (lf 6493974571253223391252) (lf 958547) (lf 958547))) (node (node (lf 4093911061) (lf 16644087928) (lf 4093911061) (lf 4093911061)) (node (lf 136901614280857) (lf 15033172052) (lf 136901614280857) (lf 136901614280857)) (node (lf 6510321755) (lf 96763667791920) (lf 6510321755) (lf 6510321755)) (node (lf 1040507) (lf 6936696430122569564182) (lf 1040507) (lf 1040507))) (node (node (lf 8412526037914533249156) (lf 102266124582956) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13624713411) (lf 9150621000632472748108) (lf 13624713411) (lf 13624713411)) (node (lf 15101296800) (lf 6936651388628737638412) (lf 15101296800) (lf 15101296800)) (node (lf 3326231) (lf 846764696245076000) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1646745) (lf 3342681) (lf 891813886658396216) (lf 1646745)) (node (lf 8707709976289488437388) (lf 6863008549512073887796) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121509793849485) (lf 9298194966416557129828) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958059) (lf 7305658328797149446158) (lf 1958059) (lf 1958059))) (node (node (lf 1728659) (lf 1135001673023848492) (lf 1728659) (lf 1728659)) (node (lf 101716973740197) (lf 9372080996614564446262) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106488855) (lf 124804636737558) (lf 48934106488855) (lf 48934106488855)) (node (lf 1126034062429536434) (lf 738671709057744916) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 6375612431) (lf 113257214492679) (lf 6375612431) (lf 6375612431)) (node (lf 12685107379) (lf 126458467762266) (lf 12685107379) (lf 12685107379)) (node (lf 8389369933) (lf 1022424880303865918) (lf 8389369933) (lf 8389369933)) (node (lf 1139548160517701820) (lf 792716003158392854) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 8486322024707362447494) (lf 8486421102795223040044) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1026930679425286276) (lf 8265123242996786741326) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 134705812644037) (lf 6789140486433576091660) (lf 134705812644037) (lf 134705812644037)) (node (lf 3375405) (lf 972865486348484640) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204363) (lf 3211577) (lf 8117450188125295378468) (lf 1204363)) (node (lf 12416589993) (lf 6715425586424339398702) (lf 12416589993) (lf 12416589993)) (node (lf 4899528773) (lf 119854284357716) (lf 4899528773) (lf 4899528773)) (node (lf 1071984270166999206) (lf 7231979437793722482700) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 112711552835723) (lf 3539303) (lf 103360401899580) (lf 112711552835723)) (node (lf 7010555477762724118670) (lf 8043708256622689763380) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 113813078204559) (lf 1022418279878557708) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980484269) (lf 846754801579950094) (lf 16980484269) (lf 16980484269))) (node (node (lf 2214797335) (lf 1144013269854748677) (lf 2214797335) (lf 2214797335)) (node (lf 34638307581975) (lf 9371909862027747311674) (lf 34638307581975) (lf 34638307581975)) (node (lf 103972048137830297584074776) (lf 1022438072430329888) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121147495) (lf 8560117993903508357140) (lf 8121147495) (lf 8121147495))) (node (node (lf 123156108083344) (lf 1117012563281772634) (lf 123156108083344) (lf 123156108083344)) (node (lf 1135011022429913260) (lf 16643981424) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 69825364451407) (lf 124809066037336) (lf 69825364451407) (lf 69825364451407)) (node (lf 8389533793) (lf 891795195900248086) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 188423) (lf 3260743) (lf 7969840213335401267248) (lf 188423)) (node (lf 1417261) (lf 11677859886) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 981902374027870294) (lf 1663051) (lf 1663051)) (node (lf 136904835915945) (lf 6493920524759159963662) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1187857) (lf 3449251) (lf 8560262132181328658494) (lf 1187857)) (node (lf 797232803100295312) (lf 9371972909123995729972) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 101553901350691461298487312) (lf 124804099981326) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16040911023) (lf 990869989656068110) (lf 16040911023) (lf 16040911023))) (node (node (lf 12416458905) (lf 15033475168) (lf 12416458905) (lf 12416458905)) (node (lf 1515577) (lf 13825114190) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357961290) (lf 1022421580158320678) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 66527500640313) (lf 8117459186528457113620) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 88253503491431971867082756) (lf 1144050653720461432) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 105015911309487) (lf 9150548943038434689100) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332555800609) (lf 6493920523659648335884) (lf 53332555800609) (lf 53332555800609)) (node (lf 3326221) (lf 792721500716531744) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1187975) (lf 3375445) (lf 1044931877553291312) (lf 1187975)) (node (lf 97318390243469) (lf 963865985285799982) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388921869) (lf 9371972930014716657754) (lf 44535388921869) (lf 44535388921869)) (node (lf 909387) (lf 675618015739559950) (lf 909387) (lf 909387))) (node (node (lf 11879587985) (lf 3506559) (lf 1044956066809086032) (lf 11879587985)) (node (lf 12550824083) (lf 12214730806) (lf 12550824083) (lf 12550824083)) (node (lf 51133264076869) (lf 1022438071625023508) (lf 51133264076869) (lf 51133264076869)) (node (lf 811091) (lf 7231844334202947633172) (lf 811091) (lf 811091))) (node (node (lf 6241624097) (lf 17046741118) (lf 6241624097) (lf 6241624097)) (node (lf 9150418326558640242840) (lf 16643981396) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 68725718605901) (lf 1022420481854636088) (lf 68725718605901) (lf 68725718605901)) (node (lf 2089211) (lf 720658410059857942) (lf 2089211) (lf 2089211))) (node (node (lf 56628540153895) (lf 113261241024556) (lf 56628540153895) (lf 56628540153895)) (node (lf 14161633475) (lf 9298276018015710412876) (lf 14161633475) (lf 14161633475)) (node (lf 843875) (lf 675616916227932172) (lf 843875) (lf 843875)) (node (lf 3359007) (lf 7231979448788838760480) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1006739467) (lf 3473755) (lf 8117540271112959230008) (lf 1006739467)) (node (lf 34637770711055) (lf 837768494254080052) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306960629901) (lf 9298276031209849946212) (lf 130306960629901) (lf 130306960629901)) (node (lf 9224444023323630321834) (lf 6936768483318561112078) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 810731505810817156) (lf 95666437783598) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916265447573) (lf 117660227125306) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038389123694614) (lf 82470016630806) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121131093) (lf 7010510426915794632724) (lf 8121131093) (lf 8121131093))) (node (node (lf 6375858199) (lf 123154362794068) (lf 6375858199) (lf 6375858199)) (node (lf 9224227824150620029098) (lf 139652607492186) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103322218701) (lf 124807723745348) (lf 139103322218701) (lf 139103322218701)) (node (lf 8523800639) (lf 6936804516513626652694) (lf 8523800639) (lf 8523800639))) (node (node (lf 3288670247) (lf 927836088755142700) (lf 3288670247) (lf 3288670247)) (node (lf 56630687948871) (lf 1008919573745631310) (lf 56630687948871) (lf 56630687948871)) (node (lf 134705543946405) (lf 738667311011233804) (lf 134705543946405) (lf 134705543946405)) (node (lf 3522861) (lf 8117540257918819696672) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1597587) (lf 3391803) (lf 8560081975002093977638) (lf 1597587)) (node (lf 3154485291) (lf 8264961095818015064110) (lf 3154485291) (lf 3154485291)) (node (lf 5436416069) (lf 1144037459110920276) (lf 5436416069) (lf 5436416069)) (node (lf 62129454243941) (lf 8560145011103226118156) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 918828891447050372) (lf 3457387) (lf 8560262131081817030716) (lf 918828891447050372)) (node (lf 8781505959783715618958) (lf 1116991671688134708) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130855776862350) (lf 1022425976460066828) (lf 130855776862350) (lf 130855776862350)) (node (lf 7584211047) (lf 855762000834707470) (lf 7584211047) (lf 7584211047))) (node (node (lf 3825410069) (lf 100064618741814) (lf 3825410069) (lf 3825410069)) (node (lf 101717107957927) (lf 9372080998813587701818) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709622509721) (lf 1022413883442593828) (lf 123709622509721) (lf 123709622509721)) (node (lf 8523800663) (lf 7969840197942238478356) (lf 8523800663) (lf 8523800663))) (node (node (lf 2885984291) (lf 123154228707424) (lf 2885984291) (lf 2885984291)) (node (lf 138551150149804) (lf 139654620758136) (lf 138551150149804) (lf 138551150149804)) (node (lf 6376054863) (lf 127558583386206) (lf 6376054863) (lf 6376054863)) (node (lf 3416479) (lf 8117540252421261557782) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1237127) (lf 3440973) (lf 8117423173124600873008) (lf 1237127)) (node (lf 26941055082509) (lf 7600977388355065577518) (lf 26941055082509) (lf 26941055082509)) (node (lf 5167996939) (lf 9371954913417183887446) (lf 5167996939) (lf 5167996939)) (node (lf 1117020816129425576) (lf 666610815545278478) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 5435957263) (lf 3375485) (lf 891820484667686980) (lf 5435957263)) (node (lf 1466419) (lf 9372062981116543303732) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 1022413882368851988) (lf 5839167571) (lf 5839167571)) (node (lf 1144045712428351662) (lf 6124994653782087483412) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 14698373259) (lf 15301640199) (lf 14698373259) (lf 14698373259)) (node (lf 94300641405253634983526424) (lf 125358150811726) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 12765696389844703002698) (lf 1044959919260631078) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 136905641107641) (lf 1044916484390387732) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 95119098552483) (lf 8043564137036567134252) (lf 95119098552483) (lf 95119098552483)) (node (lf 105015844192430) (lf 9371927886321861476428) (lf 105015844192430) (lf 105015844192430)) (node (lf 6510288977) (lf 7231790286609372577804) (lf 6510288977) (lf 6510288977)) (node (lf 3195157) (lf 6936804522011184791584) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1187973) (lf 3408215) (lf 8117414170323392626744) (lf 1187973)) (node (lf 103915460010125) (lf 1008901981559586862) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132458639373) (lf 9372081016405773746266) (lf 51132458639373) (lf 51132458639373)) (node (lf 614443) (lf 6936696425724523053070) (lf 614443) (lf 614443))) (node (node (lf 10134659219) (lf 810742499852582956) (lf 1044956066809102428) (lf 10134659219)) (node (lf 31339638464533) (lf 8265060179407863906358) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632900) (lf 1022405086409916438) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007267) (lf 720657310548230164) (lf 2007267) (lf 2007267))) (node (node (lf 6241624077) (lf 1026932874152804428) (lf 6241624077) (lf 6241624077)) (node (lf 94905178124558541550665770) (lf 123159664394326) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725987057749) (lf 990893079735795768) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389566525) (lf 8117306065240637866006) (lf 8389566525) (lf 8389566525))) (node (node (lf 127005338443943) (lf 123156845821996) (lf 127005338443943) (lf 127005338443943)) (node (lf 55531042086981) (lf 113257214541902) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859747) (lf 7010483400919983849484) (lf 1859747) (lf 1859747)) (node (lf 3522847) (lf 8117423164328507850784) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13624254603) (lf 3440993) (lf 7231979464182001549372) (lf 13624254603)) (node (lf 91277957943850287122137102) (lf 12080283700) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1062970472097464460) (lf 9298276032309361573990) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7584194637) (lf 8117360104038119899150) (lf 7584194637) (lf 7584194637))) (node (node (lf 98966248267908) (lf 95666572230702) (lf 98966248267908) (lf 98966248267908)) (node (lf 103915996881045) (lf 12483166266) (lf 103915996881045) (lf 103915996881045)) (node (lf 118761685926086) (lf 1022408385615937568) (lf 118761685926086) (lf 118761685926086)) (node (lf 8389566517) (lf 7231916391796985692180) (lf 8389566517) (lf 8389566517))) (node (node (lf 10551960982613844475918) (lf 981902375571374166) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 4094124077) (lf 136354475212896) (lf 4094124077) (lf 4094124077)) (node (lf 138553499295948) (lf 1044959921273897028) (lf 138553499295948) (lf 138553499295948)) (node (lf 17114808558) (lf 7231970436092025864214) (lf 17114808558) (lf 17114808558))) (node (node (lf 3825541157) (lf 8265105209906579554348) (lf 3825541157) (lf 3825541157)) (node (lf 98531217821735768226848774) (lf 1144027563506401358) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9003056068993060733092) (lf 792710505600253964) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3506479) (lf 6789194542823244169252) (lf 3506479) (lf 3506479)))))))
set_option maxRecDepth 524288 in
private def p32420 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3cbc70f814d1fc5385e017802d00663c9c7eb814d1c2d488e27c86ee9997332c64d814d1a114876385921ca4431d4c11183a306bd0b8e17188899112229c40447f1910e22dc3f8521f8ffa208a88fd11f0db948760178031058e48723fdc6ab0e4a07643fd827ea43b0d1c184521b80be018c15952198cde09a2448c51d0e85211e44888b7108d485e4538888a42b0eb41d98ac2a4271a9c30348b58eb21d6c0a247ad916a1eb402a51ef897247bc02a51f580aa47d40db5211910e22dc462520f8036007c0a5520d850e07aa905d1fd23f61d1a904c8670f8f22ec3e352078a4e01ca8fdc13723f522ae46188ab0db94816277896897732ee44e7837d13852ee61c0838714e91efe45e87be8aaf0f7c594454d8a9a155a5d5cc150ad22ee22abc5570aa62eaa5e1cb8316d6164c5af454ba40a152c5e185511839152e2a4854b176148166288bbd0aba3062901c12f0215480620784a0a3ff1c743928aee902322dc40851e98e0622b645b88ad0db92fce5f991e918712fce2c9859d17e5462639184f32312181a8fec13923f7035c03951f990ae13828fbc055037247d63f187aaa3e714643d7c0550f5e21b28f7d1ef0f5947c625d886b90d647be45a884ea3db1eec3f2c8b50fc921e609d8072828f1c7c2c984c70a7221e4440882511ae0d8c32c877c828b051c00b8144a3d7147428051e98b2e2faa8f3c22107020d8a8f2c36323c214fa8f1c335065a039c096810ca3c3209c415887a8f031d5c359878086371c9c18d4861916e2182425c881109544ae3a985592255477e4158826a3bb204c449c8a71125460e3309183104546063a983a7230143b63a990eca3b7445445f51d980e20af28e7c75b239d475e8ca8676a317175c8c551d583ce0a6a8e9c0d1015d0c6e081831aa3a30fdc30351cf86ee1b8c3b551cd81260f7c23351cb888611e28e4c43100e5471e3d78054913b22744618844903721f440d51c5898e13d28e1c6110c851e9e3d387ee913f227c33051c18ae61db4370854491831344011479f8f3e23028dcd1b910c146fe3ad83bb0d761e12438c8cf10e146f6035806f032146ee20481948a5b029c75b452981ce044215cc52900de14b215ac2b900d20ad28dcc8b711a546de227844b004546d620484988c17175c30551b38bb61ad4204861aa363110c8ac51af877a1e028d6c20f041217ea8d5c5db0bbe07aa44dc7a7113619828d4c66104f6227446187f8a34f1d8c8d2c661117e233c44d47a38f4621e28d1c8c310e54686044813d08a2008a8cfc449088a008a889d11310e5467600f8142a33702241eb80ef004546661c8869704cd465e30f8608a32b17742ef80229083229c42051058aee44128c9c681094a10e40498464a2b31a648ac51918982154429b518f845e0a72400c5d90d2645623d2c7a510011fee30487fb116e22428c6c22304f50d561aa8660a3170fdc30551899126229c431518781aa0aea8c2c66110ee460e453889ea3030b141af517f89520a0432f8492a2fb088c1628366a2f721c4467883aa2f304ec1ad50578d961b1482b517790e2233c45f47fd914e1ff28bac1e90d6e07b28b9c04103d21adc89748198682015440c87af914a1eba8b8c3cd081945be01882090342073a186c32506a10c0e18186e30619026e01682590135038e07280e30ddd45b61648376a2d70b1c1975169805e1c2c07f51678dda13fa309c5db0c2619da8b2c711060d458e0d081cca2c30c1c181870b0e22085432143d380860f4c221840aa2bf0104112822703d54576105820904cd456e2148478a2b31d6c1148676a2af1ad48aac4430ced452e112914aa29f01048a75153877e1aec1e140f781c204cc07b5151844a1a642238676a29f07b4010840ea29b04dc0c7514b8d6e0a6a8a4c043085a01ca8a3c3570c66073a7fac6c70d963fd28a2c2590579450e2ed91418eae1bba89fc2fb06a61c240e7513d86b20d44385830aa277038417c80f6a27344cc04e869904cd44de1b58140a26b034c0c75133805a026a3f1c8bd0fc544be104912ea26304dc0cb512f808206840f64833917620ca40fc81f11861f62367c74d103a20943d387a3117e21e429c853b0d9e193c3b1512d8752029c0be510d8ea610f488687a7103a21c4895c3650db614f2886c7d1107644340b15129836a0e143d051278eaa1a3c386876aa24b1d3c39083b30ef9448e8908763117e1e9c40e88a906be197436e51218c96194436e835f223f22b445b8820a23b037c07e50fb8eb243ea88dc74f075a440c87c877c8f4315ac1ef8701012617542f488870f421fc441f90f50cbe119a88cc0670a55228642186610f46228288bc6bd09414456467881ca2271e7c468511188721192887c403004543d634690f4a1e31754381868721e144362e28464a2170b24185510990e213041ef87a710ae137a883c5d90bf1441634a876ea2071d3c1d6837f04420d8a880c42f0e8543fe081817aa1fb1d6426590fb889a151287cc8d121ef230c40f50f58126092a879c2c306bd43c60da85e8a1df19844688355918622721a9c35500da0d4a876c2c506c943ae3a884c10aa614da874c3cd08521c241f750e78ea20d8a466c8cf119943962ae84de832b176c35b81e70c35064e0c980670329438e1e98412a1c3161c21c83f7091d18fe033806d057918f631e80710c7d) (ReplayFast.packedGroup 6 0x1ec440182aaa55f18848fdc68523f541f639a873120f9437686e9078a4d71544935889ea55b15dc2e752ab83920c12954d1770ec54a9e3458762a1cb0f7c28584bf0e024392952c70b060d4a8e08287c70f514a863869106a53f01b429192018e9648043a3529d8d2a1da294dc08123594a6604080aea52f039c0a0529588861262949c6bb0efd4a4635d8784a51f1794946c4df2517217444552898af21da2943c6950aea1da2461c4a311854a0e1119282a50b11342b98544a5070e0c3b191db06c549de220927721d54a064248876a4ff1a543b550dd8e66437293ec6950edd49ee2b88544a4f319b43bf527790ee212424951a78e9a088c1c191a6a4eb1c1c3a2527384321902938c4c124df110429b526b89be495642c8874a47f039c08542ad8f62200c15652138a0a13fc267810aa41b132c2a252018e1219028fdc3df0bc9479e3418762a3cb088c1b351e38d721dfa8e8c0d10165470610f8886893719b424d51b5879a103a1aac355111d46be0918818a32300243d4489f887a227a8c4c6b5236944362ac910ca2fb00ec93551478ea647928a2c213228d448e3a69122a27f176492a513b8026480289cc2d3247d44de2eb9188a25710f48955121a466478a0a3c753028d43ce01691388c9b193489045f98bb217e23fdc5d70ff5438639191d09e5f1d648e048cf842644fa3d0c68d0f41230e35490e0917b1d5c8d748bb8ea643ca45bc5d7242522ce020920c9163085c8fd48af8e9e3cba453c75323cd0c36096830c914b0e8c8be489f8ea2464244cc1332275223603d9136910b03548a243638ea60d8a2f2c5d50bc9181e2eb8606837300a40dc41bb805206ea0dbc029036d0f8601583e087c700ac1f14095804a0252082c037020903d601380f4815300d405441dd807207720edc03903b50f9601583e4837b00a40de43fb80760fea1fec03b07f90fe601d83f887ff00ec1ff46098bae182241ec8c31079220646188848f67233c3d94851919e2232407c8cf101d1f5e46787d69063229441847e7914a1f9a41bc8a510a120ae4528836901b20ac40647f790561fda3efc82b0fbd1f5641587d490cb2204432485d91022172421c88110851f7644087dc8fa722043e94887914e227a403c8b7100d216645b885890df22dc4434829905221ba42ac82910a920e6414883890fb21f444c480390fa200a3f4c87d0fd120be45e882e801322ec00447ed91761fb236ec8b30db922a645886dc914722bc36e47b391521b72330c8a30cc101563d980548f631ec402a47ab8f5601523d4c7a900a9209e413882b11b21df28cbc69f0bae465a936c59b075a0d8436d874f06c6197c36a86590efa480e4688873918621cc29f435f8ea60d7a1b3c75306cd0d863a9836086cb1d4c1b247638e9a1d8a3bec74f0ef914ee3a8853a8a7f1d4429f45378ea214da29cc7510a7114f63a8853c8bcf17542f345e98baa17a2894c68d2251474e01f9202a35b00f48e95173841245ca8bac04122e9026e06a809aa35717648d65171808645c28ccc229233114a601f8528a20b1d54882516d8eb645b28b1c20922c503de01780f683d301040f441eb808207aa0f6c04103d907c602081f0881f010c20744138086104a206c0430819102e021840a8823010c20850e38086438a3c1c7570f051dfe3ab877e8f0b1d5c3c241ef808207ba0e6c031039915163ac85448edb1d543b6409f805a027a04ec02d013906ae2ef81aa87b317741ec40fd805e03f207cc02f01f102c601e80b0816b00f405a461b8bb6186a88ec02f2239043601f810c822300fc088410f807e043a059c03d016502b601e80ac815f00f405740a1805a028207dc02f01f5042e01f810a81ff00bc07f45fb8bb217ea2ffc5d90bfd18662ed86188c2f176c30b46158bb618520e5c0310395074e01881d2839f00c40e741d1806207421f6c03307d90fae01983ea87e300cc1f843ef80660fba1f9c03307e50dde3ad83768bfb17642fe46018bb218023b8c7550ee11dbe3aa876e8ed71d543b547698eaa1da2874c0412355227601990e88f3b227433040098f3a0022935c41923dd49a651b81d9171d40ae36386cb2055499e5cc8a3b054a279a1eac40f0bba0f5437742358ce608d411992658dde498e26684cf0045498680e902d062a3daa92fc6df0e85497611783b70539496e38485d90bf61d141099246a4b3168c2d08beaa4af1a1c0da8246a49b49340218504a4ab177c33981cf04d1494e21c84a3092548f61a5923ca037437c80d85e3218d17e638491010bf14946280924f8dc21d1a900c01b089e4802926c5050a020f542064f2b9c363cac0a68fdea45f04e40cc52078a4a481a5ded22f176215545de524b825e04b43a352498dc6491e3a1874502760d42922c5270ba1490e221849ca483148c282523fa466007407381eb066948f61a48072a4772e4c1fb8b66a47348e40a881551b8d48e67a2814d1c6148de6ef8ed502b63f7a91ac5250ba13ce679e8e4309123ce2855ce9f216212248555233807e010419a5231802600540a1522f8ad6156460c522d8bae1aac39281d90c11207608f88188f4f1e9c40e522b8dc213ec3a347f3914e1fca914c44121d5489e1fb8d88a44b00bc018870b221543ce11190f2a113093c33b4f2f898e164c29c4f279e4e4222424c8a710913c9e2f1907e9c3f)) (q (ReplayFast.packedGroup 6 0x5647e5819b0686052e20a83cd07d64ffc7ee80471a123434297853309f215c4377836f01da052a0cdd3ff1fba011c028841505b20b7c7e0874106ae14bc18784e909fa04147a8404586421bba002c005082a50241f7400580d208fc02680530bc217bca058455012a1ed43db87e510aa06e40cd8005000e06747d780450b4a3f6c04186cb096501169ff8fdd008e10546848d0d008a14ac7a884fb1029502e20a83eb28130f34a03cfd908323f6a195c32b0ddd205629986330dde0cac0f643438e521d041a18fc0808b4ffc7ee804700a2014c20a852b0a6613a439487410c6601147e081ed102a0c3c1a054058be60fba023c0471fba4ffe2118fda8fd301ec04e41dd810e050a023c053082a04bc09d81351ea23f0476a87e927fe3f6c20c841f084a3f647eb8fe3236a101430886031f5e0c541f785e10be63e9c16f819d037607743f687e0808b014402380450f8e0024082819d061e07b47d75403879a46d431983eea8031e1c3c78b80a7ff1fa47ed93fd882a106420f8fd925ba3f5a3f4cfdb0fd2148c0368415083210947ec8fe3081219123f4d3fb1fae13a40978f51026a3b5406e813b1f82014402984151fb610642128fd91fc60f348b883ef0c2217842f98faf1f4e0c540ce82df020a06ec3f487cca7f7107c7ed53f98f2a2e822f5c077015102d67ed841f1fad021627e81751ea1020e20a84851a12343420c84251fb23f8c8b883cd0c1a3f842458e6127f202d404280830cee17ac1f753f99a1a342420c8fd908463f7420a83cd081613e42128fe322e24fdc377860d0c22010c019808101da008c11691ad05314fde2f783eea7eb01e406680aea7e71bac19853f18422073a9f7c2130399472601991c8a7db132c28053eba23e22ea25bc027005600a477344b38966013425b53e98846364a429c87d10a54f9e192810ea7cb498c28052e18dfe4b829f1c6ed0a0146d621491b4a7c306740db425784ae07329efc37b070a273a9eec3a9044644b440f8362a7b71e2c5cc539d8eb64e729ecc13501fd4f5e6178bd5157a31d48948a12a7ab4e545cc53d38a1603cc25f84e0a7a3034c05053cf8256043a059c0cf01654f3635a81e50c354f2e35a8676a79302040a153c7876a1abc3be53c581e60b929a1c2c126854f0e167832ea783303c0798aa4a6a31bf49a853bf87164a9e37e92a6a6e31a149b853bd80ce0aea9ddc43d08cd4ee607984e4a413482428a53b790e21f429dac0ef2767135400d8142a7631c1c3a153af846a0dda9d6c69707221daa9d5c0e7021944e689c81eb0032050a952c34725494ea61dc8784a74f088c87353a5871e2a229d1c3ad15fd4e8634b876aa73f1e3c5cb539d859e1bba9cdc5bf08c14e660798a88a7031c2c9c05397835a0f6c30053958f162df29c9c6b5081218529c8c4330c8d4e3e0da87030bcd4e3616088aca7170df445d52a5858e4a929c4c70f0ed522f635d88bca70f1c1c3a353858e2e22b29c1c3a923c94e061a38746a6ff19443b1537d844a0a729bdc7110ddd4de61128676a6ef14d42bd537587ee12529b9c4c10a714dc61ef85e8a6df0724185536d859208d48b6536b84220aea9b4c4410d6212529b3c70b0e8d4d961b786eea6c7029c5a153618f2a2e5a9a5c2c5074a4d2a955c71125554d7e2219188a6bb1c44883535b8e124baa9acc65b0a6d4d1637f868b26894d5e03c8022a6ab1a9c9a188d322494b5637f92d4a6a71ab489252f78e124bda9a8c6890ec54d3e28684f4a69b04a4085534b90f61e8c8ef88d706ce19648925349839217ea9a3c72110ea1e8c45688d70ca644928eed1dd06314d161c38762a687175c39288aca6830e9458e51c18d62470299fc441087a2e8a99ec4710ced4cee110838121d94ce605386b104f94cde3d988bea66b01c40368532a4a7029c3589252a5b74b6c27a533391961d8a998c67504d54cbe081872723894cb622080a70d62124a995c2c506c14ca6097810ea64f034c23e4a7794ee2aec1bd8b1a94ef0e241c18a76a64b203436e5323841a07ba990c06900da064298fc6630f09475e09f813d06ea475a98ec1390a6601ac0cb531b826e0d6298cc2c9060d4c5e1b58144a62b1bbc16a91a0a62704ac08544f3897e13ca988c1c90d261802987c0670a654c3634883eea61708841b153098d7a19da983c4bf09bd4c161b583c2a60708a41bb530185921bba97fc22922d94bf609b8072a4f7111c93d52fb8ab214ea97cc5710b9d058e3e98162a5ef18cc3a152f587a20faa979c6b30efd4bc638288aca37346e427a52ef87be1a1443b92eda42e1792975c63325bd4ba63d18538a5cf03cc0b052df8c2a186433186b723564b7c0f452e58d6e1852971c1a503954b86079838909ca1d8c42e88c8a5bf06842fd52dd879a102a96dc86511514b662bb929ca5af45343a552d587121d8a279c50d09e54b4e347870d0ed118e6215842d0e8517e631c85f8a5a31d3c1d682c30efa22ac46852a18d1e4a82935c3df24d54b3e04080aca59b1c1c93a92cb88661d1a964c38f077d469e21c91a6a58f4b043a152c5825a042a909d213003e1032961c13b0a654b0610d8640a57f086c32252bd8392190295dc21706a121ce22084c710e6223a95cd1a321d54ade43088749007200c3d852b5845e0dda959c3ad104e49b239cc6210e714ac604080b48557) (ReplayFast.packedGroup 6 0x2de449c893516fa187c2ec85db227e1d04960841503660eb46a341b38d96344c6948d711b1a031c1d581b3024a489e40182a8a27f364c3658d528c7324dc34b83930bb2176c89f806b00de4b3431c948716f22dec5be861f244e346c65480ff029a3372913c7410bb62dec33586710dd213fc24c8b5f28c6489c59e513f933a51dc1c98697290644fc49d9488a27f24dc2ec85db00d244fc9398b7916f62df4518861f075635caa44d48328ee267449b86730dd6176c2ef8697291651fca4681eb2911523693a899d28ee1bac1079489865a5222a3fc13b00e6085ca3f548b926e176c2ef86df24be1d1c10d923d03d652262ed8b7b14622b4c1d581d91a6d521e36f843b245e1d1aa41c99d07261bac2ec85db0dbe1a5ca4382af24e6491c91989372905521e33586730bb209a4a42d16f0531520e2ec85db056248f49399274a8ff084c134547b83d60cc24cec3a128ee0e4c1bc866b0ce22674a3d8071259a0c34a4186390932518ca3f46398dbe18e2a41c6e90a421402a31c5a10b462f924cec66b0ce21ba42ed803f007a010c4ce850709422604a31896ca8f71a5c3b98391072617642ed83c50786520c93a947b0c81520e2ec85df06460d240e79483056224dc91e54838cd619cc134829b005a033491e54818426073aa3fc5db150a2dec161871d0d4e51f63be88d121ee0d82a3dd275072601b410c8a8516fa03fca3d8cbf0d963342a3dc0f3169d51e66818cfd05be32eaa3bc39115f151d66c48d9709de33e221dd46d22610f7634283dd0876119aa39cd9d02a2055466e8ca928e3038403d9194a8df17642ed806f00da1902a36c06901ae034c89f546ba8ce2e0aa34c6df0ed1519e335877ea8cb21ec8ef8360a8c7167491354618e1a1dc2a2fc6b90f094d263889348a38710b48e1520986a20d6c1878729241204123d7c7af0a25517633186690539516e3499106a387083c8e15459879a0fbaa2bc44d0939515610681eca8a718443a1432b8656042aa28c1a10395513e06a913284670b541198376a89b180410a9106947f12b42548a3ea7ff1a6413646f58dea4ffaa25ce13202608fc81d544981aa11f2a23ce671eae05cc7f05445819e4b3aa21c0d7245d5106263853ea87f0f7ca0d543d8426074aa1dc707275950e61c79388a1c3175c870543782560432a1ac2c10e4e1ecaa19d34310e9509e2049393284e141c30d91d3041e00740f454318e0e4a1aa17c1031ead50b6096810ea857132c27f54298382501aa13c40909fd5096349826aa2af176c8ab5423859a038c1855421859e0ddaa0fc73109bd507690b8876a837179423094199086222a880c3f308624402a0bc21503a5505621883f2a8270b043d954118c661d22a07c3370a121d1aa06c75728170b1c3775409834207a287fc3b321fd501e164910b060a04cc07c53ff8c5217928b5c34722d54d263499348a6db1d6c9b653fba7f604bc08691d309f60ca49de53fd8bba10542ec8d8907de105c6be53fb81d203ac9dec73b0ddd041e00e8017020e4f928fbc40f08160f4c9e551ed81d603a4377517180f20334899809d27ea02b4361c4430d7a1b0a8aac0cf031d3f6626d80dd01e93f5e331866d08f9120e30d864088ef120c333847a88df11dc23786769c2f04c407c4d0d8d2617ea3f6c3ef07d61a448aa41db8fda076c13880ac9a17009406287a89a0f19a433a847e95ab06cc1f14a038e2218024fec8390f9d127e26d83cb07c1126e24d849e93f301b49de48178576085c10c874a902b10b420847e58cc619b423f47b78f6e144428789f88f6f27f42858a028d871a649bc4627827214c2303c0290c4e187c8fb43438e8219120dcc0d3245d052e20e87ac816b01c415d40a9858e0cb2042c6b703ce185a041c6970e1e1dc2023c21b08661d043234003824203742778104800310547ed8419083e3f647eb83cd07d600047da80031fb6034473084191fb24ffc7ee8fe1008e02149fe40479fc200047da80031fb6107c7eb80d11cc210947f184191fb24ffc7ee8443093a183404291b4800702d40008fb5008e00cc7ed8419084a3f647f1821922910006a0380011bbe4ffc7ee814b09fa3f847a880a927fe3f740a584fd1ea213e40418415008e00046ef800307ea18740168d0b1a1234346839149041e086c7d78fc106660c547ed841f1fae0f341f793f707d645c431d86ef08e643f415f81b8860303b403d836f029106e656b8ad915aa2b3456886c30e2e1bdc26086071126228a0a5c083236a02d2041c00327fe3f740238415010614bca0180b4810700046ef8003082a011c9ff8fdd005a13f4203814b229218d4041414b9ea23f84054c0cd02ea3982041c3ef0169000600180011f4e10549fd8fd72812501203ac0ed0ddd014610a801d01c60c04002c5f1039d00060008ed5008e066a000c003000208fc045804701e248dc0ac8fcb000a3ebc0ce93fb1fae385c0288e6100ee09cc03a9149280d01d6026805304363f047ed82df010606dc8f680a880a3011c20a803d010247247ed84191fb20f349fb83ef0c76052a002c047082a0104107807327f6385a000c00100073f8c2128fda800302d4034823f008e014c20a800500ea00040018fdb08323f641e683ef0bc206e43f087e30f8e205c028819b81c203e2028c41527fe3f741e693f7011601440298ed5246e))) (q (q (ReplayFast.packedGroup 6 0x4ff621284211aed47d60ce91f4a78303040648ca09a5b11cc1f84d2b804e00ac66644b7896e32640a68cc6896f053c25b4d2786464df2303c01300ae02722ddc6e909fe19ac33884991976344c6888d150c0e16ec68c4c6185f2523243ecd930b8236622dbc079016112de0a98c8a887710ec6a981f71a7d10ee10281fb1a61062e2db843b027634ac1c9818b0ce61b7c34b876925b215cc9ec84b728da52641ad805b00c61fa4a3f44b7a91a17642ee83f1096e19ac33885db0a4a14743a0840f0932528443e8cfd1a36343c68c8d13293e344243ec11d0bba176c28e8525081e1d042ec83f1291a169443e8d7f1a4a35f46bb8d75040203243628c6090fb19ac33885dd0bb61474292840f09321d04a4685d910fa34bc6968d291a4e1b1424394a517f521f633586710bba176c28e8525081e12643a0872910fa4f049fe8d930d8e352c12c814d19414ff6362913f1b1609642438ca908b62c829e0cd9f0d8a364243ec11d0cd619c424c93c12946367c9fe8d891b2208042f186310076032443e54a38bb2528c2f18d93294a121c6c554a597460f7c5ef54a398aa16445fd54a18cd619c424c85d919ba32f46668cdb19a2333ca4fc5e3090e1b145fd443b9a5610ea65ccccf09de32e2a4ec88710460d92a4cc06900ce0d6aa36c06f00e20d6a695c697072651b48a685b68b77121c2758bdc8b6f062c36f86970b6e16ec2e487688b7716ec2db818b07261b7c96c8c27293a17642ee83f11af2335436f8747291e526416f8907292e34aaa4ecc270dbe1d1c39a9498a93704ac0c7546d80be51b2613c13101fd308e1b08b5382c21f4c412499d8bb2176c6158c230c3e309a2dbc5b70b77062c1c986df25b226746b187450bb217741f88d590bb6523c5a980f319864f642dd8b971712356e30f8b9096a717642ed8b5716a218845a9499d8dbe4b642ec85dd07e235642ed863d28de4b3407f92731986523c6a08d5b01e61b2c5aa45b7933a16dc0c583930dbe4b643a294770e6652662ec85dd07e22e245458b3129362d5a4cec5b703160e4c2ec85dd0dbe346c96c83f11afe51dc66e948f133a097ca49c14d1951523e53f8a8707be29eaa3bc0e101f916de2db839303161b7c34b92d9292e176c33985d90c8249cc03487e904d1319e3658d1e98c3121c8be4939829a32422dbc433087717440c5c3930bb2176c34b818b0e5216dca3b843b18c224e46818d1b18ce190c21987351a29319e1c9806d01fe51dc34b8393031616dc21d8c611272346ca4b94791509318e20c87aa92731ca42ec85db0bbe24e4a36819900de01b409881cf0c8626745424c618b6e062c2ec85db18c62dea21dd4770b6e062c39483930bb2176c34b843b2926346ca478c610c52319aa47d4770d2e0e4c21d818b0e52524c68d85b7291d524e2ec85db0436190c037835aa91f1764631548d8bb2177ca404c638c4218946315487a22a2012a3bd4770b6e062c1c985d90bb62de45bd8621290e32a412c913f16f9521e0a68cdd27b203dc483547783161ca42ec85db0c7951c641887ca981b00ec01b8cec9817153c5a649418bb2176c60686211815241e48385bb8e621ccc6ae45b783161ca41c985d90bb61a5c2db843b127251b4917819900de01b432185bb120f358c39a8d988b77176c2dd8799171d16ee2ec86210c4a2e1a2dbc18b0e5217642ed863d0b6e346c3cc85ba8b6f1ca42ed85d90c7a523c2db85d90bb616ee5c78621170d16de2ec85db0c4a18a45c241b3836617042dd8d948367363c2db8d8c83170e4c34b81b328ee524ca43818b120e10cc0c6490787261a5ca3b94712926521c0d983910bb2522c483893d293215d4492892d07be2502947c365127f197c29e490787261b7ca3b86970366524ca43818b127e1d1c9ec9497120e4a3c53f948d28f1525e2ec85df292b08540e7548d8bb2176c3208215291a0b7c2e28d5aa9130854134490787261b7ca3b86970366524ca43818b127e1d1c9ec8907251f525c65d4907a8ee1a5c1c981b32926521c0c5946f120d40ae34283df251d241e079890700e6086454481891a021b2c6894941a922343a49fc7410319181e68784db1a290636a41948883171a5c1c994772926521c0d985d90bb61b7c11b8745128201c40f9820d042e084ca459495291a5244a4785e3127e2e1c5c2818b031a181c0ce902b1a6125061c986df28ee1d0c9ec86972926521c4a081b2a93703cc1ef8ccca9330034005814892831b7c92385d90bbe073c3a18941085e5254a469491291e178c5438b5101e6525e2e28cd092831b7c3a285d929165254a469491291e178c4a0893d247952562ec8cfd1a2652546875493872617642ed85df0d2e01ac034805f28da073ca45949319fa344c6878641292b346c2f186c5170d524e0d985b30b8a3642a48c5c51aed523e2e28d92a91b1714694548b8bb217741f754899a2616fc68a487d90fa1ec2a43c939290d520e2e185c51b1951de0d99467173e064c0c4858f1a3151c636f86970ed151ae0179470933b34bc66e82df1ac524e602f8061033124d62ec85db00ba016c32041b396fe06cca3546398c7232940a68cd68c7305440aa8c8a887710ec09b805f033106ce31c8259133a51dc34b83930cd619cc2ec85db036649d49668641041e0a64a4641b3950a096412f8937046e10ec2ed8b7b0bb2) (ReplayFast.packedGroup 6 0x7fc1039001207a01d42168433086240cc81b903100a23bec02782d90672073c2f0846c80a3011c8168207207a07fc8008d431a8a014203ac047205a081c81e81ff2002350c6a2805100e911b626d83cb000651c41f14075808e40b40ff9001040e40f400e81f300ea001417ecd431a8a075e07694fc81cb04e45d44075808e40b4103903d03e60b34183870b0e22191a023c2fd01ce3dac0f9801f00ea40cc0eb82d9059a11b40728efb008e0c2ca029031009e40dc09d83e18e820d62023c0e51df611b40eb82d900ea40cc0738f6b003e1c44a879031009e011c81b40e583ae0b346a18d4501ca532a027c4ef00a6013c7ec84db0f7a1f043e28833106220a41f0851288db01d417e801d2289075e03a82fd03e6007400f8d431a8a48240eb903d040207ec800901d0396073ca2d81ed03d245d434992eb044a0d5c135867700de11b41f541d7a41201d481982fd01ce3dac02981f3003a007c6a18d4515aa40dc27788350bc253e40f6901d03ea4004a0290310796038c77d84db07c620b441987c707fa075c00154f985fa4bac1a9483581ce3dac0f9801d003e350c6a281cf200207d480e81ed0c06038c77d88352a212b5609d874106ad20d61e5805309de0ff441a87bf105e2b52904c07505fa00748a2873d06a545160f9903d03f640740f68613a2ea185203ac1f3003a4824309903d0402400403a87090e16073a03ac1f305fa0074309903d03f640740f48201200201d48a281cb039e516c3498225085253c4135809929ad4516309903d040240046a18d4501de0bba309c07524121ca417e80e71ed6014c02781f3001a007400f8d431a8a10b439e8741119e038c81b901d1df607d480094052062136c309914505b23f643e288292a261452309c0e7002e0054006801d003e4f942074075a4120bf40f9801d00de0d3c309873d119e407403a94f8919f18440f64075803e005c00a800d003a350c6a281cf0c66103c93180748c2748241a782fd03e6003400e8d45207a08040fd9001203a233c0e581cf28b607b40f48693044a184ca78520985fa07cc904950b1df64c6ca71d4e31f65544e07394ff1ed5542e6a18d4501c5184e135846d0c25538e07392bf1ed5482617e920906a5508e0b5903aa6f707a480e52bf829a538c6fc52098dc2350c6a282ef0e2240040fa8201203a470c81e43e582760d6217ec017002a003400e801f1a86351416983e5200207d4100901d207a0bf4308842d2a12498c377873d257d0bf61f29001040240f416980e71ed6014c02781f301b6350c6a2903305fa0d2c1a3873d0e82038c81b8efb09de482426d942320610bf681983e52002080481e82d3061e039c7b58053009e07cc06d8017002a003400e801f1a86351417e813b0866540c2749263020a1bbc3e593f7105640c41e583fd0c06190c9bd94da85fb40cc17e903687c3014c1e583f907c2128c81a42fd81b6039c7b5830f009e13bc08287c9105e1efc1f29001040240f416982fd284640c41e5950b15ab014c0278fd909b62b52a11c01f1a86351421883ef0bde53f217ec3e52002080481e80e71ed6013c00f8d431a8a0b64a11871105fa3bec7ec9511a062543e21883eeaa1b5014818550b81ee3beaa84c42d081d45e6398851487cb35146a182d301de1bbc00e81f305de073c384830f01ce3dac02780db22f240dca80801d03e6073c2fb90310bc252f402987c9105e542481c84d707ca116481a55098f9e20a43e4882f01ce3dac029804f297e3bec26d83e508aa15fc2d2903b09da144aa2dc1cb28b6073aa83c6c509755416239809caa0704ec3a084330a5d540608294ff89da40eaa7ec0ef0ddd53ee069809ca9f307d480054eba9d639daa7bc0d3226553d60578e76a9e7136c1f59030a6f70b1c9bd54f1879a10a41f554ef885e14aaa76c41907f153ae14a902ea9d347b408654e786521bbaa72c42b0815538e6a18d4502ce53868b88e76a9bf01e4066809ca9bb0c7437754db84360d6aa6cc07b21e5531607094c4829700ec0a554d7801a005403954d58016004c0395169a2d203e2a69c0e301f10bbe17d82ef0ddd45a68b480e2a9a311cc1f554cf85de073aa66c21b0c85532e17e86eea9931ad430b545185ee03da03ec07d00fe19daa02c43128090256104945080ef01dc22d8094977b04bc9d54bab819a44ca5d4c02d01a601ca041c393010515361e883f08a9715342a58bab0abe158c5d4454d8a9a152a24fcbbd052315b42ad856f17510a1614282910ced093620a806b105a127c22a809c848b0914328824c8f631ec440d833ca98f039c8e954c5826a03e288cc06b2231530e0fa819d0375530610d82130bf552fe17e80f6a97b1c3c38681ce83171a5c36f818b0ed552ee133826d01aa027267dc4ef19f552e62f388819102223aa5bd15d11660cbc0f654b596f2187c5bd54b3810246525e7c673179d52c61a3948ca95f034415d828d05120cb2a56caf9074e2b4a612cd231a42355c1708cc297a302ec6594bcf84da52841354b858c4a2e124cec5db184a26741ef8bd10c3e2f3a612c6290c422f341ef8c24a7fb4ff46bf841f1b2552ae17093e0a953049408e8cd4a94f033403c80aca94b355c0a98c96a94700c4016826ca94317642ef93f0a93f032c05e8cb2a8ff04a406f80f89a47348c66382db1979348e16e82df1a45)) (q (ReplayFast.packedGroup 6 0x1dc2236c68f28c110d687f87df11b2449219cc33908f1105e986847e87ff11ec23f869128b10ff616792b487c70f8c0be43fb819e4a621f1c7dd11ad0f86098819a87a71b8c19743cf86f60d821abc0d3068301ec89942938a9e0a4a19fcc150ada314219eceb321a6122486643398d3244cc23b42fd8dc21d0a17dc3f70c4244da149c55b0aaa3072137c12d064a042a128d1c710da145a126c49b236a53c41e986b50939052e1f594f1079e126203bd2dd079a1fb2001c00300ed04ee20594c9081d03d634885fa81b7094433b4003a8463ecc001804780da01a40c74007885601ca001c0e101ce3dac01b8003207a09bc81b842702763bec013804701b6007417d903309de001c7d9824d206203d405b80d3019e052c3d48df91cee40d43dd88330f8e12242f583ff020a09c4302830f26f50936137903709de000c81e842702763bec26d83cb049a40042f183e3105e21a48bc40f5a06a000c81e826f206e04ec77d801705fa01bc07a8df92a0a0ce481c40f5800640f41379037026e40b439b806f006e109c09d8efb004e011c06d801d003e350c6a280c502b6342c8e390390f8e21b40828515061e03d418994f322ea07a4817846b08e20a4c33b42fd806e109c0138047002e0bf426c90392a0a37e406291c710da06442d287310a2d001e81e9037084e005c0a68151000e37e481c843500d6541217dcf6b000640f41379037084e04ec77d804705f610a481a903109b653fc17ec037004e350c6a2903b0b521ebc06282fc800f009c023801f029a05446fc9039206a11b400385c10f5d0ce601b8003207a09bc81b842702763bec0138047002a350c6a284d902b637e48b88ba91cee04dc81687370a2a21b48e380bf20690bee7b582fb207609bc81b813b01b6005400684ed02d605d40bb81051f6639dc81780cf259e0a5407a807285f700dc001903d04de40dc213813b1df6009c0238015001a1f2c3e791c7105202dc039903b09da40d421380c90b523ecc28b81370e6e40b2137c26f1f6601dc95f8efa84df40ec137903301ce3dac01b8003207a40d4212813902763bec01380471a863514278848705f610bc81883cb07f220cc3d48d0b05fb02fca708df885f700540068073019e05d473b426f81ce3dac09c8015001a10ac03980cf037b39dc0ba903a82773bec08a807681eb04ac09b926080eb04eca6d404f8b9204e429940039df6350c6a2800329c601d46fc815b2072039c07780ed1ed6013c07a90370b9204e49de853281eb013c00f8d431a8a136c81883ef0bde1bba03ac017002a034c04e8051206e136c26c903108e640e2028c43301c9001e26d94f308e640c2001cefb01ce3dac1a08efb05f6039c7b580512002350c6a280ef01da000c6fc815b2072001ca6b80f5206e4ef403a40f5a06a02dc08a8037004e011c06d8423238e1f0443680f505b20b7c81685bf0a321ca4a4c40079df6014417d80e71ed6000c6fc8115006e4004013804701b6007409c8137206e40b416f80f50f821f0c3f3881b04de06dc0de93e1000e178480e82fd2066233c8e1830f0e520cfa17ec41b067909be023808f238e108c81a426584ca19a41374003822a400402380db002e005400e8ba901a644cc09c813721e608dc81b902d044a0b7c07a87bd0f821f1c3f393e1203a07a48af830f0c22000c81942fb80ee013e2199037086240c42169033079640d420a806b002e13bc027883329da121424494f480a3014403bc0e71ed501d62e4853280a301d48188051083e40d2028c051206601d4818842d1df6045401b8027008e005400e82fb05fa019c05b87ad0f6a0ce4a118fb31752033c6fc90351cee01dc11b81cb039a0b348b24339802e0054006801d1a8635143a083392a060c3c93182ef06ad0bf600691490272508c7d942fba06e0bf417d4341a57e3eca17ec5f105f90bee028903300ea40c42168efb022a00dc0808027008e036c00e81cf05b20b347ec87bd0f821f1c8e382fb22c21844930950085f7003405b9149026e1efa028cefb003e0bec02890372a1a09362778115006e009c0238017003a0f2c26d833d1fb20b640e785e107c620b44178833049a1eaa19ec4ef006e011c00b87bd0f8220cc8e3824d87f202dc24280a529e9014617d80511df600746a18d45086601d48188341067a073c166824d060e1c2c3234341861e040400a800d003a02dc039813b027240b49308fb3062607a405d94ea867b0f2c1878115006e04040138047003a1ea4419833d068207b41f09260868310cc301863307fa13a4297433d861e040409d902d24c20c4c0f681e9205e180c14a83fb1cee122481a42fb882e01d481840519df604540138051206e01d481882fb09e240ea17dc7c5067240b41e58433006e011c06d8015001a007408282fb0f9a1f2c301881b1056471c1fc80b7090a01cc09c8fb3018202ec6fc8e770b6e2b3c19e8341117a0b645b481cf0f0e449c91d47c5886600dc02380db002a003427481050f96471c05b807302721efe7d9846d819240d219cc433006e011c06d813b29ae540c05b84e925450bee08289fd07f909361668017002a003400e950305f6499203ac01f2809014600e801f2a1a000c3e487bf022a11b47ec85e105b2073a027c115006e011c00b8431206a40c4685824d1bf1011e00e81f300a6039c7b58047205a) (q (ReplayFast.packedGroup 6 0x1bd61ef86f4aa4b079c1984fcd9f9a053478d528f90e2445494755238faa0582a90c3db01e21392a8fc6bd093154760368646a76f41ac9db81648f971f2c835551b9042546629e865b11593c4ea3b8f12aa2f1304a2d906aaa2b1c8c45655138d66185aa2dc75310ea21ec45691df0cba0d9a99bc42f07d541ae2a8945a90e721cc4fe4e5da0d6397499b5511888214f2a86cffd1cd205d47ac5501806200b413245fb940654042fd550b8036007c0a0550382de39e29a7c719269d4d2641893492a0310c41f54bc98cfe19ec5e454ff888611fa9b7c71126dd53f636c8886a71b1c6c9c64fd1a9324532124c0930d1a0922159c06d00ce0aca708cf211c2205347e854f9a67252e48d187f8a9eb1a3444354f3842e0acaa76ce5f1e9e05d47e954eb81ce09baa71c15902b63f42835d33709b2137483554e19cca3d540ba8ffa9ef7392c7c48f0d82de3932725c16b02ce3a5a40dc81b1c95397678684d71e21392e7e48f4d02ea397240dc81b1ef605bc72554d1a9960564a67cebd1dbe05d471a54cb9bd2368c0ba8dcaa98304cc0cd52ff871a4bfaa5cc4c10b32110429f54ab8b32227aa4ec16f1c9151c66428c730c4231f2a30c62918fd516e260944ca8b327e49a94dc9829e054c6e4544d887a14f2a11c07d013936e60a781531b715026a5d807b04d94f862a893e0a8071ecc44140a181aa02829fbc6630cda11e29f8c21706b14fbe21783eea7cf1a548e553e18e0219ec31484c107be10f42f2941d0a794f6e314938e87fb0edc1fe5301a4ca4c041f5519d803646729dfc05510aa12d29d7c06b246f01bc0c74f2b9e5648dc0a881551b79101e021840700454e2610681eaa6f7461429e535d825e04329aac63f26a7035c0c74d6184320af26afcd611abe1eca638c62518e14d2e044807b08fd4d1e0eb8142a66f41dc78984db20d94cb6260853ca60f53c4883842d260d0f5e1eb84d4a62303cc55e48c18eb61bbc0eb813f118146b614c91ad0541459e8b391d30a0d4c360f08296a60f51343229106a60349940388431260146ae8d581eaa603072c2fd52eb8d02092296ec47708fe00cc8cf52bf8d520fdc439860aa567006c26a529f80da083407c8308a4d7034415e52658c0251340e552619126182a929c2cf099604fc268912103c2008a330c43d0cc2221c8ef88772255482e164920b01c2442c9f78306a4170b24a0381cd00da084c07c8306a4131ff4409419583ce065419a832d003e4776096810ca3af037c08651cf8d061bec2f351c788a6008a8e1c4d108a215128bcc44722b145ce1148266a2cb088c35587532939458e9d4866f0fd94586310922ca2bf08a4a104195832a0214216840a87c71abc2d180a707c61df28a4c4cb24f5451634c93ff27e209aa89cc019003a050a797c76f0cce3cba89bc74f0d5e088c1d58887104621dc1b386db0a7943fe04983851be1438603d809ea1bb1a5c11491cea19b19ec30f94b9206141f62cd8c16a0671c940ec91dd2063187c91643cf85860f3a80ed13903dd3f663ad93ae9f171d6c8eb48738b3221ca7b1c74f268d3d6e3a79354846b1d6c11a43d580860f52784c06703351ea637e87a8886b168421a4eb38b4243fa083c061020d35162cd92b29a871c049354d0ba0fa4372674c06f253d20a6162882898a307d4a55434384360d0a60ec79127b530562189402979f166c9a54bab8b1a494a002c21500092b5610994ce8deb19ec37a4aaf8cca2f3a054c347015127f635490e08bd702e42f548d98ada4efa12bc21104ad233e09693e6916f168c9a948b38e3a22da452c20b116522663a988a4910b00bc44c4879842e221231dc0cd0c7521b603c8baa90d30824a0444298852516241ac42f291520c63889310905f10a496e482d834245ca415c03122c520a611083a706bd206e0b3816b1d151fb61dc94208f8b0b343e247eb829a3c223f3c59926591f361c993888f9747841b247c7886614ca3e1c21710f11efe10881ca8f7b04cc3de40f587d603d41f747bda97e534a31dc07927ea18d635e80ac89f31af496744b383964d740e644758e1217ea1e6c667093906ee28e850481f703541a0407781a24b3a027c04f1efe107c7c1404f809e3e0420c8f8280a7198c337826680a302240438676809f53c41e684151f06108c7c284251f164fdc6748ce7009e03ec762404f882a51642f0804f08ea11541e68f8308463e142128f8b27ee1efc7ad804300a601dc7a7813900a246aca60863b0c6a08647b18f770a6610347b5819d05be169424281bb0fd61b2c2594077882a0f3402794d102a23e1a027c3cd082a3e0c2128f8b27ee1efc0198dcf00ee516427c84231f0a10542128f8b00863e2402787bd1e9d013e7628f5b009e17243a0863b24163ddc1818f6b05be16bc3658aae89f3108c7c28ce919ce03ee09a94d280ef0f3420a8f8308463e142128f8b27ee010c0198ce919ce1f9468383ff00ee112427c86ef0f8604d407180fb0f8b0b2c01147c39f0e1f066e7815b1d8912ce42a84b28f7f0f347c18425280a3e2a3dec14d1d8a53147c284231f051eee09e80228f6b1d6c98047af85960b348db47a98ad24c1a301c43908c117be38392d88b6f4b5416093368a3314645f68599187514662cf859517e90a7e098818e852f0a7c337829684fb1a9413e45158bae1a7c44d447b8dc2) (ReplayFast.packedGroup 6 0x1cbc54280f32af2277c1258555098214d437b8b8316fa517c3408b3d297221dc43a9217108221648c984e516520f6c34a87cd27b62de23e6c72f2af21c3489c92648e5f1c3c1c7936c8cb722b43d1865b0a790d161a2824b09821d4454280f30aaa0decade872f0e2e1c64a5c853d16f62d7c59e843723111b76a5c945f16790d1637a86dd0742092c1a295c1077a28c41118b7d27c22ca434a91e30f9a2cf4ad689de8dbb0d1436e86f5ab922e0a36ec24b0aaa17543a8945f16fa2cf433d95110d46110443b8887044622f451843458dee570412595c9058e2de45c1834507420ef4518822316fa1b744ef82a529f2577a36ec5d90eaa0e4cabb43458d1e1554260875128be2df459e95110d46110443b887510f621648ef834513be0e4ca90434586fe088434094fc84972df43c695c10dba1bd41a28b7d049618a433d8b8315f22a145af95c328be55d459e89df271e220c42889fd0f022dea37acb8315f20e3c8b146dd8dea1d4c1a28b7d049618a433d85d516d6570437b8b83150a2d7c079837b058612fc38c95db0dba47e44ef91df0ad6062c594958514620ea445d46f5ab821c3c1a2824b16d62df45af84bf0a1a4a1c594856b25190d165be878d068a2e0cae187828bf720ac19843458ea62df412586290cf617842ea8b6b2b821ca45c188bd1462088c3528345150a0dec161878307420d7c4119217110e1bd421b920d0aea2ca2271c67b054a4e3c3f89256868b22f451884cb058e1c3cacd95a72286277c15a863d054a354a194c07b29f5092e1258b7d16f2210c2fd95c116d60d1454282c306f603cc3a9870d127624dc0c586970eaa1bdc39480e306522d7c15c84bf0a1a1c6466986dd0f66203442b82e9272e138a194c70d03161a5c3aa84cb0dde0b4c16891c70aea1e0c9798329260e141a1a2c083072615d41a2424b8496210e5b58b7d2b821ca45bc8af90bb21c3434795d116be0ae42869439150a03cc2fd8af90bb21c34ae88b5f0eaa570ca2f80e3167a167c7a0424b86ba57045bc824b072a449a125cb7d049617ee3c68b828497277c1bf82210bb22dacae08b7d0d021a3c386959509a2577459485fb0ad6024c0d6824b0fea210c8c995dfa3c62cf2aeecb6b250e5702aedc1b5271e222417447718d2a1dc2a3ec6ad075a168ca3e55d9888e15d494395d78dc21512772c1b5070a3b92aeac8d10ef9574e8d58330aba3132c9ce51f98dee12fc28687b323f1573e8898538ab9b22b4ae5c8750a6d495627092550a6d57263c68b7ca83f0f7ca0f91faab8f1c3c3b655c58f0a19b490655c1ab822e02945c16f1d1d46168c295108f530f7c8fd928b0f51570e1dc8af8ab7f154c873882523be1e8c46595beab831e4c5be554588825512adfc7630c9e4cb2adec4c101e61bdc161837b0e5e14f432f865b223e0d92addc66f04d556e607988c510b213828e3d1c3238e1512adbc3fd0d860e7a0f0c1e12359182e353860a8e5f0b0c37b887510f61e8c42c880723be138417283650e5e197445455b5888e4832ad9c693039d56c64389372ab5f19ec44355ad854a53e28b2c5d722c956ae06780aea74f0ea49d3552985a254a21a2c2c726924aac9b7801f068a03e2ad4c70f0d2e0e4c3b555a783165652ad2c36b0f05568e3c195a1a2a61dfaacfd1db114d46962eb86a923490bce17986eeab3b49e49064c65978a31948948ab0ab371d642659596ab3300c4017830aab2f1c3ca0555958e1e50328ebc12923ad564e7da8f6d02ce39e28d4c5d70d5607648d4472b8d2654822f2c5d51046208490b88ad0e561792ac8c70f251149f62ba927cab1f0764305558d8b2e49c23b8c5750ee1562e8d19358aab71d4c87b955aa4df1764386939c98a7444c9374bef98a6168c2cd8bee98a7314c2cc8bf8ab1310b428242318a02141437386e9099e13340218230ab0f04fc09e9194816b01ac05a55858eae1aec8a855838d2a50e2ac0c70f250d55fea4383ceaab7556c4554231846219daabece9d1f1e059c7ef557b888611f2abcc39122bd55de9b787bd255555d616783b907224c0a3fbc7f710f555ce11487ecaa3b1f1c219951ca8271c6ca09546d8a9251b29bcc69703164de2ab8c42f07e522864508602aadf1c343478600aadb00cc0188600a51b1bdc1ef928d0de951b62c092709a8713046a152c3a8da4b0aab5d38d10e955a6a63881a9abf0b046af534f897e4d3a8d0d1ad03c24682ab3c1a104d15596223847eaac7210423053858bae4e12a90c1c9140654849b7556180fa027aaafc87120d5550e16286fd2a8553f6a7e83648c2b1ad430a555d8f8a1bbaa8ac4bf2a29556e32e86d906bd550e25f9542aab314749f655578202075419a5555a8fe45aaaa9c70b068e1d22aa8c69108f9553e2a99372a65b154c996554d8e124992aa5c3df2149552635e849caa8f1b8c3a451a78d121ac48d355458d62221aaa1c7272245186e02080430c35550633a8268aa7f154ca88c4c12a2154f60d083308c131a7c31287170c1154ee34885fcaa2b175ca8a40e381c603f2118c231045a008aa9cc4a50c0554de0eb81408d830f7c38085d5087a154433f92171082221c8fd86c108c154d607e8efaa83350649dd553389be21744545531a0d654be8f08362aa5b132c37753bb8aa24eeaa95c02107ce4992a94c2d30045549e35e844d0ced))))) (q (q (q (ReplayFast.packedGroup 6 0x126a2dbc6ff0b6d0d1621e941a863301a432342e38d0e4e3c0da82e285cb4f6c1a286f70f0615b41d082e50d120e0c983932a85cb4f6c3c183a1068a4a4c979879305ca2f345228383063155d69839058a7b70d1400492838f262e6a91cd2391ff63b7c0ad8de886331c6c5d6831910461ccc9414345ab2a0d1218cc2c506322eb29c2c5730f9649e49ed5183912648b45ca464d87be2e321a2c34505ca002438d82c50ea62e8459a90eb0ad6092c2b992d323860fc45c683df0c9a12fc8c1870f0ed2199c9068b68a3071ca4187880f06a641b21a2d183068a1e4c5b851838e361bdcacd83448f97198c3bf4345aaea0d143e582e50ea64e1436b8b71164e19fc8f192930efe2cec517869d0872088c8c18baca70b55d41a287cb0dee0b143a9905910424e149798b6eaaeb0d141bd837f16ea2a0cad489dc868b1c6c37b84c10aaa0d128a1d5a914f51f2e8a182e500121c6c1628b7717422cd440f8a8f2b521f2c4f4514385ca002438d82c50ea60de45bb8ba1166a13042a891270c9a2e32407c33b151d193637b85d5101e0f7c342864ca1d71e645cd48ad8982154c8a187630c96193c456887521d545b63cc8b9885cb0b941d29574903f1d4c8b642e5ab2a0b940048a8e8cb706242c68899103e44b2172d5952b0a0b943ca865aab0b5654ac280092b4e2ddc2b6838322920e94aa18b68ab4f1bdc38d959b8982154c1a25585ab0a56561ae830f2b45560643a887b115a477c32e83648cb7002432d8ba12b022dda32dc2e50a92130437b80090e360b143a98ba10e1e56a434a876b13d20de411090ed1042196c4125585aa4200245d0533b8d164ceaabfc5550ad62c9aabcc70f253955de2aa8b74aa431c3c96c551b8c4a188455a55198abe2cca9cbc56d0ad62cca987c68f2ad94bbe2269188a44301ac98748a1887222828a8c0931c35416616283a506c11f2e11087ca98a72a2460bca19054a270a1a2c3a506892eb6162922093e72e343148b9a932b2df44c9c58316e124ee33f89f290871ab442148af8eb2176c35b9150909b053c7654779a72e43d2317c62f02be055c6ef462f9fbe054c70d45e58eaa2132004c009115d0f76a7e859718a50026004878d06fe0dec4f195a9151100262f291270f1a1e3c1ee870f0ed61db433c86970d2a151c5be89e30ae600221eec729061e0d4c2f2878d074e1dcc1ae8a8906760f0c82c41af85ca306a004c78d105220943d18009182e1de45d640098dee20a441287a310421c6c16287532a321bdc414882110b2208c42092170f1a1e3c5dd899318aa26541ef87a125de024c8fd893b035e0f7423384690c5e0022797c5731e5d30e62d08c38a223024c3469110aa2f18944fe545b8ae62d3aa26d2d3170d17963c685e516a91de62ac843d0ef21b5c29e477984421d4c21e868d0cc21de429d536da8b614f2976c559289917962f288af8f0e228e3c68b988c9b228c39892ec8bcb179437b83a70e360b143c7878d04962dc49b6870f25b2545c59745e5915e0de41d3871b058a1bdc3a9878f0f1a092c94285730dc212f496992870c9a2e1c1b08b2f07be1792457c8af0dee0de41d3871b058a1e345a18b710982546a457c37926da0e4ca9085730f1a56049698b43170e278c59786ad0baa20a44578822a6db0de43c683a726da2a22a8cc4c12a314db69b6882126554db6403936caaeb55fc9b6556ba22a0f3aaadc4090a0d54ce2ce8b5caa431e3c172551baab61ab42cb95d4a9fb1ab42cb877ca9f31ab42ce877ca6db1bdc162936ca5df08849778810a8bf089414d416382c62092a12d50b08194bbe3d38248a507224c9164cd38a121742407c5d507be54ca1f3c691233e0f9c011480984525092397c0a70b463a7a1f3c3e708f1092e12582e515a51bd62b6928285cb1cbc1d086f728be570437a83bb14624bbc1bc838f150a0cec16080f305ca20244028893101e334ca8d54ab814e4da2977c6f52bbe53e45b595c1224e2de42ea86f70b3253f45948d4329561cc497754f9ab82449c5bc945f0e5e1bd41dd94f8aa374bcc5bd54fd89821d44a2f95c10dee1a54a1c8555150a55aca8854f9a4fa28c49798b290fe22deaa7ac22306fe024c152835f0f4e4baaa2fc6f50496568aa0fd40117054de61119358909b1af49bc443f8bb654b2004c4c5019610e421f8009109a12e29edd5d70ed14db619d888181e60dec17247f1a2c222043f8493b8dee507a1a2c2c50ea20d14a8d893aa6b34c1c1af533b87024cec983d1db0ec54b7e46c92b7ab6222fa957c2c906160384a034f638b363d8a946c0f31e893d8e7b18538a4c3100c1ec51f9806600b424051c5a20e53c496f481186fe20a218cc1d91042204418c516d8aaa56f2632cc651415458e00e8140a287231445f88ad10e24d6288bd26110c5334e38d8cd2904f209c1b34cd383b248b43998318927f15b41c19542927724fc1b348bb820616548e292b70a7122be3a982211085214622385752419210e21c94f4901b113488b47f18dee4aba397c7830de91b76a6385068c1307643044345874a0b14a2d424b849615541a284c115f21b741d083b72b8628c45c186af0b361c54ae7877c8dbb092c2aa84c10dee1cbc5af850d0fe22a1407984e110ae21c436e88af17051fc61a28af92b821f361c7916d0cd250e2397d5c92b8224dc49d834515f2) (ReplayFast.packedGroup 6 0x228a8b6c2390f2a08e4387916c9f9b3f3429f49518b3211044a8882310ee47069c186db0a7d44b6220912d0fb2468c87b853f0db647928d3d1e3166d31b66368b549f9b21ec3ef818098db08e43c98c6c914708e47e6879311462e6a8c2c0a72a2216649b445c78ac206242e35181ab2a2cd246dc441230913ce38c84f2906f20dc46d4fcd8e1e228c5d04bf58b1a2fd2706cfcd1c19447e3878b98a22f04ac2804ac387560ec45614c078b3616846034c2b8a22092a451c2390e1e30ac4515023913e350c43b8731242e47ea793c40309313216599914916cd31b63878b58989b1e346164c2b8f0e08e2600c3a906c525362cc894c97af40e474a827320452eae0a287e9045209aa11dc65f047529b606a87e894cf0eb41b14a61aab610248c493cd021246da52ec4db1e31125e33a84970541294eaab84f692a3088caa2494da452154c95444e589820f7c2a884e4907b3c9c806471182020754385d11709ed1bd63a782c5223e460211cc71104721c2c253c789172d08e63858239168a478cacf4491897e142c24842398e162e5c37a870b16021c443cb82390e22294c41e939b0d061d342ea870b05b21b844a88b57129a2dfc93d8b732a7e110443b91c113ca4bfc1d084a694a71bd4acf870b237e2c0241ec70b14711bd6acf835d2b461c2c5ab939b0e2220f41d486830de21bd241ec83d27361c4434182392b3e1c2c37886e114a6299c45e8a6124f62972533c5532a7e1e8c46483830ec5294e38588bd14a520f6388870b107a1e5c615483d8e224e6c341870b0de220f43cb8a67107f0ea437a483d917a567a388c70b0e1e2e72248c753058a040c39392da8473567c385870f047212449498a6c89231c3c38582392736567c38886e10922478c6004491990a1a946188bd707be19ec2528439014e20f45d58493092231b42cf83f5189a13fc979851b0c7a31fc1f9861f218520f6422883d0ad654e211cc239107d283e2b791a6907f1c2c5ab42398ada567cad6939b0e161bc43bf92f30cc619bc34e95b116621a0c3a685d507be1294a9c88a1107e210443788c726e247ec3b181ad0c3e0de411c9409141d56c638584aaab5b1c2c5cb44aba3c62d12253c6a52a7e1664053887710f64b7c93b92170ffa1f7c36286cb0956129c0be91cf04fe06143b8559f8e162e7aacac56923f648443b155778f2e2dfaa5dd0f70f3e4dfc1b15427ab3e236296fc55325bd4e6e385871127362e22a0cc6b5284d4da643b884926d1182e01d80390c15504e2018506a7374e6c3888793170d31ce3c68c72a7371c3c3888b8aa52f2dcc3148b6ca5072d545a8862916ad47d65ac855b169938862b695769abf189430f8c769aab395c8e88f9b0d963dca662c06f00da119e320874a847708ec2334cc1913e21dc420843d07be1a149cd8d42917316149b948ab81024a5a445c499111310ac207485d81020502407c0d70579202e160870511551ece2659284892b212424a477183ea47d239cc6ef03ae15040a4471b84aa025237bd1ed0215174e383876888db096407d42e78036006498042e3a3f60f7ca0c400980122c149418ba116b6174c3d9846d101e2a3c16082e324fa2cd2171c6f705c603cc22a876b0e1a04fc5c6912913d208a4a5d81ad05ce22249b842e38d2e1a3c4f989e905c62e32236cb5b0f664a0c5d08009160a174c2368573170614443878771166a15ac164871b255e06b4aca86f707be4dc4445921710ba22e426f84e7097e03c45b48307271e0cdc39c8b9488db2d6c3878771166a15ac2368083171a438490589e907be008404983f11c411ece2e9928317421eccae387b316b62ddc2aa8729061e0d4c4078a8f01e63c4a3d9c5d316b64a0c5d08009160a1ecc07880f3151e0b24387830b035a449c5c6880b26e2357a405d5ad11051ece5bb85d325062e840048b05101633045ad8b7709821554ad686f710ae1394ac187b299832d6c26085550ea2174c37b9283174200245828729061e0d4c4078a8f05820e144f4869704523304a09880510ae0b9c27081ad0a2246641368b8301aa15dc3f44cc1a8ee3302405cb5b16ee13043a885d30dee4a0c5d08009160a1ca4187880b10ae3314ad68353151e3554a0955ad90e22ddc5ad95832b4f41ac59a4cc58ba64a0c5d08009160a0cdc40782c90e1e0c140d68cc51abf560c59a4cc590b6485c5ad93712b29202e5ad84c10aaa174c37b9283174213842728511170615dc3d9cb3507be56522e9cb5b0dee4a0c5d08009160a1d6c38d8729061e0de41c78353101e2a3c16080f3278a20144058b770ea2155426087b31abe174c660876501c5202e1bc8b5b00122c149418ba1071e2a3c37b880f05824f1440587d301e60e444f48cc5166a15ac0498164998b4a0c5d0857506f22d6c0048b05071e2a3c37b880f05824f1440280f3061e1ca41a994771e263304662856128262e0c25f914916d10d561aa922cab3707645ca42e3870a0b8aacbc09313d156568938b8c9abf1c6c394830f06a6203c6af8a8eab0b2e549c98b68a61308bc984400985ca00245ad552b887a221aa93c7552b2d538e0a694e2a9f31a44a95541b8eb2549a083c059020d4f6e38f94f8a71f1d6421f53718e024dc2305c71d0c1547ee38091fa979319f45e4532b8d0e4e3a86ec39121b90d0e219834295ab069456a4bcd807a)) (q (ReplayFast.packedGroup 6 0x1bec3d44c718bb2176c483c06b00d21902326cb9b0bb21b7c63c874518e24c2c5cf8b83120e4b6441a8b5b166a19346bf4c718bb631c2a14c5d90bb62e3430f8b94990328f415289e898e331c4314861f190131c62ec85db18e131e68ca915098e331c463c530b8f324c2aa0fc5d90bbe095410881cca80319ac33983c522aa0a6a9fccb9f0f262e829e6c5c903254ec623f83f0a62b1d1c2199272a623241c5cb52cb81ce52ca94ec4fd093147d62ec85db0dbe18f410791f4a4df10cc32051f5a59619028cac6df0e89092e1258b7ea1a34c4461744e3843e138a7fbcff70b8a170c8684ff79fee16fc7f84abf96b603cc5474ab9957e2adc3108ab8a32314749d8515197422e6c3c98b9e989b187c5c64c3195821e4c55f44a78f0e129a60fcc4d1861092e1258c1ea21f1e3c6744e219c42507c5bf4e219c422e743c58b9e9c4350049fc4ce984962d3a46dc5d70d52236a635c0d729e530662b382930ac230620b2c08b02c931a671091f4981730f46058b4e987b15842aa8b6a983728bc15289dc97ef2df43c48b80879b198c1e649b18f12251a4d0c24b12e9230e349863308e910c6218814a908f54a437746dd9186211c4fe460ba1aa3adc24490ce89cf132c45944a1889a1282262c6b30c35130e383929c835f10ac24c409195fe2c0c3c98b00801306bc57f84c30122131464389b11366002438386dd09cd00264d889b30996002493786dd18ea014c55e8c2f01e6182c63591490ae62f548e1856b07be0fc4a3b8f308c1743ac5cb4009972e002456b44e7936226cc26587590c1631ac2c68bff027a04fc8ca84e70ddd182e26587590ae648343389314898b132c3ac84c50c1604f409f858f133e26846348c1b232a092c5cb8707273a30f4377460b898a163c2d18bf6898b1dec2d18b992292132c942857317be2e8c906856b0cce1dbc1b5839113ee43848a844c395fe06bc5cd84c3098a132c459860b00a61ed42ee85df027a04fc4a38022916700fc02185068c17168c30592ef1685182e8a485a319d21e1c5cb851d15122cbca1583f5171e3c7c46388930712182c459861d0e861c245aa8945011a2e1a674c5470ada43f45ef4c3da2ce010c273492f821604b467446ddab0e5742273c2d5221e459a262cb9b0b1e2df2261c1af012106c62d085a317d102465cd85a116c502360798f1f11921f4c0b2808d012205844628859118e485c37e868907be56549b892e109ce080421381b1098613140929190887f1a648e541af95fe478c3c18b43125e16342cf81af18924e1461e41af827e04f41b983b915ae1b7421f8b99270a1c1c0d78b96887f010c26587590dde10fc2ee919500ca10329a6d1950eb2014c37784d12852008a497c78316860ee456b83bb0b1a167c5b1894b128e2df451b80a706d60dcc09e813f2562465449788a3172e014c544835307120cec742492fa5e624ba8f5c0f31c7524be26591eb04de33a408543e3876a0f8a496c92d125e01ca06fc0df2699001e0218006a6171e445cf51f98cea19a48fc4c5d8b0a163c62e50af8b7e42ba0b1c37f0126058c84d52fb89463cf22c3c5870946434a904c31b24120a0236ec4cb0dba50aa84dc37f26153c868468f2109b6426a13fc43d25f509e613f865904f109ee355827a8d171a2c1c58762a737053470544a18d7212829cbc6590ef94e0e2219548a6df024c707535985861bfc9ac53698e3e16843be511f8e46447a9a7c0530eb219c4229955ca5e31c743be52ab89824bc290fc5990a75448e2ea95aea1cf088c99c921f21cd300636b86cd0da21b64891446984463002231c4690c9e118a946c5db0bb2190a914c8c7242e4caa13dc3a3175a076490f827aa31708540e64f5d847e3d728b0c871119a14ec29c86570da61df288fc6a92315433638280f305d13c7e2b7868925a932161c682c926de53049554c6d80f6008a451c7592a5922862aa928c90c7014c018802f06111c3e0048adc85f7014c18287bd0615014e431805311461c3c8f18b4680a7218c02942399e3e13748454053847231b4029850d097e228c9cd870f1142167c35482fa90c708e44318793190a228c45e939b0d0631b43788aff107e28da642c8a311730ee43c148639146478c11c88b90f2632145a18053020631b445182392736167c9a78863112643348df8a370efe45843598b8ea19b31b49c18238990b08e445c879315ad22e645191e318da014c25f82390a1a4e6c3878b4726d2167c35882fb11434bcc5c9488f8ac222e23f8c6290c422e3a296c5990a591e569c18ad680a7228c11c8c6d00a61e5412592f30f264e5c450939b0dc22b5c6428b8f22c21fc44478b2f234649eca9f8b7080a7228c8f1939704e2228411c939b0e1e1bc488f86290f064bcc3bf83a124522b6c5a38b93014e43343fd81ad0546499c1c68052a45308e463688a10e1e48a29cbc8a1114608e49b48793252628da9c1c2e515fd4da663688a304721c3c51d91bf24532c0c1728ada914322844519229077a08e49b488a3077208e43c9939b0d0631b4378883f15fd1dc601c8770a6d31e4c51b516d8f262bfa642c79312a3478c5a148a1914608e4636916d0496478c91483bd07724e6c2ea870f0dc22c0c51d8b470ea6088c3588b990cf625445ba927b190a0f7c2529397114125463a98950a5b71e4c5b152298f06) (q (ReplayFast.packedGroup 6 0x1d1c31e44218bb2176c939441d81ae07e419b81d5007217642ef80310422095c68e8c9d026200942108819082a107403993f3123910860628d76883b105436f841d1afe52cc3a385911aee10646ba441d882a108420e85911ae9347637586df283e0c1ca504cbf997e1ca4a5984330e6a35e2688c2590569330e03c944e997f1ccc6bf4c7980f2026a63bcd6f18e719ac55fcd7d0f0a1dec09442e3894e31cc63b420d8c42187c5cb4129841a0b8c55f8129074232fc51e820d0cd619cc63c4cbfaa720ebc0944c79997e0a6255fccc318f10d7e01e8d22841b54e409483a1041a0b8c33586730dbe062c1af8b050746190c51e874519862afc14c435f8bbe062c2ec812907421f340e886df2a72083417186431a221d1430e8d211a5e0c446618d1c82530b8c56e812906be32fa698c6710cca512423e94d5013532fe1069151078317642ed86df262a1d12094c3c102520b8c69a83c3197d04a617183c11a6a32fc1b581288d0f1a1c6984d3586be187463cc20d18f1348e01785df0bba0204070802299c70dac1cc4cbf8cd619cc14c8cc31ae51a1e18a8ce2878332fc51e435f82520b8c0c58687071e0d7c1e08359056a351a1afcd2302521a1c1c7818b06f208342ec85db172a2e344f48b0517361c9411082c506be208c449919703aa34d4171866b0ce60f0c14c4d35957e49d2691c2e30c852afe6388d608d0f062c2ec812906f208341718a8f05822e3432189e90e061a1c93a861d157e576a661c5db0bbe083c0f64129998604a2688ca8f23ea2e3255cc1930b921d1a094c20d05c61bac36f8ab919ce04a406f8306825304a45474ab9825208346ab82e30dd617642ed85df0dbe0c5469a81ed225e083c1828d6d0e8a2ae2094c20d05c6176c2ef82d9025234d40f6912f00da03fc6124129841a355c16c82e30bb2177c18a8ce701ce042c0368129039e348a661ccc31a2134ae1c4837b163d3446663818b151e0e144f44cc7951e0e245d04cc3841a0b8c33986eb0bb219942ed85df0dbe0c1418386431986462ca14931504d5330e1718643041a465265fc5db0bbe0b8c13881f129ae0f1c69b4c759aae340c0a794a528d6330a619cc35185e1e4c619435999022e6a15ec5d90bba1b7c96c83f0841b0834a45820d05c60af436f806f00e210bc3a1835898cf319c688442798ea109c2128d8c98eb4fa46cc4c6799fe181468d44218842109c6bc4c4d8bb6177ca2a4bc9881a35d217ccc9d1946136c645420d857a17642ef820d291a0bd417c8213039a062c8a88bb924be2d6c5e48d7f1ada337426e8d9d0b92053c68d4bc98bb62e545cd85d918992ee65cd8d43170508365dc820d057a19c42ec86650bb62e345ca8b9b0c3e35fc6b6887916b611f41ef8b3497730af42ec85db171a2e545cd861f227d12be2b68ba0841b0af417186730dd6199436f8379041a0c2c1a99247042e099c6338b9a841b1b7c33283790ed612bc02d8217041a2ee4339866b05360a64017866b0ce219941a580e11f164f225dcc6df0cca0de43b582e30ce61bac1a583c706ed1c3e5dc8ba08c871c3c5cf44af85c61b7c1bc813306a219943b592af06950af6a6082bc86972c141c18ba0857b190c15e821b05c651bc49a8c7123921d04375913d16b617642ef84af069632fc12b86710cca11f42ec8b8d166a0f7c666815919390d2e1a58b9a895f35a46b284db198d0d2e365834a857b086c171946f06a20b642ec85db2582105449a8c712392190c3a085df03da1874338866506f20bdc17a8d4d057a21e411b818b08fa2d6c63a8bc9095e34aca3c8bda98eb31d46438bd518f71c049fc44af8bb22f246958c7b17b60f7c6bc84af1aed34ae37e9181171912be69585d918f62f6c25783df1a72333409087709a9b24d4638821b28de472432182e306a20bdc3a08b9b06961b2c65f8b5a869736346bb834b19a132fe65f8d4ca9af566c56e426f825a535c1375545960a0e8c56e553f8bb2176c960553985c62b72321c5db0bb2086c171864300de0d621a4d47f069154b606a94d5226553ce21994b384324a32a3ccd291922116c692542992b251aa64ccc991aca116c6b353f98d06565291ac1cd05ea09aa90fc20f03d51ea62d98bee8c9b110490f45918bb6177427e840e8697136c5ad43498dd6176c2ef832f114a4fca171c64d0b222e6c2ec86650dbe2e34a14867b06920d1c9fc818b13d254843b48b350ae62d6c04982e316ed0d262c88b9b18ce062c9fc8349285225644ab864d0ce21764332834b24be1424903851d106a1ea4a24913e869716442ec85db258231c45cd8c6703164fe41a5864d031e48d2633ca8f291a50a42ec8b8d13d206d4697821b18e20af46338d28997f32fc26d8d488c9b16445cd85d9171a2e0ca14864d26161e5c1a394b117422a3c697818b23eb06d44f4464d970617642ed863d0e8231c4898818c8b231bac2ec85db0dbe193431e946f18e21d1c8fa84330662190410a8591032e2e0ca3f8309151e0624a3c4d438f2e2e822c8c5db0bb218f436f87470a1219ac33886650bba1474a8494b30ba64b642b9849916ee2e345ad8b69166a2d242c88d42a967176c2ee85d90c7a1b7c3a3851d2a12543c284861d0cd619c4a598499172a2da43d48b490ae20fdc5bb85911b1152ce28486710bb2199423c87a9971a2e845ad8b69166a) (ReplayFast.packedGroup 6 0x33442438cda8a07026c057842703f6081c1a48327057a04942ec85dd004e015442a8c431a5a541c65044b5864e0af40928337015e17642ee948b07e201bc23993c10366015442a84b51942053462341b3804e00a401281b319150c9e67f83271819108605b8bd1278201e4a824349931a02ba103c207084232a2103c0af199a026a0fdc0af013617642ee81fb0c46081c6968ca8840f02bc04d81fb0c461b7c3a482bd19f6109c2ec85dd07e210a422a8473193e328c6508c9700761cdc2e080c9040e51fc645802718c1081e64f803b19461ba42818c8d09de262412841fb8ce61bac2ec86650bb6177c0f98349040a081c10081fb1a82348469981cd283e3474a3f94b6869307cc2ed85df1ac6080c0fc81ff1aa634fc69781ed06923472311c62308430af4057814d08423372311c623057a33ec2138c43057a030401280af0bb210a42ec85dd29160fc40378455188e318401d8c0d28fe333a630c05510aa541a623c19b19a1310e0a682bc931b17642144623a9060af20d9cc9118c2325a04dc0af0bb21774332809b0ce24ec204dc2bd036603240638bd11b1e352c03c809b02ae359a0d9c0af19e2522c035805d0bb210a464e82bd006651cc60894a90dd2109c0d985d90bb617ac1a08503181a062c65c894118da15b46218c47131a188c31082509973304465c815119f930466ca815119a9250636f89410e863042678c19b19e202ba64ecc9d015d21ae21184b510d6144a67fc03b007234ea67ecd231b0d33ee09281231ab92f460648bd098e7366467d8d8a98a301640cc4a6f9a1233f425c8cff033a01e40668cbb0ce61bac36f8cdf066a0c5c23681db1a0a0c2c1bb87e105c231441bf8a6e857b02bc15e8c7297e71b1c27fc733172d0af605782bd237a522a15ec0af106a19ac33886e90bb2177415e877f0252327492f83f1085249ec27f849917e531fe362913e98db497c6c78d9d18da36525f9c5d90bb60b8c2538bf31b2e367c398820d18fd3496335867109390c9e1938c4c9a4736542778cf29a1f034c14f4ced81a633b2639c835193a31ca678c06f291533b609c818e99d702bc666c5d90bba34b220ec41d1b2212246c44cc3a8ea330c27584ed19d9330e6c284f119e132fe09593aa8bd700fc07385ea996332ec68b815b191d32762ec85dd2a1d31ce68d8d151a261b7c639442181c2522c03780f8883b122c2468d82815f107405785cf084102be05783e119991076210841d1a1e17246be80af199a19ac338835f1962127464e817519d5327609886e90bb617748eb8c7789fe1034035818e98e71d0c636c7310d8a2e5a631c6e9007e010c2814bc9807a4d5a5d9cb7916f6187c5be4a73983a2fda427d32703311ee633294688f5b27fc0498bb2884335f40578ccd0cd619c437485db0bba10746878131237a06440678cb1093a05d42068ceb01c2531427f9436883b35f40578ccd005e05ac0b78ceb196200fc96540af98ee02bc687814f1aca1eb464e888d01ce35f40b58cea815f064c20e8d49015e356436f842118ee19c43748d7b02ba35941b5854502891eb60a68d0f0326056c6bd814d1a1e10746a480af1ab21b7c210c5c91aee35e43a386cb0e6a2e5a20ec0af1ab2047c2ed85df083a32740a684211a1d10760578d59023e19ac2ed85df0f5a107469c88a514e51eb6687814f08da35922f5c5df0bba00b463644b984160a248744421883a34e44528c76855712141fc426f851a4b3a057c7b91a9209bc69c8027007202bc3f1842103ee2f24687811d1aee17ac1558273196209c436587ad109e4ac4242949109710aae6bb86cb0bd60aaa5e4cc77026e1ee4137866b229a034c64e81591aca0dac3bf9400957f034c8a6491d819e45323dcc91d0f7211b42ef85d904ae34941378d39015e1f8c6b287c998a208dc07d47b9829a3272210cd770bb2177c06580bf018a35246588c9d18f2095c6618d651a4a08dc62840af815e09be6268327064633ac1378d6e815f03c40138d3900721f240578ceb022a10842f587ab1aee031464e86eb0bb2177c06580bf019235246588d0f042e095c63c8137227917ae20a85d90bb6348c6bb426f82ee35f2057c7c90f7204b46398d6f197e02bc6a485eb157e32741378cb1051a02b400b810a957f02bc6a48217025a1f2407886eb0bb2177c12b8879227909be3dc8c731ade32fc0578d4904de105409687c927e234e401c80270172043c2908d7902422afa137c5eb042e09ba2f5c5db0bba01ac06880d5196235dc64e85eb090a12245e440af9a7200e4013866b0ce6176c2ee82a303ee34d414d8d37015e01ac05580cf081a343c6bb8d75023a318a057c12d0f9219cc33582a31a6a0a6c0858017015e043c69b8d3903ee00e40138d431af204843d584231aed350e3358671253934de0658d769a6b31cc6b787c90cd61dfc1e34d2388464ff46bc8741299932fe6398d6f0f92519c13883c698e70e846394abf88421eaa3e4c66b0f920c94539cabf1add10862ec85df03ea07dc6928d49283e095c2108c9c8f930c3c3e48ceb022a03740828d7d09d2176c2ee84ed09e235e44448d74923b343c2c8c13726a510860ac8d64883b035c20e8315293633aa20eccbf01ae075420e8421031e349419b86eb0dbe04e4098812b0e92333418493f305be29ca210c421066e17642ed86df0866)))) (q (q (ReplayFast.packedGroup 6 0x18c8f180b125e607ac46f9029209209cc7534275857a1f3c1ef86850292017c017802d0016003c019806300ca191c8f180b125e607ac46f91fb1e6a36047128ea7218640a444182ab0dea115c13a851491bf18a431089a88f9f1dfc492866d0cc600b401985770901198607985770aaa3d1a1eac7510cc10d16017802d1c0a3c1c0ad90548333251c0a488f3136206644a9421d9dfa37ec0a68fb483331e443c6821d033256a44a7893711c217bc1ea921d124a248448d8ac3058a53d210ec14900be018c15d41998f221e34030805f005a00c403180650a06066434b9501233209a41bc894f126e248410e85ef0ba60eac49689250ae654c44994199857a1e443c689b1005e00cc476819911be23a42f7867b0e06239447180f30ad60f7c3e78eff0ae61b1c365834511cd140e15e802f00620a942818999121a06d477180f312e9140e15e802f0062140c4d38915036a3b8c079897c8a070af401680330bde140c48781b512160fe4484490f805e00b4487897912be03cc0498db68a0700bc01680311bda3b8c049850312b52446256900291df117482248eb85c20b7c703486780a6442a431c7070ed5215601880332a75210e0a4805f005a00c40318699045220e615d82689053052447945fd858217f239bc5530dfa1a24954889e8deb03cc488450381e62422155c0f31225066647782bd11d5052639b8503001a002c41c819911c20aac34b89470ba61e4449b85730291066641c87370a06066449285ef126e1e444a341999052066437a891a905320e415e893d0e6e0f2c1bc912906fe241491289208deb0f2c41c82bd127a1cdc90e88548333218c4908221079620e415e893d07be015438085d50e6e1c1c281874f00c2017c017802d00661c8441486f5104612f425f84c1242e210c498893323f643c4494861d120a4a14451927503320bb47064863879620e415e893d0e6e0f5442ad129120920e628189b112a520ce34691cc8fc30af449e47378e6e253a3e7c02f00661f3c1ef80f31e611f3e017802d11d6024c0798dc48f9300bc018901909b63bba3a4c29d22ea0a5a39bc9470f1a140a372c0372545188e16791bb03ce44822fec5d523d1177e0da90fe848309048034513917a568a281d29312ad12e62c5942e896b519429c4427805e00b40188dc5047e3bb2210c69904d10fe61ef80931bf90f561c792248797018402f806300ca24b21afc2c710c50aae1c882aa86931c04815433f881a141a193c03100661a44ab685fd0e121912171c2c30e0a15a434482e285f3014c16388a285c70df49838360857b1c3498742ab844a1a5ca5142a9808200fc37683348527010401e86750cda0a82137c5a10b4625a212bc043179908c6107842d0c221902103c273055107ee8ba937d03d1076e51e81b3875a28820d7d1530efe0f0a0ced1e325e61042092d3d900a6534a057c7550eb60e6204dc685287d01e603c90c1091242fa03cc48d091642f2026c545093d012e60c8293067d0126025804900f2013405b914c80f302dc02a83db0ce2199423c87e8809b012405b87e90136012c024866b0dd617642ef86df009a095c18480790aee17243a3877f025202bc082cc25151a1e1c54540af84b20e7a03cc193009501360258049005a02dc33586710dd61b942ed86df015e01e402693f5015a04140c891bd0272041c1ea8498820b19ac33886650bb617742e48231093248dc20740afa93e32bc05f8d4a8137012c68780488097012404d804b016e17642ef8d13017e032c6568d0106be095c1378a6e809b00b42ef85dd17910126024804d018602e406280b70cd619c46598d4b007a12e46c8877f02521dec6b8828d015a47441e3800b035e1f0c9f9404d8dd2140402680490172031433586711966126405b9298809b012405c80c500aa176c2ee950919de32cc6c68d931b2213b41af8cd109b62502024cca1017e32240248c9f009a026c647805507b619ac33885d90cca176c2ee86df08fa32840658c95015e10ac2e4840f0efe1da428e8129296632a44ce82e2815f01541ed8ca7191a1ba42ed85dd19461404276950919520d7c17c8940809b012464f809b191e02dc374804d245e1402026c6eb0dca176c36f91bd07a9012664686e907ea02bc64580dd194e141c092804902ea3222024c4f100aa0f2c04d8c8f0092013405b9445253212141fc81771072326c3e78295020a324c18a9131192d04962d28c8b0136323c02a866b0ce21ba409285c90efe1514652812909ba301a092c4f100aa0f2c024804d016e0f6c17c8ca30a2605d44338c8910660aac94c40af994202fc1af8c8881374f0404d80c917a231e401e84b91ace34f405785df0bb2095c694946b0f923342057c0c90bbe026c2ec82571a522f4425c8d3d033a01e405b87e10bd633bc057826f1ae102be02580b7062e076a04dc0c70192352a02ac0af106a02bc2ec85dd2a1e02bc04d85d90bba34b415e812500aa081c10081fb03e608140d984b7283e24e465e41b38ce6176433285df1a3e48d4a46413381a209ba092d4c103f501560fd94c100aa02bc04d85d90bba33541f884731886328a02ac2bd0306063405785d90bba015422a83f080ab02bc04d82bd0842026c21381fb040e0d2425a8327057a049419b850319d606cc02a88550266530466741338c4604cca838c468c47) (ReplayFast.packedGroup 6 0x1f5433c876b06f2200a2ffc5a50a6a17fc57f85830a9e1f8456b872105822d5432f865d0ea2130495595ca8fc32df429a939f132a2dc45be8a730fc221ec3ea943b13c6087c51b83fd06f20e3c544854f100520a638293d2900706249738b548fc3197c3e4c54f0a7517fe110822313c628dc4ca8b7d16e24e545cc86970a9e17fc43d91df0f020de41c8926d15fd1e063c7876b0e0e2e5a2ffc18b0eaa17fc59786c3168656345aa45ff887a14ea28ac00b027e19b422691a088af002cac3442782da05cc7a9420783ee200c10343cb9bce3fc422d8fe6872f010c01f8167070f3e5c2448f9a870305b40b48e56868b3abc0b38f9a864f010c01e8ff31cce12247f64309a52a126c31d87e4858b227ca0e91fa854f014c1844197a932065a13bc0e7111909d603580690c89091e0058743249e086c97e4125826a04920d1c34700a60b3c9528309071a20aa0ccc00b2b0e228a0a4c081227504ee340821f054a091a058c08f054e0912056c6990456025c134406580161bb445992610045018e192830d00a61bda030c4ad094a2c3202fc69704ca09ac0d181ce8067002c03987c304321d12018c40b0276103c306849c805f0cbc4528330805b1bf42a992a9265900463f3928129710036331866f04d9002e0168011001a06640a4921d0016251c4ab88f312360b141d1802f066e40cc42d402f80160524479800d243a246c0cc8957128e0044017803106060de45d68823112640c442d400b80162482008c00b124200340198011106224f2008c8e1002200b63e4894e802309d41c0800d243a002c0298031006624f42ff86330a2a251a005c19912ae002c0068053005e00c48858149071a23cc3f088e0801700340a48053005e00c4885838d2436018402f800b015a063c8f188f31252029c72d802f005a36940a68e36801f38dc77982771df900360068953002224941e588e1029223cc48283870796019430e88550292017c03182bb068a00340078031128e0a9449e861f036a250c80086b32a261e141cb83b903d101964a3882901620044482800d00c601944a98925079623841c38457064e18cc3c9894e8797052402f80630576003442183992a0102c605883a10292017c03182bb00222414006802d0062251c4a989250cfa215449e83cb11c2210c34c8269124247e41618547056d02c60a488f3001e018c0a483450f0207ac02f82bb0022002c21380b1005a00c44a388dd054a249441c88e091bb3a0c8218277203d20e63c2869924311f264a3800d0f26254a15bc6ff06fa4de2008c427125220a43e488e100be052403187c9056e01942138345001602c40088033043e4bcc2068079107223743f0905111bf123482548dd805a00c46d68e6d047e39f241cc68d0872241400684a508b226b44d4874d0dfe0e1c8d287628fc30a944a347c9868a1dfc33187e08a0719d423e44278332478c4ab435f8f2e4d8215ec16d02e63d2a13ac953001b09d448295a911c220a4029800d2b320d143b586630f0a0e8434a82bf005e00c48858947124a53d4490427586be0b6413a805f001a1c1c3b586950292018c34b82b7057a00c4479893d128e238449281b5054a244213ac05f001a052403187070ed61a5c15b872904ea23ec4cf850311d10d7e213835f005a00c441c87c905c205646f7483985b20184031835a8f9309d403080650a66109c02f802f00c63c444a78c2b1259109e1af827500c200bc018803300ca0b6c16e8ee7084e14cc41c8eeb0e6a16ac3e4897c884f00cc01780311dce00b46da800d0292017c03187070ed61a5c34a82b71dd23b8c22d86cb12c10d7e00682bd0292017c0188063084e1c1c3b58697056e23cc49e894711c206d41529000801b0d7c00648399342268a006c00d071e24821afc379068a05241af861d107223cc48d8bad1046224c916885ba5e6250a41cc00d057a018c032921d0c8d0d7e4a3800d084e48741a2839306be0e3c1bc8515829223cc47082a50a290d7e0a4800f00c61e04a8981e906460d7a006c00d084f109c4a347e18292017c016803100c619bc41c47cf8ed21a5c1ca46f58f961da228ac14911e6250c490891b04f7088c13d442784ea253c3cc8936801b0de41a282bd00c61c1c00693ad084e1acc9d492470c3a115e0a488f3127a241447084e3128d109e0068707068a0af40318065084e0ee43209246884f1e0c1a2400d801600340a043f98c52138a1e5c14900be00c40318237054a06d415b9008868b06644ab407980f23a8c75284871d4109d60cc895704ea0af4006801100c601949c292f30c82464426a92750e0e1d543bf87830cc619ac3b582aba9ba1bbc176924884eb1f840cc814900be00bc0318275120624049c288f9055623d42bb9521068a23dc47882b711ba155407984271e050aae0a488fd0332240c9c288f927c223da13ac275033226dc9c28997057a00bc019806300ca2e5c323867b12fa1c042aa82ab2b522454079834512ca0f7c21e84e51e6a216c3629562868b1a5c0a4805f005a00c4031857723f220e2155c275033226dc9c28997172e25f42aa806300ca0af4323814900be00c401982b711da0a9415589650aee0d1482385e320090aae016803307f109d61e5819912ae09d4a9082ab07be2492155c05f04ea56a40a48063056e019415e86470292017c005800f0066)) (q (ReplayFast.packedGroup 6 0xa72648c5f315aa21543774c8da3da50da645c1390a553226466936898f30f3c87c936898db1c7c2d0911a93ff0f7c44187ef107647ec231823b0d924baa0d4c1a903d9272e4e5810313fd31867f2845f1bc92f0e2e28f3c93eb12b44fa427b854a09ea50bca171785311e6e38e0905be37da621c77b1bed30ee2b2818902c5309601f80410665307e2aa880496a701041078072911f0624447952310f50d960c48b5306c9306699290cc900b0b0c260928f100909061209250975b1c04884906a96331c1c3b6927f0af11df6466877c949b1a94351869f149910062048401258d2b0e0ac81531dbd090e3808705156d090628289fd0e861024960423da896090411e82431c0509061208df6934326846ef8fcb02b23b524d0cac3029e26822e1c5c50b86434a52fca5f094a292a3d3c7a721d927d625289f4960f384c791814d1fa52b168478f2309b64272532c2430bc62782030c061161212a45834a238d8e414250fc37f1759285e2c7858b0b0a30ea4fed5890e8527be1d983b5142d0e8e4f78b1915d20e8c53249ef93de288c1d88ac493df0eac1d38a1e93db27b484b85b31f9d27b62d785c51fa527ae4f589ef13fa27b25f6c58d0b162fb2603c58f28c52f461ef8ed6979b2f342e185c521592f367ee85bf1fb52f26038806d0a552eb6110868d07a92c362a1814295874e6c78c482b815220ac4d64a6f85960732530c4cb228128d602983470e89253e228894e941b040c7e649b78e0e49fa17dc2fb00a601b410994d3060d26c60338350935b0b1c1a382a69353187c99549a78d56563a4d1cf2305be404a4d0ced502a636f24cfc1591bb5188e3a8937a8a1b12fc286834885431adc11783b703ce188c8d680810541267610a821b054d266611e82db1385265e1e883ee8e2f265c4ce9385145e26744cb85e11332289ca908a19220a28ac314899f0722288440f871725e628d24cfc55523c628a450c89bd2656220c4389510933b1e64518499994664f8451549978f1a28f2329c6570ca657324cacac3143a0e9c51048f9965e0a945134515845e0edc14985149017166c29c47f58f122e3a3c7c5d90e121bba3c0c2350b064ba22ffc43d0ab214da1b1c80b11a108d660e88d70b0617fc3be86590f1e1e445cb82350fea209438385d30eda1a5c34a944d13c62cbc84d837906c606d487a45ff8f1e1e445cb8235104a1b5460e87070eda1e041b185ff15fd20a631987090e891e061bc836087bb429480a85e3217508d611a836d8f222d521b1d3a515fd08d62d285350af61e0429a85830a8e458442b8363131216942bc875b0f221d943b3838f11f20f748ab836d12962a2411a882916c50f763c084c10a8e0d8c4c48791071e2d0c54485ff07b926360f383b7235926263c88afe8f031e442c187810b4a4dda47cc8d70b060d9c3c88b8e86cf1a9c97843638b06151c26088d7104a0d8c1bc83670d42169453985830f03449c3c08695170e23e459743678a8e13042c188d7104a0d8c1bc85a50a6a1df436a8367044215ec89387910b061e0434b8695141a23e44f84363896a0d8c36a9396900b215c402870501e62204a0784e092fb23c4214c429061125e6a97951092eb1ad430d91b303ca253449b844f2311253635a861b12991de604988410fe61de423149658ea254aa239c025005200ac0138eed1b6a11cc773496180f605024afc21306a117a634185e91225255e2d081032372255a4adc3f70b3e3aaa4abc5a1224911a61c184688bd34844014802b0df617a2031c12d00c5002e00592ca92a7002c9a6494f80164d3a003c00b000d211e0058846929b002c53043e780160f9a4a3c00b2a51250e00591c6880f002c20349418016494a460c00b11811ebe00587ae8f8b002c3e247bb80161eea3e1c00b0f8524f600593e49273002c7ec49378016498a499c00b1f1508d600582349263002c8cd492d801648f2494c00b240d249600591fc9163002c4584921801646da48dc00b233d008e005802280e7002c03948ef923623bc827845b208d23be22f88ee923738046ff84591bf92456135822b04520502489c6fb23cd24460f79323041e1d2a487c6bb0d6607aa486d4bd0ed512462c58490915b1d34456490b8ea24aaa1cbc16f072d065e09b8196856f0b0c15b4909894e307a482c37d26b1240e1d490e692031bb48b348fd875244b23b8c0290ee123ee37e894c8477194411d48f98a92330241fc6fd107d22ee39388ba91c3014c47048298ac220a2373c6e7024923de3ad930883670ed40d944e58e02139224bc6bd092d23d62ca932e91e71e3c87548818e0a2202311c3b70c451336266926091e315dc9f348ed80a64c623dac0530f6923a6029940c860b014c182430b80a60c2a183c053060d1c4e0298712800b014c00248e780a6482a2dbc74d0b6d22ee26388ba91cb1bf4adf48e38ab24eda470c209253d1cbe1da872e91030b0c44048dd8e0a4f12452c6f927191b063a886c0911b014ca0348878ada4b8238dc2ff0e35216e2f9885587a2543a421c58f0b1a2d2241cc38b0712270a401d39d2a6d1f861c190588eeb0cd419680eb23b919761c783fc8bff002c38e8b8f0e422b5c167871f16c61c545cb86d10da617fc3ad85830e9e252c60e87750e0e08d432e8441087a2d0c597869522ad19763838b550a9214dc43b887b110e) (q (ReplayFast.packedGroup 6 0xbdc3a24e059c1a3812050c259014138363658e0c9c4b1bbc3a282ed248d38662ed85d924de31fa70ace7d0d8e3ac2708c6cb1cf1383636290549c0b413c36390d69a97085497149f581a200ca4f5c9f513d531fe89f8c7f0d8e352a69acff51a6937fe0e489ac9bfb050407790fa9adb44e49188143124235b26f7cf5502e639926ecc55f0a922dd26e1ce19029a3ca26dbcdc31bde36dc0a98efa9b873ecc6ec81591d9d33fe67f8dc31cb137de8e1919c9bdf05340a78df88a0719a42814835906a4cf26f6c8351bc9105e23b801b0892105a6f5c29d28ba140a6cfcb53052a036269ccd9f1a7135d681d8fb302d63daa46fc8df1cf935866ba8d609aff35fc7204de58cca19c423c4a6f860e29bc1814ddd86d60e6a170cae105c20b747ff45639d22425c0ba8f828abb15745949519164515762ae8b810ad22d3a2aec55d0ac62d626edc2870575342601b8d089b9b22f4a3d4dc382d63aea038c0711b85372603580670a5d371621986451b8701b42974dbf816a27e429743d18a8215ea07ac42f07a203d26decdff029a3c02487c1a1121d36d612d90889b1304bc6c44daf9db605646f24da583122be26cfcdc91c2a05347924d999baa05347654d979bca056c7f84d959b86055479d4d9186f60e245814d8d829a054471341a9841606a26c5c6650ce609aa6c4c75729d1361e19c809c9b0b199c9984d838cc656ea0aecd851b0605746d9815f1db936166c28153029e055c6e24d859c2205440aa8dba82bb0574a718de69b073774a718ed29a733f5477081591bd5337669c8cdc885710ac2084d818d3211fa6bfc14d02a236ba519c0d929a91c5e38b8a3295c3400481682df1df523be1dc93c284c3499c4778ae081b7098406d4d7d8cce55026bdca29054a275a559d51b0c522aca6bcd23b168d357e6af8d791e3a0b7c8074d5f9af20b7416d8ee8927719f4340893a98df357ca308c6e9af3402c78782e120b500ee01d8039006a39ba12ac255056935de34792648197009c01580251b7d030606080ca9ab305a40b38e9a9a1300ec6844cdd99ba3af408c8ed0970b35645c28b889aeb33fc75d817102d63e4a060c0c70181032e06080cb01863792014c027005200946da4d7382d23cb26b8cfb51f7605dc7a54d6f9c963e0a6b6c08109393596828816b1edd358e25484ad164135867348f5902e63f8a2f1cf951f46178c7af4d5d86260c5c7d64d3f9a7e398a6adc20303ee3eb26acc6291ab5353601b8d4c884f394c2138f8c9aaf12348374d5386223d2269cc11d1a71353601c80351c8d352601a8e548b8716cc2e14cdd823e047408a8f4c99a333743628cd09a8f1b147ba4d4391d2568a4acce050d8a37fa060c959018203246ff49599bb203147db40b992b2396c05c8dd8817702ec6a38d429a7b34f47314d47818a02fc6d14d439bca02e473140bb8182032405d8dac9a7f3d4c0ba8ff29a7b109c7ed4d3b82ce05ac7404d398246045c7614d37807a03340394d359f6e1b147de4cf19e0e1b147804ceb99e233ac71949bb8422085c15349b99cb63d2c0ba8fba92b3030405d8da492ab25543c48958936b26e44da878d1375347e68f87932aed26e625387931371101e16582cd0f8a101c1ec48f991f22752699c9e5054a28e2696cedb1d92059c71f4d298f1e1902691d151094e1e345ce4a7394e62ee2690c6b70c35347e5c087991739297e2528b3c947f28fc52f8a429a27344c4ea84a513ad344e15288f9094a28a2687c23f13c1342601a8e509a0302f40618da299ff05bc0b38fa499fb05bc0b38ecc99f7059c6eb4cf182ce05b47634cef93be0a945184ceb82d238f214dc087053533563658e2c999f1b2c79f4ccd932a28f2660c709220d32f609c94ee97eb16145fa4cb98eb215ea659c6650ce211f2031c0630eb61d5c1e14caf9f9207e47d84cad851232a610581e892af1c7c4ab4ca585ae2402651c4c10f0132863a28331120e06843004c9f89f6539a4bcc22312f1325e3358707071e325c8a98745135a216ca934c9d83122a125e1c5b31785326e73f8da502b638da64bc347259132567b88dcd02b63b02496d3170f05086e10d93cd1939086e64b8707192a24b410d8391032632469c2814484371c1c3a382f5026e1d0c10d8c910f05325e0698c9a992b325c64a4c9d8e0e1bd264dc707229a1d1a64bc7070b221d1a64ac7070e8e1d0c10d81370efe1e0c331866f0ed609a464883472872454a648c35107720e52496c7cb0ed50c6e0ec859f07ee0c6a456c3a125210bc617880f688f74a142b9847a902714742e847f58e0a4ee23c5c0530bb6502a3bbc91b22b11cde1c891048bf3131c2ca8538892b08941ebc5d90d2619da0eac59b0aa61bf40ea83d70f46232446b876312260d9c32493690fea1e243ae84a714e62d8c5c3851d25ed0f5e2cd954e83ab129c1eb85d90f121e2c1da83ad0766166c39b85350e12075456b8b7d165e28dc4a58aff16c64e74348875b045e224428e85f90e8e125449689e301320ac489c82691262324423e43d78b361e242a992b712262e1a0eac4e90dfa166c3bb88ad057e1e241da83ad07660e8439b85350bb21c2456b8b2f146e2bfc9ce869105421d6c89081d707ae1fd40ea88f7257e2d0a24ac5532a9e45dc95342f380a60bca18dc0a70d620c6c90488130cbe1252649c081010e) (ReplayFast.packedGroup 6 0x76c0d983a91609094e67f904080fb01f41294d098eaa148c37b84fb2a4d3406a4390cc99ff540c7da4ced8f7232f63aa8124994308540d54c9b86b21e44677442fa5ea53c4283414b885e052a64bc78314e53256985824b96fe443c1254c618c6653e42064bc9893634949114adf8eb64d92532cdcb02b63af252fcda302b638d2129c2532265288e82b8a2321b128fe51f8e04949b1e343214a3f999e056c4ac445988b24354718845b218d1b766c686dc91174fd4a5394df10da110c2f2445f8bba176c338866b11150f2e4f583ca88bb537c21f886c88b3117471184591c55117622e845f2181280e3318669053127ae6f08c6093730364738493b85620abc03941f190d207c416583048f9f0dcc1e147399ac6297a36ecdc102aa3cda301c6031b2e3b6a301cd95029a0544714455d8cf61a044f044d594de074a25ac019034e43ca259cb330f262cc2258cea3219511e609a916884f741545328e0080531dfc014866b04c31d5c0924029977a00a413092931a22529c06a827b0576086409d86c51a7e34b40a78d6e84c309ec014826108f2478c9fa4479a5e637140e344639a6a333c0a88e0484c3478c01493f50efe19ac3c1827b0eae09840e3807b0e76075c4b0814306e615049de426188c61dfc331866b0cda00a43c1827b0eae11e46fb826127de0d047348c8511720dac56f917288c700a413d82610fd109ee676802884bf0e6c1cc825f054d09862e7911883eb05d470a41c78ed61b1c09dccff2a1900a6014813b252636fa09dd2f3005237147378029027237240c740eb9ede41440ba8e7c80c31f3c1cc4029a3c64a4c3bf866b01d6014c6c48029256226e407580530efe19ac3ab8029254a0184ad181d72526219c3da834d0e82198c09d81c7056a12cc01084d50a82398c4ac41c78efe198c3ab866b01d6014c01492a52b4619bc0eb92930f6a09ac64a8c9b127504ee3a0842f25ea55c4177847480c300a407592a50f0623b4ad04029a52601843bf878301d600a47eb8c971bb9030626084b480c31dfc3c180eb00523f5c217866f0cc64bcc949838d00c209544d683be805303ac94987830052095415a89ad071a0efa014c0eb0efe19bc331878325e65694014852500c232841cd406180a609a417a81c7039219043a24029ab4a0de407580530efe19ac33192f323c610ac94987830eae2f2488c922f177a4b3c68482610ba656a4ac885470a820aac37788e905e6187421987410c820afc0148cdd0bc2280c1ed9119245e478c06080eb05b21e0c1d0929325e601846de86dd11f20d8433f88231082180c231809313ad01865268061147e04ec689836110461ff4449918d13d607d4a6194f50fc609ec25887aa84c32f24ad280eb0efe19bc33192f3073615fc2ae826908664af2075c0eb23c64a4c95840eb84c21dfc39c8fd701d626e665e8d988e731dfc13087391fad1dae3b589b88e731dfc13087390fc902e668080b895bf17cc92d40eb8eae04bc086801f01d603a456f47398efe19ac3c1875706d60e64aec87071d42483c39c93ee997b19b43318d3b197a11f269dc5c90fc909861309293177a02d44fc852b0f0604cc64a8d3b1b3336647258153029e33f46d04e4b9c963c345834d99a9a253b269dcce319434e1498b4c9582724d4a49dc0b513f2173c295476b9a7652747b94563a472158ca70816b1b31158e2b1816f02d605447194563a996056ca67426184c21e0c5de877f0cd619bc33192f323c64a4c3ab8c9508661cec2b1893b0ed60dac1ca8269042a190439c8ea1270a4ac46508d658d9636b2650c9b91a7635947b985b314bd1ce60eb878f0e721504959493b8ac6325413087830efe19ac337866323c64a4c3ab85470742338c2be826b0a8224ec9de83731b6e499c41c82b71a264dbc47c45638efe198c2e98562993715049d94c9584c239ba2b1c78319c60574130cea70866322c2e4877f0cd61d5c39d81d723c6086c3c18bbd0cc64bcc949873b0e820fec09c818f19c624546fb8907266e553430081a50342328464d8563107209849338e51192a05d48284c9b8d96325464d817520a640ec0af8e029d071b1436590571eea05d47414ea792b2086c3c1819319c61724731ce631c093a8e2468eac8dbb2bf45798af115ee1b7457c4ea186e6051209dc061147e479441187f3112627ac1bf813a9b5b34b469f814d1b5936f66de8fb69cff16bc52f4e71a91201ca532d039200a29948234de188ba11646f04ae186fe0e0c4f342e185c22b826afc6cb1abd374e5ac879316ad36b66e981671b5907b60f688bd03d539be5e08d349c4f389c7b74bc192b205346674b098d8a1b2c81e4adf8f1e4fba521c7e9093e0354702427b94862c245e0827b15bd0ade4de89e7139e0adc4e14e6d85aa008a734c9611cd21c240eb431b875e0c6a734c07b1b0e542c9f742ab85561d122aec55d1c09370e6e18fda9cc7056c0af8e631e49111623b869525a611fc22283ee9cc71b1478e42538d32094c33b4e598af6012c70242e185c23be416d8ee29a03031c6804e538d3209aa728ce531d120c547384e478e0e4e8252fca5f165139063a294dd248d38fe06a91871c6f016c0194e2d8e0e1db26a3c0d5006533563658d4692b325643638cd49c4f1b1c7ce4cf180ba01642984ccf99e21b1c6674d8f9c0a363c9de4e0d80a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x253c17689e315ae483493a881104420e9c3b3861d1046058c90b91fb170e17143bc424f8e0e0184019928716aa2a240798543072a2df42b08b2f15fe093c0a5877b0bca4bec5a1424f857e0de45e18c2283b706a407a803306f206e41c780b996aa2dc45be8a89187a02e20dcc03316aa2bfc5b88b7d187a0eb465141a980662e6a07ac03301e9052e57f83ab146d03d69ea8bb8817303cc44740b5858651f2044c01922c500ee58e83a914d500ce01d80330112347c0c58300811300cc335877f007600cc2908523011204a42ec85db0a4249cc29186df068634943c88739296a364a044c05507b619c433286df289238dc69840338112478c64a80b503b61c1c291852101121d5401d80330d7a052c22583430d7a2f2424d87af093a1bb40218409089e211c49d81a9072a0da424b40338076076c3838033056a096c3b440b581ea00ce04481db0eaa00ec3b38033060202d412786c3283615e2019c03b0a4614840ed876506861d540928767288602240dc8bc9093638fc12a82b50dda010c27e840908060e4c1c8803300d202e41f5860124e639046b081b30d8a370a05cc03b03b61d543b280890ece06e42ba82b507220e4c2a38379050a02e454242858f222d6c5828b77100a2a3a0dcc6bd037215e4226828528ad06e62218285270506661b483c32a4e0662050c22307a9022601d8089016a4a4c64a408983b61d5409280890076510c07a80a1057903d626181da811300ec04480b52526022464a40b593f202d4299408983b61d943aa803b011249d443c821703724a4c3bf878304aa0aac26580f51fae15e20dcc03b03b6022493a821710f2148c29087650eaa0494a2181b90af2132c27388a3055638949ce82ed072a24ec14541b983b61d9494381b903b61d94943803b0a4614840449275042e4c5c3b38351059a0aa4019893b072a44e49ce87bf126203d4a2442a9855222ca166c1db00761d949438406811314840ed87670eca00ec044857911460b3494992f30f06095493983690c02542c1f542cd83b61d9404485791146139c265803b0a4614843aa81250ece510c195838f2b520be4166950b056a33a4480840d0d6e0142195c0a103321ce46e18adf036624ec1ca428b8e7206cc6e1419986d206641ca408983b61d94943808903730e3c0a240bba95a2e0a044c1db0eca4a1c49681db0eca4a1c22a874100760864291852106861d5409287670a8e510c1a28479011249cc0a290dd045e44e4a968c610f7e49945d6847308d61e3c41a84fb0516353466e80bb065606e45f7863f1fda32bc733841909124efa31fcc9d19d6053462340898d6e348449d8395045e19dc0448ce888f3076c01d8407856a0f3e1c88144868b076c3b29287262d0d0e01e89f4865734fc3d4834483b7076c2658a730f060dac6a18ce2860318fc91091d90a650af691c8e7f0c050a662d78ff085070a0c147867684c318fc2f289f884a753841808fa102ce3ada0ccc93b078900ee01d8c7f007619ac33986eb0bb651bc49a8c7108660d0c0398b530332062ca62899d072a0dac19687850532531c9f9812919361e446a0868715a50666130803b0dbe10cca378c71126a01cc37594c5133a15ec0cc839883731e442548b488077064c01d410b880e4e3a01dc1b9007610cc3e3806d0c8a4bcc64a40cb932a551466640b995f22dac4028b4e807706e439d87410a461ca4130837908f2531445a8ce903ae32e42bc857f003602240408087027e132c4518767266e02e433b82bf01960af427e8277298e042c1958d09061e0a5c01d839504d206b40d98253079e00047e08ed51ab620721e7cc9d03123694a2d8d01079d0af626584330a0e183420691e328360f1415e81b30d96370a23cc1b90e76148c2198a3304c206e439d8479042a1dac27d8ce9298e098c56f80ad135a4a1c1ce476b83721cec3b58cb980f633a23b5c1b904c21cec23c8ce9010235943b5447988f232f465c4a3399d201ec6748081146533a645a81d70286050464fc36f114509de64f8782837333a4511827719fe06e469a4cff8b66118a674c277244248bc5e0d4c51cdd09de0c98d3519da33a4511816f02e222d45e0917104ee384470a4ced9a6a33540b58a2299d338349ec4cd599aa389a231cce916fd0986a6282610326347c969951d08c532964a3832e993f1d5c097810ba3da327c08547758dda1dd2419c56b1065325e7bd94ec929b2534a0c4a4d8e5229320f8d32303e12fb61058dda8a9315246514bad859e3292031c32500c5290e2c78bec928315445d6490f8b3252aa47ec5972a6517a62cc88fc80eb1d0403a44cd8412243a005c03d0015112e22584cc811b17a404642078072081a46dc3b71281181e3a888da857b564c15e8e4902d2396a2a5cf5d1ba10c060b5816f1ca9098e56f814484c3098c6768c9704c633b4180875723c6098437586e91bda1ce42a58d8e84c3098c130830184c633b4539426399fe01ec68990e10fd2098c03485d31c32325c87082630ba6181c45a807b14860c0489c89372779344e45a84c32b6a344c39d8e589a2737b4ada934699ff33fc64b8cff0996174c33385449a23485456e4cff99fe076e0ed814499ff1d5438387b903ae064c0a2814315be020427d85628f5f126c5e4849d00861eba5facbef0b1e2fd264bd59d14e5076e1b58c968367) (ReplayFast.packedGroup 6 0x144628880930f6d32e6014821b0b5532ce8bd8832995f10e433f9164994f2d241fb8b9487630ec45d04ca586fe0884049868d2219328e591809313b1113e9ef844f14e92fbe60d8b7081431a9405049c79b2229d41c18a8c89e32fbc1c58389138d13ae27584f11f0932863c68b30993f2b845a144c7898e13045a54acd94fe2d5c19d8acc992b270c07989d898df2cec2528b2698c33c54704815b20f521e643c8f048b3b0a9451545938b3a165c2c98be88b3b2fc42ce8c36988f30f42cb8c3f8b262ce261ed53316751fae70387eb1f7d3096a3b815c983f0dac7954c1d8f1228da60cc021081d2b465418ad106762dca2fec7270bf9058e30a94c9080a058a600cb710f262dca1d8ca3b07622b6a454ca8f25aa19f45cd464b91921bfc96a864b11512e9e3828385174d224e1fb88c7112623125f7cac1070a28525e4c6b705392ee607980f48fdf2b445dc8b4c8493088412487ef10e244548954a1f887a287c1bf89e6978b1c5c51b4bc3854a28b238bc71714712ee61728b72976f086c2e84baf8f1a2d5a5d3c5d5036a30625a9c37b183d2c1e59b8a7d13ae2c848948b3e93471c1c4d14ae18f1a2d124f3c6cd13cd2b0e6e186c51c3d18dea84849a8c2f31bca38424f80a6093a0efc1df0c6e185a553c56d0ade2c8a127c24f0e8d1e9e11087a704912a7e3918a9b897e2a6a4f3c6d70da21b644f3853c95371d4c161870527d5294e3c38b3092f30e0c2b789788823456c2084a33a12642442768f808bff21dc2ff4a0fa70204949524a0b87ee02a24fac78916c5230e6918b9883930724461490b8dfa1bfc53f47118f122dc2054c72301521c448b5489391262184529911e8b6f1c9c2db48d391a62344ac5890a866b4e2419a4701870a138a149c45308a20a4c011409b8e02026a4f3c7532b01268e0308e2c93371cc43999064932b1c24a0849938dba3faa4bccc01141d214e0708f2a8c6310943188853097525de1c1867d0dfa1d8a4aeccef16f9253e68c8cdb029a329a4a5c9a320c10b2e1cc839b05960704153493581e6333a480ce2b1e7a05347f948eb960e2b0c6f4814f1b8d1ce639c8b7c90f3380c0ad9052909f42c43659040907b1b843a247bf8f7e40ba41cd0a30e66417a41ac48922f920763ac86670cda111ca1141a99a3e06a2408cc251949128e39c8b4309462cba26ac05507b632ca177c4d505de074a3f8cb85170e1fc45cb4805804e00946dd46518426072a288c6510a21170e6dd88eb1be114465d38511176d143e28785110a162a9a287ca9b0a1e2a7a2d5c5ab1009125624a8225290916ae2e185aa900b170c7fc85af1fdd1efe41e900d1a1e382a27cc49909f2126a2dac5b5215d1ebe3a386e30661049e08d8121024e3b0a3d4c2c7060d0aa698582a88f2b0eb4578477985060f123b5d03b1d2e09cc81246cf8e7a1bba2d5c5bf0b563fca328c50f0a162eba31fccfd1c8516f66f48cfb1b61169e74f8f9102ce3f8211cc2391e41155e6038c3f0b3e2fe2145c28b1bde55f229cc74b0e8e1c24a0a43338d4231b211cc23909ae136478d41e783ce0cca0e2c5ed038a574a299c5670ac2295218cc06b06310cce9a08ad683cf0ecc56b414b83ce0cca01dc14b007513f6029940a892f3284241447996f2155c5a74473a10a05547e5446b8e0e4e72203c407169614445b2444fa7be0dfc4e1444b8f222a22203c50f0a162d5a201cb810716277a1d3c56d169d0cfe19f8ff6849f0d3c12743699072279c1c28a8c869b2b844e7838b1605089e1138022867f169c19f43458882480ca7e433f8b6a16f47fc432b9cce05cc7ab410b80a6132c085407f90da027c03f849c86030aac5cb42f3972e2b5c19d8a88859b35fc73242bd978a024c50542ab8f2a2d52154c8f3172d0a2e145816902ce3a72145cf8f02da3952142cd731d9909de565833b14f906a61af8b98833325dc4cd83df12b902e60cc80b90f7202e40cc81a9006615d412dc0550bb209565aa8b8707be2cba0d4c19901721ee40198b7d0a4602e433286710a42522c2bc884f0cd600cc0d481b98efe04a20d4c189132634620ccc03316fa02e4335877f183a04a20b1c1e5004502e605c825a81eb130492a40b9817203d43838c9f0172095407ac0b92b4a0a1205cc0f50a4206648f1870704ee02e4265850725e6509205cc0f5033200cc1bc8163072602e20b1c16325260ad20ccc0f5073205142658d4281eb00cc5aa816301ea510c38385230a4200cc0dc84cb11462e6c0c482bf12962bfc0d48199075a15842ba8fde837300cc0dc8b9a850b30745dc416382c6096e0198b7c84ab0e3c019825a82c70954ad2816284b70de405c425584aa00cc5aa425582c6095438391e30a42096c26592f304ee542c19f425b82c60954019870723c60de437a92930f06151c1d08aff16e22d0c4bc8a3684ab00cc12a828516a909560b1825b24f20952142c16300660de457f8dd917322dc42c286fd098214e436787a3274e232451b87630d7619443c283a111c90956265825484b7132c3ac83990736014c17980ad19d109562bf8544849f0d3403941db81e6523a0b1c0f50e0e076c2658adf02c506a61bc8b5515fe2df45978561075a062461d8c2313c603cc1c98a8882c7076c27380f50e0e228c94384cb03521d54092803306f22d5457f8b7d165e158412795a905f2)) (q (ReplayFast.packedGroup 6 0x261c4d289ab041a31ca005c00b0cd61dfc015824a8017002ca6280550016033405c40db894e185a066c02b29e6172401584d50bb2176c12d87f119a2524c68d40b980aa00ac2ed85d90c7a31fc26a825a80ab002c335877f0056172402a8d7f11850156335877f0056062c461400b801601260c585770ba24d5401580550bb2176c31e8c7f04a9002e37485db0bba1744024812b001632fc6928c76809317441f080cd09aa17442d2857d08ae02e406d804909aa19ac3bf8129005601541ed834d1ad2359c64c8d6b19ce2ccc691811b09da1e1c28b40db8dd6362c55780d7229a0c1a05cc6eb07360e6405c80d7283e453415340b98ce619940fe80b8819b03342e880d30cd61dfc094946b00561bac8a683070172347408240cd8ba2034c236914d017300ac2ec85db0c7a31fc988404b80aa0f6c6f240398a3a02e2015c02b01b6064a015c04b298a01541ed816727fa012c06d872900561ba433986650bb6177408e80b91166148429184b70bd60124283840d1a4a529c066886d1a6e09c4157823703e64574a6c80390426048c63a92270d0e206208ec04b01b619ac22f811d129e301c0dc411d8096036c335877f023a04a20b3ccdf009619ac3bf812901b6059c25b894f0172117c6034167809619ac3bf812908661d0406d86e90dd61b7c08e80b91166148c1838d4700f6525c672411d88be4fd46038cb71a3217ac0b3404b8dbe1d1ca6086df0e8e012c08e806b2a7e497a08ec0db2261012e06d80550ce21ba408e8545059a08142f588010a02062c0258cd71b36345c67984db0b5a13b4604411d823a12dc06d805507b619ac33885d90cca063423e857f0af206640c584570efe0e549c080bb0786332a08ec0db0dd2176c2ee85eb0a020474a84925e823b1ba42f58501031a01541ed866b0ce216ec24c8cc327ea2f9420e8cb702d632aa06dc0db298a0ab206dc0db00aa0f6c33886e90cca0ac42a28481059a0e7428e85d308be127c1fd8d9b197e047465a439d8b960ac606d866b055a14742e4877f08be04a44a782b10ae6311a158c0db055a17244a7866b0efe04a428e845f00aa0f6c338866508fa12dc29286df0afa09bc22b839d0e8a06c463f87c307320e6c3bd82b1068e0f24561439d8a4a149c3a083c10b9219cc37585d90cca176c6388641253226744dc839c855b174436f87470e8631c48a641fd85ea09a206dcd03298a036c2e786710dd2036c2a28d030a3a01541ed866501a6174c6f28d8729be127c00b8cb51b364d7408ec17519e5036e2ed85dd1a06147444485250a4e19ac33886e90dd6199436f85c90efe117c09485eb023a4b6493d814524624fd421d8d4703fa31fc70c8c71133a0d0406d8379166e2d1c0ea8b3a83fb164c68c8cb702cf059c67c411d8bb61774681851d111217ac60680490cd61dfc094845f0b92015401583db0bb21b7c3f48a6d21c201a411b8e1924de06c43a293fd1a32354466d81fd023a0ab221dc41d11fa32da102cc111a2900e601c803719c107f621d820503fa3134a588d2e9a071b7c3a38abf0ba133963398c7121e5337e36f94c529821d1a124c37f049132ee07389609963005402c80f8994b38d40ac8da2991f017402d928c8247048c681811919bd048e08b812319c90b965a282e515e529964f48b77160a329459a4a5f9a6240fa400c05507b6379487046399b0609946c28801039d12de25b8c8f1a0a056465d4335866a0cba166c6391961087610e86c91c3d0a2e0a88f2b02da05cc532828a82a30b340a88a5e9b773f0418a8fae8e671cc439a90628e631ccc398905c93271cc439a90688dbb264c36e8ed902b6378a6dcc5db0eb211349e54d9181c22582019c0330051354e6678b97096b364439a8d5283d312d40f44b099612426436390349b4314146848501008627f41234d998f1a2a2a6cbcf2d029a3f8228bc42323e2145a2dfcfb90b7e3eda02fd12700bd07ae25a81ea9b2b2ebc5ad4d938aee1a54a7f4d919e221cc478b4d8f8efe092a6c6c5ab08c536261ca8f2e9aff4ab48704d7386d60e526b7c51d270d3596383886301721d1a154d11d27b24fb2125c2a90495347e8f188c286772e74546833b15b5230e8a884a7118506a668f81a916f9358e78e8e0f029a3f3a67dd45d19f51e9e1bf87a69ac305347174d5b8a3a49426a9c7331e85350680a903f047e386a1e8c3d10a01069e0d395669a7f184490f4d339e8a0564718415182aa05446d04d319bf605547da486b88b621aa4cfc7150e422b623f5c7eb1b72267a18bcec31dea0c5c785499f933e3efa06dc75b01b645ca690c11f1a41036ea4b80da9a5b388c0a68f329a430464762481d8ce2207266eccdd1509344e6998b969a1f008c49b9412927b1414021893c88bb11dc9fb845d2485342637085009a033d1c86d84db219133ee1128cfb04d133fe34b869521c112c667f84b0909b21340ab81511d8921364268f8699ff121c2458ea899f74df44168296997b32f47a74cef9fae37aa675c48b090e39ea660c633198133a601b80351c9933761bd8af8883f108c20f908a999b354c7a6499f933e3b4265ecec5029a373a25ac1a109691ce60c58cbc8947128c39c427784ee2d12083c0ff01fa4f6408345178846145a103c0bd040d32f611486971b06361433b4c51a13a13bc7c449b180d226c23dbc05718a1) (q (ReplayFast.packedGroup 6 0x1d742d285470afa11540c6877323c606745b1810303f63d5c7cd8f970192106425d41fb8b2a167c5f8418d831a2dc40fd89f50b4208720a7c0870ba20d74004875b0a3a1424994845f0f0604945b18ad702063b347ab814f06d63e2222fc75d173608344fa84bf15ae0d7400485470206255c67b86490b6e2a241a5c5410f69087625f88f512ae217c32b92b883f722ec607418d989622ec62d418b8b36168461b40878ba2021c97985270a4a14743ae932909f20634065821d031607ec49d926b08bd063627c851d25e64ca42a383c30f120d2c0c644f98eba147497993290a8e0f0c0f3841d15ce531445a8145059a15c4567869323be1bec57293328697531445a8145059a15c42cf866b0d6a515c040878102822b0c39d81d6810f568c2e8851d2652149c292875d0c76021c065821d03f624ec22f81450a86542c068929b111213e210ed215069507ee06583c30a3a4ca43ae94c5116a05140448571043a07ec67d8bc101021cec0eb8140843b0e6c22f8d7510da1b2c6b140878ba2147431d83c32652149c292875d0a8e2b9c3c4818d010e24eca6288b5028a542c03b82cd0ae2222424d859f0cd5021e2e883c30a3a18ec427818d0b3e2984a62875d0a8e15f4a8588890cd616ec24d94a7043a1cec043466b97c61bf43354ae787360d348438fcb02d63df231dc3c326521d742a381e7083a531445a81450a86542c166857111122b7c56784990936477c31d88cb13420e6c1cc934915ca1bec3b14ae58d121a0c5e34adf83622ffc2cf8c4a8df71bf437d8c20959f2b5c82c8008955f014c460916a8247048c1984aa5a76a1baa0d1c2cf00a60d1c0d188c1066124f61db93c291fb166c2ca8b6884c74ed413148f7927a23da28cc51911fa30f2530c571028923f628c88fd187d28ce06f942d060d24864908f270045283e85a90a709b63cb24fed16d16010d568d486c706a91a4e38486330d26471213ec0a70ffa21243f386cb04f926e62ca859917b924de1da8a268d1b24dc3da467f8cfe1a344f14881900e22024d2d3c7043e43ba4cdd19d22724c024c9c2c301e6308a4c2c391130525de1c7913912ed260e89c869704525024486897d80d208445d54977a24e239a4a9c59b204513ae51984eb18a1253e0818ada927b16842d18b38925f039c49742ed80a61d1c176883291ef2da42cf8b488b2726842c988ea91d3565c59a47e19a5a3fa20c6cc1318962b9c58b818d23b61f821aac5d704460d52005c00b2445236e0058a0e85df002c17746cf80161b3a469c00b29cd1de6005877889fb002c27e446b801611aa141c00b050501f6005807c84c7002c13148c1801653a2459c00b1b6922a600595609147002c6a1477780161dda031c00b00c5223e0058c8c90fb002c53042fb80160bea423c00b11ed011600580449007002c40146e780161b9a17cc00b05f104960058124906f002c42348338016228a37bc00b0ded206600591b081c7002c071480180165742028c00b00a11f0e00588c08d87002c36147bd8016506a3dcc00b22f11ed600587b483af002c0eb47b7801653723cdc00b23d91e0600591708e67002c8fb4731801623a2385c00b27f511be005846e8ddf002c9de46eb80164e7233bc00b0ced1ba600586ee8dbf1e241028687951219ce1c481d48c2f185c3d188c9115119c61d78adc8cd72b945d28b110d120e0caba4655917a4ea41dc82cf0d6644e489093890ca919965a28793168512ee3cd88370975195690f874a8ca7042449e416582ca55ea31fc0a71c7518de2ca86168c4f002c3ad95b68c4319f496a8a8e8c2f553c2fc8c128bd7234c89245dd874a24fa2edc3f71fd9164e0bb8cbc873b0e744d0456f81fa03fc00f859288db11b42b745d998b61654625410d81ce50ac08645bb889a547a2c9c06f07d5033636d80cc89e72194279456f989e165462f45219326266c85b45178e621ccc84f44d5908220ca0a3c3ad028d12de31f94ce88fb0a54198446d8b3630e21cec39d11d5117e1cd834d192d115e5ab80f3151510466b184111a7107eea6f87e9052e01a40fd443b889a552220ec38315fd087610e8dc2859b002c16642e38b4200245528c49181e2ed41d682e288231b246db43c99786276a1e0c00b0f790e760b88179194a397a166c5a722e20ab2142c2851dbd0196226813f05aa0192158c5a107662b3a043c00b0eb2075ca858141010e0204123c3cd048d0abe00594e707850ab66cb8e1c84f7002c2a08ade84b71b8c3a3425587662872123cdb90c6d09065ad820d96b208163c48b5483e72cd40efcb330f122cba0dcd0e3082106666b78d64831b15b44bb404b8a42012a0c5c6b703bd059e132827a82530b244a94123850e367a08ecd09048102362b7808c820b15dc4be40db8caa194a066c7230e1502e6370824680ab134c46d404d8a9e1e02025cd0913f901261d68c788057153c447400b8056002c025402b80161ee4005802b0ce21ba4026402b801619ac3bf87b9025200ac2ed85d90c7a002c06d8d9c801700ac374800b00ba02e402485c91166189a024c04901721edc00540498092002c015866b0efe26d402a40b9801602e40158c8f0086010401f86e90bb2176c4598cf11986262c4c08983130a188443e8c668173002c37488b300b20174015852f0ba10156631802b191e010c01f85d90bb6) (ReplayFast.packedGroup 6 0xce20d8c0f9246209bc2b8914900ba016429785ef12aa010c4d9898712f606c44b889ab135e0fdc2b690ce84df48c4021803d098a1284273802913561dfc35d80290cc903e61718043007a48c413784a101f109be00a8013007e00f40a0835d2462010c07c861b09ce00a44c389710012185c48f40f980b2005407c8531002a004c01f803d02820d74918826f00ae02742b185bd0ae626d40044531a46209bc02c805d09ce14c2137c05900ae063c13789630026015c04e8059002a48c42738b250052259c2d086e484df095c171923109ce004c02b809d00b20174137852a8ccb261c47f866512e109be01f803d2462139c00a801302820d746588dad0b7a09bc004820d094a25ca37dc26f12e6167c4c846f3824a0c1a193c043007e3fb47ab8ff9064e4812372c0f90b7b00540098141007a00fc2de84b711d605341b594468db73fe46b08f408da705ac730466ba34651022d8c1190b6119960538043007a256a30dc3b9059e48ca305c6912ac91226244904c864b0c943cd92c48c031c944d344b189961d643c7443181da39b40a0420f8962182a097ca53166901ce03984312ab604bc9c987c70d6a083c9c94431a7261ad421887c7041f1d043bf820e886313ec37086b525de490424c935f0cce1dfc9448e20841f1264333819914e501ce4ba9393086646cc10786b50c36147494a851f272201cc24c849b0862199c055894d10d21b8430044899d021224828465f8f32118a31fc0530f8a1ba2083c65f073215c42a389c70cca4a4c3c191e3020e4ac41d0866b14f22c4c5878a2501e618fa335d1e325264bcc54682c30cd630a45d88be10da630b2335c0f313263c8c0b78e3a8ccb2d9ca3b866b25e6197c1cc8571138e478c3c192930742199436d8a79161e2c4c58586df81e6129478e46db951a151c161836110421b6c61485d10306264a36dc2c30ea61a4c5f08bb10da732bc52a46938e0a5452332cb1b157631f43328c2c8cd74bcc4e380290f064a4c58d8abb18fa30b41d0866594d2175c54f465f938e470c8f192f32b3a104c5b3865f00522e6232fc5cd197e0e64275463b8d5e4da231bc13706a118d63db8746885710ac40a87428c431e5459a44279a7a3564213461782060e1a30ad31f0ed10c8619085008c27020464b42ed80720bb206dc70509821c8416080da82c71c1c3c1887d06e6058a308c05508d517ae2ac8a1e8bbb198c43145d98a82050a2e0c0e7262516c60fc83150dc910b62168d3f0c22306224ac2651b06361424a45ad828a542c0c694e48a9315247459075091241c22a4c5491d0e121c74445498916355a1c3c3871cad13e62e09078899316c42d69072846b0ae42d5404d809a08d436986db0f461f2432f8657104d12ee1d0854888bf15a49a84419a62e23aa171c05900ae063a03cc0791e72136c19e42cb87660e9458242aba25e06843094281a3c62f7a12fc79b23a508ae2cc84412381089e01485d0841b147401441f7a49623020c0c391220a26120b1c6ed0dc61d5c3bf87832b46198c3db819881b7036c2f54117a24e4e844f041118c2a010c0b140e9822203a451940c78b32110435880a7274e088c1d489030bd2208c4129147018e1ff442487dd09920a0448787e7030207dc20c81170dc9057e580878d160900660e88019013d055e0af81572995081651d8c1d14d61e2451e41c58456089a0c5c069259d01c6038818b010e17440148b970de61e0c1d088b9117a478c0e285710cca27f45978979146d071645c814483470dac9e1418da8ae126c35a8888829f126c31a929480e317440c58087005201c428493290a8e2b5c0a78b9725e62d8c5aa82ab020617748df800903de49a47b4418b810e1d74461414f972e300445d92da824723f45bb85a116b903260c585d8810f021c2e880c90246053c28e85270eb604940c6854703461e242a3875b024a06340d188b90c4222fc4388b690c6e2dda0d1c8b90346316c62585950c2d068e36f8710831b1d6c1a381a2829f0514091c0c9010e1744293851d0ae2048c0a7873f0a821baa0a7c14f0a8e14243ac8125034622e40c6414f8a8e14243ac812503461e2445c814f097630ba0a7c2050eba27d40ef84bf029e2a220d1c2cf00a628d40d189ad118220a40e24123810e17443ac812501921474284875d041a0d1c1cc82e30ae2048c165420d8a4e1d6409285710a3a14243ae820d04be0e6416582e3a3c600a453b8bbd2562325a165c5470319097e02982c7146a2abc46d88c1133a0f1416592f31b9908363ac8773078a2abc091c7890eba048c10640c9810e1744293851d019205141db83fd27560b8c13140c9810e174445e85270a4a147428485470eb215c4092845f04be03241a3818c819322f43ae80c9031b2d6c5b48b35031a2a3a25dcc4b17aa063455e445f876e015437593ab05c71cfc9e1425f8eb204943ae82e3068e097a171c7590eba032412fc20d0f12048e3ae839914ee1d7417193991e45032602982c7146a2abc46d88c104be048a043c0870ba2147406480290a12117c2a3878916d222ec5bb445f8f122b72043c5710ba214740648029010e1e245ad878900522da425f85090a8e2cd41a5814f151d0b363778e6e83f70b347a88ec702de053472794df1ba1063625f814f8dfa56e478f40c98ba2053c28e932915ae149428e85090e52)))) (q (q (ReplayFast.packedGroup 6 0x11041c4802c89bf1d6c5478b5b0982178412181210baa1d4436184df09ca321c50a8aef0582189c64189a923fe500a313c75b0d86285426085d50ea2189c30e932b110650d49af8c4e8c4f0b043ad86c3142a13043a89393189e1c9c5d344e58ea217845ad824309822a3c26f812109ca154c9a288c5118e485c313819f0c3a2b742fe95848c4f26a49a18aec89cb154c22186790eb61b0c26085e104861d444e692d5118a17f49a18a0526be284226fc627024111861ae823b8a6a0512090cb5b166a0f7c09095a710ea216426085550fe906de2ca9440833f48a49a2412195262a8409091fb2abe220a090ca931542048443b906a8243178455082430d0a15441ef843d122e246490b884126e211849dd8201018a10940db819f0fc61eac090955f10ad06de55086c115790486260855107be139409084de833f067c11d81b68c672d2459d93851679186e6508b348c331f2ca1c45ff802a2d522ced1391aed11961599352802b09141c88015224e2d4200ac24507221a5c3b785e108ca09142ce943b072255cc566835304521d5489c89850aee45145a781930f0255a400a459d848a06042ce45bf8452502489c897d039d167607b824488cb56a4122c977048a2d44386868f08ca18645a792d9133511968938465043646fc26382b50b3a2d3c01981890b7d11965ad8baf048a2d44347870708ca13bc5a785ef133513be3c88b5a88cb0e3c8938b51048b09145ad861b169e2d344bb91bf08c9131e10d820d0ba1119633d85e10baa1d444ec8a2b0d4a087c263928314fe1194271888306f2226c88284ee898f17bc8f1845d0c662c8c26389b90bfd16762ce89d88c3709145a6861b16b518ce3f9867b0baa46fc51586a5043e0a944b28b230d2a26dca1c837924ae29fa30dc9d90cf617543a891bf14561a9410f91e3166e12a4220879d0fcd18663cc8b56848b1e4412244438886211a232c9d9265629fa122cb4f175e19ec5a685ef164610f44bb824513b229fc04985590b3609fc43b921710824cac3648464848b2c8c4ec8a7f01260e140da82450b361fdc13f42c587be154421e889f058a21dc36495628c2f2e5c30b861915562a444e28ab5098210f465992ec8c3303cc30c89e118aa166c1c28f228c3303cc7728a0712a627c230bc9fb153a308483e8385036a404a06dc59b01b516f669990a08b2f31545dd8a070bbe2aaa25cd3d9184e174223dc68911f507ee08784b88323156c2fc4151827e06420a7cc1f02a205e491c4097809201f42f78add0f222b4a03ec0490c86012403e86a1149a092ca9092d9151644144cf8ad916021b841bc82c128fa351464f92850fdd01f639b824a8093012495680968093576404b85772b5217bc22a807d00921e346cc8c9f16e6165c61388a116ad02661d68b00812f115403e95a901ee025c125407dabb2012403e81450d2e1d541c8822907fa1afc3dc9139275a014c386914508de1dba03ed5d900fa03dc0a2407d80fa1cdc582407d80fa56a4547407d8092026403e88af05b20dec125814f06ba0f148a4947716b603cc6648b9f147a2da438c8a9a829f0d740d9409986f617bc5c188431692062403e93dd115e28f203ec35d02890126024807d0d2e092c07b85d30aea051204bc7070f224a1c57c8a85169e2d4c5b5407d88861d5434b8d930132025c882807d0d6a0f3c47887b3236a053a024d5a900920e444c1804907221a5c23d80f7a876092a024c0490d2e03dc0fd87072932453430b85bd078a06cc79587651341185ea4c87e883f71d540fd861183ae25820fdc04901ee1a5c0fd85bd844a1ef40a245a9826e45349a980cf1a4e517a0fdc697078a06cc0fd8193229a52642e985638ae605120fdc7551e5605142a082ad008a07ec401817502d602047304049a2862cd4350878d009250ec59840498d2e2bc4598819900922c921b2c22306f60b0c1b2453195662a2a27cd3730a7613be21e8b2289cf166c5b84015802a3f147e185a91f91065e98e819720ed117628e8bb6881304fc268819080e710240394431aaaa4a92214c42908b9004e00984308993004c31f44c5802618420e2c01303891286009892087cf004c3464071802601c2043c013010d093e009824e872f004c687410b8026042a1c3c01312750cf600992dc8673004c3bb40b9802602e2072c01301c904a60098128864f004c41b42e380260f9a137c013128d095e009894280ab004c02a41b180261f0a0c8c0130f7503e60098ba880bb004c49c405b802624ca02cc0131261015e00989288087004c4924041802622c201fc0131235008e0098022807b00f46ae8dba807b33347a84015899213e483a401384ae010c01f80410a0a016402b80130322005401e85ab130100f62cf858b12d9005602b801300b20644021803f008214141938189130200f44b6401380b2015c00a801301f2027402d82e30dc900f6020805900ae010c01e803f067a0e1c2778eab072e063c7f6405b80ba015c021803f0082141402d86fb036213149c2826f130e263c3c9898b0ba24534900426f8b3e24aa0d8c1b10b2a167c4b541b192d216644bf40f9802600540a185710082016402b818f0b99010602b8043002603e491881b1029e01020d8c05900ba139c295404181f248c4223805900ae010c020801300ba49ec2b891490a5e06c430c863310aa) (ReplayFast.packedGroup 6 0x13423181e704b31d541e183c5058e0d1c51a9381024a4b34385899d2a4a1902026c0530ed2198c6c780bb0742014cae3838f2af2020c969875503ce0f0c02682c7068e4e0409289ad03ee17ea0f3c0530de90136176804d0f222992026cb7115fe01345cd40bb80a61da4331808325a61d5405d83d10f0a092a065c2b9067d02ee02987690cc61e1412595c7019600e405d957903ce09645978b63173615942c490b883cf571c1c781e704b3092cae380bb071e55e404183a30f220a8c56e89e9160a1e9c59a40bbab8e0e3cabc80830175032e12595c7071e55e404180cb0177064c05d90e104b1032e19f85a50806020c969875507ce020c02987692642203c8de84030cd2198cae3838f0496109464580ca884b00e4065c24f019e0a7406585b5215a16e4859440380a618521f3c3d104950f66092938087471c1c3b48697098643841d18791166a27a42568565012638a21d1c7070ed21a5c26190e10eda0e3c33183a31926064c0a080bb10a50e8e87083a31936064c52f431d863a1b3ca6d43d58eaa1d5c53943d1a70204944154273a04240d41398e90879313441ec43ab8dc61d12121c13704850cd6394865e86370f245b14107a70a041a179c30f05e5017ead4805e8557307c0ae4129871a04a2026c5830099082610482aa862f1d6c39c42d385a60074073833486271c8c449431184ca1efa178c74d0c950b6e3da88a2851322d4401408d8712023212cc0011e55090e09c8cc48433449cad48a6e83ff0c5c0ff8ef7062a3b1a0ffc31306223afa02ec6e10dda01740fcc5412769030e04780c302b2061e70e8dab02ea37420c2c909186505560bb81791c99046e01c8746823314746d040df819e526a05fc2111ebe08dc1058f67042e3de412c8f8705b608647d1806d03363b2c08f8f99084a1dc405f94a71ca901a641791b5113a3054a2994c880c7018c034914c807f00fcaa840d182b6030e7968ec702ea38f2047d0871efa05d47474001916a037c0c98001004b0094047816b02de37443c08e4e811f169c3c08e1c804b3f847a88ddf02ea1e0473040018326037c0708729116a00940688037011e53140618fe100023f740ba811b09da398404081430282150408c8251018a3f6a08cc1191f8252fc17886e8823307fc10181f9046635c46568fae818700940c3818502a605ac84385a7216a514483381190186080c0fc9041204e0a2403b4119884642c2061c037048646ba047c0df03260344047815502d642e2047c1930756514406f80d1006e00940708729116a3f840008fc1298a05d408c81ff1fba3984276808104a2050c05b80c3011e4b3c94c8d710d7a113487e88b3139507fe0ff831b1f4d0eae045862f08e503467a881551f1e53140a98f7d011603847c8816f1c9e02040a181410a8603449679299108e1af43b3878507a20dfe5af85a11705034603380d101fe3db417f838d0a96277a1a6ce7902ea410218dc20303f23ed438d8fae8487040c128404b94ba41fa008c4630022478c025401182c6004209dc8d3077d012e00884cb048609c43ab877f2b3a1e0c979866f0afe04eca858089009624bc65d819311a6014c38482a919c645144ae82b51b6d012e283804b081904ee00892f30f06090c13892b109960ee41b98193125e21f425885010e762ecc09d401180221e0c98b8b1880232e048f18b7d0cfa090c5a7883f15f215ec5b58b3d11f600441c48403094644e4542869926960f9a121d293146102862ac867f087a02841bf89bd04860d6489b83ab0dae1b3436886d926d9090e050837f13c626f41ae844f00a60d341bc867f0486045a050c0a10bd60c6c35286a10d4628f48f18a28863702842f58a370d5e1ac44a883588143156421e89e70cfe278c05089bc8487088c352843d0ab21d4c1ae85d522460f543118823089e12f444c87311391033618d81030b3e0fdc066419f80ae17420b2c4d3004503de35c8818810b44e40e7404982422d6c547802d010a2e6c07b867b009213042578ba101e60e2496a888711920f6c47d87d302c22d240c18087087d03de53980858092048429a85ef010a0de458c4085824201242f78a8f033e2d6a016c049005a29cc0908695151e2d6c1218862805b012409085ef005a2a3c5ad80f309e20ad41ac839f000654d2024c8c3005a2a3c09085e1178a2e6c3218b9f009218a438089e8805b2a3c5ad81210bc200b404280f702ca190c31e83fd28ee0de43f88661033d05960168085151e2d6c09085ef02ca0ff4121c379033f2e0c015c0f300550596090802d010a17bc07b8695088614d45478b5b098217841218751169211042aa8bf515ba2e54a19853681ef04840168695010a110c11787550d6e19dc22481650c8603dc5a441658d6e08bc4c640f782420214117802d0d2a1d5435b8677151e2d6c2f7816501ee2e6a0b2c5ef170503de351843728da12a42c08877242e212424783f525ca187499580f713d102162308b04805b2a3c2308b5b0982048426f8b1d163e19ec2a980850d3234ac07992d5110e00b446483db08821f4c0b28b10810b2c7c2a9867b09821d444e9870f268a067c01688c50c3a187c2208afd162202149c98ac70bfa2c5a26fca8f16b6178412184df17421a0c2a984c109ca03cc96a8389005623144648bf910b21f4c27081610a12189e0c185d089cb)) (q (ReplayFast.packedGroup 6 0x2e5c49a8a8a806f342c5118b96806300dc12e82291ca60c5c0dd813d0062062c9ae851d0afd062e01b81bb00624f34a62854104ba1d6c1ae8db711d600243658e6f1b5a1bbc1b9818a806309944048d831b0a0c5c1148e53047e097401b81bb06ba15148e186ed0a9a07a43738409099614940d081bf00ae0574067824103e600c422c856b092e381400441bb806e08fc1148e53062e20240dd82010382172406f41c18402173c1148e53062e15f20ddc317047e097401b8a730a3a048a0d6c5c9010d037e0f9957108b100de6c28d83042a00dc114880904ca2b541bb914d019e12749d78193110a53ac1d0825d047e06b472983170eb6172c06f916f29020214a2f8d4d004255642a083ed00621b3c0ef820504822c841e884eb198e18ec2d088d51446485c9b88bfa81bf172c6c1826529d62b5402981c1068e0f1ca2f945528a608240dd81f90d9d00de12e80df006e085611f83170ba216ac5fb8b8281bf099411992ff260618e410a9546810b011c042403784020e840c1825d047e08a4135867904ca06b472983171b0a360c404875b06ba1d2c12d924f0b96187410a93af0c821ed437485390afa1bc409f83df093a4bbc051944501be0ff41f3803702fa1f6c90b85e707e21e245c64037806e100c20ac789151d00de1f88389053209043c48b35006e02345c644039552168456043f195b62e845b386a108690f9e0048b99170e473c44187d702f90f7e132916f184e360cad5945f03be0f7454c8bfb17fa2e8c5ef896f01190f765a387891691077e12081df040a029c2d18a8f198e47aa0efcac5040a331c05381df1d5e36c422d8ea487a32a545f3808d17d50f2e5cd800909cd0e8e6d38e3902b23a121a0c00901910c0e8308f7702ea3a1216fca8b0f1a30c212ec23f062e230a129ce8d0e6a3ad211fcd830efd055e1298157192d081ea678cfd1c6605ac25b42019b061dfc18b8a7283d304f409f875b0afe470c2a280230dc20704071819302b904a616f823f1389047e181830b058e0f9207dc8eb0b6616bc6d789ec81ab2a940a240bf9a1a35f46c083ec817b081c0f480bd1f0e33d41008dd501f6035412e881d0506035405f82ba817b3e1c1008dd5017a3d5408f884d027a04fc09480fc817b0f841ab80bd1d95081e7c38cf50f023754100c15902a63b2c1f08f5483d304fc09e82332386008a0c5d2ff046612540c58638823f04fc7c3811f07c253dc76581591ba9047e7aa8f87109a054c6ea8f09068102f67b88e55017a08040138f87046e034c55f8f79023e0b7410180470746489c3d8820704e20c3c0f48f66874710540728f9f08463e62097c12f16650d8e0268a7a824304845e54349a10a3e1c0b98e94840300dc6a4411589b23e1474990112122427c84a8115040220d219fc74f0e420d8c8924333a66e172a176c017003a194a14ccf830d963daa082c57725a60412124c0710b9d079e2aa8bb882cf01cc59195d90bfe0512039c45503ce0ca40b380730d2e174c2e784630aca0a647fd41e780e61a5c0b3876f07221154969950b07e2079c124425981e62a1a124c1930795079e0f3816708aa01cc34b92d30ede0e44a8583f10795079e03986970ed21b843b78391028a022402393af297a172c2a280431af9059e03986970ba6057c0c4846282bf060c2e7407388aa00640c18073014301348708c2480e7115487080730032060c05082ab02e248e20a3d129169d028600c8189009a1d5405084630e0e038a050c183009a4f642e64073809a0e5200cc0190ad6159403980a1169e173400c845500e60284969957121c227aa050c04d25a6011c0e9819308aa4f4404985590ad62d349c28a7f16a22d6c0da85df1ae6310c6f94073803215ac4ec401980e60064050808b0126051c1b7836b08aa4b4c02693af07e6011c0e9819313c21d540af870702ce187437484bd0b9614241a489d882cf224480d8cbf0bc605dc1ee415f809a4d54049845525a64ebc1f9804713c23f4432389d907be41b48238bf32191051e22a92d3009a4ebc1f9804703a6064c4f08e2d1fa24d5432381671e5e17fc1ef906d202e266484640a180e601340a28d890325020e3c889e880e70064049804d28ee325476e401988aa006403990e11bcd01ce9e893551c021b2c714401988aa01349698019009a4b4c54489e3036a2e1a00cc01927a2011c0e98df48033379c00c8fa8809b02ec02680530ed2199cae38379071e55e404192d3165e2e1c4f18aff00e62dc43e5920d17362d8c8818c6d16aa208c32b84d480e72bfc4f18559049217ac050929317361a9c3568b8f1686051c03985ca828f2bfc0a38b628177571c1c780bb028903063b98af1164e2c8cabf86211a8a166c36a80c08177014c3b486672b8e0e3cabc80830f96483405d89d515e22c941998b348177571c1c780530ed255e496991c307e21f2c04180bb13c2273c4ec89e907be15ac1d6878d214a09644f240bbab8e0e3c02987690cce4834abc92d323860fc43e5837901061d5405d825907a2057c5ad8b8d15ba15ac1ef82cb2149057e350815f0ad60bb463681e715f50bb65b081e7a42a552a0afc1e715e902ee05d856b1b2902ee0af80bb16b62e345cf8b6913e6143205dc6a103ce02ec6368b6083cf31b45a540bb8d42024c3d0878d13fe02646448b64809b02ecae3838f25a6) (q (ReplayFast.packedGroup 6 0x37dc1b780df81be063447b40dfa76a03243778a3e80c708a40c993cd0b4a4ebc43c8c611bee080c02d84551a7611dc21087b907de501463485e1147e437c31890d480b70fac031403b832614749e685ef1c5a268c2e980732876198c33483cd164a2c841b5829d0b3e23e443c40158326003c00a87550e0e35bc3a3888f279a38b40d189a2802b03fc0c780cf275e011c07c800f26a622d400a803b279a15f412d874b249e14e42a1878f120e037c08680e70c1a08c41968ce300b6050414d83c480b7016c018869a81bf1d2c12d87af065e549411881e5078a0f240a8403b8326003c9a9818f275e011c07c8015019e02e428e8df7066600ec0c681f311ee116201dc0d50e121cec51f80c901bd00560678193275e045c00a803b2485045e45a87090d22075c55c956522720cf200ac0cf022e064c06793af002a080401d91d524ba241c0a2883d24f5045e0c98047275e045c22385711b020e7c1b481d303f20e8c71d8da91cee04a47354117840244e40a281cf06ba10841cf836903f20f2c74b403b8fca077c7eb4015840a005405383dc80331bb41904015a6c60812007c04706b6005400c80eb275e03e49a9803b001d03ae01c873f04c500ee8ce819300760dbc1b888b5275e172c1f583ef0aee11c4384878f073e09a442d8742801f006489c80150326011c1ad803b06d60dc46139353031e06ec06793af01f2060c07593cd001e15dc6778fd7073e0ce434c842105a633040e7402d87ba2d0a007c54706d61e0c89c837106f222d42be8707130a11ac2ff8d770ece1d0c25e80590cee241c35a86b70c1e003c01681170fa221c4835880b148d045e0b080f3143100b64df8a41143644a452c400f805a045c5f7800f01e61cbc54b4117876a166c507402d86b2003c0798ab7005a2ab2075c5cb00721cfc06a4075a17205d474e4019808e0d6c0c9801500760dac3c181bb06de0dc41ae8c2726a6063c06793af01f200641cf807503621cfc384873d039e09a4210945d07e603aa03ac01526a6011c1ad81bb275e03e40c780cf0326309c01d836f06d600643c1835d116a008403a93cd0ae215041f586cf261a03ae120820501d6333c0798a8f0f122a3208aca2319aa3a0c0fa40eb801202fc50740758326309c01d8019275e01d205fc3b5173501d6010839f00760dac3c1836f06ba172c01c80750e7e448451f81a70342002434c80bf00c711640f940198326060c383943b0bde15cc26288010ba600641e688f9164a2c842cf8878807705140758398802b06ec9a9804706b64ebc07c818f019e00ec00a81450112309c45a8193030603ac08a806303860c7403a85410b9504566c185a90efe0f12031c3a1066e194403188bd13c6090457f909b284e20844408aba81d715cc4d14063889e0e841e2810700c627144e889fb0ada264a031c23d0012229c8ef88cb11b22d5200ac1bb26a6011c1ad93af01f2063c067803b0646018c1d088b50326060c1ae83fd0772045418e873d097a00c400a80eb022e449c10283cb0ed5045e0e989e3079608f2075c3690382218c89385ef1c5a198c33381d30a8e15cc24e8597267e14f443d87df0b3608f40be89c1014e27da00ac1bd10c6449c2f78e2d0cc6199c33c848303a6151c2b9849d07ea0054075835911f22fbc2cd82c5047a045a075c0eb160e31bc2529185144d08560ba81f99cee1b2c74841bd86d20a6410282730d9606f208acc27038604520f4cdf902b63bea08ac0cf00760dd41dc83fd06ba0c8c0318c27032602dc02393af03d207e47298369040a045428e873f0ed6002406a4115840a090440288b50b4a1d0c17e870905de08542b8844707fe2f5c2b6811524ce3bea10ad19d07de3f5c921876b1a1214620fcc3b907fa0d74067819303d207e4018836883f3090410281f30ad62f5c2be80090ed507a62358e2d232207e201dcc2703264ebc0f4803b0466457c1fe94210ca219a433784750f0a08041f981c310c60da418893d7076a28da100cd070a06077e2b8919d07dd00ee9d78193184e07a402380892a161e0c0ef87070e12271c0e783ef03860994188803b274633bc9eb41df83261e0c61381e9116a011c0eb81df0282113c0c993af0e8622449e68cbf1c5a105c12081f30ad60d220f4c0750b961cf445a878303d205142a086cf008a030c18f8297036507a645a81d728421bac2a081dc83bf09948af8915011256ca0e1cccf12b2056458441c1957a0e141c48a1300be321a0ddc04706a106760a283fb010237f2069c13712bd02e62e58192810b00c40e093af03be034ca4d875b04520ca40c9818f027207a435980f7249a0674ab98737157e0f84476804706e653641ae808524f615c40dd80b909a2070c32283ef040208265cb80091a1508065c28dd31cba08e4680876106750216069818f02720f84476875b0f0201ec0a1808501de075c3c785f1006e07ac1008549031612d40798a7c840326e45a641eb84ee166456841df845200c419481c10326034c0c781390e6e2afc1f0804729360dcc0ef833107fa23b4a6c916f03d6265446141df8eb608a401883290326034c0c7813903d2536441681de83d311bc2e541df80620ca40e081930e6e0f1c069818f02724ebc1b9875b0f02452c46180b90f1e090a0e0c031260601ec19486ed05ae06fe0a1927b032506ee204927a8317) (ReplayFast.packedGroup 6 0x1a7c0488107237e092c08286430c3606ae56c912511a2468c13f4107947214d456c8091075e478c12583c70302344c15a90408123230c0488793095602443c981f5035207f400d81ab020e13045ab410781221e4c46181a903fa4a4c51c81f515b21dfc3598b9103b2041c00d81ab0b3211040538783090a1d34958836b0a7e39d474b81f110ea1d7c9a18a8a83fb02443c98b65118600a424281f515b2041c0d481030b3e46fc2e88a39279e029c6aa41f5820e22e44614107812219f43c988c31602041c45e8a39107e2d5a083c0910f262c0456c810716ca0e940488793127e2d5a083c0910f262b6433e874d0352230c3bf91e30f064a4c00d869d0d662d141d08a3903562e44220822306a902460d488c303ea041c0d588c323c62e745a392931476029c3bf86b3172618943c183a103fa024445c8adb0c121fec44a86cb10961f9a0fec1fd104621dc11541f59186478c46192f303e907f6111827c83eb2d9c5ce8b47172635e42cf95171ba613cc44a4107825e0be445c8106801b1aec9b5800c835730045ba410b9a02042c86284dd1e85042e26c810a825f04bcaac85c1102504be0f484cb0eb204bc0fa9285089a478c1e183c70f9e0dd409e813f0d7a10ec2dd884709420a540d581fd0ba2002c2fa871283fb07f409741f5825e07d40fec1fd260a3cbc46141fda7da1724ace41f580362b5c09784cb0b9e15cc46195a307761ed4958835305e6206a021c0430a0104be09781f50b924fb20fac12f0996571428081f5009a230a0fac51f006d04be09785ce830b05340b681691bae537c72b412f8f0615cc461401b83d24fb48a4801b03d2556428f85c92b3a0614097804d006d06160398d228217135c79a401b8ba2531428d81e92ab245242e785730a86006ca6f8a6d21c201ec04e8207022a09d408592f305be03cc0c2410b821610bc418410baae2042c31e401b8b9e15cc0f495591a3e173c2b985d1298a146c0f495592292132c3ac8d2325261e0c97992b10a0e103400d950b021a0dac1a984b30fd636b4252827683d31704a6385d083c7064c2d541df869a3db20e7c2c928fe0a9a0dec66f0cc607f413541539fe638ac48081530379070627d84fc837b514484b41bb83c6008a0d3c1d70bb21ed20d1c3b50ce1068612a8a3c80a301445868676831743840e140ff88aa03fa0a8c94f16cd04a65bb8b83151e0de40158b5a809301245c6412380aa1baa08bc3a10f05003e09b800e821b1ed4a8584c881ff15e4039405fa29211343ac85710d2249ec8e5830908fe470c03d80ef07d21ccc171824d045a529a01dc48b090e3a6201bc00f26a64ebc0c98047031e03e40678015007603fc08b8123279a15dc2b9805f021a1d943b38151006e04a46679317028a0dc40938bc90bfe062c07985210a6205e41294129825243446a9405f80be449c0e983190386185c9eb4123a75e11149698073063228fc597410d802a00ec9a9800f031e011c08b8193279a15dc2b987650ece068c32181a1262e05141b7832d203a048c5bb89750219068e09481a1806e054618c8127a62e049a094c1290b362dca094c78d09cd049e0a290dd1335045e01d8015118504362cc859b169102de9f1832e80d305e40bb8e54807701a407f803a80d3011c9d79353002a4bcc32280f90326003c03480ff016d01a600a9353275e011c07c8069184e0432034c01526a64ebc02392f30c8a003c01b8b97022e0d7410480ff00d1045e1cc89c70a2d043697986450386338c3c140b7806e4e14034892d038501a602d806901e6354a034cb4d0b320a0202dcaab0b32478c54c403b808e4ebc9a9801525e6191407c93cd147e00ec222804f80e62cba01dd3af26a6005402392f30c8a03e49e68a3f172e064c007852f0f0656743bf8d3b093e338c05c8838802b063c9d7804701f2064c0079353002a478c10d80ff252600d49e6851d00521dfc3c18ce30172360c03180df0636167c5a140358e8e1d2c38492f3120d005607f803b002a063c06780b7275e011c07c800f26a6016c01a9387017100d62e0804f006a01a41d1906102ea3dda034c2031cee40ec0ba8f6a809f3484093905c806b064c2e08805006a01a4211804f212e05d474840698e5216946ad8ce904a247cc2758069158a13b476284db1efd00d60c988050e96169484a9037213a3a4c3658035091617048be91ef1ab6424460a841e81bf07a481c40b986d200c44e3405b801e00ec927874b26a64ebc0c98047031e03e400a805b270e0e641cf83790e8e1c2405c810d01be0902086c229084249ec89c800481bf0f1c3a5861d0a72283c10281f307620ed41d78c7b15d502e61cf80cf19c633ea057cb711736036c544405b80b6003c01d8015015e048a02dc00f0076005402d80af8b82494202dc19300b615cc007803b0e9600540c780cf021e02bc47b8b5b151e2b7424d843b01e610b467181fe815f0e641ae8183015e0fc400440af87320d743c4800880b702e401dc015031e033c05b93af008e03e40c9800f26a64f3407f803b00b6338c1e1875b00620da43e780ae81873a540ba8f86815f018c6fb851d01bd018e2de8f2302b6384a02dc03b0326147499493cd275e018c0578df70b7a31a402d956524f611dc3488996815f030c158817902ee331c72640638076064c28e93cd0e5202bc1cc839f00c6))))) (q (q (q (ReplayFast.packedGroup 6 0x264a039c1890092064c394807300fa2d5204cc04903261ca42a385610a9e15940248b4d164656d411a409180122dc2039c2d901e630ac76f93d91ff101260249385012201cc5b8409180e601249c280910e0e11743bf866304c6218a048cb5500924e140f88b97151201242aa8091270a0b6407984b919b213043a8937310ea051445288b915ad024603980490b322542039c07d098e0126048857702ce01cc05084c10122012404c8555101621ec3ea878d273244141bc857702be0582039c0730161024602480a10a6a030404885ff0175024602480a10b3601cc09380908183012405080990b3601cc29a8127012217fc53f837b15e902ee5918af50ab202ea024c0990142049c02440b180fa2e5a048c07d172e2cbc8118b8680e7026409387550e0e038c2f78729014214d40608237012201cc0ff80930216166c082924521c223046f484191b8e06140124091824229ec5918923124e2cac597859b0e060e140798555036a13e443b887510f61fcc3ea80b101220582060c0990bde028429a8127022a04844ea8b2f0302391c35083790181045605080990e0e14d4093807302161744284823b030217fc4a089e0820b08e44094099814214d404c823a8177166c93691e109f1028605080bb16e62ddc050878d16e102ee08a80a1020a048c02393af0bde1c1c0938c2707e6042c05d4123822a028408280a1022a174428e87550e0e149c4608b4d0bde049cab884b921c2048c62b8aad177e44a45044123846210643f081db0509045605081148217172408580148143028411f40b58c6a0f0a050d5d9016a15cc0268137097215cc0398b2f0ae60134050839521c201cc155807d126e0ecc3838123159104de09395d90ae601349d78047184e0fcc05d410b826e1d1a05dc04d02ce003c01b8139270e191c08540b5abb215cc05a807306c502d62b995d90d2e1da437090fb0ede0e441bc85d301761c540398af1016a2c82122d43d282e20f211fc57300e6576459a4127a5a6049c34794390ac508f6409807c8473003c6b741278e1a4b4c2b9868f0aee049c89342318b42166c5ae422d80aa14542a2410b9cba042c03e84fe84570c940fb922b11a5080638f84bf0401087e2448ceb11bd08265bb878916e9080e58287891605080638292d083fb45242b892f9033a0c242d685ca83570be40974091836a21bc403932b05d60ba4316862b058246ba03fc55b255217e200dc01b044d01f603f879908c601f422a807f012207f4100938503560824101821e84434ebc0238644843f4bcc9c2863d028a12e49c291bf048a0ad49f08259199d08260d593851506277422a8b4d22522db4101d1270e1a1a3c093420180fa115403f878d012208044f480730ae626140a2420183fa01fc3c6807d012207fe547807301260e142b98b5b16ee03cc47141fd812201342b981f1ab5204164bb814480fb01fc048833500fa0134ad495210a8e15cc30d8b2713aa2c8c97989770d022cb4578822123c6181c590407d812201fc3cc84630f1a041430d8a8f00fa4b642bb8b5b13d21c342e780f3171a27cc9d78047184e06d432381d31de1041603f80910f32118c08281f083eb478c59d41f1a70a04540f892d9220a1c341bc839523c646fc59f8a7d13ae0fe438b41f1a3c62c82082c09100fe1e642319385020a4b4c893870d0d1e15dc093410580fe02443cc846303e2041496c8a7b13aa2cac1c2862909c64a4c5e2410583e2157403f80910f32118c0fe84410d4604144e18a7f14f62a1c2608555220a17543118395043e46fc5e24105812201fc3cc846303e207f422081f5270a07fc4ea8105165646fc31487010e2d07fe37885770b9e059c7e880f30aaa079c39a8f1283fb4e144ee8b2715064b6488283850e1a0e5494b8b6d237e138c51741f5a70a166497989dd164e2a0c5b7929325b20e143128a2f0e1a138c5b641f1812201fc3cc846303574e1408ac181028904165788a7b164e2c8c37c84410b32079c396881e80ff024403f810513ca56a40d58b3100fa045439b8c908357129403981ab0ae612e422b8f3d0b322dca0d5cb7f03261634083410580fe0244082811596fe064c2c684a9020f06247f94105820a2dcc2cc811516624414a908379020d04562cc855904fe45ec8c941078aee2d5c22b855524e2173c43d81832a4504162b980732bb22cc205dc073166101fe048807f0956092c5b98573020a43f405d8b64820b2b8460140bb89d212ac12580910ae6041405d8cbf177a173205dc0910956092c2b981b71e5e02ec0d5810706d604541e241b78dda0b440768256822b02442b992d32a4a0cc431e8287052a0452083c24b0122041c57092850dda0cba0d5cfd10b9d041e12595d90ae601cc5ec41058122092c2b992d301762b645458b9f16ae2e2435085a1097e175419f407f80fe166c5a291e3173d02660c0897680ff01fc0488b451602041c0828b31087a478c5cf86a1013206ac5b2827f0f462f3c46b8ad906ce25d45c841ab836e444c9b44107a3c6092a03fc07f0ea214d40488b4517224bcc1258b9f0302041435089e50c361a0421e8107054225d468982b514722d946a7871f1349041e0d58b9e80ff1d4429a80910bae1a7c08388b9049606045cf8b4513ca1c7408286810c3610f44d28a390cba1af403f84b90126115c6e34107968a) (ReplayFast.packedGroup 6 0xac5e680011066140408d812d003248fa000c04903261d5400081f7004900060248193013a000464e8ab10b423f82000c08b0092064c3aa839309fa0af400085a1055902760248aa307261eb201ec03d078e211c1e1403d8eaa13f4375803d072901968f18049049500f62f283c4801701240c9800b007a118ca6285aa807b00f40058755078100f69c394c500170274032800b0e0e02ec3aa803d01fd0276032800b254a1c1c02480bb0326478c3aa8541007a0f0c4d081b3021a020421d403d827e069a005c0490326038c0328707007a1d5406c825f017615d4024888b01fe04fc09e809f013a33fc536849b04524464133800b034a0e5a07fc7070eaa184206cc0ff01760194383875503ae03644b040ff8092064c0714065807a012405d81930aea48843f488eb00ca00f4024933505720be41f2821881c723ac032d1e300560124542858f151d00f602481931b1a00f426580490176064c8f185750eaa1c1c419850103ae50aca78806511562584157843b0366268201ec0490326478c015803d111623ac02e80e31562168455140e3817602042a087550219017602481e2807b00f402481e308c500f621d91e3017600f402e83c501b31504235405d8e0e01240c9875500ba06cc30889a080bb0174235403d81b2478c02483c70e0e02ec0c98575089a1d5415a82610dee00f406dca6d134100f68f18049078e064c01581b304664bfc6548c9d13de4aec2d5803d15d103668f183c7017615d401580d90366036c87092ff13de2a3a06dc04903260e7206cc0490176064c2ba80d90fd2268206cc7070092064c3aa806701b21bdc045804903261d5401240c180920ae46c640bba3c600ac026809780922a142258a8e812700ac5478083875a29d201dd0ab00763a6c24690a880db1e5c03691e31686196c56b406d8f2e01b4544837d0eba1694539822323c62d0c1d486b10b1a029c9c588231092159c482864f092617149ee406d8b4a0f543ae8a7306be014c1638347146a4e04219806d05f2013c115852b066204d415384cd0efd01b62d2879706be1d7453983d500da28d430e8945061e2dc48f192f316862e3c43980c680db4e041a382c706f21bca027c75900a60be40fb916a805701cc02480bb00562e7c5bf82d90b1e06240c99477020900ae05d8049009e1a3c89392d306f200ac036808317062be4a2d874f05860eb41b08821100e237419b882903322dec3498b5e8107013c969806d05b2449c024802b072a151c1bc868f032602ec0c48083160a2d6c4c980f3036608943de947710863b7a041c36d0312013c969802b0a8e449c1bc8989075a264a036c1450057012416c806d00562dac383804f2876020c2cd92d30a8e17fc9b984c110ea21643fa83db0b3900ae0368707009e50ec04191270f2217fc1bc802b16e101b6383804f2876020c347804905b2064c94382e7013e01b45a781891946025a036c2d90e0e013ca1d928700da020c024819301e6036c04980c113bd036e0798707250e012459480c18312163c76f409381e60b64383804f28764a1c036868f05ce027c05d8093018253c46e380490e0e042c5d6883281831c1c16c8049254255bc6a588330216371a04bc58f1bd1020e893868f00920b640c980bb02522e0c0c489e9250e2cd45ad82e7012603cc04f8db300db15bc07e801d1aed013e02481930176020c5cd8b7d0312163c04b8379009e151c036943b27462bfc4c98b5480db012416c819301062df40c48b8701762e6c2c78097009e1d9c383839513c606d47d58245287a074c375819900da2b5c0fd8b62809f130c02740979c8e278c1c28fd28107012438380971c8e49fc0418b7913be051c5944083812e391c02482d903261c1c05d875501c6020c07984ee8107062476983850105025e02482d903261c1c05d875501c6025c0948b8303122e345ad928701e644045e88b34812f1e4416c80bb0e0e1d5407180c1022a00e43a1861d00922de45a780f30242302c07f8b6b16524dcc06d8877012e485c99589de82431c1c0249287220211e479941158e0e046c01c8049022a163c2d1859b167a2dac200942a822b1c1c08d8039009204a45c1942b0802210a060c04901760304085c37f0b16163c5b440c180921c1c05d80c1250e042c5c18b8d166a2d6c5b490e5095a142c42c887f0b8d042e02486a10f222de45948b4f16be1754894820113be50ec57c40c18e0e098a05dc0bb028a01cc02482d9017603045808b7f03120dec1618b5708ae15841b28c23115a28e2060c0490eaa1c1c10d943123c6038c0b181f70946075c4b09293256236b205dc0bb01821c1c3bf86630ed209ec43140c180e602c205dc04900e603045cb8b7d16e250ec05d89e281830124039875501822dfc0088b5f0e0e50ec8df802903ee1e0c32a89df12ba0ad4569838502064c5c7b540c1818201f2082c4571dbd03060c491bf2876030408291e31af50416024943b237e0ad406081f50b0a064c7dd40c18092064c039858d01822dcc0c4943b237e0ad460d8fba81831104254858d0a9e01f429d91bf287621dc42487e7137a02ee1c2802b0bfd01ce394804900e6118a04cc04910a2478c2518ff2812301240cb8fc680e71ca4039858501320d7403e8090814301240c992c30b550266039858d01320624479878323c60e8459b8af306f6)) (q (ReplayFast.packedGroup 6 0x33404b416795ae28dc5c78b43019b076435580cc82cb035c40b4163806a1e0a0b0c1750da500b63ac816509910006000802c82bf00040f94151800205420a9c00107e102e600080b8829f000410241478002496209bc001198d04d6000846c825b0004120412980020da2093c001138d048e00081a882430004299411b80020ada08bc0011bb904560008ce2821b0004461410b8002499a084c0011715041e000839a820b000456d40ff800228ea07dc001186903de0008b9281c7000453140d980022d1a065c001189d03060008b668177000462440b180022ff2054c00114d102860008c04813f00045ed409d80022e6204cc00116e9025e0008c7c812700041cf409180022a32045c0010afd020e000869a80e700045ac406580020e62011c2d700450176308815c80b73e0c84081731d2101363098140809300042be40458002080c57f403d919e475c3d4403985a254f201ac03d25e6478c9498049077e00e49c093af008e0114926830d0069012601e92f323c622e49d78045249a019c9099312807300f497991e32526060c01c942b275e509201cc07d007101169d7949b249900f609c9135000201242e4959d0a3a478c94980b30efe34ec01e804d008a29a2026c76118022d0c2968a368093147403e403d807a01145b88b43052214b2022c001185a2f4c5fe8c590aa214b201ec00114b6293c5288a6908f6291201ccaff16e22d0c2f48a368057516400d401f8002082200bc0370a3e445a005ca730003002c00b800080170004ac1800a800f148c1274001803e012401584630002051400380b0805700043c1877f262e177200fc02b012d001e0398049032601140038001237e0ad46298fbb0f32016a00ec0392701005e02480010af20132009c9952355001e003943b0015001e005800700022612003d5a9000e00ac5454007ab5201cc0038001079d001e02280490326001c00084630572143c7fc8a17001608a43f680f7014207ac7e24007800e1b8c00093ad0289001e0038013009256a4022819300224bcc9498017224e18f42d58049266a488415d8d3500562a2200bc0070f06000498b40138092064c00380111c8e00e42d540078026133c00387550079001ead480490026133c00b801d003e00043aa805d05da04241938507266a4b0c9108007297a0f4c0a29199262e0ff44fc405d8092118c022819300021d541a9805d1f9201945fa8c5d07224c0c2ff8c2b078e158404886c30af10176024846300022b44321805d028901961a983c301263f0202ec00107224c0c25d85fe807b1c1c37440138d2e00040a2913903ba050c1c8807b122a09b4108890c80170514000c0010092576401e800b1086128c0c981068017000402495d900562a14251800b2b52277a005c0490002002caec8013007a2e0c02e8547167a2ca438391111076233488a88b727b6440c5698b5f10022be202ec04900560134542403d8026058c10d87732bb2012401580010a6a00f4542863316be56a42cf84a316fa00a49c390e102a500f6aec800b007a56a402e8b2f13c6186461d8afe80bb004c0b18cb8807b0004aec801302c600ac53e8a7b151229fc54080290a16161a009c03d0092118c02e8049080e0ae40c9801280bb0124231803d049601240c98189013100f6024846300560004421858b0b1a2ce453e84cb05f22b2c3da82e5234d00660d181a0802706247fc400b8092004c08b8001001649f425180250742064c00c803d00ba0ae4218804510863fca01ec049032600941d0875508c6155c383843128ee075c4b088ea803301240c980130002002c93e81170946009417c80451fe63f3c421804919b9004e1d08783001649f402481930742449c3e690dd28ee438407d88eb169e1dec632400b8032004c01e838f022e002a01ec01307421e0c012400b8016190a009c0490326006400984cb0181004e00c83a100020124009878303660e3c1c8836f0326118c022803d0a8a51dc2ba876521c220cc52182b90db614446f4403d8092004c1d0878303660e3c00c846300024ac40c983910eaa199c33684470a8622a401e82a9029d00f62a1801900790116024802b193900f602480ca8027006445e801300920dbc116819308c61d9441982348027006400080490eaa00ac009878b05f2064ca8584630826290c01e81891fda329c5b4403d8092064c1d68afd15e62bdc6d285da8027020c00940198742000402487550e0e1e0c00c81b3004a00f4032854503260a242ba80810946109c0fb80450235019601281b30742000425e86ed099606540328b49074223dc5b48b9500260fdc35480a880cb0e8402483ad180e00ac5798af714ea2bf43568a0a807b19d4336845308a20784137829309a61ba2012c2cb1a21006638380190cce150c3b440198e0e0e841b788330092064c1b8838f0f0600043aa9477004a15040d880190eea13140f286bf256219dc67f81f7051500961d0838f0f0611ac00cc00b002700ac547400b876600ac53840018092113401580bb23c6064c00587670eca01942a0803d00020e3c423839106de11ac64e88330a520ad46298d708003113405d91e3001615043aa8013000206cc16585e5072a13f4688401380ca002c01c80bb2a1615043b287550dd2004c040818c8003113405d91e300161d9c3b280650a8200f402481930aea) (q (ReplayFast.packedGroup 6 0x5f2022c007013a16940058aff00da144c51b4009813a001c2af85a50dfa0d7c00587830742002457f806d146e0ef456b84912676550c2ea85d713c6049c5c381c901f5002600385a5021a002a003c09d16fa001c0048b9b008a0324063804f15ae1c4410e85090c4e061a027c04f00122e6c04e8687008a2dc2027c0c70012001c02280c91736027402787110e3e12fc37e855303aa0de49c092a50a1203c48eb80f509c245ac32b885707421df2027c009034a2e6a022c00716c600245cd809d094e001c022835d06821d6425f80ad012e0ff416783b700aa0a841bc8949009e1e3c0c28b8f0ada2a245c38913011a0c4c59786c31685025e0048b9b008a12fc04e84a7000e0d741a086fd0ada025c56b81030e3e027454482c11eb60bc45c7886509ee0fd49ad80b3170d025e04e856d15ae040c25f80091736001c022835d06822df437e809700e2028c34589e3071a03a405e40a395ae040c38f88c510c2334c27a4097808a02b404e856d15ae040c0048b9b07661c7c25f800706ba0d045be8183279e025c1c689e311b2231445f8861119a1f5c27b88b702fe0fd45a180a31019025e09f80bd07c215c4a7d80971bad02b600480ad029d02ce2ea86830b6d011602280091736027437e83ad018e15b41c194bb11a24da432c8649260e299a056c009173602741da80ad018e18ec46890f708d102b60048b9b000e027405689f4808b002402240ad815a1d645be809d00be15b40048b9b076a18ec468879f000e0d043578b7d016602fc597405f8ae2017c21440bf80122e6c04e84a708be0de446d809d1e3e2a22059c09d15ae14a4081843503323e82056c00917361c7c003834104e22df404e92b1015a15a405f8000815b09c495880091736001c5be809d016602fc5d18571015902fe05383e303323ada059c56d013902b613892b126c63ada004c0bf16fa001c04e811d186e15b49798c45015a0d7445c91bf23c6002456b8a5717d20764053812500e2011c05981ef1ce904969588eb6815b001c08e8b7d017e30dc9798c45013a15b43c183a10dfa2c541c19427297628043fc929314ae088c41f86790d121a0c5928c410ae2111c93d81fd256206e404480ef0dc22fa48d5814112c2029c99c8e7309023aa41518605015a17cc75c411da52604343bf869d146e478c5a192f3013a1e0c20e856d07421bf42cf80a715fe52ec41f88450c9e4dd45c7410da3c646fc45c92f302cd02fe3c183a10982031c2ca80bf117246fc8f18b4315ae28dc22080a7141902fe0638783074202740c887a311922bfc2a986fd070602fa063c00716c502fe9bf88e4815f0b1c0298759017e28d427e834727020f14385833109a610cc092952511c237fc3204007813a02bc0638673000e2a22063c0c7173502be0638b7d000e2dc4265801710260432003c0c7173606a404e8b7d025e15b456b80c70dfa2dc45cd80af0982166c3c381d507661c847b192df068a45845cb8379057e278c5a188570a3a1cac003923f0239031e5be809d0dfa1e0c0b191e30152174428480c7025e2d0c1808b71088216640f3931706e6060454440c796fa4a4c51b88b915fe478c5a18945061e02a43c183a109d2027437e841d12f2031c5979149180106a65be809d0f0e2e5c28e9380834b129c04e41a38a3a005c007924e830f168475984350fb2195c335416d8346061c74b816d210d068e7e58e5f02f23f4a0c7c0710269061e0b8928a82b3325c40d82dd040d03ee07b8797171d034e3c1800a81a328dc3cb8a308197014c05fd16b270207040fb40158a3a00542e8409f8b3e032a018c1330061025e76681591f1101864b0841680af027c2b580fa808303bc93d40358082064c02b810d006a01040c985c9027214741f08097006d015e292810c806b015c01a85910109015e01a8057071a003a02bc19300ae14741f085250e7e01042e4813900c2025e1a381af004a034202bc10d008304e49a98035027200dc89a81bd0efd00d60c985c9027202fc10980350a3a14941f080f90082478c106877f1a7600dc17a929325e600dc1a382db2b46025c1ae8aa7276a00242de4041832600d43a08525008202fc1098057019e04e407c851d07c2061c06982f50386278c0c7838b0139063e09c80f907c217240318df70192063456f40a1828e028208fc20f0b46167c2b480ca806b04e40c9818f021a1e0c01a8dc8817f02fc0c9851d023e1e0c086411f8326147401a810c817f047c05f83e1027206bc01b836b10cd047e0c383e1021a22e40238fd1020e047a05fc0bf0f0604340c3c347001d02fe0c98139017e035c10b805727e102fe05f81930f060f842e48139021a1d042928187006e011c48e802501f251741ae918f0f6a28fc23a8d3b132e0d0422c815e830f064c3c1810d0a4a0f842e4813901a3011c48e93cf01f2034403a40bf83261e0c1f085c9027231ac9d78047123a4f3c07c931b0e8228fc0a789e3017e3504068c0d1030d068623e83c28333060c0384015801e005409580b680eb01d47c74197819e36820cac70900a617441218047275e0d442334185820e1ed4049406fab6a00a42e5400780de019c00340a98f06147405441818f061d5c05482fb07ca1bca05dc0a70b1a45fa006c00d1b0502c605985d080271c240094097812e02ea054c0350ba1025e56b80a90162) (ReplayFast.packedGroup 6 0x204c2e785410f6a2174a85818c802f1744004c009000a542c0448017010200b200bc009000a06ac02a950b28ae126c33786b5048e103c03592d68013005c003800900be01542a08047275e006c8f1818302a5006e3ac84fd0035017e2e580558a3a172402a4009801214740d68055a3860152004c079008e4ebc004801b801e0b3c22687590e96493c3c7864125de1ad465f80650931002602380790c6e096c003807923c61d2c927861d21f6151c0049445078e515c33786b506ee0de433e890b0ec61e24463801b23062b72004c12f275e011c03c805f065204fc09e83e123c611343ac86bd108e10ec2dd8009010600c498188b31405020e0498129010601043c485ed11d2170a03cc079035601549b3834b00e901e616480530eb213443744075806a172a039c005278624f408a805a80d301e403991e328ee0404aac875900d201d40604079a8ee0014080800f00f20b3c9e18331012224f401b811500ce016c5f6809502160b8203cc1012ab2054203ac101040e1e0408080750b4205ac0bb81371da6045476a4075850a0454475406981e60242032c331127a10b202ac13922aa0632021c0550085018e0508147013d015604c80551c9e05bc7a840438086169a00cc7830031016ea2c808480a322e4125403186d61d6c3c08030809b16449a9813111d9010e1c0832a808310540484009a29e10140dd4005800a064c0048005001e02240468041008e00dc1e283bf0256001c97981ed0f5e01f2020c00500860674613814500ca049c01b812b009a0ca40208960809b018c061804d02ea1f02026ce3b02b636a2021c005011a00241d081832a1605142a38541009a4d4c0998065024e011c9d7812b0876010c20584eb024e2bdc540899316950136949804d000a02340938065028a00dc095950b0ae24ebc1f585bb07f6309c00384eb0a0a2ce4096829903f205d403c404d800a05140048541011a003ca8593af006e04ac026805108761404205405190ba03b40d0404d82c64bcc207404b80ea01a475b81731f41003604781551f1205cc74b4009800a309c007950b028a01940938193275e00dc2d2808d0f06044c095800d00be0ca41f58485001206cc01286bd102202dc0a581488013421c84190811efa382c83f84ed00960022006c005001e01940938193011a00dc0958783275e542c0a283fb011e009405b800d0ae2016c194862107d623dc709845b211d00360328005024e00dc095800f0f060fec0478025028a06dc1974005800a019409388b502da2174455878101c2164a002c065116a049c0028cbb0f02325a002c3a100ca01340ae8547000a001c00682b51b6e305c085867d02364b5415288bf2ad62882006c007000a0514032804d00ba049c45a800d192e04cc42e80ed2526002c2e8927b00fa1bbc0c5400d800e0144949800a800b001c093804d000a039c04e806502ba0174006808b00a3174411e8bbc801b542c07381c5028a150c04488b50d324ffc8a2877900a20a0c006813b0bee5122045c065009a022c0ae409daa1607140a2806502ba150c04488b5000e02742084005800e0194093804d192e04cc132885d011222d4208800503ad01360938065223a0384026409d9b0609941eb949480bb051445a86e10a82017204cc05502e205e47224097825600da046c139006d015e5538056809f04bc050856d17ba16845f1402b8022568a00bc1ab0996005c409401b829e00463c1801b23c60042011c2d50045006e8df801b0132001c45c802a8037013c3ad80070f060ee41b5837323c60274008813d025e006c01492f3010a011c9d78e1727a2172c0e185411a520882008c0110776023404b409d8f060eec04c404fa37e013c04cc0110145013e04c804f000d026604c91e3012f004400380a9013a02b4058887b0fbe28c45148783117216641d08a1d014e00a45168103012d029e053800681630044003864d0322292c0538a48815b004451740a9802203fa053c0a900f9028e06880fe8133004404c91bf000e013c09083a701c5026600891bf011b28bc2ad80fe80ff1bfc33e807e802301bc00891e304e21e0c003820d01520ee40468b391596040c04c801b00564bcc9e78911168207647b286cb1ec1026605491e31672040c00380d9041a1e0c1d08b3b0b2a064443d87df012f189c0bd408d80de1e0c053801123c609c4003820d016202a41dc92f30ba206549d781650e861d1c21592c1043e453415289b10d963214757859f13b500463c183b923c64bcc008808d167a2dec56980cd16bd02369798783077200448f18007012e023400380b9019a1e5c060401180de1e0c8f183b90742001c00880bb017a02cc0ec80ad0c0240c41fa8bad0132029c04e80d88133001c35282790ffe212c04b80a308821e5c04c84b1021102f6046800681774bcc05cc79701ed02ce3c191e30742076405686c7245902b63528895112e212c3d280bb012d028e254858d092502763cb8006812f1e5c06c408d8f2e0412037c07d000d01b61bc80b880ab05dc0b0404f8ae201ba01ec03d01d101163ac81d680130314435400796aa002400385a500162d8c3c191e31686163402283bb146e029c0278b7109965674045813f027a4ac40df81891ccd013e00385a5001602743c1804523c62d0c1dd8a37014e1ac42c683a128da49dc43d85c50fbe)))) (q (q (ReplayFast.packedGroup 5 0x2ef407593c2802b0074002802906d60052014c01d004f0014008800a804b00140a288b51b22038442e947f09fa15040ab402182d205346eb400d8f12054a004c193001200840028025059e170416b800d00024f22012c005256a4c0c23240218326013400dc0010289002606b914d053e002447683070f5256843e7400980de011c4078193000a0dd41b9813328b2006c14780088037064c000919d01ae4534099949b060600149a98139053e4ebc0088bed00e6494428c840b1d2e424c812909d1e463e24275841b004e03742d88315014a2b8a004c0012272001445a86c3079a19dc2df80590f1d0006003802f000a0224a85801b275e000493d857109a601840164001803600249d78021005e542c205800500a601f400087830052568c01c87468003006c194805300120fec3ac8001008a17242a09381016a009401d402f80364ebc010800907f6060c3ac8011005e0ca41f0803d008a15040af8001025a1e2425285a302a63cf427e804f81e60102022c00923860ccc205815f000204b408f8458807b00440048001003604fc3ac803d001e01d402981a6807b00f400d83e1005e00441b58373060e04dc0af812d0dbe010201ec011005e015c00d8009004232fc1fd807d0eb2012c2e485410e96096c3c7861d02be04b4252843901362e32017c01b275e011c03e927b0ae21b84017807501ca1d1a01cc01b0eb21edc2a080748043006c03e81ab012e556200dc01b047a001a00dc01b044e001a00dc007004200242e8801b27ea5314124806311d5006e010808100360224a85802d000900be93d85710c16265c23b401b86de002401085d125324a6c9fa875900361504a6282cd1b91006e00480210ba24a6403592b127ea006c8e1822d0816531436e92390556180c243817702e2013c7aa4021800e089c00d8043000e00243ac85d10b9e15c40388541298a018c03e802106e60dac37788eb14da071a010c043000a13f40d7401b977a174200bc03d00720c12004c06f000e008400d8a350012204c00b8527021e006c676800925f2204c00b8527021e0084a62852523c60114164802f137610ec055819e808b043c01283c3005e036c1c381068043005c02280070012021c29388132756006c29291e3004201540348cd480ab001495d83ab005e08bc21d8387051a024c1bb402f878e01dc0214021802e011400385410012021c2938813000a4eac09e813f00360b3c37581110e7e0cc40348cd5041652bc01780210319011600485ce8037002440980170e761d64293801b000a2304a6285250b9e09242a0827b0dde0dcc0218781068601a40368cbc8037005c39d80450012) (ReplayFast.packedGroup 4 0x173c2e5808d006a04e403e820d0a3a007c096801b279e1554476915506d6012a005c00b0056001600e8005002a004c9528026802b007400a810700a2041c3ad802e800b00540028093020e1d6c1ec8015000a024c17b810705fe073c4778016800b00140094017803a092a009c01d02450016a62800528fe004a002c2cf058e0012009c01d0326005445a80e1002603f41e0843109fa0be400b84090049004e07088b5028a44e41fe80fd0782239c4469553066217b4009401d80520f8400a806f116a0074017c093022e032a00ec02f002a00a41ab806f003622e41fe92a508ca04a406f801d000d00be014804700de006c45c801500024f3489c9381012600dc0078097184e04a40e583fd0566001c0209445053200b610a894a805301bc00d88b9059e22d400a85cf0002021c40985d1227204d400394c5276a035427e878f030a1cfc09481d11296010200ec10b0f12320200ac06f0052005400d83fd00b600a400d801522be00740008031005a51dc2e88813000e2ef406a873f02b20102016c015116a236a014c00b003b0054ab980052a1602240a28731005a1504000807b0102064c0ab947f00b900560378015003a0dac069401d800a05149c08007006602ba00ac01d002a006c1b58cbf071a003c9e1401d802a006c000836b0ba2)) (q (ReplayFast.packedGroup 3 0x4cc09481cb0006357c020400d8016002400a80050b82004c2e4818300220de4037819700160004002801f001a0102004c015000a002c0c18011000200241bc806f003e01040d1800d801a00140a9807f16d1002600a803700ce003c0058001227200142e080470306004400b800900de04dc08c800c802f0044042812903960a640168040802b002c9d780130b9201f400a80cf049d005603e82c900a6002c0009139275e011c009875b002a23b4026830b069e02140e680f903861b3c42d81d7007e012200ac00b0002004400f9139000a17040239317071a0dc49aa87490032213c2cd8c8103bd004e0058001000a) (q (ReplayFast.packedGroup 2 0xdac005800503d200048ce800300221d6c475807b0f02050c10380ef025a13240274009801600140f48001233a004c00185d100221d6c0218781010201f411e80230286063c07782ad050a240437780210d8a3ff2001c01100160004023919d227200540078009288a0fec04086bd1ada008c00692b50062) (ReplayFast.packedGroup 1 0x1c005800100fa066c1f092448003002c00d8013001600040088003000a08f40c740058012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32420 : (runProg 6 (evenMask 217) (s32420,get4 s32420 0) p32420).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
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
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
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
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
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
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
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
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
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
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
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
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h32 h64 h77 h78 h79 h96 h104 h106 h111 h120 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32420 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3543,Z7502,(R u1 Z12 1)⟩,⟨(R u4 Z986 4),(R Z5161 u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1796,Z5750,Z1796,Z1796⟩,⟨Z2611,Z6825,Z2611,Z2611⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),Z3763,(R Z7735 u104 104),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1155,(R (R Z5343 u32 32) u96 96),Z1155,Z1155⟩,⟨Z1975,Z5867,Z1975,Z1975⟩,⟨(R u53 Z2757 53),(R Z6979 u111 111),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z493,Z4242,Z493,Z493⟩,⟨Z1334,(R (R Z5518 u32 32) u96 96),Z1334,Z1334⟩,⟨(R (R Z2238 u111 111) u123 123),Z6302,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨(R u57 Z2954 57),(R Z7112 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u15 (R Z731 u13 13) 15),Z4596,(R u15 (R Z731 u13 13) 15),(R u15 (R Z731 u13 13) 15)⟩,⟨Z1509,(R (R Z5636 u32 32) u96 96),Z1509,Z1509⟩,⟨Z2403,Z6623,Z2403,Z2403⟩,⟨(R (R Z3259 u123 123) u128 128),Z7250,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3593,(R Z7591 u104 104),(R u65 Z33 65)⟩,⟨(R u53 Z1032 53),(R (R Z5222 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1834 4),(R (R Z5775 u106 106) u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2668,Z6859,Z2668,Z2668⟩⟩,⟨⟨(R Z280 u78 78),Z3808,(R Z7763 u111 111),(R Z280 u78 78)⟩,⟨Z1181,(R Z5381 u106 106),Z1181,Z1181⟩,⟨(R Z2029 u111 111),(R Z6006 u104 104),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u53 Z2808 53),Z7009,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4370 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1370,(R (R Z5587 u32 32) u96 96),Z1370,Z1370⟩,⟨Z2276,Z6358,Z2276,Z2276⟩,⟨(R u57 Z3012 57),Z7133,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4660 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1553,(R (R Z5652 u32 32) u96 96),Z1553,Z1553⟩,⟨(R u15 Z2420 15),Z6713,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3333,(R Z7287 u111 111),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3675,(R Z7657 u111 111),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1090,Z5250,Z1090,Z1090⟩,⟨(R u53 Z1885 53),(R Z5803 u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2715 u120 120),Z6897,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u4 Z345 4),Z3874,(R (R Z7805 u104 104) u111 111),(R u4 Z345 4)⟩,⟨(R u57 Z1239 57),Z5417,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2089 57),Z6125,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2865,Z7041,Z2865,Z2865⟩⟩,⟨⟨(R (R (R u77 Z646 77) u78 78) u79 79),(R (R Z4448 u32 32) u96 96),(R (R (R u77 Z646 77) u78 78) u79 79),(R (R (R u77 Z646 77) u78 78) u79 79)⟩,⟨(R Z1419 u32 32),(R (R Z5603 u32 32) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u77 Z2328 77),Z6450,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3098,(R Z7164 u111 111),Z3098,Z3098⟩⟩,⟨⟨Z895,(R Z5069 u120 120),Z895,Z895⟩,⟨(R Z1601 u96 96),Z5688,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2472,Z6741,Z2472,Z2472⟩,⟨Z3417,Z7435,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3719,(R Z7694 u111 111),(R u68 Z165 68)⟩,⟨Z1121,Z5295,Z1121,Z1121⟩,⟨Z1945,Z5838,Z1945,Z1945⟩,⟨(R u53 Z2736 53),Z6937,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R Z4138 u32 32) u96 96),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1305,Z5452,Z1305,Z1305⟩,⟨Z2159,Z6182,Z2159,Z2159⟩,⟨(R u121 Z2933 121),Z7080,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u14 (R Z675 u13 13) 14),(R Z4498 u120 120),(R u14 (R Z675 u13 13) 14),(R u14 (R Z675 u13 13) 14)⟩,⟨(R Z1470 u13 13),(R (R Z5619 u32 32) u96 96),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R u14 Z2361 14),Z6519,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨(R u64 Z3174 64),Z7215,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z954,(R (R Z5121 u32 32) u96 96),Z954,Z954⟩,⟨Z1734,(R Z5715 u106 106),Z1734,Z1734⟩,⟨Z2560,Z6785,Z2560,Z2560⟩,⟨Z3488,(R Z7458 u111 111),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3568,Z7510,(R u1 Z18 1)⟩,⟨(R u68 Z999 68),Z5171,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1808,(R Z5754 u106 106),Z1808,Z1808⟩,⟨Z2635,(R Z6836 u111 111),Z2635,Z2635⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),Z3780,Z7739,(R u77 (R u65 Z219 65) 77)⟩,⟨Z1161,(R (R (R Z5348 u32 32) u96 96) u120 120),Z1161,Z1161⟩,⟨Z1984,Z5954,Z1984,Z1984⟩,⟨(R u53 Z2761 53),(R Z6986 u104 104),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z535,Z4266,Z535,Z535⟩,⟨Z1338,Z5525,Z1338,Z1338⟩,⟨Z2242,Z6314,Z2242,Z2242⟩,⟨(R u121 Z2974 121),Z7118,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z4609,(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨(R u14 Z1519 14),(R (R Z5640 u32 32) u96 96),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2407,(R Z6642 u111 111),Z2407,Z2407⟩,⟨(R u64 Z3266 64),(R Z7254 u111 111),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3613,Z7610,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1058 117),(R (R Z5236 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1848 68),(R Z5781 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2677,(R Z6870 u104 104),Z2677,Z2677⟩⟩,⟨⟨Z304,Z3833,(R Z7776 u104 104),Z304⟩,⟨(R Z1203 u32 32),Z5388,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2038,Z6022,Z2038,Z2038⟩,⟨(R u53 Z2818 53),Z7018,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4426 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1379,(R (R Z5591 u32 32) u96 96),Z1379,Z1379⟩,⟨(R Z2289 u106 106),(R Z6378 u104 104),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3052,(R Z7139 u104 104),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z851 65),(R Z4694 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u15 Z1567 15),(R Z5664 u106 106),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2459,Z6721,Z2459,Z2459⟩,⟨Z3351,Z7407,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3684,Z7665,(R u4 Z152 4)⟩,⟨Z1100,Z5259,Z1100,Z1100⟩,⟨(R u117 Z1907 117),(R Z5812 u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2721 53),Z6905,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3878,Z7813,(R u4 Z352 4)⟩,⟨(R u121 Z1268 121),(R (R Z5431 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2102 57),Z6133,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2878,(R Z7047 u104 104),Z2878,Z2878⟩⟩,⟨⟨(R (R u77 Z650 77) u78 78),(R (R (R Z4455 u32 32) u96 96) u120 120),(R (R u77 Z650 77) u78 78),(R (R u77 Z650 77) u78 78)⟩,⟨Z1429,(R (R Z5607 u32 32) u96 96),Z1429,Z1429⟩,⟨Z2349,Z6462,Z2349,Z2349⟩,⟨(R Z3102 u123 123),Z7189,(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩,⟨⟨Z908,(R (R Z5089 u32 32) u96 96),Z908,Z908⟩,⟨(R Z1605 u79 79),Z5696,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2493,Z6746,Z2493,Z2493⟩,⟨Z3424,(R Z7441 u111 111),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3726,Z7703,(R u68 Z169 68)⟩,⟨Z1125,(R Z5308 u120 120),Z1125,Z1125⟩,⟨Z1950,(R Z5848 u120 120),Z1950,Z1950⟩,⟨(R u117 Z2741 117),Z6944,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4162,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1313,Z5493,Z1313,Z1313⟩,⟨Z2189,Z6196,Z2189,Z2189⟩,⟨(R u121 Z2942 121),(R Z7089 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z711 15),Z4520,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1474,(R (R Z5624 u32 32) u96 96),Z1474,Z1474⟩,⟨Z2365,Z6550,Z2365,Z2365⟩,⟨(R Z3205 u128 128),(R Z7224 u111 111),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z964,(R (R Z5126 u32 32) u96 96),Z964,Z964⟩,⟨Z1750,(R Z5721 u120 120),Z1750,Z1750⟩,⟨Z2585,(R Z6790 u111 111),Z2585,Z2585⟩,⟨Z3495,(R Z7465 u111 111),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,Z7526,(R u65 Z23 65)⟩,⟨(R u68 Z1008 68),Z5186,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1816,(R Z5758 u106 106),Z1816,Z1816⟩,⟨Z2649,Z6844,Z2649,Z2649⟩⟩,⟨⟨(R u14 Z243 14),Z3787,Z7749,(R u14 Z243 14)⟩,⟨Z1165,(R Z5359 u120 120),Z1165,Z1165⟩,⟨Z2000,Z5974,Z2000,Z2000⟩,⟨(R u117 Z2785 117),(R Z6995 u104 104),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z545 u79 79),Z4294,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1346,Z5541,Z1346,Z1346⟩,⟨Z2254,Z6322,Z2254,Z2254⟩,⟨(R u121 Z2981 121),Z7123,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4620,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1535,(R (R Z5644 u32 32) u96 96),Z1535,Z1535⟩,⟨Z2412,(R (R Z6662 u104 104) u111 111),Z2412,Z2412⟩,⟨(R u64 Z3272 64),(R Z7262 u111 111),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3637,Z7644,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z5240 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1860 68),(R Z5786 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2692,(R Z6878 u111 111),Z2692,Z2692⟩⟩,⟨⟨Z330,Z3840,(R (R Z7784 u104 104) u111 111),Z330⟩,⟨Z1211,Z5402,Z1211,Z1211⟩,⟨Z2047,Z6070,Z2047,Z2047⟩,⟨(R u53 Z2822 53),(R Z7025 u104 104),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4434 u32 32) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1391 u123 123),(R (R Z5595 u32 32) u96 96),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2293,Z6402,Z2293,Z2293⟩,⟨(R u64 Z3069 64),Z7148,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z873,(R Z4718 u120 120),Z873,Z873⟩,⟨Z1571,(R Z5670 u106 106),Z1571,Z1571⟩,⟨Z2463,(R Z6728 u111 111),Z2463,Z2463⟩,⟨Z3357,(R Z7420 u111 111),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3692,(R (R Z7675 u104 104) u111 111),(R u4 Z156 4)⟩,⟨Z1108,(R (R Z5273 u106 106) u120 120),Z1108,Z1108⟩,⟨(R u117 Z1914 117),Z5821,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2725 53),Z6910,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3882,(R Z7833 u104 104),(R u68 Z366 68)⟩,⟨(R u121 Z1276 121),(R (R Z5435 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2126 121),(R Z6146 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2920 57),Z7071,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u14 Z665 14),(R (R Z4459 u32 32) u96 96),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R Z1441 u96 96),(R (R (R Z5611 u32 32) u96 96) u106 106),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2353,(R Z6482 u111 111),Z2353,Z2353⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7193,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z915,(R Z5111 u120 120),Z915,Z915⟩,⟨(R u65 Z1694 65),(R Z5702 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),Z6755,(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩,⟨Z3451,Z7449,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3733,(R Z7715 u111 111),(R u68 Z173 68)⟩,⟨Z1129,(R (R Z5314 u32 32) u96 96),Z1129,Z1129⟩,⟨Z1967,Z5856,Z1967,Z1967⟩,⟨(R u117 Z2747 117),(R Z6965 u104 104),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z440,Z4190,Z440,Z440⟩,⟨Z1317,(R (R Z5509 u32 32) u96 96),Z1317,Z1317⟩,⟨Z2207,Z6214,Z2207,Z2207⟩,⟨Z2946,Z7093,Z2946,Z2946⟩⟩,⟨⟨(R u15 Z715 15),(R Z4540 u120 120),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u77 Z1481 77),(R (R (R Z5628 u32 32) u96 96) u120 120),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨Z2376,(R Z6578 u104 104),Z2376,Z2376⟩,⟨Z3209,Z7234,Z3209,Z3209⟩⟩,⟨⟨Z969,(R Z5134 u120 120),Z969,Z969⟩,⟨(R Z1763 u106 106),(R Z5728 u120 120),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2601,Z6796,Z2601,Z2601⟩,⟨Z3530,(R Z7475 u104 104),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3585,(R Z7558 u111 111),(R u65 Z29 65)⟩,⟨(R u68 Z1015 68),(R (R Z5195 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1825 4),(R Z5766 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2663 u123 123),(R Z6850 u104 104),(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z270,Z3799,(R Z7757 u104 104),Z270⟩,⟨Z1177,(R Z5369 u120 120),Z1177,Z1177⟩,⟨(R (R Z2024 u104 104) u111 111),Z5990,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u117 Z2789 117),Z7002,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4311,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1363,Z5571,Z1363,Z1363⟩,⟨Z2268,(R Z6338 u111 111),Z2268,Z2268⟩,⟨(R u57 Z3002 57),Z7128,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4650,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R (R Z5648 u32 32) u96 96) u120 120),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u15 Z2416 15),Z6682,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R u64 Z3281 64),(R Z7279 u104 104),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3651,Z7648,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1081,(R (R Z5244 u32 32) u96 96),Z1081,Z1081⟩,⟨(R u53 Z1874 53),Z5794,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2706,Z6890,Z2706,Z2706⟩⟩,⟨⟨(R u4 Z335 4),Z3862,(R Z7791 u111 111),(R u4 Z335 4)⟩,⟨(R (R Z1232 u96 96) u120 120),Z5411,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2055,Z6102,Z2055,Z2055⟩,⟨(R u117 Z2846 117),Z7032,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4443 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1396,(R (R Z5599 u32 32) u96 96),Z1396,Z1396⟩,⟨(R Z2318 u13 13),Z6418,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3076,(R Z7155 u111 111),Z3076,Z3076⟩⟩,⟨⟨Z887,Z4728,Z887,Z887⟩,⟨Z1592,Z5680,Z1592,Z1592⟩,⟨(R u64 Z2468 64),Z6737,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3384,Z7429,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3710,Z7688,(R u68 Z161 68)⟩,⟨Z1116,Z5286,Z1116,Z1116⟩,⟨Z1935,(R Z5833 u120 120),Z1935,Z1935⟩,⟨(R u53 Z2729 53),Z6915,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z384 u104 104),Z3886,(R (R Z7840 u104 104) u111 111),(R Z384 u104 104)⟩,⟨Z1288,(R (R Z5440 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2149,(R Z6157 u111 111),Z2149,Z2149⟩,⟨(R u57 Z2927 57),Z7075,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u14 Z669 14),(R (R Z4468 u32 32) u96 96),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R Z1445 u96 96),(R (R (R Z5615 u32 32) u96 96) u106 106),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u14 Z2357 14),Z6502,(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7200,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z935,(R (R (R Z5117 u32 32) u96 96) u106 106),Z935,Z935⟩,⟨Z1706,Z5706,Z1706,Z1706⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6781,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3462,Z7454,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3739,(R Z7724 u111 111),(R u65 Z202 65)⟩,⟨Z1150,Z5338,Z1150,Z1150⟩,⟨(R Z1971 u104 104),Z5861,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2753,Z6973,Z2753,Z2753⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4222,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1328,(R (R Z5514 u32 32) u96 96),Z1328,Z1328⟩,⟨Z2217,(R Z6222 u111 111),Z2217,Z2217⟩,⟨(R u57 Z2950 57),Z7107,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 Z725 15),(R Z4566 u106 106),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1500,(R (R Z5632 u32 32) u96 96),Z1500,Z1500⟩,⟨(R (R Z2396 u78 78) u106 106),Z6610,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R u64 Z3219 64),Z7244,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u4 Z978 4),(R Z5148 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1787,Z5737,Z1787,Z1787⟩,⟨Z2607,Z6819,Z2607,Z2607⟩,⟨Z3538,(R Z7480 u111 111),Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3550,(R Z7506 u104 104),(R u1 Z13 1)⟩,⟨(R u4 Z987 4),Z5162,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1802,Z5751,Z1802,Z1802⟩,⟨Z2613,(R Z6826 u111 111),Z2613,Z2613⟩⟩,⟨⟨(R u65 Z213 65),Z3775,Z7736,(R u65 Z213 65)⟩,⟨Z1157,(R (R Z5344 u32 32) u96 96),Z1157,Z1157⟩,⟨(R Z1976 u104 104),Z5868,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u53 Z2758 53),Z6980,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u15 Z512 15),Z4250,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1335,(R (R Z5519 u32 32) u96 96),Z1335,Z1335⟩,⟨(R Z2239 u123 123),Z6306,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u57 Z2955 57),Z7114,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z758,Z4600,Z758,Z758⟩,⟨(R u14 Z1510 14),(R (R Z5637 u32 32) u96 96),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2404,(R Z6630 u104 104),Z2404,Z2404⟩,⟨(R (R (R Z3260 u111 111) u123 123) u128 128),(R Z7251 u104 104),(R (R (R Z3260 u111 111) u123 123) u128 128),(R (R (R Z3260 u111 111) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3594,Z7593,(R u65 Z34 65)⟩,⟨(R u53 Z1038 53),Z5228,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1836 4),(R Z5776 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2670,(R Z6860 u111 111),Z2670,Z2670⟩⟩,⟨⟨Z281,Z3809,Z7764,Z281⟩,⟨Z1182,Z5383,Z1182,Z1182⟩,⟨Z2032,Z6010,Z2032,Z2032⟩,⟨(R u53 Z2809 53),(R Z7010 u104 104),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4421 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1372,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1372,Z1372⟩,⟨Z2278,Z6362,Z2278,Z2278⟩,⟨(R u57 Z3013 57),(R Z7134 u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4662,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1564,(R Z5659 u120 120),Z1564,Z1564⟩,⟨(R u15 Z2421 15),Z6716,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3337,Z7288,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3677,Z7658,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1093,Z5251,Z1093,Z1093⟩,⟨(R u117 Z1900 117),Z5805,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2716,(R Z6898 u111 111),Z2716,Z2716⟩⟩,⟨⟨(R u4 Z346 4),Z3875,(R Z7806 u104 104),(R u4 Z346 4)⟩,⟨(R u57 Z1242 57),(R (R Z5418 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2091 57),Z6126,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2869,Z7042,Z2869,Z2869⟩⟩,⟨⟨(R (R (R u77 Z647 77) u78 78) u79 79),(R (R Z4450 u32 32) u96 96),(R (R (R u77 Z647 77) u78 78) u79 79),(R (R (R u77 Z647 77) u78 78) u79 79)⟩,⟨(R Z1420 u32 32),(R (R (R Z5604 u32 32) u96 96) u120 120),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u77 Z2330 77),Z6454,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨(R (R Z3099 u123 123) u128 128),Z7165,(R (R Z3099 u123 123) u128 128),(R (R Z3099 u123 123) u128 128)⟩⟩,⟨⟨Z897,(R (R Z5075 u32 32) u96 96),Z897,Z897⟩,⟨(R (R Z1602 u79 79) u96 96),Z5691,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u64 Z2473 64),(R Z6742 u104 104),(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3418,(R Z7438 u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3721,Z7695,(R u68 Z166 68)⟩,⟨Z1122,Z5296,Z1122,Z1122⟩,⟨Z1946,(R Z5839 u120 120),Z1946,Z1946⟩,⟨(R u117 Z2737 117),(R Z6940 u104 104),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4142,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1310,Z5455,Z1310,Z1310⟩,⟨Z2160,Z6186,Z2160,Z2160⟩,⟨(R u121 Z2934 121),Z7083,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u14 (R Z676 u13 13) 14),(R Z4500 u120 120),(R u14 (R Z676 u13 13) 14),(R u14 (R Z676 u13 13) 14)⟩,⟨(R Z1471 u13 13),(R (R (R Z5621 u32 32) u96 96) u120 120),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2362,Z6526,Z2362,Z2362⟩,⟨Z3183,Z7217,Z3183,Z3183⟩⟩,⟨⟨Z956,(R (R (R Z5123 u32 32) u96 96) u120 120),Z956,Z956⟩,⟨Z1736,(R Z5716 u106 106),Z1736,Z1736⟩,⟨Z2576,Z6786,Z2576,Z2576⟩,⟨Z3489,Z7459,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3569,(R Z7516 u104 104),(R u65 Z20 65)⟩,⟨(R u68 Z1002 68),Z5177,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1813,(R Z5755 u106 106),Z1813,Z1813⟩,⟨Z2639,Z6839,Z2639,Z2639⟩⟩,⟨⟨Z228,Z3782,Z7743,Z228⟩,⟨Z1162,(R (R Z5349 u32 32) u96 96),Z1162,Z1162⟩,⟨Z1986,Z5958,Z1986,Z1986⟩,⟨(R u53 Z2762 53),(R Z6989 u111 111),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4274 u106 106),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1339,Z5530,Z1339,Z1339⟩,⟨Z2243,Z6315,Z2243,Z2243⟩,⟨(R u121 Z2976 121),Z7119,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u14 Z771 14),Z4612,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u14 Z1520 14),(R (R Z5641 u32 32) u96 96),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u15 Z2408 15),Z6646,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R u64 Z3267 64),Z7255,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3620,(R Z7621 u104 104),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1059 117),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1853 68),(R (R Z5783 u106 106) u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2678,(R (R Z6871 u104 104) u111 111),Z2678,Z2678⟩⟩,⟨⟨Z317,Z3835,(R Z7779 u111 111),Z317⟩,⟨(R Z1207 u32 32),(R Z5393 u120 120),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2040,Z6034,Z2040,Z2040⟩,⟨(R u53 Z2819 53),(R Z7019 u111 111),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4428 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1381,(R (R Z5592 u32 32) u96 96),Z1381,Z1381⟩,⟨(R Z2290 u106 106),Z6382,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u64 Z3057 64),Z7141,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z859,(R Z4696 u120 120),Z859,Z859⟩,⟨Z1568,(R Z5665 u106 106),Z1568,Z1568⟩,⟨(R u64 Z2460 64),Z6722,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3352,(R Z7408 u111 111),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3686,(R Z7667 u104 104),(R u4 Z153 4)⟩,⟨Z1101,Z5261,Z1101,Z1101⟩,⟨(R u117 Z1909 117),(R Z5813 u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2722 53),Z6906,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3879,(R Z7819 u104 104),(R u4 Z353 4)⟩,⟨(R u121 Z1270 121),(R (R Z5432 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2121 121),Z6134,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 Z2879 64),Z7049,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R (R u77 Z651 77) u79 79),(R (R (R Z4456 u32 32) u96 96) u120 120),(R (R u77 Z651 77) u79 79),(R (R u77 Z651 77) u79 79)⟩,⟨Z1430,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1430,Z1430⟩,⟨Z2350,(R Z6470 u104 104),Z2350,Z2350⟩,⟨(R (R Z3103 u123 123) u128 128),Z7190,(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨Z911,Z5095,Z911,Z911⟩,⟨(R u1 Z1663 1),Z5697,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),Z6749,(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,⟨Z3427,Z7444,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3727,Z7707,(R u68 Z170 68)⟩,⟨Z1126,(R Z5309 u120 120),Z1126,Z1126⟩,⟨Z1955,(R Z5849 u120 120),Z1955,Z1955⟩,⟨(R u117 Z2742 117),Z6949,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4166,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1314,Z5498,Z1314,Z1314⟩,⟨Z2194,Z6202,Z2194,Z2194⟩,⟨(R u121 Z2943 121),Z7090,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z712 15),Z4524,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u77 Z1476 77),(R (R Z5625 u32 32) u96 96),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R u14 Z2366 14),(R Z6558 u111 111),(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨(R Z3206 u128 128),Z7228,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z966,Z5127,Z966,Z966⟩,⟨(R Z1760 u106 106),Z5723,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2598,Z6791,Z2598,Z2598⟩,⟨Z3496,Z7470,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3577,(R Z7528 u111 111),(R u65 Z24 65)⟩,⟨(R u68 Z1010 68),(R Z5189 u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1817,(R Z5760 u106 106),Z1817,Z1817⟩,⟨Z2658,(R Z6845 u111 111),Z2658,Z2658⟩⟩,⟨⟨(R u14 Z248 14),Z3789,(R Z7751 u111 111),(R u14 Z248 14)⟩,⟨Z1166,Z5362,Z1166,Z1166⟩,⟨Z2001,Z5978,Z2001,Z2001⟩,⟨(R u117 Z2786 117),Z6996,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z546,(R Z4298 u120 120),Z546,Z546⟩,⟨Z1347,(R Z5549 u106 106),Z1347,Z1347⟩,⟨Z2264,(R Z6326 u104 104),Z2264,Z2264⟩,⟨(R Z2998 u106 106),Z7124,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R Z4633 u120 120),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1544,(R (R Z5645 u32 32) u96 96),Z1544,Z1544⟩,⟨Z2413,(R Z6666 u104 104),Z2413,Z2413⟩,⟨(R u64 Z3275 64),Z7263,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3642,Z7645,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z5241 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1864 68),(R Z5787 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2694,Z6884,Z2694,Z2694⟩⟩,⟨⟨(R Z332 u79 79),Z3841,Z7787,(R Z332 u79 79)⟩,⟨(R Z1229 u96 96),Z5403,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2051,(R Z6078 u104 104),Z2051,Z2051⟩,⟨(R u117 Z2843 117),(R Z7028 u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4438 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1392 u123 123),(R (R Z5596 u32 32) u96 96),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R Z2294 u106 106),Z6406,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u64 Z3070 64),(R Z7149 u111 111),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z879,(R Z4720 u120 120),Z879,Z879⟩,⟨(R u15 Z1572 15),Z5673,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u64 Z2464 64),Z6733,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3359,Z7424,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3694,(R Z7682 u111 111),(R u4 Z157 4)⟩,⟨Z1110,(R Z5274 u106 106),Z1110,Z1110⟩,⟨(R u117 Z1917 117),Z5822,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2726 53),(R Z6911 u104 104),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3883,(R (R Z7834 u104 104) u111 111),(R u68 Z371 68)⟩,⟨(R u121 Z1277 121),(R (R Z5436 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2128 121),Z6149,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2921 57),Z7072,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u14 Z666 14),(R (R Z4462 u32 32) u96 96),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R Z1442 u96 96),(R (R (R Z5612 u32 32) u96 96) u106 106),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2354,Z6486,Z2354,Z2354⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7196 u104 104),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z916,Z5114,Z916,Z916⟩,⟨(R u65 Z1698 65),(R Z5703 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2507,(R Z6758 u104 104),Z2507,Z2507⟩,⟨Z3456,(R Z7450 u111 111),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3735,(R Z7718 u104 104),(R u68 Z174 68)⟩,⟨Z1135,Z5324,Z1135,Z1135⟩,⟨Z1968,(R Z5858 u120 120),Z1968,Z1968⟩,⟨(R u117 Z2748 117),Z6967,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u14 Z459 14),(R (R Z4202 u32 32) u96 96),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1319,(R (R Z5510 u32 32) u96 96),Z1319,Z1319⟩,⟨Z2210,Z6218,Z2210,Z2210⟩,⟨(R u57 Z2947 57),Z7095,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u15 Z722 15),Z4552,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u77 Z1485 77),(R (R Z5629 u32 32) u96 96),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨Z2377,Z6594,Z2377,Z2377⟩,⟨Z3211,(R Z7235 u111 111),Z3211,Z3211⟩⟩,⟨⟨Z970,Z5136,Z970,Z970⟩,⟨(R Z1764 u106 106),Z5730,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2602,Z6797,Z2602,Z2602⟩,⟨Z3531,(R (R Z7476 u104 104) u111 111),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3586,(R Z7561 u111 111),(R u65 Z30 65)⟩,⟨(R u68 Z1016 68),Z5200,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1827 4),(R (R Z5770 u106 106) u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2665 u123 123),Z6852,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R Z275 u78 78),Z3801,Z7759,(R Z275 u78 78)⟩,⟨Z1178,(R Z5373 u106 106),Z1178,Z1178⟩,⟨(R (R Z2025 u104 104) u111 111),Z5994,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R Z2805 u120 120),(R Z7003 u104 104),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4318 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1367,(R Z5582 u120 120),Z1367,Z1367⟩,⟨Z2273,Z6342,Z2273,Z2273⟩,⟨(R u57 Z3003 57),Z7129,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z811,Z4652,Z811,Z811⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R (R Z5649 u32 32) u96 96) u120 120),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u15 Z2417 15),(R Z6690 u111 111),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R u64 (R Z3289 u32 32) 64),(R (R Z7280 u104 104) u111 111),(R u64 (R Z3289 u32 32) 64),(R u64 (R Z3289 u32 32) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3671,(R Z7649 u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1082,(R (R Z5245 u32 32) u96 96),Z1082,Z1082⟩,⟨(R u53 Z1877 53),Z5795,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2707,Z6891,Z2707,Z2707⟩⟩,⟨⟨(R u4 Z339 4),Z3866,Z7792,(R u4 Z339 4)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5413 u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2056,Z6110,Z2056,Z2056⟩,⟨(R u117 Z2847 117),(R Z7034 u111 111),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4444 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1398,(R (R Z5600 u32 32) u96 96),Z1398,Z1398⟩,⟨(R Z2319 u13 13),Z6422,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3092,(R Z7159 u104 104),Z3092,Z3092⟩⟩,⟨⟨Z888,Z4732,Z888,Z888⟩,⟨Z1594,(R Z5683 u120 120),Z1594,Z1594⟩,⟨Z2469,Z6738,Z2469,Z2469⟩,⟨Z3385,(R Z7431 u111 111),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3712,(R Z7691 u104 104),(R u68 Z162 68)⟩,⟨Z1117,(R Z5288 u120 120),Z1117,Z1117⟩,⟨Z1937,(R Z5834 u120 120),Z1937,Z1937⟩,⟨(R u53 Z2731 53),Z6934,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z387,Z3890,Z7844,Z387⟩,⟨Z1299,(R (R Z5441 u32 32) u96 96),Z1299,Z1299⟩,⟨Z2151,(R Z6158 u111 111),Z2151,Z2151⟩,⟨(R u57 Z2928 57),(R Z7076 u104 104),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u14 Z670 14),(R Z4474 u106 106),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R Z1446 u96 96),(R (R (R Z5616 u32 32) u96 96) u106 106),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u14 Z2358 14),(R Z6510 u104 104),(R u14 Z2358 14),(R u14 Z2358 14)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7205,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z938,(R (R Z5118 u32 32) u96 96),Z938,Z938⟩,⟨Z1712,Z5707,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6782,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3464,(R Z7455 u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z206 65) 77),Z3741,(R Z7727 u111 111),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1151,(R (R Z5340 u32 32) u96 96),Z1151,Z1151⟩,⟨(R Z1972 u104 104),Z5862,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u53 Z2754 53),Z6975,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z490 u106 106),Z4226,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1329,(R (R Z5515 u32 32) u96 96),Z1329,Z1329⟩,⟨Z2219,Z6226,Z2219,Z2219⟩,⟨(R u57 Z2951 57),Z7108,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 (R Z728 u13 13) 15),(R (R Z4576 u106 106) u120 120),(R u15 (R Z728 u13 13) 15),(R u15 (R Z728 u13 13) 15)⟩,⟨(R u14 Z1506 14),(R (R Z5633 u32 32) u96 96),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R (R Z2397 u78 78) u106 106),Z6614,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R u64 Z3221 64),(R Z7245 u111 111),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z5153 u106 106) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1788,(R Z5739 u120 120),Z1788,Z1788⟩,⟨Z2608,Z6820,Z2608,Z2608⟩,⟨Z3539,(R Z7483 u111 111),Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3563,Z7508,(R u1 Z15 1)⟩,⟨(R u4 Z989 4),Z5164,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1803,Z5752,Z1803,Z1803⟩,⟨Z2623,Z6827,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z214 65),Z3776,Z7737,(R u65 Z214 65)⟩,⟨Z1158,(R (R Z5345 u32 32) u96 96),Z1158,Z1158⟩,⟨Z1977,(R Z5869 u120 120),Z1977,Z1977⟩,⟨(R u53 Z2759 53),Z6982,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z517,(R (R Z4262 u32 32) u96 96),Z517,Z517⟩,⟨Z1336,(R (R Z5520 u32 32) u96 96),Z1336,Z1336⟩,⟨(R (R Z2240 u111 111) u123 123),Z6310,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨(R u57 Z2956 57),(R Z7115 u111 111),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z4604,(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨(R u14 Z1517 14),(R (R Z5638 u32 32) u96 96),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u15 Z2405 15),Z6634,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R (R Z3263 u111 111) u123 123),Z7252,(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3595,(R Z7594 u111 111),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1053 117),Z5233,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1837 4),(R (R Z5779 u106 106) u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2671,Z6861,Z2671,Z2671⟩⟩,⟨⟨(R u15 Z290 15),Z3823,Z7772,(R u15 Z290 15)⟩,⟨Z1186,(R Z5386 u120 120),Z1186,Z1186⟩,⟨Z2033,Z6014,Z2033,Z2033⟩,⟨(R u53 Z2810 53),(R Z7013 u111 111),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4422 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1373,(R (R Z5589 u32 32) u96 96),Z1373,Z1373⟩,⟨Z2285,Z6370,Z2285,Z2285⟩,⟨(R u57 Z3014 57),Z7135,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4680 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u15 Z1565 15),Z5662,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2454,Z6719,Z2454,Z2454⟩,⟨Z3339,(R Z7290 u111 111),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3682,(R Z7661 u104 104),(R u4 Z147 4)⟩,⟨Z1097,(R Z5254 u120 120),Z1097,Z1097⟩,⟨(R u117 Z1903 117),(R Z5807 u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2717 u120 120),Z6902,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u4 Z347 4),Z3876,Z7810,(R u4 Z347 4)⟩,⟨(R u57 Z1248 57),Z5424,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2093 57),Z6127,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u64 Z2876 64),Z7043,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R (R (R u77 Z648 77) u78 78) u79 79),(R (R (R Z4453 u32 32) u96 96) u120 120),(R (R (R u77 Z648 77) u78 78) u79 79),(R (R (R u77 Z648 77) u78 78) u79 79)⟩,⟨Z1423,(R (R Z5605 u32 32) u96 96),Z1423,Z1423⟩,⟨(R Z2342 u111 111),Z6456,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R (R Z3100 u123 123) u128 128),(R Z7167 u111 111),(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩⟩,⟨⟨Z899,(R Z5084 u120 120),Z899,Z899⟩,⟨(R (R Z1603 u79 79) u96 96),Z5692,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u64 Z2474 64),Z6744,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3420,Z7439,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3722,Z7700,(R u68 Z167 68)⟩,⟨Z1123,Z5297,Z1123,Z1123⟩,⟨Z1948,Z5842,Z1948,Z1948⟩,⟨(R u117 Z2738 117),Z6942,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4150 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1311,Z5463,Z1311,Z1311⟩,⟨Z2161,Z6190,Z2161,Z2161⟩,⟨(R u121 Z2939 121),Z7085,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u14 (R Z677 u13 13) 14),Z4502,(R u14 (R Z677 u13 13) 14),(R u14 (R Z677 u13 13) 14)⟩,⟨(R Z1472 u13 13),(R (R Z5622 u32 32) u96 96),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R u14 Z2363 14),Z6538,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨Z3203,(R Z7221 u104 104),Z3203,Z3203⟩⟩,⟨⟨Z958,(R (R Z5124 u32 32) u96 96),Z958,Z958⟩,⟨Z1738,Z5718,Z1738,Z1738⟩,⟨Z2581,(R Z6787 u104 104),Z2581,Z2581⟩,⟨Z3491,(R Z7462 u104 104),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3570,Z7522,(R u65 Z21 65)⟩,⟨(R u68 Z1004 68),(R Z5179 u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1814,(R Z5756 u106 106),Z1814,Z1814⟩,⟨Z2645,Z6840,Z2645,Z2645⟩⟩,⟨⟨(R u14 Z237 14),Z3784,Z7744,(R u14 Z237 14)⟩,⟨Z1163,(R (R Z5350 u32 32) u96 96),Z1163,Z1163⟩,⟨Z1995,Z5962,Z1995,Z1995⟩,⟨(R u53 Z2763 53),Z6990,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z541 u79 79),Z4286,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1340,Z5535,Z1340,Z1340⟩,⟨Z2245,Z6316,Z2245,Z2245⟩,⟨(R u121 Z2977 121),Z7120,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u14 Z773 14),Z4613,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1531,(R (R Z5642 u32 32) u96 96),Z1531,Z1531⟩,⟨(R u15 Z2410 15),(R Z6654 u104 104),(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R u64 Z3269 64),(R Z7259 u104 104),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3632,Z7633,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z5238 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1854 68),(R (R Z5784 u106 106) u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2679,(R Z6872 u104 104),Z2679,Z2679⟩⟩,⟨⟨(R Z328 u79 79),Z3837,(R Z7782 u104 104),(R Z328 u79 79)⟩,⟨(R Z1208 u32 32),Z5396,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2044,Z6042,Z2044,Z2044⟩,⟨(R u53 Z2820 53),(R Z7023 u104 104),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1389 u123 123),(R (R Z5593 u32 32) u96 96),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R Z2291 u106 106),(R Z6390 u111 111),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u64 Z3058 64),(R Z7142 u111 111),(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨Z864,(R Z4714 u120 120),Z864,Z864⟩,⟨(R u15 Z1569 15),(R (R Z5668 u106 106) u120 120),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2461,(R Z6725 u104 104),Z2461,Z2461⟩,⟨Z3353,Z7412,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3689,(R Z7670 u111 111),(R u4 Z154 4)⟩,⟨Z1102,Z5263,Z1102,Z1102⟩,⟨(R u117 Z1911 117),Z5814,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2723 53),Z6907,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3880,(R Z7824 u111 111),(R u68 Z361 68)⟩,⟨(R u121 Z1271 121),(R (R (R Z5433 u32 32) u96 96) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2123 121),Z6138,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2916 57),(R Z7050 u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u14 Z663 14),(R (R Z4457 u32 32) u96 96),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1435,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1435,Z1435⟩,⟨Z2351,Z6474,Z2351,Z2351⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7191,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z913,Z5101,Z913,Z913⟩,⟨(R u65 Z1689 65),(R Z5698 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2503 u111 111) u128 128),Z6752,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3428,Z7445,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3729,Z7708,(R u68 Z171 68)⟩,⟨Z1127,Z5310,Z1127,Z1127⟩,⟨Z1957,Z5850,Z1957,Z1957⟩,⟨(R u117 Z2744 117),(R Z6953 u104 104),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z4178,(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1315,(R Z5505 u120 120),Z1315,Z1315⟩,⟨Z2196,Z6206,Z2196,Z2196⟩,⟨(R u121 Z2944 121),Z7091,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z713 15),Z4528,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1478,(R (R Z5626 u32 32) u96 96),Z1478,Z1478⟩,⟨(R u14 Z2367 14),Z6562,(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨(R Z3207 u128 128),Z7229,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z967,Z5129,Z967,Z967⟩,⟨Z1761,Z5724,Z1761,Z1761⟩,⟨Z2599,Z6794,Z2599,Z2599⟩,⟨Z3498,(R Z7471 u111 111),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3581,Z7535,(R u65 Z25 65)⟩,⟨(R u68 Z1012 68),Z5192,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1818,(R Z5761 u106 106),Z1818,Z1818⟩,⟨(R Z2660 u123 123),Z6846,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z251,Z3791,(R Z7754 u104 104),Z251⟩,⟨Z1172,Z5364,Z1172,Z1172⟩,⟨Z2003,Z5982,Z2003,Z2003⟩,⟨(R u117 Z2787 117),Z6997,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4302,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1349,(R Z5555 u120 120),Z1349,Z1349⟩,⟨Z2266,Z6330,Z2266,Z2266⟩,⟨(R u57 Z3000 57),(R Z7125 u111 111),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R Z4635 u120 120),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5646 u32 32) u96 96),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u15 Z2414 15),Z6674,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R u64 Z3276 64),Z7268,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3644,(R Z7646 u104 104),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z5242 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1865 u104 104),(R Z5788 u106 106),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2696,Z6886,Z2696,Z2696⟩⟩,⟨⟨(R Z333 u79 79),Z3854,(R Z7788 u111 111),(R Z333 u79 79)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5404 u120 120),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2052,Z6086,Z2052,Z2052⟩,⟨(R u117 Z2844 117),Z7029,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4441 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1393 u123 123),(R (R Z5597 u32 32) u96 96),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2295,Z6410,Z2295,Z2295⟩,⟨(R u64 Z3071 64),Z7150,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z882,Z4724,Z882,Z882⟩,⟨(R u15 Z1573 15),(R Z5676 u120 120),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u64 Z2466 64),Z6734,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3375,Z7425,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3696,Z7683,(R u4 Z158 4)⟩,⟨Z1113,(R Z5275 u106 106),Z1113,Z1113⟩,⟨Z1924,(R Z5824 u120 120),Z1924,Z1924⟩,⟨(R u53 Z2727 53),Z6913,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3884,(R (R Z7837 u104 104) u111 111),(R u68 Z372 68)⟩,⟨(R u121 Z1279 121),(R (R Z5438 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2131 u106 106),Z6150,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2922 57),Z7073,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u14 Z667 14),(R (R Z4464 u32 32) u96 96),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R Z1443 u96 96),(R (R (R (R Z5613 u32 32) u96 96) u106 106) u120 120),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u14 Z2355 14),Z6493,(R u14 Z2355 14),(R u14 Z2355 14)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7198,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z917,(R (R Z5115 u32 32) u96 96),Z917,Z917⟩,⟨(R u65 Z1700 65),(R Z5704 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6760,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3458,Z7451,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z175,Z3737,(R (R Z7720 u104 104) u111 111),Z175⟩,⟨Z1141,(R (R Z5327 u32 32) u96 96),Z1141,Z1141⟩,⟨Z1969,(R Z5859 u120 120),Z1969,Z1969⟩,⟨(R u117 Z2751 117),(R Z6968 u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z464,Z4206,Z464,Z464⟩,⟨Z1325,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1325,Z1325⟩,⟨Z2212,Z6220,Z2212,Z2212⟩,⟨(R u57 Z2948 57),Z7096,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u15 Z723 15),(R Z4562 u106 106),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u77 Z1487 77),(R (R Z5630 u32 32) u96 96),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨Z2382,Z6602,Z2382,Z2382⟩,⟨(R u64 Z3216 64),Z7236,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u4 Z973 4),Z5141,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1765,Z5731,Z1765,Z1765⟩,⟨Z2604,Z6802,Z2604,Z2604⟩,⟨Z3533,(R Z7477 u104 104),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3589,Z7568,(R u65 Z31 65)⟩,⟨Z1023,(R (R Z5209 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u4 Z1828 4),(R Z5772 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2666,(R Z6853 u111 111),Z2666,Z2666⟩⟩,⟨⟨(R Z276 u78 78),Z3803,(R Z7760 u111 111),(R Z276 u78 78)⟩,⟨Z1179,(R (R Z5378 u106 106) u120 120),Z1179,Z1179⟩,⟨(R (R Z2027 u104 104) u111 111),Z5998,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z2806,Z7005,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4320 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1368,(R Z5583 u120 120),Z1368,Z1368⟩,⟨Z2274,Z6350,Z2274,Z2274⟩,⟨(R u57 Z3010 57),(R Z7131 u104 104),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4656,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1551 u78 78),(R (R Z5650 u32 32) u96 96),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2418,Z6694,Z2418,Z2418⟩,⟨Z3317,(R Z7281 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3672,Z7650,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1087,(R (R Z5246 u32 32) u96 96),Z1087,Z1087⟩,⟨(R u53 Z1879 53),(R Z5798 u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2713 u120 120),Z6892,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u4 Z340 4),Z3868,(R Z7797 u104 104),(R u4 Z340 4)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5414 u120 120),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2083,Z6114,Z2083,Z2083⟩,⟨(R u117 Z2848 117),Z7038,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u77 Z644 77),(R (R Z4446 u32 32) u96 96),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨(R Z1415 u32 32),(R (R Z5601 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2320 u13 13),(R Z6426 u104 104),(R Z2320 u13 13),(R Z2320 u13 13)⟩,⟨Z3093,(R (R Z7160 u104 104) u111 111),Z3093,Z3093⟩⟩,⟨⟨Z890,(R (R Z5060 u32 32) u96 96),Z890,Z890⟩,⟨Z1597,Z5685,Z1597,Z1597⟩,⟨(R u64 Z2470 64),Z6739,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3412,Z7432,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3713,Z7692,(R u68 Z163 68)⟩,⟨Z1118,Z5289,Z1118,Z1118⟩,⟨Z1939,Z5836,Z1939,Z1939⟩,⟨(R u53 Z2732 53),Z6935,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z389 1),Z4122,(R Z7846 u111 111),(R u1 Z389 1)⟩,⟨Z1300,(R (R Z5442 u32 32) u96 96),Z1300,Z1300⟩,⟨Z2154,Z6162,Z2154,Z2154⟩,⟨(R u57 Z2929 57),Z7078,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u14 Z671 14),Z4488,(R u14 Z671 14),(R u14 Z671 14)⟩,⟨Z1447,(R (R Z5617 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2359,Z6514,Z2359,Z2359⟩,⟨Z3158,Z7206,Z3158,Z3158⟩⟩,⟨⟨Z941,(R (R Z5119 u32 32) u96 96),Z941,Z941⟩,⟨Z1718,(R Z5708 u106 106),Z1718,Z1718⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6783,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3465,Z7456,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3756,(R Z7730 u111 111),(R u65 Z207 65)⟩,⟨Z1153,(R (R Z5341 u32 32) u96 96),Z1153,Z1153⟩,⟨(R Z1973 u104 104),(R Z5864 u120 120),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u53 Z2755 53),(R Z6976 u104 104),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4238 u120 120),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1330,(R (R Z5516 u32 32) u96 96),Z1330,Z1330⟩,⟨Z2224,Z6294,Z2224,Z2224⟩,⟨(R u57 Z2952 57),Z7109,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u15 (R Z729 u13 13) 15),(R Z4578 u106 106),(R u15 (R Z729 u13 13) 15),(R u15 (R Z729 u13 13) 15)⟩,⟨Z1507,(R (R (R Z5634 u32 32) u96 96) u120 120),Z1507,Z1507⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z6618 u111 111),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3237,Z7248,Z3237,Z3237⟩⟩,⟨⟨(R u4 Z982 4),(R Z5154 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1789,(R Z5748 u120 120),Z1789,Z1789⟩,⟨Z2609,Z6821,Z2609,Z2609⟩,⟨Z3540,(R Z7486 u111 111),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3566,(R Z7509 u111 111),(R u1 Z17 1)⟩,⟨(R u4 Z990 4),(R Z5168 u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1805,(R Z5753 u106 106),Z1805,Z1805⟩,⟨Z2634,Z6829,Z2634,Z2634⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),Z3778,(R Z7738 u111 111),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1160,(R (R Z5346 u32 32) u96 96),Z1160,Z1160⟩,⟨Z1982,(R Z5871 u120 120),Z1982,Z1982⟩,⟨(R u53 Z2760 53),Z6985,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z523,(R (R Z4264 u32 32) u96 96),Z523,Z523⟩,⟨Z1337,Z5521,Z1337,Z1337⟩,⟨(R (R Z2241 u111 111) u123 123),Z6313,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨(R u121 Z2973 121),Z7116,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),(R Z4608 u120 120),(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨Z1518,(R (R (R Z5639 u32 32) u96 96) u120 120),Z1518,Z1518⟩,⟨Z2406,Z6638,Z2406,Z2406⟩,⟨(R u64 Z3265 64),Z7253,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3596,(R Z7602 u111 111),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1056 117),(R (R Z5235 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1838 4),(R Z5780 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2672,Z6865,Z2672,Z2672⟩⟩,⟨⟨(R u15 Z301 15),Z3830,(R Z7773 u111 111),(R u15 Z301 15)⟩,⟨Z1198,Z5387,Z1198,Z1198⟩,⟨Z2036,(R Z6018 u111 111),Z2036,Z2036⟩,⟨(R u53 Z2817 53),Z7014,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4423 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1375,(R (R Z5590 u32 32) u96 96),Z1375,Z1375⟩,⟨Z2287,Z6374,Z2287,Z2287⟩,⟨(R u57 Z3015 57),Z7137,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4682,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1566,(R Z5663 u106 106),Z1566,Z1566⟩,⟨(R u64 Z2457 64),Z6720,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3341,Z7402,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3683,Z7663,(R u4 Z151 4)⟩,⟨Z1098,Z5257,Z1098,Z1098⟩,⟨(R u117 Z1905 117),Z5809,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2718 u120 120),Z6904,(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨(R u4 Z351 4),Z3877,(R Z7812 u111 111),(R u4 Z351 4)⟩,⟨(R u121 Z1265 121),Z5430,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2095 57),Z6130,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 Z2877 64),Z7044,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R (R (R u77 Z649 77) u78 78) u79 79),(R (R (R Z4454 u32 32) u96 96) u120 120),(R (R (R u77 Z649 77) u78 78) u79 79),(R (R (R u77 Z649 77) u78 78) u79 79)⟩,⟨Z1424,(R (R Z5606 u32 32) u96 96),Z1424,Z1424⟩,⟨Z2348,Z6458,Z2348,Z2348⟩,⟨(R (R Z3101 u123 123) u128 128),Z7168,(R (R Z3101 u123 123) u128 128),(R (R Z3101 u123 123) u128 128)⟩⟩,⟨⟨Z901,Z5087,Z901,Z901⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5694 u120 120),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2476,(R Z6745 u111 111),Z2476,Z2476⟩,⟨Z3422,Z7440,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3725,(R Z7702 u111 111),(R u68 Z168 68)⟩,⟨Z1124,(R Z5307 u120 120),Z1124,Z1124⟩,⟨Z1949,(R Z5843 u120 120),Z1949,Z1949⟩,⟨(R u117 Z2740 117),(R Z6943 u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z4158,(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1312,Z5480,Z1312,Z1312⟩,⟨Z2162,Z6194,Z2162,Z2162⟩,⟨(R u121 Z2940 121),Z7087,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z710 15),Z4512,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R Z1473 u13 13),(R (R Z5623 u32 32) u96 96),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R u14 Z2364 14),(R Z6546 u104 104),(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨Z3204,Z7223,Z3204,Z3204⟩⟩,⟨⟨Z961,(R (R Z5125 u32 32) u96 96),Z961,Z961⟩,⟨Z1744,Z5719,Z1744,Z1744⟩,⟨Z2582,Z6789,Z2582,Z2582⟩,⟨Z3493,Z7464,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,(R Z7525 u104 104),(R u65 Z22 65)⟩,⟨(R u68 Z1006 68),Z5184,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1815,(R (R Z5757 u106 106) u120 120),Z1815,Z1815⟩,⟨Z2646,(R Z6842 u104 104),Z2646,Z2646⟩⟩,⟨⟨(R u14 Z242 14),Z3786,(R Z7745 u111 111),(R u14 Z242 14)⟩,⟨Z1164,(R (R Z5351 u32 32) u96 96),Z1164,Z1164⟩,⟨Z1998,Z5970,Z1998,Z1998⟩,⟨(R u117 Z2784 117),Z6992,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z544 u79 79),Z4290,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1341,Z5540,Z1341,Z1341⟩,⟨Z2248,Z6318,Z2248,Z2248⟩,⟨(R u121 Z2979 121),(R Z7122 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4616,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1533,(R (R (R Z5643 u32 32) u96 96) u120 120),Z1533,Z1533⟩,⟨(R u15 Z2411 15),(R Z6658 u104 104),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R u64 Z3270 64),Z7261,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3633,Z7643,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1064 117),(R (R Z5239 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1859 68),(R (R Z5785 u106 106) u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2680,(R Z6875 u111 111),Z2680,Z2680⟩⟩,⟨⟨(R Z329 u79 79),Z3839,(R Z7783 u104 104),(R Z329 u79 79)⟩,⟨Z1209,(R Z5399 u120 120),Z1209,Z1209⟩,⟨Z2046,Z6054,Z2046,Z2046⟩,⟨(R u53 Z2821 53),(R (R Z7024 u104 104) u111 111),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1390 u123 123),(R (R (R Z5594 u32 32) u96 96) u120 120),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R Z2292 u106 106),Z6394,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3062,Z7143,Z3062,Z3062⟩⟩,⟨⟨Z871,(R Z4716 u120 120),Z871,Z871⟩,⟨(R u15 Z1570 15),(R Z5669 u106 106),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u64 Z2462 64),Z6727,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3355,Z7414,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3691,(R Z7674 u104 104),(R u4 Z155 4)⟩,⟨Z1104,(R Z5264 u120 120),Z1104,Z1104⟩,⟨(R u117 Z1913 117),Z5816,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2724 53),Z6908,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3881,(R Z7827 u111 111),(R u68 Z365 68)⟩,⟨(R u121 Z1274 121),(R (R Z5434 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2125 121),Z6142,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2917 57),Z7070,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u14 Z664 14),(R (R Z4458 u32 32) u96 96),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1436,(R (R (R Z5610 u32 32) u96 96) u106 106),Z1436,Z1436⟩,⟨(R u14 Z2352 14),(R Z6481 u111 111),(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7192,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z914,(R (R Z5102 u32 32) u96 96),Z914,Z914⟩,⟨(R u65 Z1692 65),Z5699,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),Z6754,(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩,⟨Z3430,(R Z7447 u104 104),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3732,(R Z7712 u104 104),(R u68 Z172 68)⟩,⟨Z1128,Z5313,Z1128,Z1128⟩,⟨Z1959,Z5855,Z1959,Z1959⟩,⟨(R u117 Z2745 117),Z6964,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z4182,(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1316,Z5508,Z1316,Z1316⟩,⟨Z2198,(R Z6210 u104 104),Z2198,Z2198⟩,⟨(R (R u121 Z2945 121) u123 123),(R Z7092 u111 111),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u15 Z714 15),(R Z4539 u120 120),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u77 Z1479 77),(R (R Z5627 u32 32) u96 96),(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨(R u14 Z2368 14),Z6570,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨(R Z3208 u128 128),(R Z7232 u104 104),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z968,Z5133,Z968,Z968⟩,⟨(R Z1762 u106 106),Z5725,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2600,Z6795,Z2600,Z2600⟩,⟨Z3527,(R Z7474 u104 104),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3582,Z7542,(R u65 Z28 65)⟩,⟨(R u68 Z1013 68),Z5193,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1822 4),(R (R Z5764 u106 106) u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2661 u123 123),Z6848,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z264,Z3792,(R (R Z7756 u104 104) u111 111),Z264⟩,⟨Z1176,Z5365,Z1176,Z1176⟩,⟨Z2016,Z5986,Z2016,Z2016⟩,⟨(R u117 Z2788 117),(R Z6998 u111 111),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4309,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1358,Z5558,Z1358,Z1358⟩,⟨Z2267,Z6334,Z2267,Z2267⟩,⟨(R u57 Z3001 57),Z7126,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4638,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R Z1548 u96 96),(R (R (R Z5647 u32 32) u96 96) u120 120),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2415,(R Z6678 u111 111),Z2415,Z2415⟩,⟨(R u64 Z3278 64),(R Z7275 u111 111),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3647,Z7647,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1076,(R (R (R Z5243 u32 32) u96 96) u120 120),Z1076,Z1076⟩,⟨Z1871,(R Z5792 u120 120),Z1871,Z1871⟩,⟨Z2701,Z6889,Z2701,Z2701⟩⟩,⟨⟨Z334,Z3861,Z7789,Z334⟩,⟨(R Z1231 u120 120),Z5407,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2054,(R Z6090 u111 111),Z2054,Z2054⟩,⟨(R u117 Z2845 117),(R Z7031 u111 111),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4442 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1394,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1394,Z1394⟩,⟨Z2316,Z6414,Z2316,Z2316⟩,⟨Z3072,Z7154,Z3072,Z3072⟩⟩,⟨⟨Z885,Z4726,Z885,Z885⟩,⟨Z1590,Z5677,Z1590,Z1590⟩,⟨Z2467,Z6736,Z2467,Z2467⟩,⟨Z3380,(R Z7428 u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3707,(R Z7685 u111 111),(R u68 Z160 68)⟩,⟨Z1114,(R Z5281 u120 120),Z1114,Z1114⟩,⟨Z1928,Z5827,Z1928,Z1928⟩,⟨(R u53 Z2728 53),(R Z6914 u111 111),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3885,(R Z7838 u104 104),(R u68 Z377 68)⟩,⟨(R u121 Z1280 121),(R (R (R Z5439 u32 32) u96 96) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2147,Z6154,Z2147,Z2147⟩,⟨(R u57 Z2926 57),Z7074,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u14 Z668 14),(R (R Z4466 u32 32) u96 96),(R u14 Z668 14),(R u14 Z668 14)⟩,⟨Z1444,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1444,Z1444⟩,⟨Z2356,Z6494,Z2356,Z2356⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7199 u111 111),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z926,(R (R Z5116 u32 32) u96 96),Z926,Z926⟩,⟨(R u65 Z1703 65),Z5705,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6761 u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3460,Z7453,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3738,Z7723,(R u1 Z176 1)⟩,⟨Z1146,(R Z5336 u120 120),Z1146,Z1146⟩,⟨Z1970,Z5860,Z1970,Z1970⟩,⟨(R u117 Z2752 117),Z6972,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4214 u106 106),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1326,(R (R Z5512 u32 32) u96 96),Z1326,Z1326⟩,⟨Z2215,(R Z6221 u111 111),Z2215,Z2215⟩,⟨(R u57 Z2949 57),Z7098,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u15 Z724 15),(R Z4564 u106 106),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1495,(R (R Z5631 u32 32) u96 96),Z1495,Z1495⟩,⟨Z2388,(R Z6606 u104 104),Z2388,Z2388⟩,⟨(R u64 Z3218 64),Z7238,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨(R u4 Z976 4),(R Z5144 u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1782,(R Z5734 u120 120),Z1782,Z1782⟩,⟨Z2606,(R Z6803 u111 111),Z2606,Z2606⟩,⟨Z3534,Z7479,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3591,Z7576,(R u65 Z32 65)⟩,⟨(R u53 Z1027 53),Z5215,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1831 4),(R Z5773 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2667,Z6854,Z2667,Z2667⟩⟩,⟨⟨(R Z279 u78 78),Z3806,Z7761,(R Z279 u78 78)⟩,⟨Z1180,(R Z5379 u106 106),Z1180,Z1180⟩,⟨(R (R Z2028 u104 104) u111 111),Z6002,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u53 Z2807 53),(R Z7006 u111 111),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4356 u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1369,Z5586,Z1369,Z1369⟩,⟨Z2275,Z6354,Z2275,Z2275⟩,⟨(R u57 Z3011 57),Z7132,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4658 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5651 u32 32) u96 96),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u15 Z2419 15),(R Z6702 u111 111),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3331,Z7283,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3674,Z7656,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1088,Z5247,Z1088,Z1088⟩,⟨(R u53 Z1881 53),Z5801,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R Z2714 u120 120),(R Z6895 u104 104),(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨(R u4 Z341 4),Z3873,(R Z7800 u111 111),(R u4 Z341 4)⟩,⟨Z1235,Z5416,Z1235,Z1235⟩,⟨(R u57 Z2086 57),Z6122,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2857 u120 120),Z7040,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u77 Z645 77),(R (R Z4447 u32 32) u96 96),(R u77 Z645 77),(R u77 Z645 77)⟩,⟨Z1418,(R (R Z5602 u32 32) u96 96),Z1418,Z1418⟩,⟨(R Z2321 u13 13),Z6442,(R Z2321 u13 13),(R Z2321 u13 13)⟩,⟨Z3094,(R Z7161 u104 104),Z3094,Z3094⟩⟩,⟨⟨Z891,Z5065,Z891,Z891⟩,⟨(R (R Z1600 u79 79) u96 96),Z5686,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u64 Z2471 64),Z6740,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3413,Z7434,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3718,Z7693,(R u68 Z164 68)⟩,⟨Z1119,(R Z5294 u120 120),Z1119,Z1119⟩,⟨Z1942,Z5837,Z1942,Z1942⟩,⟨(R u53 Z2735 53),Z6936,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4126,(R Z7849 u111 111),(R u65 Z415 65)⟩,⟨Z1302,Z5447,Z1302,Z1302⟩,⟨Z2157,Z6174,Z2157,Z2157⟩,⟨(R u121 Z2932 121),(R Z7079 u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u14 Z672 14),Z4490,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1469,(R (R Z5618 u32 32) u96 96),Z1469,Z1469⟩,⟨Z2360,Z6517,Z2360,Z2360⟩,⟨(R u64 Z3171 64),Z7211,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z950,(R (R Z5120 u32 32) u96 96),Z950,Z950⟩,⟨Z1729,(R (R Z5713 u106 106) u120 120),Z1729,Z1729⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6784,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3467,Z7457,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3760,Z7733,(R u65 Z208 65)⟩,⟨Z1154,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1154,Z1154⟩,⟨(R Z1974 u104 104),Z5866,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u53 Z2756 53),Z6978,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4240 u120 120),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1331,(R (R (R Z5517 u32 32) u96 96) u120 120),Z1331,Z1331⟩,⟨(R (R Z2236 u111 111) u123 123),Z6298,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨(R u57 Z2953 57),Z7110,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 Z730 15),Z4592,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u14 Z1508 14),(R (R Z5635 u32 32) u96 96),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6622,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R (R (R Z3258 u111 111) u123 123) u128 128),Z7249,(R (R (R Z3258 u111 111) u123 123) u128 128),(R (R (R Z3258 u111 111) u123 123) u128 128)⟩⟩,⟨⟨(R u4 Z984 4),Z5158,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1790,(R Z5749 u120 120),Z1790,Z1790⟩,⟨Z2610,(R Z6823 u104 104),Z2610,Z2610⟩,⟨Z3542,Z7501,Z3542,Z3542⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32420 ok32420)
