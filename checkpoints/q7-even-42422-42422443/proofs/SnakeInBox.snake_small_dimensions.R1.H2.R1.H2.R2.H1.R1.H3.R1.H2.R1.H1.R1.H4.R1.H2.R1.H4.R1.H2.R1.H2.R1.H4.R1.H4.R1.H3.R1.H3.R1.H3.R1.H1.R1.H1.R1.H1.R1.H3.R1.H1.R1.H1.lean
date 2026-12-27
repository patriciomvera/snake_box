import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s17744 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 139651667968076) (lf 155659) (lf 155659)) (node (lf 1450033) (lf 855780692532379696) (lf 1450033) (lf 1450033)) (lf 104576584825608357357961290) (lf 3244303)) (node (node (lf 1204243) (lf 124809066479704) (lf 1204243) (lf 1204243)) (lf 1116994424628740264) (lf 53332287299617) (lf 3473755)) (node (node (lf 10478164998020239933452) (lf 1044959922884509788) (lf 10478164998020239933452) (lf 10478164998020239933452)) (lf 125358017388738) (lf 1941707) (lf 100067235512366)) (node (node (lf 7046766631) (lf 1044923084413141024) (lf 7046766631) (lf 7046766631)) (lf 52232104501263) (lf 8121147495) (lf 8265069188806141919290))) (node (node (node (lf 1384601) (lf 9372062995410194464846) (lf 1384601) (lf 1384601)) (node (lf 3691405331) (lf 972881979425620030) (lf 3691405331) (lf 3691405331)) (lf 6510321755) (lf 3457325)) (node (node (lf 12080840853) (lf 1022435873004388378) (lf 12080840853) (lf 12080840853)) (lf 9224227824150620029082) (lf 107598678076771388835266596) (lf 3391859)) (node (node (lf 104463940632718) (lf 6936714439023520940044) (lf 104463940632718) (lf 104463940632718)) (lf 1035945575462789314) (lf 8389500973) (lf 9371873826633658515502)) (node (node (lf 3154485291) (lf 972880883537870908) (lf 3154485291) (lf 3154485291)) (lf 6107619411) (lf 136904835801273) (lf 123159127523406))) (node (node (node (lf 95117487743115) (lf 139653278580836) (lf 95117487743115) (lf 95117487743115)) (lf 103915996995749) (lf 123709890977997) (lf 3277119)) (node (node (lf 5972959257) (lf 1022418281623388198) (lf 5972959257) (lf 5972959257)) (lf 103916332548268) (lf 1071984270166999238) (lf 3408255)) (node (node (lf 55528894341157) (lf 7969669057857863204878) (lf 55528894341157) (lf 55528894341157)) (lf 5167996995) (lf 17114718439) (lf 126455917625396)) (node (node (lf 90673421238057828838834188) (lf 8117414151631694954518) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 103367511432038939215151174) (lf 114852565098911132447113276) (lf 136354072559706))) (node (node (node (lf 1187857) (lf 1044959917515800588) (lf 1187857) (lf 1187857)) (lf 105015642841239) (lf 69825364451407) (lf 3391829)) (node (node (lf 14698111123) (lf 1022425980218163268) (lf 14698111123) (lf 14698111123)) (lf 17114325175) (lf 9150634525732254580904) (lf 117659287601196)) (node (node (lf 100617059377319) (lf 846759203250339862) (lf 100617059377319) (lf 100617059377319)) (lf 51132727140365) (lf 2056419) (lf 119858981978166)) (node (node (lf 1433647) (lf 7969849211738563002400) (lf 1433647) (lf 1433647)) (lf 103972048137830297584074776) (lf 8523849825) (lf 139653412798566)))) (node (node (node (node (lf 1204363) (lf 117661569302606) (lf 1204363) (lf 1204363)) (node (lf 97318524526761) (lf 1044936275599802424) (lf 97318524526761) (lf 97318524526761)) (lf 104576584825607806998102042) (lf 3326231)) (node (node (lf 12013707411) (lf 127558583746664) (lf 12013707411) (lf 12013707411)) (lf 1531963) (lf 15101296856) (lf 3424613)) (node (node (lf 12819112091) (lf 720657313635237900) (lf 12819112091) (lf 12819112091)) (lf 56630687948871) (lf 1958091) (lf 117659421818926)) (node (node (lf 7046832169) (lf 855775198598119462) (lf 7046832169) (lf 7046832169)) (lf 1071970524325265550) (lf 8523800663) (lf 113263388508236))) (node (node (node (lf 1812062219) (lf 9371927891819419615318) (lf 1812062219) (lf 1812062219)) (node (lf 12148170899) (lf 107758448410692) (lf 12148170899) (lf 12148170899)) (lf 68725718605901) (lf 3260721)) (node (node (lf 118207768879251) (lf 1022407286104293408) (lf 118207768879251) (lf 118207768879251)) (lf 1548349) (lf 8707908163813707907236) (lf 3252619)) (node (node (lf 15100813457) (lf 8117450174931155845132) (lf 15100813457) (lf 15100813457)) (lf 5436416071) (lf 15906676909) (lf 9371954891426951331886)) (node (node (lf 11611234467) (lf 891817189756682302) (lf 11611234467) (lf 11611234467)) (lf 14698569923) (lf 136904768684216) (lf 139651802185806))) (node (node (node (lf 112159850864778) (lf 1022399588180606988) (lf 112159850864778) (lf 112159850864778)) (lf 846777897163571364) (lf 123160135155916) (lf 3342663)) (node (node (lf 14563877015) (lf 124806381568048) (lf 14563877015) (lf 14563877015)) (lf 1564735) (lf 1908841) (lf 3539327)) (node (node (lf 99517413531813) (lf 792711606051405838) (lf 99517413531813) (lf 99517413531813)) (lf 6107521091) (lf 17114718383) (lf 7896134304032744914996)) (node (node (lf 103915728511141) (lf 8560136011600552755226) (lf 103915728511141) (lf 103915728511141)) (lf 119311441748119) (lf 139104999932092) (lf 126458870415456))) (node (node (node (lf 2214731789) (lf 1022435872199081998) (lf 2214731789) (lf 2214731789)) (lf 855785096552431766) (lf 6510338141) (lf 3539285)) (node (node (lf 981886983751221386) (lf 124807723860036) (lf 981886983751221386) (lf 981886983751221386)) (lf 14161584323) (lf 1007725) (lf 126455380754476)) (node (node (lf 127005338427555) (lf 846761402273595418) (lf 127005338427555) (lf 127005338427555)) (lf 100344827939107644646129676) (lf 1859763) (lf 138550679928886)) (node (node (lf 34637770711055) (lf 87967239110688) (lf 34637770711055) (lf 34637770711055)) (lf 136903762043081) (lf 3162371) (lf 138555109113976)))) (node (node (node (node (lf 1597587) (lf 8265123242996786741326) (lf 1597587) (lf 1597587)) (node (lf 97318457376912) (lf 8560181066288524214332) (lf 97318457376912) (lf 97318457376912)) (lf 1126020867820241098) (lf 3178785)) (node (node (lf 14161207443) (lf 124804636852246) (lf 14161207443) (lf 14161207443)) (lf 94905178115550791936065562) (lf 843875) (lf 3424615)) (node (node (lf 12819062935) (lf 855765302456598540) (lf 12819062935) (lf 12819062935)) (lf 127007486189767) (lf 2056395) (lf 126455514972206)) (node (node (lf 12416524455) (lf 891809493175287856) (lf 12416524455) (lf 12416524455)) (lf 53331750412365) (lf 7986667575) (lf 125358016593996))) (node (node (node (lf 13624254603) (lf 9298194958719975735382) (lf 13624254603) (lf 13624254603)) (node (lf 12550824099) (lf 1044953867785846872) (lf 12550824099) (lf 12550824099)) (lf 8389402717) (lf 3424567)) (node (node (lf 14429642899) (lf 1022435873407041568) (lf 14429642899) (lf 14429642899)) (lf 4094074925) (lf 57731273252903) (lf 3375485)) (node (node (lf 12013838499) (lf 747678911533727758) (lf 12013838499) (lf 12013838499)) (lf 13490512069) (lf 1135037413527748780) (lf 102266661453876)) (node (node (lf 12550791339) (lf 104463537520702) (lf 12550791339) (lf 12550791339)) (lf 1531287651155116114) (lf 1007707) (lf 1753174))) (node (node (node (lf 1215997189231337482) (lf 1022418279878557708) (lf 1215997189231337482) (lf 1215997189231337482)) (lf 1499191) (lf 53332690034775) (lf 3490125)) (node (node (lf 12416458905) (lf 1044959920468590648) (lf 12416458905) (lf 12416458905)) (lf 69823216672815) (lf 136904835916005) (lf 98967589650476)) (node (node (lf 810742502202319010) (lf 855762000834707470) (lf 810742502202319010) (lf 810742502202319010)) (lf 13893198019) (lf 958547) (lf 119858847760436)) (node (node (lf 130304812884133) (lf 747685505382268960) (lf 130304812884133) (lf 130304812884133)) (lf 118761685926038) (lf 8523604031) (lf 139653010145376))) (node (node (node (lf 5436088337) (lf 124805308383264) (lf 5436088337) (lf 5436088337)) (lf 101717107974313) (lf 53332689952801) (lf 3473751)) (node (node (lf 4093861901) (lf 124809065988176) (lf 4093861901) (lf 4093861901)) (lf 1613893) (lf 909355) (lf 139649520484396)) (node (node (lf 1035923583082487970) (lf 1044919785878257690) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 1062962225558880396) (lf 8121131061) (lf 139650191573046)) (node (node (lf 105015240155303) (lf 7010609514903689986084) (lf 105015240155303) (lf 105015240155303)) (lf 1117015867454570696) (lf 3416479) (lf 8265069198701746569292)))) (node (node (node (node (lf 1188989886728962064) (lf 8486511193479468286030) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 3959857203) (lf 972881979022901310) (lf 3959857203) (lf 3959857203)) (lf 1126020317460381850) (lf 3227943)) (node (node (lf 98966248267922) (lf 1022420479841370138) (lf 98966248267922) (lf 98966248267922)) (lf 103916399648939) (lf 1859779) (lf 3539307)) (node (node (lf 87971266216078) (lf 81373256466444) (lf 87971266216078) (lf 87971266216078)) (lf 127008023044291) (lf 8389501029) (lf 139649654702126)) (node (node (lf 15637749925) (lf 990893083024130104) (lf 15637749925) (lf 15637749925)) (lf 1728595) (lf 8121032793) (lf 138552156323916))) (node (node (node (lf 13624369291) (lf 9371954915616207143002) (lf 13624369291) (lf 13624369291)) (lf 11363716799950966136882) (lf 8389369933) (lf 3440955)) (node (node (lf 2214797335) (lf 1022413883442593828) (lf 2214797335) (lf 2214797335)) (lf 103916399665325) (lf 108203214782563297027211302) (lf 3473789)) (node (node (lf 8338730055520019054755) (lf 891794099609845774) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 15638012101) (lf 7449927727) (lf 117659824472116)) (node (node (lf 1417261) (lf 118757188681816) (lf 1417261) (lf 1417261)) (lf 52232775721031) (lf 2056411) (lf 123159932829786))) (node (node (node (lf 13892706443) (lf 124803965648908) (lf 13892706443) (lf 13892706443)) (lf 101717107957927) (lf 69825498701911) (lf 3244369)) (node (node (lf 1269787) (lf 1130524465366270012) (lf 1269787) (lf 1269787)) (lf 140200551866551) (lf 136904835899561) (lf 102266124582956)) (node (node (lf 1026919682631073957) (lf 7969885230639977381902) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 14698504331) (lf 811091) (lf 102266795671606)) (node (node (lf 8707655931444491223180) (lf 846764696245076000) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1777753) (lf 17114808510) (lf 139653278580836))) (node (node (node (lf 11879456911) (lf 124807187431484) (lf 11879456911) (lf 11879456911)) (lf 136901614297241) (lf 6510321745) (lf 3342681)) (node (node (lf 6241394701) (lf 1022438076188426328) (lf 6241394701) (lf 6241394701)) (lf 125907840344261) (lf 109412288176133264657432618) (lf 126455380754476)) (node (node (lf 1384489) (lf 855771900063236128) (lf 1384489) (lf 1384489)) (lf 52232238784583) (lf 958565) (lf 1523770)) (node (node (lf 8781442908838841073806) (lf 855775194974240806) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 9150593986187843141784) (lf 3227913) (lf 119860458373196))))) (node (node (node (node (node (lf 286731) (lf 8043744299713359953998) (lf 286731) (lf 286731)) (node (lf 26941189365777) (lf 846777890384609336) (lf 26941189365777) (lf 26941189365777)) (lf 104576584825608357357961242) (lf 3162391)) (node (node (lf 1812127763) (lf 124809334915164) (lf 1812127763) (lf 1812127763)) (lf 1116994424628740248) (lf 6510288929) (lf 3490139)) (node (node (lf 1279072875734843404) (lf 127558583386206) (lf 1279072875734843404) (lf 1279072875734843404)) (lf 125358017413317) (lf 1941675) (lf 102266258800686)) (node (node (lf 3825541157) (lf 90169886244900) (lf 3825541157) (lf 3825541157)) (lf 100949364644900102929465414) (lf 8121147479) (lf 125356808634426))) (node (node (node (lf 1646745) (lf 8265123247394833252438) (lf 1646745) (lf 1646745)) (node (lf 12282405043) (lf 990896377935134782) (lf 12282405043) (lf 12282405043)) (lf 6241869901) (lf 3506477)) (node (node (lf 1237015) (lf 1022438072027676698) (lf 1237015) (lf 1237015)) (lf 9224227824150619963546) (lf 128108474179749) (lf 3424627)) (node (node (lf 1318945) (lf 792710505600253964) (lf 1318945) (lf 1318945)) (lf 1035945575865450695) (lf 7315497005) (lf 117659421818926)) (node (node (lf 3959791659) (lf 990895282047385660) (lf 3959791659) (lf 3959791659)) (lf 14698602707) (lf 16712007896) (lf 125358150811726))) (node (node (node (lf 112711552835723) (lf 9298276032309361573990) (lf 112711552835723) (lf 112711552835723)) (lf 103916265447589) (lf 139103322218715) (lf 3350935)) (node (node (lf 10268893333) (lf 124805710479398) (lf 10268893333) (lf 10268893333)) (lf 138551150198964) (lf 1071984270166999206) (lf 3441023)) (node (node (lf 10773132750418941878306) (lf 7305604285601620901902) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 6107537483) (lf 16040911055) (lf 1474612)) (node (node (lf 90673421238059478307602444) (lf 720660608143589402) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 103367511432038939215151126) (lf 139104127525053) (lf 138553095848026))) (node (node (node (lf 2214731791) (lf 124804503027726) (lf 2214731791) (lf 2214731791)) (lf 855785096552530086) (lf 69825364418639) (lf 3424597)) (node (node (lf 12550627467) (lf 124807723745348) (lf 12550627467) (lf 12550627467)) (lf 1144019321196298414) (lf 1117020816129196200) (lf 119858310889516)) (node (node (lf 127005338443943) (lf 720660612706992154) (lf 127005338443943) (lf 127005338443943)) (lf 100344827939109294114947140) (lf 2056403) (lf 123157516910646)) (node (node (lf 34637904994343) (lf 855771896439357472) (lf 34637904994343) (lf 34637904994343)) (lf 123709622509769) (lf 8523817057) (lf 2031736)))) (node (node (node (node (lf 1335435) (lf 9150548944137946316878) (lf 1335435) (lf 1335435)) (node (lf 97318524526737) (lf 7231979464182001549372) (lf 97318524526737) (lf 97318524526737)) (lf 121510733439179) (lf 3375389)) (node (node (lf 14161191059) (lf 1022424877619511318) (lf 14161191059) (lf 14161191059)) (lf 94905178124558541550665770) (lf 15101296800) (lf 3457381)) (node (node (lf 10805764239) (lf 792714907673296908) (lf 10805764239) (lf 10805764239)) (lf 12027664488512367419458) (lf 1958059) (lf 119858445107246)) (node (node (lf 7046897705) (lf 91269397872678) (lf 7046897705) (lf 7046897705)) (lf 130855776895118) (lf 8523800631) (lf 117661435084876))) (node (node (node (lf 9597722763) (lf 9371954913417183887446) (lf 9597722763) (lf 9597722763)) (node (lf 12550856883) (lf 990899676470018116) (lf 12550856883) (lf 12550856883)) (lf 6241869901) (lf 3375413)) (node (node (lf 12282175639) (lf 1022420480244023328) (lf 12282175639) (lf 12282175639)) (lf 4094124085) (lf 1044961022799544484) (lf 3449251)) (node (node (lf 123156108083344) (lf 891789698342109196) (lf 123156108083344) (lf 123156108083344)) (lf 5973352521) (lf 16980484301) (lf 126455514972206)) (node (node (lf 12550774955) (lf 104463537406014) (lf 12550774955) (lf 12550774955)) (lf 14698569875) (lf 136904768684216) (lf 119861129461846))) (node (node (node (lf 112161729912970) (lf 1022401787203895308) (lf 112161729912970) (lf 112161729912970)) (lf 846777897163571348) (lf 138553499295962) (lf 3375437)) (node (node (lf 10805780629) (lf 1044959919931719728) (lf 10805780629) (lf 10805780629)) (lf 34638576148527) (lf 66527500755045) (lf 3277185)) (node (node (lf 125905692598437) (lf 846754800640425998) (lf 125905692598437) (lf 125905692598437)) (lf 6107521035) (lf 16040714415) (lf 9371873829932193398836)) (node (node (lf 97318390243469) (lf 8560172040397571784730) (lf 97318390243469) (lf 97318390243469)) (lf 119311441649815) (lf 1139548160517701820) (lf 1835104))) (node (node (node (lf 3288473613) (lf 1044959917650018318) (lf 3288473613) (lf 3288473613)) (lf 855784546461073558) (lf 53332690018385) (lf 3359063)) (node (node (lf 2214813709) (lf 124807857963078) (lf 2214813709) (lf 2214813709)) (lf 13624729795) (lf 893003) (lf 1409068)) (node (node (lf 127005875298467) (lf 84672328106010) (lf 127005875298467) (lf 127005875298467)) (lf 100344827939109294114897932) (lf 1728691) (lf 139650191573046)) (node (node (lf 91277957943850287122169894) (lf 8117540257918819696672) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 136903762043033) (lf 3195139) (lf 139654620758136)))) (node (node (node (node (lf 1597603) (lf 119860592590926) (lf 1597603) (lf 1597603)) (node (lf 97318323159184) (lf 990895278289190972) (lf 97318323159184) (lf 97318323159184)) (lf 1126020867820241050) (lf 3244321)) (node (node (lf 12013756563) (lf 1022405086678351898) (lf 12013756563) (lf 12013756563)) (lf 94905178124557991190806554) (lf 811043) (lf 3457383)) (node (node (lf 12819062927) (lf 81373256351756) (lf 12819062927) (lf 12819062927)) (lf 127008023060679) (lf 1663147) (lf 1425454)) (node (node (lf 15637749927) (lf 96766956011568) (lf 15637749927) (lf 15637749927)) (lf 101553310987325458780586000) (lf 2039929) (lf 126457528238156))) (node (node (node (lf 10403045515) (lf 139652339056726) (lf 10403045515) (lf 10403045515)) (lf 12550824083) (lf 794717) (lf 3473719)) (node (node (lf 118209782145171) (lf 1022438072430329888) (lf 118209782145171) (lf 118209782145171)) (lf 68723570810925) (lf 108203214782563847118798918) (lf 3391869)) (node (node (lf 11476983971) (lf 846758103336058894) (lf 11476983971) (lf 11476983971)) (lf 14564270279) (lf 1957999) (lf 102266661453876)) (node (node (lf 11745452171) (lf 107762072404036) (lf 11745452171) (lf 11745452171)) (lf 1531287651155066948) (lf 1007675) (lf 136353804124246))) (node (node (node (lf 1216014781417381898) (lf 1022420478901846028) (lf 1216014781417381898) (lf 1216014781417381898)) (lf 31339772698647) (lf 53332690034767) (lf 3440975)) (node (node (lf 14563942553) (lf 1022421581634715708) (lf 14563942553) (lf 14563942553)) (lf 1432179320012849198) (lf 136904835915977) (lf 98967589650476)) (node (node (lf 1026915284316102818) (lf 7305793436785970806798) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 14698537163) (lf 974947) (lf 138550545711156)) (node (node (lf 130304812884109) (lf 792721500716531744) (lf 130304812884109) (lf 130304812884109)) (lf 972895731106496662) (lf 115457101795695841518534718) (lf 126459138850916))) (node (node (node (lf 5436219409) (lf 124805576818724) (lf 5436219409) (lf 5436219409)) (lf 101717107974297) (lf 6510338081) (lf 3178841)) (node (node (lf 6241345549) (lf 124809334456400) (lf 6241345549) (lf 6241345549)) (lf 55530505150531) (lf 811083) (lf 113261241024556)) (node (node (lf 1035927981128999074) (lf 792721505279934496) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 1062970472097464460) (lf 8389566565) (lf 119859250413626)) (node (node (lf 131404458762415) (lf 792724800190939174) (lf 131404458762415) (lf 131404458762415)) (lf 1008925627905540248) (lf 3449251) (lf 113263388508236)))) (node (node (node (node (lf 1253521) (lf 9371954909019137376334) (lf 1253521) (lf 1253521)) (node (lf 3557187619) (lf 990896377800818750) (lf 3557187619) (lf 3557187619)) (lf 1810525) (lf 3260711)) (node (node (lf 10201768082) (lf 1022424877887946778) (lf 10201768082) (lf 10201768082)) (lf 103916399648923) (lf 1859747) (lf 3285391)) (node (node (lf 104464343318678) (lf 1044916486806503436) (lf 104464343318678) (lf 104464343318678)) (lf 127008023109831) (lf 7315693645) (lf 112161863598126)) (node (node (lf 12416589993) (lf 101165002637368) (lf 12416589993) (lf 12416589993)) (lf 712787) (lf 8121032761) (lf 139651667968076))) (node (node (node (lf 7453250302387237781643) (lf 125358956118106) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11363716799950764785700) (lf 761933) (lf 3473723)) (node (node (lf 3825410071) (lf 1022418281489170468) (lf 3825410071) (lf 3825410071)) (lf 139100906021045) (lf 131407277777095) (lf 3506557)) (node (node (lf 1351717) (lf 81373390569486) (lf 1351717) (lf 1351717)) (lf 15638143177) (lf 8523735119) (lf 119858847760436)) (node (node (lf 26941055082509) (lf 120956211937372) (lf 26941055082509) (lf 26941055082509)) (lf 52232775720983) (lf 2056379) (lf 125358956118106))) (node (node (node (lf 113811198697611) (lf 1022435872064864268) (lf 113811198697611) (lf 113811198697611)) (lf 105015777091751) (lf 69825498701903) (lf 3260753)) (node (node (lf 6107127827) (lf 103360737558588) (lf 6107127827) (lf 6107127827)) (lf 12819325103) (lf 1117020816129425608) (lf 102266124582956)) (node (node (lf 1368103) (lf 972855591146553358) (lf 1368103) (lf 1368103)) (lf 8043708269824413548682) (lf 811059) (lf 112162400469046)) (node (node (lf 8707709976289488486540) (lf 846764697184600096) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 6510288983) (lf 140204511707326) (lf 1884262))) (node (node (node (lf 10805715085) (lf 124807724302404) (lf 10805715085) (lf 10805715085)) (lf 136901614280873) (lf 53332555735073) (lf 3359067)) (node (node (lf 6241624097) (lf 124809066037336) (lf 6241624097) (lf 6241624097)) (lf 112163609419970) (lf 1958125) (lf 139649520484396)) (node (node (lf 2751782949) (lf 87970862989344) (lf 2751782949) (lf 2751782949)) (lf 44535523106831) (lf 7852564533) (lf 136351925076026)) (node (node (lf 8781505959783715651726) (lf 7010609521500759752752) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1117015867454455960) (lf 3260681) (lf 9298140910026889052236))))) (node (node (node (node (node (lf 286739) (lf 8265105228598277226574) (lf 286739) (lf 286739)) (node (lf 1369121227842879528) (lf 8560172056890246201400) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 104576584825608357357895706) (lf 3227927)) (node (node (lf 10134659219) (lf 9932922974) (lf 10134659219) (lf 10134659219)) (lf 1116994424628641944) (lf 6510223393) (lf 3539291)) (node (node (lf 10805797015) (lf 666610819571761164) (lf 10805797015) (lf 10805797015)) (lf 1630279) (lf 1958115) (lf 112161863598126)) (node (node (lf 7046766629) (lf 90169886359588) (lf 7046766629) (lf 7046766629)) (lf 130855776895174) (lf 8121147447) (lf 138550948364346))) (node (node (node (lf 1646761) (lf 119861129461846) (lf 1646761) (lf 1646761)) (node (lf 12550840499) (lf 891820483728162884) (lf 12550840499) (lf 12550840499)) (lf 8389369947) (lf 3457327)) (node (node (lf 1252030384833749010) (lf 124804905287706) (lf 1252030384833749010) (lf 1252030384833749010)) (lf 9224218816401005428890) (lf 1062977070778040516) (lf 3473779)) (node (node (lf 1297089471455625232) (lf 828739303558807564) (lf 1297089471455625232) (lf 1297089471455625232)) (lf 1035945575865442498) (lf 16980484325) (lf 8265123225404600696878)) (node (node (lf 3959808043) (lf 103364025892924) (lf 3959808043) (lf 3959808043)) (lf 14430134467) (lf 16712007864) (lf 1687630))) (node (node (node (lf 112711552868493) (lf 81373256507404) (lf 112711552868493) (lf 112711552868493)) (lf 103916265447573) (lf 139103053766861) (lf 3547567)) (node (node (lf 10805780631) (lf 1044959919260631078) (lf 10805780631) (lf 10805780631)) (lf 138551150198956) (lf 1044962122311188646) (lf 3473791)) (node (node (lf 99517413499043) (lf 720654012013346830) (lf 99517413499043) (lf 99517413499043)) (lf 5167996939) (lf 16040911023) (lf 136351522422836)) (node (node (lf 103915460059301) (lf 720660609083113498) (lf 103915460059301) (lf 103915460059301)) (lf 103367511432038389123694614) (lf 139105000063196) (lf 139652607492186))) (node (node (node (lf 3288473615) (lf 1022424877082640398) (lf 3288473615) (lf 3288473615)) (lf 855785096552530070) (lf 1843297) (lf 3473749)) (node (node (lf 14698111115) (lf 1022435875822960708) (lf 14698111115) (lf 14698111115)) (lf 4765294659) (lf 1117020815994978472) (lf 123156845821996)) (node (node (lf 127005875314855) (lf 792718206745051162) (lf 127005875314855) (lf 127005875314855)) (lf 100344237589254090412032012) (lf 2056371) (lf 1490998)) (node (node (lf 26941189316623) (lf 972865486348484640) (lf 26941189316623) (lf 26941189316623)) (lf 136904298930391) (lf 8389599329) (lf 2064508)))) (node (node (node (node (lf 1597579) (lf 9298122896727891165262) (lf 1597579) (lf 1597579)) (node (lf 97318457409704) (lf 8560145037491505184828) (lf 97318457409704) (lf 97318457409704)) (lf 121510733439131) (lf 3490077)) (node (node (lf 10403111059) (lf 1022425977131155478) (lf 10403111059) (lf 10403111059)) (lf 94905178124558541550665754) (lf 15101264032) (lf 3506533)) (node (node (lf 12819112087) (lf 828743704692326412) (lf 12819112087) (lf 12819112087)) (lf 12027736546106405347394) (lf 1859787) (lf 123156980039726)) (node (node (lf 11342766245) (lf 846773496901500976) (lf 11342766245) (lf 11342766245)) (lf 130855776862350) (lf 7986798679) (lf 119860458373196))) (node (node (node (lf 10403029131) (lf 125358687682646) (lf 10403029131) (lf 10403029131)) (node (lf 12282388643) (lf 990910671452045392) (lf 12282388643) (lf 12282388643)) (lf 8389369947) (lf 3424565)) (node (node (lf 14429659287) (lf 1022424878290599968) (lf 14429659287) (lf 14429659287)) (lf 4094124077) (lf 1062975421309026468) (lf 3187075)) (node (node (lf 2617548835) (lf 972854491634925580) (lf 2617548835) (lf 2617548835)) (lf 7047094345) (lf 16980484269) (lf 139649654702126)) (node (node (lf 11611234443) (lf 972881983049498686) (lf 11611234443) (lf 11611234443)) (lf 981902380672499858) (lf 1024123) (lf 123159664394326))) (node (node (node (lf 112161729937549) (lf 1022405085738827788) (lf 112161729937549) (lf 112161729937549)) (lf 828761849185206420) (lf 138553297944780) (lf 3440973)) (node (node (lf 12416393365) (lf 1022424879901212728) (lf 12416393365) (lf 12416393365)) (lf 69823216705591) (lf 57731273498665) (lf 95669054717996)) (node (node (lf 125906229469349) (lf 8117414147233648443406) (lf 125906229469349) (lf 125906229469349)) (lf 13893214411) (lf 1144045712428351662) (lf 117659824472116)) (node (node (lf 103915728511117) (lf 84668704227354) (lf 103915728511117) (lf 103915728511117)) (lf 118211661586583) (lf 2089087) (lf 136354475212896))) (node (node (node (lf 5435957261) (lf 124804637294614) (lf 5435957261) (lf 5435957261)) (lf 1515577) (lf 6510338137) (lf 3408215)) (node (node (lf 4093911067) (lf 1022435875957178438) (lf 4093911067) (lf 4093911067)) (lf 14161600707) (lf 892971) (lf 136350985551916)) (node (node (lf 127005875364007) (lf 990876590349713434) (lf 127005875364007) (lf 127005875364007)) (lf 121509793800333) (lf 137454121795762) (lf 112162400469046)) (node (node (lf 91277957943849737030778894) (lf 972865486751203360) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 136904298930377) (lf 3260675) (lf 139654889193596)))) (node (node (node (node (lf 106663500726410) (lf 9298140911126400680014) (lf 106663500726410) (lf 106663500726410)) (node (lf 1466419) (lf 103360401899580) (lf 1466419) (lf 1466419)) (lf 1126020867820175514) (lf 3277089)) (node (node (lf 14161240211) (lf 1022407285701640218) (lf 14161240211) (lf 14161240211)) (lf 105016045559987) (lf 1876195) (lf 3359083)) (node (node (lf 12819030159) (lf 972858892768444428) (lf 12819030159) (lf 12819030159)) (lf 118211393151171) (lf 9224444023323630321834) (lf 136351119769646)) (node (node (lf 11879653541) (lf 846777894948012088) (lf 11879653541) (lf 11879653541)) (lf 12396644407632502259728) (lf 8121147497) (lf 1671244))) (node (node (node (lf 13624270987) (lf 9372062999808240975958) (lf 13624270987) (lf 13624270987)) (lf 6863008549520194945170) (lf 6510321741) (lf 3359035)) (node (node (lf 14429905047) (lf 124805307940896) (lf 14429905047) (lf 14429905047)) (lf 8389107765) (lf 108203214782563847118798886) (lf 3416479)) (node (node (lf 12013854883) (lf 855765302590816270) (lf 12013854883) (lf 12013854883)) (lf 15638012103) (lf 8523735143) (lf 112162266251316)) (node (node (lf 12550758563) (lf 108861584031814) (lf 12550758563) (lf 12550758563)) (lf 1531287651155116100) (lf 2072827) (lf 138552827412566))) (node (node (node (lf 96216999387275) (lf 1022424876948422668) (lf 96216999387275) (lf 96216999387275)) (lf 93696104730989123407855654) (lf 69825498701915) (lf 3457359)) (node (node (lf 14564139161) (lf 124807186874428) (lf 14564139161) (lf 14564139161)) (lf 105015911309487) (lf 136904835915945) (lf 100067101294636)) (node (node (lf 1026919682362613922) (lf 882783597659455502) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 13893197963) (lf 974931) (lf 139650057355316)) (node (node (lf 6936768500368374268044) (lf 792721501656055840) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 118761685827734) (lf 17114808558) (lf 1867876))) (node (node (node (lf 9731956877) (lf 124806382125104) (lf 9731956877) (lf 9731956877)) (lf 136901614297269) (lf 6510321753) (lf 3227993)) (node (node (lf 6241624091) (lf 15234482256) (lf 6241624091) (lf 6241624091)) (lf 6778626117) (lf 811051) (lf 117659287601196)) (node (node (lf 1035927981531660455) (lf 828750302298964000) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 8707854107422429315212) (lf 1024117) (lf 123157785346106)) (node (node (lf 131403384938639) (lf 846767994779959334) (lf 131403384938639) (lf 131403384938639)) (lf 1117015867454570648) (lf 3514795) (lf 117661435084876)))) (node (node (node (node (lf 1384593) (lf 125358150811726) (lf 1384593) (lf 1384593)) (node (lf 3959873587) (lf 104459913527358) (lf 3959873587) (lf 3959873587)) (lf 6510321755) (lf 3375405)) (node (node (lf 98966248267922) (lf 1022425977399590938) (lf 98966248267922) (lf 98966248267922)) (lf 105015911211163) (lf 57731139018789) (lf 3482023)) (node (node (lf 104464343318670) (lf 6493974566855176880140) (lf 104464343318670) (lf 104464343318670)) (lf 963883583378350274) (lf 7315693613) (lf 8043708253324154880046)) (node (node (lf 15637815465) (lf 855787293226025020) (lf 15637815465) (lf 15637815465)) (lf 745555) (lf 8120901689) (lf 117661569302606))) (node (node (node (lf 1155085) (lf 139652607492186) (lf 1155085) (lf 1155085)) (lf 103916265447603) (lf 1024093) (lf 3506491)) (node (node (lf 5972893719) (lf 124805576261668) (lf 5972893719) (lf 5972893719)) (lf 139100906021037) (lf 128108608413863) (lf 3359103)) (node (node (lf 29140078338083) (lf 81373390684174) (lf 29140078338083) (lf 29140078338083)) (lf 1663051) (lf 8523735087) (lf 123157382692916)) (node (node (lf 90671650296583557193433100) (lf 720658410059857942) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 48934106488855) (lf 2072701) (lf 126458467762266))) (node (node (node (lf 13892968591) (lf 76972458491916) (lf 13892968591) (lf 13892968591)) (lf 105015777091735) (lf 52232909938767) (lf 3342673)) (node (node (lf 6107389979) (lf 124807186989116) (lf 6107389979) (lf 6107389979)) (lf 17114325179) (lf 1117020816129425576) (lf 112161729380396)) (node (node (lf 56628540203047) (lf 720658413683736598) (lf 56628540203047) (lf 56628540203047)) (lf 1679437) (lf 679987) (lf 113261912113206)) (node (node (lf 8707709974640019669132) (lf 8560136014899087638560) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 8120901719) (lf 140204511707326) (lf 136354877866086))) (node (node (node (lf 11879456909) (lf 124807858520134) (lf 11879456909) (lf 11879456909)) (lf 136901614280857) (lf 6510321697) (lf 3391835)) (node (node (lf 6241624077) (lf 1044959922616074328) (lf 6241624077) (lf 6241624077)) (lf 1026932878649893058) (lf 1941731) (lf 98967723868206)) (node (node (lf 3288670247) (lf 990879888884596768) (lf 3288670247) (lf 3288670247)) (lf 52232238784527) (lf 958517) (lf 138550948364346)) (node (node (lf 8781505959783715618958) (lf 846773492338098224) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1794139) (lf 3326217) (lf 9298167931624653324364))))) (node (node (node (node (node (lf 1161964990027153418) (lf 8412679181188222074958) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 1369121227708629008) (lf 972878680890736696) (lf 1369121227708629008) (lf 1369121227708629008)) (lf 104576584816600607743361050) (lf 3277079)) (node (node (lf 10403094675) (lf 15234924638) (lf 10403094675) (lf 10403094675)) (lf 1116994424494424216) (lf 123709890961569) (lf 3514795)) (node (node (lf 10805797007) (lf 693635715870965772) (lf 10805797007) (lf 10805797007)) (lf 56630687883331) (lf 2056431) (lf 113261375242286)) (node (node (lf 3825606697) (lf 846767999343362086) (lf 3825606697) (lf 3825606697)) (lf 113813011087502) (lf 8523800679) (lf 139650460008506))) (node (node (node (lf 109962438312080) (lf 9298140915524447191126) (lf 109962438312080) (lf 109962438312080)) (node (lf 12148170915) (lf 891820484667686980) (lf 12148170915) (lf 12148170915)) (lf 761947) (lf 3244337)) (node (node (lf 1252047977019793426) (lf 1044959918455324698) (lf 1252047977019793426) (lf 1252047977019793426)) (lf 9224227823600260169882) (lf 1062977070778040484) (lf 3506547)) (node (node (lf 15100813465) (lf 7010609501709550452748) (lf 15100813465) (lf 15100813465)) (lf 1646665) (lf 15906676941) (lf 9371927869829187059758)) (node (node (lf 11745468587) (lf 1044938477575929916) (lf 11745468587) (lf 11745468587)) (lf 14430134419) (lf 16711876792) (lf 136353267253326))) (node (node (node (lf 94567664820362) (lf 124804503011340) (lf 94567664820362) (lf 94567664820362)) (lf 101716973625493) (lf 139103322218701) (lf 3227975)) (node (node (lf 12416393367) (lf 1022418282294476848) (lf 12416393367) (lf 12416393367)) (lf 138551150149804) (lf 1071983720075411622) (lf 3506559)) (node (node (lf 125906229436579) (lf 747675609777618958) (lf 125906229436579) (lf 125906229436579)) (lf 6107553867) (lf 17114718415) (lf 139650057355316)) (node (node (lf 103915460059277) (lf 846761398649716762) (lf 103915460059277) (lf 103915460059277)) (lf 119311441748167) (lf 139105000063164) (lf 125359358771296))) (node (node (node (lf 5435957263) (lf 124804099866638) (lf 5435957263) (lf 5435957263)) (lf 828762948696850582) (lf 53332690051153) (lf 3490133)) (node (node (lf 14698373275) (lf 1022438074846249028) (lf 14698373275) (lf 14698373275)) (lf 13356277955) (lf 893027) (lf 125355869110316)) (node (node (lf 100617059360931) (lf 828747003764080666) (lf 100617059360931) (lf 100617059360931)) (lf 100344827939109294114947084) (lf 1859795) (lf 136351656640566)) (node (node (lf 34637904994319) (lf 990879885126402080) (lf 34637904994319) (lf 34637904994319)) (lf 123709622509721) (lf 1729451534465302624) (lf 2080894)))) (node (node (node (node (lf 1335443) (lf 9371909873022863589454) (lf 1335443) (lf 1335443)) (node (lf 97318457409680) (lf 891816086621175868) (lf 97318457409680) (lf 97318457409680)) (lf 121510733373595) (lf 3522845)) (node (node (lf 12013723795) (lf 1022435872735952918) (lf 12013723795) (lf 12013723795)) (lf 94905178124558541550600218) (lf 827491) (lf 3408231)) (node (node (lf 12819112079) (lf 846758103201841164) (lf 12819112079) (lf 12819112079)) (lf 118211393167559) (lf 1859755) (lf 125356003328046)) (node (node (lf 11879653543) (lf 855780696156258352) (lf 11879653543) (lf 11879653543)) (lf 1071970524325265550) (lf 7986798647) (lf 123158993305676))) (node (node (node (lf 11476770955) (lf 9298185951520720978006) (lf 11476770955) (lf 11476770955)) (node (lf 12282388627) (lf 118753564754000) (lf 12282388627) (lf 12282388627)) (lf 6510321741) (lf 3522869)) (node (node (lf 12282159251) (lf 124805307826208) (lf 12282159251) (lf 12282159251)) (lf 8389107771) (lf 1892455) (lf 3219847)) (node (node (lf 11208532131) (lf 990868890144440332) (lf 11208532131) (lf 11208532131)) (lf 7047159881) (lf 15906480301) (lf 100067638165556)) (node (node (lf 11745452195) (lf 990896381559013438) (lf 11745452195) (lf 11745452195)) (lf 12544308438262711205956) (lf 1040507) (lf 125358687682646))) (node (node (node (lf 1171471) (lf 1022407284762116108) (lf 1171471) (lf 1171471)) (lf 846776247694688404) (lf 138553499295948) (lf 3457357)) (node (node (lf 14563877013) (lf 1022435875017654328) (lf 14563877013) (lf 14563877013)) (lf 69823216705583) (lf 66527500738633) (lf 95669054717996)) (node (node (lf 125906229502117) (lf 8560136005003482988558) (lf 125906229502117) (lf 125906229502117)) (lf 14698520779) (lf 958563) (lf 9371909858729212428340)) (node (node (lf 130304812916909) (lf 990876586725834778) (lf 130304812916909) (lf 130304812916909)) (lf 118761685926086) (lf 8523735103) (lf 138553498501216))) (node (node (node (lf 3288604689) (lf 124804905730074) (lf 3288604689) (lf 3288604689)) (lf 66524279136309) (lf 6510338129) (lf 3424599)) (node (node (lf 6241394715) (lf 124807858077766) (lf 6241394715) (lf 6241394715)) (lf 14161633475) (lf 909387) (lf 138550008840236)) (node (node (lf 819750800968704162) (lf 84672328220698) (lf 819750800968704162) (lf 819750800968704162)) (lf 1062970472097464516) (lf 991349) (lf 8265069186607118663734)) (node (node (lf 105015240155307) (lf 990879885260718112) (lf 105015240155307) (lf 105015240155307)) (lf 136904298930329) (lf 3326211) (lf 7896134317226884448332)))) (node (node (node (node (lf 598041) (lf 9371927887421373104206) (lf 598041) (lf 598041)) (node (lf 3691421747) (lf 990895278423507004) (lf 3691421747) (lf 3691421747)) (lf 9224362949183415074970) (lf 3227941)) (node (node (lf 7748434236364146507923) (lf 1022418280818081818) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 105016045559963) (lf 1892579) (lf 3457387)) (node (node (lf 855771900466610318) (lf 990873291277959180) (lf 855771900466610318) (lf 855771900466610318)) (lf 127007486173379) (lf 1941613) (lf 138550143057966)) (node (node (lf 12416524453) (lf 855785094202769464) (lf 12416524453) (lf 12416524453)) (lf 12396644407632368042000) (lf 66528440164409) (lf 136353133035596))) (node (node (node (lf 11476885643) (lf 9298167939321234718810) (lf 11476885643) (lf 11476885643)) (lf 1482805) (lf 8389402717) (lf 3391803)) (node (node (lf 963870386017198226) (lf 1044959918857977888) (lf 963870386017198226) (lf 963870386017198226)) (lf 8389107757) (lf 108202919607636519910162470) (lf 3441021)) (node (node (lf 12013887651) (lf 882786900355088398) (lf 12013887651) (lf 12013887651)) (lf 14564270277) (lf 7449927759) (lf 113261777895476)) (node (node (lf 12550758539) (lf 9932882000) (lf 12550758539) (lf 12550758539)) (lf 1761367) (lf 2089211) (lf 139652339056726))) (node (node (node (lf 13892722831) (lf 1022425976460066828) (lf 13892722831) (lf 13892722831)) (lf 105015777091763) (lf 53332690001999) (lf 3178833)) (node (node (lf 7969822190145161576596) (lf 1022438074309378108) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12819325111) (lf 136904835899593) (lf 100067101294636)) (node (node (lf 1026919682631049378) (lf 882783598598979598) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 14698504387) (lf 974899) (lf 9372062981116543303732)) (node (node (lf 8707709976289488486564) (lf 828750298675085344) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 118211594469526) (lf 140204511707326) (lf 136354743648356))) (node (node (node (lf 10805715087) (lf 124806918996024) (lf 10805715087) (lf 10805715087)) (lf 136901614297257) (lf 53332555800609) (lf 3277145)) (node (node (lf 4093911053) (lf 127558583386192) (lf 4093911053) (lf 4093911053)) (lf 125907840311491) (lf 614443) (lf 119858310889516)) (node (node (lf 1035927981531652258) (lf 846764700808478752) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 1695823) (lf 8389566517) (lf 125356808634426)) (node (node (lf 7010555477762724118670) (lf 8117414160427787976742) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1117012018962432152) (lf 3383707) (lf 8265123241897275113548)))) (node (node (node (node (lf 1646737) (lf 139651802185806) (lf 1646737) (lf 1646737)) (node (lf 3691405347) (lf 8117540274411494113342) (lf 3691405347) (lf 3691405347)) (lf 53332555817037) (lf 3440941)) (node (node (lf 12080816274) (lf 124804905173018) (lf 12080816274) (lf 12080816274)) (lf 9224227824150620029098) (lf 107598678076773038304280644) (lf 3359091)) (node (node (lf 104464343285902) (lf 720652911562194956) (lf 104464343285902) (lf 104464343285902)) (lf 1035941177416278210) (lf 8389501005) (lf 8265069182209072152622)) (node (node (lf 15637881001) (lf 103364025778236) (lf 15637881001) (lf 15637881001)) (lf 679955) (lf 66527500640313) (lf 119860592590926))) (node (node (node (lf 5167751181) (lf 138553766936676) (lf 5167751181) (lf 5167751181)) (lf 101716973740197) (lf 8389369933) (lf 3522875)) (node (node (lf 3825475609) (lf 1044959919126413348) (lf 3825475609) (lf 3825475609)) (lf 139100905971885) (lf 131407143297191) (lf 3383707)) (node (node (lf 55528357404707) (lf 7305586271203111387150) (lf 55528357404707) (lf 55528357404707)) (lf 5302231115) (lf 7449731119) (lf 125356405981236)) (node (node (lf 90673421238059478307651596) (lf 846759198686937110) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 52232641372183) (lf 8389500989) (lf 1785946))) (node (node (node (lf 927837190414786698) (lf 124803965763596) (lf 927837190414786698) (lf 927837190414786698)) (lf 105015642841255) (lf 69825364451415) (lf 3375445)) (node (node (lf 12550627475) (lf 1022424880303865918) (lf 12550627475) (lf 12550627475)) (lf 12819292335) (lf 1049465172316979368) (lf 113261241024556)) (node (node (lf 10846928735012546469922) (lf 828744804740825110) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 44535388872717) (lf 111830139851395718072385586) (lf 117659958689846)) (node (node (lf 8707709976289488437388) (lf 855771895499833376) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 8120967257) (lf 8523849849) (lf 138553901154406))) (node (node (node (lf 11879587985) (lf 15234924624) (lf 11879587985) (lf 11879587985)) (lf 833265998702641304) (lf 6510288977) (lf 3440987)) (node (node (lf 1279072875734892570) (lf 120952923603036) (lf 1279072875734892570) (lf 1279072875734892570)) (lf 125357748953282) (lf 2056429) (lf 100067235512366)) (node (node (lf 3825541159) (lf 87970863104032) (lf 3825541159) (lf 3825541159)) (lf 43435743043599) (lf 8523817079) (lf 139650460008506)) (node (node (lf 8781505959233624260750) (lf 8117414165925346115632) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 52233044189211) (lf 3211535) (lf 126457528238156))))))
set_option maxRecDepth 524288 in
private def p17744 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x157e353855e8bfb1a942af45ef8d3e157a27cc69909f100662fe8018800f17bc00345ed8bda001a2f5c5eb000d2956167853d0b5e03740d28a548c7f18fc32286c90ba50a2e2d9828a852716cc149428d8b660a32148c5b3052117062d685c08ba716bc2e944058b621012204c5b1081110062d88400880716c420144078b62101a535c52314d52a1e03e8a869577125455d4aab8a962aaa525c5b514950a0e2dc8282950b16e45424a838b762a0a53ec18d14f929d60c98a748bb316dc2ec45d58b6e17522eec5b70bb910562dc8414882716e420942a78b760a9a20cc5b9083110462dc8410882f16e420b45c98b6a172209cc49b0271131e24b84c6894f125425344ab892a12aa262c4970989130e24b84c28983125c260429f8b760a7a150c5bb05410a8e2dd82a2854b16ec15244a9892a12a2256c4950959172e2da85ca8b8f16d42e345c58b6a17122fcc5b915a117a62f48006865301cc19485f896431c4c0ae87da806b00d428a4b1f86421264176856c963b143c0db81b50ada2c6e1d283a7002912d629a84b4963308ac16b8ac29493126c287815503b109e6087848c84ef09e413b44a59492129258bc3d507a20bb418f4b1586aa016401d4b1381a604aa3fdc43b084e1fea588c0c9018e169a587c5a30b4a035413f4b0d87de1232585c34d07152c261f583d484ef09dc0134b078fbe0c243da4b05937603e448c49a9926a26ac1bd89a8936b26dc49e837b13692c0e13c80ab04c918d624885390b1e057425a45f78bee18d2580c3c90b4d188634e862095ff0d1c51c4a41834a2902506c3a108be100a505ca0b1419195634e8654941712745054afd878e15b257dc2350ad92be62d981a505960a2a57bc6250c75187e30f855e95eb088c13a824c95e70f942d146918d221aac329468b8d3a1a2a259c53509652bc6226848a95df0e54092865b0d3618522fcc3950bf20062344c6890d561ada576c1f102e12b8e1e5811e95c32b8c41185a68ce719cc301c6ad0c0520ae18487929047034457046a18d6a1a842af4815902a18123fbc4390fed206e40d845108a61154407481b9046206c22e882a9047117c230880490232044231882295d720a422b881695d3116422d88028ffb2ba420e84230ff92ba641b842f0ff518c63558630904f15ec351c6ab0d46157a33ac6a90ce920563548612901b20544068826902b117c231881495cf1a4c31d4aa18b1a0f0455084b295cb02d41334ae381a62b8603f802695bf197c1d845f98bf21aa432c46178c021aa430b4add81aa009a341c58908be0e8420186830d0e18f4363828f09e2174a406c46110192b6e147840915b318fc32286848baf16dc2a085d68cdf1aac3374a6d8b6603742158a6c95af191431f46938d3a1a4a54dc5b3059a2a6a56aca5b0d612b4e1d0845108012a8e2488aa295a314342b3841686cf10d4291803f06cd2b3e01f82f506d12b361a6836e959716ec2e445fb8bf600622fbc5f70c391a5e34b84f8956b110c2e446b38b7615ac1188233156a10622f8c5f10d652b261158aa8953b01741c5467b8d7e19ea2edc5bb04562a721fac3db07850fc61f8802307e9083e2dd85da841b083c00e820c8bb70b742ed4ac78b760b742ec4ac58b76039c1414ac3816a09aa560c35506a2005255fc31b070912e624884b8957b125c2a1831b098d29e61a68a789577064c0c684a68d2b17dc34a84f89573170427c86b10d7e1a522fac5f50d0519f635a867c956f0d6455ac3570029296652c867c956700e4177809500292a9655286c29563126424d80148c9f1a743274a4b888e292a53cc52f14f12abe1ce842308012ab624a8525094d2aae02e81b105b607ea554c0b504c92a9e2b583d6954b1aac3484aa3861212e2550c6930d3a19c254fc4f90d021a7434b4a9d85ae0a7a52aca550ba52a6e10e828a95330e6c1e04a9787462a5605a83d6952719ec35f864a952319ec35f86b08c4b1a743124a8f82de15140b945fb8d3617ea546c2e7063d2a2e0c6812f02a9097612e827e951301fc0954a87839a011a542c3a30825022604580890ad92a0e112829e9503088c1324a7f8ad60f3a53ac4bd066a29d253ec12f02a529ee0c7818d03ad29e62dd81ab0a2929de2a1834d0a290266043809894eb05cc009832094e70cd40134a71808e012429781d694df16b431a863d0bee17d43588683080610142a884eb0b8129b6148855d080d29ae0a082b1094129a62da85250b8d299e2ba85af0b120e6c532ca630b821ac42fb86350d3e0a2c27a855e94c7139c276855f0516187e35186ab0c7117ce042809e894310ec17a8579007e123c25086890be6187c3268a4309ee0da2530c01b07e5297e1cd83db07810e3e2a5838e94bb03840728014947b0e8c2dc8a3d08320d5c18f4a5b8d7e18d252cc5f10d81295e05a812086cf0e4419f8366946f28dc20c4a438a46290a52aca45051d294e295844894a302d41e84a4f8cf60e7417a85f70cbe0eba526c4950949292e29585ca94930cdc2d14a478b7228f2522c6c10c6f1ad431b4a43807e0702520c219051528fe19c84e2947b0d4c141c3a308310a061418021050128ee10e8290947316c41ce842508011af635f86bc946f0ea41d58014946b125c2a2816d098d0bae17583249467115c19f83090705137600d80210425136e26d802509b9) (ReplayFast.packedGroup 6 0x125c011802109bd1ab600e807f00f61ab2322c68515ae0a32185c32b08d60de418586450725312627d850303f5311e09a8234988b14a45264c4381920f2c05b4c4185ce0bfa61fc353071530f61e6856c987706440b94c39897a168a61bc12f02a10a7e11881b5053d30d6256819914990bde29382f7095930ce0678098985b039c3598c2c98632e2c1524c2f869e110420a4c2d81ce2e2c15346b38ad61aca5c5c513036a06dc3534ad180fe2c4a2a3c2bb0b8d10a656884291715083e2a3820e8d6710641ac86b298570e8c1e74c29958a039c28982a694ef125c53b4c27869e0a0a612c0e717b9308e05a83d4984302541d64c1f84560a7a60ec12707ce123260dc599075d3066094848c982f0f942d185a7033e0f445288b1104fd30565b282fb05ce0f3a346c68b0d011946328868c82b306640ac4c1389a216a2608c6550705303e13683d90b4d3036111856c981704ec2564c09825e05ba603c27515012e5e2dd8b968153003c00480a917a502460448c02811f02dc048808f0ad9301627d850906e1300e065809a980314a4253438d8a06144c1b94387870e0e32002c0a5000a057a5ffc0d102552ff6108819b17f706742d54bf9821217621fcc0d307f12fde03f8211004204aa5fac07b16252fce012821097e3088c1314aa7816a2a9c5614bef8a8a05b42614bed8a5a172a049c0930ad92fae043809a97d3128c17f4be7805a01223e7c5df0bc61f3a5f2c2e707ad2f8e2f287ec97c31e9c3d085e30f512f7e2b4826697bb0d4c20c4bdb832a05525ecc05d05c52f5e1d183d094ab117c52a4bd5865623da3abc56f0afa1d5a5e9cb1b07a1208e2b583d082870cc4411412d825a050a5e8c5e10fc92ec62dd8bb08eab033c050421b90021d544208a6b0df504f610d813d04752eae5d587e4978b08ac5e24bcf87b60e6c1d84bcd80f601325e5c5430a292f2629e85d2978f0aec11285c70a060a92336c22b04c90fd61ed839b07ea15f43364bb9856e17fe2ba85fe976f08ac16c8bb717712f1616a81b1054d2f0e1a183688c1719ec3054bc1963a0a7a5dfc52d057a171a5dec16d04d52eee13a8ba497730b642ee4bb78a160a9a5dac2bb0e852ece29685c6976308ac2b64baf88fe0d8a5d6c13b05e212b25d5c5e10f952ea600d809a974f150c18d84c0974b088c12545818b021a8a5d1c2750b4d2e86111827504912e7e0d38514973b0ff42254b9b85ee0dc25ccc39d08052e5e1128b1d15052e5614d856c972717943f14a6f855e03745374b91963a0a925c7c34d0d7d2e362798400856715dc29082b28cdb0ec4330c6610cd91cae29e872a8d0703743414b4b8aee2d2a5c1c21d17052e2e28f8b2e85670acc2e04b898922163c3514a0d8a7e28325c3c34706861fca5c2c5ef0d610fd61cd83f49707085c3994b8189ea2d025bfc21d051929be537828c8f0b01ec1b8475396fe1d4c155878496ff0ad4157873296fb06440ba4b7b89f617725bcc317002907460e8851496930e6c5a4414f829e14a42564b7780360fea5bac1a3051d2dce2a5851496e306ac14f4b6f844a15b25b6c1ab15052dae0688026957f0d3c55f4b698882122a5b3c60d02012d9617482fa96c715042ea46598afa1a8a322c6450cb12d86345849e96bf002c11a4b5989a22d625aec5f508052d6626084c509f6151455d8b5902dd2d6e2a284c096b304bc2534b5785ce0c725aac51b07b615e41cd842f05ea0ebc1b18b538c9e19925a7c4d3169e168a5a8c44716592d3e2a08333067613025a6c3ed09a6168a02ac1b300aa07ea5a5c2b50b812d261ee83c0968f14942e24b4586660cd42d144a589ae129217cc52705f229325a1c1b103fd2d062fa855e94cb0bd45324b3f8b4a0cec2d34ab5867e2ad259ec0d507f52cee0cf84de9673067c2714b37833609fa59ac3c10cde19fa520c1b1053d28c628d8a40941316742cc8a08940f28c45034a65884629943434b33888e122a598c6c10cfa1a1a597ca910b8117fe29085c08bd717ac2ff4b2d8a561712595c5010b8912ce2c686c50d861a4c33784b307821a5e26483d90b55107e20f83430d2d2ca62a485d4964f127c1d786670d192c9622485c4964714ac22285c48d3f0e4434f4adb86a6110c2084ad38a56171a518c59b14612b461d084290686100255fc44108212ae628485d4956b16b40d282af15712abe0ce84de95430e74536c347080129961d78a638cc619fa524c3a30821290617a849e947714642e04a37833a138a519c5470ba9194e329866f078128360d08678870f14241c3482385ce0c82343c3430d0d1afe2a18abe8d6b16cc56d46af8b5a2992356c49514911aae2488aa08d530d0c53646838b661a0a353c5b9146d13a62748a62894b125425246a58b722ad2250c52309411a7e29b8a32896b124425a469d8b662902259c49109651a6e0cd88228d3316bc50646978b622b4a12ec0c704b91a1e2d88aae896f124425b428f8b660a3a24fc48f093d19ae2d98a3a8cc31ad433045ef8d7e17ba32dc6bf0cd517b634d85ec8c371a6c30d46298d3618a2323c69b0cb5186635486188c0b1aa430246458d52191a317c6450c5d183e322860e8ccf1a1c33346518d0e1942306c6870c1919e634e86968c5b1aac31646638d56198a321c6430cf11976321865c8c93190c32445eb8d5e17aa2f4c6ad0bd1)) (q (ReplayFast.packedGroup 6 0x6440b84cab8a12106263bca9f080d0bbe17783ac986b30d42718a4c967332a4012833916712aee55d8170967305442534a3f894e12b419c8a3f167231da010c0210322026c1264ca9895a30d40a84ca78d2612e2652c22b05ae0a9a54ec54b15391aa60d882db054d13e61a184f90cf22b5c34086a8994700b40254ca183622a0a64fc057070d30c60738c30956f06bc0b38138845315ac1148ab70831104e209841507560d6400a4c9787520d5c2084c1f828a04e230ec51b091e05040d082b10d2a18745214bef8356307a18eca3517de0cd418e4c6587462afa5e0c00b03520772490c03f056224825c8c5bb17212c762dd8bc087eb10cc1fa4a6f8b762c72014c02918c929962168a6e941315e45324a079412281a11fc21d192d05ee0cb823e825b05ec0964bf184ea2fc25dcc43d177112d62c384b495db063c5764bed80562fb2604c18d181132760658bea98830cc4620434180ea0d0264dc33718c52d5e1988b56951b0cc45464c998a9601740ff4c9783460b341454c858452321264ac0dd0809324e230840499232b641484c8f94b2174a56ec33b07f5066e0cd8adc991b033463641f5836607d401a4c8b8a020e2a644c3e507a918563148614990f00e401b8514990b089c00a4b6f8b762dba5c2c22704522b021b1c33f06c52c065a58217170907f61ea8b01079d07de0fe850b03ed29062688bee882f08ac520408b8196026c5f5808b082d320e0168046906f10f441b4c81835a00ea33bc109082917ee2fd867707c131fe18e8c6b064131ce010801d0255077e06a8c72812b121c06983fa8127025404941d583aa140c0ef4c7d8012011a40ac81502490bfe19c82fe988b0cd4190415582a231140aa4c7b86da012263cc2e706620bea63bc19304c531d60158075009131ce0cf828698e3021c62d4c6f826208d2636c0890135095e00d801d04ae08f413f409d8112027211fc23f02a931ae2a184c2805f00bc018851497d30ce45f44c37831a30da632c1e500a12fb603a80468ffb01ec01347fb857e2fb23fbc2e9060113b627687fd08621fda276c4250ff9070e21e87fa837b06f427681c298b7033c04d4a61803e2982429c90701da243a13bc52d04ee171a425c85301ee03b442541dd83ae077403e804894f729ec576826502e52f6e3ba8867859a1d8a031c06310cd2a56060888090a72264075885290f3125424d8bda8187030c042809a8617032c09542e585ca0c2a24ec87901da21ba1fbc06900e221621f6c36d06010ca61948878848f091c62b43418056017a194c0f7108d09de194834101aa0afc13b85050a1a159c2878497093214b45a8875507da0a043f7880707ee316c024802b07160c7c54a43ed98ae125424c8301092e0fb41f285a10642127260bc2f50fe51276282850d070a1254444887310f6221c43f887d093a0de440e434186823192436c87d077a21b2403c01d00360a1a3f7c023004a0a1a1a0c52d04ee22bc15f832901a22d4462f8341100e305c3f7887e982f125c24c8321004a2d1414348078ace305c52882808fdf125424c83010a0a14342b38385079e21f44438379077212543f78c71100d0d0662f8880865309dc2968329068222be24385c486830d041948277057e2d44634888118d2169c2ce88ae98d3032c0504875851a03fc306863c86170ee4185432986520d0615f887511a216941a04877810e027a1a0c8770eaa0d043f148759896028443b432990ea0ca413b82bd057e125424c852d0b3617145a885a508860c04634809f010e1f5c3bd87c10f2e037417a889a98d3166c457c49509320c043eb8c710f2d21d61948277057a0afc29685c5088622242d28755013e31a4043877b18de1f02194cc6b057e09dc24a84970a5a2d4426d88af0b4e1d5424c849707ca0c84232850f092a137c5578871003a05e40ec80bf009200ac43f887510fa0ca44314c6b86763196246827698af125424d8c5684ef09dc3e546ad892a125c26d44e18172029a1a0c5990b36233a13bc2770b260afc24a84970a5a31941a086ad162604ac011802109c231a663588d10b3a23f2632c2770b26125424b84db18ca31a445b4c658b26125c24a84db18ca31ae24a849718d31f6c26587d488f7015c1c5447788ee120423d88f888ef23cc23b88f098cf0a4462ec4f7080d22be24a849b0332055213bc2bf0fc614b43e58c6918ba09dc45785a70eaa31b44384b2794c60ec245ec51b05ea2c9a457c5a11153318445742778a5a0afc3f18c6918ba1f2c24a85a504ee00940cb8c63115222f46338c6b18c909de15f87e30b461d542968c6918ba09dc3e54c7185ea21ea637c0dd114d09de5878495093605542d18277066e22a4636c48510fd09de13b85a4915312544548c6d115931a615f8495092e126c296801f003a1ab40aa8c6318d222a445684df18db22dc635c49d0fa931a63e58473090a23d2633c48511c5319624288f6917b121445e4c63892a126417f48af915e11fc4584c61890612144784c5f819a0282628c90101de314262dc0d5004e066c62d4c5d86822c4c2d34c5b832e076262cc0e501c22ac262bc19702a920462e6881b1021315624a84971675224647788fb077a22421a0c6ad17fd0bce28d82f306820da2194c37b0651314e0cf827e98a3229c48080f911122184627c087189b00b45584c4b892a) (ReplayFast.packedGroup 6 0x1f2a31cc7430c7217943e5866b1a732ca459887bf0e26319421e82af059633bc3d84b319652161410e8b310e25333e33f86850d462b5c27a82908cd704fc3f346398cd61f945918d250a56171c15487bf0b0a08741ce856f0b661bac25080dd03460b2414885d70c7216043ed466b999e04fc33587ed16461f12335c7cb083a0e742b7813f0b0a08742d987ed1a4a14ac2e380dd0de20aa40d1866b0c7234e431e4ccf96a21f92666c42708761e3262ec4270f85306e1ce839b10512f0621e843b0f310d8e17a83628d7f0d4c35f4b77803e2dda5d6cca300960d64141436387220d8a598c2cb09412be60d18c908dfb09bc37e4751843a2be237bc6f71a4a1d4252cc7cb08aa1efa41dc79f08aa1e8217ec2e705f91b4e63a838a8cf3123c28d85b30a7a069433c4657828a2f022fbcbad1485128606e84a0899f16d432b44a18b6615bc1ce8c5c827f04fc666449f9662174a1cfcd4908c2296209fc13f06d30ab415586eb05e734943a1423f855a0aac369413f893e29a42f185c70b92145c296852b08361f2c37584430ade08fc31e85f50c72161410e85b3199e15bc11f86390cc618ec327868b0bc61fe441d82f5094217dc01f8a31183604fc179836906d6133c1cf46c98a96353a204cad70d9218f42fa83a108be174c27784089a9f01740fc4d15968e1f5224fc49f199b177c3f245fd8bfa16645b0449f893e15bc1668585043a178c3e587bf16a233343ca449f9a2a0aa41668585043a15bc2d985e30f962b6c2218ce707322d1c06c8b2309d21f54146879505ea127a68acd4f0ade0aa41668585043a1e943df839d1a29353e1548d4f057e34cc2218b23168e1e943ea86eb0f2a14ec247823f197a18ea6a7cd4f0a5a34cc22185c4999f0e7406e8cce840b05f41024d4f85120b026a6c31b07ad352e23187aa9a67178c3e54d159a2a14ec2308d3299db109c6764d498a7611842e94b2b965610526a3c53b08c6174a2fbc1a30bee350a5b3cb670c79348e2a284c28bef17dc0df4cdf8d2618d2249c48f05ea337a10fc493043e17ba668cd230ba933263e787d098bb109c6648cd118b9195e2a58b9e8bd3125c66b439f873e01cc19f83450bd2195c1ca4d45855608e260dc56f18350a2e1458ad595aa17026a1c2ad047d18c60ae86390c620952694c4271a51350636185d2971b1adc35886a30cf62e32653cca70ce118fe1d184191a822a12149c63f052535061a7844e9a7f10f41578cee98bb037462e8292997b16cc0d18cbc9a7b0d3c2228a48997b0cfc65e4d3b81ce1acc6144a8385762a0c2818546972f0aec5cb4d398d4617d427984069a6f29f41334d3596360f4a699c6c10ba52b7e2c1856f07360f742f78ade9a6319fc2004a638762298c2004d2f80ba152c696ca9d0a2607ea60dc2f5183628c2694c39d0ade086406e82ab1a52101c27b84f30c3e0a42695c56b045e0d5c20c44b98a6a12e216ac2d5053e05c252bca57049934a610c856f0cfe1a142fa86630c5a2b5c1d882390522165c27a855e9a4f0e8c528422f845a08ba692c52d057e171a691c509050534860738a84848309042b64ab995722922683cd070505295e0a6814702e1165616f8a56893f123c31d86390d161a8c2ca849e9a3f057425c4aa188c22a8268ac5b30c6e345268ec2df1501296652c8a6c9a370cd41ea4341868204625f9c01f17e5346617085d89a2f14ac2a346b581ba1ad2680cd01054d32d616e80e71969345667e86a09a270d341b84bef857a2fba669cc8719a50a161428bfe87f72c4c069801f07f50f0e05183c29a2310746884b9f8a5a09dc5cf4303866e0c0a660c5250959105e20b8cc09a23114c5504a09873a282259ec2e1016a047a3f7c7ef1679343e09781d8812f02cc1d380968b0312442c04d0d994a342e07180df1561342658d8c3d012d341e1148d058a1a15b2677c21d0aea33ba681c2d7185930be0738c2e9a0306ac1634229844e08a2260c543098133fe642856c999715d42d6839b199533f627a855b051533be1cd8cee99f70f945eb4cf988ba2bfa67bc2a7054608941634cf5884a2e62679c54b071533c60d882db05452ad628f853f156933be2c886ae99db0374662461b8a2607620afc15f0c36181a675c02502e133161ce8cc499d304bc0b844a98a5212a2665c49119950226044809e956f08b455b4ce786a6105257dc01100262bea672c3531539338e0b38bf0947f088c5548ac3048605b451f84da977b0b7c5de4ce18ca22f0a66fc3af19bb199c2af4cdb892214dc33c4cd995b20a3a66bc3a30ad92f0e2118bc281af0f9c06b422f845e0052016c02d01d1335606e8cb098cf19ec52d8c6699a7024c074460b9962182c0814c91992232c2668c639199f101c27986a2999b0e7406e8cc91961332e2c686a2983f089c60f4cc98b6619fc34286a315ae13d41494cc7866e0bea658c423196133161a38406983f06a460f4cc1895a33042534cc385d2330619c82fa997f0d341b941bf807e148c0df4cbd8a4619e265dc0cd17d532e60d5822505720a925b6c2b916d90a1600e801b050932de5c586b3054932d6153850b0bb932c61ce8cb0996703dc48d4cb18686101a657c0f7121932861a68a9c959b14ac5664417828e005216ac2d5082d149e16d8ca0895713445ac84a709560cc4173852705f50c6618c8014995b))) (q (q (ReplayFast.packedGroup 6 0x125424d81c9032a054a150c37306010a1e19d84de8407080c24284831459080e4f5847f13cd06462ef87e2812f0b5c2ec809d16322b240c8822b18520a84143809704060b541548c1d0fce036469987450f821f342be839d084211545cc867f0d0a198c30783450761087e10f8cc90f990a8604e82d70bb22e5c14ec7e30fca177c3f3421f843e1fa42f087ea843f1f3c5f141b7836e038c652420385ae2b2458c80b501aa025c07180df0405025e16b8ac9019a035458c8191045602d4153829d012e06dc101c16b063234d204ec2d704562c0c5648b190322080c11582d7185217941508bef170202d460385bb1606027410f844b076a1ee44d785d115d50ed616b821f05422fbc5e842a185ae2b241158b0316320644614820305420d8e21984270f710d1624180fe85430a8416b8ac9045630a458c815b0322179410f80b5180e30dc58182030b7602745d88a6f194a0e9407183a7002a05ac06c8345155a13243ed84b50d1e19f43df8a5917310d163a186eb0faa29640a08984860f1e943ea83630f290a8615082d7016a301c16342a184560b5c58e429d8d5206d40b8423b9a020a8211cc01302d60c7a110c4fb1915087e16b85d90fcd080e05a8c8907ca168c60c8a72838310cc350413b992e297420940539a0a1de4029813b0fce1f940df87b108b21f2a0dfc44301ce2caa09dc3a301ce32d2029cd050fce1de402980e70bc2177c3f18c2d05ae0b6c38987cb0fb60a743598cb7185e04ec6908ce70f62118c3d2413b8f2a147c15484390aea170435b862d0cc61ae431087650b7a06fc15c8743042e08e411d826d027612ac3ea82f50d121a5c1da41bf892e1e5415485b90dd60b1c01f81a116de0704646840b02761ec425584630a622f2c3d240538bc2177c2e887e3185a039c29a8587092216b416b82db0eca1c4c3e58cb702ba30bc15487950a3e3434562841508321ec420d839908c613942ba87430b8232e435c86b70d621bac31086250d26332c10f81a1037e12e4110869503da080c18383450bd6014a686c3530f4a118c3d88cfb07ca04342464aff88760bd457f4d0797da0e1a116c22d0ad934162ec82dd0ef132d63598cd68cf3039c65a856b0cf1286e23f8a1a96cf0ab401f8b6716e933fe1c889b699e70a0c28485dc96eb0ab45ba4807900e2ffa0f5c53903d510262c4840899df148415b85c099c30b34677492f887600fc025892e84c7098c0888266947b13c42e945e9869a33ca1acca3d0bd20a0c1ac8d2a954716345514cdf8b7214341ac8cfe99af16e4682841895ef16e41d18d068d5f161c2e946318b1e18c232cc39d0cb10dae2ac854f0aa6156c357436586d613ac1b241eb85961d440ae8af703d506d611881b5054d101633d86bd080a100c27785550ba52a8e29b8aa299270d1c6494cd5887e147c5a54c8d8b72335a575c4271375093e40d8aea84930924646824e9957132c3ed4ca78eca0da43bc4c8f94661e9233cccab0bb90a7614e8b8a885f123c33c43638a361614217836298bb00f46024b498b062d2251ecd27152e0ccc51e4759859e0b443ac43df87be1f2a577c0c100e22bba33cc51d1419194619f867886c719441b1407d80fa2f9a57fc03f12512a6e57f8425165d282e50589f0878b028c0ad8ca70789187e2d7821d0c3e2a6a611c2f514552ebe2c5839e956b10fc55a46898872161434485c0869f0d3c20c4b9f862a0f5a5c6c45f191e1a625c0c43d18b92dce1c8833f16a9282634386810c9e0d0c17a851b175e2822593c385154f0ccc190421380fe084a350cd11073a2c9a34dc2170afa1a820b0c0b50a96017416f8595023e2dcc553816702c22e045e98c2307a200dc187856b03f61a6c1324b8181a6009c1998386954f0b7c5538ac319320c540d9822e96e701742a5807f1a592cc6187838695b7002c00780e88c330e8c56d40058c0a1864002409981960262582c58505ea3382580c04b194606dc1524af983622dca56ac3a108ba29b252dc023025528c65568c3709851ffe2da8c0c8053019401447118b12351a2f4c5b90bd112e62c384b88cd716d45cf45e58a1e34322c2c579146105ee098817a89cb15dc58044a1803a13921b4c56f06d219ac250843d055e2ca45b1821d0b0a147c2e086b70d62296c3a8870919961c42250c66b09420da42b785d90baa10f41648509050603642c2851f055e2b545bf45858cd61764164836916522d8c2f287ff0e360abc2c24a39960a25fa1b4c66b06d21f922c2c58514710da61b4858516522d8c38987db059628e63a886310c76166c66f4631843a18c43a847ed88861e662c085c48d470aac15687470fda17f669286f089431efc10e8585027e15bc2f284a116621e6c15786a28b0313ec2ea44a18f7e08742c284a1059615bc2c086a30bfa179459487048b030e742fe856f0b0a08742d987991a52128466a82ad059219fc2eb85810e821f7c69286e88f3317942c285b31a520ab436e85e50f32349439a46a3873a16cc06e8cd5170232422fec5fd0bca04fc2c2821d0f8a1fb43cd8d390e8e349406e8af90de117f62f2813f0b0a08742d982a90f8a1fb43cd839d084629a43ec856f091e124c17a851b0bf918e61ce8425171a170427384eb0d4619fc51c45e58cd6179431c87e516461efa69cc5b31a5118e62d986390b0a34a22f2c5e51a72) (ReplayFast.packedGroup 6 0x6521cbc5c50a5a0b020f5c1a503d50e4e0ae8aa280c301844aa895706f2254a1c4c23d161d0e062d884f8869f0b3c0d286b48673109c55043318aea118454d432d842e0652191c4250aea147c597868685fb0e741cf42a18a462b3a123c58b0c3d08ce22f8428832b123c413418b828224820c4c6450805061629781d88307243c4bb80eb12d106062bc88bc82ff0c7c1eb4179816a0f4458b856b1779057e1118c8c819b064c19a84bd09bd030619882fc8117037c11986a8810328cc5b1832280c7113c1a7844a80c30184514837b144d01861c0837d1449011e2198427106d008e0af80a48033011c64d8047092a126417f80470542125424c83ed0102008c00c8181030a05fc0bc818900c20ca40ca887280c3143c24a84fd093622e421c8c56804700640bf80470542020424a849907da03345f5808b048e061442780eb112900660bf80470542020424a84990032008c1f680cd10b62fac07588a08047220400cc081024622a40238495093200641ae83008033011c150808100c20a84196817f0306008c04080c10c86018c00c865d01d6062c43e8cbb1139062e0c580cd072e119a0c5c87f06f2221a031c0810182006432e839710b1008e04080c1008e125424c8c630602008c1b683f7003219741c9885901d6119a030c06100c60fdc0158c7a83070f4c02341818302022e04588608303011c30982a082ff011c1508495093205fc19c818107da21820c0c047054205fc19c808107120cb424a8499060231041b6885b10b221442cf848100e2060406188468303215c42d8849077a17ea0bfc50f0ad2125427e8497093605e40bf8189031606140c088c7117623040a981950f9e030c53d417f82f2125c24d88d1030e05fc0c188cb118a22fc0b9840b0f9d022e040804701d6222404588a686730ce40408389065a0204034804701d6125424c8c630602008c1ae8467003219741cb446790fe2fac44f43d3892a310219ccc6101010a860238495093213f419c850d05410ce6040833900e201bc03188f3119200ac54380fb11a90ce6023833918c6007c24a8c4108e2020462883d3110603bc43743d391022a542b3832d08ee125424b84e119060f4c13b84b108ce10f44178831099a132c2fd44b190da220219cc4b117d612c405083390102091425c80ef01da235a19cc08108e20ce40778466867311c42d483390fc512e645180fb113112c634a804688e311c40234389818202fc467406380e2018a19cc8a1114e167c44b40818102011c1c48047193612c425c83390d5912e664d86750a0a14342b38569092a3104087810b020e177466b83850c2212e43e544b1808e326c282850d0ace125424c84b10baa1f9c23885a30602310455f83cf070a1662233c5a31202119c47c4599892a125c3508191101a23ec48185990d2e210a356c6ad18aa169a33ac86b0b46119c43446038a0a14341c543b587360eca1c4cc9b08e20ed2040c04f008e14142868c9b0cea0e243d6876b0186180c040879c8ed7011c02786750f5a1434282838910fa011c64d887f110e22041bd876a8f5b19d464d8567079d19d6282850d092e19d23b5c3b90f391a560118c628ceb0e2c5464643808e184e24a849907d918463f38567092e2a341eb881b0c132ba44084081810223d41bd88ee8c07224430183b907762232301c8ed077e223a270c08d189911c624a849905fd0ed645b84711161022e0438c630046026a040c37d070223aa023c0810116122c023408b810213f4286836f11ce21ec04585c50385020643d80c309c2226c0238081115a121c47288e3065614142ea87e711d221ec06584650ace13f444583d10fd202f430886090c8602841da83e1119a177c12285c70f69138604088ad02121daa238c5a308cf16643f143b591ca09b42ce85a70fc502064748081024612340234081876a011c232887b18b6238c040807110290ed6270887a86c3161c2e3408589fa1712023c04711ce021444d836101e621521b0c0470a1a13f41b0836f18e90d8643d80c3010a21ec3018118810b21ec0428c4f10a9021643d8695007a143427e804706ea219447388e90a0a238c1c5836108ce0df43f84047810a238c474887b0ace15a4238846b115a23946388046810b21ec04288ad0ace184c44d808718e223941da810507a21eb2309c87b0ace15a406c804799ae011a308c0830fd2029a301c0cb00f604aa023c50d09fa300c2258449001209dc1b88785008d021643d808509c302e4061888a810b23a4471807110f6049430886130c0619d441f88e518b6020643d8081010a222c3f484e0907f238c474887b065620fc3f483b5010a222a41fc3df07c10ed647485050a1a125c24c83b70772238419283b515611fa61db849709320eec1df88e5154e23823e7c569032a092c43c476b91be141447485dd0ba21f9a350c191107d1a5e26587e28bd715a42f5469589361264019808700291a260c981728cfb008c012827e8963125424c8b5106010cbe25888ea865b19f4197832d11e119f65ea88fc896323dc25888c28bd7342c3544587848a317a298c07f17fd12e647a847f11f512d63bf82cb0ed5102e061840a86c321541b088e28873054c12181da8827061c0378206881715a424b849b04ca2bb45ef43b580b20e2a1b9c495092e0d1600f801d09bd0b5622887c4832b)) (q (ReplayFast.packedGroup 6 0xb6411e8837027212b42328b3b064e019c02787950bce1b2c323839500c20df41bd835f1255097612e82e10b4e168c13680d1033e2ca42ea8b6309f6171c1548d19158e09fc692843885c3121c3cc425d9652175427d85410b8e2fdc17084e517fe128c2d1825d0689128e2ea84fb0b8a2ffc00f850917f220c2170c5d509f617142848bf90b4e2cfc418425d904e128c09c42598baa1424418417b82f6034e0698799090e2fe42ea85090256007c41840818b460cd451985d90102043458b417b84b609642c081598b4e168c0cf80d1048609fc0ac817b15160b8412e85d885c30b8413541598b4e168c0ac85c30946209a13cc5a7048603442d1819f05b217620acc5c5168e1724296824302b1096e2d380d10b462f3468c8d2518a5096640d85a30b4e16d413c8759003e315441c825b04b2175c2ee8837102a0d1241ccb290baa150430f47598b4e168c0688759169e2ca468c861e903701fc5948bfc84f304e413c82370b4e034440d85a28273169c06885a30b6a2fe42ea84fb0a1615042e381d9025604e41a28c53104e08f42828837998615b213cc5a70baa176427d85c70b0e09e408480299316264c4c18913127625ac0dd802885b309fc16c82c082732e8c5db82c0807728cc59480d117f20cdc36785d9162617545b18d19021e043400e807b09f6142c2848a8d04fe2df42e3803b07ae08f41218139163520be03f807b1466169408682dd0baa2d8c27d850b068a2a342e384a3105d20c636782830891209e4138a4c905f0f5c0ec856b049a0b02413c0d1095a090c40dcd1918a516062c085c6902b13ec2564117816e045a37cc3a1166a2b52335c3e50919146e2f5851a876715f41d945ff892e3032212c42519ea2a442ff43df8a8a19aa05ec08306560f7c05e42ff894605ec17f856c8d9f034c1f944398d9e1b6a148c5890432117c21c8290830310ec0c046d788862caa367c6cf0dae13d437c429181ba0a4456c869882e704d40b94811938a12144e6480d88de11cc4e147f7890a26da3f8c0ef13751fa664f80268f9f01e401347b5923225bc07989ba8f5b048408d8077004d1dae213862a8eb3064c013462b84320e7406e8c670c551cae1cd8cdd07691b4e29e861c8d6b15e45278cb0826304c40ab46af812615b45af80e88d5b1a542e446ab8d7a174a351c0f712fd18f631e899c890712142418a2e87030ab41c046a19a36168a34dc69b142a11cc4ec469b88de12144ed469789a228c2127c81b049d1a4606e80028c1318242418485143118264f0847f13bd093e304824f10710e060d1852307010cb6196867e84d32a5c05a80cd04d107062be81c08d1b2fc453e8af48ce709d42d2428f834a0b3c147435786ae337a29cc5391a3d18f64bc80f7122111de01f84768c4716c463b460187020f862ad8c9087a706640cf824c83ff2a7416f85131582059c64c416d82da07fa0bec5350e5502f605e83e10ce60f4a028c4211929008e3ac86ff059a1c0a002c4950ad9000e04e845516b900060be80050c02014400080030045155e1a986d289e3046c5ec811883ff150c263831700ba0b7c0ff81b3035e08bc00a80af17790a661678bc8851b0d0c21584008313162c04e85f508aa16bc20e839d080213bc27985d30d361b0204ecbd10d8e115404e85d309e20624311863d0b8a1724296852b1a2a1bac3ca840505520a640a08a42813b062431e855717a21724146809d0ef1167e26885a4851b0aa406e828c880b03745ba41898d2e1b1c0c4877908aa1a343ed86a30e2602745e44299976a1de20c4c0dd08ca0ff4225859f07fa115420d84050cbe06243bc8465089216ec2e182bb0d221a8453b82990e8629bc20587b08d430e7420d81890d421de2351c1b10b760e7420d846507fa112c2e186a114ee1122350c7a5013a0e7a34bc3fd0d2d167e22a859f08ca2e7234bc4650896119434aca530b8d1a4636384550fb61a3629a86ae8313115420d839d0d8e18f40c482a908ca2eac22a859f94d2171c29587d50b3e1e520c4c189051e155c51e462b8cbe18ac2be83cb181e0ec2060c0c10fee0c0c1e7468799b2331233cc147157517de0c68ce886cb00fc32786210bee0d9233ac04b009a00245d4465d832e09fa32cc523178519160938129004d190e29a830908c61aaa1adc2d106b518e62c4839e8c6314f4305435b82ba18c201cc03906b515ce2b98a3a8c632a8c55287108c3f05d45be81930b55185e0938b0c864b0ea41d183248a9315242a081708c270cac57746118b5a18e2127c465049d182e2c48b8c8b3f10745044599855e1a8a205c4330815158e2b181788a3716ec57c422d893608b223dc34d08f513e628d8b0489eb0b2c31844718bc61f9a1e5c57d08e1016e1aa805a86670ccc1e544e580f62ffa266c2dd0cf112e62238acc892715e424944b18b5a139223bc42b0c1500860c6802088e308646a242ff85d20bfa233c2750e8502762c587650b121ec42bf809d0fc510e627b84f50b620e7432c8d30881715f45e744038d0e1a342c243838d220e0a1fbc5a30b4e067c5b543ed80ba152c16d8b4282f3033c636416187ca2bcc0b080b51a3605e2096c00d002203a2014c12d0c2e00a20d6c52f035a010c0ec43d3817a029a02dc1b300b600ea0cdc027033606742d243cb8796310c0088320877b117453241958736) (ReplayFast.packedGroup 6 0x9641d18c8d15a2082467282c10462057c1ab813b0b8607bc571877901f60a2e166876481f726a43d2403b8fce09041f583e9037601e42da8179055208342c081cf0b8a2b4412c841b191a085407d80d900761de2126cbd10fcd09063e58241158e0d92120c36504820fa42c285d9146633442db80931572170c5b18c8d16460e8c68c8111049a0f5c241831f095a017c11e85a509920c1a120c3650b0a0e8c59485b705521de43f28713086215d40d282c302be2bdc1208357191a1d94072844f042a0b2c642828b05ee14643ea458586ca15261548b290ef21c4c3df85491a22323a2a4c68515ae1d4468c8764889f0e8c2278410881f09ec01343658a920e8c6468365077e1aca1b2c5490376323459183a30fce16d40bc82a90ef21f2c3ca8433081e34940af8357047a08a437587651492169406c8d4303460b342e184c90c762d9c34585850faa12141b2440f87122c8c308840f01b20b043e584330f2a1de430985810ba2133c67f87a48c270854154803b807621d2308c7950f96291c3d2845b19fd15263f381bb07b2096415d809703131efc3e587430eca07040c487a505a22aac38942598b6a05e43088d2504b20d8e3bc87bf0f960d8c3b282cd0a91184615483890836179e3bc87bf0c561d0a12cc0b504b1164e2928c0a8b031de4167871284b309d43398259180d15261ce86908a83291414c44ff84320d7a272c54519a5136e5ed87d083d707ac3ba429b823e04741e480b505361aba0bfc4c302fd12d659481ba83df07bc0f98514890310e438f42318462089c16040d389fe14441b84023804612d4069424d848231ba0f5c70d0f9207ac3b140a7849a0dc2041c0a70106258a1e3c63f089506661e38198854310ec150441d8902184a0f8c18f03e1019e20e80668847108c35a41df8b42077a0c6c3e51855052e26c814a825f063409744bd801e3422254c2df147d0d761ae892e88e711cc5c2838a811b047c046801489471f443d084610f7112762ea81ba89072d9463c83d685d317640dd424d85d209342b58be51909096616f822304b22bd2239c3870c062bf21dfc5bb17290a6e2dd829b1a1615b205ec0bd077d10e621c845b08aa1c7221cc72708a61c821dfc83b0f510eee16f8c4884c3126424b850d0a0a2c9a092c615024908261058209004d03ee08e811904c20b8a07ac3bb01ea271407d89ce81eb03b407a89ee8777276c4e380ef142d0b9e1dd82e712fa03b44b642e785ce03d44b143bb92ee0b9c4d143b992fe1fc44b741db91ae03b4451406180c2076c4b180f312110d561aa8c808297052c6004397801604cc538439596520d021c7cbe702310e261cb82c285d30904174837b97d2169219bc33716ca017c663437992ce03ac486436f855a0abc37743699896169213fc01d04fd097e12f897286bf15d430841db80c203bc07c890683b314bc0ed41a98a5e06a40ec41cb839612a21a8c0ed134d0d162b683890b4901e603c819a80c301844be432799ee0b12173c0fb01de25a2172c4bd04cd0b86398872f06d21d12000c0bb00010b664a7837b142109e61128b0084bb09744c0425b84b625c212fc96501d6242a129c4fd0a1a0dba108c49d10e10006129800083e307c41084183819202da097c12f0a9101864b680eb122d013e0308183009e258a12eccb3134d096e075891a83a306743e741c5916622ac07a889281fb0aac15a877c81ef03dc4bb890901fa25f207bc1c501ee03ec48b41c5934603e448740b98172096a038c1c503a100160388c6f00090726280861a80d70724106406980d201aa12dc95d017625d2034c06f00d101ae034807300d6247a09ac13504be08d20ccc31f00bf126457d402b80ea00ac02f415789c6136c0cc8cc082ab0e2c1c38351064104c60aa8013025e31fa038c13102ae126c2b6406d88e6120a034c06d00d201c4491406d923a01b44e940bf95820e3a05cc0bf0172257a12cc26714fa134452b41bb97561f9a01ac1b3006a07e20bdc1bb0dcd017e594805e816f023405b415983c6079c498413985ce0052069c0230e3102f6229845b0f89020627e850d06e1019e1ce800280c3060c07b8852809f03c4484400183ca000201ec80d102100ee23987f68053013c5a88b290baa16d428280910a8228cc56982a917f2176468c810f05ba0434014803b0b4e020413684e51226245423f806100ce0df41bd892a8077013c5a885d50a1214ac589803b0f0900a62ec804f0baa00f4014803b180900a605e803d009e2d442ec8b29021e34642ea8bf70b6a1414048854117f22b4c2d385a302b2187c0688c53046e00a205ec03d009e2d442ec82dd14662ca40878d190baa16d428280910a822b4c1548c05151a00ec2d3826d017a11bc033837d06f224e205ec9b908fe26d4033c8190f021c7c27a876e807716d40278b510baa14140488b1314c200ec417406187b211fc1ea893d00c2250c49f83bb017901861dc83791009013e2da817b009e034c2d385a304b603440cf85d50bb22d8c04084fb0a0a171c0868c6d021e346413f823d106e241449b83d506be01844a0895912b60efc3c5406186be01b449e82e5127e0eec3c5404f8f32013c1708bf900c22cfc12c4061809e0b84251404f8b4e168c0cf80d104b6206c12e81b902f6164c2e685bd0b6a17542ec8b6309f6141404085c704f2)))) (q (q (q (ReplayFast.packedGroup 6 0x19bc170874516920c141848a350e8110fe1b282ab043215f43df858901ba109c2a444098e860aac3b587be832f1d5c20487470b660aac3e280dd068e109c1bd81970fd5103e3a4880b06d6200a1abc2ab0ed50a461ab87370f3e0a443ce4365888614421a2c7370dbe1e2453587a2863b28d418e82ed0bfd0cc619883450e322d4438587070a761c6c2c083650e450d16198834516a2103a204c80f0812205a207c1a50f5214fc2cc879b0f8a0374648840f0432148c2fe8746881320843a585831a710d165a8834480d7109c035436b8afe34e21a2c331199a0cc41a282a905560ab4534836b08121ce469286e088130b3c2c4839b0e220e7c362878d0ca21eea1b5c7371a4a1b7a1a2c34506d60b3c2c484630e221a0c25086c10c6e33f416787110d8a14f43fc8cbd0ded0cc659183310e5a0cc42218c97168e0c04383870508761c24387846318450cc63f3840908862cac06c87a506621ec2207c7c501ba18021a2c3450f39102615486a487df153c1bd43658b12117c24f41af835e0d920b1c54b081e058c32243c5988a0e1a199c38706660462038c0710fc90ef60c0864506230c4426984c0816f047c05b811c85d72974353418189aa11c20b1c16309aa130a038c181146601c2162c51f087e1702038c0710fcd0a3e18385a6818f031c047407180e21de417587b080e31de4038823383221f9a038c0710301053e2a1867317462d3426a83ef004e191423d8057091630fc226407180e21f9c157814f19421e543d88575046633943df414f8f620a3c1628065029d01c63d8816d00e21f9c147c2af0e2609043df858108120a3a038c16d0a86125c2dc835300e21f9c162c2af0b02137c3a14071974605e45dd8af500e20b120aec15d0b0a1d421bdc5590aa6156c2a0840686d71eac384834708c20e741a743458b121e7c52a870686630b3c1a243258bbe1e9a0cbc21915bd06063f287b10ef21f2c0cb818084a3346412b41978bb2346416481970f4a1d9410e83bd0f7d065e2ea85090bb20b2468c8b29055e1e942ba843d1a7e0dac3808ab50eda110433b8b68830306043d8414f8b7209d460686731746088c1d48563174a2bd41e982c506f6053c14341818fce1f940c8877903020abc12881970f7e10b41458682832f1e9429d8463032e0b7c3df83a119f219fc3ed8ccb061208641e28742832f0abc3df87db0742065a128c25105d71d941668d3e84a30abc3ed87a50a6a0c24231839b032e0b7c1e282c3141e0bac19289a510ee10620cbc463061216242c087130e22120c23384b283031ec43f387e50ef2064415787cb032e2d343d2843d073633843b28275174619cc2cf83d907de132426a87d5004e060428c81290f2a0cc45b487be832f0abc2c481970f7e1d0c22f84fe832f0b0c2558251032d12ae15785890b5e1d942ba87a50e86118c10c8483087a236c389872b142e29042208188832f04c40cb44a18556120a0cbc75307362e0c2c881970e661e0c21e8506832f0b34250413196b21344255859f169a2d5c0cb8130878b16345f883c5180d187e2c884b08c370d1c54f8ad48c2b1aac358461381ce2f1a308ccad04d5179e15582190afa15222c2cae7154515261d086990a8316cc667451187121722283c48f0a3212c226fc219094310f4533437986f225d2249c97101da26021a8c9c906a22772241c2cf0a821a7223ec3430da50d161a28710852f0a5c17140658ace019223ac47513490d16522828e84f719cc2d2827b068911d6351891883d311ec01340658ad2316466b400180ca00020f3c1e703d227ca238c16518d511a62838511071505ee0bd89fa87231e941c88794810300641788080889f1f5465587e288270f6c3d8406d889e01b4209444f80da27b423789e482f7282c4f8817b124d10c623a8a1a882711fc23689e885ef0bdc3db84570f5108a6114824a881f134c1888b5a847f08fc36d82b10e650dbe00f84a086cb05a40fc40038742000a16ac45905a90d8e37382f50db90d5e1558736832b06543c84337844609d469b8ba084930e6c24942038492080a183c27d081d0ade1b786d9056e1df217bc45b08b21e72124c46905ed05160a2824885ef11d423e89ec8537162c3af4295963e1fa212ccbed009600c41c54257994e1f8a069c0d3180a334a120c77901ba1efa09fc7e30eca09bc3a141258fce1dcc3b0813f0f8101be209806f024907be0f7897e82b305644c481e5126907be4b780eb1231073e23887e2839b1d741378736814f2e4c3f2403b807603ec053419b803212540c4c7d505ea1e5207dc50d18b20a0a053c03b0a0a17543f380a704ee0f6407d82bb0bd61794106818881f700ec28285d50fce029c13b82c101f619cc1b140fb8a0a17543f38569092a125c1f485a109be064c5728362814f1f2c01d85050baa093201dc03b0f9501e61ce8a62807700ec03c8c8d052a34ea03cc241007603ec56882bd0576029c2dd807881f700ec563824c814f0b6c106407987d60fa403c829a80d70374343403b8076090405383eb07d201e401485b705522ca407d8b63167a01ac3cc81cf057e2cdc20d85a5155e12b419b8b230bcd029e01d85b702f2090407d81cd039e0fac1f485d50bb20b0c284854919a23234227819b01ca044412b80a681f72ca4106403b84820fac1f481bb00f216d40bc87e70076) (ReplayFast.packedGroup 6 0x2fe54f828c8117083404583ed02ce040a05bc7e5017e1f2c0988071016e1f9c06f819082072b0454e40df85ae08942dd8b0317e219cc5d1814f03260cec14a40b7817e1f9c098807102c604c403880b70e2614f406f87b10eca162422f82d10ba61b042f8829081bf14f414486eb0f621d943df80530b12040a05bccb901be039c0be87b10f7e10b40ca405d85b6017455580b707d9037e5b682db092e037a0b1c2db00ba2aac1f68b6d016f13740c78213016d037e2a18b6d197229e406f80e30226058c2638c1f16f1058e15c81ab181208840ee40bf817e1f92081c2d10c2a2ee205fc0bf046503fe39d876104de1f0205fc7cb026201c43f380bf02c610b42d683770f621d0c3ed85890742117c15a857708521e5465087130c2e0a9c050835f0eca221c4db89a5042a0b5c163823b14f2036408186990b821a14275860f00f2107407f40bf82c602fc3d887430eca162422f82b5042e0d7a0b1c1630f621d0c3df87db0b12039c1a98c2f17ba340c20a84910f2a0e643b2841b0a3e12c20b1c5750b5a16ec24b8543017e1ec43a187bf0eca16240738353185e2f745c584150432085c28a839908360b1c18e85290cce06241da40bf9a0602fa081c6b70d76198c30683b302060bc462e40bf8a860c4416b822b160606040f483bd15e1023604582db00ba0fb40b18169023a038c0468317017d06c65638070826301c45638130832b2db465c82c901b2182a0a5c571036d04c63f2813100e2052c0ca81b10f6e1ea422e8527044a1aa406c82db16da0aa421286f0836301c411286a901b2149c15482db16da06c43ce8461084a1b820d8c071044a1aa421680d90d3217d435d82db16da0a420cac7e700e2052c16d81b1026210b40ca8cf701b21e9464985f50d761d0c15986ea832b01c43d287b103720b6c04585eb03c210b42d883fd05120e842c48cf9073e1a042fa86930d7606443a182b5063a2d2c2b98215042e145c3ea86a90eca0b4c5208b030c821f6c43b8bb1094a18a41848aa3075a0bb410482051321052e098807102961f9c21682470f3a118414d87090dc20b141a3842d0b62148467781950aa21a0453642c588c20d1c2d886b90d6219ec200855906621b8214dc1ab16da0ae465c85db0592036464985f50d8e0a6c6a44247885a16c41d0858908be177c177834719f20e7c340867f0bea0b2433786bb16da091c38a82c50dd9091e1648589048e1c4c16882c50da90bbe22f83a1085a1c1c19282ef0dbe2ee429e85890d6e1ac433786bd0ba60b2416882470eb90bbe5b68cb905920364179414b82961f9a153c53d05a2085c5c48d40829704c403887b1085a16c41fe83a10b121e9467c839f0bea0b240c886bb0e861c4c66a82b316960c7416887950dd6145c28c82150eca06ac3ea82a716e21794581814b094a037c1df802705de0eb40228b9a86631484506431d8d7615dc5a584e70abd0b16290819599de153c50641318fca1f9c09880710f961efc11280e7185e30b465c82c9032a1e9416287110f610b1636085f1178215d45dc85c10a3e1b72148cbb90dd506561548c3082631f9c03887cb05221efc2ef8c2f185a0b2416d82d70f4a1ec42ba87110d861b042f88131058a1cd2098c5890b5a335438287970eb60d6c10b879302620652179c79d0c621c1a148c2a9056a1cec10cc0e7196d06de1ee8078822f012c0268bed001206dc00d811680e301c43bc41a390ba2a7a038c14714661f9c3e58071028e1ec414882190b120e7406e84270d322d4422f85f50d8e0a643428ad70e261bac3ca854b0346148c01f84050686096442e85cf0c45086614882191a4a0bcc2bf8d390e990bce3d983570e7108661488427073a03742c4869904320bca180c34307020ab41f742918f7e110c6738c9716462d1c2e280e5060214b4025879503120a4437542e1825a3082155ca6b0f75051e3bc80710f96051c5948d190f4a0aac676868515ae03742ec85d5059213ec2e382a900d62dfc0d2870085571fb43df4197805212320a3c0710f961f9c0a3819705560b843ce853b1a4a2d443d580dd084e0d1c37087b306ba1e2a170c331032e051c15585b50b121e9429d8463073634945a882e1084e33b41a3839f0cfe0b34337831d084e03743f186eb06bb15bc156837b07010c763cb875b16920c7441542e196a2349423185b50b661f043c681250dc60cfc18e81a30a461ef41848cdb0ce22d22155c7a50f6214ec6928b510b12118c1cd87bf01ba109c676860b0d0219fc16482cd0cde1e5412386d5055a068c1f08cbc848f2e8c60383d90785051e3f381970886091c19885b50fc61e9465387b102760c741cd83dd156e1f6c3218147089d091e0cb84430ff6325c1988b51168e2cac1808ca3048e1bec4208aff1001091e59580e50b920aa464b83010b8a1fec123882d0fea2bfc37a42478a0210441cc8c9706021fec123881d0de61fcc60b8291807e10ec494424788c60aac21d87910dba123c2bc81a30276091c148875a855723fc515836303460d743c8813b052215e4123875a85230b7c671419786ca10241488757032e203c41a88290e9e306c69c842719da19fc331862d0762165c1e5429186ca1024148840f0f5603741ce8ced0e7208642bf87b284330aac10c857d0a810a461988365081210fc39d80dd08be109c34c82910cfe)) (q (ReplayFast.packedGroup 6 0x3fa07ec7cd01fa1cf20e9c28108ea06a40e441cd8afe162c3b341c9932a32bc4ba400192c2261c49980011319071e1bc81a903dd04de6138bac826b311c0fb8022817702ec4b0405f874604441eb80e701c204d42dc805f046a0b8c09b86c91a460c7a081c0a5020507060e381d30a2906f617285a8836f236446b86ae836b005458d8b9e82cb0c4c0b2864483631bfc37e8714835b1ed40d480f39332259c079890c8357305459c80c081df03bc0d4c1a901fd05b63f387a50dd605b43df41a9814611843f341a3937a27544eb89d100022512076c0ed133d04e60e4852f035a06a409c837083431e9423089b4832b0b8c011863c831f1d8c3e887b9175e1e820b3c3eb07d2009a0b1c49709c902f605e84a282bb02d44118aa8828301e4639805d01a202d43d6413d816a0b7c1a04131909622aa081ca03137e27f4081894a822f059c3784103800227d2076c97b01da25aa07ec26f0ec5036e4a68117138102a62498350814b0e443e540a3839a1e9a045c1190056013a044c0a1013e1d540544079803e296a033c0c5011d01765ff80d104fd001e3d88743000e019c05180da802f07043e0400780ba019c06d8457002e16d4003807900522c8c2ea83910a0a27a404487f680f3115c23283f107b62c8c1c88a2e80bb1d0c06d806700f2022c22b840b0cbe1af43f385890bc61c4402e877b059a0b3c18283090ece1c5451a87dc8117019c06d808b01470f6c0e087be8117005c03c806701b62c8c205865f0d7a115c04585890e2201741828309032a1de43ed82cd146a1d92045c40b0cd218bc33286550efe1e6c1e58b730d3e09b43ec859f0fc101e603380db00f20294081867e80f3019c06d80170f7e2c8c5df87950dd6102c5a9836680cf005c00387cb00e206c40458bbf00ce06fc5258a690e6e1f9c368873b0e6a1cfc5c38ccd15422a4c150406780ce01e41d0801701161f2c5258071037e2efc3f38589002e29a42e485c70836140c1cf85db0592058c15182b101b205a203cc017011629a43e58a4b00e206fc5df814a80cf005c0458a690f96292c0388007177e0d1200bc7430f62001c09880db00ce028c00b80fd0efa34645948b630ed21c5c0ae87de802f115c16e84cd0bae005c3e18b070fbe163403c40a381b6019c0038131086e028c16184370146115c15a85771a32176446d839b0eca0b243bc861f0b22085c27440a385ba13342eb84570bba1efc3ed85330b1a028a06dc0070f4901e629b8078814b108456a40a3861201e61a38ad50df21a0423f8c1080cf001c126813080bb102c3308a5e800f28cc0034017886e10843e140078f62019c02e87e708b216240d18141069a16bc1bb824d0a562cb42e387bf0e861bac209841b05520b041d0840b07ea15f428d865f0cd2199c05180790e2619ec32d862f013a13cc1a5834917322a6409e82c905a217bc06c80db000e17b40da8765042a1924303866d04d602946568017095e0c32033c05d0fce068c0a0834d031e133c5df87bf0b02090403341418f62068c3f3805d0e8605042c484330ef21efc12085e682831f9c02e818f03461d0c5df87bf0dd61e54158841f0a4600fc1a186810c9e18845e182f103421c4c55583ed040230dc0de814119821f520d0c2b10b5e14f40d0861d1486164c3ea41a38fce01740d587b119ca068a0d5c5b9184a340c1cc856701121d0c3d885af0b1211643b2840b0afa085c4428cdc83471d0c0cac4590b12102c32f86bd0ef20a64389418f849a01720bec4d705f1045e4ff800113ed040e331840a8117040c045805d00e21f2c5df81170fcd058e0b186d4822f06fc154811701b22d440b4414b82961e320b6c3470b5e0ce434087d5085e1c4a08bc085168e16bc0df85bb16a2171404483450a06329408b87350f161e343c8875b06720e742c4832c822f050c0a5842b0f6a2f3408b408b80ba040c038808b0f95052e37182ab0e75022e223841b037e1f9c0a1808b0e861ec43df8b8702961f8a045c447037e2efc3f3808b01b206fc154844702d31efc37584770f29059e36a82d10d99022e2dd81690836059c0938487179a05b45e2808a82db16bc0b641678b7605a420d817d022f045c164816682fb050c0f7416d8f621efc38986eb0f4a1e5429e81a1007e148c422861a82d3028462f83690111059e3d887bf0f4a0e7431c41438286118422f879c81df25d44cc80ef12cd03e64cc897501f224320a1cd4b0f3d0176081807100ba02fe5418bc70a8e044c110405d8f96040c02e8070811b09642a181688117169c62985a280bb02345df814300ba17940b38bb10732022c55587bf0e2616c43f3817d0f2a0d0c3d887db0dd6117c05f405d811a2efc0a1816700ba1efc38985b10fce05f43ca83430f621f6c375845f074202fe24881a10a4602fa0b4cbcd17da328c199848c828714ac22384b9197e050c683408d811a150c0b385bb177e05a412c818f02da1efc38985b10fce14f43d886eb0f2a117c1d081a1068600fc29181a30519063e14087e704b21efc09f87b10dd61e5422f803f124905a62a1852b088e2c2c53b8bed0719059e22180e719cd02362a18b51177e1a5c04681bf0e261efc2d887e70e861bac3ca847d0fa9058e2c585b10da21b8436e86e7042e117c1d0848f0af62d04146414f8f360b443ad4103816e04c406fc20f00e1) (ReplayFast.packedGroup 6 0xf541878c79063630d422781570312281201cc4470a5632fa00ec00d000a0004599802d011a0074066800701321d5410a8a330fce04fc11d81c905b60a5a016c0cd177e000200ec0cd000e000400280990eaa00345998215177e023409f8378801b0004002800d037e0d92006c00d003a0364000800516a203345df8039090e00b45654039800e0004002800d003a04145a880cd177e03640f4802d855205a200ec005001a001c0008127014208540668ac7177e028c0d68487088e1f9c00e8cf10d52170c11881ab195200b409f899a803b1f9c3d281ad08361efc00e8461133500b61a284610295007603981a9014e1f9c0d8811705a2053c3b3803f0b3a24b2006c00d158e0332006c0070002001410a800d01b221dc01681d3003a0aa42238257057a05a2016c005091600040068005012a001c10a80ed025a00b4058808b05c602641f1811310ee111c01c83df063e02a2076cbbf0129007607c81a9147100360038001000a085404c83e30eaa03bc0e3844718ea046408e80b1188603345df82db00960134006800b003a0bec0b780ed0a4a05b2076c04b0016013400e8151000e000400282150b6a12b41b784c50a9a00bc0c48018819b001c002821504ad02a63f381a102490266246800480e707343f34005800216d40038005016a025c04c8b3f0b4a01cc03f820f06b20e8c5918a970a5a149407080e5045a0334134823f063206d40898aaf020502660028d190055012602c8354800b00040038049000a02a40838099044201fa054c007000a28cc0008099011201cc03f85a707462c8c61284fb0076155c67281948133001400bca33005500160248001000e001463980790212026408385d9002e01cc03f8ae1041e039c07080fb191a14b411f81351339005e0248005021202a2002c049000216d4003801700e601fc2d383a31646039c070852d0a4a00ec0028ca3047e1a6c0c54017802e01f65638256802f000402480fd18660f643e58be10fce005c22d8d33164633fc3cb40178f962f843f38d33002e1d12024c001000e012400380ed041e001c03e807900562d8c2ec810d01b70fec58b40a98bb200aa03ec001000e01f4024ca33148e012203ec001000e036c2f980a900c20de402781ef0b8601fc03e40a9800e03f4054803b022a0b04563802a822b02a40008bbf000e03f401d82568153036c00380fd0be602b400080a9026e01cc2e384fb01ff175401540a994d214b403f8add015200ac5b1844e81fb01b43e540ed800208ac00340db8002001c06d808906f2013c0f7820f00fb091c668807c81b704641ca8c75184e0126039802a806304a468c80b50b6a0f540ae83d116a20b7c2b5856700922f345728031176605942a681c0817706fc16086a481472d445e640959666328a045c11f16a231d203fc20f0b8d01f607f80fd08a6028a039c5a700761ab2015c1cf0f9500060038001005601cc1f281fd0b56067419a86450cd501ce0cc802b000e01f40568001011601fc03983e517f6059a039c07d00e6022e01580070cd6001c000807d016217cc01582c30ea602d414e8b2916c6175451985d9041a2fcc51b8509022204541418995009e0b9c051844d091a03b41b68c430396113c16c402b84b60004003807d015a2a24015407d800e01f41618ac701b6022a03ec07d0002001c04a8ac70176036e10a829c81772fdc56882db04de33c204ac0bb000201f400387530116085414e8b2916c6175451985d91a322fcc2848109021e2c5c1418095132a028c07f8427142e284c1be894c8117000403e84b517ed01f600380db042a09ac00380db042a066400380db042a02ec000829d16522fcc519821516c628dc2ea85050b6e022c03e825d046a1f8a03ec07d18ca024c01640db800e00ac161820f033100ae126800104021d4c0dd8b2916c6346434d81ea8003001c000821504d600aa053c7e701fe0bf4051402b814e00ac039c10d02e900ae0cc80a70ea601cc01580bb0512001c54289a3053a34640ee40bb8112001a015c0a70512001c00080a700e631a43a98129150a265414e8b2916c617545198d19005603fc21380db025e0812039c753014e001c00083b7011226544c680bb00e50a26084817484ff346414e41e983d20424137c0e3053e2f4a039c18708ca121c4d0899f0b3a0cac03985fa84d7066416140ef800e2a1407783b8814f001c000866b014e0666563829c814f001c000866b014d05d62ec829c814f094414e4001800e029c107824d033231cc00380890ea606ec5948b630bb234640ba810d021e00044ca419984b60934135819902220ba20ccc2e9014e001c2d3875304d6022408981bb16522d8c5198d1903322ae44ca804715b605dc06d4199837616dc1f4844b074606641eb426b800e02241e382e704b70b0c126cac70375091e07e87e708aa116c07f8a470145029e05387ca80d70694035416782ce07f453985aa8477266c2e88996846b166c0e44233878e0b9a115cad30b8e172422485010505086612d8980842f26ac242846f13c508561f285a6841f00ec2d34159936205644c74205872e05da0acc1590409062e3c7873d0dca062c3e34133921a03c44b3409f8266343a00dc0a1013e006c63e4205890210e439284610e5106de3a982c3005a0e9c0db41e987a215ac5c841dd850203cc4d2896907fe))) (q (q (ReplayFast.packedGroup 6 0x512048c0190ffd023e00c8c0c811b00646694035803200d2045c0190ac5022600c815e810b00640bc408380323232040c019097901fe00c8c8680f700640fa407580322dba017c019005d01ce00c809280df006461e406b80320242032c0190a29018e00c856c80bf02cc5e9405d81ba0c02029c03f0cb1013e3ed871314821f52026c2af0ef100161a98bdd071608841d4850b000901261a980490d4d001600283c4808f085403f4043816a347201dc545035d006e21086908033066c00c803b0a0a175400d802a807700ec040819a807700ec28285d50036159c2b4804318e2335c03784470539010e0218bed0c06011c3d240438a0a1754021404790fe221c1be88628087006c13b829c807700ec223819a807700ec0408065089900ee28780470ad200ec27082a50ace14342468419089a010c28285d50fce0adc08688dd0ba2234a021c5050baa11940214047891a14142ea84650a1a159c287803b09c210642268043021a0c9a021c043156202c405b403b8ace0f4403d401980320bc4129401d87ca00ea00dc4fd0036171c02685050939006e029804d003600742d283731625007600d84fd00a6013401d804f00320bc400e850d06e2125c24c8aa70936168413a8c3b16261f6c03b832f0c06029200ec01b00a601345fa401b80a6013400c82f109fa007402e803b18e2006c12985cb0bf201aa00dc053009a017401d801d18e2017c06780a1008e169400d8af70895017600e805300c60174638805e80d7071427681da80c701742b4856700a600746388cd704c2011c02685050b4a175400d824f089603d202ec01d008e161c2d2401d808e014c02685050ace15a42b0849709361264027805d00760fa400e821104962eec18384e1187601d4239817e80bb221c0298261009a1f2c28285d505ed011e029804d0b420cec03580cf07e6014c02685670ad213f403f803b00ba335c031804680d7014c0268569092a125c02783d3050d011e02381db0389006e27e8277003609142e340538b4e014c035801f18aa168a035c04d17fd014e02688a90f95013628284fd08ca020c1f2804d090e01aa026c5690ace014c0418c7119ae0f94026850500e6175413081430fcd020e02985a7010601ec27e83608107169c2d1856701060f3a039c8b5114a03ac42f4053809a0064178850d0ace13f4039841106ea171402940738a0a02141f285d504c21f9c44380730886050a039c0850a0a17541f28072810b159c23284fd091a168c2d3819f01a2021400081290a8e29cc1e78070810b0064178804d0a1a13f41b885a70b46113403d818d01072d1462a407b8a0a1754039c465016d01be33a8277089901ae2ea85c5016d013602685050baa0f94232819b16a202da026c4650a0a159c2ea85a30b4e067c246807b01a2013453983cf016d01365a882770099017e4258131109a03c4449405d98e232ec2d340538386220a018c223011d00761948870800f18441324005892e16e41a98bca8003001c000800501a20074018804f800e00040028bff00f60074029805d012e017c16082770076349c28884490b86168c2da80b507a20e9c29883d502720bfc0698141059201dc2ca8785067a344c1cc82a90052013c05e87130ef20d3c3df405f80a6001c000800500ba025c5ff80770112171c5698bb3044208fc0394053800e0074000800501a2014c018c3e5025200c2029c001000a017401ccd19037500c601680b518a62bca016c6a107ed007600080070502025c00e83890062172400ec031000e001400088070502346404b802c800b001c00e8039000a014c1f2803b0b91014e002801d00a600e404280010b6a001c140809702f20e2407b405380720014000801d000e122c037404f907a207c3c3806b0e5900160038001003a00141f282811a32025c01c802d888600b2002c01d0eaa00e42da8001000e01bc02980b5012e017c01d804f17660014569823f07460384072822d036a01ce052899e80bf00043f7801c80a7001c000801d007201bc3aa81df01aa0a0433e8b370cba00ec55681d50b8e013c23a800515a613ec27e80e7191a014c18185d5047e086c02f817b0d36219a037c7ef007608ac5d98ad3194501a663a838e80730074003803107ca022401d8233007203dc0dd8007158e346455c8047036d00e60038031011200741f2803b0466112c07387530d361f2a018c00104fe0a0200ec48d01f9003605a80971a4e2b6c5e940058d2a03da000c007001a025c0008005003a02ec034401d800a001c000800d003a186468c809700710076000852d001a00140038031003a0004003800d000a12341f1806f08862a5c0728c97027608bc11c8ae480df001c0068097000a01a668c8039842a00b200ec0070002001400680890a5a085400e8031915e00c2016c02d0e8500c6094852d016a0574528803107aa0b7c2b58ae503e2059404f8ceb162d00760dc80b508ca0edc08d8119017204f41bc80d7091a0f8c3f1859b0432074400e402d8fc61f9c3df836b0ef1007612f8069030e01bc103895d0c4e1814041400d803a00b40848007000a08540068a33024e02843f3813f047500b60008005000e0074093802d0146028410a8039027e03ca01cc0070002001410a800d14661f9c00e8127014200b40518039090e04fc099899b132a17442e18997021a) (ReplayFast.packedGroup 6 0x111400085b501f600f401c8a33007e169c2d180ab012e1034278807907ee01dc002403f800e1f2c01e8039146602740778ce5000e2c4c01182e3042d00f600b80ad0002111400385b50112023c111827507560ea40ff803d007e170c5d18b3f010a0fcc0508af516220164133841714f900fe13a82230b6a2e8404d80bb066e099c2928c130cf100f605680010b6a005c047840d075209d422283530a5a0afc32b8049013603b4175804100d100e63098000802f001c00b40358d9e02e2012cb63004a2e4c0f08a330f4a14fc3b282cb043a06942d687db01f2163c01a84c90b4a09b412a84f50c6616fc312869319b607b41bf80b2806b18d43478637055e1d42012c4650b7a00e2010c0070055003611b8000801300f43e540078012001c2328251019a01c2004c00701a20002003c00100fa010c2328d2516a2014c2468129024e03dc038800715e6085407584c900a2042c1c380090dce1bc436f86dd08c2100a004c795007e13e43ea400780a6123407b825708ca012c029848d01ee01c46928b510246106c03e83fd008616d41118009016a023c01083d501820e64012833506260c141878b870426113c02e80d915b6041c084800d080e001c1dd81f7006a1a04342809902b614cc349860f096e0404374803f0f25017612081891395014e1ec805316a2349403e80430f361f6417a80a680a7012c2438d2508ca16d4029805d00e219ac054808503de2fb403782568153014c5a88043060631c40c489b280bb012c2438b5105762f1c13c8c7108e9014e5a8807d08be1184029879500862d44692836300fa0bd43d787a301521f4c29a805d017e1dda029c04b090e0f6420d8b511a4a01f4021839d00a61b743c8878b0f1215e428e866b01520ebc3cb87930cca132c5b0405380fa0e74025848707b2106c6928043014e1b9c3d780530cd619343eb86630ade0eba053c39d0096106c2bc8423075e036406e8665178e1b643278052804304a4322802101e101f6000807d0095010e00080c90a4a151c02180a704ad032606980011a4a14942a38b47088e1e5406b8778814f14942a380c908ca029c03840d3968e01f622187be808714942a38a6908ca01c40b08043095201f2057cd250dd5029e3358af309ae191203ec243155901be2ca80a680c30224030807d00de122c22180ae80df01bc22180ad80960002037c0ad00de02be030829c815b018408280d30dae0a72030c06115ee0002037cbd7090e2ae2033c155070e298461c4027870e11a413a8223163e1b3c0de4019818a042c086838708d2016c00c8067015e2fc458f816b097e009a02dc387062a0f34056806f020a016c3fe8b8501e903f64d689ab08d626c2072cc2b062a039207dc031089103d61c5850b162903961d18a4701ca016a06fc0f501bd03e65908764815708f4031402783022b0401380770715026e5dd80af0156026a001c7bf0fce000c3d840f7978e0424541402f8a9600ba07ac1e7128e078c4a440f385aa1eac22a87b681e3099c1388273004d01ee1cd869f06120f6c3294035836600d403d81fa80bf281c3f1400f801e204c2288808801f115c229882480130024007805e81c302d45408000808f0c6c02383d481530c6c023838701c20f52045c30907060e4a030ccfb020a19aa025c04b08ca171428085c905762cb43fd8795011601843df408b8ef21bac232805d01ae2ca43f385350a761f6c3d28071008e1222030ca4900e1012e3e585c509f603fc2e284fb0baa02a416485c905762cb43fd8b470b6a03c4079822304ea19cc0478ba301162bd41e9815314fa002c13382630096043403040f38ef216cc07a87650f2a1ec43ea821d0b1610d407940f58b661dc44008841106610cc10e859101e70f6c12440f180621efc3bc801b0fcd02a62e284fb0ff62d1c2da80a901e2177401540a98b8a13ec2ee802b0b9202a400e87cb165a03cc3ca87b10fce10d422c8a2281e7172415d877905161f9a054c7cb0406119405487fb168e16d407987fb0b8a31cc10980790152140c27d85c9057600ac07b86cf01e903de00e80f5851e01dc0fd80230862286423c8a1e81e700ac078cba3010a1a3206fc9f9140207944a840b9817228742368a18817311fc2378a20800b291c002407f81be02e2017c07f005d006e22a801a8033159400c408180120202077c5b5010903b62dc806b0451024e642805b01262c6a075c3e50059039e34a844a81c3042c24640d78dd60174389853d0a7e323c3f340d58412069c29781d903ae01140a4802681a704140868cf281a30b74541406589760192067cd25000103361f28196819313640a684a6808f0c6c02340c798e601e427140bb810a092a05cc2dd028d02ce2c78538808f02cc5d3833b157a064c0238d4d01921fa2023cba70a8602e456e85a10baa011a05cc3c90a861afc5848385171e14042ea8b25043d011e1c28501008e06ea059cba706762af40c983e70fd1016e6428062805f00bc02d40a996f61712018c01d00610176215805c813b2ddc00e8a6080a3067c539401b81ba006c04e85550aba17d402884f709de0a4a053c11d023202d417140a3980e008a04cc099056d028661f83870a862a9a03acb1b00e9027e61c81f881330aa42e340318b4e08f40414019803200c2033c01900cd025e00c80c6812b006413d40938032)) (q (ReplayFast.packedGroup 5 0x192008c011002f176401040118012006400883c90732005c0018029000e31cc03c80b50b6a042c000805b0096106c00f89b7137211fc020401f80020024003800318e616d401480790216016c00280bc803300640038003018a04ac00480b5016231cc06782130002089c0b78173151e015418c803f14fd006600b80030052001c6398079001202d42da810b0002016c0678213000a07dc01181588013001c0018c7300f2009c004801f00610026013802f00060024014800718e6033c10980790002006469780a2804f000c0048029000e31cc067821300f20004086810f0066009c1c382e30a962a7428981f900ce29d45ff8b130b5100ce00185b500d600c60038003001200a4002824f0f9601e44db86cf08fe26e2017c003000e1f2c03c8034802f001c0018c7300f2007a007c00700ee0c2c4d84009802e001c001807907f21f2c002802116c634640638285001e017a001c009000a00042da8039000601cc0748033019e001c594820d14661f2c56d85d90baa01b45b18d19022213ec638803f009e05dc2e380ab001e1fdc0d140038002012c0048003010e316c0244003807a002406780070086000c6418a6100d9000e0218003007a00c423a40038086012400485c3083600e4000804f0122000c2da802f0129013e00282e0805f00240c18039000a16d42d08073011a00bc0744003807a002406c80050046000a017c009006600f40028adb000e16d4027802f0d12093c08f89b703e612140d1404f801200142da81628087010c024c06d0079010e01f80388083001400384db031d00fe000804b000a001c00e80e68073001c128802a806300140794009800a001c12080088027001c0028449009500462da8062801b32e407180748017004c0058092800b00e401e80110b9a0014003802b001a1ec43d280830e8634f4018845b044a02bc1c88a15055a1de201ccb23019e00e4020803f0022162401e8459000a0e4437587790f2a0cfc1b38b550c9a192c1cd83db00f61f5433786bd07821f6c14c8305009e2d62020c0050f4900fe00885cd004100f600387ca8023001c00887ca803f032c0618c9d0f59004659180010fce00440038005014a2ca45b18d190baa13ec29985c700621e543d287650f621c4c3ed833f08ae022a008cd19099a095a002ca3306a6001c2da8001007200f400280e50f9600fc00f8057153a327c1c5802305c6150c30483210022300c07e403f800e00143e5803d007228cc1a98a9d00460b8c304812b019603f2002c353000a171c27d80ad088a00046928259007a00e451980070b6a2a74110802305c6015c58980850c7900160568017000e) (q (ReplayFast.packedGroup 4 0x3c2ba85cd000600343df839d000e1e9419c834708c217d42ef86bb0fc633bc1f286eb001601343bc834f064615cc38987950faa05f400840078f9617340018001001e064433583e50252001c1474017887a003a00ac5e1001d004e0128712801b119400080610005002e005800c8023169c13e81a7051e082c02280d504860612004c5d907ca0024246400b8b760ae40054003800602da007c0030fc900260048d19021a0b74094802d04ad00261f28d1905ba095a003c3e3061e2cc408583d4800b06ec001c00300260002001c0011a2e00240028007000628cc014800f021a01e45b180da800b001c0158009007e00440038003001e0024086810f00f2001400a8b17044217a459240158012000c003800f021a0f441d285b500d604241ea8823010200440878c73019e084c01d8545002a06cc04f4011800200242da8003001e043403582e304462bd413a8bbb15ca00742fb81bd07a9003e0088009000e000c63980cf042600040028017146634bc02387cb0fce1efc22a800f02422b6c0b880df0e06006c01182231585003e0048007000601dc0078bff01c2008a00bc007000601e4000801700ee2c4c2ec828f0055005e00881210022005c000804b000a2b6c0048007000601e42da803f07a2168c5e986ad07aa2c5c55980370b86) (ReplayFast.packedGroup 1 0x3001e000400287e71652004a002c0150001000e3bc800108ca2b1c00240018f9600043f385d91a320b7403f800904ad000600087cb002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17744 : (runProg 6 (evenMask 217) (s17744,get4 s17744 0) p17744).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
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
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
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
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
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
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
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
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h10 h32 h56 h64 h78 h79 h96 h104 h106 h111 h120 h122 h123
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u2 := (R (R (R (R Z4453 u32 32) u56 56) u96 96) u120 120)
  have u66 := (R (R (R (R Z4454 u32 32) u56 56) u96 96) u120 120)
  have u3 := (R (R (R (R Z4455 u32 32) u56 56) u96 96) u120 120)
  have u67 := (R (R (R (R Z4456 u32 32) u56 56) u96 96) u120 120)
  have u14 := (R (R (R (R (R Z4834 u32 32) u56 56) u78 78) u96 96) u120 120)
  have u42 := (R (R (R (R (R Z5613 u32 32) u56 56) u96 96) u106 106) u120 120)
  have good : Claims4 f s17744 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5704 u56 56) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1182,(R Z7657 u111 111),Z1182,Z1182⟩,Z2316,Z3385⟩,⟨⟨Z387,(R Z6150 u10 10),Z387,Z387⟩,(R Z1442 u96 96),Z2472,Z3738⟩,⟨⟨(R u14 Z676 14),Z6694,(R u14 Z676 14),(R u14 Z676 14)⟩,(R (R Z1763 u66 66) u106 106),(R u117 Z2740 117),(R (R Z5218 u56 56) u120 120)⟩,⟨⟨(R u4 Z980 4),(R Z7080 u10 10),(R u4 Z980 4),(R u4 Z980 4)⟩,Z1995,(R u57 Z3001 57),Z5535⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5751,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u57 Z1251 57),(R Z7788 u111 111),(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R u14 Z2352 14),Z3531⟩,⟨⟨(R (R (R Z492 u66 66) u78 78) u106 106),Z6274,(R (R (R Z492 u66 66) u78 78) u106 106),(R (R (R Z492 u66 66) u78 78) u106 106)⟩,Z1496,Z2585,Z3835⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z6796,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,(R Z1815 u67 67),(R u53 Z2762 53),Z5267⟩,⟨⟨(R u53 Z1027 53),(R Z7132 u10 10),(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u57 Z2095 57),Z3098,(R (R Z5601 u32 32) u96 96)⟩⟩,⟨⟨⟨Z257,(R (R Z5859 u56 56) u120 120),Z257,Z257⟩,Z1319,Z2376,Z3610⟩,⟨⟨(R u4 Z564 4),Z6406,(R u4 Z564 4),(R u4 Z564 4)⟩,(R (R Z1547 u78 78) u96 96),(R Z2660 u123 123),Z3882⟩,⟨⟨Z882,Z6912,Z882,Z882⟩,(R u53 Z1877 53),(R u117 Z2843 117),(R (R Z5347 u32 32) u96 96)⟩,⟨⟨Z1101,Z7253,Z1101,Z1101⟩,Z2210,Z3183,(R (R Z5629 u32 32) u96 96)⟩⟩,⟨⟨⟨Z334,Z6022,Z334,Z334⟩,Z1379,Z2415,Z3708⟩,⟨⟨(R u79 Z638 79),Z6602,(R u79 Z638 79),(R u79 Z638 79)⟩,(R u79 Z1598 79),Z2716,(R (R Z5118 u32 32) u96 96)⟩,⟨⟨Z948,(R Z7043 u10 10),Z948,Z948⟩,Z1939,(R u121 Z2939 121),(R (R Z5435 u32 32) u96 96)⟩,⟨⟨Z1129,Z7456,Z1129,Z1129⟩,Z2267,(R u64 Z3267 64),(R (R Z5646 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5721 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1209,(R Z7730 u111 111),Z1209,Z1209⟩,Z2321,Z3430⟩,⟨⟨(R u65 Z421 65),(R Z6162 u10 10),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1447,(R (R (R Z2501 u104 104) u111 111) u128 128),Z3778⟩,⟨⟨(R u79 Z734 79),(R Z6733 u10 10),(R u79 Z734 79),(R u79 Z734 79)⟩,Z1782,(R u117 Z2744 117),(R (R Z5238 u32 32) u96 96)⟩,⟨⟨(R u4 Z989 4),(R Z7098 u10 10),(R u4 Z989 4),(R u4 Z989 4)⟩,(R Z2026 u104 104),(R u57 Z3011 57),(R (R Z5587 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z5795,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1271 121),(R (R Z7805 u104 104) u111 111),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2356,Z3548⟩,⟨⟨Z523,Z6294,Z523,Z523⟩,Z1500,Z2609,Z3854⟩,⟨⟨(R u79 Z793 79),Z6859,(R u79 Z793 79),(R u79 Z793 79)⟩,(R u4 Z1825 4),(R u117 Z2786 117),Z5297⟩,⟨⟨(R u117 Z1056 117),(R Z7138 u10 10),(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u121 Z2126 121),(R (R Z3102 u122 122) u123 123),(R (R Z5607 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z276 u66 66) u78 78),Z5962,(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,(R Z1336 u122 122),(R (R Z2396 u78 78) u106 106),Z3651⟩,⟨⟨(R u68 Z581 68),(R Z6470 u104 104),(R u68 Z581 68),(R u68 Z581 68)⟩,Z1553,Z2666,Z3886⟩,⟨⟨Z901,(R Z6979 u111 111),Z901,Z901⟩,(R u53 Z1888 53),(R u117 Z2847 117),Z5364⟩,⟨⟨Z1113,Z7360,Z1113,Z1113⟩,Z2219,(R (R Z3207 u122 122) u128 128),(R (R Z5633 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z345 4),Z6082,(R u4 Z345 4),(R u4 Z345 4)⟩,(R Z1392 u123 123),(R u64 Z2457 64),Z3715⟩,⟨⟨(R Z650 u78 78),(R Z6618 u111 111),(R Z650 u78 78),(R Z650 u78 78)⟩,(R u65 Z1694 65),(R u53 Z2723 53),(R (R Z5122 u32 32) u96 96)⟩,⟨⟨Z956,(R Z7058 u10 10),Z956,Z956⟩,Z1949,(R u121 Z2943 121),(R (R Z5441 u32 32) u96 96)⟩,⟨⟨Z1146,(R (R Z7476 u104 104) u111 111),Z1146,Z1146⟩,Z2276,Z3317,(R (R Z5650 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5725,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1233 u96 96) u120 120),Z7752,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,(R Z2342 u111 111),Z3469⟩,⟨⟨(R u65 Z428 65),(R Z6222 u111 111),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1472,(R u57 (R u53 Z2518 53) 57),Z3787⟩,⟨⟨(R u79 Z743 79),(R Z6739 u10 10),(R u79 Z743 79),(R u79 Z743 79)⟩,Z1797,(R u117 Z2749 117),(R (R Z5242 u32 32) u96 96)⟩,⟨⟨(R u68 Z1004 68),(R Z7111 u10 10),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2032,(R u57 Z3015 57),(R (R Z5592 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z5809,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1279 121),(R Z7846 u111 111),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u42 Z2360 42),Z3575⟩,⟨⟨(R u79 Z532 79),Z6330,(R u79 Z532 79),(R u79 Z532 79)⟩,(R u14 Z1517 14),Z2623,Z3873⟩,⟨⟨(R u65 Z845 65),(R Z6888 u10 10),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u68 Z1848 68),(R Z2805 u120 120),(R (R Z5327 u32 32) u96 96)⟩,⟨⟨(R u117 Z1064 117),(R (R Z7142 u10 10) u111 111),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u42 (R Z2159 u10 10) 42),(R u57 (R u53 Z3122 53) 57),(R (R (R (R Z5621 u32 32) u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨(R (R Z302 u3 3) u15 15),Z5986,(R (R Z302 u3 3) u15 15),(R (R Z302 u3 3) u15 15)⟩,Z1341,Z2402,Z3677⟩,⟨⟨(R u68 Z589 68),Z6526,(R u68 Z589 68),(R u68 Z589 68)⟩,Z1571,Z2694,(R (R Z5075 u32 32) u96 96)⟩,⟨⟨(R Z911 u66 66),(R Z7006 u111 111),(R Z911 u66 66),(R Z911 u66 66)⟩,(R u117 Z1909 117),(R u57 Z2917 57),(R (R Z5393 u56 56) u120 120)⟩,⟨⟨Z1120,(R Z7420 u111 111),Z1120,Z1120⟩,(R (R Z2238 u111 111) u123 123),(R u64 Z3221 64),(R (R Z5637 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z352 4),(R Z6110 u10 10),(R u4 Z352 4),(R u4 Z352 4)⟩,Z1422,Z2463,Z3721⟩,⟨⟨(R u14 Z660 14),(R Z6654 u104 104),(R u14 Z660 14),(R u14 Z660 14)⟩,Z1712,(R u53 Z2729 53),(R (R Z5126 u32 32) u96 96)⟩,⟨⟨(R Z966 u67 67),(R Z7066 u10 10),(R Z966 u67 67),(R Z966 u67 67)⟩,(R Z1973 u104 104),(R u57 Z2950 57),(R (R Z5505 u56 56) u120 120)⟩,⟨⟨Z1160,Z7522,Z1160,Z1160⟩,(R Z2289 u106 106),Z3331,Z5656⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),Z5733,(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨(R u57 Z1242 57),(R Z7782 u104 104),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2347 u111 111),Z3501⟩,⟨⟨(R (R Z487 u66 66) u78 78),Z6254,(R (R Z487 u66 66) u78 78),(R (R Z487 u66 66) u78 78)⟩,Z1478,(R u121 (R u117 Z2550 117) 121),Z3809⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R (R Z6745 u10 10) u111 111),(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,Z1805,(R u53 Z2758 53),(R (R Z5246 u32 32) u96 96)⟩,⟨⟨(R u68 Z1012 68),(R Z7124 u10 10),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2083,(R u64 Z3069 64),(R (R Z5596 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z219 65),Z5822,(R u65 Z219 65),(R u65 Z219 65)⟩,(R Z1311 u10 10),(R u42 Z2365 42),Z3593⟩,⟨⟨(R u4 Z551 4),Z6354,(R u4 Z551 4),(R u4 Z551 4)⟩,Z1531,Z2639,Z3877⟩,⟨⟨Z859,(R Z6894 u10 10),Z859,Z859⟩,(R u68 Z1860 68),(R u53 Z2819 53),(R (R Z5343 u32 32) u96 96)⟩,⟨⟨Z1076,(R (R Z7164 u10 10) u111 111),Z1076,Z1076⟩,Z2194,(R u121 (R u117 Z3148 117) 121),(R (R Z5625 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u79 Z322 79),(R Z6006 u104 104),(R u79 Z322 79),(R u79 Z322 79)⟩,Z1369,Z2407,Z3691⟩,⟨⟨Z599,Z6556,Z599,Z599⟩,Z1592,Z2707,(R (R Z5102 u32 32) u96 96)⟩,⟨⟨(R Z916 u66 66),Z7017,(R Z916 u66 66),(R Z916 u66 66)⟩,(R u117 Z1917 117),(R u57 Z2926 57),(R (R Z5418 u32 32) u96 96)⟩,⟨⟨Z1125,(R Z7447 u104 104),Z1125,Z1125⟩,Z2242,(R (R (R Z3260 u111 111) u123 123) u128 128),(R (R Z5642 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z366 68),(R Z6130 u10 10),(R u68 Z366 68),(R u68 Z366 68)⟩,Z1430,(R u64 Z2468 64),Z3732⟩,⟨⟨(R u14 Z667 14),Z6674,(R u14 Z667 14),(R u14 Z667 14)⟩,Z1750,(R u53 Z2736 53),(R (R Z5183 u56 56) u120 120)⟩,⟨⟨Z970,(R Z7073 u10 10),Z970,Z970⟩,Z1982,(R u57 (R u42 Z2954 42) 57),(R (R (R (R Z5517 u32 32) u56 56) u96 96) u120 120)⟩,⟨⟨Z1178,(R Z7602 u111 111),Z1178,Z1178⟩,Z2293,Z3353,(R (R Z5683 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5717,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1185,(R Z7691 u104 104),Z1185,Z1185⟩,Z2318,Z3422⟩,⟨⟨(R u1 Z398 1),(R Z6154 u10 10),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1443 u96 96),(R u64 Z2473 64),Z3739⟩,⟨⟨(R u14 (R Z677 u10 10) 14),(R Z6702 u111 111),(R u14 (R Z677 u10 10) 14),(R u14 (R Z677 u10 10) 14)⟩,(R (R Z1764 u66 66) u106 106),(R u117 Z2741 117),(R (R Z5222 u32 32) u96 96)⟩,⟨⟨(R u4 Z984 4),(R (R Z7089 u10 10) u104 104),(R u4 Z984 4),(R u4 Z984 4)⟩,Z1998,(R u57 Z3002 57),(R (R Z5573 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5789,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 Z1265 121),(R Z7791 u111 111),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u42 Z2353 42),Z3533⟩,⟨⟨Z493,Z6278,Z493,Z493⟩,Z1497,Z2602,Z3837⟩,⟨⟨Z758,(R Z6823 u104 104),Z758,Z758⟩,(R Z1816 u67 67),(R u53 Z2763 53),(R (R Z5281 u56 56) u120 120)⟩,⟨⟨(R u53 Z1032 53),(R Z7133 u10 10),(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u121 Z2121 121),(R (R (R Z3099 u122 122) u123 123) u128 128),(R (R Z5602 u32 32) u96 96)⟩⟩,⟨⟨⟨Z264,Z5866,Z264,Z264⟩,Z1325,Z2377,Z3613⟩,⟨⟨(R u68 Z574 68),(R Z6426 u104 104),(R u68 Z574 68),(R u68 Z574 68)⟩,(R (R Z1549 u78 78) u96 96),(R Z2661 u123 123),Z3883⟩,⟨⟨(R Z885 u2 2),Z6925,(R Z885 u2 2),(R Z885 u2 2)⟩,(R u53 Z1879 53),(R u117 Z2844 117),(R (R (R (R Z5348 u32 32) u56 56) u96 96) u120 120)⟩,⟨⟨Z1102,(R Z7301 u104 104),Z1102,Z1102⟩,Z2212,Z3204,(R (R Z5630 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z339 4),(R Z6030 u10 10),(R u4 Z339 4),(R u4 Z339 4)⟩,(R Z1389 u123 123),Z2418,Z3710⟩,⟨⟨(R u79 Z639 79),(R Z6606 u104 104),(R u79 Z639 79),(R u79 Z639 79)⟩,(R Z1601 u96 96),(R Z2717 u120 120),(R (R Z5119 u32 32) u96 96)⟩,⟨⟨Z950,(R Z7053 u10 10),Z950,Z950⟩,Z1945,(R u121 Z2940 121),(R (R Z5436 u32 32) u96 96)⟩,⟨⟨Z1134,(R Z7458 u111 111),Z1134,Z1134⟩,Z2273,(R u64 Z3270 64),(R (R (R (R Z5647 u32 32) u56 56) u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5722,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1211,Z7733,Z1211,Z1211⟩,Z2326,Z3451⟩,⟨⟨(R u65 Z422 65),Z6202,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1469,(R (R (R Z2504 u104 104) u111 111) u128 128),Z3780⟩,⟨⟨(R u79 Z736 79),(R Z6736 u10 10),(R u79 Z736 79),(R u79 Z736 79)⟩,(R Z1787 u3 3),(R u117 Z2745 117),(R (R Z5239 u32 32) u96 96)⟩,⟨⟨(R u4 Z990 4),(R (R Z7101 u10 10) u104 104),(R u4 Z990 4),(R u4 Z990 4)⟩,(R (R Z2027 u104 104) u111 111),(R u57 Z3012 57),(R (R Z5589 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5801,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1274 121),(R Z7812 u111 111),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u14 Z2357 14),Z3563⟩,⟨⟨(R u79 Z525 79),Z6310,(R u79 Z525 79),(R u79 Z525 79)⟩,(R u14 Z1506 14),(R Z2610 u122 122),Z3861⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z6866 u111 111),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,(R u4 Z1836 4),(R u117 Z2787 117),(R (R Z5303 u56 56) u120 120)⟩,⟨⟨(R u117 Z1058 117),(R (R Z7139 u10 10) u104 104),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u121 Z2128 121),(R (R Z3103 u123 123) u128 128),(R (R Z5617 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z279 u66 66) u78 78),Z5966,(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,(R Z1337 u122 122),(R (R Z2397 u78 78) u106 106),Z3671⟩,⟨⟨(R u68 Z583 68),Z6486,(R u68 Z583 68),(R u68 Z583 68)⟩,Z1564,Z2668,Z3890⟩,⟨⟨Z903,(R Z6995 u104 104),Z903,Z903⟩,(R u53 Z1891 53),(R u117 Z2848 117),Z5372⟩,⟨⟨Z1114,Z7375,Z1114,Z1114⟩,Z2224,(R Z3208 u128 128),(R (R (R (R Z5634 u32 32) u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u4 Z346 4),Z6094,(R u4 Z346 4),(R u4 Z346 4)⟩,(R Z1393 u123 123),Z2459,Z3716⟩,⟨⟨(R u14 Z654 14),(R Z6630 u104 104),(R u14 Z654 14),(R u14 Z654 14)⟩,(R u65 Z1698 65),(R u53 Z2724 53),(R (R (R (R Z5123 u32 32) u56 56) u96 96) u120 120)⟩,⟨⟨Z958,(R (R Z7062 u10 10) u104 104),Z958,Z958⟩,Z1950,(R u121 Z2944 121),(R (R Z5442 u32 32) u96 96)⟩,⟨⟨Z1151,Z7479,Z1151,Z1151⟩,Z2278,Z3319,(R (R Z5651 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5728 u56 56) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z7755 u104 104),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,(R Z2344 u111 111),Z3471⟩,⟨⟨(R u65 Z430 65),Z6234,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1473,(R u57 (R u53 Z2525 53) 57),Z3789⟩,⟨⟨(R u79 Z745 79),(R (R Z6742 u10 10) u104 104),(R u79 Z745 79),(R u79 Z745 79)⟩,Z1799,(R u117 Z2751 117),(R (R (R (R Z5243 u32 32) u56 56) u96 96) u120 120)⟩,⟨⟨(R u68 Z1006 68),(R (R Z7112 u10 10) u104 104),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2052,Z3052,(R (R Z5593 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5813 u56 56) u120 120),(R u65 Z212 65),(R u65 Z212 65)⟩,(R u121 Z1280 121),(R u42 (R u14 Z2361 14) 42),Z3577⟩,⟨⟨Z535,Z6334,Z535,Z535⟩,Z1518,Z2634,Z3874⟩,⟨⟨(R u65 Z849 65),(R Z6891 u10 10),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u68 Z1853 68),Z2806,(R (R Z5336 u56 56) u120 120)⟩,⟨⟨(R u117 Z1065 117),(R (R Z7149 u10 10) u111 111),(R u117 Z1065 117),(R u117 Z1065 117)⟩,(R u42 (R Z2161 u10 10) 42),(R u57 (R u53 Z3123 53) 57),(R (R Z5622 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z303 u3 3) u15 15),Z5990,(R (R Z303 u3 3) u15 15),(R (R Z303 u3 3) u15 15)⟩,Z1349,Z2403,Z3683⟩,⟨⟨(R u68 Z590 68),Z6534,(R u68 Z590 68),(R u68 Z590 68)⟩,(R (R Z1574 u15 15) u32 32),Z2700,(R (R Z5084 u56 56) u120 120)⟩,⟨⟨(R Z913 u66 66),Z7009,(R Z913 u66 66),(R Z913 u66 66)⟩,(R u117 Z1911 117),(R u57 Z2920 57),(R (R Z5413 u56 56) u120 120)⟩,⟨⟨Z1122,(R Z7428 u104 104),Z1122,Z1122⟩,(R Z2239 u123 123),Z3237,(R (R Z5638 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z353 4),(R Z6114 u10 10),(R u4 Z353 4),(R u4 Z353 4)⟩,Z1423,(R u64 Z2464 64),Z3725⟩,⟨⟨(R u14 Z661 14),(R Z6658 u104 104),(R u14 Z661 14),(R u14 Z661 14)⟩,Z1718,(R u53 Z2731 53),(R (R Z5144 u56 56) u120 120)⟩,⟨⟨(R Z967 u67 67),(R Z7070 u10 10),(R Z967 u67 67),(R Z967 u67 67)⟩,(R Z1974 u104 104),(R u57 Z2951 57),(R (R Z5513 u32 32) u96 96)⟩,⟨⟨Z1164,(R Z7575 u111 111),Z1164,Z1164⟩,(R Z2290 u106 106),Z3333,(R (R Z5659 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z168 68),Z5737,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u57 Z1244 57),(R Z7783 u104 104),(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2348,Z3503⟩,⟨⟨(R (R (R Z488 u66 66) u78 78) u106 106),Z6262,(R (R (R Z488 u66 66) u78 78) u106 106),(R (R (R Z488 u66 66) u78 78) u106 106)⟩,Z1479,(R u121 (R u117 Z2551 117) 121),Z3823⟩,⟨⟨(R (R u79 Z754 79) u111 111),(R Z6746 u10 10),(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,Z1808,(R u53 Z2759 53),(R (R Z5254 u56 56) u120 120)⟩,⟨⟨(R u68 Z1013 68),(R (R Z7125 u10 10) u111 111),(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R u57 (R u42 Z2086 42) 57),(R u64 Z3070 64),(R (R Z5597 u32 32) u96 96)⟩⟩,⟨⟨⟨Z225,(R (R Z5824 u56 56) u120 120),Z225,Z225⟩,(R Z1313 u10 10),(R u42 (R u14 Z2366 14) 42),Z3594⟩,⟨⟨(R u4 Z554 4),Z6358,(R u4 Z554 4),(R u4 Z554 4)⟩,Z1533,Z2645,Z3878⟩,⟨⟨Z864,(R (R Z6895 u10 10) u104 104),Z864,Z864⟩,(R u68 Z1864 68),(R u53 Z2820 53),(R (R Z5344 u32 32) u96 96)⟩,⟨⟨Z1088,(R (R Z7167 u10 10) u111 111),Z1088,Z1088⟩,Z2196,(R u121 (R u117 Z3149 117) 121),(R (R Z5626 u32 32) u96 96)⟩⟩,⟨⟨⟨Z323,Z6010,Z323,Z323⟩,Z1372,Z2409,Z3692⟩,⟨⟨(R u14 Z606 14),(R Z6557 u111 111),(R u14 Z606 14),(R u14 Z606 14)⟩,(R u79 Z1593 79),(R Z2713 u120 120),(R (R Z5111 u56 56) u120 120)⟩,⟨⟨Z917,(R Z7028 u111 111),Z917,Z917⟩,Z1919,(R u57 Z2927 57),(R (R Z5431 u32 32) u96 96)⟩,⟨⟨Z1126,(R Z7450 u111 111),Z1126,Z1126⟩,(R u42 Z2243 42),(R (R Z3261 u111 111) u128 128),(R (R (R (R Z5643 u32 32) u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u68 Z371 68),(R Z6138 u10 10),(R u68 Z371 68),(R u68 Z371 68)⟩,Z1435,Z2469,Z3733⟩,⟨⟨(R u14 Z668 14),(R Z6678 u111 111),(R u14 Z668 14),(R u14 Z668 14)⟩,(R (R Z1760 u66 66) u106 106),(R u117 Z2737 117),(R (R Z5189 u56 56) u120 120)⟩,⟨⟨(R u4 Z973 4),(R (R Z7076 u10 10) u104 104),(R u4 Z973 4),(R u4 Z973 4)⟩,Z1984,(R u57 Z2955 57),(R (R Z5518 u32 32) u96 96)⟩,⟨⟨Z1179,Z7643,Z1179,Z1179⟩,(R Z2294 u106 106),Z3355,Z5685⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5718,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1204 u32 32) u56 56),Z7710,(R (R Z1204 u32 32) u56 56),(R (R Z1204 u32 32) u56 56)⟩,Z2319,Z3425⟩,⟨⟨(R u65 Z415 65),(R (R Z6157 u10 10) u111 111),(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1445 u96 96),(R u64 Z2474 64),Z3741⟩,⟨⟨(R u79 Z732 79),(R Z6713 u10 10),(R u79 Z732 79),(R u79 Z732 79)⟩,Z1765,(R u117 Z2742 117),(R (R Z5235 u32 32) u96 96)⟩,⟨⟨(R u4 Z986 4),(R (R Z7092 u10 10) u111 111),(R u4 Z986 4),(R u4 Z986 4)⟩,(R (R Z2024 u104 104) u111 111),(R u57 Z3003 57),(R (R Z5582 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5792 u56 56) u120 120),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1268 121),(R Z7797 u104 104),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u42 Z2354 42),Z3540⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R Z6282 u111 111),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,Z1498,(R Z2607 u122 122),Z3839⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z6836 u111 111),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,(R Z1817 u67 67),(R u117 Z2784 117),Z5285⟩,⟨⟨(R u53 Z1038 53),(R (R Z7134 u10 10) u111 111),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u121 Z2123 121),(R (R (R Z3100 u122 122) u123 123) u128 128),(R (R (R (R Z5604 u32 32) u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨Z270,(R Z5957 u10 10),Z270,Z270⟩,Z1326,Z2382,Z3620⟩,⟨⟨(R u68 Z577 68),Z6442,(R u68 Z577 68),(R u68 Z577 68)⟩,(R (R Z1550 u78 78) u96 96),(R Z2663 u123 123),Z3884⟩,⟨⟨Z895,(R Z6943 u111 111),Z895,Z895⟩,(R u53 Z1881 53),(R u117 Z2845 117),(R (R Z5349 u32 32) u96 96)⟩,⟨⟨Z1107,(R Z7304 u111 111),Z1107,Z1107⟩,Z2215,(R (R Z3205 u122 122) u128 128),(R (R Z5631 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z340 4),Z6070,(R u4 Z340 4),(R u4 Z340 4)⟩,(R Z1390 u123 123),Z2454,Z3712⟩,⟨⟨(R u79 Z640 79),Z6610,(R u79 Z640 79),(R u79 Z640 79)⟩,(R u1 Z1663 1),(R Z2718 u120 120),(R (R Z5120 u32 32) u96 96)⟩,⟨⟨Z952,(R Z7056 u10 10),Z952,Z952⟩,Z1946,(R u121 Z2941 121),(R (R (R (R Z5439 u32 32) u56 56) u96 96) u120 120)⟩,⟨⟨Z1135,(R Z7474 u104 104),Z1135,Z1135⟩,Z2274,(R u64 Z3276 64),(R (R (R (R Z5648 u32 32) u56 56) u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5723,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1230 u96 96) u120 120),Z7739,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,Z2328,Z3456⟩,⟨⟨(R u65 Z424 65),Z6206,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1470,(R (R (R Z2505 u104 104) u111 111) u128 128),Z3782⟩,⟨⟨(R u79 Z737 79),(R Z6737 u10 10),(R u79 Z737 79),(R u79 Z737 79)⟩,(R Z1788 u3 3),(R u117 Z2747 117),(R (R Z5240 u32 32) u96 96)⟩,⟨⟨(R u68 Z999 68),(R Z7108 u10 10),(R u68 Z999 68),(R u68 Z999 68)⟩,(R (R Z2028 u104 104) u111 111),(R u57 Z3013 57),(R (R Z5590 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5803 u56 56) u120 120),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1276 121),(R Z7833 u104 104),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u14 Z2358 14),Z3566⟩,⟨⟨(R u79 Z526 79),Z6318,(R u79 Z526 79),(R u79 Z526 79)⟩,(R u14 Z1508 14),(R Z2611 u122 122),Z3866⟩,⟨⟨(R u1 Z814 1),(R Z6875 u111 111),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u4 Z1837 4),(R u117 Z2788 117),(R (R Z5309 u56 56) u120 120)⟩,⟨⟨(R u117 Z1059 117),(R Z7140 u10 10),(R u117 Z1059 117),(R u117 Z1059 117)⟩,(R Z2131 u106 106),(R u57 (R u53 Z3110 53) 57),(R (R Z5618 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z280 u66 66) u78 78),Z5970,(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,(R Z1338 u122 122),(R (R Z2399 u78 78) u106 106),Z3674⟩,⟨⟨(R u68 Z586 68),Z6502,(R u68 Z586 68),(R u68 Z586 68)⟩,Z1566,Z2670,(R (R Z5060 u32 32) u96 96)⟩,⟨⟨Z905,Z6997,Z905,Z905⟩,(R u117 Z1900 117),(R Z2857 u120 120),(R (R Z5386 u56 56) u120 120)⟩,⟨⟨Z1116,(R (R Z7385 u104 104) u111 111),Z1116,Z1116⟩,Z2230,Z3211,(R (R Z5635 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z347 4),(R Z6102 u10 10),(R u4 Z347 4),(R u4 Z347 4)⟩,Z1394,(R u64 Z2460 64),Z3718⟩,⟨⟨(R u14 Z655 14),Z6634,(R u14 Z655 14),(R u14 Z655 14)⟩,(R u65 Z1700 65),(R u53 Z2725 53),(R (R Z5124 u32 32) u96 96)⟩,⟨⟨Z961,(R Z7064 u10 10),Z961,Z961⟩,Z1968,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R Z5450 u56 56) u120 120)⟩,⟨⟨Z1155,(R Z7480 u111 111),Z1155,Z1155⟩,Z2285,Z3323,(R (R Z5652 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z5730,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1235,(R (R Z7756 u104 104) u111 111),Z1235,Z1235⟩,(R Z2345 u111 111),Z3472⟩,⟨⟨(R u65 Z431 65),Z6238,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1474,(R u121 (R u117 Z2538 117) 121),Z3801⟩,⟨⟨(R u79 Z748 79),(R Z6743 u10 10),(R u79 Z748 79),(R u79 Z748 79)⟩,Z1802,(R u117 Z2752 117),(R (R Z5244 u32 32) u96 96)⟩,⟨⟨(R u68 Z1008 68),(R Z7118 u10 10),(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R Z2055 u56 56),(R u64 Z3057 64),(R (R (R (R Z5594 u32 32) u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z5815,(R u65 Z214 65),(R u65 Z214 65)⟩,Z1282,(R u14 Z2363 14),Z3589⟩,⟨⟨(R u79 Z538 79),(R Z6338 u111 111),(R u79 Z538 79),(R u79 Z538 79)⟩,(R u14 Z1519 14),Z2635,Z3875⟩,⟨⟨(R u65 Z851 65),(R Z6892 u10 10),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u68 Z1854 68),(R u53 Z2817 53),(R (R Z5340 u32 32) u96 96)⟩,⟨⟨(R u117 Z1067 117),(R (R Z7155 u10 10) u111 111),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u42 (R Z2162 u10 10) 42),(R u121 (R u117 Z3136 117) 121),(R (R Z5623 u32 32) u96 96)⟩⟩,⟨⟨⟨Z310,Z5998,Z310,Z310⟩,Z1363,Z2404,Z3684⟩,⟨⟨(R u68 Z592 68),(R Z6546 u104 104),(R u68 Z592 68),(R u68 Z592 68)⟩,Z1590,Z2701,(R (R Z5089 u32 32) u96 96)⟩,⟨⟨(R Z914 u66 66),(R Z7010 u104 104),(R Z914 u66 66),(R Z914 u66 66)⟩,(R u117 Z1913 117),(R u57 Z2921 57),(R (R Z5414 u56 56) u120 120)⟩,⟨⟨Z1123,(R Z7431 u111 111),Z1123,Z1123⟩,(R (R Z2240 u111 111) u123 123),(R (R (R Z3258 u111 111) u123 123) u128 128),(R (R (R (R Z5639 u32 32) u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u68 Z361 68),(R Z6122 u10 10),(R u68 Z361 68),(R u68 Z361 68)⟩,Z1424,(R u64 Z2466 64),Z3727⟩,⟨⟨(R u14 Z662 14),(R (R Z6662 u104 104) u111 111),(R u14 Z662 14),(R u14 Z662 14)⟩,(R u42 Z1729 42),(R u53 Z2732 53),(R (R Z5161 u56 56) u120 120)⟩,⟨⟨(R Z968 u67 67),(R Z7071 u10 10),(R Z968 u67 67),(R Z968 u67 67)⟩,Z1975,(R u57 (R u42 Z2952 42) 57),(R (R Z5514 u32 32) u96 96)⟩,⟨⟨Z1174,(R Z7591 u104 104),Z1174,Z1174⟩,(R Z2291 u106 106),Z3337,(R (R Z5676 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z169 68),(R (R Z5739 u56 56) u120 120),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u57 Z1248 57),(R (R Z7784 u104 104) u111 111),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u42 Z2349 42),Z3527⟩,⟨⟨(R (R Z490 u66 66) u106 106),Z6266,(R (R Z490 u66 66) u106 106),(R (R Z490 u66 66) u106 106)⟩,Z1487,Z2576,Z3830⟩,⟨⟨(R (R u79 Z755 79) u111 111),Z6781,(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,(R Z1813 u67 67),(R u53 Z2760 53),Z5260⟩,⟨⟨(R u68 Z1015 68),(R Z7128 u10 10),(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R u57 (R u42 Z2089 42) 57),(R u64 Z3071 64),(R (R Z5599 u32 32) u96 96)⟩⟩,⟨⟨⟨Z228,(R (R Z5834 u56 56) u120 120),Z228,Z228⟩,Z1315,(R u42 (R u14 Z2367 14) 42),Z3595⟩,⟨⟨(R u4 Z555 4),(R Z6378 u104 104),(R u4 Z555 4),(R u4 Z555 4)⟩,Z1535,Z2649,Z3880⟩,⟨⟨Z869,(R (R Z6898 u10 10) u111 111),Z869,Z869⟩,Z1871,(R u53 Z2821 53),(R (R Z5345 u32 32) u96 96)⟩,⟨⟨Z1097,(R Z7199 u111 111),Z1097,Z1097⟩,Z2198,Z3158,(R (R Z5627 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u79 Z327 79),(R Z6017 u111 111),(R u79 Z327 79),(R u79 Z327 79)⟩,Z1373,Z2412,Z3696⟩,⟨⟨(R u14 Z609 14),(R Z6558 u111 111),(R u14 Z609 14),(R u14 Z609 14)⟩,(R u79 Z1595 79),(R Z2714 u120 120),(R (R Z5115 u32 32) u96 96)⟩,⟨⟨Z935,(R Z7038 u10 10),Z935,Z935⟩,Z1924,(R u57 Z2928 57),(R (R Z5432 u32 32) u96 96)⟩,⟨⟨Z1127,Z7451,Z1127,Z1127⟩,(R u42 Z2245 42),(R (R Z3263 u111 111) u123 123),(R (R Z5644 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z372 68),(R Z6142 u10 10),(R u68 Z372 68),(R u68 Z372 68)⟩,Z1436,(R u64 Z2470 64),Z3735⟩,⟨⟨(R u14 Z672 14),Z6682,(R u14 Z672 14),(R u14 Z672 14)⟩,(R Z1761 u66 66),(R u117 Z2738 117),(R (R Z5195 u32 32) u96 96)⟩,⟨⟨(R u4 Z976 4),(R Z7078 u10 10),(R u4 Z976 4),(R u4 Z976 4)⟩,Z1986,(R u57 (R u42 Z2956 42) 57),(R (R Z5519 u32 32) u96 96)⟩,⟨⟨Z1180,(R Z7646 u104 104),Z1180,Z1180⟩,Z2295,Z3359,Z5691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z5719,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z7724 u111 111),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,Z2320,Z3427⟩,⟨⟨(R u65 Z418 65),(R (R Z6158 u10 10) u111 111),(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1446 u96 96),Z2493,Z3763⟩,⟨⟨(R u79 Z733 79),(R Z6732 u10 10),(R u79 Z733 79),(R u79 Z733 79)⟩,Z1779,(R u117 Z2743 117),(R (R Z5236 u32 32) u96 96)⟩,⟨⟨(R u4 Z987 4),(R Z7097 u10 10),(R u4 Z987 4),(R u4 Z987 4)⟩,(R (R Z2025 u104 104) u111 111),(R u57 Z3010 57),(R (R Z5583 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),Z5794,(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨(R u121 Z1270 121),(R Z7800 u111 111),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u42 (R u14 Z2355 14) 42),Z3547⟩,⟨⟨(R (R Z515 u3 3) u15 15),Z6286,(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,Z1499,(R Z2608 u122 122),Z3840⟩,⟨⟨(R u79 Z791 79),Z6839,(R u79 Z791 79),(R u79 Z791 79)⟩,Z1818,(R u117 Z2785 117),Z5291⟩,⟨⟨(R u117 Z1053 117),(R Z7135 u10 10),(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u121 Z2125 121),(R (R (R Z3101 u122 122) u123 123) u128 128),(R (R Z5605 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z275 u66 66) u78 78),(R Z5958 u10 10),(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,Z1328,Z2388,Z3645⟩,⟨⟨(R u68 Z580 68),Z6450,(R u68 Z580 68),(R u68 Z580 68)⟩,(R (R Z1552 u78 78) u96 96),(R Z2665 u123 123),Z3885⟩,⟨⟨Z899,(R Z6968 u111 111),Z899,Z899⟩,(R u53 Z1885 53),(R u117 Z2846 117),(R (R Z5351 u32 32) u96 96)⟩,⟨⟨Z1110,(R Z7359 u111 111),Z1110,Z1110⟩,Z2217,(R (R Z3206 u122 122) u128 128),(R (R Z5632 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z341 4),(R Z6078 u104 104),(R u4 Z341 4),(R u4 Z341 4)⟩,(R Z1391 u123 123),Z2456,Z3713⟩,⟨⟨(R u79 Z641 79),Z6614,(R u79 Z641 79),(R u79 Z641 79)⟩,(R u65 Z1689 65),(R u53 Z2722 53),(R (R Z5121 u32 32) u96 96)⟩,⟨⟨Z954,(R Z7057 u10 10),Z954,Z954⟩,Z1948,(R u121 Z2942 121),(R (R Z5440 u32 32) u96 96)⟩,⟨⟨Z1137,(R Z7475 u104 104),Z1137,Z1137⟩,Z2275,(R u64 (R Z3285 u56 56) 64),(R (R (R (R Z5649 u32 32) u56 56) u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5724,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z7751 u111 111),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,Z2330,Z3458⟩,⟨⟨(R u65 Z427 65),Z6214,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1471,(R u57 (R u53 Z2512 53) 57),Z3786⟩,⟨⟨(R u79 Z739 79),(R Z6738 u10 10),(R u79 Z739 79),(R u79 Z739 79)⟩,Z1796,(R u117 Z2748 117),(R (R Z5241 u32 32) u96 96)⟩,⟨⟨(R u68 Z1002 68),(R Z7109 u10 10),(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R Z2029 u111 111),(R u57 Z3014 57),(R (R Z5591 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z5805,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1277 121),(R (R Z7834 u104 104) u111 111),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u42 Z2359 42),Z3570⟩,⟨⟨(R u79 Z531 79),(R Z6326 u104 104),(R u79 Z531 79),(R u79 Z531 79)⟩,(R u14 Z1510 14),Z2613,Z3868⟩,⟨⟨(R u65 Z840 65),(R Z6878 u111 111),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u4 Z1838 4),(R u117 Z2789 117),(R (R Z5314 u32 32) u96 96)⟩,⟨⟨(R u117 Z1062 117),(R Z7141 u10 10),(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R u42 Z2157 42),(R u57 (R u53 Z3116 53) 57),(R (R Z5619 u32 32) u96 96)⟩⟩,⟨⟨⟨Z281,Z5974,Z281,Z281⟩,(R Z1339 u122 122),(R (R Z2400 u78 78) u106 106),Z3675⟩,⟨⟨(R u68 Z587 68),Z6514,(R u68 Z587 68),(R u68 Z587 68)⟩,Z1568,Z2680,(R (R Z5069 u56 56) u120 120)⟩,⟨⟨Z908,Z6999,Z908,Z908⟩,(R u117 Z1905 117),(R u57 Z2916 57),Z5389⟩,⟨⟨Z1117,(R Z7392 u111 111),Z1117,Z1117⟩,(R (R Z2236 u111 111) u123 123),(R u64 Z3220 64),(R (R Z5636 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z351 4),(R Z6106 u10 10),(R u4 Z351 4),(R u4 Z351 4)⟩,Z1398,(R u64 Z2462 64),Z3719⟩,⟨⟨(R u14 Z656 14),(R Z6642 u111 111),(R u14 Z656 14),(R u14 Z656 14)⟩,(R u65 Z1703 65),(R u53 Z2728 53),(R (R Z5125 u32 32) u96 96)⟩,⟨⟨(R Z964 u67 67),(R (R Z7065 u10 10) u111 111),(R Z964 u67 67),(R Z964 u67 67)⟩,(R Z1971 u104 104),(R u57 (R u42 Z2949 42) 57),Z5457⟩,⟨⟨Z1157,(R Z7483 u111 111),Z1157,Z1157⟩,Z2287,Z3327,Z5654⟩⟩⟩,⟨⟨⟨⟨(R u4 Z156 4),Z5731,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u57 Z1239 57),(R Z7763 u111 111),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2346,Z3491⟩,⟨⟨Z436,Z6250,Z436,Z436⟩,Z1476,(R u121 (R u117 Z2544 117) 121),Z3806⟩,⟨⟨(R u79 Z752 79),(R Z6744 u10 10),(R u79 Z752 79),(R u79 Z752 79)⟩,Z1803,Z2753,(R (R Z5245 u32 32) u96 96)⟩,⟨⟨(R u68 Z1010 68),(R Z7119 u10 10),(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R Z2056 u56 56),Z3062,(R (R Z5595 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z5821,(R u65 Z218 65),(R u65 Z218 65)⟩,Z1288,(R u14 Z2364 14),Z3591⟩,⟨⟨(R Z543 u67 67),Z6342,(R Z543 u67 67),(R Z543 u67 67)⟩,(R u14 Z1520 14),Z2636,Z3876⟩,⟨⟨(R u65 Z854 65),(R Z6893 u10 10),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u68 Z1859 68),(R u53 Z2818 53),(R (R Z5341 u32 32) u96 96)⟩,⟨⟨(R u117 Z1069 117),(R (R (R Z7160 u10 10) u104 104) u111 111),(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2189,(R u121 (R u117 Z3142 117) 121),(R (R Z5624 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u79 Z316 79),Z6002,(R u79 Z316 79),(R u79 Z316 79)⟩,Z1368,Z2406,Z3689⟩,⟨⟨Z595,Z6554,Z595,Z595⟩,(R u79 Z1591 79),Z2706,(R (R Z5098 u56 56) u120 120)⟩,⟨⟨(R Z915 u66 66),(R Z7013 u111 111),(R Z915 u66 66),(R Z915 u66 66)⟩,(R u117 Z1914 117),(R u57 Z2922 57),Z5416⟩,⟨⟨Z1124,(R Z7441 u111 111),Z1124,Z1124⟩,(R (R Z2241 u111 111) u123 123),(R (R Z3259 u123 123) u128 128),(R (R Z5640 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z365 68),(R Z6126 u10 10),(R u68 Z365 68),(R u68 Z365 68)⟩,Z1429,Z2467,Z3729⟩,⟨⟨(R u14 Z666 14),(R Z6666 u104 104),(R u14 Z666 14),(R u14 Z666 14)⟩,Z1744,(R u53 Z2735 53),(R (R Z5168 u56 56) u120 120)⟩,⟨⟨(R Z969 u67 67),(R Z7072 u10 10),(R Z969 u67 67),(R Z969 u67 67)⟩,Z1977,(R u57 Z2953 57),(R (R Z5515 u32 32) u96 96)⟩,⟨⟨Z1176,Z7593,Z1176,Z1176⟩,(R Z2292 u106 106),Z3341,Z5680⟩⟩⟩,⟨⟨⟨⟨(R u68 Z170 68),(R (R Z5749 u56 56) u120 120),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u57 Z1250 57),Z7787,(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2350,Z3530⟩,⟨⟨(R (R (R Z491 u66 66) u78 78) u106 106),(R Z6270 u104 104),(R (R (R Z491 u66 66) u78 78) u106 106),(R (R (R Z491 u66 66) u78 78) u106 106)⟩,Z1495,Z2581,Z3833⟩,⟨⟨(R (R u79 Z756 79) u111 111),(R Z6787 u104 104),(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,(R Z1814 u67 67),(R u53 Z2761 53),Z5261⟩,⟨⟨(R u68 Z1016 68),(R (R Z7131 u10 10) u104 104),(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R u57 (R u42 Z2093 42) 57),Z3072,(R (R Z5600 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u14 Z248 14),(R (R Z5858 u56 56) u120 120),(R u14 Z248 14),(R u14 Z248 14)⟩,Z1316,(R u14 Z2368 14),Z3596⟩,⟨⟨(R u4 Z563 4),Z6394,(R u4 Z563 4),(R u4 Z563 4)⟩,Z1544,Z2658,Z3881⟩,⟨⟨Z871,Z6910,Z871,Z871⟩,(R u53 Z1874 53),(R u53 Z2822 53),(R (R Z5346 u32 32) u96 96)⟩,⟨⟨Z1100,(R Z7251 u104 104),Z1100,Z1100⟩,Z2207,(R u64 Z3173 64),(R (R (R (R Z5628 u32 32) u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨(R Z330 u67 67),(R Z6018 u111 111),(R Z330 u67 67),(R Z330 u67 67)⟩,Z1378,Z2413,Z3707⟩,⟨⟨(R u79 Z637 79),Z6570,(R u79 Z637 79),(R u79 Z637 79)⟩,(R u79 Z1596 79),(R Z2715 u120 120),(R (R Z5116 u32 32) u96 96)⟩,⟨⟨(R Z938 u3 3),(R Z7042 u10 10),(R Z938 u3 3),(R Z938 u3 3)⟩,Z1937,(R u57 Z2929 57),(R (R Z5434 u32 32) u96 96)⟩,⟨⟨Z1128,(R Z7455 u104 104),Z1128,Z1128⟩,(R u42 Z2254 42),(R u64 Z3265 64),(R (R Z5645 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z377 68),(R (R Z6146 u10 10) u104 104),(R u68 Z377 68),(R u68 Z377 68)⟩,(R Z1441 u96 96),(R u64 Z2471 64),Z3737⟩,⟨⟨(R u14 (R Z675 u10 10) 14),(R Z6689 u111 111),(R u14 (R Z675 u10 10) 14),(R u14 (R Z675 u10 10) 14)⟩,(R (R Z1762 u66 66) u106 106),(R u117 Z2739 117),(R (R Z5209 u32 32) u96 96)⟩,⟨⟨(R u4 Z978 4),(R (R Z7079 u10 10) u111 111),(R u4 Z978 4),(R u4 Z978 4)⟩,Z1990,(R u57 Z3000 57),(R (R Z5520 u32 32) u96 96)⟩,⟨⟨Z1181,Z7648,Z1181,Z1181⟩,Z2299,Z3384,(R (R Z5698 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17744 ok17744)
