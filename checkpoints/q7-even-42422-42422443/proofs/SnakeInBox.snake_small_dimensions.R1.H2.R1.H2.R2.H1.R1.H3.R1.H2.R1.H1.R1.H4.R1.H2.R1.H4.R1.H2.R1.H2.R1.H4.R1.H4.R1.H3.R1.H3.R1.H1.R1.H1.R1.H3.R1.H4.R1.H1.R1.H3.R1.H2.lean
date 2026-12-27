import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s24812 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375485) (lf 90117) (lf 90117)) (node (lf 3422871587) (lf 113261241024556) (lf 3422871587) (lf 3422871587)) (node (lf 15638012103) (lf 15235055652) (lf 15638012103) (lf 15638012103)) (node (lf 7449927759) (lf 120959030493246) (lf 7449927759) (lf 7449927759))) (node (node (lf 1384601) (lf 810743599364210734) (lf 1384601) (lf 1384601)) (node (lf 12550758563) (lf 116562057658446) (lf 12550758563) (lf 12550758563)) (node (lf 16174948497) (lf 7969660049559096819724) (lf 16174948497) (lf 16174948497)) (lf 7852433461)) (node (node (lf 1204243) (lf 1144031962157006934) (lf 1204243) (lf 1204243)) (node (lf 797232803100295312) (lf 1135020364117262414) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12765696388745191309338) (lf 7969669061156398088212) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3178761)) (node (node (lf 50031738740763) (lf 1035944469373550620) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341871) (lf 1022425976594284558) (lf 8523341871) (lf 8523341871)) (node (lf 62129454243941) (lf 101165404979226) (lf 62129454243941) (lf 62129454243941)) (lf 3227973))) (node (node (node (lf 1204359) (lf 86870478536732) (lf 1204359) (lf 1204359)) (node (lf 8412490009117514285188) (lf 1135001672419590188) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14832722061) (lf 1044959919931719728) (lf 14832722061) (lf 14832722061)) (lf 1974385)) (node (node (lf 13624369291) (lf 13825531982) (lf 13624369291) (lf 13624369291)) (node (lf 103915460010125) (lf 138552827412566) (lf 103915460010125) (lf 103915460010125)) (node (lf 102762974726246480931749908) (lf 7231844329804901122060) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2023655)) (node (node (lf 46732801187861) (lf 1135039056419192944) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973740181) (lf 9372081013107238862932) (lf 101716973740181) (lf 101716973740181)) (node (lf 2089167) (lf 7674566191972782178324) (lf 2089167) (lf 2089167)) (lf 3178773)) (node (node (lf 18143888187405) (lf 8412499010814847860766) (lf 18143888187405) (lf 18143888187405)) (node (lf 4228259873) (lf 1022431474555158548) (lf 4228259873) (lf 4228259873)) (node (lf 16175145129) (lf 12617777184) (lf 16175145129) (lf 16175145129)) (lf 3490133))) (node (node (node (lf 1613957) (lf 117656804573212) (lf 1613957) (lf 1613957)) (node (lf 2751782949) (lf 7896134300734210031662) (lf 2751782949) (lf 2751782949)) (node (lf 12322920481182758551622) (lf 1022425979815510078) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 958563)) (node (node (lf 81605370723237347941498886) (lf 16107233392) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 91277957943850287122169870) (lf 7822347331036307374138) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119311441748167) (lf 7010429358823966933006) (lf 119311441748167) (lf 119311441748167)) (lf 134155989614776)) (node (node (lf 10256777027746147745798) (lf 1134993975837704220) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416622761) (lf 1135033558256894042) (lf 12416622761) (lf 12416622761)) (node (lf 827491) (lf 107762072190996) (lf 827491) (lf 827491)) (lf 3178785)) (node (node (lf 34636696838159) (lf 139648580960286) (lf 34636696838159) (lf 34636696838159)) (node (lf 97926681115941660810297348) (lf 1022405086678351898) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1958115) (lf 104464745218086) (lf 1958115) (lf 1958115)) (lf 3195229))) (node (node (node (lf 335889) (lf 927828389891653637) (lf 335889) (lf 335889)) (node (lf 15637749925) (lf 954862083089530932) (lf 15637749925) (lf 15637749925)) (node (lf 62127843434513) (lf 1044959922616074328) (lf 62127843434513) (lf 62127843434513)) (lf 2023651)) (node (node (lf 3288473613) (lf 1135020364855738446) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959783715651726) (lf 1144016568389943354) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 48934106603545) (lf 7305658328797149446158) (lf 48934106603545) (lf 48934106603545)) (lf 1139548161054703804)) (node (node (lf 5973155865) (lf 15435874332) (lf 5973155865) (lf 5973155865)) (node (lf 9224227824150619963546) (lf 1022413881831981068) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8707908163813707907236) (lf 104463671476246) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3408175)) (node (node (lf 10671579279) (lf 1026907583170691102) (lf 10671579279) (lf 10671579279)) (node (lf 8486466157489772093574) (lf 124807187529760) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8389500973) (lf 891817192441036862) (lf 8389500973) (lf 8389500973)) (lf 3457387)))) (node (node (node (node (lf 155655) (lf 3473789) (lf 155655) (lf 155655)) (node (lf 12013854883) (lf 126455380754476) (lf 12013854883) (lf 12013854883)) (node (lf 14564335817) (lf 124807187578918) (lf 14564335817) (lf 14564335817)) (node (lf 7449731119) (lf 8560226106682844512324) (lf 7449731119) (lf 7449731119))) (node (node (lf 1138699) (lf 927837189676056622) (lf 1138699) (lf 1138699)) (node (lf 11068262641749675245580) (lf 131955220676686) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6107619411) (lf 6125012663782550487052) (lf 6107619411) (lf 6107619411)) (lf 2007221)) (node (node (lf 10134659219) (lf 138547525812314) (lf 10134659219) (lf 10134659219)) (node (lf 1080961228892078224) (lf 9371981930616901648462) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 68725718605909) (lf 6789095454835348815892) (lf 68725718605909) (lf 68725718605909)) (lf 3293449)) (node (node (lf 837756402512576650) (lf 1080981565829988380) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823216607263) (lf 1044959917650018318) (lf 69823216607263) (lf 69823216607263)) (node (lf 13282128667113555558440) (lf 104463939911706) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3260743))) (node (node (node (lf 1597579) (lf 98959536390149) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 9372026947921477763116) (lf 1368103) (lf 1368103)) (node (lf 15906611397) (lf 124807187726392) (lf 15906611397) (lf 15906611397)) (lf 13577312605488510795824)) (node (node (lf 9887580933094851559428) (lf 14362402902) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8707655931444491223180) (lf 16107044954) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121510330671253) (lf 96766418878476) (lf 121510330671253) (lf 121510330671253)) (lf 16577798361)) (node (node (lf 83418980840616371656237060) (lf 1144052852273938437) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 101716973625493) (lf 1135024762163773526) (lf 101716973625493) (lf 101716973625493)) (node (lf 139652339712158) (lf 7010510426915794632724) (lf 139652339712158) (lf 139652339712158)) (lf 3326229)) (node (node (lf 10478164982626875818004) (lf 8412526032412612132894) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 175926021586976) (lf 1022401787874983958) (lf 175926021586976) (lf 175926021586976)) (node (lf 892971) (lf 118757993938976) (lf 892971) (lf 892971)) (lf 3490135))) (node (node (node (lf 581639) (lf 125353386082332) (lf 581639) (lf 581639)) (node (lf 3288670245) (lf 9371909855430677545006) (lf 3288670245) (lf 3288670245)) (node (lf 114912858300559) (lf 16845930564) (lf 114912858300559) (lf 114912858300559)) (lf 974931)) (node (node (lf 113811198828687) (lf 17046683653) (lf 113811198828687) (lf 113811198828687)) (node (lf 97318524510351) (lf 9298086856935755857978) (lf 97318524510351) (lf 97318524510351)) (node (lf 14564384919) (lf 7010438366023221690382) (lf 14564384919) (lf 14564384919)) (lf 1007707)) (node (node (lf 963857191877664902) (lf 927837185984806940) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 11585104751532957909018) (lf 9371981942711529554020) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1859779) (lf 5903651740395191353366) (lf 1859779) (lf 1859779)) (lf 3326241)) (node (node (lf 105014166282395) (lf 9371783745845017919518) (lf 105014166282395) (lf 105014166282395)) (node (lf 14295834821) (lf 124807187480602) (lf 14295834821) (lf 14295834821)) (node (lf 1859787) (lf 12617908272) (lf 1859787) (lf 1859787)) (lf 3424613))) (node (node (node (lf 1106053) (lf 1035914784640122910) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 1026919677798596660) (lf 1400875) (lf 1400875)) (node (lf 1513271052884049936) (lf 15235514460) (lf 1513271052884049936) (lf 1513271052884049936)) (lf 2056403)) (node (node (lf 5436219409) (lf 1144027564110495822) (lf 5436219409) (lf 5436219409)) (node (lf 3288719405) (lf 9372080998813587701818) (lf 3288719405) (lf 3288719405)) (node (lf 1549287205720621080) (lf 101164599672846) (lf 1549287205720621080) (lf 1549287205720621080)) (lf 14093884496544902529086)) (node (node (lf 14563877015) (lf 954865381221548060) (lf 14563877015) (lf 14563877015)) (node (lf 139100906021045) (lf 1022431474018287628) (lf 139100906021045) (lf 139100906021045)) (node (lf 108203214782563847118798918) (lf 6493974574551758274586) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309881)) (node (node (lf 12819095695) (lf 1144001175227154462) (lf 12819095695) (lf 12819095695)) (node (lf 5436416071) (lf 1022435873407041568) (lf 5436416071) (lf 5436416071)) (node (lf 16980484325) (lf 990899682778251332) (lf 16980484325) (lf 16980484325)) (lf 3441009)))) (node (node (node (node (lf 548875) (lf 3383707) (lf 548875) (lf 548875)) (node (lf 55528894341157) (lf 927836087278747692) (lf 55528894341157) (lf 55528894341157)) (node (lf 6107553867) (lf 1044959919260631078) (lf 6107553867) (lf 6107553867)) (node (lf 16175194287) (lf 120959567364166) (lf 16175194287) (lf 16175194287))) (node (node (lf 9597722763) (lf 1080959577006932014) (lf 9597722763) (lf 9597722763)) (node (lf 97318390292645) (lf 14227816532) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430134467) (lf 7969687071156861091852) (lf 14430134467) (lf 14430134467)) (lf 16443547861)) (node (node (lf 10403111059) (lf 1080989263820882020) (lf 10403111059) (lf 10403111059)) (node (lf 12148170915) (lf 963886874530332756) (lf 12148170915) (lf 12148170915)) (node (lf 1567303803656110108) (lf 8117261028144852451348) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 3244301)) (node (node (lf 102264984453258) (lf 1035953265466703900) (lf 102264984453258) (lf 102264984453258)) (node (lf 140200551768223) (lf 1022401787740766228) (lf 140200551768223) (lf 140200551768223)) (node (lf 16175145191) (lf 120956614574106) (lf 16175145191) (lf 16175145191)) (lf 3490127))) (node (node (node (lf 7158066364012550996100) (lf 102258473926661) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005338443943) (lf 116559910174766) (lf 127005338443943) (lf 127005338443943)) (node (lf 1062970472298791108) (lf 16845832248) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 132507057660081)) (node (node (lf 11611021453) (lf 15301640197) (lf 11611021453) (lf 11611021453)) (node (lf 1433647) (lf 131956697071716) (lf 1433647) (lf 1433647)) (node (lf 9002984002601856041108) (lf 12617613324) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16443580601)) (node (node (lf 954846693886673028) (lf 10603446300) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9002857885867424759972) (lf 9298194958719975735382) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777873) (lf 101165002326036) (lf 1777873) (lf 1777873)) (lf 3277079)) (node (node (lf 18144022454287) (lf 113260301500446) (lf 18144022454287) (lf 18144022454287)) (node (lf 13356277955) (lf 124807187447830) (lf 13356277955) (lf 13356277955)) (node (lf 811051) (lf 12617809956) (lf 811051) (lf 811051)) (lf 3277145))) (node (node (node (lf 1630343) (lf 138547525812252) (lf 1630343) (lf 1630343)) (node (lf 7046832169) (lf 9371972905825460846638) (lf 7046832169) (lf 7046832169)) (node (lf 131405666967695) (lf 1044959921408114758) (lf 131405666967695) (lf 131405666967695)) (lf 679987)) (node (node (lf 7600842271574581174406) (lf 1026922978548154426) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 105015240155279) (lf 9298113878533520130106) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134423) (lf 7010456380421731205134) (lf 14430134423) (lf 14430134423)) (lf 2056379)) (node (node (lf 2214797335) (lf 12080021532) (lf 2214797335) (lf 2214797335)) (node (lf 105016045559987) (lf 9372081028500401651824) (lf 105016045559987) (lf 105016045559987)) (node (lf 107598678076773038304280644) (lf 846764700942467094) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3260711)) (node (node (lf 10805829783) (lf 8486430102297896402974) (lf 10805829783) (lf 10805829783)) (node (lf 56630687948871) (lf 1022438072027676698) (lf 56630687948871) (lf 56630687948871)) (node (lf 1663147) (lf 114361021104176) (lf 1663147) (lf 1663147)) (lf 3408231))) (node (node (node (lf 1646727) (lf 783720902088310828) (lf 1646727) (lf 1646727)) (node (lf 3020251147) (lf 9372080995515052818484) (lf 3020251147) (lf 3020251147)) (node (lf 16174948559) (lf 5903597691702104670220) (lf 16174948559) (lf 16174948559)) (lf 1728691)) (node (node (lf 14026940559) (lf 1026937272333533268) (lf 14026940559) (lf 14026940559)) (node (lf 7583703085) (lf 9371900865823608832078) (lf 7583703085) (lf 7583703085)) (node (lf 14564384921) (lf 104463134605326) (lf 14564384921) (lf 14564384921)) (lf 17114783935)) (node (node (lf 12416458905) (lf 963883575726948380) (lf 12416458905) (lf 12416458905)) (node (lf 138551150198964) (lf 15234859020) (lf 138551150198964) (lf 138551150198964)) (node (lf 135805324288167) (lf 7231844337501482516506) (lf 135805324288167) (lf 135805324288167)) (lf 3506491)) (node (node (lf 2214846489) (lf 9298239963929923944478) (lf 2214846489) (lf 2214846489)) (node (lf 5973286981) (lf 16845635616) (lf 5973286981) (lf 5973286981)) (node (lf 16980484269) (lf 990910677894529112) (lf 16980484269) (lf 16980484269)) (lf 3391859)))) (node (node (node (node (lf 1138821) (lf 3506559) (lf 1138821) (lf 1138821)) (node (lf 125905692565667) (lf 963864884297777196) (lf 125905692565667) (lf 125905692565667)) (node (lf 13893197963) (lf 124807187660848) (lf 13893197963) (lf 13893197963)) (node (lf 17114718415) (lf 120960775323736) (lf 17114718415) (lf 17114718415))) (node (node (lf 10403045515) (lf 954862082686615559) (lf 10403045515) (lf 10403045515)) (node (lf 97318390243469) (lf 139652204838996) (lf 97318390243469) (lf 97318390243469)) (node (lf 51133264076869) (lf 6493974566855176880140) (lf 51133264076869) (lf 51133264076869)) (lf 8523800679)) (node (node (lf 14161240211) (lf 1144039658738401380) (lf 14161240211) (lf 14161240211)) (node (lf 837768498751226002) (lf 1026937269984641108) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 16980353237) (lf 6789122476433113088020) (lf 16980353237) (lf 16980353237)) (lf 3211535)) (node (node (lf 51129505521691) (lf 8486276979910565527582) (lf 51129505521691) (lf 51129505521691)) (node (lf 1144019321196232862) (lf 124807187431444) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 16175145189) (lf 96767761055776) (lf 16175145189) (lf 16175145189)) (lf 3260753))) (node (node (node (lf 565253) (lf 116553869918213) (lf 565253) (lf 565253)) (node (lf 1035920284480454790) (lf 138550143057966) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1062970471896088716) (lf 124809066807384) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 1085498367919390896)) (node (node (lf 43433863553039) (lf 15436144742) (lf 43433863553039) (lf 43433863553039)) (node (lf 34637904994319) (lf 138553901154406) (lf 34637904994319) (lf 34637904994319)) (node (lf 48934106488855) (lf 114358605185036) (lf 48934106488855) (lf 48934106488855)) (lf 135256306679992)) (node (node (lf 1237015) (lf 963857187447488540) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424645268) (lf 9372081014206750490710) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14832836769) (lf 990895282047385620) (lf 14832836769) (lf 14832836769)) (lf 3490077)) (node (node (lf 34636831121423) (lf 125354929586206) (lf 34636831121423) (lf 34636831121423)) (node (lf 14161633475) (lf 1022438071759241238) (lf 14161633475) (lf 14161633475)) (node (lf 1941731) (lf 101166210285606) (lf 1941731) (lf 1941731)) (lf 3440987))) (node (node (node (lf 598023) (lf 783713205506916382) (lf 598023) (lf 598023)) (node (lf 12416524455) (lf 138550545711156) (lf 12416524455) (lf 12416524455)) (node (lf 16040714383) (lf 1044959922079203408) (lf 16040714383) (lf 16040714383)) (lf 2007267)) (node (node (lf 2214731791) (lf 1026933971449659397) (lf 2214731791) (lf 2214731791)) (node (lf 105015105872015) (lf 9371909862027747311674) (lf 105015105872015) (lf 105015105872015)) (node (lf 16577650839) (lf 7305631307199385174030) (lf 16577650839) (lf 16577650839)) (lf 1711436586065756252)) (node (node (lf 3825410069) (lf 14227767324) (lf 3825410069) (lf 3825410069)) (node (lf 105015911276699) (lf 1022401787203895308) (lf 105015911276699) (lf 105015911276699)) (node (lf 134705812644005) (lf 96767089967126) (lf 134705812644005) (lf 134705812644005)) (lf 3391789)) (node (node (lf 87421577519247) (lf 9298113863140357341214) (lf 87421577519247) (lf 87421577519247)) (node (lf 127008023109831) (lf 1022407286104293408) (lf 127008023109831) (lf 127008023109831)) (node (lf 8389533805) (lf 855787295641944120) (lf 8389533805) (lf 8389533805)) (lf 3211625))) (node (node (node (lf 1646725) (lf 1035922481221517356) (lf 1646725) (lf 1646725)) (node (lf 12550774955) (lf 126456320278586) (lf 12550774955) (lf 12550774955)) (node (lf 1974481) (lf 6789068428839538032652) (lf 1974481) (lf 1974481)) (lf 8389566549)) (node (node (lf 11879587985) (lf 1026938369496236037) (lf 11879587985) (lf 11879587985)) (node (lf 132503030849705) (lf 9371909873022863589454) (lf 132503030849705) (lf 132503030849705)) (node (lf 1777865) (lf 118756785979406) (lf 1777865) (lf 1777865)) (lf 3416479)) (node (node (lf 32437673631771) (lf 1080977167783411740) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341807) (lf 1022405085873045518) (lf 4228341807) (lf 4228341807)) (node (lf 9076870068535266394310) (lf 87971265249306) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3408193)) (node (node (lf 10805829785) (lf 783720899202629676) (lf 10805829785) (lf 10805829785)) (node (lf 7047159881) (lf 138001327095844) (lf 7047159881) (lf 7047159881)) (node (lf 8523751535) (lf 107764890763326) (lf 8523751535) (lf 8523751535)) (lf 3252619))))) (node (node (node (node (node (lf 286725) (lf 3391869) (lf 286725) (lf 286725)) (node (lf 11208532131) (lf 117659287601196) (lf 11208532131) (lf 11208532131)) (node (lf 14027399365) (lf 16845668388) (lf 14027399365) (lf 14027399365)) (node (lf 7449927727) (lf 127556100358206) (lf 7449927727) (lf 7449927727))) (node (node (lf 1646745) (lf 11678031918) (lf 1646745) (lf 1646745)) (node (lf 12550758539) (lf 117661569302606) (lf 12550758539) (lf 12550758539)) (node (lf 1728595) (lf 8117234002149041668108) (lf 1728595) (lf 1728595)) (lf 2072821)) (node (node (lf 1543675923) (lf 125351037190149) (lf 1543675923) (lf 1543675923)) (node (lf 1080961229026328744) (lf 9298185947122674466894) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 104576584816600607743361050) (lf 82473304375316) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3211529)) (node (node (lf 50031738707979) (lf 1080980466318344220) (lf 50031738707979) (lf 50031738707979)) (node (lf 8523341855) (lf 1022431474152505358) (lf 8523341855) (lf 8523341855)) (node (lf 57731273498665) (lf 855787293628678170) (lf 57731273498665) (lf 57731273498665)) (lf 3260741))) (node (node (node (lf 1597575) (lf 94560953008133) (lf 1597575) (lf 1597575)) (node (lf 8412526037914533249156) (lf 9371972904725949218860) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14832771269) (lf 11811971120) (lf 14832771269) (lf 14832771269)) (lf 62129722695761)) (node (node (lf 7453250302387237781643) (lf 14227767301) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130303739076749) (lf 139652339056726) (lf 130303739076749) (lf 130303739076749)) (node (lf 117112149942421) (lf 7674566187574735667212) (lf 117112149942421) (lf 117112149942421)) (lf 2023639)) (node (node (lf 83417800140907063963435012) (lf 1144046255204073477) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103915996995749) (lf 1026938369496268886) (lf 103915996995749) (lf 103915996995749)) (node (lf 1695903) (lf 7969714097152671875092) (lf 1695903) (lf 1695903)) (lf 3195157)) (node (node (lf 51129505521685) (lf 9297942726354516951070) (lf 51129505521685) (lf 51129505521685)) (node (lf 3825606689) (lf 1022438071625023508) (lf 3825606689) (lf 3825606689)) (node (lf 8855486620552901755048) (lf 104464342564896) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3408215))) (node (node (node (lf 122887) (lf 9060433948) (lf 122887) (lf 122887)) (node (lf 3288670247) (lf 9298086850338686091310) (lf 3288670247) (lf 3288670247)) (node (lf 12322920481182758551566) (lf 15235268670) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 958547)) (node (node (lf 96217938927759) (lf 16912449541) (lf 96217938927759) (lf 96217938927759)) (node (lf 91277957943849737030778894) (lf 7896134307331279798330) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 119311441748119) (lf 81373390077966) (lf 119311441748119) (lf 119311441748119)) (lf 2056315)) (node (node (lf 711652314142883974) (lf 11543085084) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12416622745) (lf 1135039055815114842) (lf 12416622745) (lf 12416622745)) (node (lf 843875) (lf 114359142055956) (lf 843875) (lf 843875)) (lf 3211553)) (node (node (lf 10551816850933027127310) (lf 7822257243650597011486) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 11953940565910847266820) (lf 1022407285701640218) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 2056431) (lf 108862791794726) (lf 2056431) (lf 2056431)) (lf 3318163))) (node (node (node (lf 598033) (lf 1026907583170199557) (lf 598033) (lf 598033)) (node (lf 12416589993) (lf 8412670159695316156468) (lf 12416589993) (lf 12416589993)) (node (lf 1513254010252492816) (lf 15235481688) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 2023635)) (node (node (lf 5435957261) (lf 1144027563506122757) (lf 5435957261) (lf 5435957261)) (node (lf 8781505959783715618958) (lf 9298185936127558189114) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12691760790363645214744) (lf 91268994875406) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 1139548161054572732)) (node (node (lf 10268893333) (lf 16107044892) (lf 10268893333) (lf 10268893333)) (node (lf 9224218816401005428890) (lf 1022418279878557708) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9003056068993060733092) (lf 114359276273686) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3457327)) (node (node (lf 12819095707) (lf 1035914782559649822) (lf 12819095707) (lf 12819095707)) (node (lf 8486466157489704943750) (lf 1022421579755667488) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175177957) (lf 990896384243367998) (lf 16175177957) (lf 16175177957)) (lf 3285391)))) (node (node (node (node (lf 548871) (lf 3506557) (lf 548871) (lf 548871)) (node (lf 1351717) (lf 131952938975276) (lf 1351717) (lf 1351717)) (node (lf 15638077641) (lf 1022425978204897318) (lf 15638077641) (lf 15638077641)) (node (lf 16175194343) (lf 120959433146436) (lf 16175194343) (lf 16175194343))) (node (node (lf 1006739467) (lf 963865986829303854) (lf 1006739467) (lf 1006739467)) (node (lf 11068532859376786292772) (lf 138552290541646) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14430150867) (lf 6789095450437302304780) (lf 14430150867) (lf 14430150867)) (lf 16980549861)) (node (node (lf 10403094675) (lf 139646903238746) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 9298239990318203011150) (lf 1466419) (lf 1466419)) (node (lf 51133398294557) (lf 846761402273316884) (lf 51133398294557) (lf 51133398294557)) (lf 3326217)) (node (node (lf 86871821664394) (lf 1135024762163740700) (lf 86871821664394) (lf 86871821664394)) (node (lf 105015911243935) (lf 15234875406) (lf 105015911243935) (lf 105015911243935)) (node (lf 13282160193960214593576) (lf 108861986488346) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3342663))) (node (node (node (lf 1335443) (lf 1089564) (lf 1335443) (lf 1335443)) (node (lf 56628003282983) (lf 810743596478529582) (lf 56628003282983) (lf 56628003282983)) (node (lf 14832672909) (lf 1022425979412856888) (lf 14832672909) (lf 14832672909)) (lf 132507192074417)) (node (node (lf 9887652990688889487364) (lf 737285) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8707709976289488486540) (lf 16912449626) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 9003002018649834406084) (lf 101164465455116) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16577798329)) (node (node (lf 117110136283283) (lf 1144052852743716988) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702591025301) (lf 1144031961552732246) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810649) (lf 7010555462912068419604) (lf 1810649) (lf 1810649)) (lf 3162391)) (node (node (lf 10478164982626875817996) (lf 8855247890182446678046) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 175925618933792) (lf 1022405086409916438) (lf 175925618933792) (lf 175925618933792)) (node (lf 909411) (lf 120957017227296) (lf 909411) (lf 909411)) (lf 3178841))) (node (node (node (lf 1171591) (lf 126452763508764) (lf 1171591) (lf 1171591)) (node (lf 3825541157) (lf 1026916379263713326) (lf 3825541157) (lf 3825541157)) (node (lf 14027448519) (lf 1022431477910601798) (lf 14027448519) (lf 14027448519)) (lf 974899)) (node (node (lf 6420178585566483398790) (lf 17046741118) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015240155303) (lf 9371873833230728282170) (lf 105015240155303) (lf 105015240155303)) (node (lf 119311441649815) (lf 7305586271203111387150) (lf 119311441649815) (lf 119311441649815)) (lf 1007675)) (node (node (lf 963857191810515078) (lf 1026916379263352860) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11585104751532957843482) (lf 9372026978707803340900) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1859747) (lf 846761402407534614) (lf 1859747) (lf 1859747)) (lf 3195173)) (node (node (lf 10805829787) (lf 7822347315643144585246) (lf 10805829787) (lf 10805829787)) (node (lf 15369674949) (lf 1022421579353014298) (lf 15369674949) (lf 15369674949)) (node (lf 1859755) (lf 104465416306736) (lf 1859755) (lf 1859755)) (lf 3457381))) (node (node (node (lf 1187975) (lf 1035914784774340638) (lf 1187975) (lf 1187975)) (node (lf 3154485291) (lf 1080962874132348980) (lf 3154485291) (lf 3154485291)) (node (lf 1712335) (lf 16846127196) (lf 1712335) (lf 1712335)) (lf 2056371)) (node (node (lf 9731956877) (lf 963886874261880837) (lf 9731956877) (lf 9731956877)) (node (lf 62125695688749) (lf 7896161339924160348238) (lf 62125695688749) (lf 62125695688749)) (node (lf 14564384981) (lf 855787292823371790) (lf 14564384981) (lf 14564384981)) (lf 1720444884832141374)) (node (node (lf 10805780629) (lf 963872580610506780) (lf 10805780629) (lf 10805780629)) (node (lf 139100906021037) (lf 1022435872064864268) (lf 139100906021037) (lf 139100906021037)) (node (lf 108203214782563847118798886) (lf 6789122479731647971354) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359035)) (node (node (lf 7010483411371519295630) (lf 8486529181489698734110) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 5973286983) (lf 1022438072430329888) (lf 5973286983) (lf 5973286983)) (node (lf 1941733) (lf 13154877508) (lf 1941733) (lf 1941733)) (lf 3457393)))) (node (node (node (node (lf 286739) (lf 3408255) (lf 286739) (lf 286739)) (node (lf 88253503491431971867082756) (lf 9298086849239174463532) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1695947) (lf 15235072038) (lf 1695947) (lf 1695947)) (node (lf 17114718439) (lf 127556637229126) (lf 17114718439) (lf 17114718439))) (node (node (lf 10403029131) (lf 1135002772535476270) (lf 10403029131) (lf 10403029131)) (node (lf 97318390292621) (lf 125358553464916) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134419) (lf 8117261023746805940236) (lf 14430134419) (lf 14430134419)) (lf 16443547829)) (node (node (lf 12013723795) (lf 1135032459349426276) (lf 12013723795) (lf 12013723795)) (node (lf 12148170899) (lf 8855401042256591503444) (lf 12148170899) (lf 12148170899)) (node (lf 1810645) (lf 84672327663636) (lf 1810645) (lf 1810645)) (lf 3260685)) (node (node (lf 837756402512576650) (lf 1135033558256893980) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015844126878) (lf 1022405086275698708) (lf 105015844126878) (lf 105015844126878)) (node (lf 132506789404873) (lf 127553684439066) (lf 132506789404873) (lf 132506789404873)) (lf 3178833))) (node (node (node (lf 106501) (lf 102263507337244) (lf 106501) (lf 106501)) (node (lf 127005338427555) (lf 11677679662) (lf 127005338427555) (lf 127005338427555)) (node (lf 990906280788394124) (lf 124807321976894) (lf 990906280788394124) (lf 990906280788394124)) (lf 132506789224625)) (node (node (lf 774698310208405636) (lf 15301910628) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941189349415) (lf 138553766936676) (lf 26941189349415) (lf 26941189349415)) (node (lf 9003002017000365523092) (lf 104463000387596) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16443449529)) (node (node (lf 7822230218758660702340) (lf 837756396002066460) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857885867424759956) (lf 9371981935014948159574) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1777825) (lf 855787293226024980) (lf 1777825) (lf 1777825)) (lf 3293463)) (node (node (lf 34636831121435) (lf 116558836432926) (lf 34636831121435) (lf 34636831121435)) (node (lf 14161584323) (lf 1022425977131155478) (lf 14161584323) (lf 14161584323)) (node (lf 614443) (lf 104464611000356) (lf 614443) (lf 614443)) (lf 3342681))) (node (node (node (lf 139271) (lf 139646432673797) (lf 139271) (lf 139271)) (node (lf 7046897705) (lf 9298239972726016966702) (lf 7046897705) (lf 7046897705)) (node (lf 13893198023) (lf 15235334214) (lf 13893198023) (lf 13893198023)) (lf 111830139851395718072385586)) (node (node (lf 7600842271574514024582) (lf 1035930177937129530) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 131404458762415) (lf 963872580879171642) (lf 131404458762415) (lf 131404458762415)) (node (lf 118211661586583) (lf 8117261024846317568014) (lf 118211661586583) (lf 118211661586583)) (lf 2072701)) (node (node (lf 3825410071) (lf 954862082686615580) (lf 3825410071) (lf 3825410071)) (node (lf 105016045559963) (lf 1022395190134030348) (lf 105016045559963) (lf 105016045559963)) (node (lf 107598678076773038304280612) (lf 7010483406417541988374) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3309863)) (node (node (lf 105014166282383) (lf 8855364983772758523934) (lf 105014166282383) (lf 105014166282383)) (node (lf 98530627489893313900199942) (lf 1044959918455324698) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9224444023323630321834) (lf 118759067680816) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3424615))) (node (node (node (lf 1187973) (lf 11543814188) (lf 1187973) (lf 1187973)) (node (lf 3959808043) (lf 113262180548666) (lf 3959808043) (lf 3959808043)) (node (lf 14027448465) (lf 7674485122781442850828) (lf 14027448465) (lf 14027448465)) (lf 9224480056518695862450)) (node (node (lf 10805715085) (lf 1080980466318344197) (lf 10805715085) (lf 10805715085)) (node (lf 7583703081) (lf 963883575995449422) (lf 7583703081) (lf 7583703081)) (node (lf 14564368585) (lf 107761669537806) (lf 14564368585) (lf 14564368585)) (lf 17114718399)) (node (node (lf 14563942553) (lf 113255738097692) (lf 14563942553) (lf 14563942553)) (node (lf 138551150198956) (lf 16845471756) (lf 138551150198956) (lf 138551150198956)) (node (lf 128108608413863) (lf 7674566195271317061658) (lf 128108608413863) (lf 128108608413863)) (lf 3522875)) (node (node (lf 2214846481) (lf 9372026940224896368670) (lf 2214846481) (lf 2214846481)) (node (lf 7047028805) (lf 1022408385884373028) (lf 7047028805) (lf 7047028805)) (node (lf 1941677) (lf 14497054808) (lf 1941677) (lf 1941677)) (lf 3424627)))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 1204357) (lf 1204357)) (node (lf 125906229436579) (lf 9298122878036193493036) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027415693) (lf 1022425978875985968) (lf 14027415693) (lf 14027415693)) (node (lf 17114718383) (lf 127558113624156) (lf 17114718383) (lf 17114718383))) (node (node (lf 11476787339) (lf 1026919677798285319) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577765) (lf 14362034262) (lf 130304007577765) (lf 130304007577765)) (node (lf 51133264076821) (lf 6789122472035066576908) (lf 51133264076821) (lf 51133264076821)) (lf 8523800663)) (node (node (lf 7748434236364146507923) (lf 1135033558861054054) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482805) (lf 1080980466318393428) (lf 1482805) (lf 1482805)) (node (lf 1761487) (lf 846764700808249364) (lf 1761487) (lf 1761487)) (lf 3244303)) (node (node (lf 15944730714125) (lf 8855211861385427648542) (lf 15944730714125) (lf 15944730714125)) (node (lf 139650795946142) (lf 1022421578950361108) (lf 139650795946142) (lf 139650795946142)) (node (lf 15638241481) (lf 101165807632416) (lf 15638241481) (lf 15638241481)) (lf 3293521))) (node (node (node (lf 1155205) (lf 116553869918215) (lf 1155205) (lf 1155205)) (node (lf 1035923583082487942) (lf 139649654702126) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1062970472298741900) (lf 124809335242844) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 1085498367650955440)) (node (node (lf 43433863667727) (lf 16107044869) (lf 43433863667727) (lf 43433863667727)) (node (lf 25841409253391) (lf 138554572243056) (lf 25841409253391) (lf 25841409253391)) (node (lf 12618104419557713788998) (lf 120955675049996) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 135256306548920)) (node (node (lf 47830836387863) (lf 86867458637852) (lf 47830836387863) (lf 47830836387863)) (node (lf 1515577) (lf 1035953265466703962) (lf 1515577) (lf 1515577)) (node (lf 14832771233) (lf 12617678868) (lf 14832771233) (lf 14832771233)) (lf 3522845)) (node (node (lf 17044242358287) (lf 126454441230366) (lf 17044242358287) (lf 17044242358287)) (node (lf 1613893) (lf 1044959918186889238) (lf 1613893) (lf 1613893)) (node (lf 2056429) (lf 855787294433984550) (lf 2056429) (lf 2056429)) (lf 3473755))) (node (node (node (lf 335877) (lf 10604290078) (lf 335877) (lf 335877)) (node (lf 15637749927) (lf 139650057355316) (lf 15637749927) (lf 15637749927)) (node (lf 8781587041621250719886) (lf 15235416144) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 2007251)) (node (node (lf 3288473615) (lf 1026933973664432206) (lf 3288473615) (lf 3288473615)) (node (lf 7010555477762724118670) (lf 1026922976333479994) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 135804116066455) (lf 7674566188674247294990) (lf 135804116066455) (lf 135804116066455)) (lf 1711436586065690716)) (node (node (lf 5972893717) (lf 14362001436) (lf 5972893717) (lf 5972893717)) (node (lf 105015911211163) (lf 1022405085738827788) (lf 105015911211163) (lf 105015911211163)) (node (lf 128108474179749) (lf 101165136543766) (lf 128108474179749) (lf 128108474179749)) (lf 3440941)) (node (node (lf 105014032031895) (lf 9371900839435329765406) (lf 105014032031895) (lf 105014032031895)) (node (lf 7896134315035445444742) (lf 1022408385615937568) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584194605) (lf 12617973816) (lf 7584194605) (lf 7584194605)) (lf 3260777))) (node (node (node (lf 1253521) (lf 1080958477495304236) (lf 1253521) (lf 1253521)) (node (lf 11745452195) (lf 131953878499386) (lf 11745452195) (lf 11745452195)) (node (lf 1712273) (lf 846758103201513484) (lf 1712273) (lf 1712273)) (lf 8389566517)) (node (node (lf 14027071633) (lf 1026938371845161046) (lf 14027071633) (lf 14027071633)) (node (lf 132503030849681) (lf 1026933971449757774) (lf 132503030849681) (lf 132503030849681)) (node (lf 1777817) (lf 120955809267726) (lf 1777817) (lf 1777817)) (lf 3514795)) (node (node (lf 50029859676187) (lf 1135020364117164060) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341791) (lf 1022407284896333838) (lf 4228341791) (lf 4228341791)) (node (lf 9076870068535266394278) (lf 90170288537626) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3522881)) (node (node (lf 10805829777) (lf 9297942734051098345516) (lf 10805829777) (lf 10805829777)) (node (lf 13490512069) (lf 1022425978070679588) (lf 13490512069) (lf 13490512069)) (node (lf 7584211023) (lf 108864402407486) (lf 7584211023) (lf 7584211023)) (lf 3449251))))) (node (node (node (node (node (lf 548869) (lf 3416479) (lf 548869) (lf 548869)) (node (lf 12013838499) (lf 11543461932) (lf 12013838499) (lf 12013838499)) (node (lf 14564270277) (lf 1022413883576811558) (lf 14564270277) (lf 14564270277)) (node (lf 8523735119) (lf 7674737355146901635140) (lf 8523735119) (lf 8523735119))) (node (node (lf 1646761) (lf 11678048302) (lf 1646761) (lf 1646761)) (node (lf 1417261) (lf 13825163342) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 81373255860236) (lf 5839167571) (lf 5839167571)) (lf 2007269)) (node (node (lf 1812111379) (lf 131950321729626) (lf 1812111379) (lf 1812111379)) (node (lf 1080961229026328720) (lf 9371972923417646891086) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12765696388194831515674) (lf 5903651739295679725588) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3227913)) (node (node (lf 102815008776339) (lf 117653784674332) (lf 102815008776339) (lf 102815008776339)) (node (lf 69823216705583) (lf 1022435872199081998) (lf 69823216705583) (lf 69823216705583)) (node (lf 62129454243881) (lf 990895282450038810) (lf 62129454243881) (lf 62129454243881)) (lf 3342661))) (node (node (node (lf 1204363) (lf 95666437472284) (lf 1204363) (lf 1204363)) (node (lf 8412526040113556504708) (lf 9298194935630231552044) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027366541) (lf 15235153968) (lf 14027366541) (lf 14027366541)) (lf 62129454063665)) (node (node (lf 24740957921293) (lf 14228168788) (lf 24740957921293) (lf 24740957921293)) (node (lf 6936768500368374268044) (lf 15301640282) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121510599237781) (lf 7969714092754625363980) (lf 121510599237781) (lf 121510599237781)) (lf 17114783975)) (node (node (lf 83418980732527781374738436) (lf 1144046255673950320) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103916265447589) (lf 1035945568885227606) (lf 103916265447589) (lf 103916265447589)) (node (lf 2089119) (lf 87970862596116) (lf 2089119) (lf 2089119)) (lf 3227925)) (node (node (lf 51129505521677) (lf 98966650126366) (lf 51129505521677) (lf 51129505521677)) (node (lf 175926021652528) (lf 15234924564) (lf 175926021652528) (lf 175926021652528)) (node (lf 909421) (lf 107762877497376) (lf 909421) (lf 909421)) (lf 3424599))) (node (node (node (lf 188423) (lf 125351036682245) (lf 188423) (lf 188423)) (node (lf 3825541159) (lf 954858784554647598) (lf 3825541159) (lf 3825541159)) (node (lf 12322920481182758518798) (lf 16845881406) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 958515)) (node (node (lf 113811198713999) (lf 16912523388) (lf 113811198713999) (lf 113811198713999)) (node (lf 97318524510375) (lf 927843783860142138) (lf 97318524510375) (lf 97318524510375)) (node (lf 14564384967) (lf 5682272792713718054926) (lf 14564384967) (lf 14564384967)) (lf 1024123)) (node (node (lf 7895918115861830975622) (lf 954857684640038940) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101716906541208) (lf 1144046255204073562) (lf 101716906541208) (lf 101716906541208)) (node (lf 1876195) (lf 120956211920916) (lf 1876195) (lf 1876195)) (lf 3244321)) (node (node (lf 88521357615255) (lf 7896044219945569435678) (lf 88521357615255) (lf 88521357615255)) (node (lf 14295802051) (lf 1022413882771505178) (lf 14295802051) (lf 14295802051)) (node (lf 1958091) (lf 120957419880486) (lf 1958091) (lf 1958091)) (lf 3514795))) (node (node (node (lf 598057) (lf 1026907585385365534) (lf 598057) (lf 598057)) (node (lf 15637815465) (lf 963869282344288308) (lf 15637815465) (lf 15637815465)) (node (lf 12396716465226540187664) (lf 16846094424) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 2023603)) (node (node (lf 3288604689) (lf 1144027563976278094) (lf 3288604689) (lf 3288604689)) (node (lf 8781505959233624260750) (lf 9371972912422530613306) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12691760790363645214744) (lf 7305703364793423233038) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 9335178535360133824700)) (node (node (lf 10805780631) (lf 16912449564) (lf 10805780631) (lf 10805780631)) (node (lf 9224227823600260169882) (lf 124807187365900) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9003074083391570215076) (lf 120956346138646) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3211577)) (node (node (lf 10671546511) (lf 1080950779504443422) (lf 10671546511) (lf 10671546511)) (node (lf 1646665) (lf 1022425977802244128) (lf 1646665) (lf 1646665)) (node (lf 1974509) (lf 12752224318) (lf 1974509) (lf 1974509)) (lf 3375473)))) (node (node (node (node (lf 155659) (lf 3539325) (lf 155659) (lf 155659)) (node (lf 55528357437477) (lf 138550008840236) (lf 55528357437477) (lf 55528357437477)) (node (lf 15638143177) (lf 1022431475763118118) (lf 15638143177) (lf 15638143177)) (node (lf 17114734831) (lf 8560226107782356140102) (lf 17114734831) (lf 17114734831))) (node (node (lf 1812045835) (lf 95666572050478) (lf 1812045835) (lf 1812045835)) (node (lf 11068532859376786292748) (lf 139651802185806) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14295916739) (lf 846761401736445964) (lf 14295916739) (lf 14295916739)) (lf 16980549845)) (node (node (lf 12013707411) (lf 1035953267681312868) (lf 12013707411) (lf 12013707411)) (node (lf 3959857203) (lf 9372026966613175435342) (lf 3959857203) (lf 3959857203)) (node (lf 68725718605853) (lf 7674539170375017906196) (lf 68725718605853) (lf 68725718605853)) (lf 3178765)) (node (node (lf 102265185853586) (lf 126450683035676) (lf 102265185853586) (lf 102265185853586)) (node (lf 140200551866543) (lf 16845488142) (lf 140200551866543) (lf 140200551866543)) (node (lf 132506789404901) (lf 114359544709146) (lf 132506789404901) (lf 132506789404901)) (lf 3440975))) (node (node (node (lf 1597587) (lf 229383) (lf 1597587) (lf 1597587)) (node (lf 10846892702916925472774) (lf 102266258800686) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 15906414733) (lf 1022438074040942648) (lf 15906414733) (lf 15906414733)) (lf 132507191877809)) (node (node (lf 9887652997286160605188) (lf 1089626) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 8707709974640019669132) (lf 17046683738) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8117540287063797563540) (lf 855787292689154060) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16577667257)) (node (node (lf 117110136316053) (lf 1144052852877934716) (lf 117110136316053) (lf 117110136316053)) (node (lf 103915996881045) (lf 9298185951520720978006) (lf 103915996881045) (lf 103915996881045)) (node (lf 1810641) (lf 7231916391796985692180) (lf 1810641) (lf 1810641)) (lf 3211543)) (node (node (lf 1302559) (lf 9371756724247253647390) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 1022407285433204758) (lf 1597507) (lf 1597507)) (node (lf 909387) (lf 846773497975144484) (lf 909387) (lf 909387)) (lf 3211609))) (node (node (node (lf 1237127) (lf 126452897726492) (lf 1237127) (lf 1237127)) (node (lf 7046766629) (lf 1080959575597465646) (lf 7046766629) (lf 7046766629)) (node (lf 114912858267791) (lf 1022435875957178438) (lf 114912858267791) (lf 114912858267791)) (lf 811091)) (node (node (lf 7600770206283894702214) (lf 17046683655) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 97318524477583) (lf 954865381624414266) (lf 97318524477583) (lf 97318524477583)) (node (lf 135804250415255) (lf 82472901722126) (lf 135804250415255) (lf 135804250415255)) (lf 2072827)) (node (node (lf 1253401) (lf 1035923578652311580) (lf 1253401) (lf 1253401)) (node (lf 11585104749883086422042) (lf 9372026979807314968678) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1876069) (lf 7010456384819777716246) (lf 1876069) (lf 1876069)) (lf 3211559)) (node (node (lf 88521357582479) (lf 7896134291938117009438) (lf 88521357582479) (lf 88521357582479)) (node (lf 8412670170696942895236) (lf 1022425977399590938) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2056395) (lf 107763951239216) (lf 2056395) (lf 2056395)) (lf 3506533))) (node (node (node (lf 1253511) (lf 1134993976576671774) (lf 1253511) (lf 1253511)) (node (lf 3020251171) (lf 1135006070466101300) (lf 3020251171) (lf 3020251171)) (node (lf 16174948559) (lf 15571116136) (lf 16174948559) (lf 16174948559)) (lf 1859795)) (node (node (lf 10805715087) (lf 1026937272199315540) (lf 10805715087) (lf 10805715087)) (node (lf 3288719401) (lf 954876376740692046) (lf 3288719401) (lf 3288719401)) (node (lf 14564384981) (lf 990895281644732430) (lf 14564384981) (lf 14564384981)) (lf 1720444884832075838)) (node (node (lf 12416393365) (lf 1144016568389681180) (lf 12416393365) (lf 12416393365)) (node (lf 139100905971885) (lf 1022438071088152588) (lf 139100905971885) (lf 139100905971885)) (node (lf 108203214782563297027211302) (lf 846764701210902554) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3391803)) (node (node (lf 1318945) (lf 8855464062964560855070) (lf 1318945) (lf 1318945)) (node (lf 7047028807) (lf 1044959918857977888) (lf 7047028807) (lf 7047028807)) (node (lf 15906676909) (lf 13289095238) (lf 15906676909) (lf 15906676909)) (lf 3482023)))) (node (node (node (node (lf 548883) (lf 3441023) (lf 548883) (lf 548883)) (node (lf 88255274414891845003001860) (lf 9371873825534146887724) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663171) (lf 16845684774) (lf 1663171) (lf 1663171)) (node (lf 16040911055) (lf 120960238452816) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476770955) (lf 1144009971790233646) (lf 11476770955) (lf 11476770955)) (node (lf 103915460059277) (lf 131955623329876) (lf 103915460059277) (lf 103915460059277)) (node (lf 963886882651390098) (lf 84671790792716) (lf 963886882651390098) (lf 963886882651390098)) (lf 16443416757)) (node (node (lf 14161207443) (lf 1144039658134208517) (lf 14161207443) (lf 14161207443)) (node (lf 12550824099) (lf 9298122900026426048596) (lf 12550824099) (lf 12550824099)) (node (lf 16980353237) (lf 6125039689778361270292) (lf 16980353237) (lf 16980353237)) (lf 3326221)) (node (node (lf 18143888236565) (lf 1144052852273938460) (lf 18143888236565) (lf 18143888236565)) (node (lf 139650796044462) (lf 1022408384810631188) (lf 139650796044462) (lf 139650796044462)) (node (lf 15638257865) (lf 6125057710773940551712) (lf 15638257865) (lf 15638257865)) (lf 3211601))) (node (node (node (lf 172037) (lf 113254932381701) (lf 172037) (lf 172037)) (node (lf 783718705347707014) (lf 125356003328046) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1062963874826322060) (lf 124807858847814) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 1085498367919587536)) (node (node (lf 1171471) (lf 15435874309) (lf 1171471) (lf 1171471)) (node (lf 34637904994343) (lf 139653278580836) (lf 34637904994343) (lf 34637904994343)) (node (lf 9003002018649834291348) (lf 8117450174931155845132) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 15638143161)) (node (node (lf 954862087049461892) (lf 927828389891653660) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9002839869819446395028) (lf 9298239994716249522262) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1712289) (lf 882808890990297108) (lf 1712289) (lf 1712289)) (lf 3326231)) (node (node (lf 18144022421519) (lf 117658348077086) (lf 18144022421519) (lf 18144022421519)) (node (lf 13624729795) (lf 1022431474689376278) (lf 13624729795) (lf 13624729795)) (node (lf 109412288176133264657432618) (lf 108862657576996) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3359067))) (node (node (node (lf 204807) (lf 139646903238684) (lf 204807) (lf 204807)) (node (lf 11342766245) (lf 12080332852) (lf 11342766245) (lf 11342766245)) (node (lf 13893197967) (lf 16845946950) (lf 13893197967) (lf 13893197967)) (lf 2023669)) (node (node (lf 1187857) (lf 1135009369739460666) (lf 1187857) (lf 1187857)) (node (lf 131403519221903) (lf 8855401027962940342330) (lf 131403519221903) (lf 131403519221903)) (node (lf 16577650887) (lf 84671925010446) (lf 16577650887) (lf 16577650887)) (lf 14020088513050675347548)) (node (node (lf 5972893719) (lf 12482723868) (lf 5972893719) (lf 5972893719)) (node (lf 103916399648923) (lf 1022398488668962828) (lf 103916399648923) (lf 103916399648923)) (node (lf 107598678076771388835266596) (lf 7969714098252183502870) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3326247)) (node (node (lf 10805829775) (lf 9371873817837565493278) (lf 10805829775) (lf 10805829775)) (node (lf 98531217821735768226848774) (lf 15234973722) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941613) (lf 120958090969136) (lf 1941613) (lf 1941613)) (lf 3457383))) (node (node (node (lf 1253509) (lf 927836090164428844) (lf 1253509) (lf 1253509)) (node (lf 3959775243) (lf 12482986042) (lf 3959775243) (lf 3959775243)) (node (lf 1712329) (lf 78074720927756) (lf 1712329) (lf 1712329)) (lf 2007157)) (node (node (lf 11879456909) (lf 1080980467727859796) (lf 11879456909) (lf 11879456909)) (node (lf 97318524526737) (lf 8486466157483194499150) (lf 97318524526737) (lf 97318524526737)) (node (lf 1777877) (lf 108861181181966) (lf 1777877) (lf 1777877)) (lf 1148555360443678910)) (node (node (lf 14564139161) (lf 1026933971449659420) (lf 14564139161) (lf 14564139161)) (node (lf 138551150149804) (lf 1022399588314824718) (lf 138551150149804) (lf 138551150149804)) (node (lf 131407143297191) (lf 7969714100451206758426) (lf 131407143297191) (lf 131407143297191)) (lf 3350935)) (node (node (lf 2214830105) (lf 9372080983420424912926) (lf 2214830105) (lf 2214830105)) (node (lf 5973352521) (lf 1022413883442593828) (lf 5973352521) (lf 5973352521)) (node (lf 1957999) (lf 14765490268) (lf 1957999) (lf 1957999)) (lf 3473779)))) (node (node (node (node (lf 1335429) (lf 9059926021) (lf 1335429) (lf 1335429)) (node (lf 125906229502117) (lf 9371909854331165917228) (lf 125906229502117) (lf 125906229502117)) (node (lf 14832722117) (lf 1022431476434206768) (lf 14832722117) (lf 14832722117)) (lf 16040714415)) (node (node (lf 13624270987) (lf 12483338298) (lf 13624270987) (lf 13624270987)) (node (lf 103915728511117) (lf 125358687682646) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933972254741) (lf 846764700271378444) (lf 48933972254741) (lf 48933972254741)) (lf 7986798679)) (node (node (lf 1220629) (lf 1135033558995271782) (lf 1220629) (lf 1220629)) (node (lf 31339638464533) (lf 1135023662652145748) (lf 31339638464533) (lf 31339638464533)) (node (lf 2089175) (lf 7010483405318030360596) (lf 2089175) (lf 2089175)) (lf 3260687)) (node (node (lf 51129237069845) (lf 9371720695450234617886) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228325425) (lf 1022424877485293588) (lf 4228325425) (lf 4228325425)) (node (lf 15638241449) (lf 855787294031331360) (lf 15638241449) (lf 15638241449)) (lf 3342673))) (node (node (node (lf 1220741) (lf 116557292929052) (lf 1220741) (lf 1220741)) (node (lf 1035923583015338118) (lf 7600896323561772761134) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695823) (lf 1859772) (lf 1695823) (lf 1695823)) (lf 1085497268139327664)) (node (node (lf 81604190059559036492267526) (lf 16107217008) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 34637770711055) (lf 139654083887216) (lf 34637770711055) (lf 34637770711055)) (node (lf 12618104419557713788950) (lf 127552744914956) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 1108019664322756792)) (node (node (lf 10256524826167014998022) (lf 1026907583170199580) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3825639465) (lf 1080989262411497562) (lf 3825639465) (lf 3825639465)) (node (lf 14564335777) (lf 104463537258516) (lf 14564335777) (lf 14564335777)) (lf 3490079)) (node (node (lf 34636696870935) (lf 131951999451166) (lf 34636696870935) (lf 34636696870935)) (node (lf 11953868501719538221060) (lf 15234940950) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1941707) (lf 990895283255345190) (lf 1941707) (lf 1941707)) (lf 3490139))) (node (node (node (lf 598021) (lf 10604306462) (lf 598021) (lf 598021)) (node (lf 11879653541) (lf 927840485325258804) (lf 11879653541) (lf 11879653541)) (node (lf 1712209) (lf 16846028880) (lf 1712209) (lf 1712209)) (lf 2007219)) (node (node (lf 5435957263) (lf 1026933973798649934) (lf 5435957263) (lf 5435957263)) (node (lf 8781505959783715651750) (lf 1080966172667232314) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9076770979996205891734) (lf 87970459942926) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 14020088513050675347548)) (node (node (lf 3825475609) (lf 737308) (lf 3825475609) (lf 3825475609)) (node (lf 9224227824150620029098) (lf 1022407284762116108) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9003074085041039229124) (lf 855787293360242710) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3457325)) (node (node (lf 10671579287) (lf 963857187716382750) (lf 10671579287) (lf 10671579287)) (node (lf 8486430125394151096454) (lf 1022413883174158368) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8389501029) (lf 104465953177656) (lf 8389501029) (lf 8389501029)) (lf 3309929))) (node (node (node (lf 1384593) (lf 1135001673023848492) (lf 1384593) (lf 1384593)) (node (lf 12550791339) (lf 138550948364346) (lf 12550791339) (lf 12550791339)) (node (lf 16174948497) (lf 7010429357724455305228) (lf 16174948497) (lf 16174948497)) (lf 7852564565)) (node (node (lf 14027202705) (lf 1135024762902249558) (lf 14027202705) (lf 14027202705)) (node (lf 132503030833321) (lf 1035941170838716494) (lf 132503030833321) (lf 132503030833321)) (node (lf 12765696388745191374922) (lf 127552879132686) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3547567)) (node (node (lf 50031738724379) (lf 963886874261880860) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341883) (lf 1022408384407977998) (lf 8523341883) (lf 8523341883)) (node (lf 9076870067985174806694) (lf 91269800181786) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3547567)) (node (node (lf 88521290481808) (lf 9371729710346070769708) (lf 88521290481808) (lf 88521290481808)) (node (lf 14027399367) (lf 1022431475628900388) (lf 14027399367) (lf 14027399367)) (node (lf 7584210991) (lf 114361960628286) (lf 7584210991) (lf 7584210991)) (lf 3187075))))) (node (node (node (node (node (lf 90119) (lf 3441021) (lf 90119) (lf 90119)) (node (lf 11476983971) (lf 125355869110316) (lf 11476983971) (lf 11476983971)) (node (lf 15638012101) (lf 1022418281623388198) (lf 15638012101) (lf 15638012101)) (node (lf 8523735087) (lf 8560181070686570725444) (lf 8523735087) (lf 8523735087))) (node (node (lf 7379454317793767374980) (lf 837765197128482862) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 26941055082509) (lf 125358150811726) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 82472767504396) (lf 6107603027) (lf 6107603027)) (lf 2007253)) (node (node (lf 1812127763) (lf 131950455947354) (lf 1812127763) (lf 1812127763)) (node (lf 1080961229026295952) (lf 9298194954321929224270) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1810525) (lf 6125012668180596998164) (lf 1810525) (lf 1810525)) (lf 3260681)) (node (node (lf 102815008776331) (lf 1026938369496236060) (lf 102815008776331) (lf 102815008776331)) (node (lf 69823216705567) (lf 1022438071222370318) (lf 69823216705567) (lf 69823216705567)) (node (lf 62129454227497) (lf 12617728026) (lf 62129454227497) (lf 62129454227497)) (lf 3227975))) (node (node (node (lf 1335435) (lf 95666571690012) (lf 1335435) (lf 1335435)) (node (lf 8412526040113757855876) (lf 9298239971626505338924) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14832771213) (lf 16845766704) (lf 14832771213) (lf 14832771213)) (lf 13577312605488510992432)) (node (node (lf 80999653353768227677749252) (lf 14362386518) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709976289488486564) (lf 15435874394) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119311307415701) (lf 87970325725196) (lf 119311307415701) (lf 119311307415701)) (lf 16577781975)) (node (node (lf 83418980840614172431630340) (lf 1144046255204073479) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916265447573) (lf 1080981565830021206) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430101663) (lf 90169885884436) (lf 14430101663) (lf 14430101663)) (lf 3277077)) (node (node (lf 51129237020685) (lf 7822230222052832739358) (lf 51129237020685) (lf 51129237020685)) (node (lf 175926021652512) (lf 16845537300) (lf 175926021652512) (lf 175926021652512)) (node (lf 893003) (lf 108862389141536) (lf 893003) (lf 893003)) (lf 3473751))) (node (node (node (lf 319495) (lf 125353251864604) (lf 319495) (lf 319495)) (node (lf 7046766631) (lf 9298122879135705120814) (lf 7046766631) (lf 7046766631)) (node (lf 12322920480632667160590) (lf 15235317828) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 974947)) (node (node (lf 113811198697611) (lf 16912539772) (lf 113811198697611) (lf 113811198697611)) (node (lf 105015240155307) (lf 8855364999165921312826) (lf 105015240155307) (lf 105015240155307)) (node (lf 16577667287) (lf 5903633721598635327502) (lf 16577667287) (lf 16577667287)) (lf 1040507)) (node (node (lf 963853893275631750) (lf 11677319196) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11585104751532957909034) (lf 1144052852273938522) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1892579) (lf 127553281785876) (lf 1892579) (lf 1892579)) (lf 3277089)) (node (node (lf 88521357615247) (lf 837756398149779486) (lf 88521357615247) (lf 88521357615247)) (node (lf 15369543875) (lf 1022418280818081818) (lf 15369543875) (lf 15369543875)) (node (lf 1958059) (lf 101166881374256) (lf 1958059) (lf 1958059)) (lf 3375461))) (node (node (node (lf 79791760605869320014184452) (lf 1026907585519583262) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 15637881001) (lf 9298122882434240004148) (lf 15637881001) (lf 15637881001)) (node (lf 12396716465226540187664) (lf 1044959922884509788) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 2056419)) (node (node (lf 5436088337) (lf 1144027563506122759) (lf 5436088337) (lf 5436088337)) (node (lf 1450033) (lf 9298239979323086733370) (lf 1450033) (lf 1450033)) (node (lf 1549287205854838808) (lf 96766553096206) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 1720444884832141422)) (node (node (lf 12416393367) (lf 17046683676) (lf 12416393367) (lf 12416393367)) (node (lf 103916399665325) (lf 1022425976460066828) (lf 103916399665325) (lf 103916399665325)) (node (lf 57731273252903) (lf 6125039693076896153626) (lf 57731273252903) (lf 57731273252903)) (lf 3277113)) (node (node (lf 12819095703) (lf 1134993975838195742) (lf 12819095703) (lf 12819095703)) (node (lf 4899528773) (lf 1022431475360464928) (lf 4899528773) (lf 4899528773)) (node (lf 16175177901) (lf 972885284268736580) (lf 16175177901) (lf 16175177901)) (lf 3408241)))) (node (node (node (node (lf 286731) (lf 3359103) (lf 286731) (lf 286731)) (node (lf 55528894308389) (lf 139649520484396) (lf 55528894308389) (lf 55528894308389)) (node (lf 1663051) (lf 1022435873809694758) (lf 1663051) (lf 1663051)) (node (lf 16175194319) (lf 114362497499206) (lf 16175194319) (lf 16175194319))) (node (node (lf 1812062219) (lf 1026916381478387758) (lf 1812062219) (lf 1812062219)) (node (lf 11068532859376786243596) (lf 117661971955796) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14295916691) (lf 7674539165976971395084) (lf 14295916691) (lf 14295916691)) (lf 16980549813)) (node (node (lf 14161191059) (lf 1080989262411497477) (lf 14161191059) (lf 14161191059)) (node (lf 12550840499) (lf 9372081009808703979598) (lf 12550840499) (lf 12550840499)) (node (lf 68725718556701) (lf 7969687075554907602964) (lf 68725718556701) (lf 68725718556701)) (lf 3195149)) (node (node (lf 102265185853578) (lf 138546787336220) (lf 102265185853578) (lf 102265185853578)) (node (lf 140200551866527) (lf 1022399588717477908) (lf 140200551866527) (lf 140200551866527)) (node (lf 15638257893) (lf 118757591285786) (lf 15638257893) (lf 15638257893)) (lf 3457359))) (node (node (node (lf 1597603) (lf 1105948) (lf 1597603) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 113261375242286) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15906611341) (lf 15235219512) (lf 15906611341) (lf 15906611341)) (lf 132507057856689)) (node (node (lf 11610988683) (lf 1106010) (lf 11610988683) (lf 11610988683)) (node (lf 8707709976289488437388) (lf 126459138850916) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9003002018649834406036) (lf 990895281510514700) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16443580633)) (node (node (lf 810731505810817156) (lf 810734797835190300) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 6936804533563976614036) (lf 9371972927815693402198) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810593) (lf 96766955749396) (lf 1810593) (lf 1810593)) (lf 3227927)) (node (node (lf 18144022454295) (lf 102265185058846) (lf 18144022454295) (lf 18144022454295)) (node (lf 4765294659) (lf 1022408384944848918) (lf 4765294659) (lf 4765294659)) (node (lf 909355) (lf 96768029491236) (lf 909355) (lf 909355)) (lf 3227993))) (node (node (node (lf 1368199) (lf 131948911755269) (lf 1368199) (lf 1368199)) (node (lf 3825606697) (lf 1144009971320176686) (lf 3825606697) (lf 3825606697)) (node (lf 14027448463) (lf 1022438074980466758) (lf 14027448463) (lf 14027448463)) (lf 811059)) (node (node (lf 7600842263877932630150) (lf 17046757502) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131403519221927) (lf 8855392020763685584954) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430134471) (lf 5903651735997144842254) (lf 14430134471) (lf 14430134471)) (lf 2089211)) (node (node (lf 1677910037) (lf 1080959575597105180) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124557991190806554) (lf 9372081023002843512934) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 57731139018789) (lf 84672461881366) (lf 57731139018789) (lf 57731139018789)) (lf 3227943)) (node (node (lf 105014166282391) (lf 927828390697353246) (lf 105014166282391) (lf 105014166282391)) (node (lf 1630279) (lf 1022435873004388378) (lf 1630279) (lf 1630279)) (node (lf 2056363) (lf 108863462883376) (lf 2056363) (lf 2056363)) (lf 3359079))) (node (node (node (lf 1384583) (lf 1144001175831429150) (lf 1384583) (lf 1384583)) (node (lf 3959791659) (lf 9298194940028278063156) (lf 3959791659) (lf 3959791659)) (node (lf 14027448521) (lf 16846225512) (lf 14027448521) (lf 14027448521)) (lf 1859763)) (node (node (lf 11879456911) (lf 1026937269984591879) (lf 11879456911) (lf 11879456911)) (node (lf 7583703087) (lf 9298113889528636407886) (lf 7583703087) (lf 7583703087)) (node (lf 1777879) (lf 12617629710) (lf 1777879) (lf 1777879)) (lf 14093884496544902529086)) (node (node (lf 14563877013) (lf 954876376337989660) (lf 14563877013) (lf 14563877013)) (node (lf 1135011022429913260) (lf 1044959917515800588) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 131407277777063) (lf 7010483408616565243930) (lf 131407277777063) (lf 131407277777063)) (lf 3473723)) (node (node (lf 2214846493) (lf 9371972897029367824414) (lf 2214846493) (lf 2214846493)) (node (lf 5436416069) (lf 15235022880) (lf 5436416069) (lf 5436416069)) (node (lf 2072813) (lf 13960183888) (lf 2072813) (lf 2072813)) (lf 3359091)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473791) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274414894044227608580) (lf 954857685043019820) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1663115) (lf 1022418282294476848) (lf 1663115) (lf 1663115)) (node (lf 16040911023) (lf 127557308317776) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624254603) (lf 12080685108) (lf 13624254603) (lf 13624254603)) (node (lf 103915728511141) (lf 138552693194836) (lf 103915728511141) (lf 103915728511141)) (node (lf 1744981) (lf 6125039685380314759180) (lf 1744981) (lf 1744981)) (lf 2023543)) (node (node (lf 12013756563) (lf 1144039658604183652) (lf 12013756563) (lf 12013756563)) (node (lf 12550824083) (lf 9371909876321398472788) (lf 12550824083) (lf 12550824083)) (node (lf 2072797) (lf 6493974571253223391252) (lf 2072797) (lf 2072797)) (lf 3162383)) (node (node (lf 18143888236557) (lf 94568603549726) (lf 18143888236557) (lf 18143888236557)) (node (lf 139650796044446) (lf 1022413882368851988) (lf 139650796044446) (lf 139650796044446)) (node (lf 15638257833) (lf 91270202834976) (lf 15638257833) (lf 15638257833)) (lf 3244369))) (node (node (node (lf 303109) (lf 113258757996572) (lf 303109) (lf 303109)) (node (lf 8486285992611741450374) (lf 131953073193006) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1062970472298791052) (lf 124808529936464) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 1085498367919587504)) (node (node (lf 43432789811215) (lf 15436128358) (lf 43432789811215) (lf 43432789811215)) (node (lf 26941189316623) (lf 131956831289446) (lf 26941189316623) (lf 26941189316623)) (node (lf 1761367) (lf 108861046964236) (lf 1761367) (lf 1761367)) (lf 135256306680024)) (node (node (lf 954862087250813060) (lf 954849988058529820) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9002857884217955877012) (lf 9372026971011221946454) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832836817) (lf 972880883537870868) (lf 14832836817) (lf 14832836817)) (lf 3375389)) (node (node (lf 34636831121431) (lf 10603937822) (lf 34636831121431) (lf 34636831121431)) (node (lf 14161600707) (lf 1022435872735952918) (lf 14161600707) (lf 14161600707)) (node (lf 1958125) (lf 96768163708966) (lf 1958125) (lf 1958125)) (lf 3391835))) (node (node (node (lf 335879) (lf 139647037456412) (lf 335879) (lf 335879)) (node (lf 11879653543) (lf 125356405981236) (lf 11879653543) (lf 11879653543)) (node (lf 13893165199) (lf 1022435876628267088) (lf 13893165199) (lf 13893165199)) (lf 2056437)) (node (node (lf 1140973581) (lf 963883579015348302) (lf 1140973581) (lf 1140973581)) (node (lf 105015105904783) (lf 9298122885732774887482) (lf 105015105904783) (lf 105015105904783)) (node (lf 14430036119) (lf 7010483402019495477262) (lf 14430036119) (lf 14430036119)) (lf 1711436586065756268)) (node (node (lf 2214797333) (lf 13825064988) (lf 2214797333) (lf 2214797333)) (node (lf 103916399583387) (lf 1022399588180606988) (lf 103916399583387) (lf 103916399583387)) (node (lf 130307766132901) (lf 87970996813846) (lf 130307766132901) (lf 130307766132901)) (lf 3375405)) (node (node (lf 12819112095) (lf 954849988461625374) (lf 12819112095) (lf 12819112095)) (node (lf 127008023060679) (lf 16845586458) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584194661) (lf 127555160834096) (lf 7584194661) (lf 7584194661)) (lf 3506535))) (node (node (node (lf 1384581) (lf 1026915281966759980) (lf 1384581) (lf 1384581)) (node (lf 11745468587) (lf 125356808634426) (lf 11745468587) (lf 11745468587)) (node (lf 16174948553) (lf 6124985642184786214924) (lf 16174948553) (lf 16174948553)) (lf 8389566565)) (node (node (lf 14026940557) (lf 1144030862041055237) (lf 14026940557) (lf 14026940557)) (node (lf 132503030849709) (lf 9298122896727891165262) (lf 132503030849709) (lf 132503030849709)) (node (lf 14564368585) (lf 114358739402766) (lf 14564368585) (lf 14564368585)) (lf 3195139)) (node (node (lf 1269787) (lf 1035941170838618140) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 1022401787338113038) (lf 1564735) (lf 1564735)) (node (lf 135805189808295) (lf 8117288053041151606810) (lf 135805189808295) (lf 135805189808295)) (lf 3375425)) (node (node (lf 10625473221738958618640) (lf 95669054717996) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 7047094345) (lf 124807187562532) (lf 7047094345) (lf 7047094345)) (node (lf 7584211047) (lf 15570796648) (lf 7584211047) (lf 7584211047)) (lf 3539315)))) (node (node (node (node (lf 1138823) (lf 116557292929029) (lf 1138823) (lf 1138823)) (node (lf 6641602578041397330052) (lf 1080958476085837868) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13624713357) (lf 1022438073504071728) (lf 13624713357) (lf 13624713357)) (lf 9372026984762097385646)) (node (node (lf 11476885643) (lf 13825515598) (lf 11476885643) (lf 11476885643)) (node (lf 130304007577741) (lf 131955757547606) (lf 130304007577741) (lf 130304007577741)) (node (lf 51132995510293) (lf 7010483400919983849484) (lf 51132995510293) (lf 51132995510293)) (lf 2089207)) (node (node (lf 46731190542357) (lf 1144040758250029158) (lf 46731190542357) (lf 46731190542357)) (node (lf 101716973740197) (lf 9372026969911710318676) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761439) (lf 7231844334202947633172) (lf 1761439) (lf 1761439)) (lf 3326223)) (node (node (lf 51129237069837) (lf 95668115193886) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228325409) (lf 1022425976996937748) (lf 4228325409) (lf 4228325409)) (node (lf 16175145161) (lf 990895282852692000) (lf 16175145161) (lf 16175145161)) (lf 3424597))) (node (node (node (lf 1351813) (lf 117653515763717) (lf 1351813) (lf 1351813)) (node (lf 1384489) (lf 9371783754641110941742) (lf 1384489) (lf 1384489)) (node (lf 44535523106831) (lf 2056380) (lf 44535523106831) (lf 44535523106831)) (lf 974965)) (node (node (lf 81605370651179753903570950) (lf 16107044871) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 91277957943850287122169894) (lf 139654889193596) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12618104419007622332438) (lf 6124985643284297842702) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 135255501242552)) (node (node (lf 84023517438318590189256710) (lf 1080950779503951900) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1405154423310975000) (lf 1135032458745249882) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 120960776274080) (lf 8117450179329202356244) (lf 120960776274080) (lf 120960776274080)) (lf 3522847)) (node (node (lf 34636696870927) (lf 138549069316126) (lf 34636696870927) (lf 34636696870927)) (node (lf 11953940559313576148996) (lf 16845553686) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1941675) (lf 12617826342) (lf 1941675) (lf 1941675)) (lf 3539291))) (node (node (node (lf 204817) (lf 837756401035460638) (lf 204817) (lf 204817)) (node (lf 12416524453) (lf 8855364995867386429492) (lf 12416524453) (lf 12416524453)) (node (lf 62127843434569) (lf 1022438076188426328) (lf 62127843434569) (lf 62127843434569)) (lf 2056439)) (node (node (lf 2214731789) (lf 1080977169192976462) (lf 2214731789) (lf 2214731789)) (node (lf 8781442908838841073806) (lf 1135009369000984634) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1777753) (lf 90169483231246) (lf 1777753) (lf 1777753)) (lf 1139548161054703836)) (node (node (lf 5972959257) (lf 15301640220) (lf 5972959257) (lf 5972959257)) (node (lf 9224227824150620029082) (lf 1022408384273760268) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9003074085041039229092) (lf 12617695254) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3522861)) (node (node (lf 105014032031887) (lf 8855401012569777553438) (lf 105014032031887) (lf 105014032031887)) (node (lf 8486466154191170060422) (lf 1022418281220735008) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693613) (lf 120958627840056) (lf 7315693613) (lf 7315693613)) (lf 3391851))) (node (node (node (lf 1646737) (lf 1144008872278605868) (lf 1646737) (lf 1646737)) (node (lf 11745452171) (lf 139650460008506) (lf 11745452171) (lf 11745452171)) (node (lf 16174948553) (lf 7674512144379207122956) (lf 16174948553) (lf 16174948553)) (lf 7852564533)) (node (node (lf 7674638256168252850316) (lf 1144031961552699397) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 132503030833297) (lf 1080977167783510094) (lf 132503030833297) (lf 132503030833297)) (node (lf 12765696388745191374874) (lf 5903633724897170210836) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3383707)) (node (node (lf 50029859659795) (lf 1026937269984591900) (lf 50029859659795) (lf 50029859659795)) (node (lf 4228243487) (lf 1022413881966198798) (lf 4228243487) (lf 4228243487)) (node (lf 1908841) (lf 96767358402586) (lf 1908841) (lf 1908841)) (lf 3195205)) (node (node (lf 2617548835) (lf 810742496966901804) (lf 2617548835) (lf 2617548835)) (node (lf 14564270279) (lf 1022435873675477028) (lf 14564270279) (lf 14564270279)) (node (lf 8523735143) (lf 118760007204926) (lf 8523735143) (lf 8523735143)) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p24812 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x195c35c833b0d9e1b0c3688f5111a6247c1be83a51df61b5a7a8cc6f182a159c62a4f378cbe170c32b859f0c6a243620486b691f703ec0434217842e30fa46ec65f0cae1adc0ba86b8842f195c32f82170d7216442cf85a10d763cdc2e18f5108f218e4277874b0b9a170c7a980871cfa012c48688fb18aa116c1e888dc9ea703d429585cd086d3d4632b865f042e13ec35d48f19cd21c0a10bc2170b22167c79b86d111e23d4461386330e963d4c1b782f7052e300c1208e6318293d4e1a183251806090460a8e8905f6398a7a8c243049230546018325067123c62e188f11e9f11e431c4f39864e0dc2478c6d11e723cdc10b86330e961ad46328c5d07ea0b9c2cf826706762acc36185cd0c422dcc01980e30fb210dc28388f1092e19e41e686d90762200c62a880500921de41d5815f1e9b019c2348f459e8a1c12478cf4b17e203e40b880870a2623c27a5c3f502be13a47a4c4691e8f1ebc7a2c7f90f2d3d0e03387070fc61ec427447d98b9a10d23a5c5cd008200ec21a42178cbe170c32b86210c6e18d435b826301fa10240ba8c6f1e860a1414e829716e6300c019824d1e8a162c3ec87ff0e96085c18d83449e8b0fb41f98c551892014402080869e871b441b94f418b9e170c74480871e7f012c1724f3d922e24640434f378cce170c36886570b323cdc31b855f052e0dba712ce2507493cee40b8f231e31063e0ba8086831b063c012818c9e730a741b94f378cce197c34485990d720c942af4f2f82a6058425e4e579c5619e472b44b586963cbc28244ad895a196c25a4f35876e0ec42554f338bc21b6a798c317062a3b82776c6cf0c363bb2797c7730efa1efa796c6cf0d4a184c37a4ebb8d9a3aea795c7fb0f493ca63e287908f7b17e434d87bc9e4f05d413180fd010d3c963be87729e471fb43ea4f21901e1dac374c6c70dd2192c1a34f1f9ca2200278ec3d118a53b2e2ed8eca9d8b150c7624f1b8d3217fc3734f1987a215a276cce591db13c5e2c086269e2b11b422d4f1385d20ea2788c41308611f7e20380868c9b1edc3ef864c9d5f3abc03347698f861da2787c5e50c693c362fc8e5c9e171bfc3734f098c2218e2783c7e10b693af6362869b0dd51be637c88028dff1434364880f10261bfc37c88010f6e3af42d386da9e0b1bfc40086d69e0709f42e94f01879610c272ec6c91cb23b643da86e70dfe18fc72e4eff90221ed276cc6c90a0213fc2d68ed88ddb1b1c3764efd8c0a1bb277dc803100a1de272cc6c5101e204c37f86f910021edc72c4ef98222052a182c48d091e00c2181c30500fa0c0a77bc6c70daa3bd67638ef38d8e1a642ff86e89de3150c2b64eef88263a3a776c38d0de938b62a3854b046d1ef671686e68c9b13f432685b48df71bec3de4eeb8a1a3ba63638ee50daa3b9e40086ff0f6a203c7234ee588221814363863f0c861b9c72784fc9dc720143db4ee1882e10540184e4f9c9e1eda76fc02d03150ee605083b9023200c276ec2f10c4d3b6e3e988149db319243734ed78a92152c0184ed58d361b9a769c803100a1f9a768ce230fc93a3e2f98e8e9d9f17e4766c6c70dd13b2e17886289d93151434585e90abd3b1e75b880e8fa71fec3e94ec587a215b2761c7d50fda1e9a760c0f5060d3afe2da87bb0fda1f82726ce4d0ddd3af6364850d09fa190c36c46e78d8e1b9a75dc5150d1a1b7a75cc7b51d6f20444004eb58fda1d8a759c7630fda205a758c2350c2e08e2757c7e30e0d15be1d883dc859f013c2b782cf046d0ce601f82550406088a197c32f0cba0ce2756c04f04ae0b2c11a40b380760a740594eab8e463aa63ff87429d4f043c08686729d4b018402d808d014d3a8e187835c9d4300f43438689026d3a7e29a86389d3b00f40b680869d3715cc2008e829d33080c1104e978d120cca229c05108a60ed41ed4e959d223a4c1f083df08960ec42184e9387f60ff42184e9188a6387a747c6d104f2174a746c4130ba500060088001093a0ef2745c0110002127c1de4d95848609246ca4e83809e3a0a744c04f04b2021a743c10b025d3a16085816d025d3a0e11c802f07bd3a0626a84cf0ce539fe0b881fc9cfb014420080869cf70a741844e798da20e5a73bc5470d9e1a943394e75854239aa739c689066d39c60858329025d39be73582a78be60a9a736c0f303f939ae01d80b29cd31ffc3a54e65809e3992733c255009e080c11c4e65847200740434e63809e095c11d4e6188ea021a72fc6c51cb614041a487b50c8a1bfc72ec8010db9396e362876b0ee21bfc37d88010f7a396627f85010c86395e2d386dc9cab102c0434e53821204d2728c8110ed5393e37c88129c9b38ec1a54e4b861e0cda724c5450ab9391e363860508221b9c32484fc9c8b09bc1a5477b90360ea437ec6fd0ef5390e20286b69c831b6c2d483469c7f087471ec5450796159271bc67b0bc21b5a3b6c6c71c6e1bfc4008e330eda1be440986eb0dda18fc2d286d69c670d243228e329c77204c71cc8050ed938de363876b101e0d2432586ea9c6b0c341a34e33869616a436b4e318d8e1ed43db86ff0df2200440986d50b4a1b9a717c7170ffa1e4a716c5b5102620143ef4e2b8d92121c28484fc9c530ec41fd86850d0e0f32713c6c903020d2a712c7771c4720444074e218df6206270fc3b507c5387603d80810611) (q (ReplayFast.packedGroup 6 0x30a2034c8c503d231546b380410d8601a400e8077046a1d2c77acd690702220a75bc5dd0cee23c26fcc03d007e35c63448e4a9ad322cc33b8df89acf359c01d80411ae2232c34f87af007a00fc1c78d1711022164344830f066e0d4c63288249a2f0e3c039803d007600fc03b889710b61a24187833706ce0d4c180887310560ba40f78c999ad2345c0cd8c9898ab231402086c300d2007403b82350e96315471ac8830cf60e046fcc8b3116e17744784c55808200ec62a8d718a5e14d421d4c5583d231546b3c8cb0d3e1ebc68ac52507251b6636286d8994309cc71a4c979ace325c0cd8d1498ab0104361801b003207a46b88c550d3e1ebc1c7818b1941315662a89169ae300ec01f8279055a232c34f87af071e347e1a98ca19056216c632c1ef007a00ec632474b8b221a843a54c9d98ba08a417382be98cb3494653819b1af111c630784710c7131762c8860b0c6d31560398077060200fc44a887f05d208446d74c49891213fa622c6d71d6e3c82618ce030a9e37e2601c7ed0f1d221e1c0837d110d2efe5df8c9d033635b25dfc195034232325d3c03d0076010468f8ca1033635c23b5cf050ed523c63628ef50dad235624e8f5a8eb708443ad48d380ea01cc1c581fc914300ec01f82f704ee0aa23adc67f0a82177c174826b0aa60a2c3e487fb0eb5222e2e386388ffb3d4403347cb85920b441b240ad80ce3d4405647af8c1a1bd23a5c60b0af51d2630784710c691c5e35184ef0d6d1c1623c86348d87151434285990ab907a60f484790e9519a63f687ca8caf13d425845cd80861ff438b80be8b8717fc2b444678ff21c14033436f8f3a07dc3ba8748842f119c7a2806683d3222c32b865f1e6e234c2d085c303d218e410b88d50cd2235c2c8857f0d8619ac3108bf10b9a1ad43d7808702de2e9c2e1863906de0bdc450421380ce23c41094ba78cee17742a083350416154c36b88b98f921fec40348a198621b3c3688395073e31123d7c2ff0da20dcc61f45cd98ba195c32f88d717e2039c35d8c6507ea057c23387970f261fe43fe87af0e2e13a42738497096e17341ef802d0762312424e8ba702da04c22e6c4b70d9e17342e18c55009212e45df8167010e03d40778b73171a116c0458529035a02fa445c6570cbe3cdc46985a10b8607a431c82170cd2235c2c88621087a31745f880e718061aec63283f502be3d741f0888b18aa03bc02480871d3a059c5d38bbf114222e27aecc5d18ca0fd425b8f499e92139a60ac167010d300e60184f1010e03bc262888a980710f41f0888b01de221246eca2509cd235e63787070d7522e608184b909ce04fc457c7ab0e571ff439548a18d9e06b4294488589f6021a383c17111b919a62e185910afe15042e6804b00a2116c38386b5110a222c33447f1900a1fc4329488b98ba315421f8b8c8cd319a402680510cbe137446b8c6509723152442c04d177d1c1e2e6804b0b86014422d86cf0cbe195c35d84df119e22bc45c88a10bfe13bc454848907a224b2240c43f0972235a0f4c21711aa234c2d0857f1e6e18cc442848103d2222c32f86570d7619dc2ee85410d8619a474e84b1095e0eec28385510f921fec40386d483d3197c32b88850d7618cc2c885a10a9a309c632888b010e3a740a6834302e2059c5d38bf1177e00d40728045182a07a411c8339005e300c1e6824918920fc424e80670e0e1f8c3d88f5883d31b3c2e785c30da20b7c16e81e9072d286e0fb8a1b0e5d305636786d1072a0e84622488b98ca309c334865f0b9e170c026804b009e01445df8b8d182a0b7c62a84dd056e12e44454f5b9eb204943d687238ffe1c8a7acc3f109d13d467aa8702910b18cc35a888501f630c47a88c26910b1ad431985a11862309c442808702e63d461d18bf0910b170c02585cf009e0b7c6138b8d182a0adc4424ea9820604fa46ac5c311aa3d3a73cc6cf1cf11c3e754870e9e8313ec24080868c9b2014326436f8da20dbc61f4f3b8cfe1fce3fd87f30ca53b0e3fc87ae97f3010c04781f7017a1d04537c7fd0e2d28963d78a1b8ff21d1246ac8d30b2216842bf82171e6e1b3c32f86d10cae18cc46a86bb1d863cec03d834302ce29bc50d82f7072a311250dc6d114de1534180822714362892537c37d14f9286e62282d114352896368836f144a2fe45374a1b8a821b0c334865f0b9a170c7a88f531e82286a7a8c6990bfe3d4426e4f538d3217fc22d8f51879e1bbc76d856894371b441b78a6717f2286a7a0c6990bfe1bbc40b87ed0faa3c645454f3b8b42164432f86570d763b0c319857f0a821b0c33485cd0b863d4417d8f41010e39f41bb82d1009a247426e845b0bfe1a6479d88fc9ea33b0c3688a7d0d9e1b441ca8f509d871b3c55f4bf984222fe2496c69d09763b0c2b448d59e6e234c2d086cf11aa24b431984fb1ea6021a46ac8d30c6616442d0857f042e150479b85cd09f613bc5508f590d361b0c2e685c30da2012c02888d5123a0df422d85ff1e771bbc79d88e09eb3021c07a852b086d3d5e3ca8f558ffe1c3a7a8c37d188931be0b988dd81f2021a469c2171e6e199c32f85c30cae18dc31a86b911ba098c07e88d318de021c74480510af63d4448e48d391a631be01f804118de300c2a78c4891a703f432b865f0d72098c17388dd010e3a242e186670cbe15ec02886770bba) (ReplayFast.packedGroup 6 0x15142b1457b8a8e15ea2bcc5470af1087e01f821e844f00fc1134223807e088a112c03f04490f3602083cc86bb1b441ae435f8da20d7a1b0c6d106c10d8e36883628dbf1b1471b45618a8a15822b2c5450ac91b5636686e48d871b34370461f8d9a1b7a30cc6c518c915b62f186c28587179c45042bb809e38b2115c0411c5104ee55d89bd156e28dc09d822b057615fc54f869d0c06148454480bb07a21e3a15dc22b146e2a7c55b89bd1b2e14841f08a891ea202ec1e8807d1b9e33d42d180eb0bda155c65b8a0b050e36d2115cab7153e1b1451b89bd02922af41c48ce504560aec4de8a37157a0e247a2864c8577205c3f687d50ec616f42db869d0c06150c2b683cf07a22a2422d80b5058609ac2f98a0a845726f455b869d146e180c3628abd19ca205c3f687d50a8615a41c486ef0456380c2de85b71e322a247a9880f102220043e385d50fc21b1445e8087019616740488ab10cee154436a83bb0a0e10ca09dcab7153e1a7451b8abb137a052415d8619157a187c1c48ef3102a1fec3d287a70afe1afc26f8f370c3228dc4de8abd071219340a48ab7153e186430f87a704a228dc4de8abd071210f445f88bb073635846fe813b1d211e9e51b89bd157a0e2432689bd146e2af41c485431de6205c3f687d50d3a1bbc11586030ad2380c21e8ef48f1f1a7c54f86bf0d72137c3438a95090a12ec3d387ed0f1e370622386f388222aa230cca37153e2adc30c83e115123d441e8807d1b9e08ec3798dc3056a37ea15dcab7146e26f455d82bb1b822af41c4864d029226f454f8a37157a0e242a1869d1de6205c3f687d50dde08ac30185691c063c6477ac8bd056616d4558859d010e1f8606a8a37137a2af41c488bf11760e6c6b08dfd0276085a2dacef3102e1fb43f0880f10221f1c2a186c50bba19dc2a88ef70b6a0eec283840f0861380e1cd8e029b831b3c2908a37153e2adc4de83e1151202ec1e88cf518a63bd40694d97953e2adc29083e115120f447094ce58712315215dcabb0576365c6db8c27184a08ec11e820700fa174c2098ce49b2f15fc6e0807d047636e41d18f211b2d370655b8a9f0d3a28dc30185430d8a26f47a88521157a0e2462a88170fda1f542b683cf1b8208f401380cb0826116a6e0c39b1b813d4651b8a9f156e26f41f08a8901a202ec1e88cf499cb28dc54f8ab7137a0f8454480d101760f446724e9181d2085a15dc57f146e2adc4de8abb0ace3d1415d8abd071219361cd8dca85772adc54f869d146e180c367869f0c9a1ae413482bb0cb2174c748852119ca02740694f458afe1afc26f8ab70ace2a7c34e8a370c061b1415982b50c9a2af462a88150ff61e9479bc4bb09122aa2326c6bf09be1b1454f869f0d721a143438ab1152a1774290848515122aa425d84110a1219343d14f218a661afa10bc3e9042d3c160658ef5813602742e94a27944e0bbc17889fa944f294c1748a269ccb0f7c2a483b70ce5390e2e58283050219cc248c491092600c2710c5cb1c4123560ad803911a938862e480a31dad1e466d08ddb07463722377c5ff0ad5110e363860508861bbc71087909c6b09dc07880f705be399c1544db3876a0f726b4c6590cc21ada6b3c09d0199345e34285990d6d324e2ef82110515319636486c7168d315630186990ddd311667882b71b8115763428e430ab91b06351868709da1aea32bc6870cad1afe35f86550d8130c629f888589f22212614c1950342324a469c4f109b92206332865d0d6e1ae40ba834490f3072c29f4869803e00840c544f78d0e13dc35b476b8d8a1daa425c82b0a1e2292401c6c518891ed601e804111011de633b85dd0daf1b1436b474b8a8e1d2a064c69f0f5d01a602086c3116623143bc80690192010436187b51006211e1be889c900700fc0208db31ad2164461847b580821b0c1bb8d690a8e1a8462a4779918a01a445080c903d2232c34f87af07220ddc362889d10e6216c137851d0a42229c44f88ad0822060424484b4819301a430888c50d8a0104361803d007e07a413e8d15119630a4344830f066a0cec423836502ee22cc2ee867701921b5c33186610d461ab4400882b0ba6229c2588811081e22943da88ad0a1e121428140c99142184436285dd0cee1b5c40088110f6a1de441580c90706216a064c27d06ca05dc362807500e601dc03c88ad0a1a3ba468b889f0a8e032473282e48ef31b1433b85dd0dae200c4028779007600fc0208db3196623c41d28c31050e21e2423c03f061e1a2401e8335067637e402086c306ee0e2c469835310962194632884690971b142ee86770dae23c440188050ef20e9c1d282e718ba21a40f7884a985330a444b4d178ba619cc20784830a05345634f8eec8ebb1fb43ae4c2980d201d418d8077068a22841ba8c2898ab18442c8857b05963172614c03d007e221e6d88d3b063a376a440c4f50959209601d8041104921e62c88878904b11e421d406983d201a4412866111021ebc46588871885220668a839490b31044715482580d219842a388c500821b0c01e803b03d230a477a88cb0f5e0e3c62a8d17110221646fc8353104a07bc5c98b5b1a3f066c5e04d178a8e3bd468b88ca98ab01d403981fc985301a42a388c500821b0c0f48e350cb2198403a831b00ee0d1435d88cb0f5e0e3c2998d1f007a00fc5cc8bf7063a))) (q (ReplayFast.packedGroup 6 0x26f427d8ea30d7e168c2a286851c521aec55d865f1d3228dc23583891ca605941cd8f019ac212e46ff4efd8a2614fa3e9c5e10db913c655b813b09f6020435f85a30d0a1aec34f8abd0bfe15fc2788a9f0d3a150c4de8a8910221f4c40a83831d99312677186f9189137060a086f78e561bda278c6a3010213c435f8dc10d753a6630e88131c72104c2f585d304fa36d453d46f39d322aec75886f315293a662088e2b152a391628983cb091613ac34884aa8ad311ac20985eb0a263c0209dc13b156e26f45548569157a3a6454f8e450a5138a634585e91c5139162448f1b10263b8c75183cf1c8a3be655d8ef78d0638de71b87f50a0e3a462f7861e9c8b187440986f91dc6205c33488c1117a393472286bf152a15fc23584130d0e144c22d86bb018a198c04384ab0b3a0eec55886771d2115a609d8ab70a4214742b44ef581320332758c7ff0a16258a754c4f50d7d3a8e34e8817102a3c8c7958ea30b8515a654f8a8907a2180434e89bd155214a424484111a2a29ec0c085050f761ee47918f2b0ad23a8e25d857f1d37137c35f4e998d461b042778aa9152a1aec33a86830d0a2aec558856b0a1217743014e959c6e13fa748c5dd0aa139ee2f586910f1f0f2c724478d9d721b62379c5e91d75180e75c86dc8a3303c4068444598061eea221c5ef0a32187a09dc13b08ba28dc55b89bd088a2af4221846b1511110e1c4869901761bcc2214445827628dc55b89bd0a3a39ec54f869d08ba180c05d83d1088a1e343e9878f0ad10ace28c83cc827704ec28e82b29d0f33740db8ccc9d0b09942d147ff890e193620884fc8ad7146c544885915510ace09d8a37137a2af41c48ab70ad60acc3ff86a304ca19342d1456b8d822a542b585ef157515ae2ea86791dee142455442b38ad62aec15987ff89de1afa2b5c6831c510ace55b8a37137a2af41c487ff102e3c8c34c86030afe15ac35182b30c9b1a142dac4ef0d750ace2bf8a37137a2af41c48ab70c062ac42da82b30c99370634285a2827704ec6e08abb0d0638a42f883029caf09cc1a74dc1946e26f472b8dc11cf714845444dc1956e2a7c34e860307a202ec6e0878f8afe1e3a738c0ef01a1395e51b89bd157a0e2455b87ff102604ec46088bd1cae021c1328e4d0d7d395e40980f91c9a394e40986f91dc614fc55485071892144c54a4e4d8df23b8c27a8aa9152a39162848c489c8309ac3ee4e3782f6258a71ac3b107bd370655b8a9f07a2150c40887d71e52370209dc8c1027638ce3418e2d8bde38a628b861e9c3f078c0c540ad806602b225ac6cb09691ef636387bc9c071b147204ca180963c1262ac2f51c6924b62a1892c88ff11fc7a04c498d8a395a614c6c51c6515762a2855c91a7039c7a548118d3a3c62402c0511d291bbe2a186ee8fff1b1c62a47fb834630a23e5c6d10f951fe63658ca08fef011475445c38a86170a383c2630e0d1fd63638c488fdf1a8c46947ed8d9639123f5c6c51e651f8e0b38344826f00ec09b400187e200023edc16d1ce11f3e07a8e7a86971b2c1a545518a821542091c035024515a62a18568842b00dc10a43bf80720efa1dec03907790f0601c83c0815700cc05540a78066029a054c033015105060228140827f011409f413d808a04f2093c035024d02f602180bc8183010c06040bf808602fa117c047045d08b6023822c825300d409443c380720f0a092c03502490f4e02483d287ab01241ea46eb8d8e1baa2b5c5430ad51d6640287588e13204438447c590221f3a3c1c7e30f051d463f187508e271f8c38947998fc61f6a38ec7e30e391e263f187988f0f1f8c3c447818ff21e023a7c7f90e9d1cbe3fc872e8e4b1fe4392477d8ff21e1a3afc77d0ebd1cfe3be873e8e771df439d47a98f8a1ea23d0c7c50f411cf63e2873c8e731f1439c47dd8fda3c1a3e4c7ed0fd51e7e3fd879e8f0b1fec3e447758eea1e123d9c7750f651e763ba879c8f171dd43c547c38f861f723a9c7c30ea5005e3ff80168f831ffc3e0477f8ffe1dfa329c7f70ca51c2e3fa86528e131fbc32940678e16019a381c70900cd1c0638180668def1c0403340178dee005a6e1c3850c0e1b1c0be82731c991dce3b9877d10363b326dac38703020d2432886c7069616cc32585af1d9a1ede40988050f6e14126d9c6c71df90d1e3658346869f1b2c1a743498d960d221a6c6cb06991b7636286dc8db71b1436d45018d921402282c6c90a0913f636484fc89ff1b2427f45038d92140a2a9c5410aa515562a085549b2f01446d94d678096359a064c6cf01911ebe36787ae88e3179423848258bca20920f4c6cd03d10b3e12b82ce99cb013c75840b381ea02ca2b7c0510add32de0268ef898cb181476a48a18da23a8a407c2551d311f8601e8e848fab096c74d47a7807a3a1a3d2c0931ce908d60278234846f013c11b4239809e08e211ec04f04790f7e02883de87c701441f143dd80a20f721edc05107b50f8602883e08ec7014470f46f58d9e1bd211dc04f0475088601f822086cb1b441b246e38d9a1b8a09ac03d026904c601e8130825f00f409740cf8096033a069c04b01a515f62a3857c8dcb00f47294145809a05120a3c04d028d052e026814a829301340a440d180960342065c04b0195033602580cc826700f40994143809a050a370c03d026d157e2a2855e8ac7) (q (ReplayFast.packedGroup 6 0x3a9a7f4c3ed08cd3f9e2ec8fe58cf61b5a7f1c24b006e01140a98eae822f045c049835503211c2e791870a9fc3156c1e64fdf822e19ca7eec10302493f6e12a82349fb3129c0984fd78996051a7eac6850abd3f4e35486729fa3042c0984f999f3204927e7c105033604927e6c44b09ae0f6a7e5c09f03153f261d88e350b1e0f327e3c08b017e02a47aa87189f4b048c7d2813e9f8b024407580cc8dd3388c72886e89f871b2c32387dd0ede205c37446478c8e193c7e0cecd1c7738ec1a34fbf84be08823efc0410fbd3ef6244848516393eee32583468f87023c05f479b8f861e6a7dcc49b02493ede38187c30b153ed62f086790dad38d61fd8e349f670a641104e7786c639dc1af4fb182de1b827d7c65d06c53eb676386da9f5705940a44fa981da03427d3c1231f4b1c8c3964fa38126062a7d0c0990315335e0dd8cd69f3f09347574f9d871a09f4776866506c93e6e33c87d29f331c4c3934f97861a0d227cac07b060d0ede1db84949f1f3abc7c74f939dfe1cda7c8c4950052062a7c7c7b109c93e3634186b69f1717c41b586c29f1306b405b4f87822205127c2c37f04d60b027c1c81910161bb437585a50c7e1b727c0c6950ce53dfe3df86fb1e4a20647bf43d98c2a1a9c1ec85788cff084433f85529eff0e1c37686eb0b5e192c1a74f7d8c0e1bb27bdc6790db13de634786c29eef09dc1704f7584ee174a7b9c48709fd3dc634f8f6f89ea1ada7b6c21d066d3dae1878e4311413da62088609088d3d9e1aa86729ecb368c6bc83531b4113c634984f09ec71b7476386ea9ec317841454e318cf638c476c4f5f82c6050a7aec21d0abd3d6e187835e9ea739643754e418c1239027a8c57f0af538fe3488e3e9e9719ec36c42c18176182416047098e1220027a2c16902913d0639f87be9e6f17ac1104f338b6614121e2c3c509553ca618783329e430d4c0c64f1f82ca050a78cc5eb07993ac61a983969d2b0c3c3394e7784fa0e6a71bc5dd0cee1b7204dc09b01a52a5613c88a094f7025473549bd890e29ea3c7c58f0f1d22fe1c18db2816f26f405b8aa90d0e1a0c3428a9515762ac428488be8f47178436b43b99c6213f42d385ad0dba3b1c37340b7937a0ee42908abd1552146c54f8e37152a1a6c05b86a109ea1aec3d18e769c6f122434d8a7b157638dc37d88191ced29ee33c8509189238c427e881314f539de1c186ea956f388c27e8a7b8b5a1b9a45fc67d090e177436e88011dfe3a52440cec70dad1e863d0880a8bdf0ec41ed44918dae3c7c1a443b995122aa42f783b888eb11d424845ef8cea104434386830d0a2a5455d85ef156112460fe853e877302dc1dc85290d4a2aa4544859509222ac44408a95117e110c55d48bf816e1a942ca849115622a7c2448a89082229ec45f84fc94f719dc2ee86fb101622fc36e4881882219f47168abb0bdf177471585090c05165627c85950d6d124630986a50b1e1ae42bc857b04b20f6c1db83b11cee158c18f88808773147455e8aa915120ee434386830d0a2a5455d8ab10a12177477443b989de2a2428e8abd0c0a02dc3538aa9082226f435b86bb0afe163c558849114f62adc55d83b9079e135c2218a951d621eec37d8c03103217bc22386ed0c3e06e40e0852f1aad2ade2ee88bf1dd129ee558851d157a0ddc6d98a7b1c5a2aea53dc8131dc6205c33484110bba19dc7158551152a144c1dd88c1891612aa248cabd151226f451b839b071202ec6788e2901a603446c4802500f603b40a18da3035e35821dcc6cd016e185c3538547118222f44de857d156e08cc338848b09222a5413f8eb10f7e3c942f785d3077236d41b28a7a9df3096c11a4ef782da0d12729cea7064204ba55bc67309ba044c37947d79dc613f209dc3bd0eea019a05bcab7137a02dc55d813b153e1f5c2908abd15523c6c4098ee31ded1f5e55b813b153e3be44de456b87fe100435b413b82762adc45e851b0a3a2a2455e8aa91e36204c7718eb10fad02de2b58a9f0276020c03f8ab7137a13e405b8abd1e363c6423781fd1ca53c6655b89bd0ad62a7c77cc0b70a5115ae09d8ab7117a147455e8f1b10263b8c2b587d78fae2a52726cda91b4e12e46ab455d8b36157245fc50d12c51f5e35184f9010a020c03f848b09ee39f420384dd0fae195a45dc09901951f5e08481428fa30444379c167028504ee09d8ab7137a1bcc54f80b7157a3c6c55487a390263b8c55e8a9f137a14a477c881b0dfa204c19d8e4d08d6394c0f687a2816f148455480b715111bce55b851b0a3a1a8c2778a89157a2aa478d88131dc61bcc3d486b70d0e1a0c54a856b15751ea613385a28f470e0c1d344e184c60d1205bc6010a861a741e88201102215fc244869f016e2aec34186b709be13d425d8a950f463b8c75840b78c02150c34e83d1040220442bf8411117622fc78c80b70d6e1a1c54a4201882212243e887d71dc63ca43d48505088e06ec25f40b787a2180420884890d921a742a186791c561eec3dc8c031e463cac3f984470882204477884bb017602dc1fb824704021384381875304593c6624484df09ea12ec54a87a31dc638aa783c2e105c609ec11c4f0589763cac3dc4ea382da04ba74cc27d06b938a604c80d28f1f17ac3c7465f9d4e04ba278c21d066104ee278851b153e2aa42448ab70a422af478d813b0102) (ReplayFast.packedGroup 6 0x1fe60758e6a88a300ec07980868893112422885d28dd30de43fc42d586fa09bc37442c985920b542e9509583ba3e1a849c4b9027d0a3e14380aa85130a242d4828ea123068c24d8a2583ee289427145598ab20ce2847c16909920512846c03702aa01141fc8f9ea117054408381af143604f2844c105033a056c24d9043a08604926b3c4551acd421e22b83da8963122c276868709613aae0fb8eab024942161fd84570bdd395607e8e54a10700e41f88eaea103023c05e507f89722eea5c1c0d9170541f60a78103027941ee7578727024941e65e4819716c941de01f803b055941d607480db170541ce0b18109026141c60ea82e4842707fc109506f973206545e4506ba0d61c02836c0df01ce2da2835c72302512e7601a8039173941a607782d1060d419e5b281a1173141961948cdea0c7011c0218b7c984302440674c11a0c630841218c10a0c709441238c049c930ffc72450618c661ea25c7cb9f09722e3a82fc195020a235282ec6590cc21aea82dc16b0dc122be09f88af09c504d60858134a0b3198432c86b8a0af035c757405982c6016282ac70f03ed38b632c8e2c99bf15142a58cdea0a711341ee504f82a204fa826c049008a2eca807c6610cda151c2a484dd08960f727ebc5b30a053d762a2854b04c2088a74dcc47093a318a741c44f1f8939262a38549098a0f7a44cc03d113133f60b686e08eeb019c3ba83c299f3204c71c834899eb15142a3807100de168a5d1ccf516da06845d14cf5834606945aa4c1f97d630b41d18c1e99e7167c31a490d8cc21964205890c8ad7198432c856a99bf097c1114b8d97de30bc1d18c249137099c1a248998216024c76b46e58a8a151c2bbc0830102168a26dc6931eb901560228055199908262db85bf05c101565c68b8b0092011c67a8ce3041215cc2bb80550d6e1ae4265900e84b317b47244209808e338c0248cf5171a2e2c12c82390056082402a84d31d06051a02ac68700a90ede0b48fd684b3012467a80850102096467c84cb07be00b40a34259808e338c12c825b1d350166084812e80ab0edc0248cf500aa08ac67940558dca330c0248cf509b6132c67c84b7076e011c671849d00aa226444d854d0672337c2a7831d19fa1ac46744055893a12dc004805500b20c6c09390438e521ecc27146e5876e1a2437248ef87620f3244dc00b00aa016427183c10aeb1e0c3d844db876e011c671804919ea1f5467e84db19f2226c0418085028e00ac08485750471226e26d8cf9009233d40238ce30faa33f444d904f028d226e1db804919ea00b4015810907be15d6661804919ea011c67185750caa1a241158685208633cc66f849d0a9e23ba26dc04919ea011c67187d519fa0edc0b4814702121a2411586b30d0a330c6798ce90672337c18e854f11350ede0238ce3009233d45c68b8b076e05a426583ff028e00b4806857707bd0ede1db8cdd008e338c0248cf5208e011c671804919ea2e345c584db005a00ac089823909a602141ef44db82ca011c671804919ea2e345c581470286134c0e7820919e208e412b825919ce0e7467443b7808e338c0248cf5171a2e2c82984d3209a15dc80683b70ce5134e26984db0ce5414e0238ce320a6012467a8209208e08e2829c25704b2339c1d18ce8a0a31d0c3918122a09b011c6718049209a33d2741c08301023a0a826c7d5209a413e0b386bea09b051c3ea802b0d7e412e12c8238a09304240b18146a08f15cc2bb86b68d1b080c10f44438d1a110a822c0f51cd5410e111833904c215ea820c31505020d7277cc57d1df215e281fc56504c2392281ec5e508fa03cc21b463181da22ea316c6310c5a174a81dc4890a0940e601582229f171a0c7c550378c16164431a503586c6078c1cd5033896210ac2574f8189163e0231ec5050df62064632463b8c7a16dc31d47498bca1d22382c5e50e0920462a18810a0631b7475c864ca05f1e8c7698edca05b00ac11a502b82ce0522814c8810dcd38f63488e3ca04f1a241878330a04b16042fb8edca047097418050219d9a16bc1a3501f85e20a2a76ec5db1db940762c6860b0c693f0e2fc837d1f85406e2bf82e70c4d40661e5856c9c7f15fc73d4a458be638fa10dc779043528ae19684ac911b07bc1c1877b1d99086e2ec90170a0e143c28686d70cea19ec5158a4b043629122cdc30f2031086e1e585eb0aca00fc10d888d09ea12ac256848f025a3b842cd50199c960cc40b68130a02f176436d459d9c463b322cdc5eb086210e472480f70b3a166c04350158b021542809ced10dcd3d762f68f5c9ed71b447b550118b4201a40434fd38d5e3f4a807c1670d661ab40a3900d822a044c339500b812203ac7358fc501961e2e209861d1ee91c7e00a800d087e02fc1e9878b0e3d402624e90078206049a21dc5b70b8a10d2217c43b0b7a10ca210c42f0842174a1b7c0e706de118a802c31505020d8a801c16b026108be2b3822e8eab1e2c3aa4e8d879a17ac74650018b7e174421b4fff834204927fecf550efe02ac1e182850a9a089a7fdc32902653fe624e83af07793fde1c0837914fd3fd61de87750e293fce2058409010a020c1a286890d6d3e560408f94802704f4009822c9fe30c1c13182650d7d3fbe20083e09fdb16dc2e284369eeb17cc7ba4feb8eea1ca22e6c08f0b993ec67d881310d12)))) (q (q (ReplayFast.packedGroup 6 0xc3c1ba519b8a9e0efa8ccc5091ee5465e1fb90caa2a714248a951958cba199435e51938c121f728bec17d22f944ee13782f10fda44ec8a54751845a1d44398517d890e45f28c8c37f05813d5e7ab8462a31f07bc0bd81a8a31b0bbc8ba518b811a037c0cb90549f4f3e9c09e5051820a055c82844a1806a00e425045618bd615821a5c17d06f209cc1a551898a06461e2d9834aa30b0f342175183804a04c20e4c1c903f946067ef81909ea31d7414642bf9d6a1f2415f862704523d428bfc6130d4a15ea100c3d1040220428bec4110a0545ee2de85d1055945e601f803b054945de0bc8181131d064e01481929edb104c21b4193805a064a349c6931ed945d61bf81ef0751070e0f780bb038545ce1bf81ef1ade34740cd8c9e8ec33b8c3b0517184c60c028b7c16d1fa145b613c830f06ce0d8a54ac367152945ae2088504885b107c21685d29f2b3e548ac45b78b6e17142185169880a0f3287fd0ff06c5459e2fe8626a2cb1a842bd4edf80523b7a89fc38b227d458e033879d08c5458610586850b1e157a8afc07f22bb020c0fe515b9c3a456607c81fc8613099418451578142024c21b51559fbe062a8a9c4870a05454607e8308a29f00a4066514d862a324c1b2514b8bb60a3281fc565207e087a8a4c27d07160d927dfc3830dd91f5e76a84890fae204a199c30f2292042c7258fbf06654526187859b0442020412f81310665451e050818aa28b179c31c514382ce051280dc61705ba406c2bd51418afe189a89fc27d114144f608481448aa7177433b8552a277065c1d450db8bfa436a730c47b1cc144e6286817b1db1401664990048deb1a7c37a5133900216bc8994c9d993a1d2a89bc2770bce174a891c40107b53c5e1778f168e7b181c05d873d1d99324e013802b03151dee30382ef0ef61bb23afc26b05d61b7c649875f101922064408ecca023167c808457587e215d2755c1571d5542460af9090a173054c85c413382da04ca721c6d11c8539960288e64a2130fe489151078bb2442286dc5d9220d286e0838a1aa15b037486d509d81be42b27afc08f21390abe0a882ae8e3f037438f464782123d7a2d5c5ab0c8d44d63099134a23f0fe488f511982b2446247dc04d11f5437606e90dc851f0384147509f81ba427a849c15521253ffe0ab8ffe9f8f035c7e34ff987d63fe2804c155201108be123822e9f93101c7e445958d421652624c5091891088e1308222863f097c18f4fd982de3f627fdc16d1ff520463008810a03b178c80e4fcd87fa3f327cdc50f1f353ece12e8fb28f1f1a143c746ef8d321bba3fbc14f0fed170e34c85c2826f05ac09b47db807a1f6a3e7c2630f9d1fe604887f8984305ac7e8405580860152477c3fb11dd03ae0758c208bdf0fec2f741e98b7607a22b7c3fb0add203e01f880ea26b1a9477c511186264442821c15b208544ce7288346874f07bc1d34f7986da3de2898ce4f1d993f062d285a91f81063e131818e865705b4370832b214d44be2af83cca25b0ff422583e0a257021404182350056051a894c04502aa119a893c08500fe0c043088308a24b03c42278ef583c23bd2111c55b04453ee6082815b033a3ee2891c25322430584233511f82c213a288ec0390f02119c00583bca23703d48784e2f9c5e118a88cc31d0251445e7aa90e6a22b008c1e651138362420272ac2651ca9027e050809f0ba5444618880309fb7080c7ed510f8c1e104c2f285d291f7059447d510d87de12642bac57507793a563688e948723186c1c886f4a2170b24650c0ef1941442617887a31da73b4c314510785de189a32dc65b0cc61aea882c3fd07b9440e0b581fc85c712b425586950f4d0b6e17185c705b544062908a8aa1ff16fc36a50eda1da10c278ccf19086d10ce21984370bd623ba87eced704560ec43398315006143ee40486690aa943e62a4854507991cf639e81c2a02b175c80a50f781da3bd239ec73d103143d625c8deca1e703cc878c0931cd543be2f282650c661f7c21850ed8be639ac2174dad842236b27eec14f1fb943ae26b8144a1730cfc85c813c9fbf04647ef50e9834e439e04590e69c7b17ac71e50e781ae02a22afc5eb0abd4396040807d03f9438e0ff822ca1c300e41f78eaea0ab415405450df87fe021a86ec08f213d436e0df909ea1b3079474150d787fa11341ed50d588ae07547e250d39d5e1ec427350d18d4215e2867c171068943360d681fc8e6b04fc39a87b309cd432e757874703ed0abe0ca81af03ed0a9615285bf055d1aae3558672a193071c80545758aea138a828d05103ed431e0cd90bca18b101c1e650c388020f7a2acc6890ab143060798e6aa17f038c05450bd811a02a250dc151035e286c09f50bb84ce021a85cc7690e653e1e0e28f86a16f022c06b80bea16b16642f18636a1670ffc1ed50b183c2402a857c2611cf942b67aa877f034a0ef400880a89fd301247f450ab8036008404350a98032007c04350a79d4e04c284bc1dd212d42960978ea11d4d428e35186a107bd0c7e18f8222826704cc190832b0ce542861938ea2812f0c9c3f04095812a025c2e950978992425a7f0c4071fc11a3615e80bc84ab0954346509f887e02fa84ec1bb056e02f284dc1bb0f8541ee01a907aa13300d40ad83f520f522ee0e6900a83bf077c45d4fd982163f6284bc1691f0d) (q (ReplayFast.packedGroup 6 0x8da925cbc3178a0a1c5ac4d1f9a3e2e4a924c07700e60c02923c4a7247d47568ea8550961317dc2fd8b08a48b096c15d52438a8a151c920c07f00fa168a91fc40521f10a5e2a2854b052e48f612e8220a47703b40fe52398b9216e420184369fff00347ff52378d7610347424f8d89de3e32538ca71132a04845904ca7a46e35e40cf8ca6a46f06640d28c948fe31fc469281a519091fc60d187f0a2e303e48b852358bb23ba23f8c1a7194d0d7e3f8835e9a4f08440908d26a46706841d552318bda163c7ea522f85d20bc4448522d89da1ada8dec327068943462cf85a1010d38461e88e109e2b183c028804b08263c52857c4110fad1cf62c890d0899700fc85743b787fe0edc265802d07b516762f08381237a0ba4135859d102e204c3ae86f9051a069436d455f8d0a163c2af438987121cf21d0c3a11bc9437e02890dea457059c84a4df19bd234e424e8df0a453142c090918ea44f3b0c2744faf8c0e200a36ac5f106d609e47d786d4a44b0e1c0bc876c888b10448f28445088d45ae244916aa39f1a6c7664ec58d3a3b122d5c4850d3616aa8c3c37d0d3612240be8505239e461a3b5c76b069938ee1be8803900648943228e3aa44b3b3431f8802a447176436b4f138bc209bc3b8880b0a1a05f436e8645069916be37d88190f7e3c941be85ae8af715f42bd83b522450a0618a828106c93bee04a80b28b3b181c7898efb0eee18fc2ce52219abe06d4677521f9dfe388c28084ff0b5a19247664ec58c023b128bac69920510ee6244869b077144ce20885008d270bbc8ba880c89e30d9c8b6830f0d2613c4522916e9caf024c01847738ca219241c287731cad3f0632886490c8616361be8fc10b1a44cc36b4de78d1200fc01e83348abf1a94309855f0af534de69b849f1bcd0a9e13c8367054d2616284850f1309084e02382129e1f1834787521d8ca2141277dc7a31df63c4a2efc5410bbd486e2ee9030a433174421852179b9a153c6d751b581de0b348da50f7838e43da90ac37d1101484e07480e305192ade77f8ab68bbf177c7205211870624c27ddc6050c0e28f27c1c2e71e9d3df61c08f7c9d8f3b1c3764e2b8a1238ac37d8f828b5f1bb437585af1f75483e1399192a41b143472f449182f222043258490a4171a6c4de52098bf21bb2818c4870a1240c2903c5811021080634e820085830b0442c4ef18092011c77852058bca3c0a898c6050dcd1fd689887f4a3ef10448fb41c386fe070a901c8090f92436a900c4f523ff1a1c35d51fd810602042d186be8abb1a142ae51fb8b3218ea2aec60d0d3e15728fcc1ef1af13c9e1ff83de8abb178c2cc90b51a2e157431a8f270d7122362fc82f1111942ee20590baa3ef18143eb477b87021dea8fac50d23c925b63768c4910250b1640487ea840f095c10382c504691d3e1c1896c8427090410940138e5e1d3c00951f3853a446a8f8c14902861a8c806461f8d06187a8f7cdd31a5e12746e651ed82d61e9a8f5c3a11bb947a63938126a3cf01ec09751e5891219328f1d183208947862a991df917238da515ce3d079628aa7a7c5e51e9d4776081907a9d933b2412a857a9e071b4478146538cf2194a8a6c281229942b604790ac9ebf036c7af471f87d21c7a8d8c69b23993bc634c8ef09ee317948d8467f8bbe19fa18fc6871ee10816102831ea1fb014487e51a98d4a46a28edc479086e10bc7f68415218a1c12877c5e50c6a43bc31c4e919652142c4c5468f8d1e3a422afcfdb0abd476616591b48bd317a48d34fa582063e928ebc273068d475645c86dc84b31a4412c51d18e4a3f72838c1d720e122be0aa88ae88c3118422046958d2a12ac25783c923a1474e10182228dc71a3c37145b18b6247328e8c12d010d3de62f88f78a39f3c9440d87710df6122476685ad0a09297e3028a5ea2fb142c8be51cd8c0a3b328e5c60723950a6e13b82de85230a4414d85d2a397181452146a788f218ea1e3c5eb1dc200c41e384308b1b3f0444045798c161a9c2c685789f4307847d0459b8bb21b7219bc2631d3909ee18783370216166a119c27b04653c1e16d825b1e0d3f5e0b38146869f05f47eb834e8477096c11d51c98fea393e7278ed49ed71a3c1b48f6aa38f17e476a51c582f20e1c67c8ecca32710448c951c38a1e3d2a778c5ff1de13f964058f4a8e130c343848fe4a38303b406651bf86fa1db289ec2d50ead0c8e19186729f0b058c89e4f7f870246f2705c2e91f091b2e0c08f7f09fd1b1e6a28e19093a382a2d5c6c70b55193e3658e390c9d46f63038ecca34711b48d18760a04317e42ec88808fe7167440046538a1e1b622d8ce4f0c9916ae2d586530fe63c9440a90208b5716c42d54f038c223c0a8ddcdf31bd6127469d51b98bc222028dbc08b01ae02aa89bc611226d46d612b8300a2eb1bf48ba51b39b5635140d08cba896b05f425a501b83de05e46bc47f1a0360d92327c64f0fe11d862f2846d1ed90b063b082c0a36311b48d7c413086946b6208818106f612d27d3c103029e3e9a8d5c1ef1ad9460604f9180a353184c2bc516785de459a8d3c041007e15921ecc57f07b141460ca90509ea317843d182e904d63d4440447dd8a86180420887dca34b18441cd51a38ff2116a8d0c7250f2d467e75c8e36a03709e41ba464f8b62193c1a342338466406a8cec36506c2) (ReplayFast.packedGroup 6 0x6ec0aa86f7212522a633690f90cb212bc2dc85c9086e03ec24b86950a8e2fec2b7804111f642ac043900f213e31a40cf8b5716ce2dac25c88a8a13f010c5e78b59179a2ea41f5803301ae055425c8bc9064e0cb45e38bc304963e3a34ac0410cda020c040806d00f605cc34a90f897f717242dc846b086d2e7e623854721f6311c2408bfb084a427c6258bcd01ba10ac627819d186a2e7c9239251189a43e41fa925508c606b42e68792a13f1204623852f0a662fec8de80dd07d245740d681d108c61e5c3c9872f14de437484f8bcf1752003484946958d2a42aa8aec0f324aa457487c525581e619b432c9103095d494e0799103202142ae3368659079212bc0b590ab025d2fee2128bfb18b546f62128c5a97f7151c21e856f0086037421f8bcd0856313c0ce8c35173e491c92890f9092e31341fa816b01e615142a391bd18a2494c615816109d21ec43c484690c42168c11f82611d5e00dc5fd525384ce42ac8505251a48e198432c840707922d2c35e523789ea48fa8eac6770bba47527c3c1651f0d46f62bf8d68a30713d425750df809a044416844818902311c336865921be100c21190f922af14c4257515197262fac0d38b5aa1bf1204623854717de437c87dc56f0a3638d286fd0df0cda19642978533095e43e4038923905a204445de50df8b92170405a845b0cc219b409c906121f248fc1f284dd0a5e38b46298c5b01ba10fc23187971d86318c0aa84b918d2138c2878af6a0c319b432c853320c142a6330865904ca235c0369158a0c314bc257505f88121af2808c66d0a8a152432c90332189120662380410b72491c08590110952417c830848122ae3b5a240cbe717d202d42e085c9009a014472b8bab08b612045f250618216404425485c90b7205ac0e58e6d086d417e29a8beea02343e404181308e6b055439a4ff38f5248027a8c3f509cd395e330866d009a014426e4c4382123b5a61ed1831cd530be01290028063012c01842d18a96152401d8e568577095c16682ba814f022c05341df85a2077a5bcc17109c10726079817103912c7e0768e7e91d305c48ac48cf84c60ac41bb8381060e03240ba48cd81ce07da464c2a10ff1084604880b283a72de40d781b116e905d671681d306ee17042e588cd1e7e232451d82e5119e151455a81750cde196482f82f7141e48f46008c3d0422296c1b9833500620d92466c1d306ee151c2a588cd047a23a451d48cd82ea074c1bb86610b82172c32c82dd1d121ae2464c8cb119e074c1bb85cb0cde3fdc1bf8365163e27020e9ce2d11923fcc6128c431d1205d45c688cf0cc217042e586590d7605cc8088abd24860bbc51d82df03a607f2464cc3d119238b455f48c982ea198432c86b920be18cc2bf8545156a19dc2ee82971e7e0b9c46488cd02ea310c6178c0118261de462d824b03fe202440686690dfa15441d483ef02ba039c3818753045a0ac41ca835312ce2f540cb8f5116e20a7450750118b8216e431c80fb2021417e0ba90598cc215142a38659246e1ae279fc5470a96095c11c4cdf99be013c2e085cb07163cfc66fc66f19bd414e076910296f32eac0dd8b78806300f42a585490132042c0184ff382ea4162184d24306113a262a3854b04b608e25ddcbaf1776159c5d948e99826494c621417591d205d45118e6589ea35a262ac51f0c8d294604180850689288e91f8d688d871b0c5f2491f87da0fac63046c397b6159c5f646378bba19dc87d8e368813151c2a5904a82eb102447485b91446170431b82970c6a03f413186611fe615146b4817514a23cf2204c40911d235a2204ca2311d217042dc86c3081218d2361c17518aa288c47485c10b72151c2a585490cb218d431b86c304c603f411c90ab215201a401890df123e304c2b38c5299bf2c7c8a44a239446337c1928c3c98ab23a46364b9d84c645425a5c32719f929466368c470a9e3002511ca230a8e152c131823911d2198433786670a8a19646b484f909de39946368c471802304c62985670a9e2d22511c8e90cc217042e585450b72151c2a48c6d188e3004612854f122e2d2c5a4862505e20bbc6b48c5b144629440ba8ff318aa3a2460982df0ace414c6294b1f830a061c76b48e9987a099c47486e50a8a151c3d4840b19ea490c3ef8b1f0f9e493258fc8e919ea490c13386e50fbe0d141938325063615142a387a908160f9435a854b0472300458f8c5b184a2e740748c6318262e940ad82f104252c7e4748cf52486099c37287df0d6a19b432b8e9b163d40d628986e09e3b2e9482f8bd491d31ad492a9061206a19842e085c90cda151c026804b00a2247c22d84dd11d23c744805035a4aa167c13386610cb240d446588d6a06b40d48de854524aa418435a854924b214fa8ded2550b3e099c74e82fb147540d613385cb0cde0ac492b807b24b646f481a835d24a140d62e5866f206a0e5292ec1e306c5496e92a90610d6a495c07c853f0a8a152492cc513218a3a6c54c5257a4aa41842cf82670b723a74716901100d205c461892570a262a6292bc6b50a8a152424b90c51d3549562e08f4ea0c315142a3840b20c1494e15a8c24a4a33fdc621524fa15239aa68fcd1f172306840cb8b90a47b15142a5923c856717242a285b90a920acc21b524d8b9216e421a4e9b9d362e925bbcba916ee06d45e0423784b6))) (q (ReplayFast.packedGroup 6 0x415216fc5cb0b820b9c16f85450a8e2dbc5a98b5f056e252c4a6858108f2253a4c6c47919e91f7e13387de915322a4060498193262604284898c930b12044be497597a6151c5e78bc3175200dc12680451f1e12dc25c8e35179925260268c42923f0fd42318f4709c5233e61583a3183522a60f6853e913315142a385a30c42234a413cc47018207b4212853e8f832d4c5b58b5716ce00c425c8b590f2706bc0bc477d81ca037c5b046f7923e31341fc8c508d2b057c0a88bb68a7b14f48268b89170a2dec5a98b7517020fe40af824d01be2ee22e6c049008e302a29ec03700662d7227bc1b117f113960738b828953318483f8c50890326147484179820e22ba060c0c102f22fba1eac2671d3905e6623852f02f10ace2a285490a2643120bcc17903aa2e2a0bccb8b0d2a48ea0bac44d0add030662385450a9205d406081790566431451142b3988e0acc1ea9061095205ac92384810cc215142a38ff31cc912062dc85c9086e03cc2a3843d0ade19842e085cb0c6a43bc31c9253009e395c426884103ae41c41e892011882233c41343d5880e198427b42d1829e3e92159cc4708060aca0bcc547087a15bc0208be5087e2f9c2018423084a43e45ad849721ce1c447618179248e2fa41f582d1175612e40aa84e485a302d402681091c42077432341798cda19648ab40c182ea311c060817917ca0b442a288ef0a8e38d4028866d0cb22f9c72484d717d22eac1fa83d5206622642e68bc087ab125c2e485b916b610dc87384a90e2247445c942d197ca151c225856e82f3311c0bc840321f20ace29e8e6482f3311c2a390fb016a17042e4854508b625d42e485c1016a116c2a28549188e05e486283d50566144c34a42b3988e101c2a285470b4620dc2bf85c90fbe114481e82b30a0e0b421eac0b50b82172c132825b1836302c16f82b7129105e605a85c10b9205e422d8c510b8215142dc8547090105e62a390fa818305d405a8c470b8217242a285b90a8e0f3c0bc83d5018214d422d8c59090325dc24089748a23198432c86bc8733053c8ee40c1879e101c06080d701b60e64212846516c1030620383cf01821c44873853d0733101c05a85c10b920e62060c407079e02d42e085c9018206b47e385110733116c5b4842b0d2a20dc228826504b60e6460e82b7181914462128b708183101c1e780b50a221bdc060808b0ef9030605a83cf0dee144420380c10e323d54054877d873214f633085450a8e196423c853d0f521aea1ccc4070b8217242e5845b16d210ac41b869512920e6422846f7880e01048544511880e010415892450a22303415b90a9183914461589245080e1094232851100662d7c15b8b6088cb15142a384648a2314441589245080e010c60286f7180e093c2a8853d181d1bde2e085450a8e1b0e7a787a88a231c9415b84790a2115461f591208a2315242a290c5092e101c33085470cb2168c3d48e8504c2305c5fa9119172e491c35d43d58a8a151c5f384030846109487c8b5b0066022c06b80a91f8e1c4438681ad14de030415883d5248a2f6c15b8bdd08cb18cc74243d58e4a1df424b804317da0fb42328be9248e2e4c7ee8bab07aa2f7c0ac825308cd0f562048bed07da0f3c36183d5096e40aa232c3ed008619b432c84df221212bc5ef906517b20934894864717550b468ea897a82f305d40bc83cf016a11742e485c108b615144ba8e2d12f619dc2ee854712ee17042dc86dd101219a42a8857f090105e61e783e902ea311c0bc82d10a0e172422e85b908ca10da240c5810c6a25e2232cc470a0e17241e785c1016a117422d83e901ba010c23284810d2a20dc41a866d0cb2460c9238bcf0792118c2288797047e119c894816117522f1c02c8327179112064b9896f0a1238cc4bd44658b920f3c2e080b508b620dc623889908ca40446b44465a46e311a168c5c90b8202d422e845b01ba010c2a285471782120486f8bab12ea25dc41b889905a22e4c080814f0a22101491f84971fba41ec393823f0b061e245f684650c42168a288cb930a0e19b432c84af17d2126c4b7448181ba2d6c0458f5701510e6612d82de82f30fa406e84630f2629bc86e90ad02f105fe079910282f3037404784630f2629bc06082b1035a1e5484d87c10f2e3b0c3928177016a11742e5866f02f205fc1b18bb1186630e41cc8fb90a3a3e145cc417f8a0e17242dc8437035a141c0bf80f30d2a07f20bfc1ad016a074c5f48fb9172601640848f8502c60c9c09884b717be125c0b084e282f306b428385c90b72491c91f8497086e14440bf848103a62e4c2648125205605e2240c0f302e607f20bcc15917bd05d605a8c470b8217242a2854709021bdc5e088a9084a2f9c06e842b17d606745f08b93248e2fa41fa85cd08b62f9421f84630f2629bc86e90ad035a05e40bd81d3158a2bec57e80591f0a0da428e81751d6e2c022e6c0dd016a151c2b78e35087a118c26b879303a61732454cbc10cc215142a4865916b6347c0cf924717d62f842548b4b218a1af237bc481173e311c29792390b9216e421b853d21f2125c2a38bfb0ade19b402180b50082196425788a900de08fc710810102121bdc5e78b59179a2ea41f5803301ae313e0aa8bb989723e3a37bc6f7033e2d5c5b38b6b037612e41f588ae8def010c6278b6d18be2ee401980d707d6) (q (ReplayFast.packedGroup 6 0xafc29e85d906da227215fc7510b1214f43108567057e21ca2c4c6750cf219dc1b588ec857f14f42c482eb04d617642fc803b00820e043d19107237223c4404845d0d2e22dc21d82be8b1304844414567824201cc01d803f00ee17cc13c830705510db61c2836c8a7b14f445e45658c161cf229ec5e50da601a21b6c2731f5d0d3e33c90308633160c48842c39de21622090c36d118a0c6416188bd063204842f485cd108e21d424b84c110023bfc7118e511d9e2274324864b109620ac1a788ac898319e4911436d863204841b6853c863321d418c867d0cf2159a18cc87306320f6671988c4863322b41ec831911650f66090868906d700fc0208564863321d428487a310023bfc2f487ff241620243e488a7113e0c6445e902511520f6445b431990ea142477f87ff113e00ec0208f7085970114869412191be048443942779c4a1bb2090c2770c3e21d4467867d0bd201d401e803b007e01dc1a283190596204c40d8e390dfa231444b85f106d620ac154889d02420b9c1be8f970752065c6424319858622f2165c27710ea17a401e803b0036007401f85f9118a225c36686831c5a17c41b5882b05520c6444e812106fa0c3469e8ef31d9a16ac16982cb116e1a5c453857d0ce6130435d461f8c3e141c46f88cf0f6a252445e85e90bf209dc71b88090f92177443a867d007600fc02085f3055222b4173921b0c52227c22e91ae8f6b0b0c439461f904a237c43988cf0c3e177446f88750cfa17a401d803f008209dc2f9842f0dae0aa421c845d10120b9c20987c90f6a17e431447b590ea19f4482921b0f69252e2fc86268c3f231430f894991be21ca30fc5f10c3d237e4678897105621d401e803f1a4d233e01f804111661a142b2c5eb0ac922a62fc8edc914b17940344399808a0e622c8c6a10b221ada43ac7511149216e3438f6e904f17e42ec90288f970b8467282da8f8301146e047b591be0b0c43a477d8a823cea2f4c7510bd11d4e2ea85dd0bb2469c48846719a4632940cd8d74896700f402086891bce19c425947518a261ed23a6cd6f19ae354a2f4c5e911951bde33c85d9206117a645288ad0c3601d4039801b00321bd4292838d031607f4415850b0dee17a4399c1ef10b517a601e85e9174d1bde0be817b10bd17a66bb852b0bd11a2e63d8d1b032e342a2f4cd75093a34122b3c8b30ace23121b5c36b0a7917361b38df88b0717ac34291a68acf1a2c2f4453d84ee17c483b4511a1ce10fc7ab44e5830a0c5c8a444a98066010c82b447b837e4202232cce51eee08d2201c38306f628fa15dc0dd21c10a5e36686d106e1033e1498a7a80bf017c29a80ce845f02b41dd82118b9216e421841ff853a0dd20c1d07516fe037460e40cf80be02b41dd85c90b7214bc21840918a262d2a02fc01717dd014e05683bb2499005e06f8017080603645a982bb16be41b409e8b6f00a62d9c2b380ad0a8a151c5b2829716ba153c55740178806039c00b84e5042230da00bc0d9002e017c5c080ad080604f45c4854b0a8a3ecc5bd854f0a8e3cfc5be8567155d017e225846480a711342324017a24a012c01d80911dae100c15d813d0a9615147d9805301aa19bc02f846b019e0ac43e5818308ca436408080ad0a8e2ea45d68baf17662eec0ff83af045e29e400b874c88cb151c2a491048307100c09e8c6c802f02b401c85450a8e07fc2a7801703062cea09ec40b08c9017e02f81ad1d05017e04880d500be113c067405f8122012c01d8ed708f6040402f813c88f7100c158809101660aec2a585451f66018439987531812438c5fb44098ea204f2201c0e518490fe67aa87231ffe02a2056cc47246e02b216fc3e91d5d0ace1f68eae815b311c05682b31ad1077e07781de844b06b437941438e023d540a14175835a40aa0b1c0ef1de9050e0cb90bc818310242e640ad815a19b432c8c471152100c87c84af092e03040a1803301be06940cb8c5f17a230ec0af8031012e2e1c616804302c6319c1fc82531e85058e06080ad034a19b432c8c471152100c87c84af032e2f4461d809703da119460f4143815a19b432c8c471152100c87c84af104e03045b6819916b22d9404b8b630a2211941d18b60815b19b432c8c471152100c87c84af104e02b40a18163131a05d474e905c82eb311c20180c108ca2d8413383a316c5058e41388a9188e100c05684651d12318c2a2854708f2168c3d4823f006603043be815f188e100c87c84970a8e058c0238f4307d611ac2b788ce82c730141d18c06828711f492140ad915211ec32c866120be058c631866d0cb2311c454840321f212bc24b8827018219842a380ad16de2d8416f83f9009602d40ba86bd0f823a741a08058815b304406088270efa318c0af8545188e22a4201866d0cb243e425784970082151c2a580330286403c71a86f70b9a1c040568f55050a02a48738089011a12a476b812b0216089492544a98a8a152c037804b044214f20b1cc63104e15142a38f3f129201340288e57109a21244208bbb095212e42c1816316cd25263368659188e22a420190f9095e198419b86bc82c73cfc0608c6302be311c45484030cda196487c84af092e209c2a3803301be050c8078e350dee173438080ad1eaa0a1405490e7247a023429e803112e9050e06080df02be311c020810902c625240a18089035a) (ReplayFast.packedGroup 6 0x3a8a001c5f70005017634384f500b71a7c35d40059c8a15a447f881111c5000e3e28e23000a000c02e805b0d3244c476a8f7f0dde170c1e987550459128645186790a1212843d0859a91130df476688131c721be436c86451c0521de01c85eb0d220f2c43b8de8900f14343cfc67909421e7c4038652910b38cc461488385e200cc01b828890ff184417b8f4e83f707e40fd808690fb204476d8c6490f717fc1e8892c90c72364431851d11f208044814877806600e401a83cb1c7a32d469f82a1065a40fc013802b23ce39d2250c487094121d634d85b090e7143436d8eb923c91e1e2ee8779117221c2132ccf304ca1e1a438c0370072219633b85548c070ae430140c782ce073c06340198032337a42fc01921a1157600c855c878f00641e3485580323daa425c0191cc1211e00c88fa90670064888418f8032063a415c01921f9209600c8e548feb006472147d1803230c23dac01911091e1e00c88d68e0f0064383447f803211fa3b9c0191e611dbe00c8ee08ebf006476b475b803239f2043c019010d1d4e368818c8ea3199435d473d80da07f2399c90911fa2384100891c8e0732c41438db08dd318348d246dd9d8e488a341ce87038206e46ab467d82aa12e421f891e8c9705f490642df80920b7a1fcc0df07f118ce0b78fb08aa301242a84213806e084a318c67d243518b634d87f48c3f1b2490745d78c1e175a1ecc04907b10aee02182ba8af717142bd44198c0e1dca100c601040100760a7801c863303c418c41db861e076a03ac41900e9180e06c91128bfb1a2479445fb8d123a52198c689066117c60e386308bd305b40b786be86671a2419945e7813e387a2f1c5e523b5175e20991a28bab43e474644618bf6118213dc68904f516ae2ed901e838705ec0e14593803210341328c6e82470714323401d8206048a003d11d0e2202a400380110039163614c911a85bf039c16f45839b420e7c6ed44398d463e02182c0190796123c1828ee1015e10e22b3c69b0b19158e6b281bb19f5150624585408ac3122c27682be8a83014402684ed0d461372180c74908e2099423685e50c1e104c3b0843101ea0eec0568eef1e060c0229ec45908aa174a27bc37306ea0d5419ac689066912ce2648f4488ef059c8f842079ce21164650403b8bca15943a5854703d2317481b803b040e114c316444d803242ea1ecc3ed00f1050e01981428783036427b40bf8e3a1e1c05f801107a50db62eb85d915650dae1d783e707810d1e01980e30e05097e12f832920723fea18cc44d01990c1e00c8e550c663872175c93b13ae143c4f342bf8d0e12ba152c3ef07ee381a13fc6a30d0e48b2139cd3b034232c20edc68906ce0cc209fc3a323d504861f883bc818f1f8c34491f08147076c3e84079806e3e7a03bc155027d01d613f80c7014501ce3b88f250df6203428185a70db501a600c8087031e099435c40418bc616647ea403f8032013460a403d8cf2142430191528077179430584770b2618d200ec03907de04ea00dc52107b500660908883003201a403c887280330484039803f00ea00f401d801b003201041c9801d10be20cc0fe818922e5007645e82ef06f20f64139801d0d121d4c03b86db0ef21b5c28386450cf2475c3b78e510f921ddc1d2833b096623d447685fd0ac50106292804080f300fc03c8379113901e601f889d0b0609ac17483d900ee1de44594077803a20044068e510dfa0d1c1d2830b0676379a020c2bf119500fe1ec86c5003a1a2415f812100ea01cc01e803b007e010403b8079061e392c6f3836706764924152889510fe21542f082e904d6242c286836b1e7a150433b86dd101220343ae87c923261bf4146828b11ca3dc449285fd246614f2152c01d0d1200f401f8e4b06ce0a9409082eb10e2187c91742eb854a0074344803d007e392c1b382e910e50a96292801d00e601d4344803d007e392c0fe812106ce492400d801910561ccc0c585e880d3179c7198068803b38cc090801d00ee187c2b082a50afe0bac490836d122616042f8891a85d70a942bf812100e601dc30f8307007e01041b6856705d621ec438887705de485a175c2a50afe0db4090807300ee187c183803f00820bac2ea888e85d70a942bf836d112e0c6417585fd04d619ec2b08683007601047f39107101220043af845d1d6a394446d843b23221ba443288d1071e1bd218cc567054a15fc1b6812100e601dc30f8307112e38cc01f8911245e0dd46d642a58c3e225c15285ab0ace21ec3ad83188b570a9444b8e330da6159c43e875b0b55159e090807300ee187c1838e330ace192a369d2031fcd0a96090861f0d06225c71988931122222433d85fb205e21c42b38371054917462e884348d9b19ec2cd46838a42158615f861f124a38cc4958121112a225c7f388090f92436c2bf807300ee0c1c01f80410d06158448b4683857e048444a8e3312563f9c40487c921b60bbc01f8041242d192e1b891788c4f1224281461f9c6622922f8c23522fd17a601e803b193112d61c282730969175691792168b9b175c1c086071e2e3b4477945ab8b06244a2b1c03f0082469c2b185d52281162646e81f6857f38cc15f88c48a7b175c01e80410c4e153c696436d807e01042b042a58be6176401d803f00820a948bd82e7087210d4283845d1da6166a15fc1211106))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc67ef86f0873f0e7c6e546f186b23e447e943ed834232a208dc5310a56046c41a86f10d9e13d446b8632854b0a9486583ed0ee9036e3af88a701b6228c865483582361b3c34f84f50dea170431946f791b206746b6411b8a4a3d14299852b0dee1fec71984f50a4a14847e2811a8ff723ec41a8d450332344a08dc1b502351bde29085330a5613d471987fb12ca25644ab86f712b9046e4a0893b126e1bdc49a40af815e046c14a48ff832a361a14ac5f3052a174a0e9c1d316ed23f66348bef03322f5247dc835032a068c6c84835906a35e247cc1a7191923de0cd8cb081b705440ae8d5a801f036c00748f59c2a350c0ce8d8c91e706ec6c348f199ee36340dd8d628ac7158c6c8406981ea01a2476c12f021a2312475cca9197a189465c48e59a5e351c3128d4291bf06c467848a59c2a37543128e1a893f3754697849f1b9906d645288df19aa06d46a748df836206bc66647fb8fe21fea45ac8b51afd1fee3fd8daa91bb46741b948db9a5e06546bf48d983460664685400f82a6003a2e8c5bf0ba1235e91f8210882f10bc01484171e310cbe0ca81a1191d0c4674b8311065d0e3e3678fdf071e46021e3cfdf078d046e337866d023523564198e9691a305bc7e8475f808a1d7a1f6c2a507da432a3fdc7fb1a22065c64148cf9916068468448cb9a3e2d6c5c88b55032a2d62462c7a706be0dc2156c5b90b960ab214fc293053e174a1c7c38f0315230e049810b032122f60cd8ca2912f17cc21b4861813a034a429c9af06fa27021f9c5f916110fb61f983ed1c09010e0248047008633823bace0d07ce38223afc049112d1d36430874c867316fc90c411b82361d7a12cc1bd1ad9095612a825906710a9607381f70e8a1d1c23382df05491d363a68853199e07046a4413b8072119c38880a9002204ea01bc0370a9e0fcc3ba48b999ce35fc0dd8d58916f42546bf48b59b3206bc6ac46838d0633c46d181b51ac122ce0ee84dc800f42fc00387110b0e1e041e148b1806a41aa451c0e7114515561f78554915b1c9c38990c68f3f012c3cf486190a621840dc81b7198922ae08390b8914f229c70b83ed1c1d229e1fb83e91c25035e45380d701c6037463840d79946035c66d48a781be039c06c8c72914b35e466e81bb1aad228e06c8cf6913f10f42f747338e6621b2449c1571125227602883fb010d225e0218cca8283040c0a04895808a313a449c15b029e3552448c15102be3402159c0490565223e16c8fda910b0ad415c8cbe90ef00e409d4871870a28ca432c3ef075e15520e7c1cf1cf2031a431cdb90486371a1b5cfeb06d5095e166825704691a2e5df868a90c335346b781b519a1214e42981bf036606f466348538e9a06c40d78cc8801f0adc007400d91aa127400680150aa9213e673843f1b9d2116125824f1b5d20e61f780068e071c0c6e443918c361bd21bcc30f12aa20e4332884507220de44a3484586fa259a41fc69b12b520e641c837b126120e6187895486430c843f048359b560674692483189123c148f2482983023bfc7288f331c4d208e3b78e8e903f122427f480384de200a191c689064520760858fa2900f0fbc07184630f2e1e543c08f551d1602a23f9c3f50e691f36129803502b23fa22adc0ed03aa421c22b914e8803014420083d4859f057c51242058ab60814339848b07650a4610182cf009e156c407876f05211f1e08891428e1312e408190428d8b1b143844567861a19ec2b34013956e200400947c58b5e461a3d0c3f509d11e7e07780868f0f17e452f47578826185422d425b809e096c04347559f122792237c47308de021a39bc6a10b451bbe25c87348c6f35fc6c686251b25163e350858e8bef05f4899458f8b1e3b222fac4791df90da6344830f06d243fa2e1c8130df2194a0f5c0eb03d50c4618882208ae319cc25583bb0159101e3f98652868b142c1c1922902f6487c39b42f580f60d1214dc26f1c75031606282f505350f5e2ff88888767101c1d983cc807f095c01f8e6307ae44aa273c15507d612e4273456981c6431a2aacff5217d10262a286850ce5004e36d86d90b4a18fc785400f8486004c38d80bd001a003c204455383a23e121a4c6510691128613785f905e244f48a543d38ae2399a180ce3508b5000e4428003115508b635184ef1a2d000e45a8003045a0c04487884f094214348ef4301845a0c0430083d30afe1c1430685530d3244c440b866909423c2c42244a1806e00e42ee8864860300dc01c84a10aa61a642ff8f0b108a20d42ee86770c6e485428383011061154e01b803910a624542868636894300dc01c80350a42149441a88d910c214342ee86770aaa463c39c87cc87a710f41e98787122a149443143d3806e1a6489888170cd2154c37f8844845b08b428683d30a2621da1e9c4a10b320f4c403881e894314343cf88f287a71a142ae87050e2e17d440388eb11ee1a74785422d8d0a213c40e85990aba406438b88531072482c41f40038bb2128400187c70eae20044388fe7000a2114441822c863f086418284aa845b208c5228828800b143436d4003916a12843438621007202b401a800500061b3c34f831f00ba1ea42038d411d4e42846f5400380061e1c48a4003800616044584005894239ec3e284a10afe000c002805d0d0e13d428983cb1c7a12ac256848f0652) (q (ReplayFast.packedGroup 6 0x2d14244850d082247d422288310f761ee437d8c031e463cac405844110223b1425f8e3707ee037412381551f6d136e2ec85c315190c362b3830d161618145738b431c9e1e6a186c21d0ace0fcc1868ac915be104453c887d0fae15fc2c0850b1cf62b42186c3f30d361b9c40b881310361d7479186fd1c723b8c34d837d230e44ec5a08b01144221f4903857f167e39ec26d8b1d061a29b22b3c21d0ace29e42ff8ed510263b8c4ec91f514e9276676a86ff1589264e28690ae8acf087434d85671512181455488038a1a22222b3c69b07e617643598567205219e433b8a910f1f2a9c5528e3f10f9159e34d8567114622222b3c6b315fa0df42b3829b1d6e29745088a4515f5087610e8aa315422a0c54d878d8a1a243a10ec21d157e2a3455e85d90b8721cc556421d843a29f42e18b0b16861e1e2d7879a8b871a6c2fc86e710263b8c8c38aaa843b08743c385c30bf23b544c988131dc61be48fa86531599170e5638acf0b8631923c3c78d0bf23b5440986f90f0d1e36563878d15b91e1e3bc90170a1a1e3c56d421d8f0e276434d837d13ae087458d8aff0c0a101a10ec5d90bf2220440186790cee285c10e8b1893b30df434d89d713b2319440986f91445087610e923094471de43c78aa493b32bfc2ec85f9242a19dc3c78afa93af1a6c286817d1ea51e1e3c3856714a90c162f9830493272b049058ac483d701640f547878d3614340be86b31c621e1a4c6caad151a2ad4286919f23e91e3634d86051e151dae286878d0ed525261a491888ed705f4286876b0b4e1402348c50d0912252432645eb8bd61a423b5c6d710023bfc0be850d0a0213fc2d986510ed525d617b90b492e718548b249498df63f924a0c4111d7e47921e2c48d07891a461e58691207d121606e8e2f0f850c36242830c89fb13f40cc85048f3705f48b545718cc215c2114c2291d891c2e242870a8d8b19ec36246b382fa2502340c6b312910c36340830c8b170fdc2c5879b08d1253e8378be0929b184417b914491ff34ec47f8da0924b0df467c86ec91b324441ba439f8df6202c80b40a1996224946fa4053886a014c1cf88d91fbe02822c1c5831bc9252668c8c9b033635aa2e2c0f50532493a252cd871b4223fc0cc8d3b094a37d22dec5bd0b8a18d24a0c50d239108261048f08927717647d649359122224c69146b1848a093c6db45718cb219bc33685708807100c4294319863200a486b46ab8d621aaa496cd7919ba06fc6d143a187423722495c103115d24864908df0924b06946d0430188660c02490cd370932126c69a42278532089a31ec4110c791fde25c87f68cc7198c255457b8d4215ea48ec6790cee19ec53145bb8bc216ea1c3c38714f9193e2fc8e4f0a090c36186864e923717e48e44911868624423b0c85f0d6d11b6236910f0ec2171c14991448f6f1edc8e64917a2da078c54a48858df6141220ac59f082911f62de85c50c71116e307846d08b611c221dc0b108fa10ea15bc8851a520adc660443b8bca10ea22dd10b08b50f5e34c83d685f70be417d8086922b0bf417f808692271be43f5443b887618e2488c341010d243e7728ee70db1242e2878f9b1c6e281a3ecc5dd22e916ee2ee8a06882b166488a885e85a710dc20a9184858f176478642b9858e0b4c2e942b5988a0ad415c8ce2837b16ec3ec81bd037e33323ecccd50382353a2ddccf11ac206ec6c4439f8b761f6209fc13f073d0fb61f68d2e873f0e7c6e347f78fee02fc39849098c8e1fc2482c1111f45240e7008d65038233ea41cc0e310711b762fc86dc8a230fa428847dd82da40d20c8c6c90fb90286050819087f306841fc48fb829e401a0a0c14f028122460ab889091d71a8c7c64491870e12420a1c0df02851446071851090571b444154287992a0a1c6bd458194f2160457148e58332065c5b6440386fe100a3a7c37b0e9d23663688f66915b038c45648a791b22292451c8a3114e143c2868aec91b323940d388ea8eaf0a8473a807d04411bde37b8d1b11b234e237bc6f71b3e06546c243018eae0c02113c25d044d0c468098628844f0c4411348f9833a23e2180c4131fda0c0421748db994e36ac65d81971b21235e46d8d9885d70bac285850d13b1233e1b9837105420cd245ecdf51a76068c6d048a791462bbc2858b00914725bc4bd850912e520d606e80e919cd18de47288a5033a18da3f8c7f123651dd61ba87908ebf0dcc3c840e181c2038c6e8427384e63682378ce3306e51ace4678197032a31e220bcd911a8a066c65d432f882e34341978d72882f105c197819718fd105e45e8d20823717ec0c640db81b6046c0b784f51fa10f1e9108da0822f35640db8dca81b7046c292818d02360f1c04984f50a5614c4292869f0d9e036c35988d722a9036e08d85250a6214ac1e380930d3e13d446b86cf01b61abc8aa40db82361494298852b078e045c68a85210a4a0f1c7e2811b0a5614c429990970c423b7c85991a900061e44760823f1bea368491080db034634ea08bc09309ea1a7c3678353022e3b7c0c586f5023216dc2049168878f1bc435984f909ea14ac29885250d3e046c3678c931dbe21a421788d7082e0f1c8b446f18a621bc42958fec8de3046c27a852b0a62149437886851dbe45a421746f18dea13d429985250d3e046c36786210d72063437890591719) (ReplayFast.packedGroup 6 0x30e55091cb0185064655084890d36064420881d7144e0c0c0f58a5313f6176c6328dc91846204c40d87bd1dc61bf4134850509fa05dc1d4837711b907ae244869b0322075c513841107023dfc409881b1dc61bf427e83a883af104454a916d06ee05dc3db4191863e245c50940c3a15e472c0ac8a9522da0ddc0bb862c807b006455f80191542006410c80b9018600f451c81910702122454584110a1646c44098ee30a0a067c0eb8489082246c44098ee30a0a05dc1ba919d03d632b414190c083230e0413c8489151611e42f284110a1646c44098ee30a0a067c0ce819103af2a5c0d4c4f503ae17d20c8c489082246c44098ee30a0a05dc1b0828103d607e44768c7d03fe03ac74f863b1a560adc30582368187086400c803d0186289c18183751b91056618f8a128187030c55d8411091231944098ee309fa1dec51c40c3914617cc5858a4311c2472c1828b0307020bbc2e68277160e0cec3509200807b086400c91cb215e2a2a00cc2190172064420383f300321434187914915f20e2c54a8a1d01862cdc0bb84110bc200f458b89010535030e0bb80a58822405c4008eff0a010066187914902ee0e2c54a86890032143405291f50df6202c71b81590c220e2c0d48a07123217840618229169106a6308838482b314341c58a95202e1fac51440a58a1a238c4738a15014a2c340ac86fb101638dc7cd830c82b3189c2079204814b178428682f10fd62024400880b101a1d743e48eff0e721bf431385b30b5a16ac1468edd0c52093405283f722c607d40d481590755064610c840707e62a3420c83cb143a143416285e1149209ac17484110d921d742ef81911ec22cbc8b08b3287972a348fa86fb101614341e587eb13f90f2e54691f50df6202c1e58a0e8833245c05c43cb8822143436485e10fa60f2c32187bb0c99101e10c84071546296c3488a8c880f08641f9c0130f1a2a0a1e5c7d30c82390210ccaab04322ab210dc4790bca10da10cc0b90432086c54284190ca62a4210dca850c0a245c203881710261f2437c8779043628645918e7b0afe166476e8b2684372a1448b840710261be43bc88170f92086c89f851309ea28ac552421b8d361de410d803b0f1d086655680b9150a111c1bb840710261be410c83750796075c0f18da10332361a10cca9b14aa181433d83f30b52101c40986f91e96141c7f391c30ef22a442208218888f2a6c5428c6510261be43bc844706ea4104329845f14d217ac530445f90261be436f8a04888f295463288130df21de433d8fe71e96470c36b85070b52111c519887f1551086610c887f2032292a223c381152211062f98c65102e3ad43028219193a1e3a1e5cf4b0fd627fa114c6c90c0208a218fc4892396290c76a838104d60ba440b881310361d7477186fd075213f42d3828d034a065c8e4421b863e167410d8a4c863f27e450f8a071c7e436a182c68709ea144c71e83cb063d08664838b3d16361a1471e83cb09ea086418284aa88332004711840798ca2a6a1f9c69b110102e671980b8843b1a2410e42f9996638040d38d3c846308c42cb9164843b244435d40b98a4602e2104c3811459004e34d850d0912004a05cc525043a02e41048abf05f229f2114c3d10a861224326844512821eec05a82691e4608a417242f9955605f43e28af70c0a10442d7921d12490826308820905f22b8456c8acb0a1a47d437d880b1c6e2b941c2c5990e090be653a83850a1a47dc539420984120be45518611151a47d437d8f13131a25d450742f984122ab214dc4f50c22179423c8f4f0bea33cc17c81fa84130a6c104434b82fa3f041be807318523ae44a44209950a2a6c1be91b110361bf434d86050c221db444481991f060ea205cc0b9041229f20f5c41109121a6c8d885b110263b8c28284fd02ee06740cf8d1d03d6327a104c0b9157e2aac0be820915ee291c20884190969082634d87871b86290a05cc21d0c4208241a58a3f15c22b6456586090a1a10448fa87bb0df6300c791880b1c6e2b942b685ef0aca29e41e888111d8a3da422082470172162a1a5c20906962b4c1c2c78d15850d2e1048fbb0696264c53a434b958a28f41c086ff1d7908261048aad0a1a05f472d834b14750c36582901915e108261048a9b053705f48df42098d36082430286b310e20a6c2038a9085371a1c27a859114661a6c1c28dc3154e3adc3c7420986fa275c54240c38e9608c42ca859109f61ed423f82fb0186082210ec525043909d674983e0843b087413a829b166e2ce456c8af916661764595850d02fa104401e8b170d0e13d42ec8411007a2c5c80b8809100219a477f85030906190c28984ab07760f2c80a8b2e853709d410e829b15ee2cd45988ad71e362ca4208817d102e204c3348ee30bee45f42828507162a120c321868709ea12ac1dd83cb202a2cb214dc275043a0a6c56a8ac315a61764775429b953e0fcc22f86990536111c3c6830d16210a6e2ec86990a8611843c68fc106fa0a6c75b86c514322c8c5228a6488c3200c579445f964a1e3457a444795d60c361be840684eb08740d6830d09b62d3c587892915d22d445a383d10c021a742a1848908221e6c3dd87b918063c8c79584470882118440884bb097e188c22f85852252187c0c8871b04ea02f226dc30d043a136c5868b4d07a2180434e8923124e))) (q (ReplayFast.packedGroup 6 0x15ac1f28031015a0eec6318e9b18a62e943848bbc815f09841984091921a11e43d4406783de2732029cbe902aa2eaa018c4fd00ce00c4295853d096900c603381d309fa19842e5866f0a8e152c32c86b70d76014c83280af0a06042c04b80310a7a125c18682ad0a5a191c825818b01ae022404883090c422f840568c3902be0fc483180ad00723d0c4698c0d04822ff2048d06301ae419405680390b8215142dc85470c7203fc3d4840107ca02445f28be917ba2eac6ca8894812330642b88695015a00e42338f430e220242057c6590cc21aec029816d0d6e074c2e5866f06c60c9c44d40538cc2196403384fd015a0eec33685b9088210dc465852d00a502465b5828f17fd019e05683bb015e019c27e80910a06144c09e40918cb2198435d806703a613f42e5866f06c6024409e4067815a0eec03380af8a5614c410840679c6613f4104813d0a5a172c0e9866f06c6196433086bb04160f2c32c86610d76151435b85470b8216e42e5866f06c60d9410586390f5215ac06083e519ea490c133854b015e45b419287f91cd6412c0c180250ae2019c0f386f280cf02b401c828100ce1ecc5de8c6309ce314a057c5c10b92199c1ba87e3015d082e2e085b9016603d43e7829d003e33cc46c42099c6613f409e842721be0a0432c86610d761adc13381d30b82172c33785b90a8e152c2a4820906ba0c34105911b0b1a3ab40ef8d71054e188467982f7073614748618be120c6017c0568039186e0bb46268bff170a303c120821685db017c0568385113212745c742a78a8a151c52887a8841713f409e80ad0412024c21390df0cc2196435b857f0d76074c2e085450b72151c31c85810f52490c372820b1eba399c26583e5063603041538b9317ca2fa422a8baa854f3064153866d0cc2137433785cb061a0d74140805f015a00e4176838d0a5210f423191630f2e090c3928c0f175e40245ca42ed8cde172c18685070502017c056854503de0cdc1768c6300720eec8dd8f42866f268c8f089a0854f02b45da8c4b18ae11545d0420989fa04f404984270cb2198435d86b703a617042a285b90a9647cc3ab863924861b9487882a71135074e2b685130cb215b4330852b0d761adc133852d0ace082427e8403097e41cc0b6813120ca2d2c01281010b0203d419b84010ec20f942c281d320d209622c2cc3917621bbc61a45818b82172c2dc8639248639ba201c567041213f44a78403053a1bc2201c56709fa253c71984028ae309241218bf28807198432c856d0a561adc2e0852d0b7218e467a86e50ace08242b284fd0b92199c1b980af0292147428d8fc50cc2196435b85c10a8e0e5c783840317c62f2c0ca8b9a8adb159c27e88fc827b19842e085450a8e196435b853f0d76102c09e86c2841313f42b384b50a56082446586610b72196435d856d1d763ce22b6c8cb0cb2198435d8b4b041112d625a8b5b17d6067c5e04567831a159628f80b88a7b199c21b850309ea15c2281c6610cb223448b786ba89fb02b41dd852f0a6a084226dc639248513460fc81fc85330a6481144bf804201b409841f583ea28ea25dc18d1f96228225ac8e517a206945ac44b183ba063222ad0091fd63fe210bc43f042d111e30685e508aa026c223445588aa183c227910b0c7112ae26c84d10bf5120e0f18f2081a303443a6447f97ae2fc40cc8c6a88c31ac4431445f925a06e40d98cd4888f174c29e88608883419c5f0443797464542210c62b0c5e179a12cc421086e09646a84437836e06cc6a544219b3a35740d78d82883333ac6ae81bb1b05087e013821e880f23e463d819f1a15003e481800e87e73dc42098e3508b50f2e5cb8bdd032a2f121c2c3f51e91061e12382b2830b06140c384b0840b0a6c21d820505510d861b888fe863f19743a8430da4ba0d72185cddf1a62069c65542f585ea37d2182c27914f50bd665881a71a750ba66c38d3b033a37d2162c42704e5065e0cb8670834734bc6cc81a31ba90ad615a8dcb1b6e0af467342b78d46196c26e429b8b7e222a007cd651b8a377c6ea800f19f508de2b98236806f093401b428191220a02135c26b192d066e657819b1b090a361468a910a1a2a5a146c50f0a162aaa141ca390a1a28ca140c893126a055467f41a18c4a11a20cbc1a11902065c68741a183420654648426b84d631dc0cb8d0684d706840ca8c8884d30fd47a1422987ea118c7a38f5083ff07fc6ec42199b3a360c0ca8d32841341e45f041ff99d635740078dba83f3147c06141f586fa08220c3c4ed09161a8c4598187105507ae6de8de3057a33b20ebc3f51f1d033e07a80cf0841066e0cd8d38835301f417a419182d642920c7c59b0afe19d435b41598912193a061ce33003100f627c818e8033148c2928019157e02e401e80190432030c550830f229205dc2448190818700645508019043202e401e838b04fa12240618159233a05dc0c8c63d1515056654584110a161a6c24486c918ca20544098ee30a0a05dc8a4830b0be629644638a970efa0c1455940c3843200648fb8a8a807b006410c80b9007a2afc0c880c30a0e142c0ac8b1508f2075c48b81eb035246720ebc4f510f1056651c8507122e0564208869b0912142c7bf88131dc614140bb81d683d711e42e38283200241147a741d788f22a5c0d484f5233a17d414190c12001) (q (ReplayFast.packedGroup 6 0xe7c42c40a5814a1574787857f136a204471b89ea814b405c05b40678026019c28385130a4205ec10287bf0e7e06b40528d15031a47e2052d101038628e2033c0130a26141c033851d0a42034401d811f035a029405b411f831e2a0a068c1ad031a14740bd822f01a218340648f4f07260bdc10b40d182f644cc37d880b0f7e1cec28e80d103de405c8c781ab1ae635d4589811f01c60e12068c69f035a080430d86f506ee02dc0bd91330df6202c20885d901a2192c53c42018402029451b422f8a4205ec0d68a83031e08bc1c980c8845f06b40c6887f042f0dcc8d5418f82f6207c37d880b202e2a22033c51d0a42019c0c78507040305ec1e5418f8a0e05ec89986fb101634540528f890aba38dc51a40a582f60292068c18f0401019e28380671f121574541817b103e1bec4058e37150d019e68a8a2f06fe05ec0d680d100ce3d92068c17b103e1efc37e918c8027034455582170026034410cc51f137d085e068830d0026144c283817b0a36081437d8819117e2a2a102d1331ee62bba0e9c59b1c6e3d2c3e98b3d14d613c450f40d180260c34283851f0a3603440e9822f0bca40dc11889e307ae271a0e9c0130a3e03440c6830d0d46144c0e9820506e20862102c00d03d21a8c34482050d7611dc12c41d383a60dc410b82a7123a0cdc1c186dc854f1a1435d8cfd054d085e0bd8d8683a7085c05b40d18026146c28f830d0a26141c068822f0bca08b481b81d3123a08c44e789e313c218143ec42318f1a1bfc78d89d083a7003411685e50d46144c344830f0bf6081435b86bb0fea124c1d982310b3e0d0c19281d3074e0bec7a7422f936e0d2c3c689d281a3004c28d851f061a1a8c2898507045e3e24116832b001a1b4419980d1084e48141ba87731ced0cce2f290370d463b7c1998a51079a0f74192849302221372199c5e5206e1afc2cf90c507ba0adc08883248657003436886a306361a24255830f0bf61adc35d8e8107660cac0f78da51b5234946ab84551b4d08c61878e77200a0cca117c231042e08bc22f42178d121aec1c1833b2412085c40d434b8bb23ba44d8430d861a2afa1a2c5e5206d0c3655680130a36147c2898507068a276c4ea830d0ca50d160bd8a991ee61bec4058652840b00340f485e50d461a2435b86bb0b3e0d0c488891501620812192d1471f4610d2186ceb90ffd08c60bd82c68027003400c8529002617940f484710c1e40dc06783f2802700642898507002606341188abf070e10044f342318a0e08c4186832513ca0cde9128adc864b141c192430d861a0cdc0bd8e5b1b6a2b3c9058ad4861b1244163817b069508c61868aac802700642838231002612d45558019088226fc0bd891b162a0d145334441968e2ce44fa8a711f7a05ec8c78f9309fd004e36880190a52141c00984410eaa117c4008e23238e48241c189dc888300344f48b45202e07bc4068da10dfa0dd48c6878b149d0c36186849c846300642948507099608c425a8441168e2ca44f38a210d362232220cabf137e05ec48d8aa0846300642838013155a08c43aa40138032141c26d80131f120cda009c0130881136e00c8507093a0064186c9c102f60c344008eff2332207c58b44cb801a1b4454a878b07350e1e1c385f9016d0e1e4df817b070e18b455044b59f1227c224ecf8913e512462fc82c724161acc0bd89c288bf166c366867914c111062ec85f91cba05ec4da443b9ec61bac33c88131226251221bc51f003109661b98258884f1b440d6894d22da0342200c1ef080235e2201c4910c7e19148e2440182f645dc56f43cba2663d040e1434b938a0d2c4ee435f996e1a0a12cc39704b10346006839b06be197418f84770352034210cc397070609648398218874f171c374919c86cb17e4763901686c3042c7d043378026277a192c93b24120df453a430d8bb20012184c00d02da394c35542ff9dda251a176ceb10d0508c680b8231055b200471191c713690a9e0c6836084eb0df44aa4241a39e256a118d017045f2004711820a842f1bf41d342138e9e0df449942118cf24082105c383241108262fc860512f1074e1cd88dc83430ddc22f418387ee068207fc76304e903a617f843a8183185c118400787de001a056c15f0b11024606e867c80bf069c403400d80be14d4006405f815a0eec108852f001b0034298822f0a560032029c1e72055003633086590d76003433085450a8e196404886b6801b198432c800d0d75005e62a9048801b02b41dd85c90b7210d4006816d0cc2196435b853f002e014c2898c3c80a7003429f86610cb21adc3ee8e890636419407482850a2641cc02f80531802084c60940178b8216e407a84da801b00346b485c10a8a16e42a3818321be005c2c6863901fe1ea200bc0c10cda02b41dd86570cde39cc00b418397de02b478e8c6280a71a5402940e9815a0fbc1f88c56806312647ac400d815a318c1f88031015a318c62d8ba5001a2dc2060ce330cb2198435d80c1015a0eec2e485b9041610d200bc031015a00e41dd854518c63a6c5f78c01174a0fc40ad8953107625fc00b820f1e85030632c86610d761adc01885c10a8a16e42a386390f520f942b580c103060c6c19383251d1202b41dd8c631d36316c6128ba502b603a42b888b0830717042dc86390cc2196435b82a70d7504f67c4893e81ff) (ReplayFast.packedGroup 6 0x3d439e402388f2008c28984f50bea086c23e80f90086149473f805c808711e401185130bca3db471980430a8214a400c882e808711e4011851309ea3fb42f28f6d0bea1a1c01e859f0b4207ec10286a30a51008e01e85991c66178c13b80230a5e11e400984bf105e11e402580d7009a0a0478a862103f214a443484b704b9008e23c8345007a013c11d82770b32178c2cf80030bca38cc0f486210d3e183429287af0a3a148404d852f07c2035c021801307260134011802100da12fc4348281092a096444d882f032e0cbc135868107ea09147a6404f84ee00f42cc85e30afe11e41a28e3310fe013c34f85250a3a3bb4290852f031a0dcc00984bf0e661a2c2dd8957107a0d3c421404f8c223d3c13b803d0b32178c23c85e51c6607a4310818f0a5e004c026804b0046008402784bf0502035c86285d1086a0b942078377070e07ac0cb832f03f20e1425b852884ef00f42cc852b0bc501be7198619007a16642bf8479068a0a6c0378841109a20dc42b865110f509760cb8385065d07ae4288843107a38ac42b40b390de3adc433407188f217942db86f705923d3a037c85110822134424883d106e19dc1ca4013802614fa020ce330fa21ed4009403d80821a9c23c85bd07ba086c07a85e5086218d4308806f00e23f5401e80b305fa1ed45bc86be8167449c1eb84f5079a00a4860407181ea0a6201ec4790d4e179431a86110b7a0f7410d80f500de1a2401e8665086201c4059829d0052449c1eb84f5225d00f635b803d0d7101c63448717008201bc23c83450d4e179431a86111cc61d242de83dd086215bc10d80f501d63c3c71981e90662098c8b88e7f12221ed400c8879128e0f248b682a703ea07ac6f0898513020f44451406f80821a9c23c85bd07ba086c07a85e5086218d430882e71e1e38cc038802300de3f541e684f50d7e0cec2a08e7f0032251c13b885680df01b403780710b89010635384790b7a0f7410d85e5086214fc27d84f509f20974037802322d21714020425d8d4e11e41ee853f09f613e448a85bd0436179421884f501ea1ed412e8fd5079a00a482243dd8a561afc1ee806d02e20ee21eec52b0d7e1a9c1ee87170d1213821eec4790a26141c2f286350c221d247878e3307e60f7400c852887e714ac289874908f23c3c719852f0a52004c00c884110ae20f4905884287bb262c4a3899512f6263c7de838110e90f5e35f91710a7d0d2624d84e284cb13bc06d401b8a3a006a102ce9f0a6a099431a40a58a5e14ac0524143840a052a069ce5103020dec1a48828813b17e42ed826f09420bc43f685ab074a18a41d4824b07ee05740a1409b8136027406943cb8d461a1c24580d0872b150c34e870b10210c8e16d81f59fee07d2153c917054e0e5205fc0dd087e02fa155d0b31bd90a6e29583b881d317940f4863b053647ec35a86a910be1d7c05880e905560aa41d9832306e109de303838104ed027604e811e8773145c05243a7804a1bca1c7c3f90f59003600684aa870f003421040cf801a033a14ac00d0529064600681908697003432f4343801a11b214fc00d053d0ae600682b88237003408d4337801a0e3a199c00d10450c8e0068322839f00340e74291801a0a42063c00d018d0cae0068476840f00341034325801a10b2186c00d21910bee006843885ef003431942c9801a3bea160c00d23e1027e006809e854f003489b4259801a17ea04ac00d012908c60068448845f0034164422d801a42c210bc00d1175084e00690a682670034099420b801a134a104c00d1f010816006900c8403003480541c3801a3dd20d5c00d1d4d04f60068e80823f00342e940d1801a19ca052c52d0025019e0bd91328027004c4ae801312ca019c29285070a26004c03380d10a421474052895710b21bec4058f7a81a3019c00985210a4a144c4ac869f05fe255c318834f0b52176409e860d019215747a78377127a0b9c16040a5926e25bc4be896906f610442448181235a16a472f40678026259400980d1023e029428389bd0d32019c2f281e9206e063c53c89770b5e2162033d20b00ce08240d5896d0a3e084a033c5230a36019c49c40a580260344052811e8357262491a8970814b1b4405285e5206e063c4de86970d32345c4bb86311321063e28985230a3600ea052c50724163124409818f04121bb4052851f242102966248813241626247df80a4831f148c28d8939041604f208fc5130a0e047c4b48fc10d96243c49b852312dd047e2898507023e16942d385d90bba1f5c4c1897f045a25f208fcee912de146c291897d126e1a6c1dc83830cf619dc21d895309e225fa068c01312cd02962ec920b12723ba4291897080cf121c90586cb12d500ee00685e50a5200ec209910f0c1e11c422d901d019e23bc2e8403b801a179429483f30c1e033c23840138076004c29289b7002600ec0338525031a406c53a40678026149401d8aab007626dc009803b001a147429086cf0a0e34545428a9b146607bc05d80671f1217947879037088e3fbc55383d119b1019e34990168077004c033803b0a4a26fa01dc0130a4a00ec03380130a2614844d989b110b20d3c37d85d9101602dc3068f4f019215741c982f7121500ee009852500ce004c28985070a42147468a89b3136221643dd86fb1e46202c052803b0abe034471b89ec81a3)))) (q (q (ReplayFast.packedGroup 6 0x32a402f80f18a5e3752027c5351ba201dc697814f020603a41f78039008a20d423191630f2e1e5411f87250f0223ec1e183bd0636083c0088daf1ffa013a074c43d21ee339c2978dd5017f02fc027cca900de013a05fc1a71f3243a203bc5351ba20eec022816b1842042c8f684970d1214bc29981cb05c6374c460881d192612340aa8fa11952339c41a80911b9e01dc21e83db00fe440a03bc3ef0072118c8b187970f2a08fc3c08f55078646dc2a6820d050a08846d740719b3201dc29880711ba603c46e640719b32054406b807b1baa14c46e9849907e201c467380d903ee1d147618f5880e314c46e98d99184e44942278d7f00e21e4c65484b7097203ac6e7912d07fa185c22981c30ff101de6cc80a71b32035c6e880e72115007624b90731ab203dc6e98dd5096e146c28f801d1ba214fc1fa80e91842373c6bf810700ee1cb43988f55017e339c8e08fc50112045665480e10227067c05440f7835a03dc3238d5881ef01ec6cc8c21035a04e445c851b185e4702074c5351ba20fd426b8d59096e375407b80e91a5d03de24d892a81d314d46e883f509ae356426784d50a3e12dc613816b00c635fc0bc849720b61354344821280c7046c8f6401d8a3e146c25b85351b32035c00e80630136356450d80a6803b14d46cc807b1baa03a46548fc5003a339c69780d9212103a629a80e91b31007606b801d1f8a35fc67380d91436005c6ac40f181e203a603880a7803a35fa038cdd502be01ec06b80df03ee1d0c0388dcd0e461d043958fb91a5e005c6ac81071436424c25b8dcf012f112c2f7407187e2126484e401d81d2029c08a80e901ae044c0538117012e028c6ac807b00e200743918743119a14c46e8409780f624bc1d080971a5e03dc9158fa71ab1045e053811301d2035c03d909703c614c40f08d591ba2339c0a888cd0e863d5439190e7003a32a46978fd91186025c190833906b9045669784f522dd03de3448c27096e0b446ac80a3098613346e5837901a1029e05381151ab2374c0af811301d2035c03d81e303c2339c06c81f70e861c8c00e8d2f012e0e82053c1151ab2374c0af811301d2035c03d81ed104214fc8928ce701b207dc3a187471eaa1c8c00e8d2f02da025c3ed8daf211a375c22680f719521c0c05341159ba6044c07480d700f6309c051922b1b9612dc08a868906f2082c6e783eb0656374c06b807b03b2339c06c80ac822b07744974113863603a40898d59022204542778fd6822b03a40898d590fc234bc06b8dd500f6374c24d922b0ac2077449b411381d21f84697807b20fa34bc0ab80d71baa01ec396872b0e461d047ee88cd093637442988dd281e3109465440e9827e07b43c88f2103c604fa06bc1ed034637540cc8d7f1b92025c0d28ca9027e0d4c46140cf9fc200bc111407b83da01ec45a811709063722066c201195102ce22b84c50bdd01ee0d680b11ba602cc25b84d71b9e191c697803501960fac024807100f6434a065c0e701be03646e88ca921b2339a03dc0b10166136403d8dc708c2094c4228dd70ab21aea03dc07b044902ce03d81ad0295026e1f883eb1b9a373c1d88fcc80f702c40d6807103da00b401281010212044446b8d7f036206cc6738dcb013602cc22c844f08ae37446e78049019a40ac0a48d2f1ba6309c041807b01960b6416b84612132125c2ea91ee819b374c21e84b7045102ce0888d7f0362339c0f6810911ae34bc08a81130202009401680b11ba606b461380cd00fe01ec0788dd107ea052425b84d92086125c8f78409079902c60d684b28137035407380cd089e3742038c15102ae35643238d2e80df01bc29a8dd080df02040b2817302d605c40a680f31ba634bc037849b23de10ac6ea406f87ea20d46e38d5900d236bc03788fb0636372473a82a1043d01be39487b30f4101a60818fe3063a47a2027c1cb1cd9010e0a781030732049411f8729113a1ecc7ac8dcc8083099c3ad403d8936024201dc5e1069d008e01d851f00760104011803d0b3e16842cc857f08f20d1471981e9003201c426f84fb09ea1aa435786b50086013c3da81fb00d202c47a7806f0b6e0ecc07482590ee901c623c8043009e07ec009404f909a20dc42b887d108100ee0f48023008200ec351852900871794209860f08e2025414f9044807700ec02180710916013a038c02303d2080401d8043008200f42cc8479068a38cc0388013009a007c028806b10d20adc735894d00da013444d839b22da1d340fa886d016621aa038c03b0086008c01e859f08f20d142f280f30a5e146c03884311b2e07f473f81650cb61fba038c5990ade10541d981650fdd00ee020847903d201c4289803a80e3179423c8345100a07a403883430bad01c60208528809f008c01e81e90d0e480418490328087008c01e859f09f61abc2778041008601a42388528808701042778f150a51010623c803d0b42008c3068f4f01ea010c020806d0d3e14942cf81e9249e21a406782930a7e0c9427a82f700e220ba021c69f0f5e18347a7802301ea07a42f280950a421474292803d0b3215fc23c83451c6614bc299817f0086081432e86871cd60b244a68293053e0e4c192840f06c605dc02788a30d8e2a02027c09b009e2484547404f809e40ea04dc9211521013e3dd86fb1e46202c4088ab912c22abc1468e368087) (q (ReplayFast.packedGroup 6 0x6962ed82f112961f9471192088347176c178894b0fca388c7be8946832f039c8cb41958a4a24c207ec14701fa14fa0c7c53b028d06062bf88ea823f123c18b80d0819709f4272838b0c2e08cc065811e82db03cc73f416782f6143440f40718c420bc403840c58c3a0312026c5f90099052e351812d825a09fa0a4c09f066d04b624586870d820c242b0409d8d12144c256812d078a006c03f8474803f007c04e409b803e026a009c01f0025029600f80a4828f007c1dc4145803e0a6a09fc01f043904e600f88d48267007c199411d803e11ba08dc01f0fbd045e00f8592822b007c18340f7803e0f52078c01f10a903a600f884a81c3007c41940d7803e1142069c01f1049033600f87068197007c3b74087803e3a72036c01f010d01ae1829000804311ac294401f803e008442e404b858a22f2010c1f9105d007e035801f004206b40c5804a80d701b403590cc817f17e418840a785720e6a00ec1530039013616a87e51151012e026804b03690276344883301a1026e297829a811310440c080d306f6200461492230ee2190c44240859cee0e5a03dc38314fd01de6d188df1b1101d604a807480e30c0c003406f89da036a031c5f906fa027476e405f8332286a028c6550cc5013e1b58124803b09143e04017892e04c2003c0071ab2005c00e8dd302be36640ad804f1a5d007600b80071ab2309c2998d9902ba055c6e38d2f0212007400b85331b32001c6ac81571a5e04240a68146803b13ac26684c30265005e00e80511b32029c00b8dd30a6200740288d9901ae01ec00b8dd3000e35646e880e7231623342648ca90e821d0c3a38a6f0efe1e2402f843d00c6079c0f28dcb19ce213c23d90b30bde0ac415e802f075a37346db82bb07de0efc11b84690b0e375a031c43d02d205147e2802d2166213a02fc01d00a2366406b807b1ba223343a08a6f231632a407380071ab2309c3e18ce703ca0802028c01700bd013e0e88646802f001c6ac804f002e34ba027c4df003a37540038d59023a126c028816700c6366429f81a300f6032c04d8eab212204140274063800e35640288167003a375429a81d11ba20fd40318d7f00e24222031c5351ba2001c6ac81d100a200746ea849b0f8e01bc28d808480a300746ea80511f7235fc03b8062810b43dc41a4077800e00446ac406f800e35647c384b7038a0594088853521d6146c6e890f7109e247a031c01d1baa126c08e84df000e35646cc853f0346032c04d8063244e1d12028c11d003a001c6ac87230e8601446cc81a30196018a028cdc700a232a400e8dd509361ca43d9911f1bae1c9c0038d5902ca03cc03780770816211c12d823f1b6e011c84184251b9901de0038d5902ca00746ea87290f6637441fa81d1069201c625b814880df014465480071ab2309c29a8dd1042e20d2028c7230e86014403880df00dd01c600e8dd5034e018c037c5351b31018e03d81f680a31ca43d987270e26137c00e8dd5000e35646e8853f07ea05941a48569009f12dc45b401d803a14ac6e9401d800e356402684df0a5e0ee2008c111038a3c7a003c00700e200442968dd0802300746e983f5009e339c00880071b3201ec03883b900a212fc6e7849709721c7c457404f800e01c4025829a8023001c6cc80e702a201ec697801107da010e0fb87410e5641f2008c0111ba60076003852b00e1004669780071b32039c03d8071184e137c1fa80111afe08b41dc8ce700a2373c42787f68023137c697810301ce01ec15781950e82286c7558a6f096e12e48f780631b9d001e29785351ba2309c003883501c2075406640078a6a013c6ea85331ba6010c69780071ba235fc0088dcf00de007403b8ca9033e023405487111d86139a03bc49702d603cc09b8c3d1ef21202037c3f502aa35fc0838139115e06b445c83f509c61eb47aa891f087a3f1404240118a6a013c6ea85331ba6010c6978007002237346e883f51afe041c09c806f00ee22bc0d688b908ae4354042d1c119520224089407787f60ec46e983f51afe007484383db19ce22e421e848480df14d40278dd50a66374c0218d2f000e00446e68dd107ea05546bf87110e1a3b0c53784e3003a018a008cdd107ea05546bf81070272126488688af09c600441d788b90f5a373c86a8f550229001e6e883f502aa35fc25b84b91b9e01bc65480e1033e0234054870d0e2a29bc3ce806308c611a46e6843d0932155400383ad2246375a037c4b91b9e35fc09c80f321aa339c41a88b90972373c25b83f502aa05ac0228485087a17bc6e6849900de1d6c6eb80371b5e01dc12982471b8e36dc194825520b501de0228155007209a2014c029076a43b2037c085047e0f6c1d688768087375403b804f1afe37540ce814f020e14d46e881250e4e1c4c2998dd307ea410c25c8dcf0ad232a407990d5106a01bc0214063a10a17bc6738835087a426a027c52f0a6a37440788ce701d2013c6e680bf1a5e30847ec84a31ba621e40318edf0122373c1fd90a2817f14bc6ea80f119ce03a40a78103017d03c607485351ba2309c07681c7061a43dc654843d22060384697814f020603dc6e783e901e2069c23191a1024903de22b90f681d3125c6108d2f0a5e375403bc49b00bf14cc6e9404f877601dc02791ef0a72127a027c0771a5e040c0a785351ba2309c074804f061a) (ReplayFast.packedGroup 6 0x1a341588dc91b7e098c8168fd6815b07944984057816237b40048da101ca032c6ed815d017e37cc055810908ae079484283191f8a3e146f591bb1bde32c40568057107104260588ded017e37cc0558da10012039402a9049015902fe6d08ddb02ba02c46f6800901ca032c84b8d87017e07dc3a08a6f01d633bc077c7c3087a0eda075c3ff03ca421c016908e817f425c6c383ff001236840d681b1211e02fc67740b181d602c408b8ddb01d6425c6c381091a7636840ab816901ca032c82881f7110e1d043a28a6f0f9a14c46fb8def081a098486e806d074633bc0778dc8822f03ac84b8d87021234ec6d08157006a05a400480e5019605d40fb87410e8e29bc29886b51bde37dc86e82df030e0944677823f1b7e37243cf82cd22550426004904881d700248248df307d636840af8049001203940658d3b015a48ac6c3817503ee1d0c3918fb90199011e6ed824b008d02b66f98d3b015a039e24d80cd828e37d2056cda1006a376c1d18dc902be3d0c6ed8245049636fc6d882031d5a160a004cda101ca032c25b84c909ae37cc6f6815f07d6315469d80ad1bb603340738cb1074600246e480eb1be9011e0238db081d734ec6f983eb187e03ac8dd8423085210746f7851119de08bc10340eb82be0e3c27140e7815a315426484d71bda368407280cb1bb634ec6f983eb1b42057c25b80091bea039c21591ba819b02b406640e7a0860b3c0808105035a3e8c6c340ad899237cc26b8ded07d6368425b80e5019602b406584b70992135c6f68df307d631540a38d3b1be637d424d904302021bca072c0e701be03646f78cb121b233ba066c1e70b05032e065864700b207740f38f5b0ac9032e47f827303ba2412063d0491a7502ae1fa81291f9a37ba03ccc3f01ce039406c8def1b9233bc3fc85f308360a4c118822f01d5011e6ed8c3f048a093c1298dbf1b9237dc148802d025501060248055210a37b201fc1991fa2361a00bc145117900060b880f90f0600046fb80410236045c6f68deb1be6032c24c800b8a5e37d2000c7830e3a37bc65880e3187e03341f2817104c600046d88149007e37cc69d908d1abe042406381231bca361c0058deb07f637b48568cef039a1bca005c7830a9e005c1e14001996237bc0668263001601e4000400b8f061c4c38e8def1962038c06683e502e237b402384051bd60ebc06583bf092e153412f8d3b218e002a023cded04c6011c69d807986523bda023cdf30e3a37bc65880e3006605c40ad82b3030e36fc1018ead1bca01e4005cd870016011a03cc7130e3a32c447b8ea5215a0a148da8cee808f45640d681c7216e33ba005c43d087e43dc67740018f061c4c0718d3b07ca0ffc1fd8df31bd646ec0ad800107860484055854d00160a14841880f048e36fa01fc78301c603341f280f9049a05246f9815b211a12a403c83d91abe33bc0238ded1b7e0b3401f414987ca0ffc2028ded1bd60ebc8cd412ba3a63f84148831302563a5a094c3eb07e237b41d88dea81e322b47e740cb875e0f9c1de40ad835a02b2004c03509360d2482187ad0f6200243918eaf067a04a205fc02d210d01c63678689152a05248b640638a6e063a026cfe710021be4711804c80c317e4031895506fa3b3441f807100c2255a038c06312aa0df46d940638076250c02686f91dc63df44a3806312ae22fc498838b12ba2a5489884111c8e254432485050a0e3f9c0bb86d512c9018e0e185f900c33efc2938930809b013413a9208809b01342fc8fbf126101362fc8ed512b61f9c02691310365013601d89430da217e434b869912c2149c4ab8db30702251c7c585f312ca1764065403b8076204c0c2403b8076070c03186f90f46190c3ac88830ef23f9c02680bf00e21a6c2ed82f10bf2205c40a881b0f923cac37e8ecb105a01840788f2f075503c617885db009a02fc03180710d361d6437c8fe70ef2220c40d86fd0bf2205c3e48ecb105a018440a8f2b0f46190c0af8151097901860788061049a094c1458289075609c4054870f119903c61fb819707560cfc3b287670ed239a4757834724260a24136821480e300ec4ad40638076256c14280711c66018c13e80bf12620e2c142898f233a05dc0ac84110a4625ea031c0f1030a205c409875d0f9238e403141a3850a01c20c2c03b038503c601d87771c46070a05fc03b0bf20e0c05f87771c46090205fc383007638cc05f898b009a15fc41f9021042219dc4be8e7b130d02fe719804d12ca0e0c2fc91cf10261be440b8f230eba176c178869b017e0fdc7f3877907520e9444181f103e6094c19f87670f320b0c757403b8a36255c01d894701e2147c49840f1917e3acc705403b807624c445f88170eba1f244098e3910361bf403186f9009a15fc36888eb12ca1b7c7da895112b20c3c17d4063905a018c4aa403b8bb600ec4aa826f1f8610444ae403b87160a14026857f01e223ac1ba8e99007613bc8ca403b871603c4142804d0afe23ac13e919d09ca3a8c0c2895d12ca00ec4ac40f18d461b442ed830f05f603c44ae8959069e2592026c5db05e20a144a5804d0fd21f9c3f287851dc61be471181a3034a25544ae91311c8e1044324863f0d32141c28287a312c205dc4b2861706d2163c4a8867f12bd06962ed82f112961f9471181a5070624c40d981c3a38e256a0d9c52712ad))) (q (q (ReplayFast.packedGroup 6 0x37da012c5331b4200246af81af1b0e000c6f783c707d20fbc6f680b31bd5007e12182491b7e223c6d84015800230fc0274003801244941e34001800237bc29a80028003000400a8d87003e035400180f9000e03b467780f3196200cc0128df307ea00b421e807f087e37b41ed802f0012357c0dd807d006242047af82b1046a36fa018c003003e03cc65880151b0e00c438c402d8012357c0dd810721361c6c3979129212609441218ded1bee1f546df401f803e00962998002803f026c6f983f50012357c0aa80151b0e37d400f8cb1033e038c85e87111d86009424b84e8804b37cc1fa8cb101c637d422e80151b0e067c85e87150f3a118c21e80091abe1c443978107000200940d690931bda17bc21740259b0e067c00180091abe400c498802503764704677401f9bea00546c3800302d600246af8c3f003e04dc61e86890dc617cc016820119de06ec1758930805b000c801802d1bea000429181d5114633bc21f8ded01fe16541ed401f8d0e125c00080031be60fd400a8d8702d600246af8c3f003e04bc1a5802d00a20f2401b820119de06ec0488485113e37b201bc0091abe06b4291817907b643d200fc49708ba000400180091abe37cc0aa80151b0e011418d801f007e02e40d6852303aa256c67784b901ba37b479a85ef224637ac6fb80371b620ca46ed8253115500fe24b8df307ea361c0048d5f187e080467781bb02f212e46f68485087a17bc04e8528803f0c3c0358362802b005400181cb22050056001801f184247b4344800100fe035407c80ed01e6001c6778cb1006614cc24b80091abe01146f9815507ea02446f68f3507be0f6c21e801522c5007e0018513184100060018001003e00fc8f68c210d1214bc460403f9b0e00046f5801f1be60fc40048d5f02aa12dc001852f1bea1264271803f0f5a32c4018cf5500a5007e2758c3f0151000600185330012357c6f98155096e000c0228031196200cc00f85351bde0fd407181d709c6011c3d687b100023d5400380530492361c3ed8db0803f125c0018c3f200600b4012810f20b61a8c00f4053811a14d42978def1bea038c08940319be6000c61f8031007e125c09b90030d121a8c0d5403f807e12dc00180091abe05e44578d870202072c7d1403f8012357c61f81ad040233bc40e88f28063000c1fa8052802b09441218df70ae636fa001c003092e00246af8da102a2011402081451bea005465880a10062129c2988deb1bde0fbc09d909d0e861e540fb846308d206bc1e3843d05e602ac6c340319b4201040048d5f02a214fc01891251b0e06bc8c54039812e37aa018c0091abe36840a88cef078e07dc88b8742802b36840208003092e00246af8151008a00546f7853f02de129c27984eb1bd60fbc01c8d87094a06bc1b78031087a0eb41d782aa807300546f780030a7e129c6f584eb09e605bc6d08041092e00246af8151008a00c41d683af1bda0f6c291881c80630fbc1de88770efe08fc3ca806d08d203d41798006802b37d46d080410006125c0048d5f02a230fc2988df30062017c6c3822d078e10946f5857507e2005445740318a6237cc00180091abe12dc25c8ded08960ff41ed86871e69000e0048d5f1b4205440018df3007200fc6c381af0082286c0fb84b709721d146f6809b1d8637d429f8097006237aa01fc003028e0024001853f224a0f1c01c916f1262078c2c140399b4200e4085813522de376c0a280a10dc6024c21b818904f616341d180068073000c6d08d8703320332001cda102de000c01f852b1be9000e6d08c3f0a6237bc01c8deb11a20bdc6c380091abe06bc0a880450d521a843568df70006011c0cb4039987e02a42988def07de00e41dd8da1008205bc0048d5f02a2011461f813111a20bdc016802b1b0e1aa405181af1bee0a946f6836f04a2091c21f80848157058c6e440a9898e0bda051c6a11e4d02166778dc904ae36fa03cc5ef1c6a08ac7e4904712e5013e10082728083037c03c8cb0801300240e884b30012010402780579962038c029c5351bdd013e0208009187e085c024c53519de03746f740419be600240e880411962191c004852f1bea34ec24d80851b0e34ec08280531bb6058405180571bda01241f5907b049e092c0238dc91b6237ac113854d009d015e0428d87020a002407980531bb60584051816521aa02ac02a907b047e094c3ad8df68083014c6ed8df302c202140518d87001205940e880571bda135c05590eb0aa600b469d8fcd1bde03c40198ddb1be605848dd8041210a011c67791170e01015e0428d87011a00cc0298ddb1be6028c02b85510e2202a202bc0851b0e023405180531bb600240b281d1049e094c32380471b9237dc02b80d31bdd0216008800880a700240e88c3f065619740428053014604442588fcb06b9028e00481d10c8e14bc174408583a240ac051851d0109014e0298cef0012074449880ad1bca06fc0088d86815b073c03e8e7e80a700240e88c3f042e14bc3238cb11bea14d42998d3b1bde37cc0ad849b00a603c428d8f871b0d015e6f591bb10c9014e00481d1074e4702004c0091b42039406580b11bda015c9158d8702ea014c0758cef015a055c06340ad83ee1d0453780ee80a7368400480572456361c0ba80531bca03940658df302be07dc3a08a6f015a33bc04783c10c06) (ReplayFast.packedGroup 6 0x1b2006ce33001200340528d6500e238cc25b851f001202940068d651b22041c00a8cfb011e14746d580d9209e1cc438e80bd05620e6c700838100d501c66c88107096e14d42998e150fe63862004ce33001a0294004801d802a158a004c00d0a3a146c28f84b7003a00240388ca7001e05ac0cf923b18e901c6653800f02d648ec66a4009994e003c0b59159000e02d40de8039033e00040058009065a0e5c0ed8287003100e664381bb1929007671980a51f8a01540de81b50a6a14cc07988f11cfe01c46c78d811a9e33541fa80dd02fe058407982e91a2600d424d81031f1e00e400e824f1af635f400382a123b101c60ce817f00df340c0dd8cc2801f003c68981a7192901b65eb819f16e50036719851f014a007c28e816522be439400580d7001a01b4323839705f1017e71989be80bb38cc10c40199c660064506806f140900667198a0d00ba283c0118a0b0bb200645018a051dd2146c50040199c66017450784b70046282c506801900be0d9200cce330032250a02ec94303f2265c71981ad00e227dc502817b0a42029428e8a0100ba280c05d860919a6111464983cf07a244d450440719c6600fc1c68f9d0a3a3cb476f8521014a280c50483e31c222802037c50d128500fe719803e805f38cc017406d90a60dec03d406b86fe2702034ce3306e9019608a8b9d1d51017e1c1899680bb38a400a405b8db21b6c32186450b5201cc1a640378bb214844db89b5126221cc4d84027a182009c79b80948053187401b4005800a008c5584005954a001455a80290a422a1a014ce33000a2ad402e89b900521a943098ab306da02241a78a771526345442d8a35034615fc3698a0714ae17cc0384029800a2ad4292809b00b62a4c4dc895f03de017c3108dab0a6a43948af802922b2168c452405f8a1e38cc559405b9372257c0f78005156a1b3c310805b00de1a1c09691ff0d6e2a740a182670aee49040fe875b1c99016e002869f1569001602f85f912be00144dc8e3315660db42018a770da20c3c02d867915260f2c034400580ca20043f2895f018617e40028f79140e060476e400595660db40028aa480bf295c02f88130df238cc7f38ab280b7016c032880080b7016c2cd4069953a01a4559895f018626e48e388131dc644e455240699ef2281c4af8a9d0d36030c44689b880cb388c02fc5f91f7e26e402ec1f912bd016e2868aa480b3099c0574057840206d201fc373000100be1b8800080570b6c02b4025834201da00fc6470ff5000e0b88002801f067c0ce8c84801707e40fe915f21ca035c001800b00ba1b8429981f91c66003c34f805d01f6457c02d86bf0d0a026c01192410c26009428e801f0ae63be2012c02f2309007e02d86850d7e148434f805d01f6457c04d80232482184c2be857b0865003e0fc8d150136063400f400b83f207f407690e50006456400591ed00b204bc370810d021e3a84015800f052e06441e586a104720094462805f0735009628a803e801f00ac0fc8e77072e3724007823519ca08e417086a10b9e0342007c323083207fa005c00103f24564001915f21ca07f406b80ed0a6638cc1b8837504f20a5c35f865b01360afc01180250582002c35d86a1248217b415483d300be0e6c007405f86ea0314294402583f20dd407d865b057e457c34285f305a5003e15a8025001d007e1b8801e800707e40014057856a251a029d0a30d7501461fa90d2809f2afc5458389147101260a3853e808f13d400940458d0e2302021c69b09122adc40086db0b4a169c3eb40418102020c39b85e8807f1a3c22186e0805305c4014403982a601a201bc09f00e900c6368811e805b104c180402982e647f2012ca390a1e28c200fc4070335005600a81f918d6080200bc3b10051005620b88db02d603b4268400b8d4616d2004c171064e000e0d481fc8003000400180411b41000e0008049187e000c0ea82008007015c000c00b0002000c6f980091abe12e46f684b707ea0fc40164001800234ec0048d5f029e002c00f80250006005c00a8ddb00d236c46f98035008a026c17482f50b1a001c1278f42802b000c0128001013614d417482f510f205b2005c025000637cc0048d5f000234ec081814f006e00c401c823f0016138c45787ad0e46049c18d8015219e0f1a00ac1ad000230fc00a82010a5e0bd2005c025006e000c6f980091abe000469d81030e6a00240d6800b002a0f1a005c0031be6000469d849b001500e60128037000637cc0048d5f000234ec0a78035059500c60128037000637cc0048d5f000234ec0a78035008a434c0018df30012357c0008d3b029e011c8dd84e300621eaa01bc0031be600041fa83f11bde37ac212842305e900960018df3000234ec0128037093637d42978001000600dc6f980e71a7500de0048d5f000234ec081814f024a1c84018c72b028100960018df30012357c0008d3b0206053c02284b7097237b400f81250e4e009484c9083005b00e46f740258012357c0008d3b0206053c00f81250e521ecc0018df300ca13a200fc0031be600246af84b91bda12dc000849700f246ea001c0091abe000469d814f0a6636840208003008614cc00bc001002d000e2998da1008200246af80011a76053c01a8045078e06bc0db8d871bca000c0ef8def000e007c01283a308ce376c3cb86b50306)) (q (ReplayFast.packedGroup 6 0x12400188bd0fe208b4021400380260004005809b007500060fc800b004207e400580031d620002001c1f9001600ac006800302d6456400391ed0012003c193839d0021003e005800323da07e408584ba801300240fc800b196e003404d800322be308424b91ed0d1214cc0098dff1bfa35846788091000237ec1938f3500a5000e0068533001207e40058cb70056026c009800301e643cc2f981fd1cfe05340078025060a016c32d831f057e01e400b835d002247cc3d28845000e0e7469e803500aa37fc6fe801500fa014200bc1f921e617cc004809b00b6107c29980f31cfe003c32d82bf0ea6029c00c400f812600bc0c980e100d604e2001c00b03f206340fc915f0136003429980090026009400188e90cb60afc01640038136002c17a835305f2001c001839d0615000e003800306ce020a006c53303f2002c3a9809b0026020400685f101da0c3404c8d6708b209f48818e7f05ea062c1a98119112e019c02e807b007e0f4c16e400b83f200ac04d80090026007c2998fab22be002c8298b1f0ab60ba40078031119219ac19a8296801707e404d802b003e457c87280091f560074299807500aa23c401b8d4f17ae363c66a815507ea002c174800f006203cc229801707be0f6c00d8e7f0c2a0e5c14a802706a20cd4039400b81ba05ac0bf9159001632540038033011600041968d7b049200a201bc02b008a067c0bf8038806300ac00e88f5001e08040228d4f1a26363c6c5803d19a900b60168030803314cc1ad83530136024c00c81c921e60a8c35f85fd019e016a009c53503f200ac0318013003d00a63fe828e804300940c6401f88fe007a00cc0f31cdd0016011804f000a00944b380190001004e0fc80131e42004c2988535008e00842f486bf0f4e0d0407440218a6207e43a985350026011c08580230816159c1ac8025004201641cd818b006200a4239811d01ee04fc0208557204d008601b8013802607e40048020808f07e4790804a807714fc02388d0806f00dc0174039807231d200cc005007601344a883670031007e0d6801f00ae236a02dcf110a5100466748ddd00ee06fc0dc8d810022366a022c19d00dd010e84b82ec80630024294402b804600ac01289c100be010c018805b008a0ab4911404580be19ec33c89a6806300c4021805f134a19ec41340318d0e01142fc802b0da2017c2ec863f0d2e1a6c34c9223205e00c440480190f92459c4da8061062a267c4dd861702650116021805f0afe01941c080450cf6209c34b869b0d3226d402d84ef09161a1c35e809b133e26ec0d48a51095e030404340658afe010c02f86dd0cee19ec33c89a91cf6269a022c9a50087010c015c02b135d010e000802306ce0064021806d00320bc40038065008d010e498804300020d9c00c82f100da001c022806911b6478c3fd4069a2363f443f840438086141c015805f00e2271c28e89c9121e146c4d84043805601c44e289c70056017c28380431392144c4e18f7b10023bfc0344071828a00041b38019004601b61788067000d01a68f280688057017c4db89310a1a00aa012c6210049019631080648083188402040678c42456a011c02300fd01163108e1c804b3454012852100e201fc022806d0a4a267c1cf8071128e019c0b3851d148101b60388a32808b01c4022402580e23454036802481070bc400c4071856201fc13282ef000e01c407e8ff08103071c0c6402b8ed605f4321802b09fd01fe05b81f912c501f67808dfa80f7229c878863680d314844d840618796016e28d89b700c2016c4e540618a3626dc284890f1361016e3c68930807f1bc412c8068806f0d4c000402b9d72016a002c04f000a259c011802b12aa258c0ca808912b900ae0158005804600fc4b18061009a204c4a886f90ef213040028a4512b100ae4b3852112ad009634f82fe80270e4429280c9016e14742928013006e017a009c51d01b6026c29081ad00263cb403a8025196e240c03d914d1f2a08f415a806d005501ee28e80db0a4206b4009818d00e9004e0098fa9028d00961af802480ef377467481c11ab501d60128fab037901ce034800080e303e47f8400f801e105a023ce33008d01b6719828280d738cc467405d9c6613da027ce3312c901167198a38802b33c406e8dfc802714647d4853e801b449487b853e801338cc28e851b014a147c004800d00260004719804521ee324c0c68f2106ae013c8f990f3120a439448187cb08ca0052027c04500223c8487b8c93031a1d4c481850d0a16013c17c814b1c660e0c590404f9c660d5c1aa90f703da1d4c0bb8c2123da05ac10491590d2e43943e5804e808b0004790804512121fc41b08682808b3f1448286828027004c7198aaa802b0ad414140139c66029428f80090ea6004c287814b1521004e719800d0a3e00240c687530a3a146c052802302962a4433c81d31002388c5568a910cf20e0c45f86dd15fd003628f89b70a3e00240c6875302ee017428e851b0a3e143472c800d1db20b1c78d86fb10163d2c3f58e37002a004c01189aa80271a24187813d0025005628f802313d9004e27889990af2266a006c50d13aa104428086fb10163d2c3f58e37135a267427889ee801338cc004851f001a0bac27580a5002a236c00984250089005671980090a3e0034175848b09d602940a582bf02fe) (ReplayFast.packedGroup 0 0x50046004c0fc809b0056002c3a980210002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24812 : (runProg 6 (evenMask 217) (s24812,get4 s24812 0) p24812).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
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
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h27 h30 h32 h64 h78 h91 h96 h102 h109 h111 h112 h124 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u38 := (R u102 Z1924 102)
  have u47 := (R u111 Z2401 111)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s24812 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3873,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z825 1),(R (R Z5091 u27 27) u91 91),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u68 Z1854 68),(R (R Z6398 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2818 53),(R (R Z7793 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z171 68),Z4190,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1067 117),(R (R Z5454 u27 27) u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u112 Z2076 112),Z6743,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u57 Z2956 57)⟩,⟨⟨Z387,Z4620,Z387,Z387⟩,⟨(R Z1229 u96 96),(R Z5730 u109 109),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2319 u47 47),Z7048,(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3351⟩,⟨⟨Z615,(R Z4863 u78 78),Z615,Z615⟩,⟨(R u32 Z1562 32),Z6074,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2667,(R (R Z7352 u64 64) u128 128),Z2667,Z2667⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3976 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z913,(R Z5170 u109 109),Z913,Z913⟩,⟨(R u102 Z1959 102),Z6486,(R u102 Z1959 102),(R u102 Z1959 102)⟩,Z2859⟩,⟨⟨(R u65 Z219 65),(R (R Z4328 u27 27) u91 91),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1119,(R (R Z5479 u27 27) u91 91),Z1119,Z1119⟩,⟨Z2161,Z6785,Z2161,Z2161⟩,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨Z459,Z4714,Z459,Z459⟩,⟨Z1317,Z5788,Z1317,Z1317⟩,⟨(R u112 (R u111 Z2435 111) 112),Z7076,(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,Z3412⟩,⟨⟨Z663,Z4931,Z663,Z663⟩,⟨(R u32 Z1614 32),Z6146,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u124 Z2710 124),(R (R (R Z7452 u30 30) u64 64) u128 128),(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3713⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4016 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z973 4),Z5259,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1998 u47 47),Z6574,(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u57 Z2916 57)⟩,⟨⟨Z304,(R (R Z4356 u27 27) u91 91),Z304,Z304⟩,⟨Z1153,Z5532,Z1153,Z1153⟩,⟨Z2217,Z6892,Z2217,Z2217⟩,(R (R u124 Z3104 124) u128 128)⟩,⟨⟨(R Z517 u27 27),(R Z4749 u78 78),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u124 Z1435 124),(R Z5830 u109 109),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7151 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3469⟩,⟨⟨Z722,(R (R Z4965 u27 27) u91 91),Z722,Z722⟩,⟨Z1736,Z6234,Z1736,Z1736⟩,⟨(R u117 Z2742 117),(R (R Z7604 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3743⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4077,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1012 68),(R Z5374 u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2040,Z6682,Z2040,Z2040⟩,(R u121 Z2936 121)⟩,⟨⟨(R u4 Z346 4),Z4548,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1179,(R Z5565 u109 109),Z1179,Z1179⟩,⟨Z2246,Z6964,Z2246,Z2246⟩,(R Z3206 u128 128)⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4808 u27 27) u78 78) u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1497,Z5982,Z1497,Z1497⟩,⟨Z2609,(R (R Z7264 u64 64) u128 128),Z2609,Z2609⟩,Z3538⟩,⟨⟨(R u111 Z746 111),(R Z5030 u109 109),(R u111 Z746 111),(R u111 Z746 111)⟩,⟨Z1816,(R Z6310 u30 30),Z1816,Z1816⟩,⟨(R u53 Z2762 53),(R Z7734 u30 30),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3877,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z851 65),(R (R Z5097 u27 27) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1862 68),(R Z6410 u30 30),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2822 53),Z7806,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z175,Z4210,Z175,Z175⟩,⟨(R Z1097 u30 30),(R (R Z5460 u27 27) u91 91),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u57 Z2095 57),Z6766,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨(R u65 Z415 65),(R Z4644 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1234 u96 96),Z5746,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2354,Z7057,Z2354,Z2354⟩,Z3357⟩,⟨⟨(R Z646 u78 78),(R Z4872 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1573,Z6094,Z1573,Z1573⟩,⟨(R Z2690 u60 60),(R (R Z7369 u64 64) u128 128),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3985 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z917,Z5189,Z917,Z917⟩,⟨(R u102 Z1967 102),(R Z6494 u30 30),(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R Z2883 u64 64)⟩,⟨⟨(R Z250 u38 38),(R (R Z4336 u27 27) u91 91),(R Z250 u38 38),(R Z250 u38 38)⟩,⟨Z1125,(R (R (R Z5484 u27 27) u91 91) u109 109),Z1125,Z1125⟩,⟨Z2180,(R (R Z6828 u64 64) u128 128),Z2180,Z2180⟩,(R u124 Z3086 124)⟩,⟨⟨Z466,Z4729,Z466,Z466⟩,⟨Z1328,(R Z5794 u109 109),Z1328,Z1328⟩,⟨(R u111 (R Z2453 u109 109) 111),Z7098,(R u111 (R Z2453 u109 109) 111),(R u111 (R Z2453 u109 109) 111)⟩,Z3420⟩,⟨⟨(R Z675 u30 30),Z4946,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z6170,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u53 Z2725 53),(R (R Z7482 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3722⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4028 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z982 4),Z5284,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2007,(R (R Z6628 u64 64) u128 128),Z2007,Z2007⟩,(R u57 Z2921 57)⟩,⟨⟨Z327,(R (R Z4365 u27 27) u91 91),Z327,Z327⟩,⟨Z1158,Z5540,Z1158,Z1158⟩,⟨(R u111 Z2222 111),Z6908,(R u111 Z2222 111),(R u111 Z2222 111)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R Z544 u91 91),(R Z4773 u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R Z1470 u30 30),Z5856,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7173,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3475⟩,⟨⟨Z734,Z4978,Z734,Z734⟩,⟨(R u102 Z1749 102),(R Z6254 u30 30),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u117 Z2747 117),(R (R (R Z7651 u30 30) u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4102,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1023,(R Z5391 u109 109),Z1023,Z1023⟩,⟨(R (R Z2056 u38 38) u48 48),(R (R Z6698 u64 64) u128 128),(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u4 Z353 4),Z4552,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1184 32),Z5586,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R (R Z2268 u48 48) u60 60),(R (R Z6991 u64 64) u128 128),(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u68 Z581 68),(R Z4816 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1533,Z6006,Z1533,Z1533⟩,⟨Z2634,Z7295,Z2634,Z2634⟩,Z3586⟩,⟨⟨(R u111 Z751 111),(R Z5035 u109 109),(R u111 Z751 111),(R u111 Z751 111)⟩,⟨(R u4 Z1825 4),Z6330,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2784 117),(R Z7744 u30 30),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3881,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z882,(R Z5140 u109 109),Z882,Z882⟩,⟨(R u53 Z1885 53),Z6442,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2836 117),(R (R Z7829 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z202 65),Z4238,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1103,(R (R (R Z5465 u27 27) u91 91) u109 109),Z1103,Z1103⟩,⟨(R u121 Z2123 121),Z6774,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u65 Z424 65),Z4678,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1270 121),(R Z5753 u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2370 u38 38) u48 48),Z7064,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,Z3375⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4889 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1599,Z6106,Z1599,Z1599⟩,⟨(R u124 Z2697 124),(R (R Z7394 u64 64) u128 128),(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3993 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z950,(R (R Z5212 u27 27) u91 91),Z950,Z950⟩,⟨(R u102 Z1971 102),(R (R Z6532 u64 64) u128 128),(R u102 Z1971 102),(R u102 Z1971 102)⟩,Z2901⟩,⟨⟨(R u102 Z270 102),(R (R Z4345 u27 27) u91 91),(R u102 Z270 102),(R u102 Z270 102)⟩,⟨Z1129,(R (R Z5495 u27 27) u91 91),Z1129,Z1129⟩,⟨Z2186,(R (R (R Z6847 u30 30) u64 64) u128 128),Z2186,Z2186⟩,(R u124 Z3093 124)⟩,⟨⟨(R Z488 u78 78),(R (R (R Z4736 u27 27) u78 78) u91 91),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1336,Z5809,Z1336,Z1336⟩,⟨(R u112 (R u111 Z2485 111) 112),(R (R Z7127 u64 64) u128 128),(R u112 (R u111 Z2485 111) 112),(R u112 (R u111 Z2485 111) 112)⟩,Z3427⟩,⟨⟨Z707,(R (R Z4955 u27 27) u91 91),Z707,Z707⟩,⟨(R u65 Z1689 65),(R Z6194 u30 30),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2732 53),(R (R (R Z7530 u30 30) u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4044 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z989 4),Z5302,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2013,Z6646,Z2013,Z2013⟩,(R u57 Z2928 57)⟩,⟨⟨Z332,Z4398,Z332,Z332⟩,⟨Z1163,Z5549,Z1163,Z1163⟩,⟨(R u111 Z2228 111),Z6923,(R u111 Z2228 111),(R u111 Z2228 111)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4784 u27 27) u78 78) u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1474,Z5871,Z1474,Z1474⟩,⟨Z2581,(R Z7192 u30 30),Z2581,Z2581⟩,Z3503⟩,⟨⟨(R u111 Z738 111),Z5007,(R u111 Z738 111),(R u111 Z738 111)⟩,⟨Z1782,Z6278,Z1782,Z1782⟩,⟨(R u117 Z2751 117),(R (R Z7677 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4122,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u53 Z1033 53),Z5417,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u112 Z2064 112),Z6716,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u68 Z367 68),Z4568,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u32 Z1197 32),Z5716,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u124 Z2278 124),(R (R Z7008 u64 64) u128 128),(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R u111 Z3256 111)⟩,⟨⟨(R u68 Z589 68),(R Z4850 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z6026 u64 64) u128 128),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2648,Z7299,Z2648,Z2648⟩,Z3595⟩,⟨⟨(R u32 Z764 32),Z5052,(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R u4 Z1833 4),(R (R Z6348 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2788 117),(R Z7759 u30 30),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3885,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z897,(R Z5157 u109 109),Z897,Z897⟩,⟨(R u117 Z1913 117),(R Z6454 u30 30),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2846 117),(R (R Z7845 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4275,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1114,(R (R Z5472 u27 27) u91 91),Z1114,Z1114⟩,⟨Z2147,Z6781,Z2147,Z2147⟩,(R u57 Z3010 57)⟩,⟨⟨(R u65 Z431 65),Z4692,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1282 u91 91),(R Z5762 u109 109),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u102 Z2391 102),Z7071,(R u102 Z2391 102),(R u102 Z2391 102)⟩,Z3384⟩,⟨⟨Z656,Z4916,Z656,Z656⟩,⟨(R Z1603 u96 96),(R Z6130 u30 30),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u124 Z2703 124),(R (R Z7433 u64 64) u128 128),(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3692⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4009 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z967 u91 91),(R (R Z5220 u27 27) u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u102 Z1975 102),(R Z6550 u30 30),(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R Z2909 u128 128)⟩,⟨⟨Z291,(R (R Z4352 u27 27) u91 91),Z291,Z291⟩,⟨Z1137,(R (R Z5501 u27 27) u91 91),Z1137,Z1137⟩,⟨Z2198,(R (R Z6873 u64 64) u128 128),Z2198,Z2198⟩,(R (R u124 Z3100 124) u128 128)⟩,⟨⟨Z493,(R Z4742 u78 78),Z493,Z493⟩,⟨Z1340,Z5816,Z1340,Z1340⟩,⟨(R u112 Z2493 112),(R Z7133 u30 30),(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3456⟩,⟨⟨Z713,(R (R Z4960 u27 27) u91 91),Z713,Z713⟩,⟨(R u65 Z1703 65),Z6218,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2738 117),(R (R Z7587 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3737⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4054,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u68 Z1004 68),(R (R Z5325 u27 27) u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u111 Z2023 111),Z6666,(R u111 Z2023 111),(R u111 Z2023 111)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u4 Z339 4),Z4529,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1172,Z5558,Z1172,Z1172⟩,⟨(R u111 Z2234 111),Z6939,(R u111 Z2234 111),(R u111 Z2234 111)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4803 u27 27) u78 78) u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1485,Z5966,Z1485,Z1485⟩,⟨Z2601,(R (R Z7237 u64 64) u128 128),Z2601,Z2601⟩,Z3528⟩,⟨⟨Z742,Z5019,Z742,Z742⟩,⟨Z1808,Z6294,Z1808,Z1808⟩,⟨(R u53 Z2755 53),(R Z7688 u30 30),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3794⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4170,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1058 117),(R (R Z5426 u27 27) u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u112 (R u102 Z2070 102) 112),Z6737,(R u112 (R u102 Z2070 102) 112),(R u112 (R u102 Z2070 102) 112)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u68 Z377 68),Z4597,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1215,Z5724,Z1215,Z1215⟩,⟨(R u124 (R u112 Z2285 112) 124),(R (R Z7030 u64 64) u128 128),(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,Z3331⟩,⟨⟨Z602,(R Z4855 u78 78),Z602,Z602⟩,⟨(R u32 Z1555 32),Z6042,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2660,(R (R Z7306 u64 64) u128 128),Z2660,Z2660⟩,Z3615⟩,⟨⟨(R u112 Z791 112),(R Z5065 u109 109),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R u4 Z1838 4),(R Z6364 u30 30),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2808 53),(R (R Z7775 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3874,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z840 65),(R (R Z5093 u27 27) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1857 68),(R (R Z6400 u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2819 53),(R (R Z7796 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4194 u27 27) u91 91),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 Z1069 117),(R (R Z5455 u27 27) u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2083,Z6744,Z2083,Z2083⟩,(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨(R u1 Z389 1),(R Z4625 u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1230 u96 96),Z5741,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2320,(R (R Z7052 u64 64) u128 128),Z2320,Z2320⟩,Z3352⟩,⟨⟨Z619,(R Z4864 u78 78),Z619,Z619⟩,⟨(R u32 Z1563 32),Z6078,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2670,(R Z7353 u30 30),Z2670,Z2670⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3977 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z914,Z5182,Z914,Z914⟩,⟨(R u102 Z1961 102),(R (R Z6489 u64 64) u128 128),(R u102 Z1961 102),(R u102 Z1961 102)⟩,Z2871⟩,⟨⟨Z225,(R (R Z4329 u27 27) u91 91),Z225,Z225⟩,⟨Z1121,(R (R Z5480 u27 27) u91 91),Z1121,Z1121⟩,⟨Z2171,Z6787,Z2171,Z2171⟩,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨Z461,Z4717,Z461,Z461⟩,⟨Z1319,(R Z5790 u109 109),Z1319,Z1319⟩,⟨(R u112 (R u111 Z2436 111) 112),Z7077,(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,Z3413⟩,⟨⟨Z665,Z4935,Z665,Z665⟩,⟨(R u32 Z1623 32),Z6154,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2715,(R (R Z7460 u64 64) u128 128),Z2715,Z2715⟩,Z3718⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4020 u78 78) u109 109),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z976 4),Z5266,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2001 u47 47),(R (R Z6598 u64 64) u128 128),(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u57 Z2917 57)⟩,⟨⟨Z315,(R (R Z4361 u27 27) u91 91),Z315,Z315⟩,⟨Z1155,Z5533,Z1155,Z1155⟩,⟨Z2219,(R (R Z6900 u64 64) u128 128),Z2219,Z2219⟩,Z3105⟩,⟨⟨(R Z540 u91 91),(R (R (R Z4753 u27 27) u78 78) u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u124 Z1436 124),(R Z5833 u109 109),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7162 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3470⟩,⟨⟨(R Z729 u47 47),Z4969,(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R Z1738 u38 38),Z6238,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u117 Z2743 117),(R (R Z7617 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4097,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1013 68),Z5376,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R Z2052 u38 38) u48 48),(R (R Z6686 u64 64) u128 128),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u4 Z347 4),Z4549,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1180,Z5575,Z1180,Z1180⟩,⟨(R Z2264 u48 48),(R (R Z6970 u64 64) u128 128),(R Z2264 u48 48),(R Z2264 u48 48)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4809 u27 27) u78 78) u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1498,Z5986,Z1498,Z1498⟩,⟨Z2610,(R (R Z7282 u64 64) u128 128),Z2610,Z2610⟩,Z3540⟩,⟨⟨(R u111 Z747 111),(R Z5031 u109 109),(R u111 Z747 111),(R u111 Z747 111)⟩,⟨Z1817,Z6314,Z1817,Z1817⟩,⟨(R u117 Z2780 117),(R Z7737 u30 30),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3878,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z864,(R (R Z5098 u27 27) u91 91),Z864,Z864⟩,⟨(R u68 Z1863 68),Z6422,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2833 117),(R (R Z7814 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z176 1),Z4220,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1098 u30 30),(R (R Z5462 u27 27) u91 91),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2112 121),Z6768,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u65 Z418 65),(R Z4646 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,Z5748,Z1235,Z1235⟩,⟨Z2355,(R Z7058 u30 30),Z2355,Z2355⟩,Z3359⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4874 u78 78),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1593,(R (R Z6098 u64 64) u128 128),Z1593,Z1593⟩,⟨(R Z2692 u60 60),(R (R Z7382 u64 64) u128 128),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z3990 u27 27) u78 78) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z924,(R Z5200 u109 109),Z924,Z924⟩,⟨(R u102 Z1968 102),Z6506,(R u102 Z1968 102),(R u102 Z1968 102)⟩,Z2892⟩,⟨⟨(R Z251 u38 38),(R (R (R Z4337 u27 27) u91 91) u109 109),(R Z251 u38 38),(R Z251 u38 38)⟩,⟨Z1126,(R (R (R Z5486 u27 27) u91 91) u109 109),Z1126,Z1126⟩,⟨Z2183,(R (R Z6838 u64 64) u128 128),Z2183,Z2183⟩,(R u124 Z3087 124)⟩,⟨⟨Z476,Z4730,Z476,Z476⟩,⟨Z1330,(R Z5795 u109 109),Z1330,Z1330⟩,⟨(R u112 (R u111 Z2481 111) 112),Z7109,(R u112 (R u111 Z2481 111) 112),(R u112 (R u111 Z2481 111) 112)⟩,Z3422⟩,⟨⟨(R Z676 u30 30),Z4948,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z6174,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u53 Z2726 53),(R (R Z7485 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4030 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z984 4),(R Z5286 u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u111 Z2008 111),Z6630,(R u111 Z2008 111),(R u111 Z2008 111)⟩,(R u57 Z2922 57)⟩,⟨⟨Z328,(R (R Z4366 u27 27) u91 91),Z328,Z328⟩,⟨Z1160,Z5541,Z1160,Z1160⟩,⟨Z2224,Z6910,Z2224,Z2224⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R Z545 u91 91),(R Z4778 u78 78),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R Z1471 u30 30),Z5859,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7178 u30 30),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3489⟩,⟨⟨(R u111 Z735 111),Z5002,(R u111 Z735 111),(R u111 Z735 111)⟩,⟨(R u102 Z1755 102),Z6258,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u117 Z2748 117),(R (R Z7659 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4104,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u53 Z1027 53),(R Z5393 u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u112 (R u102 Z2058 102) 112),(R (R Z6700 u64 64) u128 128),(R u112 (R u102 Z2058 102) 112),(R u112 (R u102 Z2058 102) 112)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u68 Z361 68),Z4553,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1186,Z5708,Z1186,Z1186⟩,⟨(R u112 Z2269 112),(R Z6992 u30 30),(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u68 Z583 68),(R Z4817 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1535,Z6010,Z1535,Z1535⟩,⟨Z2635,Z7296,Z2635,Z2635⟩,Z3589⟩,⟨⟨Z752,Z5042,Z752,Z752⟩,⟨(R u4 Z1827 4),Z6334,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 (R u102 Z2785 102) 117),(R (R (R Z7747 u30 30) u64 64) u128 128),(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3882,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z885,Z5146,Z885,Z885⟩,⟨(R u117 (R u102 Z1900 102) 117),(R (R Z6446 u64 64) u128 128),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u117 Z2843 117),(R (R Z7832 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z206 65),Z4246,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1105,(R (R Z5467 u27 27) u91 91),Z1105,Z1105⟩,⟨(R u121 Z2125 121),Z6775,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u65 Z427 65),Z4686,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1271 121),Z5757,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u112 (R u102 Z2385 102) 112),(R (R Z7067 u64 64) u128 128),(R u112 (R u102 Z2385 102) 112),(R u112 (R u102 Z2385 102) 112)⟩,Z3376⟩,⟨⟨(R Z651 u109 109),(R Z4896 u78 78),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R (R Z1600 u91 91) u96 96),Z6110,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2698,(R (R Z7397 u64 64) u128 128),Z2698,Z2698⟩,Z3689⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z3994 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z956,(R (R (R Z5214 u27 27) u91 91) u109 109),Z956,Z956⟩,⟨(R u102 Z1972 102),(R Z6534 u30 30),(R u102 Z1972 102),(R u102 Z1972 102)⟩,Z2904⟩,⟨⟨(R Z275 u78 78),(R (R Z4346 u27 27) u91 91),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1130,(R (R Z5497 u27 27) u91 91),Z1130,Z1130⟩,⟨Z2187,(R (R Z6855 u64 64) u128 128),Z2187,Z2187⟩,(R u124 Z3094 124)⟩,⟨⟨Z490,(R Z4737 u78 78),Z490,Z490⟩,⟨Z1337,Z5810,Z1337,Z1337⟩,⟨(R u112 (R u111 Z2487 111) 112),(R Z7128 u30 30),(R u112 (R u111 Z2487 111) 112),(R u112 (R u111 Z2487 111) 112)⟩,Z3428⟩,⟨⟨Z708,(R (R Z4956 u27 27) u91 91),Z708,Z708⟩,⟨(R u65 Z1694 65),Z6206,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2735 53),(R (R Z7538 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3732⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4045 u78 78),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u4 Z990 4),Z5308,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u111 Z2014 111),(R (R Z6650 u64 64) u128 128),(R u111 Z2014 111),(R u111 Z2014 111)⟩,(R u57 Z2929 57)⟩,⟨⟨Z333,Z4404,Z333,Z333⟩,⟨Z1164,(R Z5551 u109 109),Z1164,Z1164⟩,⟨Z2230,Z6928,Z2230,Z2230⟩,Z3158⟩,⟨⟨(R u4 Z554 4),(R Z4789 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1476,Z5954,Z1476,Z1476⟩,⟨Z2582,Z7193,Z2582,Z2582⟩,Z3505⟩,⟨⟨Z739,Z5008,Z739,Z739⟩,⟨Z1787,Z6286,Z1787,Z1787⟩,⟨(R u117 Z2752 117),(R (R Z7681 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4130 u27 27) u91 91),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u53 Z1038 53),(R (R Z5420 u27 27) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u112 Z2065 112),Z6725,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u68 Z371 68),Z4573,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u32 Z1200 32),(R Z5717 u109 109),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u112 Z2279 112),(R (R Z7015 u64 64) u128 128),(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R u111 Z3257 111)⟩,⟨⟨(R u68 Z590 68),(R (R Z4851 u78 78) u109 109),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z6028 u64 64) u128 128),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2649,Z7301,Z2649,Z2649⟩,Z3596⟩,⟨⟨(R u32 Z766 32),Z5053,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u4 Z1834 4),Z6350,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 (R u102 Z2789 102) 117),(R (R (R Z7762 u30 30) u64 64) u128 128),(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z899,Z5163,Z899,Z899⟩,⟨(R u102 Z1954 102),Z6466,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u117 Z2847 117),(R (R Z7851 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4291,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1115,(R (R (R Z5473 u27 27) u91 91) u109 109),Z1115,Z1115⟩,⟨Z2149,Z6782,Z2149,Z2149⟩,(R u57 Z3011 57)⟩,⟨⟨Z436,Z4702,Z436,Z436⟩,⟨Z1288,(R Z5764 u109 109),Z1288,Z1288⟩,⟨(R u112 (R u111 Z2432 111) 112),(R Z7072 u30 30),(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,Z3385⟩,⟨⟨Z657,Z4917,Z657,Z657⟩,⟨(R (R Z1604 u91 91) u96 96),Z6134,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u124 Z2706 124),(R (R Z7443 u64 64) u128 128),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3694⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4011 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z968 u91 91),(R (R Z5221 u27 27) u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u102 Z1976 102),(R Z6554 u30 30),(R u102 Z1976 102),(R u102 Z1976 102)⟩,(R Z2910 u128 128)⟩,⟨⟨Z301,(R (R Z4353 u27 27) u91 91),Z301,Z301⟩,⟨Z1141,(R (R Z5504 u27 27) u91 91),Z1141,Z1141⟩,⟨(R Z2210 u47 47),(R (R Z6880 u64 64) u128 128),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R (R u124 Z3101 124) u128 128)⟩,⟨⟨Z500,(R (R Z4743 u78 78) u109 109),Z500,Z500⟩,⟨Z1394,(R Z5823 u109 109),Z1394,Z1394⟩,⟨(R u112 Z2495 112),(R (R (R Z7136 u30 30) u64 64) u128 128),(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3458⟩,⟨⟨Z716,(R (R Z4961 u27 27) u91 91),Z716,Z716⟩,⟨Z1712,Z6226,Z1712,Z1712⟩,⟨(R u117 Z2739 117),(R Z7588 u30 30),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3738⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R Z4062 u27 27) u91 91),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u68 Z1006 68),(R (R Z5326 u27 27) u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2026,(R (R Z6670 u64 64) u128 128),Z2026,Z2026⟩,(R u121 Z2933 121)⟩,⟨⟨(R u4 Z340 4),Z4530,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1176,(R Z5560 u109 109),Z1176,Z1176⟩,⟨Z2235,Z6940,Z2235,Z2235⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4804 u27 27) u78 78) u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1487,Z5970,Z1487,Z1487⟩,⟨Z2602,(R (R Z7247 u64 64) u128 128),Z2602,Z2602⟩,Z3530⟩,⟨⟨Z743,Z5020,Z743,Z743⟩,⟨Z1813,Z6298,Z1813,Z1813⟩,⟨(R u53 Z2757 53),(R (R (R Z7696 u30 30) u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3797⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4174,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1062 117),(R (R Z5427 u27 27) u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u112 (R u102 Z2071 102) 112),(R Z6738 u30 30),(R u112 (R u102 Z2071 102) 112),(R u112 (R u102 Z2071 102) 112)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u68 Z378 68),Z4600,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1218,(R Z5726 u109 109),Z1218,Z1218⟩,⟨(R u124 (R u112 Z2287 112) 124),(R (R Z7033 u64 64) u128 128),(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,Z3337⟩,⟨⟨Z603,(R Z4857 u78 78),Z603,Z603⟩,⟨(R u32 Z1556 32),Z6046,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2661,(R (R Z7319 u64 64) u128 128),Z2661,Z2661⟩,Z3619⟩,⟨⟨(R u112 Z793 112),Z5071,(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R u68 Z1848 68),Z6374,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2809 53),(R (R Z7781 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3875,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R (R (R Z5094 u27 27) u91 91) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1859 68),Z6402,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2820 53),Z7797,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4196 u27 27) u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1076,(R (R (R Z5456 u27 27) u91 91) u109 109),Z1076,Z1076⟩,⟨(R u57 Z2086 57),(R (R Z6747 u64 64) u128 128),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨(R u1 Z392 1),(R Z4634 u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1232 u96 96),Z5742,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2321 u47 47),Z7053,(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3353⟩,⟨⟨Z637,(R (R Z4868 u78 78) u109 109),Z637,Z637⟩,⟨Z1568,Z6082,Z1568,Z1568⟩,⟨Z2673,(R Z7358 u30 30),Z2673,Z2673⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3982 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z915,Z5185,Z915,Z915⟩,⟨(R u102 Z1963 102),(R (R Z6490 u64 64) u128 128),(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z2878⟩,⟨⟨Z242,(R (R Z4330 u27 27) u91 91),Z242,Z242⟩,⟨Z1123,(R (R (R Z5482 u27 27) u91 91) u109 109),Z1123,Z1123⟩,⟨Z2175,Z6788,Z2175,Z2175⟩,(R u121 Z3036 121)⟩,⟨⟨Z462,Z4718,Z462,Z462⟩,⟨Z1325,(R Z5791 u109 109),Z1325,Z1325⟩,⟨(R u112 (R u111 Z2437 111) 112),(R (R Z7081 u64 64) u128 128),(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,Z3415⟩,⟨⟨Z667,(R (R Z4937 u27 27) u91 91),Z667,Z667⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z6166 u64 64) u128 128),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u53 Z2721 53),(R (R Z7467 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3719⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4025 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z978 4),(R Z5269 u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z2002 u47 47),(R (R Z6600 u64 64) u128 128),(R Z2002 u47 47),(R Z2002 u47 47)⟩,(R u57 Z2918 57)⟩,⟨⟨Z317,(R (R Z4362 u27 27) u91 91),Z317,Z317⟩,⟨Z1156,(R Z5534 u109 109),Z1156,Z1156⟩,⟨(R u111 Z2220 111),Z6901,(R u111 Z2220 111),(R u111 Z2220 111)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z541,(R Z4758 u78 78),Z541,Z541⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5834 u109 109),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7169 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3471⟩,⟨⟨Z732,Z4970,Z732,Z732⟩,⟨(R u102 Z1743 102),Z6246,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u117 Z2744 117),(R (R Z7629 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4098,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u68 Z1015 68),(R Z5382 u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2053 u38 38),(R (R Z6688 u64 64) u128 128),(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u4 Z351 4),Z4550,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1181,Z5576,Z1181,Z1181⟩,⟨(R Z2266 u60 60),Z6975,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3209⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4811 u27 27) u78 78) u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1499,(R Z5990 u30 30),Z1499,Z1499⟩,⟨Z2611,(R (R Z7289 u64 64) u128 128),Z2611,Z2611⟩,Z3582⟩,⟨⟨(R u111 Z749 111),(R Z5032 u109 109),(R u111 Z749 111),(R u111 Z749 111)⟩,⟨Z1818,Z6322,Z1818,Z1818⟩,⟨(R u117 (R u102 Z2782 102) 117),(R (R (R Z7740 u30 30) u64 64) u128 128),(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3879,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z877,(R (R Z5100 u27 27) u91 91),Z877,Z877⟩,⟨(R u68 Z1864 68),Z6426,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2834 117),Z7821,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4224 u109 109),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1100 u30 30),(R (R Z5463 u27 27) u91 91),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 Z2117 121),(R Z6769 u30 30),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u65 Z421 65),Z4676,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),Z5749,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2358,Z7062,Z2358,Z2358⟩,Z3372⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4878 u78 78) u109 109),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1594,(R (R Z6100 u64 64) u128 128),Z1594,Z1594⟩,⟨Z2693,(R (R Z7387 u64 64) u128 128),Z2693,Z2693⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z3991 u27 27) u78 78) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z938 u27 27),(R (R Z5208 u27 27) u91 91),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u102 Z1969 102),Z6518,(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z2895⟩,⟨⟨(R Z254 u38 38),(R (R (R Z4338 u27 27) u91 91) u109 109),(R Z254 u38 38),(R Z254 u38 38)⟩,⟨Z1127,(R (R (R Z5487 u27 27) u91 91) u109 109),Z1127,Z1127⟩,⟨Z2184,(R Z6839 u30 30),Z2184,Z2184⟩,(R u124 Z3088 124)⟩,⟨⟨Z482,Z4732,Z482,Z482⟩,⟨Z1331,Z5805,Z1331,Z1331⟩,⟨(R u112 (R u111 Z2482 111) 112),Z7110,(R u112 (R u111 Z2482 111) 112),(R u112 (R u111 Z2482 111) 112)⟩,Z3424⟩,⟨⟨Z705,Z4951,Z705,Z705⟩,⟨Z1659,Z6178,Z1659,Z1659⟩,⟨(R u53 Z2728 53),(R Z7502 u30 30),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4032 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z986 4),(R Z5288 u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2010,Z6634,Z2010,Z2010⟩,(R u57 Z2926 57)⟩,⟨⟨Z329,(R (R Z4367 u27 27) u91 91),Z329,Z329⟩,⟨Z1161,(R Z5543 u109 109),Z1161,Z1161⟩,⟨Z2225,(R (R Z6916 u64 64) u128 128),Z2225,Z2225⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z546,(R Z4779 u78 78),Z546,Z546⟩,⟨(R Z1472 u30 30),Z5865,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2560,Z7179,Z2560,Z2560⟩,Z3500⟩,⟨⟨Z736,Z5003,Z736,Z736⟩,⟨Z1762,Z6266,Z1762,Z1762⟩,⟨(R u117 Z2749 117),(R (R Z7666 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4116,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u53 Z1030 53),(R Z5395 u109 109),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u102 Z2059 102),(R (R Z6710 u64 64) u128 128),(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u68 Z365 68),Z4566,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u32 Z1187 32),(R Z5709 u109 109),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u124 Z2271 124),(R Z6997 u30 30),(R u124 Z2271 124),(R u124 Z2271 124)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u68 Z586 68),(R Z4825 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1544,Z6014,Z1544,Z1544⟩,⟨Z2639,(R Z7297 u30 30),Z2639,Z2639⟩,Z3591⟩,⟨⟨Z758,Z5043,Z758,Z758⟩,⟨(R u4 Z1828 4),Z6342,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2786 117),(R (R (R Z7753 u30 30) u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3883,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z888,Z5147,Z888,Z888⟩,⟨(R u117 (R u102 Z1903 102) 117),(R (R Z6448 u64 64) u128 128),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u117 Z2844 117),(R (R Z7839 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z207 65),Z4250,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1110,(R (R Z5469 u27 27) u91 91),Z1110,Z1110⟩,⟨(R Z2131 u109 109),(R (R Z6778 u64 64) u128 128),(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u65 Z428 65),Z4689,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),Z5759,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 Z2386 112),Z7069,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3380⟩,⟨⟨Z653,(R Z4903 u78 78),Z653,Z653⟩,⟨(R (R Z1601 u91 91) u96 96),Z6118,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u124 Z2700 124),Z7398,(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3690⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4005 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z964 u91 91),(R (R Z5216 u27 27) u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u102 Z1973 102),(R Z6542 u30 30),(R u102 Z1973 102),(R u102 Z1973 102)⟩,(R Z2906 u128 128)⟩,⟨⟨Z281,(R (R Z4349 u27 27) u91 91),Z281,Z281⟩,⟨Z1134,(R (R Z5498 u27 27) u91 91),Z1134,Z1134⟩,⟨Z2188,Z6859,Z2188,Z2188⟩,(R u124 Z3098 124)⟩,⟨⟨(R Z491 u78 78),(R Z4740 u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1338,Z5812,Z1338,Z1338⟩,⟨(R u112 (R u111 Z2489 111) 112),(R Z7129 u30 30),(R u112 (R u111 Z2489 111) 112),(R u112 (R u111 Z2489 111) 112)⟩,Z3430⟩,⟨⟨Z710,(R (R Z4957 u27 27) u91 91),Z710,Z710⟩,⟨(R u65 Z1698 65),Z6210,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2736 53),(R (R Z7551 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4046 u78 78),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u68 Z999 68),(R (R (R Z5319 u27 27) u91 91) u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u111 Z2018 111),(R (R Z6652 u64 64) u128 128),(R u111 Z2018 111),(R u111 Z2018 111)⟩,(R u121 Z2930 121)⟩,⟨⟨Z334,Z4416,Z334,Z334⟩,⟨Z1165,Z5555,Z1165,Z1165⟩,⟨(R u111 Z2232 111),(R (R Z6931 u64 64) u128 128),(R u111 Z2232 111),(R u111 Z2232 111)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4799 u27 27) u78 78) u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1479,Z5958,Z1479,Z1479⟩,⟨Z2585,Z7197,Z2585,Z2585⟩,Z3506⟩,⟨⟨(R u111 Z740 111),Z5011,(R u111 Z740 111),(R u111 Z740 111)⟩,⟨Z1790,(R (R Z6290 u64 64) u128 128),Z1790,Z1790⟩,⟨Z2753,(R (R Z7684 u64 64) u128 128),Z2753,Z2753⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4146,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u53 Z1043 53),(R (R (R Z5423 u27 27) u91 91) u109 109),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u112 (R u102 Z2067 102) 112),(R (R Z6730 u64 64) u128 128),(R u112 (R u102 Z2067 102) 112),(R u112 (R u102 Z2067 102) 112)⟩,Z2946⟩,⟨⟨(R u68 Z372 68),Z4574,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1211,Z5720,Z1211,Z1211⟩,⟨(R u124 (R u112 Z2280 112) 124),(R (R Z7021 u64 64) u128 128),(R u124 (R u112 Z2280 112) 124),(R u124 (R u112 Z2280 112) 124)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u68 Z592 68),(R Z4853 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6034,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2658,Z7302,Z2658,Z2658⟩,Z3613⟩,⟨⟨(R u32 Z770 32),Z5056,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u4 Z1836 4),Z6354,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2806,(R (R (R Z7765 u30 30) u64 64) u128 128),Z2806,Z2806⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3894 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z908,Z5164,Z908,Z908⟩,⟨(R u102 Z1955 102),Z6470,(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R u117 Z2848 117)⟩,⟨⟨(R u65 Z214 65),(R (R Z4314 u27 27) u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1116,(R (R Z5475 u27 27) u91 91),Z1116,Z1116⟩,⟨Z2151,(R Z6783 u30 30),Z2151,Z2151⟩,(R u57 Z3013 57)⟩,⟨⟨Z440,Z4704,Z440,Z440⟩,⟨Z1302,(R Z5766 u109 109),Z1302,Z1302⟩,⟨(R u112 (R u111 Z2433 111) 112),Z7073,(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,Z3386⟩,⟨⟨Z659,Z4920,Z659,Z659⟩,⟨(R u32 Z1611 32),Z6138,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u124 Z2707 124),(R Z7444 u30 30),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4012 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z969 u91 91),Z5224,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1977,(R (R (R Z6566 u30 30) u64 64) u128 128),Z1977,Z1977⟩,(R Z2911 u128 128)⟩,⟨⟨Z302,(R (R Z4354 u27 27) u91 91),Z302,Z302⟩,⟨Z1146,(R (R Z5505 u27 27) u91 91),Z1146,Z1146⟩,⟨(R Z2212 u47 47),(R (R Z6883 u64 64) u128 128),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u124 Z3102 124)⟩,⟨⟨(R Z514 u27 27),(R Z4745 u78 78),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u32 Z1405 32),(R Z5824 u109 109),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u112 Z2498 112),(R (R Z7144 u64 64) u128 128),(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3465⟩,⟨⟨Z717,(R (R Z4962 u27 27) u91 91),Z717,Z717⟩,⟨(R Z1734 u38 38),(R (R Z6230 u64 64) u128 128),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u117 Z2740 117),(R Z7593 u30 30),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u4 Z151 4),(R (R Z4064 u27 27) u91 91),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u68 Z1008 68),(R Z5365 u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2030,(R (R Z6672 u64 64) u128 128),Z2030,Z2030⟩,(R u121 Z2934 121)⟩,⟨⟨(R u4 Z341 4),Z4532,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1177,(R Z5562 u109 109),Z1177,Z1177⟩,⟨Z2239,(R (R Z6945 u64 64) u128 128),Z2239,Z2239⟩,(R Z3183 u30 30)⟩,⟨⟨(R u4 Z563 4),(R (R (R (R Z4805 u27 27) u78 78) u91 91) u109 109),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1495,Z5974,Z1495,Z1495⟩,⟨Z2607,(R Z7248 u30 30),Z2607,Z2607⟩,Z3531⟩,⟨⟨(R u111 Z744 111),(R Z5021 u109 109),(R u111 Z744 111),(R u111 Z744 111)⟩,⟨Z1814,Z6302,Z1814,Z1814⟩,⟨(R u53 Z2758 53),(R (R Z7704 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4182,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1064 117),(R (R Z5429 u27 27) u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u102 Z2072 102),Z6739,(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u68 Z379 68),Z4616,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1221,(R Z5727 u109 109),Z1221,Z1221⟩,⟨(R Z2316 u47 47),(R (R Z7036 u64 64) u128 128),(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3339⟩,⟨⟨Z609,(R Z4859 u78 78),Z609,Z609⟩,⟨(R u32 Z1557 32),Z6050,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2665,(R (R Z7331 u64 64) u128 128),Z2665,Z2665⟩,Z3620⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z5072,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u68 Z1851 68),Z6378,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2810 53),(R (R Z7786 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3876,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u65 Z849 65),(R (R Z5096 u27 27) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1860 68),Z6406,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2821 53),Z7801,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z174 68),Z4198,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1088,(R (R Z5458 u27 27) u91 91),Z1088,Z1088⟩,⟨(R u57 Z2089 57),(R (R Z6763 u64 64) u128 128),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u124 (R u121 Z2975 121) 124)⟩,⟨⟨(R u1 Z398 1),(R Z4636 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1233 u96 96),Z5745,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2348,Z7055,Z2348,Z2348⟩,Z3355⟩,⟨⟨Z639,(R Z4870 u78 78),Z639,Z639⟩,⟨Z1569,Z6086,Z1569,Z1569⟩,⟨Z2679,(R (R (R Z7361 u30 30) u64 64) u128 128),Z2679,Z2679⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3984 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z916,Z5188,Z916,Z916⟩,⟨(R u102 Z1965 102),(R (R Z6492 u64 64) u128 128),(R u102 Z1965 102),(R u102 Z1965 102)⟩,(R Z2881 u64 64)⟩,⟨⟨Z249,(R (R Z4334 u27 27) u91 91),Z249,Z249⟩,⟨Z1124,(R (R (R Z5483 u27 27) u91 91) u109 109),Z1124,Z1124⟩,⟨Z2177,(R (R Z6792 u64 64) u128 128),Z2177,Z2177⟩,(R u121 Z3039 121)⟩,⟨⟨Z464,Z4719,Z464,Z464⟩,⟨Z1326,(R Z5792 u109 109),Z1326,Z1326⟩,⟨(R u111 Z2445 111),(R (R Z7094 u64 64) u128 128),(R u111 Z2445 111),(R u111 Z2445 111)⟩,Z3417⟩,⟨⟨Z670,Z4942,Z670,Z670⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R Z6168 u64 64) u128 128),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u53 Z2724 53),(R (R Z7473 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3721⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4026 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z980 4),Z5283,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2003 u47 47),(R (R Z6626 u64 64) u128 128),(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u57 Z2920 57)⟩,⟨⟨Z323,(R (R Z4364 u27 27) u91 91),Z323,Z323⟩,⟨Z1157,Z5538,Z1157,Z1157⟩,⟨(R u111 Z2221 111),Z6902,(R u111 Z2221 111),(R u111 Z2221 111)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R Z543 u91 91),(R (R (R Z4769 u27 27) u78 78) u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1469 u30 30),(R Z5837 u109 109),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7172 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3472⟩,⟨⟨Z733,(R Z4971 u109 109),Z733,Z733⟩,⟨(R u102 Z1744 102),Z6250,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u117 Z2745 117),(R (R Z7642 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4100,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1016 68),Z5388,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2055 u48 48),Z6694,(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u4 Z352 4),Z4551,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1182,Z5582,Z1182,Z1182⟩,⟨(R (R Z2267 u48 48) u60 60),(R (R Z6981 u64 64) u128 128),(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4812 u27 27) u78 78) u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1531,Z6002,Z1531,Z1531⟩,⟨Z2623,Z7294,Z2623,Z2623⟩,Z3585⟩,⟨⟨(R u111 Z750 111),(R Z5034 u109 109),(R u111 Z750 111),(R u111 Z750 111)⟩,⟨(R u4 Z1822 4),Z6326,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2783 117),(R Z7743 u30 30),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3880,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z879,(R (R Z5101 u27 27) u91 91),Z879,Z879⟩,⟨Z1871,Z6430,Z1871,Z1871⟩,⟨(R u117 Z2835 117),(R (R Z7822 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u1 Z186 1),Z4230,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1102 u30 30),(R (R Z5464 u27 27) u91 91),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2119 121),Z6773,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u65 Z422 65),Z4677,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1268 121),Z5752,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2367,Z7063,Z2367,Z2367⟩,Z3373⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4881 u78 78) u109 109),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1595,Z6102,Z1595,Z1595⟩,⟨(R u124 Z2694 124),(R (R Z7391 u64 64) u128 128),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z3992 u27 27) u78 78) u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z940,(R (R Z5211 u27 27) u91 91),Z940,Z940⟩,⟨(R u102 Z1970 102),(R (R Z6530 u64 64) u128 128),(R u102 Z1970 102),(R u102 Z1970 102)⟩,Z2898⟩,⟨⟨(R u102 Z264 102),(R (R (R Z4340 u27 27) u91 91) u109 109),(R u102 Z264 102),(R u102 Z264 102)⟩,⟨Z1128,(R (R Z5494 u27 27) u91 91),Z1128,Z1128⟩,⟨Z2185,(R Z6844 u30 30),Z2185,Z2185⟩,(R u124 Z3092 124)⟩,⟨⟨(R Z487 u78 78),(R Z4735 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1335,Z5806,Z1335,Z1335⟩,⟨(R u112 (R u111 Z2484 111) 112),(R (R Z7117 u64 64) u128 128),(R u112 (R u111 Z2484 111) 112),(R u112 (R u111 Z2484 111) 112)⟩,Z3425⟩,⟨⟨Z706,(R (R Z4952 u27 27) u91 91),Z706,Z706⟩,⟨(R u1 Z1663 1),Z6182,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2729 53),(R (R Z7511 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4033 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z987 4),(R Z5291 u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u111 Z2012 111),Z6638,(R u111 Z2012 111),(R u111 Z2012 111)⟩,(R u57 Z2927 57)⟩,⟨⟨Z330,(R (R Z4368 u27 27) u91 91),Z330,Z330⟩,⟨Z1162,Z5547,Z1162,Z1162⟩,⟨(R u111 Z2226 111),Z6917,(R u111 Z2226 111),(R u111 Z2226 111)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u4 Z548 4),(R Z4780 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1473,Z5868,Z1473,Z1473⟩,⟨Z2576,(R (R Z7187 u64 64) u128 128),Z2576,Z2576⟩,Z3501⟩,⟨⟨Z737,(R Z5004 u109 109),Z737,Z737⟩,⟨Z1765,Z6274,Z1765,Z1765⟩,⟨(R u117 Z2750 117),(R (R Z7672 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4120,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u53 Z1032 53),Z5410,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u112 Z2061 112),(R (R Z6712 u64 64) u128 128),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u68 Z366 68),Z4567,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 Z1191 32),Z5715,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u124 (R u112 Z2274 112) 124),(R (R (R Z7000 u30 30) u64 64) u128 128),(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,(R Z3237 u47 47)⟩,⟨⟨(R u68 Z587 68),(R Z4849 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1548 u96 96),Z6022,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2646,Z7298,Z2646,Z2646⟩,Z3594⟩,⟨⟨(R u32 Z761 32),Z5046,(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R u4 Z1831 4),(R (R Z6346 u64 64) u128 128),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 (R u102 Z2787 102) 117),(R (R (R Z7758 u30 30) u64 64) u128 128),(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3884,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z890,(R Z5149 u109 109),Z890,Z890⟩,⟨(R u117 (R u102 Z1907 102) 117),Z6450,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u117 Z2845 117),(R (R Z7842 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4254 u27 27) u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1113,(R (R Z5471 u27 27) u91 91),Z1113,Z1113⟩,⟨Z2136,Z6780,Z2136,Z2136⟩,Z2999⟩,⟨⟨(R u65 Z430 65),Z4690,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),Z5760,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u112 (R u102 Z2388 102) 112),Z7070,(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,Z3382⟩,⟨⟨Z654,(R (R Z4906 u27 27) u91 91),Z654,Z654⟩,⟨(R (R Z1602 u91 91) u96 96),Z6122,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u124 Z2701 124),(R (R Z7422 u64 64) u128 128),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3691⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4008 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z966,(R (R Z5218 u27 27) u91 91),Z966,Z966⟩,⟨(R u102 Z1974 102),(R Z6546 u30 30),(R u102 Z1974 102),(R u102 Z1974 102)⟩,(R Z2907 u128 128)⟩,⟨⟨Z290,(R (R Z4350 u27 27) u91 91),Z290,Z290⟩,⟨Z1135,(R (R Z5499 u27 27) u91 91),Z1135,Z1135⟩,⟨Z2189,(R (R Z6868 u64 64) u128 128),Z2189,Z2189⟩,(R (R u124 Z3099 124) u128 128)⟩,⟨⟨(R Z492 u78 78),(R Z4741 u78 78),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1339,Z5813,Z1339,Z1339⟩,⟨(R u112 Z2491 112),(R Z7132 u30 30),(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3451⟩,⟨⟨Z711,(R (R (R Z4958 u27 27) u91 91) u109 109),Z711,Z711⟩,⟨(R u65 Z1700 65),Z6214,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2737 117),(R (R Z7577 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4048 u78 78),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u68 Z1002 68),(R (R Z5321 u27 27) u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u111 Z2021 111),Z6654,(R u111 Z2021 111),(R u111 Z2021 111)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u4 Z335 4),Z4520,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1169,Z5557,Z1169,Z1169⟩,⟨(R u111 Z2233 111),Z6937,(R u111 Z2233 111),(R u111 Z2233 111)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4802 u27 27) u78 78) u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1481,Z5962,Z1481,Z1481⟩,⟨Z2599,(R (R Z7201 u64 64) u128 128),Z2599,Z2599⟩,Z3527⟩,⟨⟨(R u111 Z741 111),(R Z5013 u109 109),(R u111 Z741 111),(R u111 Z741 111)⟩,⟨Z1799,(R (R Z6292 u64 64) u128 128),Z1799,Z1799⟩,⟨(R u53 Z2754 53),(R (R Z7687 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3791⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4166,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1053 117),(R (R Z5425 u27 27) u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u102 Z2068 102),Z6735,(R u102 Z2068 102),(R u102 Z2068 102)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u68 Z373 68),Z4585,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1212,Z5723,Z1212,Z1212⟩,⟨(R u124 Z2282 124),(R (R Z7026 u64 64) u128 128),(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3319⟩,⟨⟨Z599,(R Z4854 u78 78),Z599,Z599⟩,⟨Z1553,Z6038,Z1553,Z1553⟩,⟨Z2659,Z7303,Z2659,Z2659⟩,Z3614⟩,⟨⟨(R Z780 u48 48),(R (R Z5058 u27 27) u91 91),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u4 Z1837 4),(R Z6362 u30 30),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2807 53),(R (R (R Z7768 u30 30) u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3934,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z911,(R Z5168 u109 109),Z911,Z911⟩,⟨(R u102 Z1957 102),Z6478,(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z2857⟩,⟨⟨(R u65 Z218 65),(R (R Z4326 u27 27) u91 91),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1118,(R (R Z5477 u27 27) u91 91),Z1118,Z1118⟩,⟨Z2154,Z6784,Z2154,Z2154⟩,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨Z453,Z4708,Z453,Z453⟩,⟨Z1316,Z5785,Z1316,Z1316⟩,⟨(R u112 (R u111 Z2434 111) 112),Z7074,(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,Z3390⟩,⟨⟨Z661,(R (R Z4922 u27 27) u91 91),Z661,Z661⟩,⟨(R u32 Z1612 32),Z6142,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u124 Z2709 124),(R Z7449 u30 30),(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4013 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z970,Z5234,Z970,Z970⟩,⟨Z1984,(R (R (R Z6568 u30 30) u64 64) u128 128),Z1984,Z1984⟩,(R u57 Z2914 57)⟩,⟨⟨Z303,(R (R Z4355 u27 27) u91 91),Z303,Z303⟩,⟨Z1151,(R (R Z5508 u27 27) u91 91),Z1151,Z1151⟩,⟨(R Z2215 u47 47),Z6888,(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R (R u124 Z3103 124) u128 128)⟩,⟨⟨Z515,(R Z4747 u78 78),Z515,Z515⟩,⟨(R (R Z1418 u27 27) u60 60),(R Z5826 u109 109),(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨(R (R u112 Z2506 112) u128 128),Z7148,(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩,Z3467⟩,⟨⟨Z719,(R (R Z4964 u27 27) u91 91),Z719,Z719⟩,⟨(R Z1735 u38 38),(R (R Z6232 u64 64) u128 128),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u117 Z2741 117),(R (R (R Z7596 u30 30) u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4066,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1010 68),Z5369,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2036,Z6674,Z2036,Z2036⟩,(R u121 Z2935 121)⟩,⟨⟨(R u4 Z345 4),Z4538,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1178,(R Z5564 u109 109),Z1178,Z1178⟩,⟨Z2242,(R (R Z6958 u64 64) u128 128),Z2242,Z2242⟩,(R Z3205 u128 128)⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4807 u27 27) u78 78) u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1496,Z5978,Z1496,Z1496⟩,⟨Z2608,(R (R (R Z7256 u30 30) u64 64) u128 128),Z2608,Z2608⟩,Z3534⟩,⟨⟨Z745,Z5025,Z745,Z745⟩,⟨Z1815,Z6306,Z1815,Z1815⟩,⟨(R u53 Z2760 53),(R (R Z7729 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4186,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1065 117),(R (R Z5430 u27 27) u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u112 Z2073 112),Z6742,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u57 Z2955 57)⟩,⟨⟨Z384,Z4617,Z384,Z384⟩,⟨Z1224,(R Z5728 u109 109),Z1224,Z1224⟩,⟨(R Z2318 u47 47),Z7038,(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3341⟩,⟨⟨Z612,(R Z4862 u78 78),Z612,Z612⟩,⟨(R u32 Z1561 32),Z6054,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2666,(R (R Z7342 u64 64) u128 128),Z2666,Z2666⟩,Z3633⟩,⟨⟨(R u1 Z814 1),(R Z5080 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1853 68),Z6382,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2817 53),(R (R Z7790 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24812 ok24812)
