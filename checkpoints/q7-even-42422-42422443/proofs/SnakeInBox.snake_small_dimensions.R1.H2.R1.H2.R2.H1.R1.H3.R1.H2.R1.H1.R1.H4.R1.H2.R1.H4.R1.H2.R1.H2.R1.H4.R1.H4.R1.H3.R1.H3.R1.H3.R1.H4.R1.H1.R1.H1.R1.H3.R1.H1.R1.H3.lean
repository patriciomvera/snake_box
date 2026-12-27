import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s33109 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3440955) (lf 155653) (lf 155653)) (node (lf 1384489) (lf 6862999539014284247086) (lf 1384489) (lf 1384489)) (node (lf 7047028805) (lf 124806382174256) (lf 7047028805) (lf 7047028805)) (node (lf 107598678076773038304280644) (lf 8191147083631627206676) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 9597722763) (lf 3424627) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488486540) (lf 918834386387435574) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966939791) (lf 1022438074040942648) (lf 14966939791) (lf 14966939791)) (node (lf 7315693645) (lf 8560226081394077073430) (lf 7315693645) (lf 7315693645))) (node (node (lf 7748434236364146507923) (lf 125353251881060) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447589) (lf 1144026463994871884) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038389123694614) (lf 828747003227209740) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121147447) (lf 6936804522011184791584) (lf 8121147447) (lf 8121147447))) (node (node (lf 4228128791) (lf 981896874993221660) (lf 4228128791) (lf 4228128791)) (node (lf 33539064438813) (lf 1022408384273760268) (lf 33539064438813) (lf 33539064438813)) (node (lf 14832853197) (lf 990876589947060238) (lf 14832853197) (lf 14832853197)) (node (lf 3244301) (lf 8560136023695180660784) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1204359) (lf 3342663) (lf 1204359) (lf 1204359)) (node (lf 12416524453) (lf 963865985285799982) (lf 12416524453) (lf 12416524453)) (node (lf 6107537483) (lf 1022413883174158368) (lf 6107537483) (lf 6107537483)) (node (lf 108203214782563297027211302) (lf 999880487445446676) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 81000834017446539126980612) (lf 3539325) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1071953480082866342) (lf 100063880544310) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14027432081) (lf 127558583386174) (lf 14027432081) (lf 14027432081)) (node (lf 2089199) (lf 990882088310505508) (lf 2089199) (lf 2089199))) (node (node (lf 118209782161559) (lf 8322416647) (lf 118209782161559) (lf 118209782161559)) (node (lf 34638307581975) (lf 1144031961552978006) (lf 34638307581975) (lf 34638307581975)) (node (lf 8191327264458147414166) (lf 8191093036038052151308) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 113643491687329514818043960) (lf 8560280130087163756576) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 53328528777241) (lf 125351171489820) (lf 53328528777241) (lf 53328528777241)) (node (lf 8523341883) (lf 1022405085873045518) (lf 8523341883) (lf 8523341883)) (node (lf 140202833862871) (lf 8560081961807954444302) (lf 140202833862871) (lf 140202833862871)) (node (lf 3293463) (lf 8191327247407931654200) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1613957) (lf 3277145) (lf 1613957) (lf 1613957)) (node (lf 11611234443) (lf 1144009971320455214) (lf 11611234443) (lf 11611234443)) (node (lf 51132458639373) (lf 1022424878559035428) (lf 51132458639373) (lf 51132458639373)) (node (lf 128108407095464) (lf 1044919786012475414) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 1187857) (lf 125353386082332) (lf 1187857) (lf 1187857)) (node (lf 11879686313) (lf 102262903717946) (lf 11879686313) (lf 11879686313)) (node (lf 14430134419) (lf 1022438076188426328) (lf 14430134419) (lf 14430134419)) (node (lf 811091) (lf 103364428283964) (lf 811091) (lf 811091))) (node (node (lf 5973155865) (lf 139646433460231) (lf 5973155865) (lf 5973155865)) (node (lf 1515577) (lf 123152819339360) (lf 1515577) (lf 1515577)) (node (lf 15101272265) (lf 8117414146134136815628) (lf 15101272265) (lf 15101272265)) (node (lf 1148555360443678942) (lf 8560289139485441769508) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 55528894308389) (lf 6862999537914772619308) (lf 55528894308389) (lf 55528894308389)) (node (lf 13356277955) (lf 1022408384810631188) (lf 13356277955) (lf 13356277955)) (node (lf 53332555800609) (lf 675621312126959636) (lf 53332555800609) (lf 53332555800609)) (node (lf 3162407) (lf 8560289152679581302844) (lf 3162407) (lf 3162407)))) (node (node (node (lf 79791760605869320014184452) (lf 3359079) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318390292645) (lf 1026919678603984948) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793800333) (lf 1022418282294476848) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941675) (lf 7674674279463350894614) (lf 1941675) (lf 1941675))) (node (node (lf 11879456909) (lf 1026932874287022156) (lf 11879456909) (lf 11879456909)) (node (lf 12282388643) (lf 9371927886321861476428) (lf 12282388643) (lf 12282388643)) (node (lf 16443482261) (lf 6493920523659648335884) (lf 16443482261) (lf 16443482261)) (node (lf 1859763) (lf 990906277566316624) (lf 1859763) (lf 1859763))) (node (node (lf 119859250946186) (lf 837768490630152220) (lf 119859250946186) (lf 119859250946186)) (node (lf 94905178124558541550665770) (lf 8053981286) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956933029609626) (lf 6789068429939049660430) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162371) (lf 999890383050096678) (lf 3162371) (lf 3162371))) (node (node (lf 1368103) (lf 9371909854331165917228) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 1022418280549646358) (lf 1630279) (lf 1630279)) (node (lf 123709890896033) (lf 6789122476433113088020) (lf 123709890896033) (lf 123709890896033)) (lf 3424565)))) (node (node (node (node (lf 155659) (lf 3350935) (lf 155659) (lf 155659)) (node (lf 7046766631) (lf 9371756733043346669614) (lf 7046766631) (lf 7046766631)) (node (lf 13490512069) (lf 16845586494) (lf 13490512069) (lf 13490512069)) (node (lf 130307766132901) (lf 7674674278363839266836) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 10403045515) (lf 3252619) (lf 10403045515) (lf 10403045515)) (node (lf 34637904994343) (lf 963870383869182006) (lf 34637904994343) (lf 34637904994343)) (node (lf 999913480043151502) (lf 138001326260284) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 7315497005) (lf 747685509408800800) (lf 7315497005) (lf 7315497005))) (node (node (lf 83417800140907063963435012) (lf 125352379449351) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103915996881045) (lf 1008923971121053782) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610110881943) (lf 990876589812842508) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986798679) (lf 846764695037116448) (lf 7986798679) (lf 7986798679))) (node (node (lf 6375858209) (lf 112158239719452) (lf 6375858209) (lf 6375858209)) (node (lf 68723570810925) (lf 124803965501452) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332690034775) (lf 6936696425724523053070) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211535) (lf 8560280138883256778800) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597579) (lf 3490125) (lf 1597579) (lf 1597579)) (node (lf 15637881001) (lf 1008901982364893230) (lf 15637881001) (lf 15637881001)) (node (lf 13758980291) (lf 1022424878290599968) (lf 13758980291) (lf 13758980291)) (node (lf 57731273498697) (lf 8191327227616722354196) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 112711552868493) (lf 3441023) (lf 112711552868493) (lf 112711552868493)) (node (lf 1071952929991475342) (lf 1144014369366966326) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 123709085556881) (lf 1022438074846249028) (lf 123709085556881) (lf 123709085556881)) (node (lf 7584161873) (lf 999890387076890662) (lf 7584161873) (lf 7584161873))) (node (node (lf 963870386017198214) (lf 139646433361927) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 93696104730988573316399126) (lf 1008926171352268890) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798001593970114710) (lf 6789194529629104635916) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007675) (lf 8560081973902582349860) (lf 1007675) (lf 1007675))) (node (node (lf 123156108083344) (lf 8053899292) (lf 123156108083344) (lf 123156108083344)) (node (lf 8523341871) (lf 1022418280012775438) (lf 8523341871) (lf 8523341871)) (node (lf 17114587355) (lf 7969840194643703595022) (lf 17114587355) (lf 17114587355)) (node (lf 3408159) (lf 882808885621538876) (lf 3408159) (lf 3408159)))) (node (node (node (lf 319495) (lf 3391835) (lf 319495) (lf 319495)) (node (lf 12550758563) (lf 837768494254080052) (lf 12550758563) (lf 12550758563)) (node (lf 114912724082885) (lf 1022438072698765348) (lf 114912724082885) (lf 114912724082885)) (node (lf 892971) (lf 7674566193072293806102) (lf 892971) (lf 892971))) (node (node (lf 5435957263) (lf 8053293063) (lf 5435957263) (lf 5435957263)) (node (lf 3691421747) (lf 102262903865402) (lf 3691421747) (lf 3691421747)) (node (lf 14564352197) (lf 1044959922884509788) (lf 14564352197) (lf 14564352197)) (node (lf 2023669) (lf 972880883940524092) (lf 2023669) (lf 2023669))) (node (node (lf 14563877015) (lf 837764092583575580) (lf 14563877015) (lf 14563877015)) (node (lf 11511308765289750364184) (lf 123153624727648) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 52233044189259) (lf 990868890009976844) (lf 52233044189259) (lf 52233044189259)) (node (lf 1148555360443678942) (lf 6936804525309719674918) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 88255274414891845003001860) (lf 9371756731943835041836) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 1022424877485293588) (lf 1613893) (lf 1613893)) (node (lf 6510288977) (lf 8559964871516177481748) (lf 6510288977) (lf 6510288977)) (node (lf 3375405) (lf 8191291225207982391364) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1646727) (lf 3506535) (lf 1646727) (lf 1646727)) (node (lf 103915460059277) (lf 98964100399156) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707800064226900869260) (lf 1022425978875985968) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958059) (lf 846759197478977558) (lf 1958059) (lf 1958059))) (node (node (lf 14027202705) (lf 1026938371845161046) (lf 14027202705) (lf 14027202705)) (node (lf 1482805) (lf 1008918474770874444) (lf 1482805) (lf 1482805)) (node (lf 1098999269854691476) (lf 7231790286609372577804) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 8121131109) (lf 1044953871141371992) (lf 8121131109) (lf 8121131109))) (node (node (lf 51129505521685) (lf 98964099989532) (lf 51129505521685) (lf 51129505521685)) (node (lf 11585104751532957909034) (lf 139646433427558) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332555817037) (lf 693636815516778510) (lf 53332555817037) (lf 53332555817037)) (node (lf 3326211) (lf 8191345251910836518950) (lf 3326211) (lf 3326211))) (node (node (lf 56628540203047) (lf 1008900882853265452) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821732469624815622) (lf 882787996981035030) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1013431976714764448) (lf 7969714097152671875092) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3424567)))) (node (node (node (node (lf 548883) (lf 3227973) (lf 548883) (lf 548883)) (node (lf 3825606697) (lf 819750797746552878) (lf 3825606697) (lf 3825606697)) (node (lf 14027399365) (lf 124809066528856) (lf 14027399365) (lf 14027399365)) (node (lf 130307497435301) (lf 846758097967349780) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 13624369291) (lf 3187075) (lf 13624369291) (lf 13624369291)) (node (lf 34637770711055) (lf 1008906380142968886) (lf 34637770711055) (lf 34637770711055)) (node (lf 1071978770662473870) (lf 1022435875286089788) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 130307430383788) (lf 87971265495072) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 10268876947) (lf 9060712550) (lf 10268876947) (lf 10268876947)) (node (lf 9002857885867424759956) (lf 1026938370838528086) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976631495) (lf 6789122472035066576908) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114783927) (lf 936836688792502304) (lf 17114783927) (lf 17114783927))) (node (node (lf 6375858191) (lf 1008926169741606940) (lf 6375858191) (lf 6375858191)) (node (lf 12685107373) (lf 1022435872064864268) (lf 12685107373) (lf 12685107373)) (node (lf 69825364451415) (lf 8191093037137563779086) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227925) (lf 8117414170323392626744) (lf 3227925) (lf 3227925)))) (node (node (node (lf 7158066364012550996100) (lf 3342673) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959791659) (lf 95665028644910) (lf 3959791659) (lf 3959791659)) (node (lf 1794251) (lf 1022438072430329888) (lf 1794251) (lf 1794251)) (node (lf 66528037642341) (lf 747682210605482006) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 918828891447050372) (lf 3309953) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11215841098488869093392) (lf 1008908578629353530) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6107586627) (lf 1022435875957178438) (lf 6107586627) (lf 6107586627)) (node (lf 111225344864161882050265136) (lf 936845489851727920) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 2214797335) (lf 8322482183) (lf 2214797335) (lf 2214797335)) (node (lf 135802102669479) (lf 119855089844314) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691792317210438467608) (lf 8560081960708442816524) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8389566557) (lf 7674692301558441803812) (lf 8389566557) (lf 8389566557))) (node (node (lf 11476967587) (lf 139646433361948) (lf 11476967587) (lf 11476967587)) (node (lf 12416589985) (lf 1022431474152505358) (lf 12416589985) (lf 12416589985)) (node (lf 53332690051161) (lf 990869989521604622) (lf 53332690051161) (lf 53332690051161)) (node (lf 3211553) (lf 999902477678002236) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1368199) (lf 3539291) (lf 1368199) (lf 1368199)) (node (lf 26941055082509) (lf 963869284357554228) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849485) (lf 1022418281623388198) (lf 121509793849485) (lf 121509793849485)) (node (lf 811083) (lf 738672806421889046) (lf 811083) (lf 811083))) (node (node (lf 3288604689) (lf 95666572148782) (lf 3288604689) (lf 3288604689)) (node (lf 3959873587) (lf 963882477960216652) (lf 3959873587) (lf 3959873587)) (node (lf 14832836805) (lf 6936615359831718608908) (lf 14832836805) (lf 14832836805)) (node (lf 2056439) (lf 107762474844222) (lf 2056439) (lf 2056439))) (node (node (lf 12416458905) (lf 94565516541980) (lf 12416458905) (lf 12416458905)) (node (lf 12416639157) (lf 1144037459111149664) (lf 12416639157) (lf 12416639157)) (node (lf 12765696388745191374922) (lf 8191291194421656813580) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 8523817073) (lf 8560118003799113007142) (lf 8523817073) (lf 8523817073))) (node (node (lf 125906229436579) (lf 837764096207568940) (lf 125906229436579) (lf 125906229436579)) (node (lf 11953940561512800755716) (lf 1022438071625023508) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 123710025212121) (lf 828747003764080660) (lf 123710025212121) (lf 123710025212121)) (node (lf 3408175) (lf 8560280160873489334360) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1384593) (lf 3457387) (lf 1384593) (lf 1384593)) (node (lf 103915728511117) (lf 1144013269855240244) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027415751) (lf 1022439173015715888) (lf 14027415751) (lf 14027415751)) (node (lf 2056363) (lf 7969840199041750106134) (lf 2056363) (lf 2056363))) (node (node (lf 10403094675) (lf 1026943869403299936) (lf 10403094675) (lf 10403094675)) (node (lf 31339638464533) (lf 1026932873280389196) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 8559955859918876213260) (lf 1761367) (lf 1761367)) (node (lf 7852564533) (lf 6789149504627947126816) (lf 7852564533) (lf 7852564533))) (node (node (lf 33537050976269) (lf 100062403674140) (lf 33537050976269) (lf 33537050976269)) (node (lf 1126003273486450842) (lf 139646433460336) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 51133398229021) (lf 8117243010447808053262) (lf 51133398229021) (lf 51133398229021)) (node (lf 3178761) (lf 8191183127821809025072) (lf 3178761) (lf 3178761))) (node (node (lf 88859811120685952419553286) (lf 9371972904725949218860) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 963880284776317062) (lf 1022435872735952918) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 827491) (lf 738671706910261268) (lf 827491) (lf 827491)) (lf 3178809)))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 1204357) (lf 1204357)) (node (lf 11879653543) (lf 837765196256067630) (lf 11879653543) (lf 11879653543)) (node (lf 15638077641) (lf 138003608715358) (lf 15638077641) (lf 15638077641)) (node (lf 9003074083391570215076) (lf 8191201126827155750932) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 42333143965709) (lf 3416479) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318524510351) (lf 1026920778652483638) (lf 97318524510351) (lf 97318524510351)) (node (lf 12396716465226405969936) (lf 124807723647038) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7584210991) (lf 999887088542007328) (lf 7584210991) (lf 7584210991))) (node (node (lf 1237015) (lf 8053981191) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 117655798153302) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 7969714092754625363980) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121032793) (lf 8117504229121800667168) (lf 8121032793) (lf 8121032793))) (node (node (lf 2214830105) (lf 123152148201500) (lf 2214830105) (lf 2214830105)) (node (lf 4228341815) (lf 1022398488803180558) (lf 4228341815) (lf 4228341815)) (node (lf 123710025195735) (lf 6936768483318561112078) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162391) (lf 990893079265787960) (lf 3162391) (lf 3162391)))) (node (node (node (lf 565253) (lf 3539287) (lf 565253) (lf 565253)) (node (lf 3959775243) (lf 95665834033198) (lf 3959775243) (lf 3959775243)) (node (lf 1679437) (lf 1022413883442593828) (lf 1679437) (lf 1679437)) (node (lf 15638233256) (lf 936833394955386902) (lf 15638233256) (lf 15638233256))) (node (node (lf 9961448974183116652550) (lf 117656804573212) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11216124826914660876304) (lf 1026922977675739194) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1728707) (lf 1022435876628267088) (lf 1728707) (lf 1728707)) (node (lf 958515) (lf 101165405028408) (lf 958515) (lf 958515))) (node (node (lf 3825410069) (lf 139646433427463) (lf 3825410069) (lf 3825410069)) (node (lf 1107986675685277846) (lf 1144034160576266330) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 12691900407449987383320) (lf 8117396131735627300876) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2089087) (lf 999889283538468900) (lf 2089087) (lf 2089087))) (node (node (lf 12013887651) (lf 8264925065921484406828) (lf 12013887651) (lf 12013887651)) (node (lf 12617908384) (lf 1022399588717477908) (lf 12617908384) (lf 12617908384)) (node (lf 53332690018337) (lf 6051207677487115059220) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195173) (lf 8117540273311982485564) (lf 3195173) (lf 3195173)))) (node (node (node (lf 598033) (lf 3391845) (lf 598033) (lf 598033)) (node (lf 90673421238059478307651620) (lf 1008905280631341108) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306960662733) (lf 1022431475763118118) (lf 130306960662733) (lf 130306960662733)) (node (lf 1958125) (lf 8117315072439892623382) (lf 1958125) (lf 1958125))) (node (node (lf 10805715087) (lf 1026920779524898870) (lf 10805715087) (lf 10805715087)) (node (lf 12550840499) (lf 8265123241897275113548) (lf 12550840499) (lf 12550840499)) (node (lf 14564237461) (lf 8559928838321111941132) (lf 14564237461) (lf 14564237461)) (node (lf 2056419) (lf 122056126218302) (lf 2056419) (lf 2056419))) (node (node (lf 120409073868939) (lf 1026916379263352860) (lf 120409073868939) (lf 120409073868939)) (node (lf 12416622761) (lf 1144039658134306916) (lf 12416622761) (lf 12416622761)) (node (lf 122610245066907) (lf 8560280119092047478796) (lf 122610245066907) (lf 122610245066907)) (node (lf 8389599329) (lf 8560136018197622521894) (lf 8389599329) (lf 8389599329))) (node (node (lf 8412490009117514285188) (lf 918828889500385324) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125907840344261) (lf 1022405086409916438) (lf 125907840344261) (lf 125907840344261)) (node (lf 123710025179297) (lf 990876590349713428) (lf 123710025179297) (lf 123710025179297)) (lf 3211569))) (node (node (node (lf 1646761) (lf 3482023) (lf 1646761) (lf 1646761)) (node (lf 130303739076749) (lf 8264979114614571089974) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027382927) (lf 1022424879901212728) (lf 14027382927) (lf 14027382927)) (node (lf 8389533805) (lf 936831191234363414) (lf 8389533805) (lf 8389533805))) (node (node (lf 12013723795) (lf 123154228772960) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593222676) (lf 112158508449868) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 52232641372183) (lf 8117243009348296425484) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023543) (lf 6936768493214165762080) (lf 2023543) (lf 2023543))) (node (node (lf 10478164998020239958036) (lf 102262098051100) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1548349) (lf 1022399588180606988) (lf 1548349) (lf 1548349)) (node (lf 68725987057693) (lf 846761401870942222) (lf 68725987057693) (lf 68725987057693)) (node (lf 3293449) (lf 7674692308155511570480) (lf 3293449) (lf 3293449))) (node (node (lf 783718705347707014) (lf 1144008871808729132) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5973286983) (lf 124805308432416) (lf 5973286983) (lf 5973286983)) (node (lf 1859779) (lf 8117315071340380995604) (lf 1859779) (lf 1859779)) (lf 3309881))))) (node (node (node (node (node (lf 286725) (lf 3473723) (lf 286725) (lf 286725)) (node (lf 2751782949) (lf 8264952088618760306734) (lf 2751782949) (lf 2751782949)) (node (lf 5973352521) (lf 124806919045176) (lf 5973352521) (lf 5973352521)) (node (lf 107598678076773038304280612) (lf 8560081965106489327636) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 10403029131) (lf 3473779) (lf 10403029131) (lf 10403029131)) (node (lf 8707709974640019669132) (lf 918834387595395126) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966907023) (lf 1022439173552586808) (lf 14966907023) (lf 14966907023)) (node (lf 7315693613) (lf 8560262110191096102934) (lf 7315693613) (lf 7315693613))) (node (node (lf 1220629) (lf 125353386098788) (lf 1220629) (lf 1220629)) (node (lf 103916265447573) (lf 981902374027870294) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610110882003) (lf 846761401736724492) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523800679) (lf 828750296527601696) (lf 8523800679) (lf 8523800679))) (node (node (lf 6375612439) (lf 1008918473160097820) (lf 6375612439) (lf 6375612439)) (node (lf 68723570860077) (lf 1022413881831981068) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101305037) (lf 999883789201817614) (lf 15101305037) (lf 15101305037)) (node (lf 3260685) (lf 990888681219276848) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597575) (lf 3375437) (lf 1597575) (lf 1597575)) (node (lf 15637749925) (lf 1008901980888498222) (lf 15637749925) (lf 15637749925)) (node (lf 6107521091) (lf 1022418281220735008) (lf 6107521091) (lf 6107521091)) (node (lf 1908841) (lf 1044916484390240276) (lf 1908841) (lf 1908841))) (node (node (lf 81000834017453136196747268) (lf 3359103) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8781442908838841073806) (lf 1144014369366868022) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15101206729) (lf 1022425980218163268) (lf 15101206729) (lf 15101206729)) (node (lf 17114718383) (lf 1044925283839049764) (lf 17114718383) (lf 17114718383))) (node (node (lf 118209782145171) (lf 9060712560) (lf 118209782145171) (lf 118209782145171)) (node (lf 93696104730989123407855654) (lf 1144031961553010774) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061571222) (lf 8560027917512914272268) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1024123) (lf 6936723459416915230756) (lf 1024123) (lf 1024123))) (node (node (lf 10625756950164750401552) (lf 125351842578460) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 4228309039) (lf 1022407284896333838) (lf 4228309039) (lf 4228309039)) (node (lf 17114603743) (lf 6936804512115580141582) (lf 17114603743) (lf 17114603743)) (node (lf 3326231) (lf 8560262128882793775160) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1105927) (lf 3293529) (lf 1105927) (lf 1105927)) (node (lf 11745452195) (lf 6863008549512073887796) (lf 11745452195) (lf 11745452195)) (node (lf 100344827939109294114947140) (lf 1022425978070679588) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909421) (lf 6493974572352735019030) (lf 909421) (lf 909421))) (node (node (lf 1140973581) (lf 6845333511) (lf 1140973581) (lf 1140973581)) (node (lf 11879686289) (lf 102262635364410) (lf 11879686289) (lf 11879686289)) (node (lf 14698569923) (lf 1022439175700070488) (lf 14698569923) (lf 14698569923)) (node (lf 811059) (lf 882808891392950332) (lf 811059) (lf 811059))) (node (node (lf 10268893333) (lf 139647037456508) (lf 10268893333) (lf 10268893333)) (node (lf 31339772813337) (lf 123153356210272) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101272217) (lf 8191201122429109239820) (lf 15101272217) (lf 15101272217)) (node (lf 140204511772910) (lf 6936768496512700645414) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 55528894341157) (lf 8264952087519248678956) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624713411) (lf 1022413882368851988) (lf 13624713411) (lf 13624713411)) (node (lf 6510321745) (lf 7674521155976508391444) (lf 6510321745) (lf 6510321745)) (node (lf 3211559) (lf 1044949469739221054) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1187975) (lf 3408231) (lf 1187975) (lf 1187975)) (node (lf 103915728511147) (lf 1026919679140855860) (lf 103915728511147) (lf 103915728511147)) (node (lf 130306960629901) (lf 1022420481317765168) (lf 130306960629901) (lf 130306960629901)) (node (lf 1958115) (lf 8117396137233185439766) (lf 1958115) (lf 1958115))) (node (node (lf 14026940557) (lf 112159246565452) (lf 14026940557) (lf 14026940557)) (node (lf 12282388627) (lf 8412724216084984234060) (lf 12282388627) (lf 12282388627)) (node (lf 16443285653) (lf 6789068428839538032652) (lf 16443285653) (lf 16443285653)) (node (lf 1728691) (lf 1044949473094860880) (lf 1728691) (lf 1728691))) (node (node (lf 981886983751221386) (lf 1026919677798285340) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 11585104751533025091634) (lf 8322416742) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9224362949183415074970) (lf 666610814337318926) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195139) (lf 1044926379994890278) (lf 3195139) (lf 3195139))) (node (node (lf 30239724216359) (lf 981879285088993324) (lf 30239724216359) (lf 30239724216359)) (node (lf 56630687883331) (lf 1022420479572934678) (lf 56630687883331) (lf 56630687883331)) (node (lf 123709622460577) (lf 6936696429023057936404) (lf 123709622460577) (lf 123709622460577)) (lf 3473717)))) (node (node (node (node (lf 286731) (lf 3547567) (lf 286731) (lf 286731)) (node (lf 3288670245) (lf 6863008546213539004462) (lf 3288670245) (lf 3288670245)) (node (lf 14027399367) (lf 124807724351556) (lf 14027399367) (lf 14027399367)) (node (lf 134705812644037) (lf 7969822183543728963604) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 11476787339) (lf 3408249) (lf 11476787339) (lf 11476787339)) (node (lf 26941189316623) (lf 963870384137617462) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071971074081079438) (lf 1022424880169648188) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 15906676941) (lf 792721505682587680) (lf 15906676941) (lf 15906676941))) (node (node (lf 10182728842672787832836) (lf 9060614246) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 134702322458773) (lf 1008923971792142422) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415303) (lf 999883789067599884) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986798647) (lf 8117414157129253093408) (lf 7986798647) (lf 7986798647))) (node (node (lf 4228046863) (lf 112158508154908) (lf 4228046863) (lf 4228046863)) (node (lf 68723570810909) (lf 1022424876948422668) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510338139) (lf 7674566188674247294990) (lf 6510338139) (lf 6510338139)) (node (lf 3244303) (lf 846777889176649784) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335443) (lf 3211601) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 1026916379398012974) (lf 1400875) (lf 1400875)) (node (lf 14698520779) (lf 1022425977802244128) (lf 14698520779) (lf 14698520779)) (node (lf 57731273498665) (lf 8560262109091584475156) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 774698310208405636) (lf 3473791) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1450033) (lf 918836586887086138) (lf 1450033) (lf 1450033)) (node (lf 1008921229187940496) (lf 1022439174357893188) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7584161841) (lf 1044926383350677542) (lf 7584161841) (lf 7584161841))) (node (node (lf 963870385950048390) (lf 139647037456496) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101717107957927) (lf 1008926171620704346) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777753) (lf 6936768482219049484300) (lf 1777753) (lf 1777753)) (node (lf 2089211) (lf 828752495550857252) (lf 2089211) (lf 2089211))) (node (node (lf 1335331) (lf 8322334748) (lf 1335331) (lf 1335331)) (node (lf 12685090993) (lf 124804099719182) (lf 12685090993) (lf 12685090993)) (node (lf 17114587351) (lf 8117414147233648443406) (lf 17114587351) (lf 17114587351)) (node (lf 3440927) (lf 936852081955291196) (lf 3440927) (lf 3440927)))) (node (node (node (lf 581639) (lf 3440987) (lf 581639) (lf 581639)) (node (lf 12550758539) (lf 837768495059386420) (lf 12550758539) (lf 12550758539)) (node (lf 121510062301387) (lf 1022439172210409508) (lf 121510062301387) (lf 121510062301387)) (node (lf 909411) (lf 8117288050842128351254) (lf 909411) (lf 909411))) (node (node (lf 2214731789) (lf 9060679708) (lf 2214731789) (lf 2214731789)) (node (lf 3959857203) (lf 1144016568390189114) (lf 3959857203) (lf 3959857203)) (node (lf 14564352149) (lf 1044959923018727518) (lf 14564352149) (lf 14564352149)) (node (lf 2007267) (lf 990895282450038844) (lf 2007267) (lf 2007267))) (node (node (lf 10805780629) (lf 918828887084204060) (lf 10805780629) (lf 10805780629)) (node (lf 94300641405253634983526424) (lf 1144037459111051360) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 104576584825608357357961290) (lf 999876089398935564) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8523849849) (lf 828753595062485030) (lf 8523849849) (lf 8523849849))) (node (node (lf 88255274414894044227608580) (lf 6863008545114027376684) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 55530505183301) (lf 1022425976996937748) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332287299617) (lf 720660612706992148) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440941) (lf 8191345268403510935620) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1253509) (lf 3260777) (lf 1253509) (lf 1253509)) (node (lf 103915728511141) (lf 1144013269855158324) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898132620) (lf 1022431476434206768) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859787) (lf 7231970436092025864214) (lf 1859787) (lf 1859787))) (node (node (lf 1204243) (lf 117656804704342) (lf 1204243) (lf 1204243)) (node (lf 29140480991253) (lf 1008918475039309900) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098997070428668052) (lf 7674512144379207122956) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 8121131061) (lf 999920073890840668) (lf 8121131061) (lf 8121131061))) (node (node (lf 33537319477261) (lf 98964368424988) (lf 33537319477261) (lf 33537319477261)) (node (lf 103916399648923) (lf 139646433460326) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725987057755) (lf 6789077437138304417806) (lf 68725987057755) (lf 68725987057755)) (node (lf 3416479) (lf 6936804530807277813808) (lf 3416479) (lf 3416479))) (node (node (lf 88858040197222780681601030) (lf 1026915280557473836) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12027736550504451858438) (lf 1022424877619511318) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1013431976714698912) (lf 8117288049742616723476) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3473719)))) (node (node (node (node (lf 548899) (lf 3260741) (lf 548899) (lf 548899)) (node (lf 7046832169) (lf 819750798014988334) (lf 7046832169) (lf 7046832169)) (node (lf 14564270277) (lf 124809334964316) (lf 14564270277) (lf 14564270277)) (node (lf 9003074085041039229124) (lf 7674692292762348781588) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026049777679) (lf 1008906380411404342) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712209) (lf 1022438074309378108) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 936836693758705696) (lf 1957999) (lf 1957999))) (node (node (lf 12147925139) (lf 139647037456486) (lf 12147925139) (lf 12147925139)) (node (lf 9002839869819446395028) (lf 1026938371106963542) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609976631447) (lf 6936696424625011425292) (lf 122609976631447) (lf 122609976631447)) (node (lf 16577650871) (lf 990879885126254624) (lf 16577650871) (lf 16577650871))) (node (node (lf 1288081174635479062) (lf 119854821228572) (lf 1288081174635479062) (lf 1288081174635479062)) (node (lf 12685058221) (lf 1022438071088152588) (lf 12685058221) (lf 12685058221)) (node (lf 6376087639) (lf 6936723447322287325198) (lf 6376087639) (lf 6376087639)) (node (lf 3277077) (lf 8560136028093227171896) (lf 3277077) (lf 3277077)))) (node (node (node (lf 106501) (lf 3408215) (lf 106501) (lf 106501)) (node (lf 3020251147) (lf 95665565515822) (lf 3020251147) (lf 3020251147)) (node (lf 1663115) (lf 1022439171941974048) (lf 1663115) (lf 1663115)) (node (lf 66527500738633) (lf 792718206879268886) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 918828891648401540) (lf 94567060045852) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 91882494582086001678942224) (lf 1008908579166224442) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6107586579) (lf 1022438074980466758) (lf 6107586579) (lf 6107586579)) (node (lf 974965) (lf 990888685380272176) (lf 974965) (lf 974965))) (node (node (lf 3825410071) (lf 9060712568) (lf 3825410071) (lf 3825410071)) (node (lf 135802102669463) (lf 1144034160576168026) (lf 135802102669463) (lf 135802102669463)) (node (lf 12691900407449987498008) (lf 6936804511016068513804) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 8389566525) (lf 8560136017098110894116) (lf 8389566525) (lf 8389566525))) (node (node (lf 12013838499) (lf 8322482204) (lf 12013838499) (lf 12013838499)) (node (lf 103366442483872) (lf 1022435872199081998) (lf 103366442483872) (lf 103366442483872)) (node (lf 53332690051105) (lf 999877188910563342) (lf 53332690051105) (lf 53332690051105)) (node (lf 3244321) (lf 1044938474622795836) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1630343) (lf 3318163) (lf 1630343) (lf 1630343)) (node (lf 33538393350157) (lf 981883683135504436) (lf 33538393350157) (lf 33538393350157)) (node (lf 121510062301381) (lf 124805710331942) (lf 121510062301381) (lf 121510062301381)) (node (lf 811051) (lf 6936723451720333836310) (lf 811051) (lf 811051))) (node (node (lf 5436088337) (lf 1144009971924451374) (lf 5436088337) (lf 5436088337)) (node (lf 3691405347) (lf 963882478497087564) (lf 3691405347) (lf 3691405347)) (node (lf 16443482329) (lf 639588117061419020) (lf 16443482329) (lf 16443482329)) (node (lf 2023651) (lf 114359544709182) (lf 2023651) (lf 2023651))) (node (node (lf 14563942553) (lf 94566053412892) (lf 14563942553) (lf 14563942553)) (node (lf 101717107974313) (lf 125352647901284) (lf 101717107974313) (lf 101717107974313)) (node (lf 12765696389844703002698) (lf 8560226075896518934540) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 8523817057) (lf 846767993571999782) (lf 8523817057) (lf 8523817057))) (node (node (lf 99517413531813) (lf 837764096744439852) (lf 99517413531813) (lf 99517413531813)) (node (lf 13758931139) (lf 1022439171136667668) (lf 13758931139) (lf 13758931139)) (node (lf 123710025212113) (lf 846761402273595412) (lf 123710025212113) (lf 123710025212113)) (node (lf 3440943) (lf 8560289168072744091736) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1646737) (lf 3539307) (lf 1646737) (lf 1646737)) (node (lf 130304812916909) (lf 98964368982068) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027415695) (lf 1044959919931719728) (lf 14027415695) (lf 14027415695)) (node (lf 1663147) (lf 8117414151631694954518) (lf 1663147) (lf 1663147))) (node (node (lf 12013707411) (lf 123154362843232) (lf 12013707411) (lf 12013707411)) (node (lf 33538661720085) (lf 112157703061580) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232775721031) (lf 5903633720499123699724) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007269) (lf 6936723457217891975200) (lf 2007269) (lf 2007269))) (node (node (lf 51129237020685) (lf 100063880069148) (lf 51129237020685) (lf 51129237020685)) (node (lf 1126003273486385306) (lf 139646433460344) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 68725718605853) (lf 720660612304338958) (lf 68725718605853) (lf 68725718605853)) (node (lf 3211529) (lf 846773491130138672) (lf 3211529) (lf 3211529))) (node (node (lf 100617059377319) (lf 1144008871808647212) (lf 100617059377319) (lf 100617059377319)) (node (lf 1646665) (lf 1022438071759241238) (lf 1646665) (lf 1646665)) (node (lf 843875) (lf 7674584206371291693076) (lf 843875) (lf 843875)) (lf 3211577)))) (node (node (node (node (lf 1335429) (lf 3227975) (lf 1335429) (lf 1335429)) (node (lf 12416524455) (lf 837765196524503086) (lf 12416524455) (lf 12416524455)) (node (lf 15638143177) (lf 127558583795816) (lf 15638143177) (lf 15638143177)) (node (lf 57731273252903) (lf 8560136008302017871892) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 42334217805837) (lf 3441021) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524477583) (lf 100063612026934) (lf 97318524477583) (lf 97318524477583)) (node (lf 12396716473473078722576) (lf 124808529051710) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 8523735143) (lf 1044923084815794208) (lf 8523735143) (lf 8523735143))) (node (node (lf 5838921751) (lf 9060679792) (lf 5838921751) (lf 5838921751)) (node (lf 34638441930791) (lf 117656066588758) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804653068439) (lf 8117288045344570212364) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121032761) (lf 8560226086891635212320) (lf 8121032761) (lf 8121032761))) (node (node (lf 2214830097) (lf 123152819290140) (lf 2214830097) (lf 2214830097)) (node (lf 69823216705591) (lf 1022399588314824718) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101321435) (lf 7674638246268285353998) (lf 15101321435) (lf 15101321435)) (node (lf 3211543) (lf 999900278654746680) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1155205) (lf 3178841) (lf 1155205) (lf 1155205)) (node (lf 11745468587) (lf 1144009971320356910) (lf 11745468587) (lf 11745468587)) (node (lf 51132727140421) (lf 1022418281489170468) (lf 51132727140421) (lf 51132727140421)) (node (lf 128108407095464) (lf 972862191974416406) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 96216999387275) (lf 123151744991239) (lf 96216999387275) (lf 96216999387275)) (node (lf 11879702701) (lf 9371972912422530613306) (lf 11879702701) (lf 11879702701)) (node (lf 1728659) (lf 1022438075651555408) (lf 1728659) (lf 1728659)) (node (lf 974947) (lf 990893083426783288) (lf 974947) (lf 974947))) (node (node (lf 5972893717) (lf 139647037456504) (lf 5972893717) (lf 5972893717)) (node (lf 9076626847213796245654) (lf 1026943867188707424) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272279) (lf 8191183108030599725068) (lf 15101272279) (lf 15101272279)) (node (lf 8523604031) (lf 8560226089090658467876) (lf 8523604031) (lf 8523604031))) (node (node (lf 8338730055520019054755) (lf 783720900679024684) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12349472928) (lf 124804905730068) (lf 12349472928) (lf 12349472928)) (node (lf 53332689952801) (lf 6124994653782087483412) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227941) (lf 8191327249606954909756) (lf 3227941) (lf 3227941)))) (node (node (node (lf 335897) (lf 3424613) (lf 335897) (lf 335897)) (node (lf 90673421238059478307651596) (lf 1008905280899776564) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121510062301325) (lf 1022435873809694758) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941731) (lf 6936768487716607623190) (lf 1941731) (lf 1941731))) (node (node (lf 11879456911) (lf 100064484442166) (lf 11879456911) (lf 11879456911)) (node (lf 12148170915) (lf 8412697194487219961932) (lf 12148170915) (lf 12148170915)) (node (lf 16443449493) (lf 5534689831825006821388) (lf 16443449493) (lf 16443449493)) (node (lf 2056403) (lf 127553684439102) (lf 2056403) (lf 2056403))) (node (node (lf 102264984453258) (lf 95664357097500) (lf 102264984453258) (lf 102264984453258)) (node (lf 12416622745) (lf 125352648048740) (lf 12416622745) (lf 12416622745)) (node (lf 122610245001371) (lf 5534689832924518449166) (lf 122610245001371) (lf 122610245001371)) (node (lf 8389533793) (lf 936839987327385638) (lf 8389533793) (lf 8389533793))) (node (node (lf 8412526037914533249156) (lf 918828890305691692) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15369576645) (lf 1022407285433204758) (lf 15369576645) (lf 15369576645)) (node (lf 123710025113761) (lf 999883789604470804) (lf 123710025113761) (lf 123710025113761)) (lf 3244337))) (node (node (node (lf 7379454317793767374980) (lf 3506545) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 6936768500368374268044) (lf 837769594302578742) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040845521) (lf 1022425979412856888) (lf 16040845521) (lf 16040845521)) (node (lf 7584194637) (lf 972859988790198294) (lf 7584194637) (lf 7584194637))) (node (node (lf 14161207443) (lf 123153356161031) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740197) (lf 1144026463994773580) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215151174) (lf 720660612170121228) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523817079) (lf 7674638256163890004000) (lf 8523817079) (lf 8523817079))) (node (node (lf 10478164998020239958028) (lf 102262634922012) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 33539064504365) (lf 124804905664524) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725718491165) (lf 84671925305358) (lf 68725718491165) (lf 68725718491165)) (node (lf 3326217) (lf 7969840213335401267248) (lf 3326217) (lf 3326217))) (node (node (lf 819747502366670982) (lf 94566322470956) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 7047028807) (lf 137999447965728) (lf 7047028807) (lf 7047028807)) (node (lf 1859747) (lf 6936768486617095995412) (lf 1859747) (lf 1859747)) (lf 3326265))))) (node (node (node (node (node (lf 548869) (lf 3506491) (lf 548869) (lf 548869)) (node (lf 3288670247) (lf 810743597954924590) (lf 3288670247) (lf 3288670247)) (node (lf 7047094345) (lf 124807187480636) (lf 7047094345) (lf 7047094345)) (node (lf 107598678076771388835266596) (lf 6936804515414115024916) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 11476770955) (lf 3506547) (lf 11476770955) (lf 11476770955)) (node (lf 8707709976289488437388) (lf 918834387863830582) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040845455) (lf 1044959920468590648) (lf 16040845455) (lf 16040845455)) (node (lf 8389501005) (lf 8191345243114743496726) (lf 8389501005) (lf 8389501005))) (node (node (lf 29139004465171) (lf 125353386180708) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973625493) (lf 981902374833176662) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110881991) (lf 84671791087628) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523800663) (lf 8117396142730743578656) (lf 8523800663) (lf 8523800663))) (node (node (lf 4228128783) (lf 1026932871938015260) (lf 4228128783) (lf 4228128783)) (node (lf 68723570860061) (lf 1022418279878557708) (lf 68723570860061) (lf 68723570860061)) (node (lf 123160135155916) (lf 1044919785475604494) (lf 123160135155916) (lf 123160135155916)) (node (lf 3293453) (lf 999895880608235568) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204363) (lf 3440973) (lf 1204363) (lf 1204363)) (node (lf 12416589993) (lf 1008901981559586862) (lf 12416589993) (lf 12416589993)) (node (lf 6107521035) (lf 1022420480244023328) (lf 6107521035) (lf 6107521035)) (node (lf 62129454243941) (lf 8117504222524730900500) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 81000834017453136398098436) (lf 3383707) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1071953480082866318) (lf 100063880609846) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 15101206673) (lf 1022431477776384068) (lf 15101206673) (lf 15101206673)) (node (lf 1958063) (lf 91269800378406) (lf 1958063) (lf 1958063))) (node (node (lf 819738705199775878) (lf 139646433361925) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 93696104730989123407855638) (lf 8412724223781565628506) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076770979996205891734) (lf 6936723446222775697420) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1040507) (lf 6936768495413189017636) (lf 1040507) (lf 1040507))) (node (node (lf 15100813465) (lf 125352379449372) (lf 15100813465) (lf 15100813465)) (node (lf 69823216672815) (lf 1022408384407977998) (lf 69823216672815) (lf 69823216672815)) (node (lf 14967070935) (lf 8191183109130111352846) (lf 14967070935) (lf 14967070935)) (node (lf 3490077) (lf 8560280143281303289912) (lf 3490077) (lf 3490077)))) (node (node (node (lf 122887) (lf 3342681) (lf 122887) (lf 122887)) (node (lf 12550791339) (lf 9371765743541136310324) (lf 12550791339) (lf 12550791339)) (node (lf 100344827939109294114947084) (lf 1022431475628900388) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 893027) (lf 6789122477532624715798) (lf 893027) (lf 893027))) (node (node (lf 2214731791) (lf 9060532252) (lf 2214731791) (lf 2214731791)) (node (lf 797232803100295312) (lf 102262903799866) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14698569875) (lf 1044959922616074328) (lf 14698569875) (lf 14698569875)) (node (lf 679987) (lf 891816090647707708) (lf 679987) (lf 679987))) (node (node (lf 10805780631) (lf 810742494416699420) (lf 10805780631) (lf 10805780631)) (node (lf 66524279136309) (lf 123153624645728) (lf 66524279136309) (lf 66524279136309)) (node (lf 1008925627905540248) (lf 8560136003903971360780) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 140204511772894) (lf 8117360117232259432486) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 88253503491431971867082756) (lf 810742498443296812) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161600707) (lf 1022418280415428628) (lf 14161600707) (lf 14161600707)) (node (lf 53332555735073) (lf 7969669061156398088212) (lf 53332555735073) (lf 53332555735073)) (node (lf 3227943) (lf 1044953867785797694) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1253511) (lf 3424615) (lf 1253511) (lf 1253511)) (node (lf 97318390292621) (lf 9371972909123995729972) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132676) (lf 1130506872374657072) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056431) (lf 8191183113528157863958) (lf 2056431) (lf 2056431))) (node (node (lf 11879587985) (lf 112159246712908) (lf 11879587985) (lf 11879587985)) (node (lf 12550824099) (lf 1008918473562914892) (lf 12550824099) (lf 12550824099)) (node (lf 1098999269854691524) (lf 6936642381429482881036) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 9224480056518695862450) (lf 990910675612827736) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 18143888187405) (lf 98962892029980) (lf 18143888187405) (lf 18143888187405)) (node (lf 11585104751533025091626) (lf 139646433362022) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 9224371956382669815962) (lf 8117234003248553295886) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227907) (lf 8191327237512327004198) (lf 3227907) (lf 3227907))) (node (node (lf 56628003282983) (lf 1008900882047959084) (lf 56628003282983) (lf 56628003282983)) (node (lf 12027664485213765386246) (lf 1130506870629826582) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1013431976714764496) (lf 720657308400746516) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3522869)))) (node (node (node (node (lf 548875) (lf 3178821) (lf 548875) (lf 548875)) (node (lf 3825541157) (lf 8264961095818015064110) (lf 3825541157) (lf 3825541157)) (node (lf 14564270279) (lf 124807858569286) (lf 14564270279) (lf 14564270279)) (node (lf 134705812644005) (lf 8117396136133673811988) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 13624270987) (lf 3424633) (lf 13624270987) (lf 13624270987)) (node (lf 34637904994319) (lf 8412724203990356328502) (lf 34637904994319) (lf 34637904994319)) (node (lf 1071978771065159822) (lf 1022425979681292348) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 15906676909) (lf 828750302701617184) (lf 15906676909) (lf 15906676909))) (node (node (lf 10182836929063844724740) (lf 8053899269) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 6936804533563976614036) (lf 1008923972329013334) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441649815) (lf 1044919785341386764) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986667575) (lf 8191201133424225517600) (lf 7986667575) (lf 7986667575))) (node (node (lf 6375530511) (lf 1008923970718318620) (lf 6375530511) (lf 6375530511)) (node (lf 68723570745373) (lf 1022425976460066828) (lf 68723570745373) (lf 68723570745373)) (node (lf 6510338135) (lf 8117288046444081840142) (lf 6510338135) (lf 6510338135)) (node (lf 3178773) (lf 7674692312553558081592) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597587) (lf 3244369) (lf 1597587) (lf 1597587)) (node (lf 3154485291) (lf 1026916380069101614) (lf 3154485291) (lf 3154485291)) (node (lf 13758980235) (lf 1022431475360464928) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642343) (lf 8560280123490093989908) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 918813498284261508) (lf 3506559) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941189365777) (lf 963872583160873018) (lf 26941189365777) (lf 26941189365777)) (node (lf 6107619411) (lf 1044959921273897028) (lf 6107619411) (lf 6107619411)) (node (lf 62129454063665) (lf 846773497304154160) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1253401) (lf 8322482181) (lf 1253401) (lf 1253401)) (node (lf 101717107957911) (lf 1026940569324912730) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769431) (lf 7674638245168773726220) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056411) (lf 7674674287159932289060) (lf 2056411) (lf 2056411))) (node (node (lf 2617548835) (lf 8053981212) (lf 2617548835) (lf 2617548835)) (node (lf 12685090977) (lf 1022424877082640398) (lf 12685090977) (lf 12685090977)) (node (lf 1144037465621479638) (lf 8191201123528620867598) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3490079) (lf 972880879511126076) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1171591) (lf 3473755) (lf 1171591) (lf 1171591)) (node (lf 1417261) (lf 9371783757939645825076) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 1044959919126413348) (lf 114912724082829) (lf 114912724082829)) (node (lf 909387) (lf 8560009908611962896406) (lf 909387) (lf 909387))) (node (node (lf 3288473613) (lf 9060712476) (lf 3288473613) (lf 3288473613)) (node (lf 3557187619) (lf 1144016568390221882) (lf 3557187619) (lf 3557187619)) (node (lf 14832787653) (lf 5460875833932270125068) (lf 14832787653) (lf 14832787653)) (node (lf 2007251) (lf 999902481704796220) (lf 2007251) (lf 2007251))) (node (node (lf 12416393365) (lf 1008900880973791260) (lf 12416393365) (lf 12416393365)) (node (lf 11511308765289750265880) (lf 123153624793184) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 12765696389844770185298) (lf 8191237151226128269324) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 8523849841) (lf 7674674288259443916838) (lf 8523849841) (lf 8523849841))) (node (node (lf 99517413499043) (lf 9371765739143089799212) (lf 99517413499043) (lf 99517413499043)) (node (lf 11953832472922519257092) (lf 1022431474555158548) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 6510288929) (lf 747682210471264276) (lf 6510288929) (lf 6510288929)) (node (lf 3457325) (lf 8191345275000580702288) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1646725) (lf 3359083) (lf 1646725) (lf 1646725)) (node (lf 97318390243469) (lf 98964100481076) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854107422429315212) (lf 1022435874480783408) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859755) (lf 7305757412386998288406) (lf 1859755) (lf 1859755))) (node (node (lf 1543675923) (lf 117656804786262) (lf 1543675923) (lf 1543675923)) (node (lf 33538930286629) (lf 1026932872072429644) (lf 33538930286629) (lf 33538930286629)) (node (lf 1098999269451923604) (lf 8117234002149041668108) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8389566565) (lf 1044956070164627548) (lf 8389566565) (lf 8389566565))) (node (node (lf 51129505521677) (lf 1144013269854748700) (lf 51129505521677) (lf 51129505521677)) (node (lf 103916399583387) (lf 8322482288) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555816989) (lf 6936651389728249266190) (lf 53332555816989) (lf 53332555816989)) (node (lf 3514795) (lf 828759092620623920) (lf 3514795) (lf 3514795))) (node (node (lf 88859811084653856798556166) (lf 1026915281094344748) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14430052551) (lf 1022425977131155478) (lf 14430052551) (lf 14430052551)) (node (lf 1013431976446263456) (lf 8191075026037589147668) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3506487)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046897705) (lf 9371765740242601426990) (lf 7046897705) (lf 7046897705)) (node (lf 15638012101) (lf 138003474497628) (lf 15638012101) (lf 15638012101)) (node (lf 9003074085041039229092) (lf 7969840197942238478356) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1155085) (lf 3375485) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122169894) (lf 9371954895824997842998) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62128917192781) (lf 1022439173821022268) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211047) (lf 972865490777735200) (lf 7584211047) (lf 7584211047))) (node (node (lf 12147957909) (lf 8053981189) (lf 12147957909) (lf 12147957909)) (node (lf 9002857884217955877012) (lf 117655261200470) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 118211661586583) (lf 720652910354235404) (lf 118211661586583) (lf 118211661586583)) (node (lf 139654554370230) (lf 999887084515213344) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 1288081174635397134) (lf 119855089664028) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 103916332548268) (lf 1022439170599796748) (lf 103916332548268) (lf 103916332548268)) (node (lf 8523604059) (lf 8117315068041846112270) (lf 8523604059) (lf 8523604059)) (node (lf 3293461) (lf 936849882932035640) (lf 3293461) (lf 3293461)))) (node (node (node (lf 172037) (lf 3424599) (lf 172037) (lf 172037)) (node (lf 3959808043) (lf 1144009971320274990) (lf 3959808043) (lf 3959808043)) (node (lf 14698504387) (lf 1044959918857977888) (lf 14698504387) (lf 14698504387)) (node (lf 108807751488355205353373736) (lf 846761402407813142) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1171471) (lf 98959536390151) (lf 1171471) (lf 1171471)) (node (lf 11216124826914795126800) (lf 1008908579434659898) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1761491) (lf 1022439174492110918) (lf 1761491) (lf 1761491)) (node (lf 958563) (lf 1044931880908816432) (lf 958563) (lf 958563))) (node (node (lf 5972893719) (lf 139646433427461) (lf 5972893719) (lf 5972893719)) (node (lf 828762948696850582) (lf 119855089909850) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 12691900403601495359512) (lf 828739301411323916) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8389369917) (lf 936838887815757860) (lf 8389369917) (lf 8389369917))) (node (node (lf 11476983971) (lf 139646433427484) (lf 11476983971) (lf 11476983971)) (node (lf 12617973936) (lf 1022438071222370318) (lf 12617973936) (lf 12617973936)) (node (lf 53332690018385) (lf 8191345238716696985614) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326241) (lf 8117459208518689669180) (lf 3326241) (lf 3326241)))) (node (node (node (lf 204817) (lf 3514795) (lf 204817) (lf 204817)) (node (lf 33538124849165) (lf 9371927873127721943092) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306155323589) (lf 1022424878693253158) (lf 130306155323589) (lf 130306155323589)) (node (lf 614443) (lf 747680005676646422) (lf 614443) (lf 614443))) (node (node (lf 5436219409) (lf 1144013270325116980) (lf 5436219409) (lf 5436219409)) (node (lf 3691405331) (lf 963882478765523020) (lf 3691405331) (lf 3691405331)) (node (lf 14832836757) (lf 7674485122781442850828) (lf 14832836757) (lf 14832836757)) (node (lf 2023635) (lf 118757591285822) (lf 2023635) (lf 2023635))) (node (node (lf 14564139161) (lf 94566321848348) (lf 14564139161) (lf 14564139161)) (node (lf 12416639145) (lf 1144039658134224996) (lf 12416639145) (lf 12416639145)) (node (lf 122610379350227) (lf 8191327223218675843084) (lf 122610379350227) (lf 122610379350227)) (node (lf 8523751521) (lf 7969840207837843128358) (lf 8523751521) (lf 8523751521))) (node (node (lf 125906229502117) (lf 837764097012875308) (lf 125906229502117) (lf 125906229502117)) (node (lf 15369543875) (lf 1044959918052671508) (lf 15369543875) (lf 15369543875)) (node (lf 123710025212065) (lf 84672327958548) (lf 123710025212065) (lf 123710025212065)) (lf 3457327))) (node (node (node (lf 1384601) (lf 3285391) (lf 1384601) (lf 1384601)) (node (lf 130304007577741) (lf 1144013269855305780) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966988999) (lf 1022420481854636088) (lf 14966988999) (lf 14966988999)) (node (lf 9224444023323630321834) (lf 8191201127926667378710) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14161191059) (lf 123154362925152) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337380) (lf 112158239932492) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232775720983) (lf 6936651388628737638412) (lf 52232775720983) (lf 52232775720983)) (node (lf 16443547829) (lf 747685503234785312) (lf 16443547829) (lf 16443547829))) (node (node (lf 51131384569877) (lf 963872580610506780) (lf 51131384569877) (lf 51131384569877)) (node (lf 9224218816401005428890) (lf 1022395190134030348) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 68725987057741) (lf 747682210068611086) (lf 68725987057741) (lf 68725987057741)) (node (lf 3227913) (lf 7231970450385677025328) (lf 3227913) (lf 3227913))) (node (node (lf 100617059360931) (lf 94566053969964) (lf 100617059360931) (lf 100617059360931)) (node (lf 4899528773) (lf 1022439171270885398) (lf 4899528773) (lf 4899528773)) (node (lf 811075) (lf 6789149498030877360148) (lf 811075) (lf 811075)) (lf 3227961)))) (node (node (node (node (lf 1597573) (lf 3260743) (lf 1597573) (lf 1597573)) (node (lf 15637749927) (lf 9371783754641110941742) (lf 15637749927) (lf 15637749927)) (node (lf 8560262142083443769540) (lf 1022407286104293408) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108203214782563847118798918) (lf 972858889278570516) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 80999653353768227677749252) (lf 3473789) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131403519221903) (lf 100063880462390) (lf 131403519221903) (lf 131403519221903)) (node (lf 101553901350691461164236816) (lf 124809065988158) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7449927727) (lf 846766900234387492) (lf 7449927727) (lf 7449927727))) (node (node (lf 84023517546404981246148614) (lf 8322416645) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638441930775) (lf 1144031961552912470) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804116066455) (lf 8191075021639542636556) (lf 135804116066455) (lf 135804116066455)) (node (lf 8120901689) (lf 8117540257918819696672) (lf 8120901689) (lf 8120901689))) (node (node (lf 6509830173) (lf 123153356161052) (lf 6509830173) (lf 6509830173)) (node (lf 4228341807) (lf 124804905680910) (lf 4228341807) (lf 4228341807)) (node (lf 140202833862875) (lf 8117360104038119899150) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227927) (lf 1044936275599540280) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1220741) (lf 3211609) (lf 1220741) (lf 1220741)) (node (lf 11611234467) (lf 95665834098734) (lf 11611234467) (lf 11611234467)) (node (lf 44535388872717) (lf 1022420480512458788) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108407095464) (lf 990876590483931158) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 11745222795) (lf 123154362794012) (lf 11745222795) (lf 11745222795)) (node (lf 11879702697) (lf 102262098411578) (lf 11879702697) (lf 11879702697)) (node (lf 14698602707) (lf 1022439175163199568) (lf 14698602707) (lf 14698602707)) (node (lf 974931) (lf 999900282681540664) (lf 974931) (lf 974931))) (node (node (lf 3825475609) (lf 139646433460229) (lf 3825475609) (lf 3825475609)) (node (lf 1107986675685179542) (lf 1026943867859796064) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14564384921) (lf 846753699920838668) (lf 14564384921) (lf 14564384921)) (node (lf 115457101795695841518534718) (lf 8560262117887677497380) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1351717) (lf 783720901484331052) (lf 1351717) (lf 1351717)) (node (lf 103366442483872) (lf 1022405086275698708) (lf 103366442483872) (lf 103366442483872)) (node (lf 6510338081) (lf 6789077440436839301140) (lf 6510338081) (lf 6510338081)) (node (lf 3260709) (lf 8560262131081817030716) (lf 3260709) (lf 3260709)))) (node (node (node (lf 598041) (lf 3457381) (lf 598041) (lf 598041)) (node (lf 90673421238057828838834188) (lf 9371954894725486215220) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306155323533) (lf 1022438072832983078) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056429) (lf 792716001950433302) (lf 2056429) (lf 2056429))) (node (node (lf 14026940559) (lf 100064618659894) (lf 14026940559) (lf 14026940559)) (node (lf 12148170899) (lf 981896877006602316) (lf 12148170899) (lf 12148170899)) (node (lf 16443482309) (lf 693635715870916620) (lf 16443482309) (lf 16443482309)) (node (lf 2056371) (lf 990899680496549956) (lf 2056371) (lf 2056371))) (node (node (lf 119857170497674) (lf 95665028186140) (lf 119857170497674) (lf 119857170497674)) (node (lf 833265998702641304) (lf 1144039658134372452) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 9224371956933029675210) (lf 5903624714399380570126) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8121098337) (lf 972868784883220518) (lf 8121098337) (lf 8121098337))) (node (node (lf 8412526040113556504708) (lf 8265105209906579554348) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15369609413) (lf 1022408384944848918) (lf 15369609413) (lf 15369609413)) (node (lf 123709890961617) (lf 1044919785878257684) (lf 123709890961617) (lf 123709890961617)) (lf 3260721))) (node (node (node (lf 1138699) (lf 3359091) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486564) (lf 837769594571014198) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966988943) (lf 1022431476971077688) (lf 14966988943) (lf 14966988943)) (node (lf 7584194605) (lf 990874387568115734) (lf 7584194605) (lf 7584194605))) (node (node (lf 12013756563) (lf 123154362990688) (lf 12013756563) (lf 12013756563)) (node (lf 103915996995733) (lf 112158508515404) (lf 103915996995733) (lf 103915996995733)) (node (lf 103367511432038939215151126) (lf 747682209934393356) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147495) (lf 8117360113933724549152) (lf 8121147495) (lf 8121147495))) (node (node (lf 10478164998020038557708) (lf 102262903357468) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 33539064504349) (lf 1022405085738827788) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101305051) (lf 936833394418515982) (lf 15101305051) (lf 15101305051)) (node (lf 3178765) (lf 8117414165925346115632) (lf 3178765) (lf 3178765))) (node (node (lf 819750800968704134) (lf 1144008871808794668) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 5436416069) (lf 124805576867876) (lf 5436416069) (lf 5436416069)) (node (lf 1876069) (lf 7674638249566820237332) (lf 1876069) (lf 1876069)) (lf 3359035))))) (node (node (node (node (node (lf 155655) (lf 3522875) (lf 155655) (lf 155655)) (node (lf 3825541159) (lf 810743598760230958) (lf 3825541159) (lf 3825541159)) (node (lf 7047159881) (lf 15234973758) (lf 7047159881) (lf 7047159881)) (node (lf 130307766132933) (lf 828743699457835028) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 13624254603) (lf 3539315) (lf 13624254603) (lf 13624254603)) (node (lf 1433647) (lf 8265105215404137693238) (lf 1433647) (lf 1433647)) (node (lf 1071978771065159878) (lf 124807186726972) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 8389500973) (lf 8560280124589605617686) (lf 8389500973) (lf 8389500973))) (node (node (lf 29139004497941) (lf 125352379449349) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702591025317) (lf 8412724221582542372950) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804653084887) (lf 936833394284298252) (lf 135804653084887) (lf 135804653084887)) (node (lf 8523800631) (lf 8191183119025716002848) (lf 8523800631) (lf 8523800631))) (node (node (lf 6375612431) (lf 112157031759900) (lf 6375612431) (lf 6375612431)) (node (lf 33538661785629) (lf 1022420478901846028) (lf 33538661785629) (lf 33538661785629)) (node (lf 1826911) (lf 6789122473134578204686) (lf 1826911) (lf 1826911)) (node (lf 3162383) (lf 8117504237917893689392) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335435) (lf 3457357) (lf 1335435) (lf 1335435)) (node (lf 15637815465) (lf 1008901982096457774) (lf 15637815465) (lf 15637815465)) (node (lf 1679563) (lf 124805307678752) (lf 1679563) (lf 1679563)) (node (lf 66527500755045) (lf 8560226080294565445652) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112711552835723) (lf 3408255) (lf 112711552835723) (lf 112711552835723)) (node (lf 1071953480082833550) (lf 1144014369366933558) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 123709085556937) (lf 1022435875822960708) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856716849) (lf 990883187822133286) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 963853893275631750) (lf 139646903238768) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 93696104730989123407757334) (lf 1008926170815397978) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061472918) (lf 8117315066942334484492) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1007707) (lf 8191147092427720228900) (lf 1007707) (lf 1007707))) (node (node (lf 15100813457) (lf 7517028380) (lf 15100813457) (lf 15100813457)) (node (lf 8523341879) (lf 1022413881966198798) (lf 8523341879) (lf 8523341879)) (node (lf 140202699612375) (lf 846754799432466446) (lf 140202699612375) (lf 140202699612375)) (node (lf 3522845) (lf 8560289150480558047288) (lf 3522845) (lf 3522845)))) (node (node (node (lf 188423) (lf 3359067) (lf 188423) (lf 188423)) (node (lf 11745452171) (lf 8264979113515059462196) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939107644646129676) (lf 1022435873675477028) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 893003) (lf 6936696430122569564182) (lf 893003) (lf 893003))) (node (node (lf 3288473615) (lf 7516422151) (lf 3288473615) (lf 3288473615)) (node (lf 1466419) (lf 1144016568390123578) (lf 1466419) (lf 1466419)) (node (lf 14832836819) (lf 1022439175968505948) (lf 14832836819) (lf 14832836819)) (node (lf 111830139851395718072385586) (lf 936852086921494588) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12416393367) (lf 819749693805658140) (lf 12416393367) (lf 12416393367)) (node (lf 11511025036863824265240) (lf 123153356292192) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1794139) (lf 936825693676224524) (lf 1794139) (lf 1794139)) (node (lf 140204511707358) (lf 8191147093527231856678) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 88255274378863047984037892) (lf 810742499248603180) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8338874188302428700867) (lf 1022420479438716948) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510321697) (lf 8117243013746342936596) (lf 6510321697) (lf 6510321697)) (node (lf 3309863) (lf 1044956066809086014) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1384583) (lf 3457383) (lf 1384583) (lf 1384583)) (node (lf 95119232770189) (lf 98963563528244) (lf 95119232770189) (lf 95119232770189)) (node (lf 8117504253868195217548) (lf 1022424879364341808) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958091) (lf 8560117995003019984918) (lf 1958091) (lf 1958091))) (node (node (lf 14027071633) (lf 1008923973335646294) (lf 14027071633) (lf 14027071633)) (node (lf 12550824083) (lf 1008918474234003532) (lf 12550824083) (lf 12550824083)) (node (lf 990910679371776148) (lf 666609714825691148) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 8389599349) (lf 999917874867585112) (lf 8389599349) (lf 8389599349))) (node (node (lf 33537319477269) (lf 98963563118620) (lf 33537319477269) (lf 33537319477269)) (node (lf 11585104750433446281258) (lf 8322482278) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1810525) (lf 8191020979543525720078) (lf 1810525) (lf 1810525)) (node (lf 3293443) (lf 8560262118987189125158) (lf 3293443) (lf 3293443))) (node (node (lf 56628540153895) (lf 1008900882584829996) (lf 56628540153895) (lf 56628540153895)) (node (lf 12027736542807803314182) (lf 124804636590102) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 8302034753247350751392) (lf 7674566191972782178324) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3408183)))) (node (node (node (node (lf 286739) (lf 3195205) (lf 286739) (lf 286739)) (node (lf 7046766629) (lf 819750797209681966) (lf 7046766629) (lf 7046766629)) (node (lf 15638012103) (lf 124808529657936) (lf 15638012103) (lf 15638012103)) (node (lf 128108474179749) (lf 8560117993903508357140) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 11476885643) (lf 3449251) (lf 11476885643) (lf 11476885643)) (node (lf 25841409253391) (lf 1008906379606097974) (lf 25841409253391) (lf 25841409253391)) (node (lf 1071978771065127054) (lf 1022431477239513148) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 15906480301) (lf 846764701211131936) (lf 15906480301) (lf 15906480301))) (node (node (lf 10182836931263069331460) (lf 8053899271) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 9002857885867424759972) (lf 1008923972597448790) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415255) (lf 6493974566855176880140) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114783959) (lf 8560136014899087638560) (lf 17114783959) (lf 17114783959))) (node (node (lf 6375858199) (lf 117655261069340) (lf 6375858199) (lf 6375858199)) (node (lf 12685107381) (lf 1022431474018287628) (lf 12685107381) (lf 12685107381)) (node (lf 8523620447) (lf 8560009904213916385294) (lf 8523620447) (lf 8523620447)) (node (lf 3195157) (lf 7969840217733447778360) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597603) (lf 3293521) (lf 1597603) (lf 1597603)) (node (lf 3020251171) (lf 1026916380605972526) (lf 3020251171) (lf 3020251171)) (node (lf 1663171) (lf 1022435873407041568) (lf 1663171) (lf 1663171)) (node (lf 62129454243881) (lf 720660612841209878) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 7527046280383705464964) (lf 3539327) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62125695688749) (lf 981886981670387770) (lf 62125695688749) (lf 62125695688749)) (node (lf 5839151171) (lf 1022431477910601798) (lf 5839151171) (lf 5839151171)) (node (lf 7583965233) (lf 96767358517296) (lf 7583965233) (lf 7583965233))) (node (node (lf 1677910037) (lf 8926494840) (lf 1677910037) (lf 1677910037)) (node (lf 101717107859607) (lf 119854821408858) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691900407449987498056) (lf 8117360102938608271372) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2056379) (lf 846766894060372004) (lf 2056379) (lf 2056379))) (node (node (lf 11208532131) (lf 8322416668) (lf 11208532131) (lf 11208532131)) (node (lf 12685025441) (lf 1022425976594284558) (lf 12685025441) (lf 12685025441)) (node (lf 1843297) (lf 8560136005003482988558) (lf 1843297) (lf 1843297)) (node (lf 3522847) (lf 990895278289043516) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1237127) (lf 3490139) (lf 1237127) (lf 1237127)) (node (lf 33538393350181) (lf 918833288352202804) (lf 33538393350181) (lf 33538393350181)) (node (lf 121509793849541) (lf 1022413883576811558) (lf 121509793849541) (lf 121509793849541)) (node (lf 909355) (lf 6936714444521079078934) (lf 909355) (lf 909355))) (node (node (lf 5435957261) (lf 94566321848327) (lf 5435957261) (lf 5435957261)) (node (lf 3557187603) (lf 963882477289128012) (lf 3557187603) (lf 3557187603)) (node (lf 14832787605) (lf 5903597691702104670220) (lf 14832787605) (lf 14832787605)) (node (lf 2007219) (lf 1044938477978583100) (lf 2007219) (lf 2007219))) (node (node (lf 14563877013) (lf 94564845453340) (lf 14563877013) (lf 14563877013)) (node (lf 11511308765289616048152) (lf 1144037459111116896) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 12765696389844770185290) (lf 8117504218126684389388) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 8523849825) (lf 8117396146029278461990) (lf 8523849825) (lf 8523849825))) (node (node (lf 125905692565667) (lf 8264979109117012951084) (lf 125905692565667) (lf 125905692565667)) (node (lf 11953940559313576148996) (lf 1022435872601735188) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6510223393) (lf 792718206745051156) (lf 6510223393) (lf 6510223393)) (node (lf 3522861) (lf 8560280156475442823248) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1253521) (lf 3391851) (lf 1253521) (lf 1253521)) (node (lf 130304007577765) (lf 98964368916532) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898083468) (lf 1022438073504071728) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056395) (lf 7674692293861860409366) (lf 2056395) (lf 2056395))) (node (node (lf 10134659219) (lf 117656804851798) (lf 10134659219) (lf 10134659219)) (node (lf 33538930286613) (lf 1026932872743518284) (lf 33538930286613) (lf 33538930286613)) (node (lf 1098999269854576788) (lf 8191020978444014092300) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 8389566517) (lf 1044957169676255326) (lf 8389566517) (lf 8389566517))) (node (node (lf 51131384602653) (lf 963870381587218460) (lf 51131384602653) (lf 51131384602653)) (node (lf 1126003273486450858) (lf 139646433427568) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 68725718605901) (lf 675618013592076302) (lf 68725718605901) (lf 68725718605901)) (node (lf 3383707) (lf 8117396151526836600880) (lf 3383707) (lf 3383707))) (node (node (lf 88859811120682653817520134) (lf 1026915281362780204) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14430036163) (lf 1022431474689376278) (lf 14430036163) (lf 14430036163)) (node (lf 1013430876934635680) (lf 8560009907512451268628) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3522871)))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 1138821) (lf 1138821)) (node (lf 11342766245) (lf 837765195719196718) (lf 11342766245) (lf 11342766245)) (node (lf 14564335817) (lf 124809469182046) (lf 14564335817) (lf 14564335817)) (node (lf 9003056068993060733092) (lf 8117414150532183326740) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 24740957921293) (lf 3391869) (lf 24740957921293) (lf 24740957921293)) (node (lf 91277957943849737030778894) (lf 1026920777444524086) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12396644407632368042000) (lf 1044959920737026108) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8523751535) (lf 990879889287249952) (lf 8523751535) (lf 8523751535))) (node (node (lf 810731505810817156) (lf 8926462064) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424645268) (lf 117655798071382) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804653068487) (lf 7674566187574735667212) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121131097) (lf 1044923081460006944) (lf 8121131097) (lf 8121131097))) (node (node (lf 1318945) (lf 1026943867054456860) (lf 1318945) (lf 1318945)) (node (lf 34638576148527) (lf 1044959917515800588) (lf 34638576148527) (lf 34638576148527)) (node (lf 8523604055) (lf 8191102044336818536462) (lf 8523604055) (lf 8523604055)) (node (lf 3326229) (lf 972878680487870520) (lf 3326229) (lf 3326229)))) (node (node (node (lf 303109) (lf 3473751) (lf 303109) (lf 303109)) (node (lf 3959775267) (lf 95665565597742) (lf 3959775267) (lf 3959775267)) (node (lf 14698504331) (lf 1022408385884373028) (lf 14698504331) (lf 14698504331)) (node (lf 15638233288) (lf 84672462176278) (lf 15638233288) (lf 15638233288))) (node (node (lf 3154239499) (lf 112159246352412) (lf 3154239499) (lf 3154239499)) (node (lf 11216124826914795094032) (lf 9371954898024021098554) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1794259) (lf 1044959921408114758) (lf 1794259) (lf 1794259)) (node (lf 958547) (lf 846777895350665272) (lf 958547) (lf 958547))) (node (node (lf 2214797333) (lf 139646903238776) (lf 2214797333) (lf 2214797333)) (node (lf 1107986675685277862) (lf 1144034160576233562) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 103972048137830297584074776) (lf 7674674273965792755724) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 114852565098911132447113276) (lf 990882084149510180) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12013854883) (lf 139646433460252) (lf 12013854883) (lf 12013854883)) (node (lf 12617973920) (lf 1044959917650018318) (lf 12617973920) (lf 12617973920)) (node (lf 6510338137) (lf 5903633724897170210836) (lf 6510338137) (lf 6510338137)) (node (lf 3178789) (lf 8560226102284798001212) (lf 3178789) (lf 3178789)))) (node (node (node (lf 335889) (lf 3375461) (lf 335889) (lf 335889)) (node (lf 90671650296583557193433100) (lf 1008905280094470196) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912724033677) (lf 1022425978204897318) (lf 114912724033677) (lf 114912724033677)) (node (lf 109412288176133264657432618) (lf 7674593214670058078230) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9731956877) (lf 1144013270459334708) (lf 9731956877) (lf 9731956877)) (node (lf 12282405043) (lf 9371909871923351961676) (lf 12282405043) (lf 12282405043)) (node (lf 16443449541) (lf 8117206980551277395980) (lf 16443449541) (lf 16443449541)) (node (lf 2023603) (lf 120956614574142) (lf 2023603) (lf 2023603))) (node (node (lf 120409073868947) (lf 1144008871808172060) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416639129) (lf 125352647983204) (lf 12416639129) (lf 12416639129)) (node (lf 122610379350171) (lf 8191345237617185357836) (lf 122610379350171) (lf 122610379350171)) (node (lf 8389599345) (lf 8117414160427787976742) (lf 8389599345) (lf 8389599345))) (node (node (lf 6641602578041397330052) (lf 9371783753541599313964) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13758963909) (lf 124804905746454) (lf 13758963909) (lf 13758963909)) (node (lf 123710025179345) (lf 936833394821169172) (lf 123710025179345) (lf 123710025179345)) (lf 3506479))) (node (node (node (lf 1646745) (lf 3408241) (lf 1646745) (lf 1646745)) (node (lf 103915460010125) (lf 1144013269855338548) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040730823) (lf 124806918291512) (lf 16040730823) (lf 16040730823)) (node (lf 7584194661) (lf 8560136009401529499670) (lf 7584194661) (lf 7584194661))) (node (node (lf 10403111059) (lf 123153356161029) (lf 10403111059) (lf 10403111059)) (node (lf 93091568025198314593337364) (lf 112158240014412) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106488855) (lf 675616914080448524) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007221) (lf 8117315077937450762272) (lf 2007221) (lf 2007221))) (node (node (lf 51131384569869) (lf 1008908577555300380) (lf 51131384569869) (lf 51131384569869)) (node (lf 1126002723126591642) (lf 1022398488668962828) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332555702301) (lf 792718206342397966) (lf 53332555702301) (lf 53332555702301)) (node (lf 3260681) (lf 7305757426680649449520) (lf 3260681) (lf 3260681))) (node (node (lf 6715398561535624495238) (lf 94566322405420) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5436416071) (lf 1044959918186889238) (lf 5436416071) (lf 5436416071)) (node (lf 1876195) (lf 747678906165018644) (lf 1876195) (lf 1876195)) (lf 3277113)))) (node (node (node (node (lf 1138823) (lf 3293511) (lf 1138823) (lf 1138823)) (node (lf 11879653541) (lf 8265105211006091182126) (lf 11879653541) (lf 11879653541)) (node (lf 1663051) (lf 1022408385615937568) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118798886) (lf 990873288056487956) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 81000833945388945089052676) (lf 3506557) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 792729753094504590) (lf 100063612108854) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 15101206733) (lf 124809334456382) (lf 15101206733) (lf 15101206733)) (node (lf 8523735087) (lf 90170288750628) (lf 8523735087) (lf 8523735087))) (node (node (lf 118207768879251) (lf 8926494832) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772698647) (lf 117656066654294) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571270) (lf 8560009903114404757516) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66527500640313) (lf 8191345248612301635616) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6509830169) (lf 123153624596508) (lf 6509830169) (lf 6509830169)) (node (lf 69823216705583) (lf 137999045214222) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101321431) (lf 8191147080333092323342) (lf 15101321431) (lf 15101321431)) (node (lf 3277079) (lf 8117540271112959230008) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1351813) (lf 3227993) (lf 1351813) (lf 1351813)) (node (lf 12550774955) (lf 1144009971320422446) (lf 12550774955) (lf 12550774955)) (node (lf 51132727140365) (lf 124805576114212) (lf 51132727140365) (lf 51132727140365)) (node (lf 15638003880) (lf 999883789738688534) (lf 15638003880) (lf 15638003880))) (node (node (lf 783705509597364358) (lf 125351036682247) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11879702673) (lf 102262635282490) (lf 11879702673) (lf 11879702673)) (node (lf 14430134467) (lf 1044959922079203408) (lf 14430134467) (lf 14430134467)) (node (lf 974899) (lf 1044936278955327544) (lf 974899) (lf 974899))) (node (node (lf 5972959257) (lf 139646903238780) (lf 5972959257) (lf 5972959257)) (node (lf 1107986125593821334) (lf 1026943868396666976) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123709622509769) (lf 7969840193544191967244) (lf 123709622509769) (lf 123709622509769)) (node (lf 140204310388959) (lf 8560280132286187012132) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 29140078370853) (lf 9371729710346070769708) (lf 29140078370853) (lf 29140078370853)) (node (lf 4765294659) (lf 1022407285298987028) (lf 4765294659) (lf 4765294659)) (node (lf 53332555800657) (lf 6936651393026784149524) (lf 53332555800657) (lf 53332555800657)) (node (lf 3309861) (lf 8560280145480326545468) (lf 3309861) (lf 3309861)))) (node (node (node (lf 598057) (lf 3539301) (lf 598057) (lf 598057)) (node (lf 90673421238059478307602444) (lf 1026919677932896308) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306960629957) (lf 1044959919260631078) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941707) (lf 6936804516513626652694) (lf 1941707) (lf 1941707))) (node (node (lf 10805715085) (lf 1144014369970962486) (lf 10805715085) (lf 10805715085)) (node (lf 12550856883) (lf 981896877275037772) (lf 12550856883) (lf 12550856883)) (node (lf 14832672917) (lf 5903624713299868942348) (lf 14832672917) (lf 14832672917)) (node (lf 1859795) (lf 990900780008177734) (lf 1859795) (lf 1859795))) (node (node (lf 119859250946194) (lf 95665833492508) (lf 119859250946194) (lf 119859250946194)) (node (lf 1531963) (lf 1144039658134405220) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675162) (lf 6124985643284297842702) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1729451534196801632) (lf 990883183661137958) (lf 1729451534196801632) (lf 1729451534196801632))) (node (node (lf 8412526040113757855876) (lf 963864885774172204) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8412634141899923931268) (lf 1022413882503069718) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709890961569) (lf 6493974571253223391252) (lf 123709890961569) (lf 123709890961569)) (lf 3309873))) (node (node (node (lf 1006739467) (lf 3391859) (lf 1006739467) (lf 1006739467)) (node (lf 8707655931444491223180) (lf 9371783759039157452854) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040730767) (lf 1022435875017654328) (lf 16040730767) (lf 16040730767)) (node (lf 8389501029) (lf 1044917583901868054) (lf 8389501029) (lf 8389501029))) (node (node (lf 14161240211) (lf 1144037459715145824) (lf 14161240211) (lf 14161240211)) (node (lf 99517816152213) (lf 1144026463994839116) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215052822) (lf 792718206208180236) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121147479) (lf 8560081971703559094304) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214780943) (lf 1144016568389681180) (lf 2214780943) (lf 2214780943)) (node (lf 68723570860085) (lf 1022407284762116108) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709890977997) (lf 972862191437545486) (lf 123709890977997) (lf 123709890977997)) (node (lf 3195149) (lf 8191201142220318539824) (lf 3195149) (lf 3195149))) (node (node (lf 819750800901554310) (lf 1144008871808827436) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5973286981) (lf 124805711085606) (lf 5973286981) (lf 5973286981)) (node (lf 57731139018789) (lf 8117360107336654782484) (lf 57731139018789) (lf 57731139018789)) (lf 3391803))))))
set_option maxRecDepth 524288 in
private def p33109 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cbc1b843758e5e0dd230cc5f70c31444e3919112a12f1cb484b50a58e5a4292436c05110d92c563fc834c8ec31d8400a4a21944207a458a4ee3905a127275ac3f721d92c5608d8b149443046c5104eb19dc63ad43548eb09dc71aac3578ee2811702fc045808d0ce944862ab815e878b0fc42fc83c50dc9447e372810122354476336824b04921b9425fc4bf098200c288dc66d0cd6024c83151199e863dac18f8e5a9f6b3ed430d8f56a22f1a6c30f51158d06070c12c51138e4e1c9459c51118be217cc5a9510f896a13aa70fcd491c3e0594789510d82ca3422885cd151bca05cc7895109809e014419f5107803e00840ae51058be61a7438581e90c3d1f3643c87cca20707a47a54fdf846a3f7a880c4ad0b22153287fce8f21fb0594681485d83c20a8242dc729046a0e5c1b047e385ea217443c87e28f97216c44787caa1f71f544015005a00a1b1a87cc1c3187943de1018c5ea1bb437403050f580c2437405250f390f22172878c045075202e2877c69b0c391dd6444877500c143b624d90c3a1860182875c3e1091543a60a3807a8f3322443cc50d182a2434243fc89910fe1b1a873c83d0f1f224c3c750e5a1ae068a871c37f139d43864e4837f13ad437e1ff8538a1bb43543b950db8f66068a820c2b7069a1fd43ed477fa0821dfa3f4c88f0fd143663788881911e2204363483f911220fa3c3c8910f0d435e41f88890f6520de433880289f71c2427d88370c3920ae41590d591261dfa869c15321a3039403d50cf81ce01ea866c1530779432e1fc90c98a721dde03087771081431e030849d2187430c3ba50c5907e430e444882ca1831e2c3ddc8890f7542fe06e807a909f055403d41618e0a1644256854d109e215440288ad06ca193c39e415f82c200940af50bd84620e0c1b250bb8266050427e44ef867e0cdc07b8147024d139e27386cd09dd42e617382e50851403e395900ea16f1c9c16883690a9a42d6403880b10a1428e38690a2a0d741ac3a150b38236212c2808835911e20d2806c7290ae24032858c80b100d42be15d82a0a15b0aec15250ab8fd6219e43c8866a1530e541dc4fdb8e523f6a853cfff1129429633586df0ac5428e08d8328a1431b3c17284e507a600c284fc1691ba941963979064a13b0b7c82a509b884e119284cc41500f5425e21584b70b02158a84ac77700c13f5e39786730492092c7eb50938f661fd644487f49087210c3fcc8530ff1424625684fca11314ec844508f836a19d2835c6d706dd21c64388656912f1cbc37182e505ce41ac2b2476b8ed6225a1b9c72f048a0dca846c2450ce9422e1ee8464a0f341e441a5089896a148a843c6cf0dc613a2423c8a5108d421603980770351420e07b812aa1031cbc16f836ea0ff1cbc16f8370a0fb12e425d803086ef1cbc1bb452782360e8c0f48e548a43149c36a8520a0f707a47af5079911e22a2217c433085e00c2310c5f30c4141de21390608e831c3c3a0486f843a085c30a486d8bf607e23b7c76f10da195a3e8c657052a21bc44c87d0a0eb026c6a550738e5e0dca3b6c76d109d41c62a1807aa0df2264424506d8122055c835c435006110a6216842900613fee7fd8848a0d300b40ae50678c4a187a832c2df06ed418e2fc85fb0061209e43c8826a09b413422350618d1e409282fc1b705be07fa82ec3390dc614a23e9c7d310cb223c432505b846a0a5282cc22d055e0a5241bc86710f220da823c73d208e0a5282bc657109a21e443850558cd219941b75053846a0b441b4505182920492827c54b088a413642388a51045412653a904914d9412e42388a5112941263a68a728fab21e43ea50478faa21e4455504581b2036c1dd5043869a01843fb877790ea1dda18bc03f042e06bc0ed430d861a1b3c18b40ab807609c4055504191261ec281fc4bd0abd40f607a80f30dc940ee16c836ea07304943898126a06f0b5c19c5035807a0b5c1718116a0671b5c371851e8a07140c28386e4a06300f40a6807aa05f1bd4188502d835e0762815c6f7062140a6028823b047a07e2813c219042e09f2812c72f047e19d2811c051043601ea810c0f1022d407e078814d022d34de11d868f085619d228bc6af1a6d144628b85110dc94076029840f00f53c6e35586af1e35406e80c80ad0d1e09f280cc03b01551ee644987b8a02b085c80a501787620eb47b9501580a206bc0fd401b80a2086c0fd801b00f5404e028821903f9205e4488816a023129c03d47ff86d206543ff88990f511ff639187fd100a1dbc3b68895109e15342a786b70c8e1cda807c6a30e8540361b386c50aa1402e3928707074e1cf2804c41900f5401e8038737112a1dbc3fe887d06c2194c36350078c8a19243638361200b22044478800a00712dc2be8feb8e5a166c7f550018e4a0e847f88fe50e793ffe45287fc9ffb1cb425b855c9ff71dac4534fd59faa15927d4cfa91a7a10f47d54ff98e5e08fc1c883729fc31a247f04ff785b20c52309c5f70c253fd638986e49fe71cb421585629fe31c941d0838104620d927f7c11b03253fb639684bd0b4a3fae218855c9fd307547f3c5f707ba18627f2c8a71fc722643ff4fe1813609727efc2cb06c13f7620a863e8e8f1cac3a34fdb85a20d9a7ecc72706c9228e45288a29faf158c7eac4c3098a00c231cc7110e9118de31b80790c71) (ReplayFast.packedGroup 6 0x28841b7905f235e06748d351af96922d045128a57071646928d6cec11ff246aa8d1d1a3133546a63518245111d469e899906b2346469c510888f06de46a4351905f235a3bd2510d06b0cd208fc124824b048a1d0c8d581ff02ba1c3c7a980f7144239a28d4c88f06de1a8c37182e705ca417c0ae8083235246ac7a991ad8eb22d8c0f48a38a35746ac1c5838713ed46ae537838d138946a6140828305820b0c0ed81a907ba054c0a584eaa34f2db45b08a6d071646a4124824503fe469a8d4cb61111e0dbc351905f234f28dc8d2c1e91ea5468e4d78759135946860a881a900e20d72899d17105b219a411f824904960dc43a1815d0daa03c418a831106b207641ee913309d6467e20d863ea33b01cc1ef519b89d2139c8ccc6f307bd465e32a8552a32b12d4274519380de12aa8c8c2d90621463e0a28124a31b07543468618a31708c48c4c2cb06cd461e3528674a01b12dc84b858102b240328c2c23f06dd460e16c86e4a30308fc8b8517f847e40ea8bec24922f7092c83e5179810a4062886c42b221945de2b8854ea2eb127c2bf85eaa2e7227c3d2817aa2e30e3c81d5079a0f213f2405c80b10594526215868b07ba45242eb8464a2df12dc272516d81ba0a928b4c4b509c902ee12380bb054942d685a8848a07303dc81c506b953e2a84835874b22d145ae1c58736a2d344bc5515167879a202403051258116122a835d06b0b464492439c76d10e5459604480bea2c7051c0925123a2462a3a8b0c2290c75457e114863ea2bb0a94153824303f5456e41a884aa2b31f7c3b95157829a045a8aac24506dd454e825854ea2a30e844038848a2671a2c899514fa07a045a7e9c7730fbe0ada7d3c71d0e323e9a7d0cfd31f4145360ea830ea297127c2c185eea097412c39b5149896e16041ee84e4a28f04743cc8768a28b160c1ee84b50a761bcc272508b893e109c34585832115450e345908aa283127c2138486a27f1cdc8258874a27b0afc15e807aa27716047fe47418d461d0289cc6a30e8d44de3518748a26b1a2c379913387ba184a898c70f201d44b611a912ca25f1a843a3512d870a1cdc8538364a2571a14391842120ae445a894c6a10e813f4e38d8fd2a24f14142a25125951e2a7c891c7591541445e256856f0842152a886c57f0ab9440635085a30e9143f62be855ca1eb087c0ef50ef844e18ea868c2c3058201ea85ec7730fbe0ae285bc0d900f542862cc84bd0ab941ae5518a9f0e962a8282cc67f0e6d414e11a8368a09f089c31f44898cce1222823c3c107e1406e3508742a01b0b9c8504eb580963ad2803c03321e93f7e39290469fab1c9c82747ff8e521ffa458c723200d022e026808a89f717cc27d48a58842403244cc399216d13be88484ee82c31ca40b048938e5a3f52448c03b2035223e395906a911b17cc88b488982d24432443c16721f922163948fde910717cc8774879844a434243ac725220121c639490bc90d71a6482c4861872e414a1b2c72906c918062f88600821300d4084461d8be618720e3c037038d072601b81c8838b00dc0e243cd80720f321e7c039079d028601980a0814700cc051409d8066027204fc033013d029601980a4823b011c08e410d806a043205cc045017107b602481ec83df01240f741eb809207aa087c035021d0f4601c83d0839700dc0e541f1809207c2085c03502150f9e02583e687d3012c1f443e580960f921f5c04b07d5187e2f9861e90b3226442c4779914a1de242ac8a510c1204e43a88128f7b21d43de478390ea1e0a40ec87510d51f7643a87dc903721d440e476591121d92408c88910211f1644487c48f3b22243ce479191121e42405c88910351fbe40587ee8fcb202c3f247cf90161f3a3d7c80b0f5d1e9e40587a69053215441447ad90aa1eb23d2c8550f49214e43c8870902b223c44647e1911e1f82404c809102921164048844906320244184821901220823efc8530fbd1f1e42987c68f7f214c3df487d90a622c23b1c8930ec5203e449880e8ec322443b047c191221f02363c8870d8d21ce44286c68ef7220c363477990fa1b1a32bc8730cad01863bd80608ee71de403047718ee601823b4c77100c100563b480148ecf1d9c00a47658eca00523b1c7630029201e403880b115e1cf2833c6950be6419a424c59507420d8c362872506ca195435f864f0e7a229c44c88490aa50d86394836086d31ca41b443638e520d8a1b3c72906cd1cde39187368e7b1c9439e454f8e4e153a2a9c7270aa5152e393854a8a9b1c9c2a645518e4e1542301c5f10c0518162f88604a0a3013c82847418e561d0281cc04f2071417e028905e81570384055486f8bee21ba841c04f210540fe396903ea0771cbc81d502d842e40b280fc03d203d408601e902083ef01440fb41f980a207e20fdc05103f507fe02881fe87e3014c1f847458e561d123a1c72b0e851d2639587488c731cac31c41fd80a207f20ecc03f03b1158639685608abf1cb42af45658e5a15922aec72d0ab9158e3968562816300ec05840ad807602b20ddc5fb03750f1e2fc83c6822f00f408b4127809e049a095c04f025504a60278128817f013405f40af807602ba059c03b0165049602781248c2b17dc30a46178bee185a0ebc03f03ad077e01f81de83b700fc0ed41dd807e07721efc04107bd0dbe397836e86e3)) (q (ReplayFast.packedGroup 6 0x1d0a8f5c66906ed47a611a8fd8a39b1bdc3724fdf8d3e3f7a363c41b0c81126e0e186f10c050a4e1648880802b0a4c00a849a8d2719541b4449b89362dc434986c70b3e2c6a349d1e90937474c2cf85670b06473200ac293002a482c2ea85470d262144858849b158a2dc44d7884906f248244f2449b8eda227c42890b10ace160c903849b10921d2c1c289ac893726c45b78afb070a47aa117c351037f0b5c81540158a8e1a4c16f91ed0eda22b444f88510f4e212c41a884d0f9a209c2b3920b0b5e17542cf8645240a2dc4490891d13ee2c6c5378705095a160c4d78af923561084344809b088a111c0bd817d01a60ff424d8199020a20b44188775037e3f84327822f04661cf400a8181077e1402902c64505be47b42b38583241a276439b86ef240919161a88644a41b0b7c8f68379076e0d448d5895123be259a905d1d323d147ae37391eaa4130d441db5207958e1d2c561520594e21d2c53651ed87224612149d1ed0632151c14952038e22403a8fec6fd110147ee17081f8a3eb0e7482951f184760a928f7c23b0ce947b683591e78e22406a4ecc68513b147460ea8314a3930b6488e903aa29b0dac372485d85a20e648f34693851e1a4c8358293229a2b12349d06b051e0a4c8978b71074e1c1c5988567135e47245b6858315f210842a7884b0eda1fa4456900b0d261a7c51c8245238629bc1a28f9b23a20b2419183ab10b947468e1824506e645547d882e72356057415d80890549472614791e4a14707a4851514d873247b2895c6f522990a3e1478293225e190a147d06b051e44ac2b383a70e9626b48e48ac2a3671f7c417512ba0d60a3c2b390550b0647c43a58af70d0a10842a7876d115a227c895900aa0ab1d2c8e848998e8a1d1c36b9054851f159c8358899051e2b1c1cc82d123663d961c289b0851f22645b786e720d60a4c2b391f50b0626c457d84210a9e2134428876d10ce1ebc44f91ef238628ec1d18f65163a046c0c98197051d3d9629d8a3b16ca07a488286230e323e847b2835903f947d644c91d71695152e328854aa3bf1bbc34391dea3db057c76c51138d0a2b9a44cc293225d21ce04080308c971c2c3808b608527159c83591ed222647ec1498b3116e22c6c25686c70eda22b4805864f0d3e226451c8ac5238629bc164864b0dd62db2363c56710e90a4e8f682930c8747f45994293a3da47ec88986c70baa41ac1498567074e190c3a5887315862c641c2816090e71c1c1d3898f12f212b40b0873310e5190e2b391f10e962c6443a876d113e22b4805864322571a7c8b58a37238629b2322c38f076d0a4e58e84ad0e1a159c4d8854d109621443b690b1113e19148fa828f82361c342b384ad0a9a212c41a90910eda227c42887af0fd20e3c5b786e70b062bec34287370e3a0e344fc91ff14760e8c0ca8325064e0a3c36182932255480659991fd166147fe15d83b8a2d71bbc8b551fd8e962cba8fdc59f0d8d47e6453906f0a9d47de3fe8848a3eb471456351f38eda153a8f8c74b135947be2b389b114e20e2c2c187370d0a2bea322c9b114e20b24377838b0c8a22028f6c5a30d8d47ae34287368c8b191439b51e182860492363c6c723c247a68f28b70a3cf21443b690b1115a0da4327900aa3cb2d243a98b6ca3c7075430a51e18d8e474a325c70710961db444088ad0c96402a4ecc68713b142ae38581e9220a42ac19151df87121cda8eec5f30e1622028edc2d906e147661c58a70a3af1d3c3ac8b6ea3ab0e6456351d3a3a61d643a58b4aa3a72dbc8e8c74f168d473e1259072a39b153c2a68421095a2b428e5c39923930b448e3c38523653fa63798fe8a38b0e64168838506c5470e122917090e70b4443951c18256420c07c83708ef31de444a51bf85a2428a77acef5156146f608d909090e722642a6865310e546ee3398280a207046c38690908d8f1b1c5938b311e071d6459746c78b0a159c83586c702be3c0c1bc910316922ac43fe91b9873246da881d1a3033a440c1bc8e91075a46bc75c91b916da1c6c38e8edb233e3b528dcc7fd0eb22b0c8dbc2d106c546ce3fe83629e07159c2c286c702be41ac8d18f0316922ac41cc91b1870a3b02781d06b1e063b04881c3991dea2b12781d06b2206403c38791b107323c0c56251b1a0d63c0c5b68b1b023614b471b8ed5235b0524094511187460e6450b5103a2062d241c28ab0a2073c0c51c8ac5046a226425685ab16353c0e1c28ef58eb22b0a510c0df08d127964f28a6f06fa2b124f2c38b070a2922363ca211dea0e441c783790e4e41ac32c868b0e861be438791ad13ca1d6453789f716ae444458d82c90dd60d140e184ad05ea1f943634ef587220e3c1bc872b20d6468c8d689e51dea0e8c3ac8a390d46403c12286d323612796380872716922d0452b89e50dce17cc16486870e6e226c44084ad0b562c2a77ac38f20d606743ac8a6f068a3bd41b68e91075a3ae277ac72b20d6440c6138f0323662d8c51c81e91dea46d610d81fca2071cac83583ad18ee46bc88191b38d4646c62138674a2072d8c51c81fd220546be0388075035146b63938b6d16c229b44fa86ef0be61c2c16486870e6e226c44084ad0b562c62510d1a714421964330888ea34f1b2436790550e8528868d4906b14420e8c899ca25146e1d6451c4a21a26646a483591a3235a) (ReplayFast.packedGroup 6 0x26664cc899c930f1e3c9084985930e189c4c25333a6662e1c0b28bc6a667059c999533f803e018c056533d9342306a99dc27d26730c149775337997e172c6625335809201145d2533382d62dda159c6ad0565313e6278c73040a317a627c2130412313a984c40d2611330e6618cb90b7232f2661c5cb0b76330a998cbcf0b962f32997c85310060d9a996c6ad18dd4cae0b48bf2934317dc4d049a5826204dc5f89323179d268e1b181790f4a2012405c4f3101526864d289a30c5a18c44d053298c4a29b2993c0c321294c964208538a647050c0778116a5df17dc2fd92ee933317dc4cc8627132d2cee9918b3b0c622d02991c6270c5a2cf2990c02501594c7e2ff8c28a63b204c3cf531b8096011c5f65319815a009408b53178da61b7c29284750a454c5698a87190e3631fa98acc850e3a33124d1c5f7134e189c4d1530ba616172c2e28cc0a61732ec2e08cb8a60f4c1c98553138caa1542988c5f70bf6088c0ed530f9852173c652530d8b9e32fa985cc2d0b9230ba984c5f90a0a0fc2159c28b05654c1e2e685cf19714c16229841107bd4c0e25691dca5cf00f497353018da61b8419c49a9989a2f541788c84934b17dc4d289ad0c4a26a297fc41101c6115c25552fd8bee01a4033863aa5f7332461a816925d2306c5ea806520414be697c8b9302ca2f4297cc16902da2dda963d2f918622e4c0b28bd1258e304a97cd2f916fa05a45bd92c716ed4be60b6817317f24b1c5de52f7933218944cd526181c649828acd15905614bd665f86af18e54bc60aa807b044a4bc2979c31705414bc6110827ea5df08840ed52ed826e08249384cb5984630741788bbc97eb32d466184f717e94bae10c81f8a5d3306c664816902da2f545cb92e781e2020c83152e58bee01dc03a863aa5c721448588362a3c71bd48f152d9881e4b62970c7770a61202e20185b507ca202c24b52df8cb2198415252dd9036210296dc68d0c254b6610e863c8a3b204c42045158a2a147437252d7843607ea96ac1af03ad4b4e0709018a5a30a447a14d259a4a0c8467a52cf85ca09241b752cd8296045a965c6190446184a00ed0970b020072964c68f05053c8e7978f230642393a806c159239d007600e82d90dc61b3c80683d309da4b1e0a790209443039c51052c581be11aa961c0d922c94b06215857f0ac1225e3718896a57f19cc124824b11254af62568552a57713ac23084e8a39b12d48e64fd7828a049a2aac6e30aaa15647eb8376a573051c09448978aca10dc44b50eba1d6140286dc77521b54ade34682809fcf1bcc7f352b58dea0754959c393061d40fe2cc903ea56307e419b510d8b324432957d0d50fb14ab642b8fff06cd4aae3b787c8a55316743a452a78446077a952c72b0e224a8e16b86e4a54306bc0fb517b8dc64a1c8bd8374a53f127c84d4fe98d1e3fa27f7c3a71fdd4a7636b830ea537166428f52998c1e13aa94bc1d50d1a09f243bc85910ed4a561428281039a090401851e38d1a478a8e4c72f2391047e0158025023e48b2949c29103d54a4617881c4a51f03ec07c86e4a51b020406b9019015a02fc21386a523dd4a2e015802701b2051405f81f502494a26076810c88df1964333846888cf11bc32f846688c7118c2288674a50f0b941248374a50b04241a387f90f294a0e30d81eca5031a3430a527f828e086c197835ca4fb0c8430d81eea4f71f040f59279850e02fa93bc033019e1da293ac60708aa0f7a939c50b07e149c60658033008e03b43b8878f24d9492e1148155249549be20c84aaa4db059408550e580be016c02b90e50a6149ae41087a2891f0efc1e644898912123a159c7730fbe0aca934c63f24cf01d42a2526581d212aa931c06f0a89498622d84aaa27710ac89d525f8d921b54274525d8cb2199c23551ef8d1e47ba92dc1530a8949663128b16a4af0fec3ba52558e221d1222ec65f0ce609f219ec44d08ba19d219ac33d0dae0cd2929c2290d8d494609d80ed09ee0472264c4c909ae1b92927c0fd01060dac0b1477b90ce1dea926c2e305ba0d72925c2db05c20d72924c0fd0dc9491e076810aa07b06cc0ed430b844600ac81e830b248b18340ed47bf8c1e19023c2c05d00b2017c0e287bf0f2a1e14908c10900120272199c05d00b2002c0079210865b0ccc19686e4a4230274908810aa487016402f828b00fe07b405090d50f85490622b923f810602b2305c60b0c8148f6047815ca477017402f81c9021e1efc3ca4789a1aa1e2291cc07f017148de37086d3067548d610f81daa46715bc2b98982a133010484c4011a12a01843cf8821023a00441f252318dee41f4275522f880632fa62dccb118b6186c662522d897e148a915c6d724531b8c29150478812411a913c1ad0389489613681d8a4332f541798c4c9feb1cbc16f8ff4851f01cc0d44015802a15f4147921923c9488e1229064a16f42dc152522181be02ca90fc14502510a3e14791d316e1190e044815c802b0054598828f0c8548761d4921b8d3e1cf290cc28f23a50bde3f082f6851f16a41475217841e4252147c015051d4856122900f0dae0dda147cb3123ce0a3a781cf03164d47ae16f91eb2409484e1b890730dae19a43a152118f061e4a907c24506ed48362108446a413425442085349057033c24e882b0141481e07b8126864b0b2419252058e22))) (q (q (ReplayFast.packedGroup 6 0xf3c98e880ca70313dc3c6931d902e0f92866d24d219a37ec20d931d1eea4fb49c086c6a7db008400c80c100f605549f5cf6b063a3dca9c0c5fd077e04bc0238035060a018440483cea49b0fe41fa8f7b263a3dd2866cdfb025e011c01a8305249a3dec20d931d1eea0efc86684f91efe4fac0308809270217f41e753eb80420064060807b02a63be406980c51ef24f9623e8d98a19b451c20d8047060a03ac0108019023a1e7c84a80c1219a01ea8a3c41b008e0c14075815527424f7c06084f1228d4e066fd924d0d8e3dea935c11d24d60fa298ec41b0f7d493609780eb005649443cd878f249a3dd430781db05d20432926d2510f361e3c097931d251217f417481da903704bc0238305004a106420a8f791eea49dc9c08d2a860b4f2c72d83051ed608547c0924d081e3ddc20d8f7b09ee10547ba83bf040e3d0c02f805b040203ac01581fb063204743cf881b07c94f8e0788eaca63b0efc928931d079d4f4e0a99386a5330b74815524d860a3dac10a8f81040218fa922c6e501fa3ab286bc02b03f10c1610083050056435c7c0820927a1435e01080190056009483e8305040200b46318c65249a37ec86b8f77081e07ec7a182031e4a491437b82fb24e64a6431e5245a766076c9229298a49b044c9f250d7860a4f2c72d8201249a0ba49d98f7b09ee080418293cb1cb6017c02d805727663dec1ae815121ae3be2926c103060a4f2c72d805f00b60804075810d0f1a4f8c7ba924d27a63dea9f4d3cf1b31493620a815509ae4ecc92687bf06294f8e075805b021a1e4c40993cb1cb6017c10083bf27c60f3c7bd85fd0d8d4f8e27b805b25121e3440b93e2a7cf068c4c387b0a7cb05341ae451d8a3a14c29d9c15506b9435e2e690d70f452c4e0fb8f428f47068c271c165276634aa182cc6518c60c1479282031e860cc4171802500560064010802d041e3e0427193e1097e1b9437992d889c70c1479282031e860cc41078f8105c608040128021003200ac6318c6509c6106c9ef84bf0dca1bcc31e44e39eee0c1479282031e860cc417183192796396c02f805b01d6009401080190056318c6328f7b09ee04743cd879f0f461e3c40d884520fa14c437285250de64f8c7ba84e309ba37ec7be810d021607042bc8b12a7c7017c25dc3bf07c90c1618c93cb1cb6016c075802d09760cc43898f4304123e049ef8f7b27c23ddc27b811d0f361e3c40793e305d20c140868dfaa7c7017c100802b03b617f43078f75077e0f3a9f0c40f07e14f7e0aa841b274f4e9c2a244bb85c608040158c6318ca12ec17d86e50de6076a9eec7190a694b6e0eb92db03b54f6e23080aca7b3037c05653d789e204a29bac6f726e94f5606f9018a7a708043cc881701d600ac27b811d07d60c640f393d183f63d0a9e7c17f279b396c9e5c0f71d594f2690186a325ae0a829e3c3f707c94f16114807aa78712dc2b153c1887e10f47be84d11ee94efe8f385aca77b4a3c09353bb82aa408a9dcc1811ee54ede3c793b58f62068a9d9cc6318ca05fc9d8d28d1b314ebe11f9080a75b020406b80aca757115c05653a7a74e0ee29d4c1831cb64e2c75653a7876a150429d8543274e396c0d3812702520d549d0455f896e157a9d3c5d91efe063c80b53a5810622429d1c04b24ad4e8600c802100f50c1e00b801f00f50bee18382fb0dc9261e86a898687870f0c1ef516780960efc8b347bb80be094419981c70f761ef43c08793013a0024085539f85f6076a937c2230082038c22b9393004601ec2a1926ea73b03fc25b8162a7370c0c80f5399810a021c33a53978a124e2a9cac03503461ec43d9878f0eea001c08548438a72210c1a753938c1e0f7a96ac21725a94d5601a9354a72300d409d840326a94e3e1df861b07cd4e3603f843d01414e2e0a49206a713035c80c53878076037c03d40af810202bc13a826508ff11cc23f8674a70b0fd41df83e5079a4e0e4078818853b16ac894429985320a7433a538187e601cc406848f087202b29bfc05500ae1c741a6884321bd4df612880a0a6f701d412fc0770c7d095e12b864904bd4de620a87bea1af435c29853778baa06a29bac60d062d4dce0a48509024d4dc63b987f9068d4dbe02483fb0c361dcc9b6c7c703dd485e01b8135008e101c90b45138a2603ec093505181ee41429b5c20d063a0d1a9b4c22904421852002c81b212a00141f2500981d240229b3c03907fe4252443c88719b94d96602816b16f54d8e13e828301c202b29b0c4f717ed409e813833903f54d7e66285b919954bde0449062932f4bdc4cb535d9822172c60753598cda4d629a5c04f00a248da63ad34b187631d41798bc4a6b703145d8535985064d3c14053478dbe1b2c1e484ea95eb189457a4a638bee297c531862d14c14d0e9a18cad07fa32fa87bd34721ee31329abc2f3244d4d4633693510dbe1b842fb85fb0d96014481381fb062e418c188832f02014d5684a879302154d4e06b8081017d4d4601f803b05054ca633686e10bee17ec365828104fa4b9c994534f8bee17ec91a534d81aa031c5d853298622076a92cc31d063e314a588c5f7163249645884a69a65229a29a5d34b178e0bb45df534b85de0bc461e480b877e202a9a4c45b01594d1e1078209186d4d1601c803718814d0e202840119494d0660281671775484606580d3171d) (ReplayFast.packedGroup 6 0x33c9044813880e0c1440941cb9f023dec20381ca9027011c01a881310363be2409c0d31025206e023803510124b842d781a89013318c63287a3819e20220e5c035060a00940b281690f463ab46958f7d1ef2072c409c5cb25c1182e04b8f8100323dec20383d11bf603ac010802b02e634ac9c381511ed61c7c29a883b0f32047418c81fb0c15142e72d850b1efe120c6cc818b1ee516fe7bf850b831e3dca147c47509063de40648d988033006477c828f1eee4fa477c84831efe060c72d850d27510a3e00c8ef907a2025c7c08dfb060a03ac012804b07f60a3c7bc84170f4616fc72d81490a164e822dfc0191df20a3c2df8f788f4705940b48d2b1efa1e5e07193488b7f060c9e793e51efd0bee30d81f0851f4f346fd83d100323be404b8f8101a600d418293a30f66006477c80d307a237ec2e787a280330f4404b8f811bf600d41828021003200ac0a982fb1ef210149e58e5b008e16fc7bf85d9051e4e1c03d8d2b0182036493b87731b321e1c3fc9239050e062c80b8f6b0e360d3418c81f722310a3e0a9828e8b7f16fc7bb93cb1cb6011c04b8f8105f63de4202815307a237ec01a830518c6319427c879708263dd41df83e5102e1da493b8809819243323cbc021003201ec06c902e8b7f4f2c72d815300420064206807b01b23664287818d1efd143e20681530a0a17642a2450b81824d5225fc5df03510f466fd812f27990bee20b84be812f37ec010850f012e04dc09d8ef909c63dea04bc50f012e0bec7928dfb004200641e88f7b0836138c77c850b00f6035c9f4450b81d605240aa8e5b1ed60bc408487950ff240a21e8c50f012e37ec075810b0f26204c28584390b7e3dd41ff848f07a23ddc2fe924c8c1705140a891188a1737ec04b850b0a1e4c8418280eb0182038c9c88f788b7f03ac0858797108a142c182802108c2115c7be8f792722100c06485bf0182034c6cc853121323be40a28e5b09ea13dc7bf84831eed1446178834e8a1f37ec04b850b1a56143c2888f7b02762024075810b0f260c1440d860a90130c1407583f308324fb49aa460ba6ce182c7ba45118a160c1407580210032106c26b8f752796396c097851100f64e9c060935507ea0ff47bb8f790a0a2022288c12f060a054c9f78ef91eee0fd4938450f9bf6318c6328511025e04ec09c8e5b1ef63dac287928e8a2334ac288881b819e3de428ac4190c7d144604b80eb1bf6142c182802500420064015802d18c631949aa83f310364e441fc8f791eee41f49228c6318ca1b5c1f885150a2211e472d8f7f205f06346cc481b9bf60bec79280971a56206c28580eb060a4d541f9810b0f1e1ec47bd902f1eea4f042688f791efa12fc77c85c7034540be1f9802d18c631941fa83fd1eee3de493984bf251e3be49448e5a9037142c075830526aa0fcc08587950ff21e4c3c18021003200b46318c65013e003403f8ead1b3203dc07f80fd1cb61b9440d8f7b24e63ddc1fb8f7901ba01ec0aa8f6b05e240a69b58f72903703ac182810b2722451c7bc84791eed142e023902f1cb5138e20d93d2812f37ec9e58e5b012e138a0e5c0c101a648fc22d8f78812f37ec40d93cb1cb604bc17d8035060a318c6328ead01fe03f48148d2b02e63df404b93a10182039c7bc81cb1ef6177c2a284d3278213443728f750a160ff48b38f768397039c7bc80c1025e011c01a8305005a100c2e492e109e213dc1f88f76812f37ec17d881b2796396c8148d2b02e63df409780471e4a00d418280eb00de054c0a88f7b1ed60bc408687930f7a025c0e281cb244e004c2fe8f43228e4b647bb514787f24e0204bc305012e42549b384031eea3de4142c4530bc212aa13dc27b0cc20a12814c12f1e4a0c14075802500424e1c06f901902a222441268f6b05e204343c987bd244e40a47a1481ba79a106c7bd84151eea103c7bb83bf08323de41f984f71036205c9e342fb85f64f32287c50f27bd40be015802d009640bc7bb812327c143369d88d2aa05f01249e842fba19a3ddc20787bf1eea0bec1ff83fd1ef63de423a88099efe12fc0c18ef8897f054c07393a085f743347bb87bf1eea103c6fd812f008e00d41828021005600b4404927327e601bc06087750f020bec9448ef9270e039c06c8d2b1ef236649c6824d03ae076416e902e85f7009401080190056318c632914727be0c6425f82fb06b94fce00c901d27df054c77c928983063dfc24193e8901343347bb87bf1eea103c6fd8f7b27de17f49f98f6b27ea17f4207812f006a03ac01693f707a2203440788090f3220f43cb928907e213c408e83450a694fde0238305004a10e40568d2b087a3de423a84791efe36642db84f501864b829fac12f008e00d418280eb00420304030935510124fdc1e853f38bfa103c0978047006a0c14075802127e601849aa880907a210e49fa93f7a7ee138e2718ef8a7ef01bc9c380e71a5610f47bc53f5825e0c140128019203a02b40a88d2b24e23be29f9c019018240740a88ef901a603147bc93f188f236629f7d0cd1eee4936207863ca46300940108019005648c23dfc40f0f7d43366fd812f008e00d418280eb004a008400c802b005a49348668f7b263a3dd420a860f272641f40ed82e90dee043427492bb0f26114c695909527db033c7bc531d89ee04bc01583bf27024a2417481db0bfa)) (q (ReplayFast.packedGroup 6 0x16bc02e805919ea115412693b507f639dc1fc8e7100ba016402f90d50f72261c04e82f10016397c0e385fd24a5115607f8e6d07ee39bc1fd8e7707f239c42ee8e730bc6391c0b484550bae16bc02e805907e6430489c81a30f661fd48af81bd0206017402f8e5f061a0bc44b689670ea20d3a22accf5037a03fc73683f71cde0fe473885e31c8e16bc1fd8e7700ba016472d827b04a2068c45987b1077a43540aa8229013a426403f80dd1ad907b607f8e6d07f639dc1fb8e6f07f239c426c84d11b7e39cc0f68e4f08aa01c4114821d044e397c7298e5b05e206b43df924119e91efe0b9924488ab03fc73683f91ce213646df84d11ce607b472784550bfa0f7407f8e6d07ee39bc02e805907e64bfc9328cf51cb605cc3dd46418082038c22b807b00460f7a22ac3f301fe39b41fd86411ced07b607f8e6d07f639dc0dcc22326f103fe07f8e348357089c80440ff83720f04029804107e62f945f1923b19ea03fc6df80f109b239c42038e7708ee49d40f681ab0062023e048808f0ce906ae1e083f307be17f40dc8e71080e39dc93a87bf1c9e06ac23b8be517c61154238908f1ca507b626c8e71080e498a07fc0ff1cee101c73881ed09a239ca0f6d23b19ea03fc73b84071ce248240dc87bf1c9e014c020805d00b2017c1f981732566391c0a985e325b21f0c255843924fa1e043c8810b021e003c1788e5f10f2408c72d8e5304a21eec314924303da35b41439164a5b3017402c83f321aa1e3c085810f00120bc404e8e5f04a221e472d52b383724a2623a8e7524ef061c93b5209837211d4224d2491ce903fe22481b90782014c02083f317ca2f8c23b80ff24ea19d404780310492056a860c0e9044e0b1222ac05900be0fcc82784791cb635b4128828b038e430491c444988e206e207fc3c1037211dc91d8cf500822f945f1802b01fe10e42298e732412112422a8674a41305cc029805d24121e4c3c1927d850a49de23c8d6c81ff03fc081923b19ea06e43df8e4f0782017402c83f317ca2f8c1ef85fd0de60c1493984e9209e396c3dd81651c8e1784925c0e7095548ee0dc80830c0f038c9d541b98f7e0f04029804107e62f945f18e6f080610147388e7724e649dc1ef84c90c0e38d407e923b19ea020c01881b926c602c291dcbe51cde100c73883c107e6101473b927317c649dc2648e3501fa134473984d91b7e0f7c2fe87bf1c9e014c020805d00b205cc91d87bb0062396c044822721a635b472381871cea1414823523b8356492c91d82f11cbd49de737840524c739dc1ee8636a49b0b6c018524584a21e123dfd2450f7e39ba922c475248a39d2924c0e701ba391c923c1871ad9491623c8d6d032239a23dfc4051cee088c3df520982e6042c71a80eb011e00c28c1c16502da36fc73984d51ce20ffc26f8e6aa28f1a14210856f0885433e0a290ce8a3b14741e651198e5e460a873c299219b036c045503785ae4aca3bcd16b05921de2153c07324c50a7e1538669053d1dbe2f986950edd40be2d18a92a05308ec15d92df05013f9e3518245054a0ebc4474f7b8ea22d227bbcfef0f5e3dd6457900a9027204c2324f6b85be47b277cc1451df2049c262855c92ef0e0c4bb4f2585be455277cc1451bf7144c90385629a570d4481b4c6586fa0d8a589c0df14a3020c80c481b814e0906120809290271a3c80c8466901304bc9234537a12a210429b45358d9213aa147c71f05e2294200dc24d03b900669e6801900ea01e400d84f1051e04d429a428f803613c400c807900ea0a3c29ad3a71ef50c1607f9248851f006c023830509ee13d47bb8f7f051e120c23a8d991ef2100c75680f11bf600d43ba8781105a03c46fd801900ea01c49e785351df10a1603f82848f47030c69547a18c6e16fe3458fe68037006c1da42fb85220bea142c0c3013d006e9dc8ef9202e006410d8f4304423c940d682291f02006c1828321050a1e843e3927d25264fc47bb428581d60a1408e401b9ef2006c142c12f0509006e00d8285a7c637ea00dc035008e006418280eb050a202400d90950f3610143c78f81044608a42df460b849a40622dfcf6b1e4a0bc4086428598c631943cf87a300373ab407f80fd01d60474081803527723be40238119003201d40388305005a040414287750ed21e044168817003636640c68f7f0a6b4ddc7be85351a5610fc0b9807f013d14d6038923f235e10e42d784968037006400d8f77090616fa00dc11907d6006c7a191190c3608a47c0401b863201d4038807900364faa285c1ad03d5135e1df83f507990f46206807a850b0fcc1fb8f7718c631941fe84031eea3dec26b92730dc900669f193cb0031072e38c8538812f176c0d44019812e3e0400c8f7b080e0f446fd830501d6396c02381cb26aa0a1427a84f71efe0a3c7bb4285880e1c6408590e70a69072e72d8047012e3e0400c8f7b080e0f446fd8035060a03ac015850b1eee13dc0e58ef90c163dd414280c101be03649d187691a5636643c588170f3248e41f5811d050e186c18c8b128c1700647bd84f7012e3e0420383d11bf60efc98e8f250bfe0f3c407883d27b90a166fd80250c163de420893ab1a5605cc1428f7c8c17025c7c080191ef60f446fd8025102601dc40d8d2b27b6182c7be481b812e3e0400c8f7b02a23dac38f8047080e0f446fd8035060a) (q (ReplayFast.packedGroup 6 0x4f960b88cfa8983048c2608100a3fb17cc8fe511d8e2644729f1d39901614f7e04d8d48a7bb19ac3724537880e14da78fcf1f06cd4f4686e8284a79f1a9424653cd87fe14da9e5c07903f14f1e2108444a78307a443553b9835e07e29d8c6950c5a1bf430f47678f8e1d9a2b0c4310b3615829d5c2e300614ea64008551274f1944440539f852a1f4c30f423d85b608f293ec7291096214444090b10ca60da211ec23d24f94e462139390a72b1a8c31c5393805200b40ad5247893e4746213846a8deb1bd48e84f1f8d86214a149c70105253c2e04d868904b53c1e70b8d4102ca3c2a732cd891c8e06347864e4582e205cc7854d879b1a392c0c68f1e9ad735ac9238e749ad7060c0bf8dac916722cc7838e45031a361a459c8b31cca061c6b549ab936618b44d55391893e12329c7cb6d271b2d5c3138b62a71318c45b3452f8be61c2c0f4852ea703059c0b58cf0a6fb10842a85379a73202b29b7c16702d6338a9b5d10d02b94d9e07080b2a6c719643338464a6b33acc6e781691d1541a60149068a217018441884969c3f387c885816902da339a9abc21b03f1415e82b8550a6a3038c52853498d4a0a82892c6690cda19cc892532f8292049a5aac62d16a94ca6048808308d54c7614093ad23e14bfe172927106ed185631f86148c274b2c31f8612a5b34ad403c841525b121be43781f8a5bb07e419a52d983ae1852964c67d04b5186630a8fdd0c31225e95f889706ed4ad630c92cb03ad130e16f9223097a056426184ef03ea00c2959c4210cae214c858884d11494aae04180b0a53b1b2494e52a7828e049a950c24520754a460778126a51319fc3768602a50b10dc0185283898610d42ae50618856418293ec1cd037540462549010a4ef49c49435275846a1a74394932ea4e708b488a509da13a4812886c4bd221948d634792c9246a0a02938c027005605728a9c4210ade454a937c6c90e8549b6157822d2556096a632c2cb18c918d638c8634a4d304dc9ca48438282210a000c047000100461fc80108a3b0ffc28e516787ea459a931c20926dd493632d9328800b012c00252498cb64d42922c13925094476397911c878b014c1e24fd588423f52224c40708910bee10482fa9eef165c7bb4fef8b2e3fba08fc06b023d490e0989270a33f08a48cf51c7883649a28a4c583229145462b991c69f4f16548a84fa19f4e3e825f1c2d117c50cce20383328f7f04e43df464188221902867c04f219d40de1a89036a48303349be523b88024e3a91cc20326ad269609f89a4a46704dc936523184124a0a913c20d252100562c38014a44b15ac919485d8b2a21728bac59b22e947fe1c891fea3af1d6c8eb50558e9a4152904c419209d206e216881aa31b044c918518384424e7a86fc203244d423e32d9358a05b106c9395009818648e2739c21f2449276633c89d8911b1c0c44648838e06220a430c72910c116d606b85b49cdf02049c44e6d842e4a82735c6f523192f9601f902c97c708c41cd8360916705fc0c18da4911f0b74926487982ca3812427c23f0722223a40ec54f0feb3fec39e47bb85ae0d4495a4789844a213a3c2c21f03ad14ce20c90ee8a5f21fc3f3832280bb14bc02e85328eff038c05946178de6185a31ac3ff0d52172431a90df103a21022dac0810d4a02fa282c4f30b6a1414305d2dd0a61141627983e48023012c27b800180220014000879f0239113602381350ee9112610a81410ee90cce0a0871f0a7107b60708a50815f036c8b2405f815e39ac1fe8e6f07fe39c402f85e31c8e175c73a83f524ee39b202fc0af1cd60fd4736805307fe39c42008e7707fa39bc02c83f3089a017c67a81ed1b7e00f426a814f1ce611048278e5b066601ec10e84791ca635b4145807f050a1e2405c4333815e39ac1fa8e6d07fe39c41f981ed1b7e053c2a285051cea0ff49248e6e83db02bc73583f51cda0ffc73884011cee0ff473783f303da00fc111877f0a8a4074282844883db393c0578e6b080239dc1f981ed209e396a0f6c05f19ea11340578e6b07fe39c42008e7700ba016412887bb06661e142fe82f124a6397a02fc44d1c6a02bc73583f51cda100473b83fd1cde017402f8be30076020c071877f08ea40741118229043a089c7278e5f1ca606b40f68dbf0f7e1e4c3de860b252107b6071808301e248fc80c913b038e07b23dfc2f1021d1dfe0578e6b07fa39bc1ff8e7102a6391c1fa92891cd9113671a80af1cd60ffc73883fd1cde11340a781531b7e391c8c1816919ea1154739444d8efe38d40578e6b07ea39b42008e7707fa39bc5f28be308ee113467a91830352391a226c083247e406419e82670f4107b60419019089a07b23bfc0af1cd60ff473780e701c6391c8c18cf48c1f1dfc0d1445581c6116c91f41eda0c2058a07fc153035102be71a80ff1cda0fe473880af09b236fa057c0ff1cda0fdc73783f91ce207b42f18e470bba39cc2d783fb1cee017402c83f302d202bc727926f19ea4ed4307805d0f1e115412692a705d2043a22ad0d50446183c02e805907e6261c05282e90872076c0179392815f03fc73683f71cde0fe473881ed0bc602bc1dc41c78cb219a413e40af81fe39b41fb8e6f038e115c07183f91ce2178c72385d71cea2f945f180af248d071e07f8e6d07ee39bc1fc8e710bba39cc2f18e4702d2) (ReplayFast.packedGroup 6 0x228c1b5838f14b21af48ef8895108e23f436486d50ef123f6a448b4c8ef315cc39386e50df21c3c3888b43161a2a442f984ad0ef1228e5a685fd13ce26741c6854b259e228ca0091c31522289c5a181ff2349228e47e92cf0bfa228c34583dd256923f637b86f3114523e65a685470ade10e42a585fd13ce2674955858527bd1ace2ca86b31339228e59f92cf0a9617f44f38a5903ba0e240e18f2e8d7b29642a585fd13ce17ec2fb81dd167e070c61f46b3969a152c2fe89e70d0e0e342b986bd112a1cdc8ef86b70d6629642a691c30eda289c456921a8d7b211c451854f0a9a193435e873c8a9723f447c854b14b21bdc16c9171071e470c51383a907462d3c548871106a2447469592912321152e84686a120c22d341d18a27053a2c3438682c90dde1c8c2fe89e7133a44e42c385a9165215cc256854b23bd41869028a908bfb2d347b5899d0bfa2ca4548918114b22d1c2b982c90dde1c8c33c874d22d62d3c44d88952606211ca4445fd8bfa2cfc2fb8b470cf21d345a791170d424182a45c57b0d0a45aa857c6a3215d4c0e3878b0d26062d0aa44c573290a1534256829d161917f61c885fca90f1a842d487468bfb2d342fe8681969e1d345a345fd8bfa2ba43409116a90b161c3a25117a3da1b5c5a68ae9230229644ce857b22d62254423829d27de2c3488b8b288bfb17f4846cb4f1eb341545a645fd933a460452c8b4d071608fc8408a910d1e17f447e88f923da1b8485c908d168e289c82f8b430c6e18940f48f58a907020c01854818ae62672403c6c50d7a0e7c4039052a8ff0e741cc8a2724062a42a3ec6f7007e00f4189547b8d8a1532a3cc55310a21ebc0ca5477885615fc23254758ce6119282dc7d520b52a7655e83cd153951ce55083cd158951c61f78486a5371b34364929aa12704f40d19093068d51be3478464a8db0e741b2546b870a26727becf7d1b560a2c7ab546994220e6c50c546781c248fa2c5c58b0b262c32a32c3930769518e88093ef165151868078a36a22f164c88b545f871e0dc2a2ec75116ad1fd62c887f510e9516e316862516b551662439457881a0fc2a2ac4310b52157289fc573227d4f162cf9290a1fb10649e24ac18ae21a2404d8fd4957b2af45604abf896e43f255ecabd0eae2afaa29c41922c151461f68488a89f104c020804d01b61e22a26c27103d9179e2be855f0bce512e0a59020a89334440b98de0a88f0e1c3f1542b895a3f52282c3f90a090bd68ef838903860bd444d5187848a461a906c57124195056a158280a6ab03b49aa5405904e451a9fdc68328094bfe37093fa9c8b0594722402384924bfa00ec0230039047e032811ea2931bcc8a45403872650528c1c7032805126e341849a836706cc8c147798dde1de2a1dc2bb28751f8e341849b03861f8aa22c62716b1429e85391b8a8874aa436a855ca883199c2ae543d9096214444090b10ca60d9a530c62d0c4e2982a1ac39906d150861ac9030a6270e64989485b85a2216a957c23506c10f061e083de8d273f8c8378692a52f1e4440449db8cf6276a158d2af0561208641083e6a0e31bcc27684e907b641c2301c6f709ca13a41eb8602a36f13a4276854107bd1a4e3498552a293452489d480d8e5208c433e88528c93104c27643cd8ea61ce41e68b508c07045403d43cd8e961d44a1a839b0e020b441af89af123a24848018b31287a2be4a2091b728420da443089e513ee08ac324864f0caa08e411b8a3905761a3c94b827d16ae06f4374859510ba1cf42a988ab096612c487987610c0618144068633079951063a587510e0242c44578b630d36165439e543d884215c4a1e543f8dd21a04301543d8b2a21742a749c58a76167c2f24951a87a27141be8950a87b0dec1c08966a87708ec13e54358ea650d2a1cc6a523e150de2cb8b04a86b1ce45a8874b0ea20de4380900328622d8c34d8fa6a86742c445788050eda12b42c8873d0c9a154a9bec57126f950c63a88b30a85f50a41de542d86fa281aa15d3ad054550a6038806f06b91f861a087e0a56f08fc95b5427870e08b41578f0a864b0d1419253a98e9a2c9a989c2d10e4e504c9d49312a14f429c39b47e183c20c8a17ac7e105e942b635190ac9ef701bc1624b51a8323dec5a8542585ce055c1b8542382a206a217bc2f71135505615d9414a8430e045f1541f8056056a2a5c89b112a2204423854aa83b4a3c095541b8c5a20de4308837220950663ab91d2a82f16a489c541584764a5a989d31306d1456e08d85932122456c2a65051a0a214a2802c6550ca240141b4541387320b4493e54118c5a1872a07c08f02c53c7e1578eac8f970e04118867d1e3d19de33b82af09361f2c88a53f18e264fc2a06c08327b1502e047815aa74f0b5c1a88336a3eb1ca48fa927d10024e9c2a954098cd20a02a03c1f5066d4a1694192850ab92236313888ca80b189c24d54038d361882a00c711071e34ac8b8907f01ee48f296cc2cb046a0d9a30ac1d725b2185293ac5f324e94ffe07293fd84320b129fdc6cb0bee2f9418751e9873a47a29d5c2e127554fe638786e4a7ef00fc01e8314a523050c94847d18be61a740f487d0a7eb085c0fc508d8e561a8c84653f38e1e4fc62d387449a6f1cac3518d36a7df16a43a253ed86da19d2789cdb11cfa05fc78953eb884e11a29f4c1e12761))))) (q (q (q (ReplayFast.packedGroup 6 0xb4e0068a9f052a400c5978b290b2a26b45b686ef05a60e2c5618f6b13ea1a1c89f915316322bdc326c53b0b06167c24f85e485a72ca414a9003165e0dfc42490b1115e2ca41d0829520062cbc2ca82d30e7a1a6c5b042d396521c0c5b0400d96520a548018b2f0b2a00345618b610d36402c4538fe3156626b2006cb61052a400c5978b290b2a1a6c80588ab114e219c3b5864d23060f841698295001a2c642cf8b29074e0c648018b2f0b2a0b5476c91550dae1b8c82890328c9b0a548018b2f1652165480588a70ed60b4c12286a5001a2c642cf83a703c20b5476c82a9084b455405e80fd02b90ca6210917685a72ca4383829520062cbc2ca8a37243a229c3b5906f001a2c642cf831905aa0b4c4d6927116c207fc0f48b6d052a400c5978b290b2a15cc2a78f690842160c57b42d3a50e0b4a16ac379071e0e445b68a6d13ea26b434386ef0ae61cda169ca3706322d840ff81e91d51003608d829520062cbc2568b29074e1654006819528f21ebc3268f74801b0b4c08d829520062cbc2568b290e0e0e9c2ca80b505aa154c42588510eda20d43d788ad237a14047f7873d027e031434d83f9001a0f9c40b883b0a7100361fc800d01721e2c41f8538864f109c24f848a85ab0b4c51b86a502360a548018b2f095a2ca43838595083e1934210900b15ee22a424f883521d50b4e08d829520062cbc2568b290e0e0e9c2ca8919122a1a7c90e88a9114e22b441a906f0f5a46f428083f905a607a40f18f770aa60654062813f0846208403042d396520a548018b2f123224541d3811b0e0e165490e88a90fd20ca416a82d3095a20d419390bb0a0246f41fc88ad0f5a229c837869f1eee154c0ca80c50caa108c2128fdf0ec208443b44b3f8d261f9c52c4b2996de0a54586c5a3225d152e34e854a95d31a1c1c6873695670b441cd8363070a2db22d0c5a10e892a46388837f14da1bdc16b8d2b06a24a441884a59873246fa513d4290775279e0b28d3c933b02fc8b291ce8ad70e8c14a811b063213c414391d30d421d1c2d48b2f0ad600547af8e7d202646d490f83ba91f71a8424848f78e9e0a522c8c591095a50cc3498369114e193e327873c91632254423937c90fb153425687d7853a2c62340c427279d162e6a3873b1aa10a5614a8b4c855b102c1f84295855a2a4414a86810e22518a156c58b13ce0ab4559899d070a46e440190b110ce228443e8a270fae159c4588ae90d0a522c39b8a590dda2cfc8f18623220a2d0a458c87d144e1f5c14a8581165121f64ce82ad15660e148dc90b11142162c4f38295165241545a7887d1a6e1b4c807487d933a0ab4559838515d21a142bd948b0e6e29643769403167d162e2c5868090e31c142cb873c8b170ab4559899d0b1621c440187cd04620e1443e8ae91e1622c451382af168d22c614a9417165121f614a8b290fdb16a489d45658e5a4f742b247d7855a2acc14a8b2910c242c445787d70fda2d3a3ebc29516521a7c3eb900a90d31c0c39e47eda8aa1b54a31458b855a23dc5594295852a2d321b0c37d23110a56a4082ad15660a544348a5906fe0b2c1b0876d0fda22547ff8367109219545a7858b0a9d1fb61568ab3052a21a452c837f0dde1cdc33c8b46852b279c4ce868106c21db43f68573055a2acc5a38681070608c47ed88030ffa1f54433858728fe44e45a18295144d21ae36086b50d761b0c4584869933a15cc1568ab3070a0e4c2a383610eda057c76585851fd22cfc33f86ed0e6e22547ff884923722d3c3f6ca910e2252223f0c23528d918f62fb863c8faf165c7f68b0c86c30ab45598b4d06c20dfc52c86f70706279c82a8b4f0fc21f5c54882d706a240dc3888337039a074c0fc47d7855a2acc3f08a27046a2d3482a8b4f28fe2d1c43487d716860a5634c910503d21aac14a47e1855a2acc5a69055169e51fc1b0838313ce0de443e87ed057608ec8079203076a42bc37c87e115210d865a69055169e2f8c4f3886b144e08ec85781e111f621f45a38869100a0ab4559947f201e0d8436486f916864054327861f20ce188c9408b3e91f721ac47d8a2690d721f440282ad156621ac9574be390fa20141568ab304620d845f18a2710d70e7c4354be3900a21f41568ab304620d8447d8a9117c621aa47dcb4d24061a0243ecb4d055a2acca3582ad156621f447bcb4d20aa21aa43ec2ad15660b445488f59169e20149018a27046a0d92435d47f169d216e1c186870462201444f85730e6e1ae41b3475f86a251922fec0e703510f561ea86f303ae4ad430b865f0c7e103c1e3454b872e216c0f490fb05290c8e11d90ae855b1acc15691db14b21acc1568373144e41fc5488b4303d24a1c0ff854b0bfa279c1918f528c431bdc73681f704360c3a1a1c22303b10c8e1c3899c855b1acc5a682ad242a1a02156d06111361fa444e88670faa0e3c52c86b30a9617f44f388fb11ee289c1168f59169e47ac5488b43059207a434e91050e1621ac14a83230c42084c1fd875f055a0d0c43e8772a0c30e3c52c8b4d133a1acc2fe89e72916477c5748573212e2ca2124c2e504920dda47ed399015523e616f86f706a20e3c18748a381ca0b123bcd17323bd1ace5a686b30d011af638893ee8d671acca438b288b175214387858a8d671acc5a785470bfa279c3978b4d0d0e23e4574899d0ae6) (ReplayFast.packedGroup 6 0x17442ee84868677041c2fb852b169a0cec1a4835506a20d5c31b8861123201042fb85f90ff601cc0d383df0b064bea3fdc66b0dbe1fec5ea84df203e455c6648563274215ec2b983d715c11fee36f86cb02061fec2c184e88ff7306c91f8b9702e2059464b83ad18690d261a4833b0a562d3408386df0bee17ec2fc86cb0c6e21845a384e916a2160c3fd81da96a326a448b4b4f872607621a4c33b0a561b7c37085f70bf617e4365886126020d24189831109d20e4c2c181d90ff701e41ef43498bee18dc2958b4d0676137c664886126960104083866b262a24649748573186a2cdc8508ef88677041c3ab833b06a20ba45a68319158632b4642886107fe05041a485af0ff6211429c4b47a6464c0219dcb4d06762d1c430433b8a561b4c36f86e10bee1b2c977831706764c8c2754b4d94da041a5a3d3450b5e14ac18c85f7168e18dc6428c4d262a083449c8cad02820ffc9bf9042968f041c36f85f70d9618dc48b8919071613ac64b8b43a736306a597c0d700f52c669968cc8952308744364a6d94da18c43128b6894db17dc5aa8b5c92531b4c370829b066d24962fb85fb04d6226e10f81d8902b31242ff8ca88fc71b7c365853f882613a20e0c0092465041e2fb8b5916ca19b432d85fb0a7e041c8408ac703820ef41aa83510fc6076c53641c1838219b40839081158e17dc5ac8b650dc217ec36582bd057607644fc87e3061e29c41bd90f8838319b40839081158e17dc5ac8b650da61b842fd81c113f21f8c97583368fc70d041a8855514e21ba4313837b05961f8a0e0cac30cda041c8408ac70bee2d645b286d305822dc443693a714e215541bf8627192d041e2fb863706f214fc2fb8b59124a24a44938b650dc22c641a0835115220eac2aa92ef14e21bf43748627189a070463981c301a227e48f68ac713622dc416592fb0cfe159c39b82f7113a226c08390f3102a42f430083ff0e412c6629f85f716b224ac4938b650da61b8419c85550c4e30d458c8ca096534c542aa4b19830a2edc60d8ab381ee4bda535c219077514fe2fb8b591256249c5b286d30cda1b840cb8a9115660ebc19c8337028a2b0c2aa8627262a3214650853f163201c40f98a3b14d645941bb839d158d2c66331866d216e21b257bc0d9054914fe1d78b650bee2d643138c7304222494494807907e6105c4368cbf050e03547e9813917aa4a4429f9084958717dc31b4ab38aaa19b48408ac70bee2d645b286270c6e2a7e64b8f6516e12a462fb8b5916ca19b432d83510c6e15549778a710c4e313461a81c3075a0ec4536c27d13f129ae5db8ca1051a31ca410c5f7104119de1168676946f106431e49f593ea15543ad945b16cd27d63ac875d271926d653a8a650c4e29aa4d6c6f727ee472248cc9b50eae26da48bca770eae29d248ac63f233e10642f6487d8e961d342aa46b38d662182169c2d310c32184a0c887d16a12186430829485a7225c14a875505a51ace44b86b311f71d542aa48978ea62d4243ec75d16e121868eb8b72904312d43798ff48fff105c85f42f785ee1cda3ebc15f02b612dc0139284886310c447d45e78b4644e225ec21b03ed0f0e55f866b0ce6197c29d857d097a0f0a238c04f00a614a21e1c47109d2139c37983c28aa715f42af44718a761cb499185e708e214821e1c53b207e443425e83c300ee1024810929b09d111de347929e85330a6404544238846154a238c47708e219d23bcc0ef23c10f4602983d08b1f0364a17456b85b2517a2aac55505aa2cbc2b5913b15ed155616a8b2f0b522082169c91705aa2cbc48d82d3158615ac57b85551fe515ae2c789f508720b4c56182d5165e003448d89170fae225c2b592ab135a15dc04d819d16da0e346a18779071e29b23ebc7d70b1e27d44d6809b001a15dc1698ac305aa2cbc0ce85a916de0e9c1d48a9f146e470c7928a6d06f21de45b647d7935a0b4c561891705aa2cbc48d87d70aaa163c21c87ff255602c421b80150ac51ffe2c789f5013600342bb87d7002a35223ebc58f13ea10e41698ac305aa2cbc48d8917112e15ac95590751359163e21c82d315860b54597800d0ad646042c78a9f135a15dc1c8900d284a06743eb87ff002a3c547d893d9259a352c0b88e208fff0b4c56189ad230229b47d7838b16d91f5e1698ac323da1b5c1d383a328c22dba2c7c2d31ed62b0a2b5c2d5165e00342c7858d16de4fcc58c42d396da15ac1694761842241022b5c2d5165e15aca0b8a368b13046c16883990ffd15ae14e856b10021fa416a8b2f16324fbc3888a9f16c207a452c456b90c22a7c2b58861153e0e7411a8b6d06ca0de4548456b85aa4fc459742d596da16243b6889f104200342d7876116321f5c56182d5213a46a45b08a9f146e07a42b547d78b12214485889ad070a20848f391b9153d1d865b6858910a242c441089ad0e1e1d8456183850fc251823b0c8210e1e2db42c4876d113e246c48b82d50ec229b437b91c88ec316243b6889f05aa208400689ad0ada477c4fa900f213a47b43b08a9e8b132084006887d0b121f5a43ec821001a26b42b6887c90432dbc006874f16d91dae0a392068ec328dc1d1889916c2417c00a907a85a7475c006c9ad052a400c597800d15862ca42ca8b6d070a15cc8fb400d852a400c0068a9f05a629b4343c38f045e41fc84080f12479)) (q (ReplayFast.packedGroup 6 0x235c54c434d819e030c6528bad009a06aa001c20703c201242fb85fb211a437c8578be721c20d34614907506961fc43fb87c103d6000c0d69095188239cc5c580c321f32eb402690eb953e302a1a6c1e1211a42bc8708be721be081c02485f70bf60d343f887f70f8207ac00181ad212a31040658e73171543865f383410da61b8409e81411852329c26a8ca9075e322c19b87351549437e1a081e10bee2f9c85f8beb246e0c7c86f8cad153218a454d50df87e618f285fc3f3201a18f4656508d8682425c857908ca177189c656500d87e640341fd90b796aa328a857c31b1931425e37086cb124a0c449a7508d979204e41038c41035a0bc40f587c10fe20d1a83dcbe7069541d6174934f18820bb4833c3af19152f9e5f38c538c7a106c38e8ca6986f02049694be78e3632b25a3c08101552aee12a90de94db32ac504c74913e71cec08349f18cc619b41528a90939b03140688ba6936b21f4a2e8b5a9353087451b48d78c4e18942aa48d58d5615521a4c17f1739041e56185f7139a2f9c46a88d7168e0d240838399074628745268abd20ce26a43128ac691af0e6455d48d5968e2f9c4e683490cda1b842fb85fb06de0e440ee8ac311aa299453689a891ab27345f383a30cda1b841bb836f07222d1c1a481070cc617dc4f8831d13e6235446b8a09136a314c5fb8ae115660a924f9cbe7139a0c6c18e83a30cda1b841bb85fb168e17dc1b7839103ba041c1a28937127628fc4fe81c317b630dc3bc8ab315c227ca4f8c5fb168e17dc0ee8349187632144da81c313e1419e331866d202a4d3c1504b4795860d244e685fb020e2d1c0ff8be714da314a5a3c349020e198c33686e10d96419c15090150626041c33189cd0cda0a844bf8be7069229b4642831d168d419e1a481070cc619b437086cb15c20aec154889b009a0c4c5368ac3153e306a4d4cc8513520c749918bf6a0c30c845f04c53990a0c6c62f4be7820e2aa40838b65954e1d5c55149cd8bee29b44e64b478ef22fda570c5fb043207ea46ad47d11a92a7e01e85fb0bf20224078803093e70d2408386630cda0a8c80a897f14da26a24e6c637194126fe0b28b7e92ff17ec10e81fa91a7234c1c5837d1599234e4db837f12fd222e5ee8bf70c362fb2390cae11475192e63b8c53063e2f9a1a4c107153e0554325822506ba2d945618a6d192e2a7c32583b1186a0d24370866d06de08940838ff518be1b2c0aa93f70e4221667ba89568e43041c15d82c310c2234c2a0807a8c972d945618a6d192e196c54f852b0682041c33685f718e626fc1ac8861139a09f40de89f316b22dc42aa86ed251221644458aa30c961c824f9c65b0cda09f499c828106b2055436f85f70d964bd42ee864109d927362fb85fb03b23134127907513f126fe5618a6d18e62d9464b81071fea317c32d866d0dc217dc9778c4d04fa093c5a389f3139a45540f489be96cb041c7fa906107562b0c5368c5f18e632841448a3b14822b863ab8a3e953f041c7fa8ac314da317c54f8ae1075641846398ca116ca0a243ab8a4095c32a7c5618a6d020e3fd462f886115c22d943ab8b6b155207a45204b6596d22a9c0f48a3e95c32b0c64b81071fea419c7ba8ae10b062d9483ac9fd0eae27fa5b2c6630cda196c15d941495c32b0c64b86df0d9613a466493390e6a2b844ff4a9f958629b40838ff518be2d9455181e91476419c5638a9f20c3198c3369060a0cf198c33686e122aa41861d582a0a0bf41046575033a06630aa536ca6d0bee1554a228b64a0ab41542038405197141569178cc4a0a30fec1fc8cc4a08717dc2fc9304a08332fc30d8c58a067307c30d8c34a01b10042038ca69feb17ec96b49138bf216941f848df994617fc62148d391be244c0f488d29fe70cec61a4fefa2ae160c9904fdb8bee514a4ebcf7513fe255c1c289d69eeb3dd4566838d12fd3dd61c18381136d3da620d863c9ecb2fe45a6c165177518f6113863c93e317dc5a689f0913717dc2fd889a968f3d945a38a769ecb43841c4838314993d6695d83de9df32e1c645843d191d3aa65be8c2104a230726a3c1d906020a0252aca7712da15cc52a4d3797ae2e740bf8bf897c72ff4600825116f52dbe6378c4904a22e4a5b6c20d042230e25b0c45707bd2d562fc850d07e12d4661b85ff18a92d364fe862713e52d0e2c183de86774c7c60e4107820e29b45a18ac306760ba436986e10bee0ce419b8317264626a219dcac3169a0cec08386630cda17dc53b839313fe2d4463982af14820a841528be51cde31341288b9696a30cec4db893f16864d2c37086cb075e249461a831316e64ba426a9314969b2d0c19d86d30dc217ec3658a77061e2d340e98b5105764ac25a8cb432696493460d4b4d96861b8436992ff066d2d0e19d835114ee041c53685f70c6e0d44977835706aa0cec36986df0cda1b8432d86cb169a0eb41d58c3522124bd45a8827f136e24fc430864125d217745a184ea96a34bbc62685f7168d2d362fb8637020e29b41a892ef189a0cec64b921915c22d1e5af81c313fd2b86336865b0506250c9738c1a8ff71c2430f434982ce05bc5ea84d519910cee19d81070cd61b7c2fb863714da218466287fb0eae0d2461a85df0bb233242ae8573166d0d2653683488ff7246408343498bf2150429d83f10cc619ac49d893725d2) (ReplayFast.packedGroup 6 0x3ac00781c503920acc5c5825118ce2594001834b18a642ea159c5fb0bf200eca4141ef8622329445a80350a1e004c63c8139000e2eb4022877121aa18a43c9804f0206198c33685f70bf617e401f909718ce07bc174810901d600240188c0b01062e2c04e824d06862f946568c5505461ab4145895c83df004c081909718ce011463c8139006a17dc2fd83172622077462a8cad049a0aca003c04f000e310401f81ee800f18a43c9896318ce0c4465288b50a1e013c0098c79027200d417881091816001c0078ab30ee200ec3dc8b8b04a207124b1c04f002631e409c8103212e31041788109181603ac559806b015e24a409248b5802631e406080d50192033c6338bad17162f9c0408c55053602fa314c311194a1ef431480d5019228dc63387c3975a315431dc219053621b2314c03506223294287801318f204e484a804918aa001c0098c790bee18a418b8c4105e222d2314c1030dc21b2c1748313248a0c6480a450f87e6100c1fb90b7194d0c46605801318f20c4417482f118824c4453643118026040c37086cb14122e2c1888c410626143c645908f04aa2512287c01302061b843658311062628245a78c29075e31045c5866d0cb6319c13f825112890c465a78c2914122e2c86f801318f218ec09c80350bee17ec188931103ba0c5c656824d18aa261c024877112ca18a44b143118a1e2eb400986e102061b2c1888b4f185219ac85087c317d54286073814501ee06a47eb838f0bc242840af450f80261b8408186cb062200fc63c8139009a11f40448ab320c632ac5f580eb22ca04243c687990a1e047286fc01318f203340618c67175a2f9c62a8c3785364b0a504c1030dbe1b2c5044b4f986e326231dc5f70402085465684190c75282622a84ec8a1f17dc2fd8319202a315418f8beb01ee049403a8b4e8027004c7ed8a091852143c5364c3783120614655847d175929b64d08cac9413004c0738c9928461f6e36986630bb629b2287cc0b002605940b48b8b08aa32a2009c0130f7200d4652850f1412315451b8c3718ce437c61481371932081402487750fb60a2400b50df986e319c5048c5519320a24331866d0542329437083ad19160dbc3578a39142e0e144ae508d82e6302c91f8b8a986f30dc86f41eb8baa07aa61bcc37201b2eb40c28c98986f004c3dc8a0918aa28dc3c7804d201a31041d88c29026e30dc01d808120c603ac5a38c8b05e6059c0844c379412315400987b9146e40346208b8b186e0eac645500d809a089400985f70bf600fc97781d91ce60c04174824d1716322c0b88987025e302c5598bea986f095491c4a37994a17dc2fd80d50192033c6338bad17162d1c7398c371916310412692389413143c652821b10da282406a80c918ce0a6c5d6450f87e6143a504ca091fea0cbc5f5812f043621b414390fb006a1dd43ed913f002e319a504c21b10da3fd464c832f17d62824633829b222d28262fb82130f3718dc65640138206198c36f866d0d961e6c0098ff504360cbc89f831910da2fac64c9171054a063c0c08cab185203643ecd37709d9004e01a8c550092004c5f5812f21c21f643b88a09201a3292504cc5500262fac09790e1006a01243ec8771211a28245c580cd019628da846c819082e102c20c8ca7194632b427b861b07d5403606a80d3146f437c6334a0998aa004c5f5879b0da61b8436c86cb146e329c98b83c5194628249284a3798aa004c5f5879b02061b7c3658a3722ca32ac2eb926109d928de076812f023a28261908c988fb32fac1f9850f1fb632b41fd8ca308ea11e4655818d1759143e2fb850e8f87062c64c401380263262287d1612685004e00982b70752041a15bc6d303e3198c3a1401398aa1f640f88c67040a004c652801781aa1abc15b401398aa198c0a380170da617dc3a181070e7632ac00994531959004e80687c3103211d4651861b2462004c9eb83e883e31b4c33181f1069b1d0c08341f198aa1f0c3d8866d0dc21cec65583b1075630a4645836f026e059c870834d1fb611d40f88cac869b3294069908c83e3328c30d81f107362af200bcc550da6198c8b98c99002e29b20f5ccab19321b4c3318a08802f326418c87c30bee005c02d8137027630a4653850f26e6328c01281eb24a632b20f5c2fb0c362eb40f880d924f1005e64c83190f8600d42fb85fb21c2005c656900d221207ac0d68c41007e0d345d680c70186460a1a6c04f03df2acc60541eba52607bc5d6861b0906328a00bd1771932051c027831900921f0c1148a37188206b494981eb175a0a1c14480bf18ce005c040830717160fcc1a68770946f08a42fb85fb007e01ec51b83f3194a1dc406780d523072e2c7398c66a1c317dc2fd8057040608141048c4118ce32b44928e731fb643845c551778bee01cc8bb8209215d45de0608073009217dc3b8900d215d45ce36986e1067d45c609780ed023a13c436986e10db21b2c03b8155078a329c9288ca2a2cb13c42fc84f509f2329ca2b8ca2a27f08942fd81fb10da0cbc14d8c9917d6445e0c58baca21301241048770a1f701240238c55065e2faa870cc8b02e21ec484690df876230a2857d161195942360cb930f0345000e5e4831915c2315437086cb0682000c84b81e918820c4c178896497cf42bc5f3834103c21b4c3708ac3066e32b42fb8a9b20eb))) (q (q (ReplayFast.packedGroup 6 0xc331866b177a115c24649138bee17e40418461233a4f6a3cdc04f01ee0aca22bc5f70bf2104482183df1862115c48943ed8002000c36f85f70bf21b2c1f6841120860f7c27484570f362ef4618891382e62df23cdc5d70b63039c07f43ed80060fb420490471226167c2d586b302bd0fb605a82d58cc619ac24541eb8baa176427441e581be06a202ec0350bee17ec3c88775021a080410582e903b63072006c6df0bee17e436584151eb1001e61a8c2f185a4c1c0064001816a000c02086630cd617dc32d85f901e2137c003800103ca418c994805d07bd079605a86630cd60716029848a80bb10242454013829617f2000c5f70bf210441ef845709be1364020849f0942004c23a805d0c5230bc5be8c31185600cc03f80c302ee30949cd8c230002050c9728bd9186a13dc38f8b1080034e6c611814107f201142fd9021240e0c245ec8c1d09ee08343ba80010f160c6418f80b9183e0a1c0ff405d81e2011436986df12fe14942d59063028606a49918107024a01f41838c2f16fa30ac1a982010066030c1fc8c2302821dd4613878b21e1004e3148c32800f000c26f85f70bf2004c61880070296039c20883df093e06a2009c5870006198c335801325ce020c0298607090d004e2b380030bee196c2fc800708220f7c92384110bee17e41ef858709b2011405a80410da6198c33586df0cda196c24884a100a6411c278852302864c8c03d8201035230bc5be85b10066030c0bb8c2527360c24611814125c2101c61a81ab13e2308413f8ea90546307c14589b8800f161c33580b507d9000e331866b038a000c16a8007002630a42f1848c80270b54806400798160b545d68003038a17649cb89811851000e1a581c5000607ac614400380062f242fb84d5194e001c203879a800f302c0e28013194a174c0038caa8027000c5e48c0b09aa004c249800317921e645d680c5194e065c0e285ed00ba25945f5400d8e32003202ec00317921e645d68045038a16bc2fd804f0286481c97384f10a322e2c02e8ca3006620ec97088170f0e0fac8048201050e07940fc8c54801b1aa4006405d838a16bc2fb805d0a621c7438c83f3215e31e2009c00300262f224bfc6d30dbe013c029852490e7013443945a5a42e4c920e2c1c505ab013400190eb179107164bf8c29175a0b540e28003179216949488980930b053c20b8544930305fc5f5497f85aa07140018bc90cc619ac0a581a9210a039c06c8913091525960018bc902fe43e216ac2b70bee041c16a8637195a1d4c4b1c5f716751f0e07790628ad348943e18568916b17dc4c247db8b8a05b44c147c38ada15c45754569a44a267c2b4898a85ab041c3e182950eaa0b523e1c6d30cc61d0c3e1810727522caa3e1c6d30cc61d0c083874f0eaa2cc2314c14b0351180622d877e8aeb26542ba89808acb15dc2bc8ade838b302c33580031792198c3cc81c517164b9c0298490838b000c5e48799038a143e33583ed8cc612320e2c00317921e645d68cab038a039c28741c587da105c335865b038a025423684aa87db07141a5c6df0d9613920e2c003179213540e28cab0b6e329a0e2ccab038a0d2c0018bc90da61b7c37086cb07da15943cc8bad0c0218a23ccc04d153d18a605a8cab00062f2401e86630cd6124420582ad262e433c287c18718510fb61a586df0da632ac0e2850f0a3e11e45d6847100062f2401e852307da050c2c284a100f618060c391af1851143e653856700062f241568ca309e62634587858508b618044ee850f267231e438e82948a1f17dc583867f0dda2c24336865b05060de428787368c0317dc583867f0dda2c24574850f913a43cc300862705290ab62fc82ac8697000c26a8bc8838b000c5e486630cd60714614814b03520364246431181b206a20e4c0df2845004e09f8012838b32ac0038c0a80271354653400780062f2401e8183030e2fac5d6804f1565000e0018013038a0eea001c31103922e2c06f8007000619ac32d8c9903d61f6c654846521190c460e48b8b01be040c36f86cb035207be0a984ea8393004c0038003038a059461481ef039231546338c790da6198c33686e119320a8419b8289063628343a181070e9e284a0e4d1af0cc619b42fd81fb10da2bdc0e441ef800e000c0b98ca902ca30a40e28c67002631e42f085df194a329c357871d0aa9072636986e10352051419c41c5800e000c0e28b8b02ca05c48338c28838b004c63c85fb01c207245f38c55043207ec0e28c99260222d40a28ca50fb606a20e4c007000630a46058167289a322a0e2c1c5002631e4081909718820bc40038139006a17ec10c81fb06324c0485f90950fee41ea0e2c049008a1f0a003c01318f2040c108820d18ce425c6204003862232940098c790272000c5f580ed038a2e2c0e481090f26001c3de80d5146e319c62a930115c107260098c790bee17ec17482f105de3104645827703b907160018beb01da011c1888ca5002631e409c8103006a17dc2fd80cf000e042417482f11882425c98881dd18ce32b49a1824d0d5a42f2003c0ed008e32940098c79027200d42fc878d0f261e6484a83f326860fdc65183f109e2047418c831f12fe3152001c311194a004c63c8139020600d437086cb009e143c31487f70f2622d40038bad008a1dc43dc81ef18820c4c17881091816) (ReplayFast.packedGroup 6 0xa143c08775040243dc3c18051006201ec07480ba934f000c2089317208e290c98d85f70bf20f7c21c86df0d9613a41f68001008217ec99c878d12ea013406e8799006240c403e8201044a269c531c0d101962e0a4d3c9f1134d290e8288cb1080e32da4f8c13f02622fc24d3c77121aa027c5bd49758f1a4c6c5db8bb3176a2e8c5ba8b9b175e101c09f85c1041e032c27b92e092df012c0248c5691ab04fc3f1c13d18fd1e3601b803316fd1e0e100886d21ed181e069935a8b8700d401b8bbe8b0333149b08cb688af31448308c768893304460d871f18050bee4b783cd12e9028e5318a6911ae18c4533405d984e307431d8c1f035a03ac04080d7177a1b4c36f866d0dc21b2c5ec8101067e0c84a26927b184a0c541b7878d0f6e0bcc91c81090702290a003c04d008219ac2fb865b0bf2104c268815507be2cbc23540018002000c36f86cb05f62e8402680070822410c1f680dd00ba028c2c08449186a0104336865b09b24bc461190970e3623546104449986a17dc2fd81d9113608846108c230d561122051c00700ba30d420880dd07da1b843658c1d0b8613645de845701463aa4a278c23196a0c4c38d8968814713645de85f70bf20f7c21c8b7d0082181c3c987830f7a029405180cd00163084913944f1845181e5de804d0cda196c40487bf17b2308c5aa814925e2408c819894e8b87001c82186df0d96160202ed0430dbe1b2c02e858189d21e645fc4525845240c2097c309262101761f684110c7a01745be8c21019a17dc2fc83df087213647ed8bbd1846115c09c80a50f021e4408782e9262232d202ec5f70bf609341a18ea8800f2b0c02e8c2d009a0104335865b0bf617e461a80070d52136420984d1177a14fc618846b0b86035c040803101d604bc610944f1846112638d8554825f10e46168c35080a035424e882d0f22042c404812d02722f6403d8c2316aa086c81989a680bb30b402680410cd6196c2fd85f9158630d400384050d5213642688bbd0a7e30c423581750872170c0408bf9184a00c4559944d01d62f64610812f01aa011c02e8ee285f7000c3f1844915860bec57486d30cc61b7c2fb85f913e2036430390850352120c1ef81450b0214943a185ac8c0f2ba44f886630cd62a44243444980061f8c17d86630006175433585f70bf2160c1ef8409090d0bee2fb85f905f642142248aeb07bd0bee57482fb158627c217dc5e50dc2036417d8ac3010239bc05f859b0c0e057c1c891548c0f0aec331866d0cb6181c57b8555262a0eb4150827d2672492257bc6a925e90bee32d86cb0cd61b7c2fb85f908d60f7c8db84150f322c4457b8b8f17220bec5cb4af78da6198c57b834c962332ec66482fb19812c1e354855495ef303c60d843f10fa1aa457c47e38fc6000a575c66b0cb6039c9624ae9931a134426c853f0cc619ac32d846b15d2176429d9047090d2ba606f80fe94d329a45314adf8b920a5254fc96305292a4606c86d30dbe411c2918a6d828a06a251bc409168528362aa874d163d27c65db8bb317620bee354811f8e321552009c5db002500060008003023e0bec61589f10bee17e420483df208e014c05a86630cd61b7c365848d261214645ec8a0d25764b9c5fc4a0d887219ac32d8b7d08d60a1426f8781252e2ef24f8cc2b08ea30cc0c88c2685f7000c2fb865b0bf20bec208904301ce0fb44f883de941326845cb42fb800602d4331866b14120bec2454a09816a198c335848b00821b4c331866b0dbe1b8436c85f70bf21b2c0298409208e12342cf83df0b564c2428c92bb09d2447c359912085f7198c335848d208e17dc2fc840907be167c32d84df258a112208fc001016a000c331866b07c2047c17d87e3091527c69238448937304bc9aa47e38bee17e420883df07da410c32d92472086039c224c7e303510bee2fb85f9185a104482183ed07be2df421c803300fe030c04f87810efa1e1c05c828705f62a4460f828b21de308217dc791008a30d41fd82fb185e13645de880917b211246118139042a1dd2224c449089b0cbc7fa4449983e0a4461342fb87f61f1402286df0d9614ac22484e918464ce460e820f089a2f643bc8319065e309c17d8c1e8a7f1b7c2fb85f90d9614fc1ef411f892619ac1f089b88003000408f8bf8932b0e3c991411f800227c408f48fba62a23ec14a411f800602d408f899520860104331866b0dbe1b8402990472236123426f851902012656001811f016a19ac00190430cc6122a3f1c0410dbe17dc2fc807700ea019403781530fc60f7a08fc0b50cc619ac2fb85f9023e122c20880e707be28240a98994941319ac33180b5023e122c24885db0bf9047e33580410da617dc32d85f900a61024823911b07be11ac24f84a108ea06a40a9811e93e302d400186630cd617dc2fc80df07da27c42049047091a0f7c2cf930908c226540d449f1800619ac1f689b98cc602d4245499580821b7c03a80650fc7180c3f149658276442a3f1c6df0d960f5c274814b2742045a303cc0f07db17dc2fc841116c1000605a80030cc619ac00083ed12ca1f8c04186070919262e663818d17e51f8e001866b0dbe17dc32d85f90d96262c3f183df09d211ac4c6c5e30b61262e05a80030cc619ac821848c89e72fd44c584f309ea2fb24c5ccb109f22fc24c0c145240d25961f68001016a)) (q (ReplayFast.packedGroup 6 0x45c88b93027e05bc5bd8b870f324e6c5ba8045018a2b0c5c28b910bee2e5c203871f042a432405dc90d11ae241a005cac300161f6c2fb85f90006112420883df001a00042fd80bb00e203a406e847503f617044ac40bb801600043ed813f0bee17e4001844908220f7c21c86df0d9613a400685fb0176298c31581fb0402282446180ef262e411c521931b165e1e644ad40ef8d96002c31585fb03f601d436f84e901de0492315c0bb001a28242e0cc4f00020034531800b0fb604fc2fb85f90006112420883df08721b7c36584e9008217ec0198779262e411c521896f0ee2401c86a824d013e0a1403e85c120c6044c07881dd17c517062fb85fb00ce01340ec89748177002c3ed800d0bee2b842e0804f00a625fc46288c11172222c2c084f70c5602ec5c645c180162b840018449082217dc2fc83df001a010445f8a090177002c57080010fb604fc2fb85f90006112420883df08721b7c36584e9001a00cc0658779262e411c521896f0ee2401c86a824d050a226c4ba87991826306c2e087c280171f6c36f86cb0006112420884e90bee17e41ef800d0002010436986e115861df405d84751412032c00588c3043240c403d81430671230e4d08c7288eb17dc07484a918e631bc2e089968017000c0208449082217dc2fc83df1586232405d80010fb604fc0068a090066230c23c895d001611d486e48c38002003422485f70bf2000c20883df0fb62b0c02080bb141200cc464813f148625bc46187750f02002a05dcac30dbe1b2c22484e9009e0084032934b134e4ce405d400b95860c6400087db027e17dc2fc8003089210441ef8439001a0104504800b013e411c03e93170246418a464c6df0d9613a42fb85fb040243dc627933903b64c0402780e90c05002e019809f050a002c5db8ba524c62eba45fc6df0bee17ec45f48c395860c6400087db027e17dc2fc8003089210441ef84390dbe1b2c274800d008217ec02680dd1412032c46188bf840243dc30181da8efb2b0c18c80010fb604fc2fb85f90006112420883df08721b7c36584e9001a03443c3877d01ba11e452188bf12de2824461c79900661dd43b48781013e01f4005927b17fd22fe561800308921df423c8a430dbe1b2c20884e90f321e1c00080d10fb604fc2fb85f907be10e40068a09165e012c45f88c31192189c65b4b2f8bee401c126825117ca2ff23bec6df0d96000c224841109d22b0c3c3800101a21f6c09f85f70bf20f7c21c800d0efa2574504847512b52c462fb865b248e265a4aec5f7008a22fc4618bb70c4a231a23ac40708ea2eda4adc0330bee1dd48038781049a09441428be517451e1e109820b0422313499c8c8488eb0004521840708ea061c665477d800203441558ac30fb604fc2fb85f90006112420883df08720034627933512b200cc3be8c5f174a101c9e8477d8002003422485f70bf2000c20883df0fb62b0c4ac8033266a0aac62780d1027e10e43be8bb7176a101c2e090da8efb0a14145877d0f0e40224acc66d0cc60aac15185f7172e2dd45c0828b12b2256c312895c95d708a484c47db80021b7c36584e90f1a2ecc3cc8c108f1b061464e47838cc619b42fd821b03f2408c074916c8893003400081970cd6196c23584490f0633045c8843f0bde1f6a3c1c0010892034c00185f70bf2196c006866b08d60f7c204841507e601dc29f930b027e1e342988841107e1ecc5758b11165e05b40b78b8d16f62e1c025902106121e0a597cb93196600cc0b5804b1826324c84a939b042a3202588c0d303452bae00080d3000617dc2fc865b0cd611ac1ef841500d2010497481a28f1b000422480030bee17e432d800d0cd611ac1ef8409082a0fcc03c853f09e21e3494885808f1b196c335846b0f1a08541078a9115d632040b6843f116b22d44c44aeb8bf64ce487b8c4303f613dc1978bda95232dfc99c8b848f1b196c335846b15224c2c2fb85fb15d600cc3c6933903b62e14174871f10852a460258cb3171a2a440b688c895d704fc069930b15d3425442081ca952332cc5c6816d087e22d2224c0030bee17e432d800d0cd611ac1ef8409082a0fcc29f8001261632e45c78cbf195e04fc01980cb00962a4422492e0952308541078c7d26723112224c4f109ee4a445f7400d8002000c02083ed0892030406980d10c0e32ec635804d0102418c0558c8f02de00341f68111934232fa006c00d044e044484c44498dbe1b2c22484e8934b304c0b48bba8eef32ec0b48bcc8893000c1f686630cd611243cc81c525cd112600183ed1586112499c877726464cf400089a520aa4c2c0cb800300824bec3e1cc1117fa2f5c01b820f008e4b8427884f7208e30323bbc44900020c0c5348ac32679169602787c288932b0c99e85a500022354561800307da41549858c1b1822303c6098c03089205bc10a8555180a1ab41848c0117fa02ac01b8081173a01143bb83328b4b000446a8ac300060fb482a930b0bee17ec991933d0b4a077413b8a69982605bc60245a58002065c001804125f611246088bfd0b4a2f5a533c403092e431429847838f1a2e5c5c88b9316fe04fc2e08782817700040628003262e411c52189f126360fb43c680bb172e2e445c98b79171a2dfc2e084f70f07083c97040bb80060fb43c68001018a17dc2fc841107be10e402086630bf6) (q (ReplayFast.packedGroup 6 0x104331866b0dbe1b8402d804d0102513c831810102922d5405f848712521424094405b8036513402d8bd70006001420983ed0cc619ac5aa848a80b70d24000401b81c2000c1f6800508260104331866b0036513c0e287888037000400d81370006001426c85fb0bee39cc2e1800b09a231d408787930f2a1fe402d8061017617142dd8c491902331c10693091966012c1fb909481770004001800500b60fb426885c71975018600183ed00c2000202dc003000a006c0058001026e17ec2fb8e7309b231d408787950ff20fb402d806180ae034c3038c7d0c760d1c62c831b1935016e00180050036002c00081370bf617dc73984d918ea4edc087401b8006001426c85fb0bee39cc2e180e107da002c2688413000201045e88bcd0b8a034c00d804f02922d543c4807b17962f14100804b07ee04f486d401b8002000c00284d907da2f3406984d117a217142fd85f71ce62efc0058bb900364c0463a8bc515c208345e0831f2125006e0008003000a1364a27800d82fe2e62005c003000a134426c800125f20024a26800b17a205bc5e3400b80060014268800102d2059c64940098006001426884d9134a0002002cac3000217dc2fd8005001a0024662801b0426083c6368e730175002600282010012000c00580010cc619b42fb865b0bf6016c107806108c203bc0fc844d025e4bbc0ec8e7306024c72097cc3f03022f6a077c5f70bf6313c73990f680c30004006800500b6083c00482010426018405dc9a1266624944df8bbe80c319b42fb865b0bf630e46a392ee80b70034002805b00ae080400480030016410c00085f70bf64cdc5ea806125de07641748301049a325c0b380bb27ce2e5a05dc00d17aa00040058009000a000c821933700c24bbc1808c9702ce17dc2fd85f908c239cc1ef8c4f08123fd4872832f0b01018600090f71fea0cbc650818117ed006e662820f188d0016001800b09be0014001800b1822006c4898b908037001400080030016410c82a8bcf182201049218bf1009e2acc3c68bb2800b000c00590430002065c98380090006002c821905500c2006c0008005087203bc097809d027e0d0405d8ae8825f002c001904320aa002403085f90bee001421c84df01de0f7c03b8073013a000409f8913015a00945dd803525c2303427884f7024e2f5a077c0032086000430393ad24210016005800320864154004801b00c2001205dc035006e00cc5488b76813b25bc226931a800b000409f80032086001404e80bb092e20b441f81ca817713c40019043195e13dc5f78147240e303a04ec003208600040608607242202049ed4005827e14c441d8817000a034c0688607195e31ac1f5863b20810016298884114ce001465740618006002c82180010bee17e4204904707be13c426f843908c2160c04e921100c1027600580030bee17e420483df08c2137c82180011986172c998812f171d018609f853114ce21145c78bcd0066059445d80608037000409f80030016410c2fb85f9197e4cdc069801b0812411c1ef84f10872299a00dc001027e000c0059043266e006c5cb8cbf01a6415465b804b00661dc43c7800909be4b845ea84f10b0248cc0a380eb024d006e65b804b0002000c0059043197e034c99b813f20aa137c5ea803501750026001800b2086415400085f70bf2235400d8009013a331465f8b97266e034c26f846117aa0f7c01a8409196e012c05dd2e10b021e6c60d409d8006002c00d80090002235482190550bee17e426f809d18fe31f45c28bc50b96034c230803507be102463d804b25c213dc5f0879b18050276001800b2086137c05d801b0012000446a905501de002c00190430002067465c8b9101a6244c9ae809c833b002c001904300021c7c0ce85cb171e244c9ae419d8016000c8218001013a0a5406986070b064eb45c740bb8bee00d45e7871f017503be001800b003600242fb804501de1c7c48488d7121d03be5c88bb308c24eb204ec00b0006018442283331722244c608401b813a084c10a820f18c2006c61d409d990a08441068c73189a006e26f90968013002400080cb0006002c82190550036027426f926917a90276000800302ca137c5ea401b80160004001809d0036059426f8bc48037000c0059043013a002400080cb0066235482a801b18f6012c86d409d8012000446a80030016410c82a809d01de137c5e740ef8002032c01980030bee17e438f8295146e137c864804b1795027600081651341006e2fb85f908120f7c2c189988013000446a80030016410c82a8cc3266e003499880ef18fe08540048cb1208e14649218bf0801308540008165019600cc2fb85fb00964e8c3b887810f1e48cc08787bf00120ba4623801b013903be00080030016410c99b800d2662059466180cb0066235482a80410b9631f410a80ef025e32bc02587710f1e198c335880917de013c559848a825f000400190470a32490c5f740ef8002000c005904326b9003600184df0017002c000819d00161b7c36584e90002003401980cb02da05ac6608c13192604fc3cc939b176a320402280ef1992101c38f8215219103be000800b02da1b7c3658003089210442748c130f322ed403f816b19264e6c64080cb0bee17e41ef84390c7a26a40978c6f18ba2db4624828b04a20ac4920400d80161b7c36584e9001a) (ReplayFast.packedGroup 6 0x2e5c0628b750c762e0423c8b8d0c3601840268ab300b5018600085f7007e24042ff8b7e80b7001c0658b7a800f000c06980070c0e2d1c026863b191e316402d8c0f0bf617dc7398c4525ce2f3491c824d03d9016e06980070bf6000c2fb8e73188a181c31d8c59035a013401d808120c603ac5a380550f6e1ef43c9806117de016c64d4061991e00ec3cd85a526822f34179810880b7015c060832124f5001e062800700b61e6c5ce405b975606045cd401b80a22b843c49300800f001c365845500020f2402692e7001b1b7c276400b80020f2446f861b16a1002638382d10b21001e00180050da6198c23e8c17000e1d244f98ca0800f17ec00185f71ce611f423c863b00021b4c331866d0dc22ffc5fe8c0d247606b430d881f0e920ddc6038abd0f8e041c1cf9230800b106431e400381a2298c4e680d318d6000c0c1847d18e1000e5ef879b180100060058003000a134400084d90a7e0024609865b0cd611ac00385bd198e11f49cb8bb502fe2fca004c00307da001c000800509a20024005c061000d00262e78cba800f00240038003000a134426c853f093e2a7a004c0010006001426c84d1000e0fb497c800b14c6003409b805b00364ed40008003000a136426892f90016298c00681370a7e10e43c78009021e2e1417482f126222dfa00dc0010006001426c84d1000e0fb497c800b14c6003409b853f0872006a02dc0010006001426c84d1000e0fb497c800b14c6003409b853f08723f6c00dcb97276a002686a878f0382027a003c00b0006001426884d90a7e19ac32d846b00b62b0c0038009197e31cc05d821119090026003800b0036002410a821318c1006e003840507f6028c65787b300a6006a004c00900b60034934800080132b0c02d865b0006001426884d90a7e19ac2358001001a04dc01a800b087200243bb81690f3610146378b1917e6084c24e80472185001e32d800b1586016c001800509a2136429f866b08d600040068137006a10e405280070176101454f89a10a7605a48238b19013a431a05dc00d000600142688001199202ec0b4804b07ee035a003c00b000a000c331866d0bf608046278007054a07e206bc00d1372306c3cd8bf68177000c0028413000232dc9848b55025d02960028ac30006134426c80010eee0442051c05b0002003409b8003000a134426c87770345016e005800101a60344635401b8f22196c001800509a2136429f866b08d60004006813708260104331904726122d54278853b091a0a54040906301d6042c9958001001a04dc00d81831905006e3c8879d021a0d1408e400d8bee18dc0018005001a411c29d800109a213645e8930917a616cc14a896317a900360008003000a136432d84d10a7e19ac5e5800d08d6016c004879b1772020c21c800b178603445e683f717a2171400d849d105e1f7c0bf8b9901ae02fc7378287049a0ad202dc003000a134426c853f087200040058bc301a22f2c0068bcd07ee2f442e2801b093a20c43da865b0cd611ac0d1813117721e6c5dd401b8016000c00284d90d5e2f0a006c0010016000c00284d917860344268853f087217dc2fd83ed25f22ddc0068bd51fb62f1409e805b03461ec486a80a5049a09441a18bbe801b000c00284d907da2ddc019800109a24be4025800b1786034429f843908260104331866d04260fec00d8bc502aa1e0c0068bc101ba12a430d82a317320a1414587811446067c3ba401b87f6002c001800509b22f0c10983ed16ee00cc00084d125f2012c0688bd10a7e10e409e93a321b61e042d9828517a611f45cc400d8016000c00284d917860fb45bb800109a24be420980410cda196c0aa90231782186c0068b99009a1ffc9788221177e09444a7400d8006001426c841302aa01048118bc10c362ddc00084d125f2002c5e1853f0872198c33680b5050a0a2c151878111a21f1403d9231044206b45df400b8006001426884d90a7e104c020866b0cb6006c23580e90c7a028c5ea800d1796002c10a8209178a4eec5e0400d8036000c00284d90146196c268853f0cd611ac0008479001a0712005c0010146000c00284d9033a2f1409e801b16ee032c01984130c7a2f5405d800b00960fec86d419d8002006c001800509b2028c5bb80cb0066104c32d84d10a7e19ac235863d17aa03a400584390082513c3c48b99009e010c029828517722f2c3c0813124ad028e00180050826136400d863d00021b84365819d019603145cb8b75289e425c1898b8516fe0bc4051419d8016067400081370176183a0e2c0bb00060014209865b09a2136429f866b003611ac31e8b55093e2a7c5fb419d8176000c00284d109b214fc00d800b1622000c00284130cb6134426c853f0cd6006c235863d001610e40008041172e0a1460d8bb7009a11f4559812f9996060c5fb40bb800600142688061025e32cc05d8c12825f000c00284d10036196c26c853f0cd611ac209847926122d544c58bb481770004001800509a2006c0308b930196104c26c853f0c7a332402d8137006a002c21c83fb01762ed4142878121aa1e449d191091012085462e8bf3089a320205dc003000a1344209801b0c7a01846648b9300b60004020804d0c762acc62e92ed17e501862e3800080b7000c00284d109b200042e38bd08037006ca2680e100060fb4002841309b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ae0608926808317c486c403d80d600f4020806d0d921b54387854509d5043e342915282171b8c27641098d921b5427640eb8dc613aa06bd2e30a9903460fd82a8818324fc3ab89368177036c9fe40a388120f0204fc033008a4c9a030c6ad080a3f4a02ec2190669016e26584db0dc90166388910080af0f344b9403f84ca45e200dc2f11c35003e36686c90afa1674a2092a8800f00041e486df0d96003c00d80070bc20162003c007003600fc3bf845b0182003c00083c90dbe1b2c07f84e4807f003c06080ff012e006c0078007018200041e486df0d96116c056802501fe13ac01f814b0726045a01fc0070036116c06080ad004a1b8436586df007e003c00083c90bee17ec275814b022e0c3c73983b4807f006c00780c1007e1784a11403f807e015c00740598bc6139202bc00107921b7c336865b0d960eb41d8827d267213b201fc00f02a2006c00380c100020f2436f86cb20321dfc00f802508b613b42728117082e508200dc01b007e003202ac36f02bd00360068000807f006c00780c100020f2436f86cb09d600ee0a984be8037003c003801b0cb619ac00083c9018200ec01280ad08ca17dc26a8583056e041c31b88fa8077052c37085f70bf61b2c0058117007639cc1d7830e8037003c003801b00160ec401dd34d174e0324635401ba672003c00380c10cda00941d683b11121003e0018bf9000e000c00083c90bee17ec0078c2d00360acc005805100a62e840638c211ce600147f990331205006e0008003000e003c616845501e200361e486cb0019003e003800300aa015c2fb85fb019203545d08c2100161e64739805c801700ec2fd85f910e5001e00380610036002c06680031842030431480128017000c005800f06322b841d88bd9183e0c84613400f8016001c0618003001e18ec1d88ba0801f002c01f800500364c5c156800300aa016402b800100b60ec46178c1f206630ac1df84f707d249ac40f800f26d9016e005800307622f62005c03f000a006c98b82ad00c2000c060930115c2027c00580a31845002e9808ae1000a4c5c156805b262a17dc54c8a9b1512002c2c040a3985e30d4819871f1535016e84b9301000a4c5c15693151512016c279409fa6022b84002809f262a0a5492c85f713ea2fda04fd30115c2115a01fc01b00c2001c06680c3019e000c6168bef176231ac31d8c59076231f4980831f18fa32e415b81070e3a23dc552401b800e03340678003003630b463583b1013e103400380cf0036033463580c3176218ec62c8bef0bee31f4980831f0c7a32fc01f871b20e9027e00380cf0036000c61680cd18d60ec47b48007019a033c63580c3176218ec82f803f800e033c0668c6b01862ec431d8c5917de00041e4866b0cb611a463e9301063e2a0404c89708037000400d8007019a030c5d3847918d20efc5ef805908fa31c427c83e5270a206422080990f1e31bc40484d51785006e04f815300c2001c06180c1000217dc002801b08f22e6c5db83b126022ea45708ba5063e00fc1e8821f174617fc4fa8a8c807f00042fb803f0146236200dc3b1003600149808ae101a22edc5d7861b1749006e002841700360ec405d80d1882e1b4c36f925b08fa14a205dd301000217dc5cd8bb7174a2ea418f88dd152e236c2ff90d3043e2e8a00dc0010bee18ec00d8bb7007e2404051c5ff1745027e20b8007019a030c00180c100020f242fb8ba11842013423c80050c76307c819809f0f1200fc7f98900813f30d45ec8c2326020c7c38d8a9a80c3001c06680c3000600041e4866b0cb6018429d809f0bc60ab42ee85d717b22e846108c2b186230cc002863b09f21104819846d159d027e06780030da6198c61685d9197a1d24083873b1935018636986df00c2167c2914061800e0334061800300020f2436f86cb00c2027c24f80d10176028c5ec40d1800230bc5d98c6d0bb61784002863b09e6330462d8441159d02ee2d780cd0186000c02a8059000202ec5d08c211856001431d83bf09ee40cc30583e8817700041e486df0d96028e2f084e4813f018400380cf0006198c3358c2d012e1754243409780020f241a54061800e030c067800107921b7c36582ad1762027c607400780062df40038b8d00c2025c5c780c901462dd204bc5e3012d028e0038b8d00c217e405180a5881a14ec1f840a380020f2436f86cb16f6027e3cc84ea812f4c5c1564061800e2e340308b95013e0ab404b409f800e2e340308b9526124c5c04bc483171e03245ba4061800e2e340018b7d01821b4c36f858700c203fc29140618da61b8436c86cb210a0f12003cb79000e063c5c44013a68e0002003c00700020efc5bc800316fa01545ca8013171e025c03085af0baa17645c98b910876027627b851c812f00041e486df0d9607ba030c00316fa03040d44013972a004c23e8b7480272e54003800116f2000c5be83c90dbe1b2c06480c7171e2e0c009809700c213b204bc005172e2ddc37086cb02a2054c98b9097170a0c4c5c8828f16fd01860018b7d01824dda009cb9500062df400080c107921b7c36584f71722054c3ec400780262e3c064800716e9004e0018b7d000e01840098b9480c30f84331866b0b0e124202dc14b012d001e3cc8b7a8007032c062800724222dd40018b7908fa060c5ca40038196001c0019211000a) (ReplayFast.packedGroup 6 0x1aa46fe4a239486288c6ad4943843e089418941c5838a05fc72e493b88361512499c93b12661d444a1493b90fa1d5c49d4a6380a6102403d4a458d5e3cea489c2511225290e0bf81851b8128de0bf81851cfd288e0c08d62943b0a241468d5e94171abc6a94861852a072c55244a990c2279c2544a098d5e389a4f9c71105ae0cda4f7c3b1061e39cc136802727a9193e1ac864e8b5b1cac39685ac93db196c335846885ff1bdc17f86e493d70bbc1798f2a93cf16bc3aa88608a23083428849e3853607de10c81f68f8b0b7c3e247f58e0a1fd24e6c52d0a15221e08d83248ff326fc0b588868be345542f892cf0ff126fe87f8dd2937338dc748817f1af526b66b98e2f031a3a624d4c3d30061269e4238fff232e3f624d2c15101ce0fc24cbc4ad0b2615324c9c23b0bee1a3433a42678ce619a42ce9442821b04cc07682ef021906c613381b103ad262e36786e309c9262601280be8b73101c09f85b925c120fe948883f0ef125d69478fd692e741ac1a2855492e301d47bd496d98ca3f9443849638e0a165c800495d9baa3a440b28d04836f06dc0fd495b9d2e05fc6c0436388420d8a4acc2cb05a229124a7ced11da610f4682419f855e067a49fccef1a760bc469046a79a163bac0b98dda8a7f213442888270f9a42c42228f0b0d4e14fa10ec051043a01ea49bc795077524be8fc900a86c70df48f98362925312b4560492782e205ac6f648fb894a128c03d48c99192345478481711bc9232647d816711910da6168823106d1247e6a18e1902ca3c32486c3a11219246e12a89138bfe2372487c07300f20b12344c3810d11243654a8399156d24261ce83a914fd0c1e50e83a71415058e18393a102c5241e71f817f1b051a2611886890339240e53f82c9149924061d48a0091ff3cbc7c582f11c2123ee4f38e1091ef14ac84848f585b6076246fc2d1167d23764f789ed0eae27aa46dc6e509ca23661e4800091ab189424d48d181e20572464cde502d6339a461c1711a2122fe3939056917718c430348b980ee464a44bc22304520c4a449c75b14e1192632484e8911f14ec14a488b86064c8a439c225044209ea434c14525164f2c03d484590620c3c16d81f6908300cc0669094907f0fac99143ed8ace15a456c843907da15ec2d2480d8d5e035424e4365846220344018364907716542a6483185ae0c3a030c21300c11b161cf921a8c9f0ed410f830e86c722b440283630d8a193a35fc69b10d1193e06b83650d7e193a417c14126e11d9e10b93b8840701243b38202903f411c2454809822e00ac0eb43c78f060f1a403cfb51f7d1ffe344920c8ff30b9c21747f58b2e046c83c87da8fbf0b2485547db8b2e402a3ecc3850fc116962b48565165500f601e85a487a300f41e847d7807a1f5a301c03d0c051f2e01e90708f8f00f49d547c5807a4472261c03d09851f0e01e90108f7f00f486747bd807a223a3c4c03d0f111ede01e92be835700f40d547b5807a4ba23d9c03d25291ec601e917c8f3b00f48bd479b807a48b23cac03d22791e4e01e90d08f2300f4869478d807a42e2217c03d085d1e2e01e906c885300f42144783807a41f23c0c03d11251df601e90228eef00f480e4031807a00c203dc03d00f51dd6397872d02bd1dc634f860a8de315ec2b889e2874b51a41d2839f14f518f637690588c6b1cac9fc44998dbe1b5436d86cd283902e635181f88143480c0fc407f80fe030c3c0878b105a028405c82af0931163e06d858e8a631a64298462b8746428a1f2c15307c9183e16c89ac8b231c142c843c38b320f0a305c7050fe90bd637782f48c0f1bc4a2345298e1a14a228ec6710a3917c639791868b97124c57b45c38e72225a2b2c56d0ac9170634f88068a17164c88144bb87ea12ea123c433048d02ee14d80ba8407080c28544238962108a260c7111a5510c62d4843085c70b8c26045bd8dee46422d9c6f72231168637b90368adf1bdc952430f8dee0c3a18ac6f70629158e15e81f3053d152e1ce91f48a7f1ca43e545318cfa49b2294c4ad22b51476330912485271bac1494011826a004228dc03922cd144e11d90ac89f300f420d822721a5132e1c6838912d903ee19f833701f64a9a254c7510529125e32c865f0915115e22b893b11fe1d74495445788ae1d4c3aa891a88eb06140c58e4888af0a543a888f4889b1214240867486271bdc18944498a1246b2202c1470a260cb409281290a364a3a1fdc48521990fae16b83ea87e300f487e43ed8ad24f0c4c843eb8e2647321f2d0850a890ac615889b3166a15c457e42b1856215ec2b7899287bf04e41788346879f082c144850a878b0efc1fa83ce8783020c2ab815c869701cc038863e86930cd48fd833886830a341458f5e866736746ca82891b610c06041936b247d091e12380bd01250ad612282a0856700f402790e8856326242b98adc855319643348282851f1c3c2d042858eb607be3ab8294827b19cc234406b855e49ca01ec13d007a01aa0f6cfa51e7e0bc4716403d8d4200f42d18746807b00f480d41cb8eb61d642aa41c5830a062c72141c182ca33fa0d1c5ff0c69067e11a854a8037006c7c982f31c1d067639392b2827b21f448f887d0ea224ba09bc6f71fed006e176801a80830b24020412f8bae119a088c2eb1101030638e871b1fa101b625b857d0ac5)) (q (ReplayFast.packedGroup 6 0x1a345d64a9395260eda172c2e500612a4ea2683ba9503020c1b5815a8f43106c31f82230f4105262d18148949f05d42b48e8e9487480c5274a218d1e09a433a41c183823a2a505c98511eb13642334889911226fc0b68cdc88d71a3c23584d108d1206e0b981751a051ef647a881b0f7905260a491e7235a471c89a91c707ca282c23e89b894170a145a9869093574d8c5e944299b0a10a476d47899bba05c4686442985223aaa101c6670cb2039c06f8428835b06b4101442988522882363ce391afa062c7694611956a152e3ae8ac885330ee41db80e10f1107c61428b3b1525052614c854b03e2174445c84d3238e18448d6871102911846348828513550a662a581f10ba20a9c26a82990ff24eb40568025265e26e22a5c61103e3168c0f843ed895a152a0f8c8b905321cac15381f1278642941f2865f0cce4de45eb8b9d07da053c49d41f197ae0a641f28991054e22e40f893ad015a00a404384db8d42515c24541f197823a5a0a4c1f1029110de7438b471f8d0a662d1829887db136c3548a811a1a05b4776429987da053c2a29085081a24ec153929109b210dc45c872b20361b5c369873f179e0a62348cbb515010a664dc829904e61a441ca83090c2d136e5408ee102da341a21bc3ed1172136c2ec84370836290a21bd291086d136e1f688b916f61b1c26d40cb81961aac50544db89b62dec0a7872b17320f9438883bb06060d724c8c56513212f869018b3e96771d7443043ed87da17442d4858492b701a403285448c2317448428b7887db168c1f640d1a4061a8c06843ed8b520fb43088bdf054e0ebc006872b17c21a844c8829912b6479c8d6429989020a62308c27316761a4490a900f07560e5436b81090c220c4a5f0c565137d2f4e084874287db003445c83ed0d921b543248b790292290c21bc43714cd2de62ec925a9173105c2eb88b90a89290e8af83ba87db0fb42ec85d70a822de2504ca430d5628225bcc3bb22be3ac221bcb790d562ed21f6c2a717b60fb49e183e5086e02b45e98bd7850a26cc3ae899e87db0a9c5ed87430cce471c1f68bd597ae2f521a0c3411d252f7e138936697af1abc5eb4bdb882e12aa363c5f70d8e172a1a0c3411dc12f5e3548f8897ab3e1c3558fce97a74d643578bca95b312b406b49bf937e3a5a1a0c1691bad0cce1a0833315b23e0a2e5d2f50b961aac6354a679e36299a1f6c56507d92f4651188c902ce06040c28d6c8aeb2dec153854507a2104c085836f22aa14722b4c16902de374a1f6c5690aea0fb25e7d20f0a3a0dda047c0891766023a5e4ce4b031636325dacbb51db504f6330813c97870a9496f813c885b10b40494bc197822f0c7654bc182de2f020dbd015036e0c4a5e2cb8b1c5a05946ac4b85970a2f240b6816919c12e6e5e28b9a979b37740b28d0c97973a4c6eb81651a0d2e265c48d64979334bc0b28dfe974b196c335846488db196c335846c935323d4815442989a249721e3c42913520f1a47ac8f5061926462b4857513212b661488f448b4b155c2c245658aca16942bd857315b1256e4ad8e3c817306bc05c49bf911237620a4c14917491fe63fc89bf27ca372a0e0c1c11b9d2f1e68081651ba12f169c08d4502ca386a5bdc07924cd2d367b28b7d169a2dea5e1c16d1a052e6602d82fd17312f060b58d08977f33e40b28dc6977726cc4bd837f12d12ee668b81731e312ede9b28bf8976b0604720434186820cca5d9d30905a92ec6675816d1c492e1677e8b851bbd2eb601381da8507196c336828284cb099413a86749757196c33682809753007c0ad4ba7974e2ea46a2816f1ab12ea60b5816d1f7d2e9e68f8f0f02ee3c825d2c72b024e46b4388928e9027204c0564ba38cbe46ea5d0c65928112e765d18b9d1742337c0bb8dea97472e8c0b5816702de33b25d1cf0702d205b46724ba182ea391468d4b9d9a2639146f14b9b9e1e37bc0b88d1e95db18c43168aec96333c5c58c8e4c860b1cac182940a9733053c8a7446b8d1e11aa5c5c16902da33c25c4c16502d2335a5c2c1731a1d2e0e0b98d1e85471a8c1514a4f8d46457224aca4f092a296a530ce5f1f160c847a44a5f94c218c452f43c7878e00c2179cb8305e6384c1788f3097070bcc17782ed1be5006e00d8f3293b719e433e89da96a7516c9c48b5285e73cb470482f31f1921b601a8039006633a2195c32b0dca19b44364b799d5e06047194b779c82060c7774b759fe63aa446e4b61800209ec5c18c6318e6246c61c4b519b1e2d44726440d881a449a5aace8103023f0a5a8c18b1e2d21b6152886c969f2d3c7ca8e79063e3d6a5a7cb4f1cc20c6c72b4b4f863a0c847a64b47863a0c847a74b19863a0c8477849b993722c62085c6cf02152d0e3309474967f1c441a44b3b921e25c42a24b2f830e35a258cce911ae6062c7174b118302060c76c4af780a2086403d4ae985de0bc47274add895a4c4a567ceaf031638ca559c285147a1d745144a999c76060476a4a97853a12a254ad00f0e8a1d0c32c83fa9523345c3548d1e937326e40c281811ad128561cc8a14951b087c112830c81a7366c3548da0819734c43548d2c8193032c06480d288eb11d46c540c9819e032466740d39a2e030c6c540cb8196034c0628cd495033a6c3548e9288eb11d47884a7f9bce1aa46f74a679df61aa477f4a439c06) (ReplayFast.packedGroup 6 0x2f1e1ee8bc685eb0d1417a4bc78de64ad25e2d357067d2f06318849a8b230b2c2c84bb985961bac5d9c72928792ec6256937c975b1c6438d8f968d971b4c3654927978e3a32442cddd02ce3a6a362c39f0d8a221248fc91f124e34740b38cee97530a341488f468923198c156849095cf15ec5734a6794ce3aba5cfce91031e38ba25ec4bd076d2e66207937b043927b600083c913d92e2e5d582ff04f5236e11083348d971b2c37086df11b5270e4e18e92946f3b5c51b8d8086930d240fe48d986e62672234c68f23de23642344a9995323a524c9c99304764bca4dbc9b71d292e266bf8ed5031638ea5c1c1851d2d29365268e9896f7139c208919a96ef105410e49098746242255bced9030a360a526cb111c7e062471b49cf8cf2444a4e1ced3030238e24dbced5030a35fa4d6c72f057645541d9827b17462e844c981b292fb03c40aa494d929a25f41c68385139d25f64f48381156925de15d80be82ff05fc5e48f12839b0d440e68830929b267c4bb894c921b243455b83a714f10e26439835c85870b0ca174383a03e0eda19ec383067a0e24871438394b6291c1c189c2867b27a41bd8ab481c7038c3bf9179067925ae1cf905292ab25f44b5837b12a925464a889d1070e29224bcc9ad16ed255e4db84cb12ad234e4698a4d070a29da4b3c9e512ce26bc1bf897896f3038c91f4b77a3aa41aa4d6c3a720d5241e4d6890696ab1bdc9514a15843e01ea183ca15060d2cbe254920a94fb0e841d38a7c96330d5c1aa807a93830e344e04889870622224b0c3830712258257acf7513fd2aae5558afd079a2a1202bc97d00ae26ca578c3a10752286a4afc95f285a286a24bd291092d2bb6078940a959f38847cd82f11e71123673780b10efe021c2464a9197123632540cd271bf2059477b405780ae26da53fc5790ada2cc2535cbe114d60cd24d6c3a11359299e5338289051a35d2533cd7b05163a9250eca1d1bee0a2c6b14a4f8002110421d8b8e946f062c71e440188023a5a0bfca37030205fc6d84a379cfa06146b844019c7a060476b43f5800210041fa8cb6944707cc19a40218042007c026804f02ba34da362cfe50d892886013941e935b0ea450b4907958e0e7451d446b884e11aa45ccd8711723a140bf8db4902f2b3c6bb43e9902e0fa20c1c9ad120e060c59749a99832061c5cf495993522fea07dc6e301f5125e6b58e64873746d424b400987360022288c1390a21240e4ac890287bf08341ef405d86aa0172505c28523a526fe07e8a809357052c0f240b9842e02e248ac22912290f5625c83d480c3035403042f78dde0bda4d4cc19031230224a9c39d1579251e1d483a1060d22e60c181871ae11f5e3eb815e9113254c4a483cd128d1f5e397914c8f4333cc0b98db68da3333c0b98d5c8d5b0c7418d8e588b9f1b4c3688a21203110fe5ea8a0902e6032a1d2c43f1f9a355c21e8fca872f0e942e78acb072e2a9a2e7c3a5147d07b657681ec8ad317e4335866328b1125624a8ee0887f10fc6a6843b1aa110fe21f84411f91156e32c8661054115162a28dd90ad2372a2a2c545149e059c74b45458a8a378c2b48e168a8b293c76544db9ff245e41bb44979cda07fc16d830e892b3acc3568eec88eb26fc4448cfb02e6372a219c4751772379a120c433048111d65d8816502d2353a0efc9a903bd06d601381b511210a667fc917920e507b657a8af0811f023c897415597521f5a0a7c41b209d05262be815e825f2f147908b831bdd034e5bb8e9a811f1cac0a480d301e2023c097808302aa13640a780f1022e020c26a82a712b626144098a5125ce4d8c32f855b2302503a097c08f01a6135426c812f141505562ce815c811f22e40a480d301e2053c2d485a3081a190c2d486a101e21cac24b808f02b9034e39581ed01a60adc94640d3829207b404180d302aa1744153923f2242406456186a120ed055606987a10531034e0a481ed0106034c2ab85d10f2e0a9c91f8a5108a21a845d9841281a711d40a481ed01064b4c0aa85d70bb205249cb80d314cd11d60aa85d90b3a05240f6808302be057407e8475289a461223ac39107710a660a481ed010602c40aa85410bb216740a481ed08ea4cfc14c4475a49e47b40af415583da05240068475084e055435085a926a2104e347902502bd055623a81ed029226ac2098b790a8a0554549447582920a9c91f81ed83da1e840a484db011211f40f693970a5612542b385570ba2057c93882a716f611d43509205226a134405f813d235207ec15083ab050a07c45a98b4f1632173c5958529161d12562d1814909b611f40f6925d0e861c44233913508262de49cb8b7b0a8a05542d4927103f60a145eb81f116a6387c24a8b1903023a1a0fdc0a103f5136e2d191c703da109c5bd814908ea4e5c89a86a10b5241a4938920509b6105c2a2815503f60a145eb81f116a62c645118a3702ca33620e2ca7f14cd034e0e280d294ff032c0b28a0883db05240f685758b52057a23ac5d907c907b62d181ec838b1abc3558b5481a711d40e280d2892b2e2c53f8173152107b62d48b7b11720524350920503da05549d9838f0b4a15d20f6c14911720f94350920516f64e5c1db91c7071e0e442d29271132207ec0eb828503e22d3c35481ed09292d4635486af1f0111d65a886a908e92cee32a92bc8d1b))) (q (q (ReplayFast.packedGroup 6 0x142428c841c81734c8c8ab814d005603cc5c1835c815302a403980e514da46bc5978be104ca0ebc05c815f04d23b046ea81711a09099603980a901ca46bc597872b056e4a34131901922f20b1401380d084c701cc59782b70d4216ac13241c1952e023a054cb2f0e5602e40af80a912ba2d3423a8927076e01cc1ca858504d20aec139826b0b7e29ac9df83fb0c6e14244db8bcd0e3a27d414a40a9876e02a403940b980e602e4073c0e50c5102e61db839500e60edc054932302be0aec160827304c62cbc3958b3f017209a476b89b90aca11f4226846b0d9502e6991815f0b0a137c4dc847d27d502a6138839480e7057c05480730956039c1d6895d165e18449df871324061d0c334865902be070423a83950b0a09fc25a80b90b5a27245e6913505121aac4fa8a248c2302a4255815f00e6039c1d6895d04d309a40f8828507321842134d06b0732080e77a8ac481cf12ac03980a902be1fe4a1180e728524efc3898b2f0e860d2c5d08eb10aaa254476787191d92080c13444ab80e64c8c8ab802b01e612aca148b83165d12ae039932322ae00ac07984ab165e2e0c96b83ad004a057c361839497070d549df8713103f028419f46c3864602fc4dc44ab80e605341dc91af06ba4efc3899157005605341ae80f326460cfc0508b2e88d3205c35786c684d3057c633407380e60e541da41fd8e321c7475f40738152057c03985850aca07f41348475181a3acc0738ee10d5e155438d834b1dd909a60fe80730aca16140af93230776036451b41fd815201cc2b2858502be09a423a8c0d235e421407f84ab0c7e0302039cb2f03fa11a403983bb01ce03642278c5524b6141c3a1446983fa2cbc05483bb01fe0adc2348481a4be406a234c0ff0d1e1cac2e78c55089e1204234808a8b9f114c80d84638d921b0a227cc550e861b2436a870f089e207c27544518f0631220fec0a903fa09a631483ba83fb1a3c25091d109be4faa0ddc58505a502a6054839517a902a60af8bd503760eb405485850aca4eb476b8b831b0102a65ea81bb075a3114597872b02be02a405381fd001a4a344dc84050d4249ba0fecb2f08a207f462a8b2e83fb173c3a141bb97aa09a413b8c45165e1cac0af83bb235e037c15b80ff14da06a49468a4317c207f40dd85850aca28da0ddc06502be029c231908709ce06ec1e98c6888c71cac2318c558e7e406a5eac3b503920ee2060c0c117aa1552622c9ab215226ac9918b2f02be31141348c5522ae00ac9e49353137131564d583ba988b26ac1dc468d98aa1c7462245ada33e312431b4275a11e09ec4c980bf0d1a022a132c27501c216b49bc842704c931ae0938129005603e4958489184762242634c78300624aec36781009883310475b4c678b0a15944e08eca89c311ec071432b89c240d4195833e98c715cc7654c0b96a23edc3558f7897ff302c5ff4c5995f221f457d41659c42059478a4c57a576161262ace0b0e32383a629c6371109305e38c8c16973308fc8bc4a6197322984734831f1ea5313e0978bee98930f7437984ea94ff29fc5a48573164d0bd617a8a04979b2f3474d412f8e3604ba623c53d0a45311638d8e2a98873cdc7c182511a91300e25a8c02988334040b88dd09733298418e831b1ca52d1e70381731a691ab65a386ad1cc505a60b6816919990f3652083cd1435230e0bb8cdc90f321e49b788c28e0f1bec3838b98987336f46fa83211c0d230e4618f0098170a246054c33828204e470a4c29808a30a2615c72f27d930a61468fd2984f48fc16192aa93932724744479b8a42014c3cd4c1f8d921b342914c0d9d7634040b98dd097331c0c54d471f82d205b466d45378e3e14da29ac4b50a6a4222515c34b173127266e6816519f9271e5158ec69383271c4e489c097873034723446f88de2f0a60bc2130a6d272e1be83871395230e4618de0981f019c032835c981b36fc0b28cf493d727ac6f882ed1c0d302e1468d92836b06bc0da4c078446075a515ce9302ce375a442c8851d9d283e316863114550bd651c8a0f145a26ec16482f4980b137423742919eae3ebc1488daa98074c8c26a8522980312dc2744bffa5a2366201fc0e1007e118a227c4e9089e13aa12ec1c30d0609724efc09b13bd2fb668c81731bd1067e56489fb0aaa28f4552819f16cd1d3e3118bec8d6b224c3a786b493830e144e04a0182e23eea4eacf711e4e0bc4700495f92be0e2c1c28a00938f27244e38a4a93930e1c1be838b13a91ad63aa8a6e89971ad4265838b13912ff61ed84ea9127224c53b4bf59d763a340b68d0097e33a3475d81691ba12fbe5f78e0d1e0a059469c4befa89205a40b68ce290f334cc43c8f008a63026c210853085d70bac0be46bb8e0a1aea458c8b129152fb689a8a8897d72be43a88afc97672f9458e4bb18ea22cd25a9cd251a791aee38386ba8d6b29dc1c389fe8d1329d43778b728a7f19f41188bb10ae2108404d853e8aa3108434483810aa1096e33e82af045a096a2a8c6b50aa12a265a9938e9427290451c87511479271e1be8381138d1b0e36a84ea8d8350c459a46bb8df62a222a8c6c10d761b0c5d98550879b284c1e68a3c97cf09fc1ca4be58eae2c825f1c751163d1b161be86c497a7245c33c916a979f2ccc3ab8b36978f1a2c5e345f581720c4a257c5f5095e22025e4c6ef021d) (ReplayFast.packedGroup 6 0x26c57f403f807e16ac597403f807e0eb41d7801d071e01cc59780b901b242148d783e514da18a4260847d0c7e00740db804d0b521a840af901b1d6202ec36b8a7f017a0a8418980c10486161422881d8817300fc59783ad075e00741c79085235e0f94521836b01c2130405c814b0bfa18fc1348b89102e1b1c138811f1f39038615b8711243d02ee758833304e502e61f2801d0dee16a480d86d509d213ac2c28453089d00fe01f872b165d00fe00e86f7007e0bf405d84cf0dca1354070836b060602e41c7883f165e15bc39f84270cea116409240bb803a00fc18183bb06d601cc41f8b2f0982038c5fa80d1137202ec09740e186d60384395872d037503861b5803f01c20e542c2412584d22a644e182711d71038641f80e10aca1002070c5a905a502ae1d1839d14f100fe03982f51cde00741c78b2f0e560d04890834917be0384055803f004a1a8c162897112860b5c0924341965e1cac03982f51cde0d241d5944d01562fc401289b926e626dc13884e106810d26597872b05ea01cc737834906d72cbc00e838f0ae90d2600e86f7060b0eec20289b885eb00741c7830522420bd2199d11120d50bd6597895d05ea09a41a882d70bea27ca182ce1f08ea00741c7815f0ab22cbc2b7826881a321840f89122817319a43388661003a034447e833301a219c4330866911fa007437b80b9080a0eea05cc07301a202e4071ce6f137102e603980d122f219a4338866127c6038c339801d071e1bdc89089bf02be119405c8c0081a319cc33486710cc200741c780d1107e0c141a490e713710d2600e80d106670c0c1dd43058cd219c43308aec81a300741c78b2f01a2448433482f592ba1d0c388826881a319a4330801d0dee11d4182871104d2387a039c393003b05a41a4801d00e6034417a83910c021cbc946833301be0ebc536846900290cce03980d1165e0e4400e91eb05ea180419983bb083a457c7588014866701cc39780d1165e0e4400e91eb242a4a3419980aa85eb0bd41a4c01d00e6484c59742f580e62cbc1c8801d01a21cbc946921523d60bd405583af066725c40128125824a26e217ac0730e5e03441c88b2f003a47ac94682f51356037c07f908709b50bd61dd9429203200948b189b8838348840599367144d007603980d1003a2c4c0e083c105ce47b20e0c07301a20074589839103ca054ca259087230900760e080d1010601cc5499429181e48fc528839123da4b3c07e8031003a05720e0d1e7165d04be097831d063638c2097ce37063e3a92068c12f2646034403981c101ce052c31481170bfa036417386c7102e0ddc33986af002a4f0c53f8a36838304bc99180d100e62cbc4dc921523d61a8423e84830e861b5c1bb851d28524112097c2f5235e0344039812f20fe0dcc8d08ff911460ed2097c2f5235e421406883af165e18fc097801503823ac42e7924a825f1a84842812f0e850bd6068807308ea0054597895d242a47ac55983a303e106169998b7d184a05c45de417f978a0ce2068c0d102d3198c3698743165d053e96386ca81a301cc068814f0aae05a48d79085289649c488385a505ea05fc072879103520ccc4b891550d9e1b8c0c285f0866708fc8f692350dc6312217ad1af02a20d742fe9081277e04f426e87c482ff03441da416980e603440a7855702d249c42d2817f06660bd2057c425015d0cce112841d06ba1acc8d4897122be08fc89a923485eb03441db418588be13aa0bfd27121020b7c91e80f7073e2cba0b4c0d10771053e0688073029e512c8d7816901ca03fc35991a9058a421c8f6416980e646bc1da86b302a242741ae414f81a20e0c5ce40d180e60db41b580d1289642148d783af02d2155c2d29271029e2cbc0bf81fb24b6406c227873f05424b0a0b4c0d1075e46bc039836d02d24b0c24282a1165e16a493881fa82d303441d683af289601cc1c88b2f1fce05a424040c181823dbc7cf811f1f4905a68d7908500e60dac397939724b6141c28183390b4e2a5c1a486f30aaa29fc19982f4825f1c3c36486d524b613a2068c12f204212ac0788643203e49c4039836d072201d41dd80d112e104be039812f0b4a0dac0b48b2f02fe406c21386a10d921b54615845f09d6023c00a417f8e1e12d431a8c050e8505a6039812f0b4a053e22c844b08f630aa097c073165e12ac938836d07221cbc235843309920eac5f7827102d22a542d5925f011e053c097855482d3387c0b4817f030a4e5c5f68f1c89932cbc70f83bb170a4f249ab86af0aaa29fc540828914721d64512446b965e11f40bf80f7053a11aa255d487165d11ae3b59083024e0eec901897082ff05a470f818503161e840bf4169952205a436844159d821054747411f8d56047a230c51b1919116e226871d1f25113638d87191f1d03460688b2e873f0e7c535441d80ee01e41ae42a78c6e1bcc30c40b98792000405c82a6882b060471a439f86aa1c4440f426591a609944af407380e60e562d48b2e856f051463542b38e321c747ce42739daa3ae476982718e3a2b7a135c81b1ba509961cf8af107162402131c41509cd02e628384c8815301c403a931880e7057c03980a907620eac11282630ff202e4597426380e602a411283ab0762038459780b904c6406401387851cde057c2a285850b7e118422d86371372051c159835d277e)) (q (ReplayFast.packedGroup 6 0x332204bc005153e3322034c2950bee2b8c3138ae4809317dc47288e30c4e2382001cac300d2004c0018049012700041e480050cb64a7a024c6630da6175c3a481070cd6000429d803d088201249d68490809317dc0248b9680d3198c00980030da6175c033c749020e0014663873b193d000e00985f9014a2b0c010800500020f245d28003186a30b421d80558bee07b457788d715e5000e0018ac30042001400083c9174a17dc0338069149e10ec5ef8cbf00aa323a034c001079200145d286d3007a440408340679586198c00083c9268600840028ba50b5e1b4c2fb85cb00ce32fc544887d0699019e00085f70876019c5778af3105a235c408848f196d0086369866300420d32033c43b0939015639a8a88804317dc31b800500923322009c097000b00140318065002612fc01080050da6198c3a184568043004c00286d30cc617543a4893300a9004e00280210026012e97e805300a2013c36986df0bee11c44ad84f311de239c47488eb0c4e4d7c81940138042019c002801f00261e5c0254067800a233446587591179012e010800500ca018c03380690cda1b8401f8bb706de155c0b140138042001497e804b007e024c26a80130771024e97e8053009e17dc4bf930711ce02ec2c04021800a15f4010405592fe4bf4029804f0bee23b4482890b11ae1602025cbd71342266c9868c3480271b842fb85fb003a06147398314800b00140b4400b807e2f5c8d14005801600142f083b70016004c02a814d044a23ea002c0130016015400285d30bba17842d78379124a0eac134931500964c8c1c9838f2646050c07486630da61d2408384a315ee1e549d3887d033d012e00280010072001c98b9301055a2b8402584f321ee2c5c9e68c5a80ab002c00986630da6174c3a481070bba17842d7800100720f2433685f70cb618dc02a836b01260a041de933916c22dd4097887d0f0e0f045448cc5172e0ffc09f8253119e436a049c49f0bee18dc2ee85e10ba6015433186d30e92024c98a826906d6041c2d78001007202a4184824310fa26d45f58a8912620f2c20240a98cc61b4c3a481072646300c15684f31419024e33686e10cb609ca02ac66d0cb6180402a827d26720ef202ac6010f2e020422a83932646060a009c00b0bba004a024c87d151100f643e8bea8017002c2e8853b0ad1002e336800b00920324009857d007a1de4840815e807b4c8c01e86d30cd619b437080930ef20d44181863b066d0126024801301520154078944b017315f4070405580921754005801301521b7c36985230cc61d24083866d0dc217e41ba80b90202226c1d88339061e01544e08bbb05f64c549f084f280ab198c369874900aa041a080c6630da61d2408385f7065618dc99c8b610b960d240ff887d049e27da05cc66d01521b841ba86d30cc61d242fb8bab05064ce498082bb0c6e02e498a839719421aa464d400b80921b842fb80c90016004c99181a313de0402097c5f7072a26d202acc950e76321a005c0c9009219b4370800b281a15fc02a400b80921754064800b025e068e2c19220825f040415d93530a1d0406336865b26760caa064c04901530eb41d7832a80171b7c37081010016143a024c5ed00924f140094049819227b405485af0002004c1b68049113604bc56189a1069232fc5cb8c4d04aa10f44a5412f86da226c0dd812f1586000415b834902d62e3c5cb8b7f041e068a1a4c9ed00020f242fb8ef9072a325c0f68aee809306ec0038349000200e4369866d0dc2196c2fd82832672409c02483fd15864c541c189a1080b432466243fd809206ec0038349000200e40978ac3262a0e0c864436d8376001c1a48001007219b42fb865b05020cac31b93390b960adc5b0836d0f0e0f0446390da878317dc31b812f02d6047c5cb439f90fa1d444d940c98152004c2fb85fb01924c8c3bc83031ce60302181d32306a20caa064c0a900264b9c0648ac30bee17ec739800107921b4c3318743020e21f44da8a89176a3fca064c66d0cb60cac99c827d1cde34da054c5af0bda02a40098303075609a41cf879901920f044ca9120878324949808ae100920d2400080390bee18dc98a90f70aaa432465c86a919890e7e05485ed00260c0c1d593c5124a16bc2fb8637262a17dc31b82690692000401c800726022b8402490f721923042181c66d0dc2196c1958273a6720c0c9cd82728153004c2c180a8865717dc31b85cb165102a636986630dbe1b642fb8bdf275a18dc2e58555262a0c0c0a6888b1fde02a4195942884ff19b42fb865b04fe2dbc46e4395800230f42ff8c9687070e0c10a820918a10e0e642820718bd0dde2fb85fb04ee0c240ee404b809618ec4b742b7850600042fb82b686db00042fb8b87187a244c64b436b800630840668b7c8487090c5b6820b187506ee4f881ba84d309a43f18c2e8097012c0228bae869300041fe83ff19710d065348bf885fb00041e488150bfe05b45bf42f5998e32ec2dd8c3085a7088c18742b7983a30945be891b186904be0978c2e84e70ddc5f34269828204fc611424396da31820ffcc4b0e7630fa0ddcc2f026a2f62024c049008e2f72097cb9102d63242092c83127ea0cd2071cd5d02e2333a070c15f247a40ea060c351106102ee14a88f10c4e23ca05cd06b0bf607fc199864a807f05a401f407393fa) (q (ReplayFast.packedGroup 6 0x840c580ba82d32ccc2c98b1c826f17b409b80690afa137c43e858702d215545998afb158e1b9c0d64169a242159c07d81b904fe161c3ab81a1159605941c2876d02d2216c2d089fc84ff161c0b7c16f034109f61cc9150826f04dc0344273871e16f209bc57d0bda00540d0801509be159c3a68165109a1db4413889f026e09a63ab8afe826f19e48b583c90842110c2238095122e0e3c09b81b90d522e6a058d2ab016102ce4b0894906fe2512058d3ad016202cc0c1802500de049a12ac3a107522862127c001275a4d9c1824243947a488c55242259646164c59c420f892e247a104cac9070227ea0ffc7370c7a1b9c5ae41ed8a9e21d42108ad483c70acc5d68fc483b7113422d8fbc83b3455c0798370839b043c37786ed14c906ee54e8b6a835b0e14087406980d2068e00a85ec833f15543738c5910fa043c1c28ac680d301a406481858b4617b20a1c6fd028505962c389970a9e10842cf8ad681a71bdc735910f0c6e1de4069406982ca15f40348b350bda168c3a88b3880d317b42cf85ed0afa159c2d18587008201a4088c1110ea20e84564411196462c045b98acd132e01441ce884d13fe284c43386a5057608ec15093e916d501a603486970ea2182c58f406996462c045b98acd095a265c37f8051109a21444ff90f32162319448b8e6b16be1ba4318943f262606f42d08aa88083061402086970ea200f458f8a73095a1c144cb860b109a214403483a707521f3443387a723fe27ec1c3809b15822d9c0be86a90d5e220c1f1861f020a4b2412b8233000501065918b0116e6245c25689970dfe1bac426884b10a21f343d381111ed601047fc41118e4e27fc265809b158205f435792c904ae194c08840419646265c42586eb0dfe12b43938aa9033e420c08d852905920a4c02083f9095e47745f483c527060f9a0cfcb23155212b4859899682cb05940cf41a18eae1d3459b419f8bda15f43ab874d0b462cda0b2c74d0bda167c2f6857d02ca168c2c38567033e1d5c0b78aff16422b2c1c2805102d227f41c9822e833f1d5c57f8b21095a22c40c28a74830f078c86441658bda15f42d18164830b46341c780e10ad50596948858702ca057c3ab8aff16422b2c1c2805102d227f41c9841482df1d5c55391cb159505962c381651ed6191426581698eae245c5e48afe82cb133c000875715fe2c8425688b114ea1c542d9416394fa058c210860b0a9e2a2c42e8aac82c72b5454283a70c15053e2ca943682871a54a08413192a628d2097ca3f073a2b2a083c739128d040633391f08093470c1c88c27009103ee75880fb110a2f7c5e640fb8d523ac44e38bdf179503be5268b9f162238da074cacb23722a9a064c0c901c715544d8874b135d03261cf89188177038c6c440a99b6e05c467940a583122e7a04bc097014a06240c88d72814b2adc74c4097812e3a440c38d7a812f2adc78a4093840e20ba034c87d0752284a033c1651a95015629d853480a30e0429f401381b2004a003c6d5000d012e168943480930e444d640438daa03ea01cc393039900de3de902a8043065c5e8401f875e27ba009c05110d1003601783d4800f13142614005874225b2001c037035900060018013000e16c4002800700060084006801300020f2433586df174a26442ae83e51356169c527803d020d001e04980070006001400086d30cc619ac36f85f7002617642f18ac30aba1d241588107007a10ec65f874b1511001e00980030da6198c2ec806680070014001805500a2014c97e8007186240cc47989110af22312003c0550bee010c00388c11196189c462400780aa014497e80010792001400186d90d96256c2788039008617dc05d801f08da03bc21c804f000e012c029816f034200fc230401f80c6014c028801f00020124056857708822e045c6861b1189010e02a804f000e4bf40298051000a00041e48bf7196e04c4021843908da03bc28d404380aa000c36c80050d96256c27880390096161c97e8063003e00040568b970192110445b4039a5fa014c1fa804f000e01440218005000200e45f98c5d196633240988209077e186c1f4876880ab001400083c900d211b40528ac3186a025c97380550682268202ac0a5158630d44d08001079202945618c35012e0014034846d06ee0cec0098ba50006261454b92e7214a02a402a85f70ada2cb2054c0a5158630d40018a9e814b029400180550b8e2a7a052c00500020f24034846d012e4b9c5618c1a812f00140064069800a000c02a8097001a00041e4866b0dbe1b642fb80a501522df42208069116a15b40a78177184a00fc184855d06762b6a054c0050006015404b800d014a171c05440c982de05b45c3803f172902a60018005000219ac36f86d90bee01a44cc84410ae2053c0b78b87061200fc17e855d1649029600292e7214a264204bc013000a00340018097130a01547f68990812f01540018097158630d204bc00500022b0c3da8cbf087617144c14055800a00041e4800d00aa11b49738c1280ab004c00180550152029404b40a9882e499204bc00500aa004c5618cc90006025c054807117b502a6002800d0bee196c2fd85f903b6076408983090f6502960028b791825025e00280010792205413f40558026001465d8ac30006000404b82f52612015421e8b93275a0b5202ac00500aa) (ReplayFast.packedGroup 6 0x102028c05110fa02640b44127a8ae122206dc0410bba174413485430afa160c26984c70a82049c0af90691ed602c4a2b84890192057c7b5864510fa132c93884d1011209fc03880db0696075c30b887d019207140b48c59039a2cca093c097014a049c012827f01b60eec4ac816e84ff2c6449b80be84d301042b3857d161a21f4295826903421d5c5908529154d09a6134906a849f0d7410d934882d3093c0b44269963a14a4599424f8b2a165c581424392120c1a0e2c4d5038903be3678336814b293405280ee84731de495c902a846f10bca38803081f71c0419240998b262f92024cb0104d22bea020c0210ba644bc04c8049008215f43604099809201042be8b3880534e4c01440558f6e4192028c87d179d012643e80410afa2f3a020c0c90b0601540208547009200842e9856702be128c2528051096a02bc07d87131632422428f812108f223ec2b18af10b2a026405d8237007a2b241b18a7281f72aac383859514fa108440e4051894a128c0288b190b2a03ec2aa80bb9dce1c7475e40518a8e165407d80bb00a21552000c00105fd08de0008b54844b00049de420f8002104a0ffc00127c507b60008a94837300044ba41ad800220fa0d1c00107f5067e00083ea82df0004196405b8002016a0b1c0010b6505860009398829f000423f41438002473208ac00125190446000830a8117000404540d380021b9202ac0490a8e01040af8acd160200842e984930ace128c2528b7116e6015425a8b6b0d2a15444ff80d30e262c64844851f02420f8423c88fb0f26050c2b183bd10c629041bc8fe30fc1034e2b38acd16e22dac34a855113fe2dcc31686fd0be613c433d8421128224f45548399283629040698a7711a63194375819d10064c4c11b8239104e219c25984b10ec6110c0a188190975034e1c980d32806137c629405596e62dc45668b010842151c112854f00a221440888a7721623192020c049004201042b384a3094a045402a80af0b2a053c57c8aa1084224ba0a7c595028e229c837854f084200f208ac4a50946174c24985670b2a07b4425876d0fd222b408a814f1ed62c641dd816124123e820b0cafd163e24a44fd414f8d76051c5508a6f163615541d38886828f1a5c3a8900b154904562e9838f029e0452020c0490042174c2b3804108aa3fe43bf404189262c0425184a516e62dc433d84210e4e010425a8055022a2aa45b58a770d2a18b41a282c9028e0584379910f0792110c4128823105221943b7887b2762441411586b103c22904155934882c32dcc5b88b6b0c5a2d7c31b860717360e444ff41478ef2148423c88b3203e060a020cb0116e219ec21085470152153c426882708860f2402040498b060122039c385214d014677387190e3a3bbc75e835b07e1012602480210ba6159c43e84a50946151c0af8051096a01cc389851f08f2025a04cc9a917f501ce04c807311a6058c44a8fff0eae03a204ccac70aaa2bec83583850dce1a1485340738eae19e45658aff154e2da41c28421238a0b4434a92752162154451f88a113fa500c0ff40518a8e057c0398b1900a2058c44a8847132e2eca028c0991dce3af40cf871d15962c8457f838500a23b341c989fc80e701cc04cc593176501ce2a3816f033d012643e8021094612940b0804900ab0b7c58c871307760cdc19c812115ed01262b3802102c212d408a85d309262d940b1889d10ce209c278804915f6155453886850842451c222838b068a0b241e4809501360bdc4fc8103072221e402a81470711012633c8757122e2bfc49a893916d20e2c2108bc9088a01cc04c8049072228fc96784bd03d244147aa8ef30c5e16e208ac001094a128c2d98115030b0d641ad88fa822b0e3c13983bd253a045450a41618042151c2e984930ace05843438f6b030a227444a8827108e27644cb887d13c22b5c04d93c6830b21f40b1416190fa124c0b08bb282cb22741e4940482c3265c3b6889f02c605845b2416397a62beca458a7082c30e3c8e181610236265c42887af0b2612b457d855514761a147ea86e70746043c0b5819282c3046c4cb88510f5e164c25686790eae2bfc51f84211faa0e8ca3c8095032602d40b5820e829f133c3ce8455123d00862c18020826f0e8c1a287de8247048c3cd40af8d2e1a6c5b14021830a03242f685a3004101a61c2838d13a501261c88f6b00920dca017c09b0ffd00a6014802f086a1e02010c069026e17b4010857d09be167c2c3815f0ace053c05781a3176203ee34b81ed0eda22b43a88b1f022221c2057c3c90ace2dc45668b0116722c8c5b980fb0cf6059437f84ad037202bc2d088d3177229da0a7c5870ace053c0d187510d2e058c59a414f95522b3459c8b2316e61c04168839902ca12b4294871724f902ee05d8a7d029e1a5c5988ac5163627940b0414f82c62c14557800514a502ee5548acd12062ce44698b2307322b62010c0210bd902a60a782248043008400a84dd09be15f41e485670e5e3fe412789db015e25741d387510752090a010c59f002a15f41e4856700423dac4ed80af13b61d4401e8b1f166a27ec0548996815f2c0459c89ff02ca02a6210827e8043137c2be90830042000426f90830afa137426681ad0e2a1f5a010c3790772519c05788c9004202ec0c580a884ff026c82641ad8772519c0578bc31192))))) (q (q (q (ReplayFast.packedGroup 6 0x4476f414381ce30540d68400825b1ab473e831f1f3104761d88eba81db03640a5856b022e0094173920f017d039e0738dd91a1205c4765803508ea03641d783ad1d66303476b811d01da3bb420d826281db11d406c8d091bb200d407381711d960ebc75983ad181a3b5c08e807901da38f409c80cd0d561c6c3b082870512004c753411d82720844066804f023a3a841ef82510fe21fdc3e087dd079e0ae475386ab0285047610b82231d4e3bb414486ab0e361d82076ced7008e03b40c786a681db376423a8d0902e23b2c1d68c0d02720ebc75980cd01da00d4019847d0bb23b8419d8ee481db039c188847481cf376468481711d9600d423a812d028a054471e8c0d008e03b41e0811d0f3e0f1c1d780e71d650f1e23a81531dca100c1fc8ee108f23b7a1e0c47502a63b940a28e3d09ea13dc77584831dbd050e10e8eec806b00d46c080c3028500d6081809502e23b2c23a80d9075a00d46068ed703520c740a28e3c806b040c04a831908ea00d4772835b02e23b2c1d783ad1d66303476b80cd0e3a0c741d383c11c7a487c1478938806b16bc081809502e23b2c23a80350bc6176477086a7075e0eb40678eb3181a3b5c35781390422063c71e921f0a1a3ad476f41438632040c04a84751b02050c1e38ee50bb21a9c0c88ed6878f040c04a831902863604022847506b60f0609d85af020602540b88ecb08ea00d41d783ad034e06947598c0d1dae084438e853706364f347768ea716ee3b720a1cd8108ea46bc8428ed7146e064490f87bf1dd6050c2848ee10b923b921adc4f10632046c90f8e3c8677084419d871d16290d0e2ed8eea866317842fe42f784de18241a142c78662405213ec27d00ee0b1a13ec3dd0d1644d437992cb04fa0b6e20c84a1009d09f61ee868b27d639bc8459135084e0b1c207827c858f0f7437982f684fb122c3508b2e83df1a2c37983dd259644d428a909a833f087c03d40a3896a028a0bac22706b505ae7108dc1031a358a0b3cfb11cd206346d341639db235ec0c68e36828700dc21a801d007e476c117890c81cf084442040ab9d9634240b88dd8806f10d4395870f03de0a1c25a93f304fa44a400e803f033e058c0a182db05ba02ac760894d01ce37540ba817102ce3b5c6828e9126a6072401b40e79d8206b40738e91137205ac9a98d0481cf039c4d58b8a84fb1c3c25a815f02c60074894413d835a016c2914037896a1bdc8d7908504fa161401b853d081a13442fe83c7027a10b201bc6f709d631241e9803684fb0f0462b84e883df11042d38587087607bc387872b086a007425a8143033e058c1638b27151e09f455844418e8207bc512443ba26228a20f7c70f03de28a42d59136886b266c142899e8867470c1c788f9045e10be3b380fc80c72afc031855285db36f41768db8884b15f42cc903f2506056a20ac5e10081104e4498a5c880b164c95e43ffa0720cda1fecd55140238a215bc56710ea0ca415b43fba52246b40958129093213a4273802d00ee466217dca1b05f628621fad32321110fc676b909f1d210fb67d18f67063e3a0a1f5ca5f03990fa636786c906710d4e10b88da83a70d4c0e9883081fb0d449d383350e264a42069c7e90f55024638893a6809b1cb4941855f1ffa12dc0698091009a03f217ec04d05f90c26026830885eb013417a4099809a0262134c04d04d108de026823687cf013449b4185809a0612014c04d00510156026805481b7013406d4041809a01021f2c04d13490f8e026845087ab013458c4037809a00da1e3c04d078d0f2e02688fa878b013457543c1809a4f4a1dcc04d09f10e7e02683f0872f01342924395809a180a1c4c04d0f950e0e02687c6800f0134003437f809a1f0a1bbc04d270d0db602684e2835701340d5436b809a183a1b1c04d0f610d6e0269098864b01343ca42e5809a1e4a03dc04d0f210196026878c80c701343c54053809a1e0a018c04d0061013e03d804d85ca019403183250352014c026804f137210c48834325961a0b96499892b10fa24cc49140a3a4be4654273851f0de6028a0adc5e50bd2512c19240fd81fa0b940ad4303958a29bc1bd89f685ef1a2c30942438726478c735912b06b23f7206bc4ad05a20e64181873301ad07364b481cd003a44bc35a8294839b2c348244107820e090a0b0c161048d04c60e683a9073a0bdc09841839d323b340b3816b1bb6342c0d6811503050d362b885508693194495e434181ee463a19dc40302821dca196c27b17422e8c4c9432b88320872192c4b516f5049e9c98126862b06a42bf815d02be03f48c2430b84521dda090c1210e26311a184c1a7034a01ea183c70b060d008601085ee860f1a740f4939e860b1a4c41940b3938202ca181c70d15b90bfe2c983ec85fb01042f442fb8eae285a13fc21904fd0bde3168625157102662ea809885eb1bdc3e2838f21010ade56a82b715a10b562608711240a4e9c16b8351252217d215bc75715a508e61c287fd0462216c1b3876d28f503e609580f904710ab60f493b10fa64f02007c59d0aa6003c2be897d18010a4e2568593134d0a0e37184cf205508261458f52824b0d44092406980d2082213fce6d108907360e688d7146218c451941d7838a284a0e6ca2f141e28b20e2c87d0e4105be1c28c62816702cc4aa40db84d2036c92a80998ba2) (ReplayFast.packedGroup 6 0x10a099c4eb221e010a03dc12f0002007c1d8821f00f60c242a0876701de0cdc3718bfd207904c604980c8825f000400f81a507624c8c08b805d21ae0cd2092c9eb11fd024e00f81a507621cac14787110126086402e80ef0371027604e896681271c4404940ef8d9203ba055c0ab03ad044e00f81a5075e0ec49d782df06e2228c9ff83ff00b903d681c92dc81c3095409740cf84d63b2a055c907073a0ea40978757159902a64b388d3013b21f43a881cd06fa2b22049c28f18d62f82046c0530132178492a807da8a2011a03dc001003e06941d780e507621c4c3888767066a40e47eb907f005626243c2826d008e026406480538156206c461826a808f03240238ec11db2259c469887d0b2e2f8a023c2651d9a06446bc403982ce05ac0b88d4b19a6063467b403380a202a2016c7792532463a000c02d000204c2016c3b1075e00b401c801f085e0302000c3b1075e00b401c811300a615f4070856b0bc201ec3bc801f04fe0ba407280010dae4a743278309058a0fcc1368b0d020e3b4c6828e371d4a3b5475c8033019e011c18f809280030ec41d7802d0072044c029857d01c215ac14185e101321de400f81a50b5e03943a28061020e093417282c102c60fcc9a980bf011a3b4c03e8c0900020aa424387771db634144a786a91055014e03d83b1075e00b401c801f04fe044c37b916f13161394070830f0c9e1b6c184890f047a09bc136826100a609040a781a30bc9021e0838ec080f70ec41d7802d00721de408981a501ca150401d807b0bb20b940cf864f253a0b643a2815500c3021c09640398dee40ac371810b0bbe13aa016c3af05d2007c0d285af01ca0ec40ba802d05ca46041f98541007206fc815830d0dae0b74843826d231e02642be874502be0324620812d020e1e2476a871b042a210a01cc0e5034a05d401682e50a82104420483d723020b0400f84df007201840984039807207e407e40618bca0ec400f83af04fe1de407a809d00c103d62d780f520d61d443ab902f155103d65a780f50d520ccc5d640f587da0acc38e8f510642399a04ec555013a2d3c35484370e6a2b245b3883714790276552838514f5018653081db154a2a6c541857b100d00b607281a502ea0ebc174801f0b5e0ec404e84df09b204941848af70402193c07e86dd0dae0b643bc8131005a29840ed8a1114f60e747d68f8b1f66101c421402d876200b403480eb03da1d142ce815f00c203d2098cb0d0191049600f890e80af015c444885881eb28dc5c481fd056102761d783b1061a2a340ef83db0611007e58680c9034a0c942a083af013a4a841f982bb057a16bc07283b1003e02642f085830afa48840af8087024a03d40af89f915f6026c681412582be340c7648ec71d6e0504354871d0a723b3c41e81750eee203c7618ec5087a135a07acec10e763b3200fc3af013a4a8415d801f010f01a4075802c803f06941928541075e027495086f705d20fcc2d780e50762007c7c88fb91d961c74421815f042a45bc0ba8fbe803f0ebc0d283250a82027415d83b1010e18dc0ed80f5094e0f5c00f40f5a0060ac2043c5410dee0f6c043918d22de262c27280e105620c3c36d84b903b6074417b80310d4a0582043c4a70d160f642328467010e4f52075c7510eae2bd204ec3af024a03aca259323013a0264096409d834a03ac08b80f501ca02740ba83b909ca1bcc31b40eb824a039415e81a5013a06ac0ba83b9075e0ec427381a50eee02640758ecd1d6e3b1c7648ec31d8a30cc1df8504825b3b34760818f1c6903ae0a491550d9e03aa092c2bb075e049204ec2bb075e0274092c0b32352047606480eda356132c3a8874d039a0e1c4fd409d834a0c942a0809c81cf155400d81cc813b0ebc15d81a5064a0ec40ed8555039a039c251801ba8960274967801a81cf0ec41d781db0aaa06941928ecf0d52128c763409da896288400dc78505e61aa400d4061834a27042c1913500c20c941eb8541094e007e233898b003d01864e091350b06127c0168379034e18dc75893ff058a193c36e86d700c207b49a9801102ee34140988d0c80c300b4034806105f62af4316842880c30e141c0874f085226f2016c02d070a0e044fb402d93a20e3456240278b060f748a1868b25960dfa00bd1b3002d00460088c150229004604e8eb301ce050c0138ea71dae0a2460a81ad1c7a0c8407682051a12033406c814b0c522c340088ee1005a045c07e805b8d5e25e2016cc15035a38f401681351dca17640c78eea805b03cc01680470066305408e806108060fdc7768ee51dbe40b402d40118bc611e40088ee4823b03342d780470066456404d910b031e0d0c770409d81ce050c0138ea701b2052c3148c15035a38f40238d0900660ebc1d8811d1d96236409683350266081c04e8025017e0c9415d83f30946272c9b880cf1dc1027610383af1d9616bc0a5811705d20d1c3f987b915763a8410f830907e61504772871d1085009e06c814b182a06b404e83af053602fc013802513c6049408b409d81b218a460a81ad1c7a342404e8ee50bb23bac0c78ed6813b00cc60a81ad1c7a03640a586291d6603341088ee10b5e011c09a8403042e08745bb840f1dba3b7c21e83bf0139085e7708eb31dda125410990ec842316bc02385db0bc60cac7758ee51dda04d427a8c168023)) (q (ReplayFast.packedGroup 6 0x1764084810b0dee13b402686db02421d140af81530dee08942f185d90002069c027889706b23ac4189816906a6048e4bc8ed88243139c2a08153034e013c1ac8272823b04fc8654119804a00ac389812282271c4c82e411181b617aa086c49f138903fe5eb89ae81eb072c21a40ef895a237a073c2c70222455a072c71f177d03362ed801c818f3acc3578ee08187030c06387a2818736640668cd0813f3d847c2828b1b65024e2658956808f01e402340878ae608e203ec37b231501a625a812080bf177420a401380260ed202ecba304e900b6393853080270edc000c00101ca29b40008013005a03441d8805d17c1004e07280010c52000400986d720362cba009c3af002600048f69155235e228a02bc3410125004e0009085209e039400081a9028a03fc00982bb00be0c641d783b103c601f481580870dae01a4807805712f501f618c83af07620734059812501de2982009c0e700be0c641d8801320263d2c0f4807d03962d8c3ae8b6680fb00045a28285168100b60008b2e802700041d783b100260c64072901314da2982009c0e700be004c18c8001075e0ec403e809f04fe00b4186810d1caa07a455e409f85de291c525875b149101f600080e514da0c6480980e7013e004c177805f00fa0c7c07a81cc80fb0bbc72a80c300fa39fa061c20705de04e41dc8e7b0e3a0d3c3f987b91c6e4b0c6b780c31ca248e455d824d162633da061c227114609341368cf702e2030c4c3409f85a2017c009831900020ebc1d8827f005a0c340868e55040e027c73f83b91cf609c40898e78813f0bbc09c81970e360d3c3fb90531c6e201496187ad1ade046473d8153033e07941f9809f19ed046614a85b7032504361778139063e03d408c8f63042a0d3c3f9878f021904661dc8f5d04e22d3c089c53303aa430207ac71b0e3a3d8c1dc8f5c81cf000403d405f8002017c1d1807b956644ca02fc05f06320ebc1d8807b0732039c72f8341243e0dcc07a40e78232062c530829b1b45021e1d78319076200b40438a6080f70c6400083af076201ec81585bd0dae403c073407b87320aec00083af165e46a419e81cb0a960c0a02fc01300020ebc1d8807b00be0bbc089827323520e9c209411387620ebc03d801300be0bbc0008113201e1b5c81581cd0732291c3ae8a4882270c6400080e7921a25e41cc80e680bf01ec18c83af00be0d0490f8373073203d202fc3af00f60aec0098139063a0c641d88a6100be0a6c0438d6d01de393c1068e35162633d404f87f70a221c6c38e8e77077239c203dc31d00260c641d783b102260bbc03d8ae91cda2982089c0010762044c13983a3140e280c3ad8a0482270e641d182fa81eb0004898890d12f2039e3ae87551595004e009807b80020394536401381ce0c641d88013010e03bc1d7807b01ea36f41768dc5039a0ee438d8dc881eb0c641d88013023a03d2073c3190762004c04380ef01ea0ebc03d852b01ce044c904868d039a047417640e781ce00042e48434823b0c740c58dd1186e3582089ce09063a370a07ac3af0762381c04380ef024a073438d871d1c460ee470e40ef9cda0aec96a40e787620ebc03d80130632021c00083af01ce4b3c0fb91a9165d039e4e082bb2025021e10c83b1036d01ee7028e11063a36fa009cc39002637dc18f8dc080270c7418d8dba80032c341d780010026512c0d2811701e60dc403d40478de60f6c96d8616803f006c3548a8907d61b1c1c585db0259006e767842912bd004e586801b0612039c20883b1010e011c2a083af0026000400f80c9020e02a40ed8fab160e3eca073c04700360c242a084e70afa057c04c84630e8a0ebc000807b803e01ea043c04700360c242a083af0002007c0d280e502ea139c04c857d02be118c3a2807b81de0322023c01b003e0ebc072899d061215040d28047230a1b3c371908709d602642f08a630911011e00f88a300370ebc0098001003e06941d882c1043e0864113807b008e006c371836306dd01eea259323022e03cc1b880b314c241ac043828f011e076c5088a7b073a3b0200dc3b1044e086410f82c1075e004c000801f01ca011c967899d00f6039c01d85e30bb214ec031921f023a29840eb906b025a0a4407a801b14a9039e1d783b1003e000400982c1043e0864113804700f6039c84383710682032407681db14c2075c0e68aa707520492073c3b1075e007c00080130582087c10c8227008e02642f080e70192132c8d580f583ae1d441d481250399039e0ed80e7025a024e1b882e7231d01ee44c91a703d5011e0598047051e487c530906b011e076c0e68a1114f60e740924047820e03d2009c001003e0ebc1d88113012604bc098807b008e004c1608227138202ac07ac1251f163ecc03ec71b0399011e36686db0dc61b5425a81b90671004e1848541025e007c0d283b10026011c04c864924be31ac1f4404782620ebc04981130002007c0d283b101de057c51089810afa03d41f4804c8027011c1848541025e0ebc04981130002007c1d8813309d6139c1f480990bc215f40af801300f904ce184854102620ebc04981130002007c1eb842502be03be05580a91d81011e1848541025e069407283b1066a03bc0998a63026a192404c80470e26147a023c1130afa057c04c83af0126000400f80e51fae26240234135896a) (ReplayFast.packedGroup 6 0x504a00fc01f013d014e3bc80a307f5013e948822f01f101364fe874d13f501262a08020808f0b2c5e0823106f64ab2022c0170226288c1e8403b80760a344ea403b9b4a359c1788d90807301e40388897009e0e5c169402b845a0c1a00fcba91b2e0a246cf401b82a2003a00cc2e1280d005e38992290671003e1d6801700322c4ca06800f06ee079406f8083062a006c1eb868f28ee51bc5a1815f00ca0dba00dc01700320794a06800f06fd006600d800f002e0eb41ae8019019a00740d3801f1e4a1474840401f803a166c0af40198032003c00d801f0796122200fc00f00560d7200dc01f0036069ca14802ba4aa2cba00fc01b034e007200dc00f0032005ca2583ad000206a402783d114c61ddc1f9840b00364ddc024401b8b5e512c1d6801b019646ac0988966803721b41d680c31816006c00f81911b5e36a408f8d98803f21b41d68da7202e3eac7d98fa91f5a3844022821312c9006e06183fd1efe3ec470c8fc11b5a084c09d8c288033005c1d692c301b204fc0d48f2502be15f409c40178032037c0e4800f002e0f941e2830b0036045404093ad084e013404c88128037006406f8017078a003c1f28377075a0724000801b003e00ec0e392210b064d8a00fc00100560a7c00d801901be005c18583e5075a0a6400f80b3038e1174245401f875a007a015c01b0032037c00b83c5001e0eb414c8001036a0d7405080a9075a037c14c81c924fe00ac8ab8ec1004a02ac44893d48037006406f8017078a003c1d68299039200040d8801b25aa0c5c0d7937524fe09e443781fb054a199407380a9005704b404c80488037006406f83ad0532000414f801b0152007e0eb80ab1b4e082480b401b8032072414780df002e0f14007836d06ba18dc92a80430c1a026427240178032003c1bb80df075a0a640e480010036005c04680530362007c0158317035e011a015c29f0b6a0a8200fc0df075a0a640468038802f0eb400c81c9001e006c06f8299000202346058059003e000400c800f075a072400d802b01be0a64046843906ee0fcc2d782871d8e3a74756820b002e203202cc0df075a0a640e480538e56045452183ad1816018492a8ead1d9e047c2ec8ec88057006406f81c9075a003c00d83770532000491093ad015a071c04282a5005600ee902841c8073302c00f402b9d62279400fc9071d81006e1bb80df06620dfc20880ad004a045c0244019801e00ac1ae400f875a0d54007801900b20cc400d887301660424029401b86aa003c038822100b2033400c83ad00020a6405981c70e8e02a200cc00f06aa01641d6800f235e01c406680190532016c9a98ec106aa0ccc114821b075a02ac14787470e8a04a432c801f0d924da200cc3ad001e0d54114821b00e2000401d91570212009400c805b00c202fc355801a801f0d5411491af044201c403c83ad00020d04a25805d019e302c4c680cd01aa04fc96180ed02be003c083803881ab2c4ca06845d038e44ec10740cf875a0d5402e87750682086c8d7822100e2000483580cf01aa2c4ca0693a5022a020c18a845d038e083c11f823b04ce02ac0eb82091b4d035600083ad04360d541a0805d20d6033c1108f23289608a40388079027e21cc5a992c301aa094409289ba81ab4b0ca25834126ee033460580d481db226409281d681ab41ac5a98f23019e09444dd8a1d02e63df2067cf731cb60c847a1405da89608a48d7822100e20eb4000805d10e602cc8d580ed11324ddc066843e80bb0004589940d274a020c18a845d038e083c11f8267015101661148071075a000402c829900b60174046ceb112cd0176758806080b30d741149429075a000443980590286455c084801900b60174030c3331d8101765a886ab1f6d016605991ab00ae2364234403b8002050a015c05d075a00ec901871124aa007404c80cf22ae4c8c079802b02fd00ee1d6805d00b241fc1aa8b2f034e0c24030803b20520232030c355075a0174597830900b241fc00091572646150400c8ec1171202ac08f813325be20241538ece80bb0eb483f800100ba2e8490280a880bb0eb483f80b280b303640d4805900ba0eb483f80a880bb0eb41aa80d9009e41fc0008061174204cc02e80ab191101861d680d90352000401d9157264605042a080190cbe018423e806d0132120c2cf8ec700221abc71a8ec91d8a13dc097403b875a06a400080cf1d5a3b040a18331007617541e2830b1d8e3b2476680d50d5e1cec4fc8d031d863b1404d880a82830eb499180610132166c0a04143819e3ab401d8ec9023e3b3a02dc3ad000208848d7821b06aa0a7c2ad943b0166179c737805b0ac205060089247007a340c04d86f080b70004198805a827f000409f8245049d04fe09a91a08273057c044939d1fd504d6801815e80b73ab4760805b1d8d04ce11d82810cba0cb2098c23f20e6042c06f823f274a004c7b58151044246041ae412f931e2c0c2b98b1a8197032c0b88a08824307343a88916821708fc95b827b002606cc1b74109a03e0762026c66f0cca0f2c243404989ce176408487452006139c08581090a76013409085d902be178c0248b4306dd0126a068033074a00f601e8048824b00e4009877d17fd04862f185d902421cbc1ba86610cd22d0c11f874903fe03b406741218bb2440401980a91d99013627385410a76))) (q (q (ReplayFast.packedGroup 6 0x126565815f010e05bc1c9804c805b00645b9867913ce12a417e802d111e0bf429580c916e60124041cb2116e62cdc01984ad0ae61534294876d154e227c322916b0399012606d811105fa2afc2a9913b08e64e2c01e857b117100b600c84a905fa14ac0648b7315960e140168b2100922a9c0748801106a142c040d0030341012600c84a905fa2dcc064802d0222105c5908acb070a01241a8808107ce28fc0708699046a1f6440188050eda020c2b9857b034244ec01e40838cf21c8c254886b132e214c0d0841f157d0206254854305f9012600c84a916e6032417e802d02222c8456581cd0a8619e40248895291645ac01e857322760682024c2cb003212a417e8417070a211c7ff87d900fa0d9c0e2804d0caa0c941f3840507aa068406e8101157d00b600c89e7111d006604180810ea21d5c00c9003167100663a88757010600b456680192302012202cc05905f9006600c875101061d5c0168acd0092470c0eb83a313fe0ab45b54059800204c2024c7510eae020c00c8a77010a0124040853b00b202143a88083019200643ab8a77068a00b456685470102006c009801b00021d443ab839113fe008c7b68eb903c61abca258b13180e3e545a3805f188502163a88083019200643ab8a77068a0b240168acd0a8e0c640408023010a000400d8013072227fc45d8b5f178e00f40e08571013634e4694805f0a2d02163ab8751010629dc00c82c9068a03241d18a41005a2b348ff89ff11762d7c049854700460c640408bc7007a07042b8809b010a0bf4295853b0a522c8a042c0990b3e35046848d1b1a720fec9cd818101c901262a380331646011e16486eb0e4e1c0408d84ad01f61f9c837834910fd00b62a380190ea21d5c041808106be0e64023853b005a29dc1a2804900b3167c17e4049810603240af801b1d7100b63a8801901060d7c0408757008e14ec01683990a8e03240af8b6b0be618b434a80490b0e0bf400086a500b2500c31b8ee91d621c740c28ebe80b3161c2a3835f02be27fc4eb834d06ca2c042a4858300224e42024c75101061d5c5b586950a8e0d7c00c815f0192011c0168081009227fc1a6864d160101263a880830eae2dac31680c90dee12d4040853b28060e4c15d86371dd23ac4777871d00be176c75f916909d22e9c0a683590c81011e1cc82d10e4e151c3808033164612b402c86930e2e20cc285402d80320c64041835f0eae0f34a0d81ba8033020c3ab875116d6020c3ab875115520064566802d010a2ce2016c75101061d5c2198a770dd63dac4ff862d0102151c01680c90126008c024853b10422d7c31b81dd008e2f040e1805f10be3a8c79e8f3f0fca4d4438e82f902e6348a024c7510eae020c59184ad0a8e00cc3938a770dd627fc31680810192024c0118049008e09f401e8329158215c404d884d1096214435787cd23fa1e9c1758256808f1d443ab808313fe29dc5af863703ba070c5228f28805b1d443ab80830a8e3dac4ff843314ee1a5431685f3010200040238033164612b40648093009200842a08543064a075c33b802d16be09f458040498926127c560803c808f000415587510eae020c7b589ff086629dc040867d0a7620840108b5f09262f0443b86b080331a5404187570ea22aa40408049010a2ce4046801905760afc15e89ff01920d34580853b096a160c8a2839516be011c53b4019803202343a880830eae2ce4316808107760d541ab835f0192057c29d804100420dfc01e85711dda0d2c1cf4019811a1c4c3a880830eae2ce4024835f01020004064815f013e27fc3af801b003214ec25a80a10232147ca1c83ef017a00c2050c0990bb6031c75885710c6e4514580409f86be020c3a8815f019202040d281a7000202343ab8b3900921a541a68b01011f1c4c352859f093e1a048a08eb1017a0fbc515830b07060cda046c75101061d5c59c804906be1a540408033164612b435280c902be0234000808f13fe0d34580849f1d62422c31b408f8e521bf42f9823b0ebe0a8453b81e10dd60b2c3bd93b0811b1d4404187570102012406486a50d2a18b404689ff057608ec1dd82a106aa0d5c19783cb0d22467c010408d964612b4126834d1602127c010852b09f60f848a08327013239bc47a847480930124042d003010101263a8835f010602ac0eb86fd01021d5c59c808d1646021409082d702be012400081a5011e027c12181d30c6e0f2c758409f8eae1d444ff80eb1e3d023e000839313fe0abc757404986be1d440418757167202ac0eb808d0dfa2c8c042812102be03241a8862d0102012404783bd06f20e4c3f0829313fe20143e482af0eda096c745816d132d023e8278eda8093128c024408d86be020c055862d0102167c04680c902be3b6c76a871d1d720d4400d8914811b14ec04040858dd60b2c17f4083961a02063ab875d0952020401b82d503e2020c55a9181238627a45598b4507460ab2041c4a901021d7401b82d503e21d5c0419139168a506c55940838eba02045eb84a9006e1ca41af8757161e0b540f8811b0dfe023c01f80f90b522cac0af80590e2e38ea040c75d0eae296c2548b450c5a01e45598bd7003a495409b81f080f312a489c801d17ad01962028ffb10e101862c9870d0e46035c398805880bb51cc5b8405b8afa3fb202cc2d1073212b48028405095a) (ReplayFast.packedGroup 6 0x3b3460c80a90306177c05d83510245011604c912e806b006c0644025808a0294012803524aa0a7407c40459d9a3b040c48e8e804b256404b8115014a011401a92550b1e267401280b2808b0dcc05982bb065900d64ac8097022a02940d687f901910096350829d0c72013c09592b9058600944bb83b2805f161429d8040805b4e6c80f80f1017100ae1a8801a80531dd460a40278006480200cd27102ba03dc3cd4007a16a20ea001c007050a2c340014007800600640038ac9161a009c51e91c300f1009e00c8003000e2b2489785a9166a1c9c350884f13f619f49028aa516ce0e8c157822d0fa200ac2108623151244d457e40078032000c0038a3d2272009c2d48b34804f00640018007147a480c5529131163e009c168900f0df244e42c38b67125a24c40174007803200a458f8b67006a00b400182d5004e2a941688006806b006434a8b66805b000c00c802d23ce2a92016c019039a000c01382cb125a24c40168a3d227244c48078587163e1be45b3802f166a167400e89b2805f046c07784ad0d26079c3d48833032a064c2858501018a173408e402d803207340018027059600a458f8b67000f18ac41b81e9000e1faa014c29d0005009e1cc839d154a480c51e401187421642001c4a920060064008874d004e2c7c016804d019200a4254869700062cd42ca802f15921a1c0e683870046127c5b3858303de1d3c5ad863703ba070c46a8f3b10ae217c35788470f9e2cec88a402fa0021c0c5b3402d803212a400180110e9a00a40648f6b005e00b459a402f893e44342bf85610b3604e409385e4805b00643a68b670e063dac56486971f4e0de4041809c8053004400c86970e9a2a940138b1f0fb622a441a800309523ddc0cb8aa522ea127c59a80210a56142a013c0030c9a12a2003c6ab20b5000e00c80110e9a000c564803d0d2e12a40648007009a0d344b18b3500b62c7a003c01900221d340018ac90952009c00383a10726073463290b1115e00b2001c01900221d342548003000f16548018b348007006401380c9007a0e44026809b071e0de433d80110e9a279c2548003163e0f0c59a82b108420ca44268851104e1e9c222817b0926065c4e2888f0081000e00c8027019200f41c8804d01360e3c0e680110e9a1a5c254800310e222ac45387cd20de509c1948a3d166a1a942cd848d1a95000e00887050032009c064803d0722013404d838f039a0de433d874d0d2e12a41d383a9154a28f49118b67255617cc00386af0d52400c59a82b108420ca425688bf109a214411988270f9a219c3d3802f04ae1fec30e817d077e041400140078052001c2cd8feb00be162a014cb35056250aa013c019007a00443a684a90192009c59a859b002200643a68035163e165c382803d0192009c59a86970952012437b8045159200a4800804d096e154c2be815505ba03c437a91b6808b004400c874d004e011459a4049802200643a680c9004e2cd434b81cd000a2b24022c4a9259e018a01ac01900221d3401e80c9004e2cd402d84a8804f00443a680190b2a0ca43b688ad028e009c016c6bf16cd009e1d083a915923c9451e401180322dcc33c89e70952032401681970002012400881cd0d120e2c8b5889f0f4a009c0bd8095006a021459b906901262c8444780450b0600f404d804d0722042a022c59f021a056a01ac027026a12a2013c019009212a4016800116e6009c0d085530afa176c0634027803203240248b730cf200440e6916b113e1e941c58689095200b40cb89e7012605e40bd8b210b3e223c0138acb008a2a9c01a8583007a026c026805187220162022c019004e2b2c00880c900922dcc33c81cd22d60e2c3448093164222743e68f6b244620840268a3f00d62d72013c01913ce2dcc33c80c9095200b40088689039a0e2c0498b21032e01248b5889f0f4a05e444788950b3e05ec04a81031ffe006c0d281a700020d7c03e92d906c203a402681c50456011404782e30d4a091ca1c82a12516028c02f82368023012400c84a9005a065c0648b730cf202040088aa7004e2cdc0288acb070a0e6416891c513462014858876d0f4a22840bd8737006a1adc2c1937d00790146040856a804f00640088aa701020124254802d00b62c842be835a802302040248019095200b40d2800101922dcc2198acb004e0714041839316d201342f9869500a2016c008803d2442026c67f8d090d5e017c68340118afe4b0421580111bf628da028c231003212a401680c916e60e140d281a7000219e459b819d010e00f40478050804f0064254802d01922dcc1c280810dee01240d286790e461a643ec8235073a42c4896886b0cae1bb420f8b5d00da009c59b819d0079020600c8081147e00b400080c916e602140af92710d0e0b641c78621154e04c45b4804d03d20e341578f42810b400c25440818952470c09a4049803212a40648b730ae60202016c01901922dcc33c84a9005a02145908049039a1a241c5808d012715cc825899680930064254802d16e60124046c59b0341020e1a88012809300640428b21019212a401680990b0e2dcc33c89351272279c2a384ad0ae6265c42588350092191416c838f2386020c553804f24ee188451f870d023614047258e5907f206640cd81868093151c00c84a9013203242c3804916e50216254859f0059)) (q (ReplayFast.packedGroup 6 0x2ec4b9834114de1484915838f001d004e0d38001006a0eb47c2802f1f62094c6a540118a760012006c009166200142ca800b853a2dc2004c00d053a00164d78005147200445b8869f1636165c38283a90e7a229c7f1906f115643cc0098b4900122a840058a6f08662b147f8896b0b8200e44fb86b901821eec0de8b5720062cc4032937d1076191c57c85670c0a0f2423b400b802a26bc0028a3900222dc434f8b1b0b2e1c141d4873d114e41bc0098b490016002455082e90d8a2b147b5824925aa00842cd8054804327dc1748b31095a20ec01f8e9f03862d5a00ac9af000a28e40088b710d3e2c6c2cb870507521cf4453906f11561f543e690f31152004c5a48725001607840048aa1123a248400a8ac51ed610cc4fb92d523561554537822d0dd63f7c14b80b720062cc401184ad06524af4211802115f219445ab849f1102070c24d825d059e0b3479a86330eca01fa00ac01316920d7c09a40138b5e2cbc008c00923ce2a82005c0091542002c5b88b0d012200f492a400b9636165c58d87050e72001451c800915422d8c4d7801114de1b1490e83a9158a22ac7b5800b21e61f344fb85550d924fec5ab8b2f00122a840028a39135e004c7b589f7045a010c015833506aa407c00d80310d164aac03380151c3d00c64d791ab13ee186430a81bd00463f848a48af880574a449038981271601d403780410711004e16f8f6b0e5e092483286610cd21854038835509b6022c19a929112ba0004533401180122a841a88b1b0e0a001451c921d0866229c5628fe3007203f40df400b800a28e41d4800915420b7c2778337067e155483f83ad252226bc1f880070b85001658d801300662dc40058ac5000a2d8a006d003165d0016537869b0009002e0088b1b00662dc4009800915423dac911824502ae0564015800b03e607d400680308017155400889af00122a8491181591ed63c94022800b00020eac96983352522481c9c580770082413c6274045848a4d22015c9f70b2e29bc015831721ea4d22015cb570386155454486370ea63d042cd8b4880232c6c0198b710b2e004c537800915422cc40088ac51e4a3dac9118b63015e0de44fb92710aaa2cbc0108b5703861a0c9fd885710be211c42a87cf0d4a4af4446865503c200ac12c4021935e27dc59884ad0e0a165c01f883b0c16212c42888350f4e2f1c57c8ac10136124c0bd8197030223dc010403f935e2cc42b88bc715f1004e0048aa100262dc42609395161a013c01f89ae80272c6c0048aa116c61c242198ac506a2165c1d080af0e7a229c7f18013007326bc1c98ff113ed00ce00492031541002658d831900122dc45868b490b1a00cc00bc017203500ce5868b49158a00e42aa4005800a26ba004c739165e400c59889af006628e41d38b1b0b2e002456291c314de011c2aa4033874e2cc458d87390d3e00cc3b88f770a5629fc2b8819722962be201ec01d135d00e683582d106be2c6c296803900ba2cc4168811b0e1a00f427f83e1008a28e411a8048808b0f8402289f7046201262c480b5086101161cc811b0a260c8c05a81e1032a034c52c403d8b1a0e6408d883310723f8c3d787ef20a6012c1b4819514b228e411589f7016a078415d82a280730e642c684ad060a2732019cb7116361a7c25687f4805f2e6481d400b801644bc597402d819200b458680f4805b2c3407f402b85560ad200fd3ef002f2c34897801f0006072c4d78003003e072c5b1871101a2005c387801d007e470c8e0839b0a4e28e200fc71101a2007c38782950006005c388811b168201ec1d181e9005a295c897802b071e0e6a016c3a316921b9c3918b41068a0b24297912f0b5212b4593401f8dae007c8aa402b9caa112495c8f5d0e3a3d2a00bc70f0dae005c0158b0d23da2772015cb0d0dae00ac8aa8017003f007c89c402b802e1c443878b0d150e0a545848a1f07460ab4585401f807e10d200bc1cb0e1e000c58d400f80721dda003c57d008a009c2c1803d0192000c2aa8567002e2dc42ca832910a21e9c858800f06f22124562839113ee026c0bd8197005e001a007c003002e01145b885550df615f401385950192160c01e83290eda22b490e8a390132007c024802f238606940078012802f0114064857d0b0600f400185550132159c43e86e70d0a005c00f802f0a7600ac835802d006601440398ac6806748844fc838d013634cc38e8d3e805b15f42c1802f034e069429d809900360d6401980570ad60dac290802d14c6118a019c15f158e25e48d8402b8056004a00bc583008a00f434280030aaa1b9c43e80c90afa009c02f80990ace0de408787370066225444f802f0a76211c7ff87a5032e00041d6817b012a026c4fc839102be2b1c8f491c5114a0714551822b0d4a50e4123801702320a849458236800f0de42be85830132159c02080db0a5613545b88b3116361bec15b84ad1096001c41a8ac509fa0e4405889f700ce026c0c08d1c803f01142be80330192160c04c8049003e3dac83f868721024aac125801311a2006c48f401f813215f402280330092160c01e80c9000641ac0268001243e007c0988e752442046c4ef8d42809b41ac2b3804104d214ac59885291635007e2be8045013200cc02492cf0192000c00081a7026246ac16c91c30c42075c4ce801e80930324001855502be) (q (ReplayFast.packedGroup 4 0x1c03484b500520054051400580162bec0088b1d0a76167c0028c1f000e014a002c00b00222c7429d859f000a003c0008555000e1b9c2f291690e6e124c0b24011801e001400080930dce1552002c00b00021a1433f8afb000a2d62007c01f00261fb400081cb003600740168019002200042aa86e7001e01cc558401f8036482a00ec0010396004c00d800b003e2d2a008c01b0002072c008401ba0062c340134019800215e457340158e2640d409e400f801e004e0008027161a3c0a008c0010cfe273c0028b3c801f41ac80180090d7a002c5a5400d800247644d8400b90fa0002002c27d000a002c2df91350446097c2df81cf211644d411183dd0d1624ec16d83e3014e4faa005d1350b7e088c31f908b00160f7489a85bf0d1601dc20c93eb04fa408413b802d003a4214012400b9fd209f2004c1cb000100168a28b2f228a00040e580368003001400591e5000a003c00082f5001e00042aa800916620014562828f16e21bec0418379015e3e9a000c0050a7600145378555001e1c4c0068009135e167c17e811907ea006c00081a7034a3e8405d815f24e2006418082df1ed6301c044833713ee2b3c49f803b06562ddc04d8a3908de2be2007caa1001a00142aa8b0d16e201742cf83a700220bf402881a7034a27dc0098fa11f36) (ReplayFast.packedGroup 2 0x18005002e0014007800123ce41ac0038061161a080a003c005000e00245868b0a800f0a74002c001001e001c002857301c5001e000800700220e14071400786f20004071838d000e002c8bf800c8023002c5634007801627e2002c00b13620004505800b00222c74326800b00222c7429d859f000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33109 : (runProg 6 (evenMask 217) (s33109,get4 s33109 0) p33109).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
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
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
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
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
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
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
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
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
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
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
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
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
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
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h13 h15 h64 h78 h79 h95 h96 h103 h106 h115 h120 h124 h126
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33109 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3593,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z970,Z5194,Z970,Z970⟩,⟨(R u4 Z1834 4),(R Z6246 u13 13),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2581,Z7115,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z202 65),Z3837,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1126,(R Z5449 u115 115),Z1126,Z1126⟩,⟨(R u103 Z2018 103),Z6518,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2759 53),Z7281,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z436,(R Z4674 u115 115),Z436,Z436⟩,⟨Z1325,(R Z5707 u126 126),Z1325,Z1325⟩,⟨Z2215,(R Z6768 u13 13),Z2215,Z2215⟩,⟨(R u57 Z3003 57),Z7434,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4841 u78 78),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1508,Z5978,Z1508,Z1508⟩,⟨(R u106 Z2379 106),(R Z6928 u13 13),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3375,Z7650,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3651,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1010 68),(R Z5281 u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1879 53),Z6302,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2639,(R Z7142 u95 95),Z2639,Z2639⟩⟩,⟨⟨Z251,Z3879,Z251,Z251⟩,⟨(R Z1177 u95 95),(R (R Z5504 u120 120) u126 126),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u103 Z2060 103),(R Z6594 u95 95),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7316 u13 13),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z529,(R (R Z4715 u120 120) u126 126),Z529,Z529⟩,⟨Z1358,(R Z5815 u124 124),Z1358,Z1358⟩,⟨Z2237,Z6803,Z2237,Z2237⟩,⟨Z3076,Z7484,Z3076,Z3076⟩⟩,⟨⟨Z771,(R (R Z4889 u78 78) u115 115),Z771,Z771⟩,⟨(R u15 Z1569 15),Z6042,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2433,Z6980,Z2433,Z2433⟩,⟨Z3428,Z7724,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3729,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1059 117),(R Z5312 u126 126),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1942,Z6370,Z1942,Z1942⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z7186 u13 13),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨Z334,(R Z4028 u78 78),Z334,Z334⟩,⟨(R u96 Z1219 96),(R (R Z5579 u115 115) u126 126),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u121 Z2125 121),Z6674,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2926 57),(R (R Z7353 u13 13) u95 95),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4731 u126 126),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1394,(R (R Z5843 u115 115) u120 120),Z1394,Z1394⟩,⟨(R u106 Z2279 106),Z6844,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z3258 u128 128),Z7564,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z879,Z5074,Z879,Z879⟩,⟨(R u65 Z1689 65),Z6118,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2467,(R Z7044 u95 95),Z2467,Z2467⟩,⟨Z3498,Z7766,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3784,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1103,(R Z5404 u120 120),Z1103,Z1103⟩,⟨Z1968,Z6450,Z1968,Z1968⟩,⟨(R u117 Z2741 117),Z7242,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4492,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1276 121),Z5686,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u106 Z2181 106),Z6736,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z2943 121),(R Z7384 u13 13),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4785 u78 78),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1469,(R (R (R Z5863 u115 115) u120 120) u124 124),Z1469,Z1469⟩,⟨Z2345,Z6890,Z2345,Z2345⟩,⟨Z3317,(R Z7602 u95 95),Z3317,Z3317⟩⟩,⟨⟨Z917,Z5164,Z917,Z917⟩,⟨Z1765,Z6190,Z1765,Z1765⟩,⟨Z2495,Z7071,Z2495,Z2495⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3613,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z980 4),Z5207,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1848 68),(R (R Z6260 u13 13) u95 95),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2599,Z7122,Z2599,Z2599⟩⟩,⟨⟨(R u65 Z212 65),Z3854,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1134,(R Z5478 u124 124),Z1134,Z1134⟩,⟨(R u103 Z2025 103),(R Z6536 u95 95),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u53 Z2763 53),(R Z7294 u13 13),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z461,(R Z4683 u124 124),Z461,Z461⟩,⟨Z1331,(R Z5797 u115 115),Z1331,Z1331⟩,⟨Z2222,(R Z6775 u13 13),Z2222,Z2222⟩,⟨(R u57 Z3013 57),(R Z7444 u95 95),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z715 15),(R (R Z4846 u78 78) u124 124),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1518,(R Z5994 u95 95),Z1518,Z1518⟩,⟨Z2402,Z6936,Z2402,Z2402⟩,⟨Z3384,Z7683,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3677,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1016 68),(R Z5296 u126 126),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1903 117),Z6318,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2669,Z7164,Z2669,Z2669⟩⟩,⟨⟨Z270,Z3883,Z270,Z270⟩,⟨(R Z1181 u95 95),(R Z5508 u126 126),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2071,Z6614,Z2071,Z2071⟩,⟨(R u64 Z2876 64),(R Z7329 u13 13),(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4719 u120 120),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1367,(R Z5820 u124 124),Z1367,Z1367⟩,⟨Z2241,Z6818,Z2241,Z2241⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7510,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R (R Z4895 u78 78) u115 115) u124 124),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u15 Z1573 15),Z6058,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u103 Z2441 103),Z6996,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3462,(R Z7733 u95 95),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3735,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1067 117),(R Z5336 u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1951,Z6386,Z1951,Z1951⟩,⟨(R u53 Z2725 53),Z7196,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4039 u78 78) u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1239 57),(R (R Z5584 u124 124) u126 126),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2164 106),Z6694,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2930 121),(R Z7357 u13 13),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4754 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1417 u32 32),(R (R Z5848 u120 120) u126 126),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2297,(R Z6852 u95 95),Z2297,Z2297⟩,⟨(R Z3263 u95 95),Z7578,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z888,Z5087,Z888,Z888⟩,⟨Z1712,Z6138,Z1712,Z1712⟩,⟨(R u64 Z2471 64),Z7051,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3527,Z7805,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3791,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1110,(R (R Z5409 u115 115) u124 124),Z1110,Z1110⟩,⟨Z1973,Z6466,Z1973,Z1973⟩,⟨(R u117 Z2745 117),(R Z7248 u95 95),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4600,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1288,(R Z5690 u124 124),Z1288,Z1288⟩,⟨(R u106 Z2185 106),Z6740,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 Z2948 57),(R Z7390 u13 13),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z665,(R (R Z4796 u78 78) u124 124),Z665,Z665⟩,⟨(R Z1473 u13 13),(R (R Z5867 u115 115) u124 124),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨Z2350,(R Z6901 u13 13),Z2350,Z2350⟩,⟨Z3327,Z7627,Z3327,Z3327⟩⟩,⟨⟨Z935,(R Z5176 u126 126),Z935,Z935⟩,⟨Z1789,Z6201,Z1789,Z1789⟩,⟨(R Z2503 u128 128),Z7077,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3635,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z987 4),(R Z5219 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1857 68),(R Z6274 u13 13),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2605,(R Z7128 u95 95),Z2605,Z2605⟩⟩,⟨⟨(R u65 Z219 65),Z3866,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1146,(R Z5491 u124 124),Z1146,Z1146⟩,⟨(R u103 Z2029 103),Z6550,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R (R Z2805 u120 120) u126 126),(R (R Z7298 u13 13) u95 95),(R (R Z2805 u120 120) u126 126),(R (R Z2805 u120 120) u126 126)⟩⟩,⟨⟨(R u106 Z470 106),(R (R Z4704 u115 115) u126 126),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1337,(R Z5804 u124 124),Z1337,Z1337⟩,⟨Z2226,Z6782,Z2226,Z2226⟩,⟨(R u121 Z3038 121),(R Z7455 u95 95),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u15 Z725 15),(R Z4876 u78 78),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u96 Z1528 96),Z6010,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2413,Z6956,Z2413,Z2413⟩,⟨Z3415,Z7693,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3696,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1032 53),(R (R Z5303 u115 115) u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6334,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2677,(R Z7175 u13 13),Z2677,Z2677⟩⟩,⟨⟨(R Z279 u78 78),Z3891,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R Z1203 u32 32),(R Z5568 u120 120),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2100 57),Z6634,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2882,(R Z7337 u13 13),Z2882,Z2882⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4723 u124 124) u126 126),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1376,(R (R Z5833 u120 120) u126 126),Z1376,Z1376⟩,⟨(R Z2264 u42 42),Z6827,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u64 Z3170 64),Z7525,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4900 u78 78) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1649 96),Z6078,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2455,(R Z7005 u95 95),Z2455,Z2455⟩,⟨Z3470,(R Z7738 u95 95),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3741,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1088,(R Z5387 u124 124),Z1088,Z1088⟩,⟨Z1959,Z6406,Z1959,Z1959⟩,⟨(R u53 Z2731 53),(R Z7206 u95 95),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4236 u115 115),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1248 57),(R Z5676 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2173 106),Z6721,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2935 121),(R (R Z7362 u13 13) u95 95),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4764 u78 78) u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1421 96),(R Z5852 u126 126),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R Z2320 u13 13),Z6871,(R Z2320 u13 13),(R Z2320 u13 13)⟩,⟨(R u64 Z3269 64),Z7586,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨Z899,(R Z5111 u120 120),Z899,Z899⟩,⟨(R Z1738 u42 42),Z6154,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2481,(R Z7057 u13 13),Z2481,Z2481⟩,⟨Z3538,Z7844,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3806,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1116,(R Z5414 u120 120),Z1116,Z1116⟩,⟨(R u103 Z2004 103),Z6482,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 Z2750 117),Z7252,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4652,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1302,(R Z5695 u124 124),Z1302,Z1302⟩,⟨Z2189,Z6746,Z2189,Z2189⟩,⟨(R u57 Z2955 57),Z7412,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z669,(R (R Z4808 u78 78) u115 115),Z669,Z669⟩,⟨(R Z1496 u95 95),(R (R Z5871 u120 120) u126 126),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2357,Z6913,Z2357,Z2357⟩,⟨Z3351,Z7640,Z3351,Z3351⟩⟩,⟨⟨Z942,Z5182,Z942,Z942⟩,⟨(R Z1815 u115 115),Z6214,(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7086 u95 95),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1002 68),(R Z5232 u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1863 68),(R Z6284 u13 13),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2611,Z7134,Z2611,Z2611⟩⟩,⟨⟨Z243,Z3875,Z243,Z243⟩,⟨Z1158,(R Z5496 u124 124),Z1158,Z1158⟩,⟨(R Z2053 u39 39),(R Z6570 u95 95),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u53 Z2810 53),(R Z7304 u13 13),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z493,(R (R Z4711 u120 120) u124 124),Z493,Z493⟩,⟨Z1341,(R (R Z5811 u120 120) u124 124),Z1341,Z1341⟩,⟨Z2233,Z6788,Z2233,Z2233⟩,⟨(R u64 Z3069 64),Z7475,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4884 u78 78) u115 115),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u15 Z1565 15),Z6030,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2428,Z6972,Z2428,Z2428⟩,⟨Z3422,(R Z7701 u95 95),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3724,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1043 53),(R (R Z5308 u120 120) u126 126),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1924,Z6354,Z1924,Z1924⟩,⟨(R (R (R Z2714 u115 115) u120 120) u124 124),(R Z7182 u13 13),(R (R (R Z2714 u115 115) u120 120) u124 124),(R (R (R Z2714 u115 115) u120 120) u124 124)⟩⟩,⟨⟨(R Z304 u39 39),(R Z4016 u78 78),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R Z1208 u32 32),(R Z5574 u124 124),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6654,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2918 57),(R (R Z7344 u13 13) u95 95),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4727 u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1390 u95 95),(R Z5837 u126 126),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2268 u42 42),Z6835,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3211,(R Z7536 u95 95),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z854 65),Z5066,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z6102,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2461,Z7039,Z2461,Z2461⟩,⟨Z3489,Z7759,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3776,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1098,(R Z5400 u124 124),Z1098,Z1098⟩,⟨Z1964,Z6426,Z1964,Z1964⟩,⟨(R u117 Z2737 117),Z7223,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4346,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1268 121),Z5680,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2177 106),Z6729,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2939 121),(R (R Z7367 u13 13) u95 95),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z645,(R Z4778 u78 78),Z645,Z645⟩,⟨(R u96 Z1431 96),(R Z5859 u120 120),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2334,Z6879,Z2334,Z2334⟩,⟨(R u64 Z3276 64),Z7595,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z913,(R Z5134 u120 120),Z913,Z913⟩,⟨Z1750,Z6174,Z1750,Z1750⟩,⟨Z2487,(R Z7064 u13 13),Z2487,Z2487⟩,Z3546⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3830,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1121,Z5424,Z1121,Z1121⟩,⟨(R u103 Z2010 103),Z6502,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2755 53),(R Z7259 u95 95),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4662 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1314,(R (R Z5703 u120 120) u126 126),Z1314,Z1314⟩,⟨Z2207,Z6760,Z2207,Z2207⟩,⟨Z2999,Z7424,Z2999,Z2999⟩⟩,⟨⟨(R Z675 u13 13),(R (R Z4822 u78 78) u120 120),(R Z675 u13 13),(R Z675 u13 13)⟩,⟨Z1500,Z5962,Z1500,Z1500⟩,⟨Z2364,(R Z6922 u13 13),Z2364,Z2364⟩,⟨Z3357,Z7646,Z3357,Z3357⟩⟩,⟨⟨(R Z966 u115 115),(R Z5189 u120 120),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R u4 Z1827 4),(R Z6234 u13 13),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7103,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3594,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u4 Z973 4),Z5201,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1836 4),(R Z6250 u13 13),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2582,Z7116,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z206 65),Z3839,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1127,(R Z5451 u124 124),Z1127,Z1127⟩,⟨(R u103 Z2021 103),Z6522,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2760 53),Z7285,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z440,(R Z4676 u115 115),Z440,Z440⟩,⟨Z1326,(R Z5792 u120 120),Z1326,Z1326⟩,⟨Z2216,(R Z6769 u13 13),Z2216,Z2216⟩,⟨(R u57 Z3010 57),(R Z7435 u95 95),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4842 u78 78),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1509,Z5982,Z1509,Z1509⟩,⟨(R u106 Z2385 106),(R Z6929 u13 13),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3376,(R Z7656 u95 95),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3671,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1012 68),(R Z5293 u115 115),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1888 53),Z6306,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2666,(R Z7143 u95 95),Z2666,Z2666⟩⟩,⟨⟨Z253,Z3880,Z253,Z253⟩,⟨Z1178,(R Z5505 u120 120),Z1178,Z1178⟩,⟨(R u103 Z2061 103),Z6602,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u117 Z2847 117),(R Z7318 u13 13),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z535,(R (R Z4716 u120 120) u126 126),Z535,Z535⟩,⟨Z1363,(R Z5816 u126 126),Z1363,Z1363⟩,⟨Z2238,Z6804,Z2238,Z2238⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7491,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4890 u78 78) u120 120),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u15 Z1570 15),Z6046,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u103 Z2435 103),Z6982,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3430,Z7725,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z88,Z3730,Z88,Z88⟩,⟨(R u117 Z1062 117),Z5313,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1945,Z6374,Z1945,Z1945⟩,⟨(R u53 Z2721 53),Z7190,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4031 u78 78) u115 115),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1222 96),(R (R Z5581 u120 120) u124 124),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2126 121),Z6678,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2927 57),(R Z7354 u13 13),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4732 u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1397,(R (R Z5844 u115 115) u124 124),Z1397,Z1397⟩,⟨(R u106 Z2281 106),Z6845,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R (R Z3259 u95 95) u128 128),Z7568,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨Z882,Z5081,Z882,Z882⟩,⟨(R u65 Z1692 65),Z6122,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u64 Z2468 64),Z7047,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3500,(R Z7785 u95 95),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3786,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1104,(R Z5405 u124 124),Z1104,Z1104⟩,⟨Z1970,Z6454,Z1970,Z1970⟩,⟨(R u117 Z2742 117),Z7244,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4496 u115 115),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1277 121),Z5687,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u106 Z2182 106),Z6737,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2944 121),(R Z7386 u13 13),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4793 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1470 u13 13),(R (R (R Z5864 u115 115) u120 120) u126 126),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨Z2346,(R Z6892 u95 95),Z2346,Z2346⟩,⟨Z3319,(R Z7603 u95 95),Z3319,Z3319⟩⟩,⟨⟨Z922,(R Z5170 u126 126),Z922,Z922⟩,⟨Z1779,Z6194,Z1779,Z1779⟩,⟨Z2498,Z7072,Z2498,Z2498⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3620,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z982 4),Z5208,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1851 68),(R Z6262 u13 13),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2600,Z7123,Z2600,Z2600⟩⟩,⟨⟨(R u65 Z213 65),Z3859,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1135,(R Z5479 u126 126),Z1135,Z1135⟩,⟨(R u103 Z2026 103),Z6538,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2785 117),(R Z7295 u13 13),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4696 u115 115) u120 120),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1334,(R Z5798 u120 120),Z1334,Z1334⟩,⟨Z2223,(R Z6776 u13 13),Z2223,Z2223⟩,⟨(R u57 Z3014 57),Z7449,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z4847 u78 78) u126 126),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1519,Z5998,Z1519,Z1519⟩,⟨(R u15 Z2405 15),Z6940,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3385,(R Z7688 u95 95),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3690,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,(R Z5298 u115 115),Z1023,Z1023⟩,⟨(R u117 Z1905 117),Z6322,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2670,Z7165,Z2670,Z2670⟩⟩,⟨⟨(R Z275 u78 78),Z3884,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1182,(R Z5530 u126 126),Z1182,Z1182⟩,⟨(R Z2082 u120 120),Z6618,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u64 Z2877 64),(R Z7330 u13 13),(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4720 u120 120),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1369,(R Z5821 u126 126),Z1369,Z1369⟩,⟨Z2242,Z6819,Z2242,Z2242⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7513 u95 95),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z811,(R (R (R Z4896 u78 78) u115 115) u126 126),Z811,Z811⟩,⟨(R u96 Z1643 96),(R Z6066 u95 95),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u103 Z2444 103),Z6997,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3463,(R Z7735 u95 95),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3737,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5338 u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1952,Z6390,Z1952,Z1952⟩,⟨(R u53 Z2726 53),Z7198,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4040 u78 78) u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1242 57),(R Z5585 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2166 106),Z6702,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2932 121),(R Z7358 u13 13),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4756 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1418,(R Z5849 u120 120),Z1418,Z1418⟩,⟨Z2316,(R Z6853 u95 95),Z2316,Z2316⟩,⟨(R u64 Z3265 64),(R Z7579 u95 95),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z890,Z5088,Z890,Z890⟩,⟨Z1724,Z6142,Z1724,Z1724⟩,⟨Z2472,(R Z7053 u13 13),Z2472,Z2472⟩,⟨Z3530,Z7812,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3797,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1113,(R Z5411 u115 115),Z1113,Z1113⟩,⟨Z1974,Z6470,Z1974,Z1974⟩,⟨(R u117 Z2747 117),Z7249,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z387,(R Z4604 u115 115),Z387,Z387⟩,⟨Z1296,(R Z5691 u126 126),Z1296,Z1296⟩,⟨(R u106 Z2186 106),Z6742,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z2950 57),(R Z7392 u13 13),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z666,(R (R Z4797 u78 78) u126 126),Z666,Z666⟩,⟨Z1479,(R (R Z5868 u115 115) u126 126),Z1479,Z1479⟩,⟨Z2351,Z6906,Z2351,Z2351⟩,⟨Z3331,Z7633,Z3331,Z3331⟩⟩,⟨⟨Z938,(R Z5179 u120 120),Z938,Z938⟩,⟨(R Z1790 u39 39),Z6202,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R Z2504 u128 128),Z7078,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3637,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z989 4),(R Z5220 u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1859 68),(R Z6278 u13 13),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2607,Z7131,Z2607,Z2607⟩⟩,⟨⟨Z225,Z3868,Z225,Z225⟩,⟨Z1148,(R Z5492 u126 126),Z1148,Z1148⟩,⟨Z2030,Z6554,Z2030,Z2030⟩,⟨Z2806,(R Z7301 u13 13),Z2806,Z2806⟩⟩,⟨⟨(R u106 Z476 106),(R Z4708 u115 115),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1338,(R Z5805 u126 126),Z1338,Z1338⟩,⟨Z2228,Z6783,Z2228,Z2228⟩,⟨(R u121 Z3041 121),(R Z7457 u95 95),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u15 (R Z728 u13 13) 15),(R (R Z4880 u78 78) u124 124),(R u15 (R Z728 u13 13) 15),(R u15 (R Z728 u13 13) 15)⟩,⟨(R u96 Z1537 96),Z6014,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u15 Z2414 15),Z6961,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3417,Z7695,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3718,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1033 53),(R (R Z5304 u115 115) u124 124),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6338,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2680,(R Z7176 u13 13),Z2680,Z2680⟩⟩,⟨⟨(R Z280 u78 78),(R Z3980 u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1205,(R Z5569 u124 124),Z1205,Z1205⟩,⟨(R u57 Z2102 57),Z6638,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2914 57),(R Z7339 u13 13),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4724 u124 124) u126 126),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1377,(R Z5834 u120 120),Z1377,Z1377⟩,⟨(R Z2265 u42 42),Z6829,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u64 Z3171 64),Z7529,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4901 u78 78) u124 124) u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z6082,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2458,(R Z7006 u95 95),Z2458,Z2458⟩,⟨Z3471,(R Z7739 u95 95),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3756,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1090,(R Z5395 u126 126),Z1090,Z1090⟩,⟨Z1961,(R Z6414 u95 95),Z1961,Z1961⟩,⟨(R u53 Z2732 53),Z7217,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4252,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1250 57),(R Z5677 u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u106 Z2174 106),(R Z6722 u95 95),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2936 121),(R (R Z7364 u13 13) u95 95),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4765 u78 78) u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1422,(R (R Z5855 u115 115) u126 126),Z1422,Z1422⟩,⟨(R Z2321 u13 13),Z6872,(R Z2321 u13 13),(R Z2321 u13 13)⟩,⟨(R u64 Z3270 64),(R Z7588 u95 95),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z901,(R Z5112 u124 124),Z901,Z901⟩,⟨(R u106 Z1743 106),Z6158,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2482,(R Z7058 u13 13),Z2482,Z2482⟩,⟨Z3539,Z7846,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3809,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1117,(R (R Z5415 u124 124) u126 126),Z1117,Z1117⟩,⟨(R u103 Z2007 103),Z6486,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2751 117),Z7253,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4656 u115 115),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1305,(R (R Z5698 u115 115) u120 120),Z1305,Z1305⟩,⟨Z2194,Z6749,Z2194,Z2194⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7413,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z670,(R (R Z4811 u78 78) u126 126),Z670,Z670⟩,⟨(R Z1497 u95 95),(R (R Z5872 u124 124) u126 126),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2358,(R Z6917 u13 13),Z2358,Z2358⟩,⟨Z3352,(R Z7643 u95 95),Z3352,Z3352⟩⟩,⟨⟨Z948,(R Z5186 u115 115),Z948,Z948⟩,⟨Z1818,Z6218,Z1818,Z1818⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7089,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3645,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1004 68),(R Z5233 u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1864 68),(R Z6286 u13 13),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2623,Z7135,Z2623,Z2623⟩⟩,⟨⟨Z248,Z3876,Z248,Z248⟩,⟨Z1161,(R (R Z5500 u115 115) u124 124),Z1161,Z1161⟩,⟨(R Z2055 u39 39),(R Z6578 u95 95),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u53 Z2817 53),(R Z7305 u13 13),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u15 Z512 15),(R (R Z4712 u120 120) u124 124),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1346,(R (R Z5812 u120 120) u126 126),Z1346,Z1346⟩,⟨Z2234,Z6789,Z2234,Z2234⟩,⟨(R u64 Z3070 64),Z7477,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4885 u78 78) u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1566,Z6034,Z1566,Z1566⟩,⟨(R u103 Z2429 103),Z6976,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3424,(R Z7702 u95 95),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3725,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1053 117),(R Z5309 u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1935,Z6358,Z1935,Z1935⟩,⟨(R (R Z2715 u115 115) u120 120),(R Z7183 u13 13),(R (R Z2715 u115 115) u120 120),(R (R Z2715 u115 115) u120 120)⟩⟩,⟨⟨Z310,(R Z4023 u78 78),Z310,Z310⟩,⟨(R u96 Z1210 96),Z5576,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6658,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2920 57),(R Z7349 u13 13),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4728 u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1391,(R Z5838 u115 115),Z1391,Z1391⟩,⟨(R u106 Z2269 106),Z6836,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u64 Z3221 64),Z7555,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z859,(R Z5069 u120 120),Z859,Z859⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R Z6106 u13 13),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2463,Z7040,Z2463,Z2463⟩,⟨Z3491,Z7760,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3778,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1100,(R Z5401 u126 126),Z1100,Z1100⟩,⟨Z1965,Z6430,Z1965,Z1965⟩,⟨(R u117 Z2738 117),Z7228,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4350 u115 115),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1270 121),Z5681,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2178 106),Z6731,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2940 121),(R (R Z7368 u13 13) u95 95),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4779 u78 78) u115 115),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 Z1432 96),(R (R Z5860 u124 124) u126 126),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2336,Z6884,Z2336,Z2336⟩,⟨(R u64 Z3278 64),(R Z7599 u95 95),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z914,(R Z5136 u126 126),Z914,Z914⟩,⟨(R u106 Z1752 106),Z6178,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2489,(R Z7065 u13 13),Z2489,Z2489⟩,Z3547⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3831,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1123,(R Z5428 u124 124),Z1123,Z1123⟩,⟨(R u103 Z2011 103),Z6506,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u53 Z2756 53),(R Z7260 u95 95),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4663 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1316,(R Z5704 u120 120),Z1316,Z1316⟩,⟨Z2210,(R Z6764 u13 13),Z2210,Z2210⟩,⟨(R u57 Z3000 57),Z7428,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z676 u13 13),(R (R Z4823 u78 78) u124 124),(R Z676 u13 13),(R Z676 u13 13)⟩,⟨Z1505,(R Z5966 u13 13),Z1505,Z1505⟩,⟨Z2368,(R (R Z6923 u13 13) u95 95),Z2368,Z2368⟩,⟨Z3359,Z7647,Z3359,Z3359⟩⟩,⟨⟨(R Z967 u115 115),(R (R Z5190 u124 124) u126 126),(R Z967 u115 115),(R Z967 u115 115)⟩,⟨(R u4 Z1828 4),(R Z6236 u13 13),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7108,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3595,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z976 4),(R Z5204 u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1837 4),(R Z6254 u13 13),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2585,Z7118,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z207 65),Z3840,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1128,(R Z5452 u126 126),Z1128,Z1128⟩,⟨(R u103 Z2023 103),Z6526,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u53 Z2761 53),Z7287,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z446,(R Z4680 u120 120),Z446,Z446⟩,⟨Z1328,(R Z5794 u126 126),Z1328,Z1328⟩,⟨Z2220,(R (R Z6770 u13 13) u95 95),Z2220,Z2220⟩,⟨(R u57 Z3011 57),Z7440,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4843 u78 78),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1510,Z5986,Z1510,Z1510⟩,⟨(R (R Z2398 u78 78) u126 126),(R Z6930 u13 13),(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,⟨Z3378,(R Z7657 u95 95),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3674,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1013 68),(R Z5294 u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1891 53),Z6310,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2667,Z7159,Z2667,Z2667⟩⟩,⟨⟨Z254,Z3881,Z254,Z254⟩,⟨(R Z1179 u95 95),(R (R Z5506 u124 124) u126 126),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u103 Z2065 103),Z6606,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R (R Z7323 u13 13) u95 95),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4717 u120 120),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1364,Z5817,Z1364,Z1364⟩,⟨Z2239,Z6808,Z2239,Z2239⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7502,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z4891 u78 78) u124 124),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1571,Z6050,Z1571,Z1571⟩,⟨(R u103 Z2438 103),Z6989,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3456,Z7728,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3732,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1064 117),Z5326,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1948,Z6378,Z1948,Z1948⟩,⟨(R u53 Z2722 53),Z7191,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4032 u78 78) u115 115),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1231 u120 120),(R (R Z5582 u120 120) u126 126),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u121 Z2128 121),Z6682,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2928 57),(R Z7355 u13 13),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4752 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1398,(R (R Z5845 u115 115) u126 126),Z1398,Z1398⟩,⟨(R Z2293 u124 124),Z6846,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R (R Z3260 u95 95) u128 128),Z7574,(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨Z885,(R Z5084 u120 120),Z885,Z885⟩,⟨(R u65 Z1700 65),Z6126,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2469,Z7048,Z2469,Z2469⟩,⟨Z3501,(R Z7789 u95 95),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3787,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1105,Z5407,Z1105,Z1105⟩,⟨Z1971,Z6456,Z1971,Z1971⟩,⟨(R u117 Z2743 117),Z7245,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4504 u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1279 121),(R Z5688 u115 115),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2183 106),Z6738,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2945 121),(R Z7388 u13 13),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z663,(R (R Z4794 u78 78) u115 115),Z663,Z663⟩,⟨(R Z1471 u13 13),(R (R Z5865 u115 115) u120 120),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2347,Z6897,Z2347,Z2347⟩,⟨Z3321,Z7624,Z3321,Z3321⟩⟩,⟨⟨Z924,(R Z5174 u120 120),Z924,Z924⟩,⟨(R Z1787 u39 39),Z6196,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2501 u128 128),(R Z7073 u95 95),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3632,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z984 4),Z5215,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1853 68),(R Z6266 u13 13),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2601,Z7124,Z2601,Z2601⟩⟩,⟨⟨(R u65 Z214 65),Z3860,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1137,Z5488,Z1137,Z1137⟩,⟨(R u103 Z2027 103),Z6542,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2786 117),(R Z7296 u13 13),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4697 u115 115) u124 124),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1335,(R Z5799 u124 124),Z1335,Z1335⟩,⟨Z2224,(R Z6777 u13 13),Z2224,Z2224⟩,⟨(R u57 Z3015 57),Z7450,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z723 15),(R Z4869 u78 78),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1520,Z6002,Z1520,Z1520⟩,⟨(R u15 Z2408 15),Z6942,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3412,Z7691,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3691,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1027 53),(R Z5299 u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1907 117),Z6326,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2671,Z7168,Z2671,Z2671⟩⟩,⟨⟨(R Z276 u78 78),Z3885,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1185,(R Z5557 u126 126),Z1185,Z1185⟩,⟨(R u57 Z2095 57),Z6622,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2878,(R Z7333 u13 13),Z2878,Z2878⟩⟩,⟨⟨Z546,(R (R Z4721 u124 124) u126 126),Z546,Z546⟩,⟨Z1370,(R Z5824 u120 120),Z1370,Z1370⟩,⟨Z2248,Z6823,Z2248,Z2248⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7516,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4898 u78 78) u120 120) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1644 96),Z6070,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2450 u79 79),Z6998,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3465,(R Z7736 u95 95),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3738,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1076,Z5339,Z1076,Z1076⟩,⟨Z1954,Z6394,Z1954,Z1954⟩,⟨(R u53 Z2728 53),Z7200,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4044 u78 78) u126 126),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1244 57),(R Z5586 u126 126),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u106 Z2167 106),Z6713,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2933 121),(R Z7359 u13 13),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4761 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1419 u32 32),(R (R Z5850 u124 124) u126 126),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2318 u13 13),Z6860,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨(R u64 Z3266 64),Z7582,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z895,Z5101,Z895,Z895⟩,⟨(R Z1734 u42 42),Z6146,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u64 Z2473 64),(R Z7055 u13 13),(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3531,Z7837,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3801,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1114,(R (R Z5412 u120 120) u124 124),Z1114,Z1114⟩,⟨Z1975,Z6474,Z1975,Z1975⟩,⟨(R u117 Z2748 117),Z7250,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4608 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1299,(R Z5693 u115 115),Z1299,Z1299⟩,⟨(R u106 Z2187 106),Z6744,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z2951 57),(R Z7393 u13 13),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z667,(R Z4798 u78 78),Z667,Z667⟩,⟨Z1481,(R (R (R Z5869 u120 120) u124 124) u126 126),Z1481,Z1481⟩,⟨Z2352,Z6907,Z2352,Z2352⟩,⟨Z3337,(R Z7634 u95 95),Z3337,Z3337⟩⟩,⟨⟨Z940,(R Z5180 u124 124),Z940,Z940⟩,⟨(R u103 Z1796 103),Z6206,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2505 u128 128),Z7079,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z990 4),Z5221,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1860 68),(R Z6280 u13 13),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2608,Z7132,Z2608,Z2608⟩⟩,⟨⟨Z228,Z3873,Z228,Z228⟩,⟨Z1151,Z5493,Z1151,Z1151⟩,⟨Z2044,Z6558,Z2044,Z2044⟩,⟨(R u53 Z2807 53),(R Z7302 u13 13),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4709 u120 120) u124 124),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1339,(R (R Z5807 u115 115) u120 120),Z1339,Z1339⟩,⟨Z2230,(R Z6784 u95 95),Z2230,Z2230⟩,⟨(R (R Z3050 u115 115) u124 124),(R Z7458 u95 95),(R (R Z3050 u115 115) u124 124),(R (R Z3050 u115 115) u124 124)⟩⟩,⟨⟨(R u15 (R Z731 u13 13) 15),(R (R Z4881 u78 78) u126 126),(R u15 (R Z731 u13 13) 15),(R u15 (R Z731 u13 13) 15)⟩,⟨(R (R Z1551 u78 78) u126 126),Z6018,(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨(R u15 Z2417 15),Z6967,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3418,(R Z7699 u95 95),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3719,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1038 53),(R Z5306 u115 115),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1914 117),Z6342,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2692,(R Z7178 u13 13),Z2692,Z2692⟩⟩,⟨⟨Z281,(R Z3987 u78 78),Z281,Z281⟩,⟨(R Z1206 u32 32),(R Z5570 u126 126),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6642,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2916 57),(R Z7341 u13 13),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4725 u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1388 u95 95),(R (R Z5835 u124 124) u126 126),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2266 u42 42),(R Z6830 u95 95),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u64 Z3174 64),(R Z7533 u95 95),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4902 u78 78) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z6086,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2459,Z7031,Z2459,Z2459⟩,⟨Z3475,Z7750,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3763,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1093,Z5396,Z1093,Z1093⟩,⟨Z1962,Z6418,Z1962,Z1962⟩,⟨(R u53 Z2735 53),(R Z7218 u95 95),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4310,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1251 57),(R Z5678 u126 126),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u106 Z2175 106),Z6725,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2937 121),(R (R Z7365 u13 13) u95 95),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4766 u78 78) u126 126),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1425 96),(R Z5856 u115 115),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2322,Z6875,Z2322,Z2322⟩,⟨(R u64 Z3272 64),Z7592,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z908,(R Z5113 u126 126),Z908,Z908⟩,⟨(R u106 Z1746 106),Z6162,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2484,(R (R Z7059 u13 13) u95 95),Z2484,Z2484⟩,Z3540⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3823,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1118,(R Z5416 u124 124),Z1118,Z1118⟩,⟨(R u103 Z2008 103),Z6494,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2752 117),Z7254,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4660 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1310,(R (R Z5699 u115 115) u124 124),Z1310,Z1310⟩,⟨Z2196,Z6754,Z2196,Z2196⟩,⟨(R u121 Z2981 121),(R Z7414 u95 95),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z671,(R Z4817 u78 78),Z671,Z671⟩,⟨Z1498,Z5954,Z1498,Z1498⟩,⟨Z2362,(R Z6919 u13 13),Z2362,Z2362⟩,⟨Z3353,Z7644,Z3353,Z3353⟩⟩,⟨⟨Z954,(R (R Z5187 u120 120) u124 124),Z954,Z954⟩,⟨(R u4 Z1822 4),Z6222,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7096,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3583⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3647,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1006 68),Z5234,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1865,Z6294,Z1865,Z1865⟩,⟨Z2634,(R Z7140 u95 95),Z2634,Z2634⟩⟩,⟨⟨Z249,Z3877,Z249,Z249⟩,⟨Z1165,(R (R Z5501 u115 115) u126 126),Z1165,Z1165⟩,⟨Z2056,(R Z6582 u95 95),Z2056,Z2056⟩,⟨(R u53 Z2819 53),(R Z7310 u13 13),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z517,(R (R Z4713 u120 120) u126 126),Z517,Z517⟩,⟨Z1347,(R Z5813 u120 120),Z1347,Z1347⟩,⟨Z2235,Z6790,Z2235,Z2235⟩,⟨(R u64 Z3071 64),Z7479,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4886 u78 78) u124 124),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u15 Z1567 15),(R Z6038 u13 13),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2430,Z6978,Z2430,Z2430⟩,⟨Z3425,(R Z7703 u95 95),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3726,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1056 117),(R (R Z5310 u124 124) u126 126),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1937,Z6362,Z1937,Z1937⟩,⟨(R (R Z2716 u115 115) u124 124),(R Z7184 u13 13),(R (R Z2716 u115 115) u124 124),(R (R Z2716 u115 115) u124 124)⟩⟩,⟨⟨(R u103 Z323 103),(R Z4024 u78 78),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R u96 Z1213 96),(R (R Z5577 u115 115) u120 120),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u121 Z2121 121),Z6662,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2921 57),(R Z7350 u13 13),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4729 u126 126),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1392 u95 95),(R Z5839 u120 120),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u106 Z2272 106),(R Z6839 u95 95),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3237,Z7559,Z3237,Z3237⟩⟩,⟨⟨Z864,(R Z5071 u126 126),Z864,Z864⟩,⟨(R (R u96 Z1658 96) u128 128),Z6110,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u64 Z2464 64),Z7042,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3493,Z7761,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3780,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1101,Z5402,Z1101,Z1101⟩,⟨Z1966,Z6434,Z1966,Z1966⟩,⟨(R u117 Z2739 117),(R Z7229 u95 95),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4352 u115 115),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1271 121),(R Z5684 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2179 106),(R Z6732 u13 13),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 Z2941 121),(R Z7373 u13 13),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z4780 u78 78) u120 120),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R Z1444 u124 124),(R Z5861 u124 124),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2342,Z6886,Z2342,Z2342⟩,⟨(R u64 Z3281 64),(R Z7600 u95 95),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨Z915,Z5158,Z915,Z915⟩,⟨(R u106 Z1755 106),Z6182,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2491,(R Z7066 u13 13),Z2491,Z2491⟩,Z3548⟩⟩,⟨⟨⟨Z175,Z3833,Z175,Z175⟩,⟨Z1124,(R Z5429 u126 126),Z1124,Z1124⟩,⟨(R u103 Z2012 103),Z6510,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2757 53),(R Z7261 u95 95),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4664 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1320,(R (R Z5705 u124 124) u126 126),Z1320,Z1320⟩,⟨Z2212,(R Z6766 u13 13),Z2212,Z2212⟩,⟨(R u57 Z3001 57),Z7430,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z677 u13 13),(R (R Z4824 u78 78) u126 126),(R Z677 u13 13),(R Z677 u13 13)⟩,⟨Z1506,Z5970,Z1506,Z1506⟩,⟨(R u106 Z2375 106),(R Z6926 u13 13),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3372,Z7648,Z3372,Z3372⟩⟩,⟨⟨(R Z968 u115 115),(R Z5191 u124 124),(R Z968 u115 115),(R Z968 u115 115)⟩,⟨(R u4 Z1831 4),(R Z6238 u13 13),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2560,Z7112,Z2560,Z2560⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3596,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z978 4),(R Z5206 u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1838 4),(R (R Z6258 u13 13) u95 95),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2598,(R Z7119 u95 95),Z2598,Z2598⟩⟩,⟨⟨(R u65 Z208 65),Z3841,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1129,Z5474,Z1129,Z1129⟩,⟨(R u103 Z2024 103),(R Z6534 u95 95),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u53 Z2762 53),Z7288,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z452,(R Z4681 u124 124),Z452,Z452⟩,⟨Z1329,Z5796,Z1329,Z1329⟩,⟨Z2221,(R Z6773 u13 13),Z2221,Z2221⟩,⟨(R u57 Z3012 57),Z7441,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u15 Z714 15),(R (R Z4844 u78 78) u115 115),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1517,Z5990,Z1517,Z1517⟩,⟨Z2401,Z6935,Z2401,Z2401⟩,⟨Z3382,Z7674,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3675,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1015 68),(R Z5295 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z6314 u95 95),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2668,Z7161,Z2668,Z2668⟩⟩,⟨⟨Z264,Z3882,Z264,Z264⟩,⟨(R Z1180 u95 95),(R Z5507 u124 124),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2067,Z6610,Z2067,Z2067⟩,⟨Z2869,(R Z7328 u13 13),Z2869,Z2869⟩⟩,⟨⟨(R Z541 u79 79),(R Z4718 u120 120),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1366,(R Z5819 u120 120),Z1366,Z1366⟩,⟨Z2240,Z6814,Z2240,Z2240⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7509,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u96 Z804 96),(R (R (R Z4894 u78 78) u115 115) u120 120),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u15 Z1572 15),Z6054,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2439,(R Z6992 u95 95),Z2439,Z2439⟩,⟨Z3458,Z7730,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3733,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1065 117),Z5333,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1949,Z6382,Z1949,Z1949⟩,⟨(R u53 Z2724 53),Z7192,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4035 u78 78) u120 120),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1235,(R Z5583 u120 120),Z1235,Z1235⟩,⟨(R u106 Z2163 106),Z6690,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z2929 57),(R Z7356 u13 13),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4753 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1415 u32 32),(R (R Z5847 u120 120) u124 124),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2295,(R Z6850 u95 95),Z2295,Z2295⟩,⟨(R (R Z3261 u95 95) u128 128),Z7575,(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨Z887,(R Z5086 u126 126),Z887,Z887⟩,⟨Z1706,Z6130,Z1706,Z1706⟩,⟨(R u64 Z2470 64),Z7049,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3505,(R Z7792 u95 95),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3789,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1108,(R (R Z5408 u115 115) u120 120),Z1108,Z1108⟩,⟨Z1972,Z6462,Z1972,Z1972⟩,⟨(R u117 Z2744 117),Z7246,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4596,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1280 121),(R Z5689 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2184 106),(R Z6739 u95 95),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z2947 57),(R Z7389 u13 13),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z664,(R (R Z4795 u78 78) u120 120),Z664,Z664⟩,⟨(R Z1472 u13 13),(R (R (R Z5866 u115 115) u124 124) u126 126),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨Z2348,Z6898,Z2348,Z2348⟩,⟨Z3325,Z7625,Z3325,Z3325⟩⟩,⟨⟨Z926,(R Z5175 u124 124),Z926,Z926⟩,⟨(R Z1788 u39 39),(R Z6198 u95 95),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2502,Z7076,Z2502,Z2502⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3633,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z986 4),(R Z5218 u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1854 68),(R Z6270 u13 13),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2602,Z7126,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z218 65),Z3861,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1141,(R Z5490 u120 120),Z1141,Z1141⟩,⟨(R u103 Z2028 103),Z6546,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2789 117),(R Z7297 u13 13),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z466 u42 42),(R (R Z4699 u115 115) u124 124),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1336,(R Z5800 u126 126),Z1336,Z1336⟩,⟨Z2225,Z6781,Z2225,Z2225⟩,⟨(R u121 Z3037 121),Z7451,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z724 15),(R (R Z4872 u78 78) u120 120),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u96 Z1527 96),Z6006,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u15 Z2411 15),Z6944,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3413,Z7692,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3694,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1030 53),(R Z5300 u124 124),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6330,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2673,(R Z7173 u13 13),Z2673,Z2673⟩⟩,⟨⟨Z277,Z3886,Z277,Z277⟩,⟨Z1186,(R Z5564 u126 126),Z1186,Z1186⟩,⟨(R u57 Z2097 57),Z6630,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u64 Z2879 64),(R (R Z7334 u13 13) u95 95),(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4722 u124 124) u126 126),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1375,(R (R Z5832 u120 120) u124 124),Z1375,Z1375⟩,⟨(R Z2263 u42 42),Z6825,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7522 u95 95),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4899 u78 78) u120 120) u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1646 96),Z6074,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2454,Z6999,Z2454,Z2454⟩,⟨Z3467,(R Z7737 u95 95),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3739,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1087,(R Z5361 u126 126),Z1087,Z1087⟩,⟨Z1955,Z6402,Z1955,Z1955⟩,⟨(R u53 Z2729 53),Z7205,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4183 u126 126),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1245 57),(R Z5675 u115 115),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u106 Z2169 106),Z6716,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2934 121),(R Z7360 u13 13),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4763 u78 78) u115 115),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1420 u32 32),(R Z5851 u124 124),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2319 u13 13),Z6870,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨(R u64 Z3267 64),Z7584,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z897,Z5108,Z897,Z897⟩,⟨(R Z1736 u42 42),Z6150,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u64 Z2474 64),(R Z7056 u13 13),(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3534,Z7838,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3803,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1115,(R (R Z5413 u120 120) u126 126),Z1115,Z1115⟩,⟨Z1976,Z6478,Z1976,Z1976⟩,⟨(R u117 Z2749 117),Z7251,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4612 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1300,(R Z5694 u120 120),Z1300,Z1300⟩,⟨(R u106 Z2188 106),Z6745,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z2953 57),(R Z7395 u13 13),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z668,(R Z4804 u78 78),Z668,Z668⟩,⟨(R Z1495 u95 95),(R (R Z5870 u120 120) u124 124),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2356,(R Z6908 u95 95),Z2356,Z2356⟩,⟨Z3341,Z7639,Z3341,Z3341⟩⟩,⟨⟨Z941,(R Z5181 u126 126),Z941,Z941⟩,⟨(R u103 Z1802 103),Z6210,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R Z2506 u128 128),Z7080,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z999 68),(R Z5231 u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1862 68),(R Z6282 u13 13),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2610,Z7133,Z2610,Z2610⟩⟩,⟨⟨Z242,Z3874,Z242,Z242⟩,⟨Z1155,(R Z5494 u115 115),Z1155,Z1155⟩,⟨(R Z2052 u39 39),Z6562,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u53 Z2808 53),(R Z7303 u13 13),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4710 u120 120) u124 124),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1340,(R (R Z5808 u115 115) u124 124),Z1340,Z1340⟩,⟨Z2232,Z6787,Z2232,Z2232⟩,⟨(R u64 Z3064 64),(R Z7459 u95 95),(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨Z758,(R Z4883 u78 78),Z758,Z758⟩,⟨Z1564,Z6022,Z1564,Z1564⟩,⟨(R u15 Z2420 15),Z6968,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3420,(R Z7700 u95 95),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3721,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1041 53),(R (R Z5307 u120 120) u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1917 117),Z6350,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R (R (R Z2713 u115 115) u120 120) u124 124),(R (R Z7179 u13 13) u95 95),(R (R (R Z2713 u115 115) u120 120) u124 124),(R (R (R Z2713 u115 115) u120 120) u124 124)⟩⟩,⟨⟨(R u15 Z295 15),(R Z4004 u78 78),(R u15 Z295 15),(R u15 Z295 15)⟩,⟨(R Z1207 u32 32),Z5571,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6646,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2917 57),(R Z7343 u13 13),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4726 u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1389 u95 95),(R Z5836 u124 124),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2267,Z6833,Z2267,Z2267⟩,⟨Z3183,(R Z7535 u95 95),Z3183,Z3183⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4903 u78 78) u126 126),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z6094,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R u64 Z2460 64),Z7038,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3488,Z7757,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3775,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1097,(R Z5399 u120 120),Z1097,Z1097⟩,⟨Z1963,Z6422,Z1963,Z1963⟩,⟨(R u53 Z2736 53),Z7221,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4312,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1265 121),Z5679,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u106 Z2176 106),Z6727,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2938 121),(R (R Z7366 u13 13) u95 95),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z644,(R Z4767 u78 78),Z644,Z644⟩,⟨(R u96 Z1426 96),(R (R Z5858 u120 120) u126 126),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2325,Z6878,Z2325,Z2325⟩,⟨(R u64 Z3275 64),Z7593,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨Z911,Z5114,Z911,Z911⟩,⟨(R u106 Z1749 106),(R Z6170 u13 13),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2485,(R Z7062 u13 13),Z2485,Z2485⟩,Z3542⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3827,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1119,(R Z5417 u126 126),Z1119,Z1119⟩,⟨(R u103 Z2009 103),(R Z6498 u95 95),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u53 Z2754 53),Z7255,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4661 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1311,(R (R Z5702 u120 120) u124 124),Z1311,Z1311⟩,⟨Z2198,(R Z6755 u95 95),Z2198,Z2198⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7419,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z672,(R Z4819 u78 78),Z672,Z672⟩,⟨(R Z1499 u95 95),Z5958,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2363,(R Z6920 u13 13),Z2363,Z2363⟩,⟨Z3355,Z7645,Z3355,Z3355⟩⟩,⟨⟨Z964,(R (R Z5188 u120 120) u126 126),Z964,Z964⟩,⟨(R u4 Z1825 4),Z6226,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7098 u95 95),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3649,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1008 68),Z5278,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1871,Z6298,Z1871,Z1871⟩,⟨Z2635,(R Z7141 u95 95),Z2635,Z2635⟩⟩,⟨⟨Z250,Z3878,Z250,Z250⟩,⟨(R Z1176 u95 95),(R (R Z5503 u120 120) u124 124),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u103 Z2058 103),(R Z6586 u95 95),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u53 Z2821 53),(R (R Z7311 u13 13) u95 95),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z523,(R (R Z4714 u120 120) u126 126),Z523,Z523⟩,⟨Z1349,(R (R Z5814 u124 124) u126 126),Z1349,Z1349⟩,⟨Z2236,Z6791,Z2236,Z2236⟩,⟨Z3072,Z7483,Z3072,Z3072⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4887 u78 78) u126 126),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1568,(R Z6040 u13 13),Z1568,Z1568⟩,⟨(R u103 Z2432 103),Z6979,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3427,Z7723,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3727,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1058 117),(R Z5311 u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1939,(R Z6366 u95 95),Z1939,Z1939⟩,⟨(R (R (R Z2717 u115 115) u120 120) u124 124),(R Z7185 u13 13),(R (R (R Z2717 u115 115) u120 120) u124 124),(R (R (R Z2717 u115 115) u120 120) u124 124)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4027 u78 78),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u96 Z1216 96),(R (R Z5578 u115 115) u124 124),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u121 Z2123 121),Z6666,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2922 57),(R Z7351 u13 13),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4730 u126 126),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1393 u95 95),(R Z5840 u124 124),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2273,Z6843,Z2273,Z2273⟩,⟨Z3254,Z7562,Z3254,Z3254⟩⟩,⟨⟨Z875,Z5072,Z875,Z875⟩,⟨(R u1 Z1663 1),Z6114,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2465,Z7043,Z2465,Z2465⟩,⟨Z3495,Z7764,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3783,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1102,(R Z5403 u115 115),Z1102,Z1102⟩,⟨Z1967,Z6442,Z1967,Z1967⟩,⟨(R u117 Z2740 117),Z7238,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4368,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1274 121),(R Z5685 u126 126),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u106 Z2180 106),Z6733,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2942 121),(R Z7379 u13 13),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z4782 u78 78) u126 126),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1447,(R Z5862 u126 126),Z1447,Z1447⟩,⟨Z2344,Z6888,Z2344,Z2344⟩,⟨(R u64 (R Z3289 u32 32) 64),(R Z7601 u95 95),(R u64 (R Z3289 u32 32) 64),(R u64 (R Z3289 u32 32) 64)⟩⟩,⟨⟨Z916,(R Z5161 u120 120),Z916,Z916⟩,⟨Z1761,Z6186,Z1761,Z1761⟩,⟨Z2493,Z7070,Z2493,Z2493⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3835,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1125,Z5430,Z1125,Z1125⟩,⟨(R u103 Z2013 103),Z6514,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u53 Z2758 53),(R Z7263 u95 95),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z431 65),Z4672,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1322,(R Z5706 u124 124),Z1322,Z1322⟩,⟨Z2214,(R Z6767 u13 13),Z2214,Z2214⟩,⟨(R u57 Z3002 57),Z7432,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4825 u78 78),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1507,Z5974,Z1507,Z1507⟩,⟨Z2376,(R Z6927 u13 13),Z2376,Z2376⟩,⟨Z3373,Z7649,Z3373,Z3373⟩⟩,⟨⟨(R Z969 u115 115),(R Z5192 u126 126),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u4 Z1833 4),(R Z6242 u13 13),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2576,Z7114,Z2576,Z2576⟩,Z3591⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33109 ok33109)
