import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s27266 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162467) (lf 90117) (lf 90117)) (node (lf 837756402512576650) (lf 927833887449874460) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4228341791) (lf 846766899294666764) (lf 4228341791) (lf 4228341791)) (node (lf 16443613413) (lf 1044942878306795588) (lf 16443613413) (lf 16443613413))) (node (node (lf 84122371432583) (lf 102258473984028) (lf 84122371432583) (lf 84122371432583)) (node (lf 101716705222823) (lf 7527172388865490616350) (lf 101716705222823) (lf 101716705222823)) (node (lf 114912455598217) (lf 1098981672701820942) (lf 114912455598217) (lf 114912455598217)) (lf 909415)) (node (node (lf 5301739535) (lf 954875276826345507) (lf 5301739535) (lf 5301739535)) (node (lf 8707709976289488486564) (lf 927840487606960180) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535523123217) (lf 13154877508) (lf 44535523123217) (lf 44535523123217)) (lf 1711436586065690716)) (node (node (lf 46732801155093) (lf 900799098633388048) (lf 46732801155093) (lf 46732801155093)) (node (lf 1387172460461588500) (lf 6493884492663606050824) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 778315) (lf 8560145025396877279270) (lf 778315) (lf 778315)) (lf 3359023))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 104464276209806) (lf 98964368424988) (lf 104464276209806) (lf 104464276209806)) (node (lf 1613893) (lf 846774595876175884) (lf 1613893) (lf 1613893)) (node (lf 860263) (lf 8781713142954398154832) (lf 860263) (lf 860263))) (node (node (lf 7379382255801213173892) (lf 8321785884) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560081976655523119240) (lf 837761897989619752) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13758980235) (lf 91270471270436) (lf 13758980235) (lf 13758980235)) (lf 1657385143260479536)) (node (node (lf 927828394254614662) (lf 7600743184681767469072) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 4228210703) (lf 927851479636181056) (lf 4228210703) (lf 4228210703)) (node (lf 942163) (lf 129757942218856) (lf 942163) (lf 942163)) (lf 3350935)) (node (node (lf 954862087250813074) (lf 83571205439512) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 103915996881045) (lf 127552476479496) (lf 103915996881045) (lf 103915996881045)) (node (lf 1663131) (lf 9003083058147849257002) (lf 1663131) (lf 1663131)) (lf 3522875))) (node (node (node (lf 10000375941) (lf 3539325) (lf 10000375941) (lf 10000375941)) (node (lf 99517413531813) (lf 927853678659469340) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412634141899923931268) (lf 8781695091172493295628) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7315742763)) (node (node (lf 13624270987) (lf 918841537910636588) (lf 13624270987) (lf 13624270987)) (node (lf 1053944578863022218) (lf 918828887084367916) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 112713566560397) (lf 130853024677926) (lf 112713566560397) (lf 112713566560397)) (lf 7852564565)) (node (node (lf 79724190736521) (lf 6641539514444890226704) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362477613) (lf 954875279510765644) (lf 4362477613) (lf 4362477613)) (node (lf 9003002017000365523092) (lf 8707655926492527198244) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3358995)) (node (node (lf 10671546515) (lf 837753097870065688) (lf 10671546515) (lf 10671546515)) (node (lf 101716973658265) (lf 8560054936911655288840) (lf 101716973658265) (lf 101716973658265)) (node (lf 14765719760) (lf 8560172052492199690288) (lf 14765719760) (lf 14765719760)) (lf 3408201))) (node (node (node (lf 10134610055) (lf 107212048400400) (lf 10134610055) (lf 10134610055)) (node (lf 26940786663461) (lf 774706005648179230) (lf 26940786663461) (lf 26940786663461)) (node (lf 40136939708425) (lf 8781388847497343172622) (lf 40136939708425) (lf 40136939708425)) (lf 8389501005)) (node (node (lf 81000834017446539126980612) (lf 112155286855744) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 7527109350565335220276) (lf 97318390292621) (lf 97318390292621)) (node (lf 100948774286038799349235726) (lf 129754184122416) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 25233784920)) (node (node (lf 1204243) (lf 7379508356586416799760) (lf 1204243) (lf 1204243)) (node (lf 63225878437907) (lf 13959323728) (lf 63225878437907) (lf 63225878437907)) (node (lf 5973385289) (lf 9002776811174164250662) (lf 5973385289) (lf 5973385289)) (lf 3440927)) (node (node (lf 7969822186296669536392) (lf 954846692208443416) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9224227824150620029082) (lf 6493893502061884063756) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925283) (lf 1071960077353467954) (lf 1925283) (lf 1925283)) (lf 3375445)))) (node (node (node (node (lf 1138821) (lf 3342691) (lf 1138821) (lf 1138821)) (node (lf 1279072873654468620) (lf 94562295316508) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 175926223028272) (lf 846767998806310924) (lf 175926223028272) (lf 175926223028272)) (node (lf 16443547813) (lf 1062963873886077008) (lf 16443547813) (lf 16443547813))) (node (node (lf 110511187370119) (lf 13086752796) (lf 110511187370119) (lf 110511187370119)) (node (lf 128105521160359) (lf 7600977379558972555294) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560226109437932765320) (lf 8781695092272004923406) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 131407344877774)) (node (node (lf 87420906365067) (lf 954876376337989667) (lf 87420906365067) (lf 87420906365067)) (node (lf 8707709976289488437388) (lf 927843783054721082) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436416017) (lf 15973449838) (lf 5436416017) (lf 5436416017)) (lf 2056383)) (node (node (lf 83417800140907063963435012) (lf 927820696397660176) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702591025331) (lf 78074452492296) (lf 134702591025331) (lf 134702591025331)) (node (lf 679963) (lf 9002803834970951778346) (lf 679963) (lf 679963)) (lf 3277107))) (node (node (node (lf 2483101701) (lf 3449251) (lf 2483101701) (lf 2483101701)) (node (lf 319523) (lf 927843783054671900) (lf 319523) (lf 319523)) (node (lf 97926681115941660810297348) (lf 1062950676525318156) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 860233)) (node (node (lf 7379454317793767399556) (lf 89620801388574) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 3959791659) (lf 954855485616947240) (lf 3959791659) (lf 3959791659)) (node (lf 8634004080183119200394) (lf 12617809956) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7852679219)) (node (node (lf 44531361898509) (lf 756683904920027152) (lf 44531361898509) (lf 44531361898509)) (node (lf 11142328850567661961230) (lf 954875276826345536) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 1990867) (lf 134156257230956) (lf 1990867) (lf 1990867)) (lf 3178761)) (node (node (lf 1677910035) (lf 7822131139562495524888) (lf 1677910035) (lf 1677910035)) (node (lf 6936804533563976614036) (lf 828752500516749320) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6241820749) (lf 855785096081817648) (lf 6241820749) (lf 6241820749)) (lf 3440961))) (node (node (node (lf 13221666949) (lf 711647908310794256) (lf 13221666949) (lf 13221666949)) (node (lf 8412490009117514285188) (lf 113258019799068) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5302198343) (lf 91268994875406) (lf 5302198343) (lf 5302198343)) (lf 15906726091)) (node (node (lf 15944059559947) (lf 98960341893155) (lf 15944059559947) (lf 15944059559947)) (node (lf 59926672416811) (lf 7527172396562072010796) (lf 59926672416811) (lf 59926672416811)) (node (lf 130306155323533) (lf 12617859114) (lf 130306155323533) (lf 130306155323533)) (lf 134706483601589)) (node (node (lf 114908697059465) (lf 7526983229984559317008) (lf 114908697059465) (lf 114908697059465)) (node (lf 4362477585) (lf 1062965519663857672) (lf 4362477585) (lf 4362477585)) (node (lf 679959) (lf 882808892064038948) (lf 679959) (lf 679959)) (lf 3408153)) (node (node (lf 1261021641035644936) (lf 837753101896597528) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 101716906541208) (lf 8560081958509419560968) (lf 101716906541208) (lf 101716906541208)) (node (lf 106994141370981130044981282) (lf 8707800048277673082928) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162443))) (node (node (node (lf 13356032135) (lf 83567178965016) (lf 13356032135) (lf 13356032135)) (node (lf 57727649128487) (lf 7822230222052832739358) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535120437257) (lf 8560054940210190172174) (lf 44535120437257) (lf 44535120437257)) (lf 130307900154029)) (node (node (lf 112709673787531) (lf 113262784528448) (lf 112709673787531) (lf 112709673787531)) (node (lf 130303739125925) (lf 900818886352961588) (lf 130303739125925) (lf 130303739125925)) (node (lf 113813078204559) (lf 12617924658) (lf 113813078204559) (lf 113813078204559)) (lf 8389615723)) (node (node (lf 10403094675) (lf 810727106085814288) (lf 10403094675) (lf 10403094675)) (node (lf 837768498751226002) (lf 15972810835) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 5973286937) (lf 8560081975002093977638) (lf 5973286937) (lf 5973286937)) (lf 3178789)) (node (node (lf 2080612379) (lf 837756396002066460) (lf 2080612379) (lf 2080612379)) (node (lf 12685099188) (lf 8781289767206029213708) (lf 12685099188) (lf 12685099188)) (node (lf 1876069) (lf 129754990051436) (lf 1876069) (lf 1876069)) (lf 3490133)))) (node (node (node (node (lf 1138823) (lf 3408241) (lf 1138823) (lf 1138823)) (node (lf 10551960965571011592206) (lf 954857684640038940) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 175926223028272) (lf 846770197829599244) (lf 175926223028272) (lf 175926223028272)) (node (lf 16040927463) (lf 1071984267280367720) (lf 16040927463) (lf 16040927463))) (node (node (lf 110510650499205) (lf 112161125400604) (lf 110510650499205) (lf 110510650499205)) (node (lf 101716168319113) (lf 927828392979054622) (lf 101716168319113) (lf 101716168319113)) (node (lf 1663051) (lf 114359142055956) (lf 1663051) (lf 1663051)) (lf 7449944145)) (node (node (lf 113810124972175) (lf 116556554731555) (lf 113810124972175) (lf 113810124972175)) (node (lf 4228259879) (lf 7822320309438543102010) (lf 4228259879) (lf 4228259879)) (node (lf 114912858284177) (lf 134153170223166) (lf 114912858284177) (lf 114912858284177)) (lf 137455464202430)) (node (node (lf 117108257235091) (lf 774702701744455704) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702322573477) (lf 8781289765007005958152) (lf 134702322573477) (lf 134702322573477)) (node (lf 104576584825608356753915930) (lf 936852087995236394) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3424565))) (node (node (node (lf 4630618117) (lf 3187075) (lf 4630618117) (lf 4630618117)) (node (lf 1368227) (lf 112155286831132) (lf 1368227) (lf 1368227)) (node (lf 112713432342661) (lf 1044938477039058956) (lf 112713432342661) (lf 112713432342661)) (lf 128108608430249)) (node (node (lf 5033271307) (lf 927848736225869854) (lf 5033271307) (lf 5033271307)) (node (lf 7181000715) (lf 7822338313941447966760) (lf 7181000715) (lf 7181000715)) (node (lf 100344827939109294114947140) (lf 129753378816036) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16846315699)) (node (node (lf 26939175837705) (lf 79169132396560) (lf 26939175837705) (lf 26939175837705)) (node (lf 401453) (lf 116556554731584) (lf 401453) (lf 401453)) (node (lf 102762974726248130400632900) (lf 828753601907441700) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3391755)) (node (node (lf 2080563219) (lf 774702703086764056) (lf 2080563219) (lf 2080563219)) (node (lf 9002857885867424645268) (lf 8560027915313891016712) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6241755165) (lf 936852088397889584) (lf 6241755165) (lf 6241755165)) (lf 3547567))) (node (node (node (lf 2617319431) (lf 89619861864464) (lf 2617319431) (lf 2617319431)) (node (lf 335911) (lf 7379454321087469649950) (lf 335911) (lf 335911)) (node (lf 13893181639) (lf 12617629710) (lf 13893181639) (lf 13893181639)) (lf 16040943787)) (node (node (lf 42334217674763) (lf 954865381221621818) (lf 42334217674763) (lf 42334217674763)) (node (lf 26941055082509) (lf 7600977387255553949740) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306960629901) (lf 129753781469226) (lf 130306960629901) (lf 130306960629901)) (lf 134706416484532)) (node (node (lf 114910844559501) (lf 756683906530738192) (lf 114910844559501) (lf 114910844559501)) (node (lf 11879678096) (lf 1062965520066510862) (lf 11879678096) (lf 11879678096)) (node (lf 1777863) (lf 1098981674178215972) (lf 1777863) (lf 1777863)) (lf 3375389)) (node (node (lf 1261056275853262856) (lf 954846689523925016) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 11585104751532957909034) (lf 882808890184990728) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1876163) (lf 9003056039848619868208) (lf 1876163) (lf 1876163)) (lf 3457357))) (node (node (node (lf 13745036271621) (lf 900827138058944536) (lf 13745036271621) (lf 13745036271621)) (node (lf 57727112224777) (lf 7527109338470707314718) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135164195684672269221896) (lf 8560081961807954444302) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1067481769849749676)) (node (node (lf 774698310208405636) (lf 116561319460928) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130304007577765) (lf 98964368523316) (lf 130304007577765) (lf 130304007577765)) (node (lf 936862535504150670) (lf 1540280) (lf 936862535504150670) (lf 936862535504150670)) (lf 2056435)) (node (node (lf 1220629) (lf 7822257235954015617040) (lf 1220629) (lf 1220629)) (node (lf 1089973376418857106) (lf 116011228921918) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 14564368537) (lf 846774597621006374) (lf 14564368537) (lf 14564368537)) (lf 3326245)) (node (node (lf 2080595987) (lf 927828389891653660) (lf 2080595987) (lf 2080595987)) (node (lf 4362592315) (lf 12349177868) (lf 4362592315) (lf 4362592315)) (node (lf 7315693605) (lf 1044949475108126800) (lf 7315693605) (lf 7315693605)) (lf 3424599)))) (node (node (node (node (lf 1204363) (lf 3506545) (lf 1204363) (lf 1204363)) (node (lf 86441664369572064459407374) (lf 900818886352863260) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 614467) (lf 846773496364531724) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 9003056050843736145988) (lf 16040911015) (lf 16040911015))) (node (node (lf 92919001391241) (lf 113262784528412) (lf 92919001391241) (lf 92919001391241)) (node (lf 128105521225897) (lf 7527082322370501181480) (lf 128105521225897) (lf 128105521225897)) (node (lf 5302214667) (lf 1098979474081218580) (lf 5302214667) (lf 5302214667)) (lf 7315726385)) (node (node (lf 7600770206283894702214) (lf 5829855753602429288464) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7449485327) (lf 7822347331036307374138) (lf 7449485327) (lf 7449485327)) (node (lf 14027432081) (lf 127557308317776) (lf 14027432081) (lf 14027432081)) (lf 3260675)) (node (node (lf 117110136316053) (lf 900803493189877784) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702859493557) (lf 96766150443016) (lf 134702859493557) (lf 134702859493557)) (node (lf 1810587) (lf 1098981674580869162) (lf 1810587) (lf 1810587)) (lf 3424567))) (node (node (node (lf 9463472261) (lf 3416479) (lf 9463472261) (lf 9463472261)) (node (lf 88255274414894044227608610) (lf 918844280247222300) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 125908377247941) (lf 8560226075896518934540) (lf 125908377247941) (lf 125908377247941)) (lf 1049465172316979368)) (node (node (lf 11476770955) (lf 954870333990141982) (lf 11476770955) (lf 11476770955)) (node (lf 129204227498123) (lf 7379508371979579588652) (lf 129204227498123) (lf 129204227498123)) (node (lf 100344827939107644646129676) (lf 96768163708966) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7852679253)) (node (node (lf 82209907429028706310520840) (lf 954842291477118992) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 4362477585) (lf 927851482723237960) (lf 4362477585) (lf 4362477585)) (node (lf 9003002018649834406084) (lf 8560054952304818077732) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3375377)) (node (node (lf 188423) (lf 774702707113295896) (lf 188423) (lf 188423)) (node (lf 170428463464470) (lf 828753600028393480) (lf 170428463464470) (lf 170428463464470)) (node (lf 14832804045) (lf 1098981674983522352) (lf 14832804045) (lf 14832804045)) (lf 3293509))) (node (node (node (lf 9597689991) (lf 954842291477438480) (lf 9597689991) (lf 9597689991)) (node (lf 126455112851618) (lf 774706001621647390) (lf 126455112851618) (lf 126455112851618)) (node (lf 13893165191) (lf 134149948997646) (lf 13893165191) (lf 13893165191)) (lf 8389501035)) (node (node (lf 42334217707533) (lf 109962102112320) (lf 42334217707533) (lf 42334217707533)) (node (lf 11068532859376786292748) (lf 927836089560449068) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8707854109071898132620) (lf 12617908272) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 206715971502168)) (node (node (lf 7674638247921714299016) (lf 7527046280379342618640) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 3959857203) (lf 1540179) (lf 3959857203) (lf 3959857203)) (node (lf 1728663) (lf 8781587017975575740452) (lf 1728663) (lf 1728663)) (lf 3490077)) (node (node (lf 119307280490633) (lf 7822338305145354944536) (lf 119307280490633) (lf 119307280490633)) (node (lf 105015911211163) (lf 1098981672299167752) (lf 105015911211163) (lf 105015911211163)) (node (lf 1892547) (lf 103366442500146) (lf 1892547) (lf 1892547)) (lf 3440975))) (node (node (node (lf 40134926016521) (lf 107212585271320) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318121824421) (lf 918821190502973470) (lf 97318121824421) (lf 97318121824421)) (node (lf 110514274869385) (lf 855787292823371790) (lf 110514274869385) (lf 110514274869385)) (lf 1957999)) (node (node (lf 918828891648401540) (lf 13087244352) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103915460010125) (lf 7600977391653600460852) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535523156041) (lf 15570763880) (lf 44535523156041) (lf 44535523156041)) (lf 16846250171)) (node (node (lf 46731190509587) (lf 927820693310537744) (lf 46731190509587) (lf 46731190509587)) (node (lf 64324987412501) (lf 127555966140499) (lf 64324987412501) (lf 64324987412501)) (node (lf 761939) (lf 855787294433984550) (lf 761939) (lf 761939)) (lf 3244331)) (node (node (lf 10671579275) (lf 837761893560287260) (lf 10671579275) (lf 10671579275)) (node (lf 4362592287) (lf 127552744914956) (lf 4362592287) (lf 4362592287)) (node (lf 15906709733) (lf 936853188714823742) (lf 15906709733) (lf 15906709733)) (lf 3359067))))) (node (node (node (node (node (lf 90119) (lf 3195235) (lf 90119) (lf 90119)) (node (lf 1279038238836817932) (lf 954855485616750620) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 516127) (lf 7231862344203410636812) (lf 516127) (lf 516127)) (node (lf 15906676933) (lf 1071964476071067716) (lf 15906676933) (lf 15906676933))) (node (node (lf 92918464454791) (lf 102265520603164) (lf 92918464454791) (lf 92918464454791)) (node (lf 97318121824393) (lf 7600959365160463040542) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107132035209) (lf 8781532962685419290638) (lf 128107132035209) (lf 128107132035209)) (lf 909391)) (node (node (lf 5301723147) (lf 954875276826345539) (lf 5301723147) (lf 5301723147)) (node (lf 8707655931444491223180) (lf 954862085371232308) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436465169) (lf 13960183888) (lf 5436465169) (lf 5436465169)) (lf 1711436585663037532)) (node (node (lf 29139004465157) (lf 7822338300747308433424) (lf 29139004465157) (lf 29139004465157)) (node (lf 103916265447603) (lf 846753704886501384) (lf 103916265447603) (lf 103916265447603)) (node (lf 1007711) (lf 8781695105466144456742) (lf 1007711) (lf 1007711)) (lf 3457327))) (node (node (node (lf 1089541) (lf 3375481) (lf 1089541) (lf 1089541)) (node (lf 104464276177038) (lf 102258876825628) (lf 104464276177038) (lf 104464276177038)) (node (lf 46734412161093) (lf 103366442188812) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274537) (lf 9003074071839315427408) (lf 7047274537) (lf 7047274537))) (node (node (lf 7379454313395251101828) (lf 10939760668) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560118005452542083208) (lf 900812289283194920) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15772278987) (lf 93469494558756) (lf 15772278987) (lf 15772278987)) (lf 1657385143260282928)) (node (node (lf 1187857) (lf 7822104113566684741648) (lf 1187857) (lf 1187857)) (node (lf 7449436175) (lf 954873077803057216) (lf 7449436175) (lf 7449436175)) (node (lf 679955) (lf 130857453863016) (lf 679955) (lf 679955)) (lf 3482023)) (node (node (lf 954862087049461892) (lf 711652308303462424) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 134702859460773) (lf 6125057697579801018376) (lf 134702859460773) (lf 134702859460773)) (node (lf 2056347) (lf 7010564485504485965872) (lf 2056347) (lf 2056347)) (lf 3350935))) (node (node (node (lf 11074117765) (lf 3383707) (lf 11074117765) (lf 11074117765)) (node (lf 99517413499013) (lf 954875276826345500) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670170696942895236) (lf 8781713105571002810380) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 109412288176133265261412394)) (node (node (lf 11476885643) (lf 94568939749420) (lf 11476885643) (lf 11476885643)) (node (lf 1417261) (lf 927836086473326636) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 96768432144426) (lf 130306155323589) (lf 130306155323589)) (lf 7852433461)) (node (node (lf 97316511015053) (lf 6862900443329807499280) (lf 97316511015053) (lf 97316511015053)) (node (lf 3288702993) (lf 954876379022393422) (lf 3288702993) (lf 3288702993)) (node (lf 729159) (lf 8781442902787499622436) (lf 729159) (lf 729159)) (lf 3178773)) (node (node (lf 10671546503) (lf 7379535382582227583000) (lf 10671546503) (lf 10671546503)) (node (lf 12416614568) (lf 846773496096096264) (lf 12416614568) (lf 12416614568)) (node (lf 876645) (lf 8707746005082144538672) (lf 876645) (lf 876645)) (lf 3424585))) (node (node (node (lf 11208351879) (lf 107212584484888) (lf 11208351879) (lf 11208351879)) (node (lf 22542605918217) (lf 810734798640676894) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120453641) (lf 846767998940528654) (lf 44535120453641) (lf 44535120453641)) (lf 8389500973)) (node (node (lf 81000834017453136398098442) (lf 112163272884288) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 130304007577771) (lf 7600896326860307644468) (lf 130304007577771) (lf 130304007577771)) (node (lf 100949364644900102929465358) (lf 130853695766576) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 206715971502168)) (node (node (lf 3422724115) (lf 7527082309176361648144) (lf 3422724115) (lf 3422724115)) (node (lf 92487031319405306755432466) (lf 13959422032) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 729173) (lf 828759099599880230) (lf 729173) (lf 729173)) (lf 3473695)) (node (node (lf 972878684850667656) (lf 756691601501437980) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 9224227824150619963546) (lf 846754804666581004) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990851) (lf 104466222612542) (lf 1990851) (lf 1990851)) (lf 3391829)))) (node (node (node (node (lf 1204357) (lf 3359083) (lf 1204357) (lf 1204357)) (node (lf 10478164980977407000588) (lf 900814488306286620) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 175926223028272) (lf 7674593209172499939340) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369543845) (lf 1071971073140834384) (lf 15369543845) (lf 15369543845))) (node (node (lf 110512261111943) (lf 109962102112284) (lf 110512261111943) (lf 110512261111943)) (node (lf 101716705222821) (lf 7822338308443889827870) (lf 101716705222821) (lf 101716705222821)) (node (lf 8560262138234951729288) (lf 93468420816916) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7449976937)) (node (node (lf 113809185431691) (lf 954876376337989699) (lf 113809185431691) (lf 113809185431691)) (node (lf 3288686631) (lf 954865381221597242) (lf 3288686631) (lf 3288686631)) (node (lf 114912858317001) (lf 16376103028) (lf 114912858317001) (lf 114912858317001)) (lf 2023663)) (node (node (lf 83418980840614172431630340) (lf 954842294161932304) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103915996995733) (lf 6051171642093026263048) (lf 103915996995733) (lf 103915996995733)) (node (lf 1007691) (lf 1044936280029069354) (lf 1007691) (lf 1007691)) (lf 3309875))) (node (node (node (lf 4630585349) (lf 3473785) (lf 4630585349) (lf 4630585349)) (node (lf 352291) (lf 954865381221548060) (lf 352291) (lf 352291)) (node (lf 97926681115943859833552900) (lf 855787292689154060) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 860201)) (node (node (lf 1138699) (lf 107212987432990) (lf 1138699) (lf 1138699)) (node (lf 3020251147) (lf 92367298756648) (lf 3020251147) (lf 3020251147)) (node (lf 1679437) (lf 107763145932836) (lf 1679437) (lf 1679437)) (lf 16577896691)) (node (node (lf 26939175854089) (lf 774698303697944592) (lf 26939175854089) (lf 26939175854089)) (node (lf 11142328850567661928462) (lf 112158508154944) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 1728659) (lf 134156391448686) (lf 1728659) (lf 1728659)) (lf 3211529)) (node (node (lf 2080579607) (lf 711652312329994264) (lf 2080579607) (lf 2080579607)) (node (lf 9002857885867424759972) (lf 846766899026231304) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8389369941) (lf 1062950678941237296) (lf 8389369941) (lf 8389369941)) (lf 3473729))) (node (node (node (lf 13221798021) (lf 711647910458277904) (lf 13221798021) (lf 13221798021)) (node (lf 8412526037914533249156) (lf 116556554731548) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6912860231) (lf 93468018163726) (lf 6912860231) (lf 6912860231)) (lf 15906726059)) (node (node (lf 42332338626571) (lf 102265520652346) (lf 42332338626571) (lf 42332338626571)) (node (lf 24741897609229) (lf 7600959372857044434988) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306960629957) (lf 107763548586026) (lf 130306960629957) (lf 130306960629957)) (lf 134705544077493)) (node (node (lf 114910844559503) (lf 7600770206279531741200) (lf 114910844559503) (lf 114910844559503)) (node (lf 97318390276241) (lf 1062926485121818636) (lf 97318390276241) (lf 97318390276241)) (node (lf 581655) (lf 936852087592583204) (lf 581655) (lf 581655)) (lf 3424537)) (node (node (lf 10330573011789929414664) (lf 900803493190172696) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1531963) (lf 8707655911099364409352) (lf 1531963) (lf 1531963)) (node (lf 1892581) (lf 8781587024572645507120) (lf 1892581) (lf 1892581)) (lf 3375437))) (node (node (node (lf 7305658333200028598407) (lf 89620398735384) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727112241161) (lf 810734802667208734) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259970569) (lf 8781415869095107444750) (lf 57729259970569) (lf 57729259970569)) (lf 130307497500845)) (node (node (lf 95117487743109) (lf 116553870213155) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739125901) (lf 918833285130879028) (lf 130303739125901) (lf 130303739125901)) (node (lf 131405532717199) (lf 127555295051826) (lf 131405532717199) (lf 131405532717199)) (lf 8389615675)) (node (node (lf 12013707411) (lf 837748699823554576) (lf 12013707411) (lf 12013707411)) (node (lf 1089973376486105250) (lf 15973638254) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 729113) (lf 8707655927592038826022) (lf 729113) (lf 729113)) (lf 3227941)) (node (node (lf 1946378259) (lf 86865713807388) (lf 1946378259) (lf 1946378259)) (node (lf 12685099180) (lf 90169349013516) (lf 12685099180) (lf 12685099180)) (node (lf 7047258181) (lf 130854501679214) (lf 7047258181) (lf 7047258181)) (lf 3539285)))) (node (node (node (node (lf 1204359) (lf 3441009) (lf 1204359) (lf 1204359)) (node (lf 10551960982613777399830) (lf 94566321848348) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 21475369008) (lf 7674611223571009454092) (lf 21475369008) (lf 21475369008)) (node (lf 16577798375) (lf 1099005865044639848) (lf 16577798375) (lf 16577798375))) (node (node (lf 92919001325701) (lf 112155286855708) (lf 92919001325701) (lf 92919001325701)) (node (lf 128105521160357) (lf 954849990743326750) (lf 128105521160357) (lf 128105521160357)) (node (lf 5302231115) (lf 129752305074196) (lf 5302231115) (lf 5302231115)) (lf 7449944113)) (node (node (lf 113810124955787) (lf 116556554731587) (lf 113810124955787) (lf 113810124955787)) (node (lf 3288653839) (lf 900822188377571386) (lf 3288653839) (lf 3288653839)) (node (lf 14027448465) (lf 114362363281476) (lf 14027448465) (lf 14027448465)) (lf 3162371)) (node (node (lf 117110136283283) (lf 810731499300290584) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702322573461) (lf 90169080578056) (lf 134702322573461) (lf 134702322573461)) (node (lf 1810643) (lf 1044938479052324906) (lf 1810643) (lf 1810643)) (lf 3506485))) (node (node (node (lf 2483200005) (lf 3219847) (lf 2483200005) (lf 2483200005)) (node (lf 1400995) (lf 113254932676636) (lf 1400995) (lf 1400995)) (node (lf 125908377215173) (lf 1062952875548573708) (lf 125908377215173) (lf 125908377215173)) (lf 128108474212521)) (node (node (lf 80396297311661228071944203) (lf 954849988058570782) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 90068884532266470469812234) (lf 918826691282436136) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 100344237589254090412032012) (lf 130852890460196) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 9224480056519836713138)) (node (node (lf 44531361882121) (lf 900799095143366672) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362477609) (lf 7822338331533634011208) (lf 4362477609) (lf 4362477609)) (node (lf 102762089264516544363790356) (lf 8560036937906308562980) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3195149)) (node (node (lf 188435) (lf 7379472332187444281368) (lf 188435) (lf 188435)) (node (lf 4228276263) (lf 8781388844198808289288) (lf 4228276263) (lf 4228276263)) (node (lf 8389369885) (lf 1044938479454978096) (lf 8389369885) (lf 8389369885)) (lf 3178821))) (node (node (node (lf 4764803079) (lf 107212047908880) (lf 4764803079) (lf 4764803079)) (node (lf 319495) (lf 7527028273677414498334) (lf 319495) (lf 319495)) (node (lf 15503794375) (lf 104463134605326) (lf 15503794375) (lf 15503794375)) (lf 16846250155)) (node (node (lf 15944059559941) (lf 954870335869190202) (lf 15944059559941) (lf 15944059559941)) (node (lf 59926672416805) (lf 7822338316140471222316) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854109071898132676) (lf 130853293113386) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 134705476960436)) (node (node (lf 114910844559497) (lf 756683910557270032) (lf 114910844559497) (lf 114910844559497)) (node (lf 11879645328) (lf 14161412144) (lf 11879645328) (lf 11879645328)) (node (lf 2023641) (lf 7231979450987862016036) (lf 2023641) (lf 2023641)) (lf 3391773)) (node (node (lf 1261056275853246472) (lf 83571205734424) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 11585104751532957909018) (lf 936852085713534984) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1876131) (lf 8781713125362212110384) (lf 1876131) (lf 1876131)) (lf 3490125))) (node (node (node (lf 40133852209157) (lf 927848735823216664) (lf 40133852209157) (lf 40133852209157)) (node (lf 57727649128457) (lf 7600896314765679738910) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527523827993837576) (lf 8707655914397899292686) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 130307833036972)) (node (node (lf 918813498284261508) (lf 8322023459) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103915728511117) (lf 7527172400960118521908) (lf 103915728511117) (lf 103915728511117)) (node (lf 1071971074416656526) (lf 12752191550) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 2056427)) (node (node (lf 15944596496403) (lf 837748703850086416) (lf 15944596496403) (lf 15944596496403)) (node (lf 1482805) (lf 129754720993363) (lf 1482805) (lf 1482805)) (node (lf 1777865) (lf 103366442401830) (lf 1777865) (lf 1777865)) (lf 3424553)) (node (node (lf 2080595979) (lf 954849988058529820) (lf 2080595979) (lf 2080595979)) (node (lf 4362592315) (lf 12617613324) (lf 4362592315) (lf 4362592315)) (node (lf 7852564549) (lf 1062977067757174888) (lf 7852564549) (lf 7852564549)) (lf 3473751)))) (node (node (node (node (lf 1335435) (lf 3539313) (lf 1335435) (lf 1335435)) (node (lf 105014032031887) (lf 918833285130780700) (lf 105014032031887) (lf 105014032031887)) (node (lf 1614019) (lf 7674638245168773726220) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 8707908152260916215888) (lf 16577781927) (lf 16577781927))) (node (node (lf 110511187435657) (lf 116559171977244) (lf 110511187435657) (lf 110511187435657)) (node (lf 128104984289417) (lf 7822230227550390878248) (lf 128104984289417) (lf 128104984289417)) (node (lf 99740291179273090748661770) (lf 936852086518841364) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7315529777)) (node (node (lf 927820697673220230) (lf 6346364587667236257808) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 4228210727) (lf 927843786141843514) (lf 4228210727) (lf 4228210727)) (node (lf 14027399313) (lf 129756331606096) (lf 14027399313) (lf 14027399313)) (lf 3285391)) (node (node (lf 117110136283269) (lf 918817891967795224) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973625493) (lf 12349145096) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728715) (lf 8560226092389193351210) (lf 1728715) (lf 1728715)) (lf 3359035))) (node (node (node (lf 10000343173) (lf 3441021) (lf 10000343173) (lf 10000343173)) (node (lf 88255274378863047984037892) (lf 927851479636181020) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111747289221) (lf 8707800028486463782924) (lf 117111747289221) (lf 117111747289221)) (lf 128108541313192)) (node (node (lf 13624254603) (lf 86869740380190) (lf 13624254603) (lf 13624254603)) (node (lf 837764100167843978) (lf 810742499248603180) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 100344827939109294114897932) (lf 12349390886) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 8389566565)) (node (node (lf 10035389090457605750796) (lf 79173158928400) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 532529) (lf 954873080487510088) (lf 532529) (lf 532529)) (node (lf 8117540287063797563540) (lf 846773497975144484) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3440913)) (node (node (lf 10268893331) (lf 810731500105793560) (lf 10268893331) (lf 10268893331)) (node (lf 170427658059798) (lf 846767998537875464) (lf 170427658059798) (lf 170427658059798)) (node (lf 778319) (lf 8707718983484380266544) (lf 778319) (lf 778319)) (lf 3342661))) (node (node (node (lf 10134560903) (lf 954870333050617872) (lf 10134560903) (lf 10134560903)) (node (lf 1035920284480454790) (lf 7379472335485979164702) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8486430125394151096454) (lf 6125057700878335901710) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7315742797)) (node (node (lf 42334217805837) (lf 109964249595968) (lf 42334217805837) (lf 42334217805837)) (node (lf 11068532859376786243596) (lf 954857687324721196) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8707854109071898083468) (lf 104465416306736) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 25233883240)) (node (node (lf 936845489248256140) (lf 774698309066784784) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 3959840787) (lf 1728700) (lf 3959840787) (lf 3959840787)) (node (lf 1630359) (lf 8781695104366632828964) (lf 1630359) (lf 1630359)) (lf 3522845)) (node (node (lf 828746454143238280) (lf 918817895189413912) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 138001528610987) (lf 78074720927756) (lf 138001528610987) (lf 138001528610987)) (node (lf 1892515) (lf 855787295239290930) (lf 1892515) (lf 1892515)) (lf 3457359))) (node (node (node (lf 40134926082057) (lf 89620801110044) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716168335525) (lf 927828389891932190) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912455614601) (lf 882808890587643918) (lf 114912455614601) (lf 114912455614601)) (lf 7449960527)) (node (node (lf 1171471) (lf 954873077803057219) (lf 1171471) (lf 1171471)) (node (lf 130303739076749) (lf 7822338320538517733428) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465229) (lf 15839199340) (lf 5436465229) (lf 5436465229)) (lf 14020088513050675347548)) (node (node (lf 15944596496389) (lf 954842291477413904) (lf 15944596496389) (lf 15944596496389)) (node (lf 64324987297813) (lf 127557510332520) (lf 64324987297813) (lf 64324987297813)) (node (lf 761931) (lf 882808892198256678) (lf 761931) (lf 761931)) (lf 3375405)) (node (node (lf 12550660251) (lf 92363272028188) (lf 12550660251) (lf 12550660251)) (node (lf 4362592287) (lf 129751768203276) (lf 4362592287) (lf 4362592287)) (node (lf 16443580645) (lf 1044939579771912254) (lf 16443580645) (lf 16443580645)) (lf 3490139))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3260771) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10478164980977407000588) (lf 92367298560028) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12819325087) (lf 8707601870102859120652) (lf 12819325087) (lf 12819325087)) (node (lf 15906676901) (lf 1098986073835339844) (lf 15906676901) (lf 15906676901))) (node (node (lf 110510650499207) (lf 102259078152220) (lf 110510650499207) (lf 110510650499207)) (node (lf 128104984289447) (lf 7822320294045380313118) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560262142083443769540) (lf 8781587005880947834894) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16040943823)) (node (node (lf 43432789794823) (lf 954875284275494988) (lf 43432789794823) (lf 43432789794823)) (node (lf 8707709976289488486540) (lf 900822184887844922) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436448841) (lf 15570796648) (lf 5436448841) (lf 5436448841)) (lf 2056439)) (node (node (lf 46731190509573) (lf 918813497142902800) (lf 46731190509573) (lf 46731190509573)) (node (lf 101716973740197) (lf 7231754255613330292744) (lf 101716973740197) (lf 101716973740197)) (node (lf 680011) (lf 9003083055948826001446) (lf 680011) (lf 680011)) (lf 3162419))) (node (node (node (lf 872488965) (lf 3408249) (lf 872488965) (lf 872488965)) (node (lf 855771350710796430) (lf 900822184887795740) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 55530505183301) (lf 936849886958714892) (lf 55530505183301) (lf 55530505183301)) (node (lf 860261) (lf 8781713156148537688168) (lf 860261) (lf 860261))) (node (node (lf 7379454317793297612932) (lf 8322048028) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8560118009301034123400) (lf 918826688061112360) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 13893197963) (lf 96768029491236) (lf 13893197963) (lf 13893197963)) (lf 1657385142991847472)) (node (node (lf 9346855575561) (lf 684626316519211024) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228177935) (lf 109959484866624) (lf 4228177935) (lf 4228177935)) (node (lf 1745107) (lf 134155988795496) (lf 1745107) (lf 1745107)) (lf 3514795)) (node (node (lf 954862087250813060) (lf 7379409281792660979736) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 134702859460757) (lf 6272631650169745866760) (lf 134702859460757) (lf 134702859460757)) (node (lf 1126020867216195738) (lf 8707664940288851722288) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 3375425))) (node (node (node (lf 13221601413) (lf 89619861569552) (lf 13221601413) (lf 13221601413)) (node (lf 6641602578041397330052) (lf 112158508154908) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412670172895966150788) (lf 846758103335731214) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16040960235)) (node (node (lf 13624500363) (lf 107213927448620) (lf 13624500363) (lf 13624500363)) (node (lf 26941055131685) (lf 954857684640202796) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724033677) (lf 97867943788586) (lf 114912724033677) (lf 114912724033677)) (lf 68727329169461)) (node (node (lf 114908697059469) (lf 711647910256951312) (lf 114908697059469) (lf 114908697059469)) (node (lf 4362477609) (lf 101164197240840) (lf 4362477609) (lf 4362477609)) (node (lf 729111) (lf 9002803831672416895012) (lf 729111) (lf 729111)) (lf 3277077)) (node (node (lf 711652314142883974) (lf 7527109335172172431384) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12416614552) (lf 7231916385199915925512) (lf 12416614552) (lf 12416614552)) (node (lf 942181) (lf 9002893910262034235440) (lf 942181) (lf 942181)) (lf 3457353))) (node (node (node (lf 13355835527) (lf 878288798956634136) (lf 13355835527) (lf 13355835527)) (node (lf 57727112241189) (lf 7379508364282998194206) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259986953) (lf 846770197963816974) (lf 57729259986953) (lf 57729259986953)) (lf 7315497005)) (node (node (lf 81000834017453136398098436) (lf 113260637044800) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 103915460059301) (lf 7822257255745224917044) (lf 103915460059301) (lf 103915460059301)) (node (lf 100949364644900102929432590) (lf 134152230699056) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2056315)) (node (node (lf 82814444134824463330082835) (lf 7600869285471334072336) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 102816485367955) (lf 15570985064) (lf 102816485367955) (lf 102816485367955)) (node (lf 5973385241) (lf 846773498109362214) (lf 5973385241) (lf 5973385241)) (lf 3490079)) (node (node (lf 972878684850651272) (lf 774706000279355420) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 9224227823600260169882) (lf 7674485122781442850828) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990819) (lf 107764757495876) (lf 1990819) (lf 1990819)) (lf 3424597)))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (node (lf 1279072873654419468) (lf 918828887084204060) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 21475369022) (lf 8560036924712169029644) (lf 21475369022) (lf 21475369022)) (node (lf 7047274535) (lf 1098992670905106512) (lf 7047274535) (lf 7047274535))) (node (node (lf 84122371432581) (lf 109964249595932) (lf 84122371432581) (lf 84122371432581)) (node (lf 97318121808009) (lf 918821193724297246) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560262142083443769480) (lf 12349243412) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7449976913)) (node (node (lf 87420906365063) (lf 954876383787122766) (lf 87420906365063) (lf 87420906365063)) (node (lf 3288686607) (lf 102262903406650) (lf 3288686607) (lf 3288686607)) (node (lf 14027448525) (lf 114361960628286) (lf 14027448525) (lf 14027448525)) (lf 2023615)) (node (node (lf 83418980840616371454885892) (lf 711652306021744664) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 134702859460787) (lf 6493893499862860808200) (lf 134702859460787) (lf 134702859460787)) (node (lf 614427) (lf 1062950678538584106) (lf 614427) (lf 614427)) (lf 3326259))) (node (node (node (lf 1409392645) (lf 3506553) (lf 1409392645) (lf 1409392645)) (node (lf 417827) (lf 102262903357468) (lf 417827) (lf 417827)) (node (lf 117111747322053) (lf 882808890453426188) (lf 117111747322053) (lf 117111747322053)) (lf 7047028777)) (node (node (lf 1006739467) (lf 900806791725080606) (lf 1006739467) (lf 1006739467)) (node (lf 3959775243) (lf 7822320299542938452008) (lf 3959775243) (lf 3959775243)) (node (lf 44535388872717) (lf 114360215797796) (lf 44535388872717) (lf 44535388872717)) (lf 16443662515)) (node (node (lf 44531361898505) (lf 810727101253779472) (lf 44531361898505) (lf 44531361898505)) (node (lf 1450033) (lf 954876376337989696) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 6272640672762163413028) (lf 1744981) (lf 1744981)) (lf 3293449)) (node (node (lf 1677910023) (lf 756688304577249304) (lf 1677910023) (lf 1677910023)) (node (lf 9002839869819446395028) (lf 7010501413119470108680) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6241820701) (lf 855787295105073200) (lf 6241820701) (lf 6241820701)) (lf 3506497))) (node (node (node (lf 7231862348606289805445) (lf 878288798419763216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8412526040113556504708) (lf 6346436652957855711262) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5302181895) (lf 96766553096206) (lf 5302181895) (lf 5302181895)) (lf 16846282987)) (node (node (lf 24740957888523) (lf 107214866481210) (lf 24740957888523) (lf 24740957888523)) (node (lf 59926403964965) (lf 7822320301741961707564) (lf 59926403964965) (lf 59926403964965)) (node (lf 121509793800333) (lf 114360618450986) (lf 121509793800333) (lf 121509793800333)) (lf 134706416615636)) (node (node (lf 97316510998665) (lf 7822131135164449013776) (lf 97316510998665) (lf 97316510998665)) (node (lf 97318323159184) (lf 1062965519932293132) (lf 97318323159184) (lf 97318323159184)) (node (lf 12617996333166321254422) (lf 1044938478649671716) (lf 12617996333166321254422) (lf 12617996333166321254422)) (lf 3490073)) (node (node (lf 1261056275853262868) (lf 918817891968090136) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 34638576115755) (lf 8781442887394336833544) (lf 34638576115755) (lf 34638576115755)) (node (lf 1925349) (lf 8707908134668730171440) (lf 1925349) (lf 1925349)) (lf 3391821))) (node (node (node (lf 1122313) (lf 83567380529176) (lf 1122313) (lf 1122313)) (node (lf 26940786647049) (lf 837756396404949022) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729796874249) (lf 846773496498749454) (lf 57729796874249) (lf 57729796874249)) (lf 130307833233612)) (node (node (lf 112709673787525) (lf 116559171977280) (lf 112709673787525) (lf 112709673787525)) (node (lf 103915728511141) (lf 927840484519837748) (lf 103915728511141) (lf 103915728511141)) (node (lf 131405532684431) (lf 129754318340146) (lf 131405532684431) (lf 131405532684431)) (lf 8255332411)) (node (node (lf 12013723795) (lf 7379535378184181071888) (lf 12013723795) (lf 12013723795)) (node (lf 1089970077883973778) (lf 101166076289060) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1777877) (lf 8781442903887011250214) (lf 1777877) (lf 1777877)) (lf 3260709)) (node (node (lf 1946378251) (lf 900806791724777500) (lf 1946378251) (lf 1946378251)) (node (lf 12685050028) (lf 93467883945996) (lf 12685050028) (lf 12685050028)) (node (lf 7047258149) (lf 134153036562548) (lf 7047258149) (lf 7047258149)) (lf 3359063)))) (node (node (node (node (lf 1335431) (lf 3457393) (lf 1335431) (lf 1335431)) (node (lf 10551960982613777399822) (lf 837768490630152220) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 565315) (lf 8560054939110678544396) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 1071986466303623276) (lf 15638257863) (lf 15638257863))) (node (node (lf 110511187370117) (lf 112163272884252) (lf 110511187370117) (lf 110511187370117)) (node (lf 128104447385737) (lf 774711499179786280) (lf 128104447385737) (lf 128104447385737)) (node (lf 7181279307) (lf 846773496901402644) (lf 7181279307) (lf 7181279307)) (lf 7449747505)) (node (node (lf 113810124955783) (lf 116561319788628) (lf 113810124955783) (lf 113810124955783)) (node (lf 7449485351) (lf 7822338323837052616762) (lf 7449485351) (lf 7449485351)) (node (lf 14027432137) (lf 129755526299716) (lf 14027432137) (lf 14027432137)) (lf 3195139)) (node (node (lf 99516071190661) (lf 837753097467166744) (lf 99516071190661) (lf 99516071190661)) (node (lf 103916265447589) (lf 91268592222216) (lf 103916265447589) (lf 103916265447589)) (node (lf 1810635) (lf 1062952877561839658) (lf 1810635) (lf 1810635)) (lf 3359031))) (node (node (node (lf 4630683653) (lf 3375485) (lf 4630683653) (lf 4630683653)) (node (lf 1466531) (lf 116553870213148) (lf 1466531) (lf 1466531)) (node (lf 117111478853765) (lf 1071960074803331084) (lf 117111478853765) (lf 117111478853765)) (lf 128108541542600)) (node (node (lf 9597722763) (lf 954852741804097566) (lf 9597722763) (lf 9597722763)) (node (lf 102815948431499) (lf 954855488301465640) (lf 102815948431499) (lf 102815948431499)) (node (lf 100344827885064449117683724) (lf 134151425392676) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 2007157)) (node (node (lf 44533509398541) (lf 918813493921284112) (lf 44533509398541) (lf 44533509398541)) (node (lf 3288670225) (lf 918844283468480584) (lf 3288670225) (lf 3288670225)) (node (lf 102762974726248130400632852) (lf 6494019616045590200356) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3244301)) (node (node (lf 2080563207) (lf 7527046284777389129752) (lf 2080563207) (lf 2080563207)) (node (lf 4228276247) (lf 6272640657369000624136) (lf 4228276247) (lf 4228276247)) (node (lf 1810645) (lf 1062952877964492848) (lf 1810645) (lf 1810645)) (lf 3227973))) (node (node (node (lf 4764852231) (lf 954842291477176336) (lf 4764852231) (lf 4764852231)) (node (lf 843815) (lf 7822176178857304195102) (lf 843815) (lf 843815)) (node (lf 13490512007) (lf 127552879132686) (lf 13490512007) (lf 13490512007)) (lf 15772246187)) (node (node (lf 24740957921293) (lf 102265521143866) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926672416781) (lf 918828890305691692) (lf 59926672416781) (lf 59926672416781)) (node (lf 8117504253868195217548) (lf 134151828045866) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2023667)) (node (node (lf 792713258540826760) (lf 774698305040252944) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 97318323159184) (lf 1507411) (lf 97318323159184) (lf 97318323159184)) (node (lf 1777815) (lf 8781532974780047196196) (lf 1777815) (lf 1777815)) (lf 3440925)) (node (node (lf 84122774184073) (lf 7822320290746845429784) (lf 84122774184073) (lf 84122774184073)) (node (lf 11585104751532957843482) (lf 1044938476770623496) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1925351) (lf 9003074054247129382960) (lf 1925351) (lf 1925351)) (lf 3359055))) (node (node (node (lf 22541666230281) (lf 954852741401444376) (lf 22541666230281) (lf 22541666230281)) (node (lf 10920940892388331929608) (lf 837756400431480862) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 99135754527527676485877768) (lf 846774596010393614) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1067481769849749676)) (node (node (lf 918828891648401546) (lf 10939760704) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 130304812916909) (lf 7822320306140008218676) (lf 130304812916909) (lf 130304812916909)) (node (lf 1071970524325265550) (lf 13154844740) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 2056379)) (node (node (lf 46730922074131) (lf 900799095143661584) (lf 46730922074131) (lf 46730922074131)) (node (lf 29140480991253) (lf 116011631607876) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777817) (lf 936849888703545382) (lf 1777817) (lf 1777817)) (lf 3457321)) (node (node (lf 3959676955) (lf 86869740339228) (lf 3959676955) (lf 3959676955)) (node (lf 35738356244511) (lf 107761535320076) (lf 35738356244511) (lf 35738356244511)) (node (lf 7852564517) (lf 1099005864776204392) (lf 7852564517) (lf 7852564517)) (lf 3490135)))) (node (node (node (node (lf 1597579) (lf 3178869) (lf 1597579) (lf 1597579)) (node (lf 87421510402190) (lf 927840484519739420) (lf 87421510402190) (lf 87421510402190)) (node (lf 1630403) (lf 8560081960708442816524) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 8781695128555888640080) (lf 15503777959) (lf 15503777959))) (node (node (lf 110512261177481) (lf 116553870237724) (lf 110512261177481) (lf 110512261177481)) (node (lf 128105521160329) (lf 810740300225347624) (lf 128105521160329) (lf 128105521160329)) (node (lf 13893214411) (lf 1044938477575929876) (lf 13893214411) (lf 13893214411)) (lf 7047094321)) (node (node (lf 927828394321764490) (lf 6862873421732043227152) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 2886000655) (lf 954865383906115642) (lf 2886000655) (lf 2886000655)) (node (lf 941365585509941392) (lf 130855843250256) (lf 941365585509941392) (lf 941365585509941392)) (lf 3293443)) (node (node (lf 810731505810817156) (lf 927825091356753944) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702591025317) (lf 12617580552) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728667) (lf 8781587021274110623786) (lf 1728667) (lf 1728667)) (lf 3391803))) (node (node (node (lf 11074084997) (lf 3473789) (lf 11074084997) (lf 11074084997)) (node (lf 88255274414891845003001860) (lf 954873077803057180) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670172896167502018) (lf 8781587004781436207116) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 128108407095464)) (node (node (lf 10403045515) (lf 107212987924510) (lf 10403045515) (lf 10403045515)) (node (lf 1053944578930204834) (lf 7379535393577343860780) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 114912724082885) (lf 12617826342) (lf 114912724082885) (lf 114912724082885)) (lf 8389566549)) (node (node (lf 10035389090457605750792) (lf 6198817656675055681552) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 401425) (lf 7822347340931912024140) (lf 401425) (lf 401425)) (node (lf 9003002018649834406036) (lf 7010555471708161441828) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3457297)) (node (node (lf 10671562903) (lf 7822230218754297856024) (lf 10671562903) (lf 10671562903)) (node (lf 170428463366166) (lf 8560036922513145774088) (lf 170428463366166) (lf 170428463366166)) (node (lf 778271) (lf 9002866888664269963312) (lf 778271) (lf 778271)) (lf 3293511))) (node (node (node (lf 11208302727) (lf 79173158985744) (lf 11208302727) (lf 11208302727)) (node (lf 126455045701766) (lf 7527046288075924013086) (lf 126455045701766) (lf 126455045701766)) (node (lf 1646665) (lf 7010501416418004992014) (lf 1646665) (lf 1646665)) (lf 8389501029)) (node (node (lf 80999653353768227677749252) (lf 112155286831139) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292645) (lf 837768491032854580) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 107763951239216) (lf 1695823) (lf 1695823)) (lf 25233883224)) (node (node (lf 936845489248256136) (lf 6862999522521609830416) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 7718002739) (lf 12751364158) (lf 7718002739) (lf 7718002739)) (node (lf 2023575) (lf 846770199574429734) (lf 2023575) (lf 2023575)) (lf 3359007)) (node (node (lf 972861642219094152) (lf 7822347312344609701912) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 7010609527555859234970) (lf 6051171644292049518604) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990891) (lf 936852088532107314) (lf 1990891) (lf 1990891)) (lf 3490127))) (node (node (node (lf 79791760605864921497911300) (lf 107212987154460) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 92919941079177) (lf 954849988058808350) (lf 92919941079177) (lf 92919941079177)) (node (lf 119311039013061) (lf 936852086116188174) (lf 119311039013061) (lf 119311039013061)) (lf 909419)) (node (node (lf 2080514063) (lf 954873085252239432) (lf 2080514063) (lf 2080514063)) (node (lf 130304812884109) (lf 918833288352202804) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535523155985) (lf 16376070260) (lf 44535523155985) (lf 44535523155985)) (lf 1711436586065756268)) (node (node (lf 29139004497941) (lf 79173159223312) (lf 29139004497941) (lf 29139004497941)) (node (lf 1387137825643986964) (lf 5239505895649074839560) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1007709) (lf 936852087726800934) (lf 1007709) (lf 1007709)) (lf 3391789)) (node (node (lf 12550627475) (lf 900812289282998300) (lf 12550627475) (lf 12550627475)) (node (lf 516155) (lf 134149814779916) (lf 516155) (lf 516155)) (node (lf 15638241477) (lf 1098982775300456510) (lf 15638241477) (lf 15638241477)) (lf 3318163))))) (node (node (node (node (node (lf 1106053) (lf 3309923) (lf 1106053) (lf 1106053)) (node (lf 1279072873654468628) (lf 837764092583575580) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 12819316894) (lf 8781388846397831544844) (lf 12819316894) (lf 12819316894)) (node (lf 16443547845) (lf 1044949475376562256) (lf 16443547845) (lf 16443547845))) (node (node (lf 92919001325703) (lf 107214866432028) (lf 92919001325703) (lf 92919001325703)) (node (lf 101716168335497) (lf 900806795214782494) (lf 101716168335497) (lf 101716168335497)) (node (lf 7969930299079227113608) (lf 9002947934765865107470) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16040911055)) (node (node (lf 5301854223) (lf 112163273277516) (lf 5301854223) (lf 5301854223)) (node (lf 8707709974640019669132) (lf 918836583665762362) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436448785) (lf 15839232108) (lf 5436448785) (lf 5436448785)) (lf 2056431)) (node (node (lf 46732801187861) (lf 7822347307946563190800) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973740181) (lf 8559919828922833928200) (lf 101716973740181) (lf 101716973740181)) (node (lf 1007699) (lf 846773498377797674) (lf 1007699) (lf 1007699)) (lf 3227955))) (node (node (node (lf 1409359877) (lf 3424633) (lf 1409359877) (lf 1409359877)) (node (lf 303139) (lf 918836583665713180) (lf 303139) (lf 303139)) (node (lf 97926681079912863791333380) (lf 1044936278015803404) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7047258185)) (node (node (lf 7379454317793767399558) (lf 13087244316) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8560118009301034107016) (lf 927833887450071080) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15772246155) (lf 12349374500) (lf 15772246155) (lf 15772246155)) (lf 1657384043480219696)) (node (node (lf 26939175854093) (lf 711647907975233552) (lf 26939175854093) (lf 26939175854093)) (node (lf 7449403407) (lf 927853678659469376) (lf 7449403407) (lf 7449403407)) (node (lf 1728707) (lf 130857722298476) (lf 1728707) (lf 1728707)) (lf 3547567)) (node (node (lf 1237015) (lf 7526983234382605828120) (lf 1237015) (lf 1237015)) (node (lf 134702322458773) (lf 6493992579054663139336) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810525) (lf 103366442483760) (lf 1810525) (lf 1810525)) (lf 3408193))) (node (node (node (lf 11074183301) (lf 107212047613968) (lf 11074183301) (lf 11074183301)) (node (lf 8412526040113757855906) (lf 954876376337989660) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1630279) (lf 90169483231246) (lf 1630279) (lf 1630279)) (lf 16846266603)) (node (node (lf 1155085) (lf 837768491234181172) (lf 1155085) (lf 1155085)) (node (lf 26941055131661) (lf 94566322012204) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306960662733) (lf 12349423658) (lf 130306960662733) (lf 130306960662733)) (lf 112434676543674628493180980)) (node (node (lf 97316511015049) (lf 7379409277394614468624) (lf 97316511015049) (lf 97316511015049)) (node (lf 3288670225) (lf 116011094310920) (lf 3288670225) (lf 3288670225)) (node (lf 680007) (lf 1044936279626416164) (lf 680007) (lf 680007)) (lf 3375385)) (node (node (lf 1253401) (lf 7822257240352062128152) (lf 1253401) (lf 1253401)) (node (lf 12416516248) (lf 7674638242969750470664) (lf 12416516248) (lf 12416516248)) (node (lf 942187) (lf 8560226095687728234544) (lf 942187) (lf 942187)) (lf 3490121))) (node (node (node (lf 11208417415) (lf 878304192119652376) (lf 11208417415) (lf 11208417415)) (node (lf 26940786663433) (lf 7527082316872943042590) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729796874309) (lf 7674611224670521081870) (lf 57729796874309) (lf 57729796874309)) (lf 68726792233005)) (node (node (lf 95117487743115) (lf 113254932701248) (lf 95117487743115) (lf 95117487743115)) (node (lf 95119232770189) (lf 837768495059386420) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405666967695) (lf 12349489202) (lf 131405666967695) (lf 131405666967695)) (lf 8389615731)) (node (node (lf 10134659219) (lf 7822230214356251344912) (lf 10134659219) (lf 10134659219)) (node (lf 133603213615283) (lf 15839420524) (lf 133603213615283) (lf 133603213615283)) (node (lf 729161) (lf 7010555472807673069606) (lf 729161) (lf 729161)) (lf 3522847)) (node (node (lf 1269787) (lf 810734797835190300) (lf 1269787) (lf 1269787)) (node (lf 103916399665325) (lf 8559928838321111941132) (lf 103916399665325) (lf 103916399665325)) (node (lf 8929278100447367282850) (lf 127555966795880) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473749)))) (node (node (node (node (lf 1597573) (lf 3375473) (lf 1597573) (lf 1597573)) (node (lf 1302559) (lf 927836086473162780) (lf 1302559) (lf 1302559)) (node (lf 175926223028272) (lf 8707610877302113878028) (lf 175926223028272) (lf 175926223028272)) (node (lf 6912794663) (lf 1062977068025610344) (lf 6912794663) (lf 6912794663))) (node (node (lf 92918464454789) (lf 112155286593564) (lf 92918464454789) (lf 92918464454789)) (node (lf 128104984289445) (lf 7822347315643144585246) (lf 128104984289445) (lf 128104984289445)) (node (lf 8560262142083443753096) (lf 12617678868) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 7449976881)) (node (node (lf 113809185431687) (lf 113262784905294) (lf 113809185431687) (lf 113809185431687)) (node (lf 7449485355) (lf 7527172404258653405242) (lf 7449485355) (lf 7449485355)) (node (lf 14027448521) (lf 127556100358206) (lf 14027448521) (lf 14027448521)) (lf 1958079)) (node (node (lf 99516071190675) (lf 756688302966538264) (lf 99516071190675) (lf 99516071190675)) (node (lf 99517816152213) (lf 846754804398145544) (lf 99517816152213) (lf 99517816152213)) (node (lf 1007643) (lf 855787294702420010) (lf 1007643) (lf 1007643)) (lf 3391797))) (node (node (node (lf 2483134469) (lf 3539321) (lf 2483134469) (lf 2483134469)) (node (lf 1351843) (lf 109955995140124) (lf 1351843) (lf 1351843)) (node (lf 125907840344261) (lf 936852085981970444) (lf 125907840344261) (lf 125907840344261)) (lf 7047028777)) (node (node (lf 2885787659) (lf 918841536971112478) (lf 2885787659) (lf 2885787659)) (node (lf 7181131819) (lf 900812292772921384) (lf 7181131819) (lf 7181131819)) (node (lf 59928551661581) (lf 127554355527716) (lf 59928551661581) (lf 59928551661581)) (lf 16577880243)) (node (node (lf 44533509398543) (lf 837748699420655632) (lf 44533509398543) (lf 44533509398543)) (node (lf 4362477613) (lf 113258019799104) (lf 4362477613) (lf 4362477613)) (node (lf 64327135043605) (lf 6494001601647080685604) (lf 64327135043605) (lf 64327135043605)) (lf 3326217)) (node (node (lf 204823) (lf 756688308603781144) (lf 204823) (lf 204823)) (node (lf 9002857884217955877012) (lf 7231862342004387381256) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8389369933) (lf 882808892869345328) (lf 8389369933) (lf 8389369933)) (lf 3522881))) (node (node (node (lf 1006706695) (lf 878304191582781456) (lf 1006706695) (lf 1006706695)) (node (lf 1368103) (lf 756691603112132638) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 12349194254) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040943819)) (node (node (lf 42333143932939) (lf 927848738104918074) (lf 42333143932939) (lf 42333143932939)) (node (lf 59926403964941) (lf 900814491796176940) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886822541) (lf 127554758180906) (lf 130305886822541) (lf 130305886822541)) (lf 134706416615604)) (node (node (lf 114908697043081) (lf 711647914283483152) (lf 114908697043081) (lf 114908697043081)) (node (lf 11879678120) (lf 14161133582) (lf 11879678120) (lf 11879678120)) (node (lf 1777875) (lf 1062952877159186468) (lf 1777875) (lf 1777875)) (lf 3522841)) (node (node (lf 10330573011789929414664) (lf 927825091357048856) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11584834533905444192282) (lf 1044936277747367944) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1990885) (lf 8781695110963702595632) (lf 1990885) (lf 1990885)) (lf 3440973))) (node (node (node (lf 13745036271623) (lf 107212584779800) (lf 13745036271623) (lf 13745036271623)) (node (lf 57727649128485) (lf 7379535385880762466334) (lf 57727649128485) (lf 57727649128485)) (node (lf 99135754527527676485877828) (lf 7674638246268285353998) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 130307833233580)) (node (node (lf 112711552868493) (lf 116553870237760) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390243469) (lf 954862082686713908) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071971074416656582) (lf 134152364916786) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 8255266875)) (node (node (lf 7748434236364146507923) (lf 7527109330774125920272) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8929061900174174208146) (lf 950373882396278832) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14564368585) (lf 9002803832771928522790) (lf 14564368585) (lf 14564368585)) (lf 3309861)) (node (node (lf 3959660571) (lf 918821190502694940) (lf 3959660571) (lf 3959660571)) (node (lf 1564735) (lf 96766418878476) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 936853188446388286) (lf 7315693637) (lf 7315693637)) (lf 3408215)))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 10551960982613777367054) (lf 98960341893148) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 581699) (lf 828759097855049740) (lf 581699) (lf 581699)) (node (lf 15638257831) (lf 8560226106682844512324) (lf 15638257831) (lf 15638257831))) (node (node (lf 110512261111941) (lf 113254932701212) (lf 110512261111941) (lf 110512261111941)) (node (lf 101716705222793) (lf 810740296198815784) (lf 101716705222793) (lf 101716705222793)) (node (lf 7181295691) (lf 7010555462912068419604) (lf 7181295691) (lf 7181295691)) (lf 7315726417)) (node (node (lf 711647915559436422) (lf 684626310076760080) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 4228259855) (lf 918836586887086138) (lf 4228259855) (lf 4228259855)) (node (lf 114912724066449) (lf 134153572876356) (lf 114912724066449) (lf 114912724066449)) (lf 3227907)) (node (node (lf 117108257235077) (lf 83567178907672) (lf 117108257235077) (lf 117108257235077)) (node (lf 103916265447573) (lf 93467615510536) (lf 103916265447573) (lf 103916265447573)) (node (lf 2056413) (lf 1071960076816597034) (lf 2056413) (lf 2056413)) (lf 3408183))) (node (node (node (lf 4630814725) (lf 3391869) (lf 4630814725) (lf 4630814725)) (node (lf 1351717) (lf 8322023452) (lf 1351717) (lf 1351717)) (node (lf 125907571875973) (lf 7674728317161321299980) (lf 125907571875973) (lf 125907571875973)) (lf 128108541542568)) (node (node (lf 10403029131) (lf 954849988058832926) (lf 10403029131) (lf 10403029131)) (node (lf 129205167038635) (lf 810742495222071340) (lf 129205167038635) (lf 129205167038635)) (node (lf 100344827939109294114947084) (lf 93469628776486) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 8389566579)) (node (node (lf 44533509398537) (lf 927820693310242832) (lf 44533509398537) (lf 44533509398537)) (node (lf 401449) (lf 7822347338732888768584) (lf 401449) (lf 401449)) (node (lf 134704470204565) (lf 846770199440212004) (lf 134704470204565) (lf 134704470204565)) (lf 3260685)) (node (node (lf 253975) (lf 7822194189957278826520) (lf 253975) (lf 253975)) (node (lf 170428463464486) (lf 6494001586253917896712) (lf 170428463464486) (lf 170428463464486)) (node (lf 1810637) (lf 1071960077219250224) (lf 1810637) (lf 1810637)) (lf 3260741))) (node (node (node (lf 4765048839) (lf 954852740864573456) (lf 4765048839) (lf 4765048839)) (node (lf 92370185240710) (lf 756691607138664478) (lf 92370185240710) (lf 92370185240710)) (node (lf 15503843527) (lf 130851414065166) (lf 15503843527) (lf 15503843527)) (lf 1941613)) (node (node (lf 42333143965709) (lf 107214866972730) (lf 42333143965709) (lf 42333143965709)) (node (lf 59926403915789) (lf 7822347323339725979692) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707800064226900869260) (lf 12349472816) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2023655)) (node (node (lf 936828446616682632) (lf 7379472327789397770256) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1466419) (lf 1507423) (lf 1466419) (lf 1466419)) (node (lf 1728711) (lf 8560226089090658467876) (lf 1728711) (lf 1728711)) (lf 3473693)) (node (node (lf 101715094446217) (lf 900803496679899160) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015911276715) (lf 1071960074534895624) (lf 105015911276715) (lf 105015911276715)) (node (lf 1990887) (lf 9003083061446384140336) (lf 1990887) (lf 1990887)) (lf 3408207))) (node (node (node (lf 40133852274697) (lf 954870333587488792) (lf 40133852274697) (lf 40133852274697)) (node (lf 10920940892388331913224) (lf 900806791725056030) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 99135754527527676485861384) (lf 1062950676659535886) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 130307430383788)) (node (node (lf 918828891447050372) (lf 8322048064) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130304007577741) (lf 900818889842688052) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 13960151120) (lf 1712209) (lf 1712209)) (lf 16846315707)) (node (node (lf 29139004465171) (lf 918813493921579024) (lf 29139004465171) (lf 29139004465171)) (node (lf 64324987412517) (lf 116012436914256) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564270233) (lf 1044936279760633894) (lf 14564270233) (lf 14564270233)) (lf 3162411)) (node (node (lf 10671579283) (lf 774711497837576220) (lf 10671579283) (lf 10671579283)) (node (lf 532543) (lf 114358605185036) (lf 532543) (lf 532543)) (node (lf 6778560549) (lf 882809993186279486) (lf 6778560549) (lf 6778560549)) (lf 3539287)))) (node (node (node (node (lf 1597587) (lf 3277173) (lf 1597587) (lf 1597587)) (node (lf 104464276209814) (lf 954862082686615580) (lf 104464276209814) (lf 104464276209814)) (node (lf 1663171) (lf 8707655913298387664908) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 9003056057440805912656) (lf 1908841) (lf 1908841))) (node (node (lf 110512261243017) (lf 116561319460892) (lf 110512261243017) (lf 110512261243017)) (node (lf 6789194545579406164104) (lf 837761893963087912) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15772262603) (lf 1098981673104474132) (lf 15772262603) (lf 15772262603)) (lf 1657385143260479568)) (node (node (lf 927828394321764486) (lf 684626312492679184) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 7449436199) (lf 918844280247222336) (lf 7449436199) (lf 7449436199)) (node (lf 696403) (lf 134154378182736) (lf 696403) (lf 696403)) (lf 3326211)) (node (node (lf 954846693886673028) (lf 954846689523630104) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 134702591025301) (lf 114358336749576) (lf 134702591025301) (lf 134702591025301)) (node (lf 2056395) (lf 8781695107665167712298) (lf 2056395) (lf 2056395)) (lf 3440955))) (node (node (node (lf 13221568645) (lf 3506557) (lf 13221568645) (lf 13221568645)) (node (lf 88255274414894044026257412) (lf 109959484866588) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7822338331541218279556) (lf 8707908114877520871436) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1925227)) (node (node (lf 11476787339) (lf 92369916002344) (lf 11476787339) (lf 11476787339)) (node (lf 1053936882281627786) (lf 900814488306450476) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130305886871749) (lf 127554489745446) (lf 130305886871749) (lf 130305886871749)) (lf 8389566517)) (node (node (lf 10035389090457605734408) (lf 6346391609265000529936) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 3288703017) (lf 927853681746493516) (lf 3288703017) (lf 3288703017)) (node (lf 9002984002601856041108) (lf 8560081973902582349860) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3490065)) (node (node (lf 10268893319) (lf 810731504132325400) (lf 10268893319) (lf 10268893319)) (node (lf 1396149972701069334) (lf 846770197561163784) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 1810641) (lf 7674728336952530599984) (lf 1810641) (lf 1810641)) (lf 3375433))) (node (node (node (lf 13355786375) (lf 79173159247888) (lf 13355786375) (lf 13355786375)) (node (lf 1384489) (lf 7822194193255813709854) (lf 1384489) (lf 1384489)) (node (lf 44535120453701) (lf 7231862345302922264590) (lf 44535120453701) (lf 44535120453701)) (lf 7315693645)) (node (node (lf 81000833945388945089052676) (lf 112161125400640) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915728511147) (lf 7379535397975390371892) (lf 103915728511147) (lf 103915728511147)) (node (lf 100949364644900102929465414) (lf 127555160834096) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 206715971502168)) (node (node (lf 936845489248239752) (lf 810727102059282448) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 7717937171) (lf 14161526846) (lf 7717937171) (lf 7717937171)) (node (lf 1108004269683425430) (lf 8560054953404329705510) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3408159)) (node (node (lf 972878684850667668) (lf 927825094444171288) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 9224227824150620029098) (lf 6124958620587021942796) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925315) (lf 1044938479589195826) (lf 1925315) (lf 1925315)) (lf 3539279))) (node (node (node (lf 79791760605869319544422404) (lf 92369915805724) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128104447402149) (lf 86869740617758) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035269) (lf 1044938477173276686) (lf 128107132035269) (lf 128107132035269)) (lf 7449927759)) (node (node (lf 43432789811215) (lf 109964250021960) (lf 43432789811215) (lf 43432789811215)) (node (lf 6936768500368374268044) (lf 7822347327737772490804) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436465225) (lf 12752224318) (lf 5436465225) (lf 5436465225)) (lf 1711436586065756252)) (node (node (lf 46731190542357) (lf 7822320286348798918672) (lf 46731190542357) (lf 46731190542357)) (node (lf 1387172460461703188) (lf 76974940848136) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 761883) (lf 1098981674312433702) (lf 761883) (lf 761883)) (lf 3506477)) (node (node (lf 12550627467) (lf 918826688060915740) (lf 12550627467) (lf 12550627467)) (node (lf 4228341791) (lf 6125057699778824273932) (lf 4228341791) (lf 4228341791)) (node (lf 15638241445) (lf 936856487249707076) (lf 15638241445) (lf 15638241445)) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p27266 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3e663ca87a49f2f163c2be82069f2b07347c9cf150f513e462a283bc9f1f147c2b181870d8616b429a45398a4a14e27c6c0d709fa04ea75bc5251d6d3e2e02280f09f131ebc2094815902e20527c3c62b0dc13e162028eb89f071e942084a958aca2a527c0c33308253dfe12883bc9efb0ccc2084783902e1e0a7bdc17f040d3d8e0d58f1387f63b7e2de8f128a7b149429e48379ec620da75fc3f50356103475f8ede9d8f16f419c80fd1d8e103a7bccee10f4d3c8e2d9817d1e463bec0e64f7782fa1afc7b3c56b1ecd392e2d880d70e96392c1024f758ad616cc28f817f0d7a14d47b9cf450db93d5e28f817f1ead064e0cd819300413dc60fd82249edf18a423a4f6d83de3c8a7b5c0d704093da624e85a49ecf073475986dc9e8320dc41c8f409ecb061c2d686c31d993d8e41c88249ec31d643ff883e9da316b40bf81ab1da13d7e3758f5d8d7e1bfa7adc57103bd3d6628f8f578d7a14d27aac5b30ad61af47794f538eca084a7a8c6611a413d3e0b882069e9b15c47864f4b81ae08227a4c3fb08193d1e04d8e509e8b393c4124f43811a02040104edb8dd63b6a3cbc3b907a61e5c3cec8390f391e5642187949e83209436e4f3f88921fb642187ed0a993c2636a86d70bcd3b061fc8ec11e113cf63148cf89e770d2466b47af8f621eba3edc8170fb53ce60bf86bd1da13cde03b81d09e3b1ea4526c349082527de78e89f714992a560bf81cc93ef27dc7618a949c53100c7144f3581ae2fea78fc6bf0db93c7654a8f1f07d63c72799c3f108193c7e79681bd078e3c7a798c35903c93cbe3308e0e9e5b101471c453d833214f2795c5671e5318a43704f278a521692792c0bb00413c8e0be82069e4317fc1234f1f952a0d3c19d8cd69d4714947514f1d869e0cec66c47678f621d9a78dc5b70a32170278cc76107723c5e41487989e2b20a43a54f139d82084a788c839106e1c02775c4e70d111ace29486f10d651d963b28eeb081d3c3e37a84050e213c3629285b90a793c2e292853c8a7310b429c4f09836e3b7a763c7ad1d8e0852783c5f90cdd3c1619d84129e07149429c4f0182d60da277fc1ef040d3bf61038efb9d8a1d2277cc1e903563af410943df87be0732054c1c308aa157a053c0a7000e02a277bc339081d3bd62de80fd042d3bce0bf8ecd8a3e3b32778c6eb0dfd3bbe1ac8dda9ddb07e4084821c9da3159428f8ed09dd71ffc3d64ee983f638e41f081c106d93b6676c87589dcf1bac2de81b706b20ffc1e9879d10721d7c1094ee58676103a771c45109193b8641c88369dbf16f41fa81f504253b7641d87e50a693b6e3f48ed98ffe20fc37f4ed78ce63b5606b866117f51f8e3f18ed390721f023f2c8290fc93b4629a81cd1d9f1f8c41c87489d9b14d43f288291d971d541034ec98d6a1bfa763c7ff0ec93b1641c87529d870fe471d8ec1881a3afe3ae88430f493af61038ebb8eba210c3a84eb9837a38e2253c1ff094e169211dc03704753ade2dc842d0a753ad62b581d08c3b02e473b461b8c3a186c2af4eb3905a3ac63ff874c9d5f1d3c3b44ead8c0e14dc3694eab8bf218da754c14301e13a4e30b8e9281f3030c2d240f581ea002407c4ea78c0e1b3a030c11700c2157a752c745101a1db2751c5b50a793a8605f82be9d3f185424347778eee1da274ec23507121ab41b647b98ffa1ee274dc45500413a6620a852f0851049e056812701b9193e024864e9d2f19143374e9583fe07f40104e9380c60972399c8330e651c4e38980049d2307f41f047158e2a0012747c6050cdd111620d84cf08891e1620a85f30a5e10aa3a7c8310f091c9e393874e9d1b106c2224e8b80d2157a40fc80d103d0be6117804305f20912744c06304b53a1e117804b0c16092a404c6110c6d1c862e4872110113a163368e838c8e19242d24e818d5a1b3a73fc6170c6d1e2632582be8e371c6c3c44e7d8836012c30584409cf7106c025860b08851dde418877689b7192c33844d789b6165426b47b58e6a20843da4e79845e012c30582488ed720843b54e778ca20afa33bc5b50ada1702339c6730b9a19da73ac7391ce7210c3ae411f8bfa18d208ec11d0022047a738c5050c52386a737cd4d06f63272736c0c50b4939ae05f864b058139a63708e678822399641388290f511c96314862b14a11c8e415882d0e461c943e2874d08ea152c0e74e639056398640b87c49cbf15cc28d85c08c7b18a4532463b8c7a172c31d4e5d8a4a15b42af4bb184d209845d84e5b8a1a12742784e598452089c1158d2c9caf194434446f98df21bdc2f34e559c7e0894247c1f90041122624785510911193e20d85370c0e1112326c64f0c9a1692729c57703c139462bb81e29c9f20e43f14e4d8fca392e41487549c93124c2594cab99560a2c66e4e4797d60a2c5f747058abe1c142d247dd8e4a1f72722c451093a142c2784e4388a2143c2784e418ca20b02358c5d70bba1ac4344871087bf1d74421874683cb07bc1e941db83ca15540ed43dd87be168c1ee4e3f838207dc1124e3d8bf618d271dc5bd03d238ba71cc1fb043d38de1f88e3586b20ee2719c35906fd38c62b586dc9c5f0fe47144e2d8d221a347074e2b83ba077c04c83c29c5306dc10940bb816e02ec2d24c0382d60db25d7c22704752e165d7802f00522e125d7cc03004a2eba713c04101e5) (q (ReplayFast.packedGroup 6 0x407e73982109d773aec108501d884614cc258901b8fa21f9a71ac7951c691f8e2d484230fc614ca369c6d30a362afc31485131586112428c8ac109262b1c33090198d06405e26f869f0fbb1f7440c4ed388de3b4c2584f6f88923dba80ac1c10041404e7cb86fea0231984351500f90761bfa806c60708813fee24e84ee8da73fec33b8cf70da63242805c68309c91b4e5628ac70d7a347c1cf86d18da6173c36850098aca401e35e85ab200b3dcc29a4ffb8cee2b144d8817f141111862b2851f0d7a16ac7188823104a1fb472784610a613fc62c684e09f5306bc0e64ef9838205ba779c61904b92ec638e87f090871f347e948398b663bc2419c7130e8520c631486e29053124c34184de904f124c26f48219e063c2c0cd8440902f162c380480d8092110238bc71701c1202e2fe843c8e2f1c5c39a4715804e05d403e87150e55201e7a28a08900b11442424803807600fc29d480180be157a3ffc6830d451ff60b8853e8ff713ec33084b109be1e243e547f98b763fea3fbc5711fe11fd62d68fa88f6316f477c47238b5a3bca358c5690e451abe35786b0847717dc11d426784ce2ec210ac5bd04290d8e1168362856708ac1594427882a109a214c415085110ae20a842a8473089c11c423f844e08fa270c5bb09c114d628f85348a63147c29842198b7a0862108c5bd0421085e2de821689cb16ec27244df8b76137a271c5bb09c508f6113823c8f431ec43d045918ffe1642398c7ff0e611cfe3ff873e8eb31ffc3ac47c78ffe1f1a38bc8210e2d1fbe41987ee8e2b20cc38a47d1902e1f4239ec8170e791dd640b87748e8320a43a0477390521dca3e6c829104d1e464148790816720e405947c990721f323c7c8390f1d1df641c877c8c87210c32147bb90861f220b2c84302c91e6e421879a8f03210c3c047a38f461eea227c7fd089d1cb63fe872c8e8b20343a247f390621fca24dc83109351c4e41887128c87202c32145c9900a17223f9c8010b911fc640385c88fdf200c2e445918ff616423e4c7f90b2115363f9854c8f7b1fdc2a647418fe21532398c7f50a991c7e3f7854c89371f2424d444f8f7a113a0b2c74102c902ce39880b2800b1c7c00247198e32001238bc7170009400e0db82138b7a084a29cc56f0b7214e27e2c1bd043d38be2de8e2e9e0315dc7e24e93846a3c023c2c0350f0908c61188e929d4308cc7504e8984623a2230ec2330c3939ae1198e6aa003186472b4e4184663902126c22f0499092e117824a887b106c21e44438836110a0b7c52b02dd091e1178246849308bc1244245845e091212ec23104b90aee11982ba84b708c412d42598462096212bc23104ad150629285408a77149429d453f8a4a14fa254c41f095110fe20d843e8883106c220445b883a116a160c23305810af611982bc857f08cc15f436f846a0dba1b8c23506e10db611a836c86d308d41b4436b846a0daa601c23518053f9e2b98fe68d671b543594fff837607727fec3371ac53fee108858d09c13fe6228851109193fde24e84d89feb17ec36685d70c6d3fce0d783bc9aeb09446ba479d8f3a1d7a7f8c1df03c606447a14fef80da10842434fed8922031c26c4edd8d8a3b727efc5b31dfd3eae3628fde8f871a947d587c29fd720fc3e9c7ff0fa53b7628f85b31db93f863ea883e9da73b4c3e64edd8dfe061c76e47e38fc611ba7a2cac713ee3d444d88fe11e8a15b45624f459e8a15cc55f4f458c5e3d127f0cf51136227dc563862b1fd63d1456285b513ee19dc72f851512aa0d541a38fe09fd727dc3158ac71ea226c455f8f45158a16d4239c07b08e53d162b586bd1eae1b7e7a286de9fd3042408680209eaf15ac2d98f569fcb18bc3704f518aea27dc3158f5107d63f944aa8355068e36cc7f0863b1fcf16dc28a85c09fcb2b1c7a883eb13ee18ac78d8ac10ce61984707863b0a360d3c7cd4fe38912121c2fd86150c6d3f864aa8ac7158219cc07a866101ae307a7a8c9f70c562b1c7f085b50cee3d444aa8355068e337c31d8515158219cc3308ce09ea327dc3158ac71e36397c56086730c763d427f0cf8514b207a44fb862b158a158c370875d9046210c3ae8e289fbf16cc7d447c583d238a23a6cefd039111ce292856b0c5e3f7c370854b105620b440b87ff0f8a1d3423981c9084205c429d4fdf8ad601ec3178fdd83a23f6e75986e09fb312747ebc5b70a1a134a7eac8250db13f4e2b586e09fa316f40d582129f9f16b40bf8efe9f9b18ac1a28fbd9f7a104a790c22f1e413f2e0b88f0a9ac709446b14fc990521f0a3a9c83902e21d4c77f474b8e9620a47e3c7a9081910267db84088eb71ec43ad4fc5837a026c0ee478790421e1a7e1c7551e2a07225fbc0d717ed3f0606384b681db03b401045338a3e14ca7dfc17d1f2b3e542094f538b7a3d4a7dec7a91f7720a441386e09f7318ec66f4fb79d8a1e9a3ccc76110521e647bf4fb5827a1f0c414873a9f67112423a4fb18f121ce27b5c5b11ed53ebe3538fad904e3eae41488129d9b16b47664fa9830e3b327d3c829104e3e1a38ec0050ffa1c7273bc2331ced3e960d581cc9f4707fc7d0c4a10b493e7e28f81710a693e761e181da9c5316f47144f9b8aee026c0af815d016a03dc0228041090e1fa62ad81dc8fab1ffc3f4478990861f520e9c2330f1107260e985450391) (ReplayFast.packedGroup 6 0x11429d4f298ad63ca27f4d1051fd2123e88282230442070c24747f1811e020c01044958ce6198c694444f896210a43d987f30dd21c02029c585092612543f687f100a6113a885c1fb0441442622c810f09e1441e19383bca20b07dc0e0821ea2071dc42134ef983ee3be2773c1f51dcd440636e88370e0543fe20190f8a17b034c85e47939f1e061c3c950fd8926138a87dc6b51ecd40d62b19034a02b070c80a50f982fe15940f483dea1ef158c2b389d4a1eb426437050f38ae6146c2464f738d7a3dca835c56320d543c60f48fd0a1df19843758700a1db15ac03b90269ee73dcc29850eb89521692859d0b30431406e2d48423203543a62c8883ea1cf048428981168de71bcc38847358ed61cd2872c6670e01438e17f8e6b06111e4e3c98e32a1971afc86550dda1ba43948718d86a1cb0b141688c10a1c70b2c60c50dd9a76437469b50e1858a0b4c6ca50df859a36d286ec2c7180107160b381c487bf06ac1ef8fd0a1b7012474646138c2a184c2af50d5a1aa342a86cc6c30b52401286bc4230a65435667483771951434e17581d2a1a30adc2f350078ac6401a867c1af1ecd1e4e3ea8792a19b1b0c35f89e0a1973d047af50c983de16cc10450ada15a121277ac1b71de9069677e81ca8343069400581a0a18f1af436e50c58c2e0972861c8391dc21d7a860c009014142fe77086fea17b035c06484270f46001285dc04301e142e60458020a16f1c840378004a16b19645d84e8f8c963a3a859d04109c942c63e68e30a15f02e415f50ad807e3a32855c41f0b4942a60838210a14f1a0c27150a58d7a3aca851c33d01fa04f2831c07720c53bd62018ef4a143195406282bea13f07d484ec401042941a6021824ca07f022c04b80208c6318c431985e6a0731fc43dc8426a03b18cc21784849ea31bd41f04f458f6a109a740c0ff20d2138a563c0ff04212b160fa84011fa12b0e3308a0c95831afc71847718f461dc255fc6870d0a179a504c6030881255601086d383f2044c10e46c58da61b144aa8199158e0fb45048ac1156f19843398d0694132b1c36986c512aa28240cc8ab70b663f9c55f81710d7e159c36e90131049084e0f4821292ab2b0c36986c51d0216d42ba853b1e16181c1f689551cfa2b124aac6c515863a045048ac707da2b042da8e5f12aa03d433980d70cc230ca740cac30d8a16d436985750a763c2c3038a091ea20f040ed8803013e110268ac45b0abd2b1655b8c8f19520dd47408ce895871b4c36285b50aea3c2c33b853b1fce2afc2868ac308921ad421084f70ace18a452cc46f1cc220ac36c46c5958e29645608ac5213a05c468a8ab70ac61b142d485350fca20ec33087029a2b2b1452c8ac7213a28247a281710da606541e0901d158640e455f843f15822b1c21186610ce6345281cc5750a1e027c22884872072123280ecac1092640fc2b1901ca07f13ec560501d8b5240fc55f8661203940fe2d486d30aea027c728855b0cc21af429a87e71c9e1f4441284b1207e1b6284ecac5213a2adc50483ed030e323a80dc531203612ea84eca5921391b7e36f8530a13b2b0456286d314123d141e081db0132027c049895501ea2afc21f80d708462fd284dc6eb0f75296652c8171158a2b1c2d58fe7157e158435e862920d529665638ac50da615d45048f45213629640de81df07822adc1f686d10d8a061c64f509b9fce2afc36985750b6e17042868ac30892158427b8f1b12aa07a407f8fab156e0f040ef81a720e61fe284cc7311059425e3a88e730f1241b68368210a12b03f410a50938bf638f4848c5d70d9d1e861e987a11081423e3b3882ea11b02d4078508b8dea1c42844c45109dd421e04381bf03b942163e686dca10718ac37150139d8a3b8480950818b1612da83fc7cd0db1414633090510961154e2a9855d03b941f60228607088541ee2248826a0f3018c12e50778cae1a9a83ac09903b507862a8855b03c141ce3e69022a017112480550718c163a32837c1bd03c541b62a584e0a0d71b7c29a500387fe07d480150698b1a084276bc6450ce126c676282048da726c436989551dae3f9c55f906780ee41962b490638c5240ca830c6b51c613b5e56386d312aa282456080f51dad417e19e86a2a0bb3c5482dc1af152912ce21084b2a0b3398c23a50579fc21bea82ac44901fe1fe47e48474a0a712dc828c58b0df5413e2d581810d8a14d2826c42102e214ea825c5690d6a15042108fcb9f9611c2824c03f0141411e25b87d10ead411602c80a0a0870284009819ca0831f6c3b14f9f8d6a3e7a81fc4210c3e122a81ec03f0072135a7c5c4d3016a3e2a81dc58d096540e63198e8ca06f010407850359f1e1b0c7b9471f8a3e1234244844708421c7c7278530a0673f6c813503180721352817c5fb1c7a40b62eb86cca05702fc73b47f98ec21f643fc4eb3a04e3acc7184fcb8a960742326c6b51f9513ae32684eb095140a625084d4a04f06bc0e85025807e10fa811c6bd1061324e300866e900f127c2d246d3958e1b4c27b8677158a408c5608807136219cc28284fb0cc22afc5618573013a11447fc84870c662824746817f0092324a811c6d313623c6c27b8677158a16dc2a8854f1fce2afc27f8ac3093a396c27780fb022229640d58ac70e0e16940f39023203e1f82811cf57141140860d581e90421))) (q (q (ReplayFast.packedGroup 6 0x5ac1b752358a0a476212bc25704b2019c30d52338ada3a8c80683d0a46312044018440a45f0d0c06c8c1ea45b031416044bb845e08cc17f44b5896a15ec25d522b9c62423c801522980ea18ac81944eb89d620f2913c16b07c13d662b18f58a44b180c324866ca447192c33652218bf218d490fc5d50cd948762e685dd0d9d138607f84e0a23f485488f521b85f619ca177c5cd0bba1b32124c60905de092290cc0451d19183e90a860ea42f0bdc33952158b9e177433652138a0e346a84dc5bd21353d9e0db8f66a4230ad41f1520f8c12092a858d0b1107548367398ef48c1f180436645c987720ef41b1860f0b91482e2289196a413017405152078dea39b41f1520580ba0972901c61f0919480615483d4a3ff200c0ee51fd8d7e47448fdc8370db547e619d83f30d06102c35291f7902a1eaa8fac6bd237947ce36191bca3e307d476351ef881a3b7c3d3858f1dc23d728f6c40b23d73de437e51e98d0647943ee86a2a3cf141c34191e50fba40428f2c68321f943be2d790ef23c73de420751e1800e002408b51df8ae6143c77151dd81fa0fec8edc765042d47667d786e0865f0d141974f9988223e641dc51d787f206ac7598e31104620bc73987af042e04ac20851d58e0242062be9080a3a718c485cc5730a1e1144242848d007e42e28e8c6bf239f198437e4fdd8ad63f728e6d1cd0d7e1af457751cd95e21b0c59851cb883a149c2af51c98cca1a8a8e3c0e701d600827ffc57103223ffa36fc5630dbd47161b281bb02dd32566d78db90a5e32523f4c5510fd1470e2468487238317f474651bf8aee07740ef809f07852ede44d889f00411c6e3148bb68cbf066483a45c98e361722212c5050cbe109425851bd8b52158c31484230dbd426e0fa909a9a67158c6995075878241d28ddc09f23730f040ed51b78682102a80bc6610c5214142498449202d46d62b9850f0b8146ce2d784231ee543662b5818121b146c62a885c0a35f144c2e085510aaa13c42d0821ca2ff16bc8774f4b8b623d2a759c56b1d65420e2b59082a06715ac81947e38ac21f8a763c3fb1d8d19c63258670a1bf054c8bf41c183820872813c2c521bd148e2b5902682cb148c0b2449b8832126a89cc03d227143de2b590f6a35b02fc15d504f8aca413a11dc22704750f462b683d0a3570d9c3594f398b663ce28d3c563234d46a63b2821489d7205435344798b4a0304275445b80be11e422d47fb892616bc3fd51a79f56163c76e51a583f608726f2c1bd03c63bb47a14c239bd2308c2578de4918323044628665120d468e2ec85d10c6d2306330866311811bee77086fa9faf106c20f8fd6a34315b42da8f02a33f106c20f85b70a32134a8cec41b083a17642e885730a361214243809d0c6d466e20d85e30ba215c429d8f0303321b3a82bcfe10df934ce35e905683ab07542af4bbd9c36371c3478e1c90e318a44384267974e466c1338d3304da2ef28a3d1471b210f661ec85a4a3372e9c5e48d3f04c635a2338c2e30ce146661f382410755465e08584a509e1415e2d590570a694046283901087a316d429d43cf87a2163c1e741c5838a059c003819c8e47159439147038ac614d237ec6fd0afa1c0a8cac44309a5464e1d8860107521ab43664445808a180c222519195521af4555518f800e002409050d38172434a8c6c14d069927de7578362865f0cbc4fb518b8bfe09260218248a3131aa41b15187805e45ea7e8c1f51fa146162ff8295007a09228c1c07d23031cb43b7517f85360d528bec02f015a45ee06e823e9fbb06ac7ee51798c3209628bbc38507c145d60318256a2e7017412d473580ba095a06ec73501b945c6141805d22df186412d516d824604728b5c059024145a609180f2a2cf19a42f340df8062109c3da80dea2cb01a403184f09d43192c1718ea09dd7191430c8eeaa2c700bc5d751618aea3c6a899c039028244ca8afc6450cd9406e2b0901aa2bb05a405e8020a2b7272c29c89cca2b3018c86751578ace18a483f51558ae202340cb81dca2a7306469d82d71b6945466938ce30d32348a8a7c629111945361288d68a297351c5e782631aed44ee22e8634955b18ac5564bb78c5627f25d3cba704de09a41398ba2974f2e9c1388265176d2e9e89d8ba6a293353461882d11b6532fe5d08cbf04c632ba8a3cd4b059630ba8a2c3b102d60dc289ed145227a30441668c00a27b0b3c89e51459866353c1658d94a287005400b8f08a2831824123513f9a9630bc1688db0a27b0b5c69b5037817640da89dc26b1a5d44e61468244a26f02ec88680f09ecb158c7b250798b62036c105420d8c3241e2101c2030afe0832089c1150226008289ac045226702d40795131817203ca897c0470a8144b6023804b0a7544ae30886352247173434450cf84ba1b5c30c87109067009c7e882170b1207a40f981f1009e1d040c6841710653ade3e68f1522450eee2b785391d6e1ad40b890ce845308a411683ba8b0b161426f51298ec61f6c3b085bd01fe11243a0858509c126c64d8875ea24f15ac0e651238ad6448c71851258f9a3caa891c64d039944862b685b522361ab4601911ca23f180436751199e064464785511d8d9e181c29d511b9e163c0c0b591198092067288bc56f1d6d4456079850701ae306a889c313077944461898cc0a21f175431a510d8082) (ReplayFast.packedGroup 6 0xcec73481f523e2494c8d44e6995be2574571862901fa1a0c22492aa95f32b840fa91f10676258c8d48513020e2be22edce951f4107161fd8985038a176c7f386bd1cd22bd419d8d0ea4df39947954e699fce19dc28c833b2546343e2b386291cd1176e4c2880b1d86286a0e2c80b130a0fec93781c50da2344438785db1a551b8e28685c08bb716dc7f3820f19fa0f141e1857522c21704951850d0c5204746928c5905320c6467241c5901626141fd926f0b6e3f9c37a820f0a4a19dc2b685190a1a343c38786e3248a176c8498f0d1e06476c25e8635009216943098e95037e0712371c20f023a4a8c2b386290dc63154691882f0f5e0c6420852a3a3ba2582687c20f023a344462990911c7a343c31480fd12c149be0db925512c643342b1856715f62bcc92bc51b0ced47ce2ba85c0a3b710e48d050cd87f24a8a59fc5b3040d15ee2c5857b1eb9261696490cd0aea26147f391610b6e17042868b3e96bb1ea43e686da967f2cfc89287a916ba0fbc7724b5d8c523bdc2b385bd13120fe40db844916ba43d259fd26f1302476c59c4985a592202c8f9867724ae146c2878985167e0d248ed52ab8d4a1f742725257966a4aac52250cda5924b3496786d1078a33f492b90cca5a30a6431d52cf9fce19dc27b85190a1a495c49289d72596277a966d2c91016495c4ed51f3968247cc52252cb81fe159c1fc81b72252085a964c3fb1dbd4b1e94e8345258b3e2441752c383024022960c6291a0947be344908a9dbf1afc20687a90f9a4aec8f7857f1dbd4aee2a286dca4b3449478e4ea78a763a9c78550e58cc2341a333c66701b242048725253820e2592405d2531d86202c92c86610cee13dc95d892d06924af43d392bf87f6103a95ec7c91dc24adc93286fca577198433b84f70b6a144c72f8a1d14324ae624984490c52406295bc5af0e02162c25852b39ec20822957c8151079425e07f8493212e0822929d25324b13c8e0f481ab0ad63c8a842c54521093bde1fd8ef6a55738ec8928760a4b33b0c92c526b83d23b1a92cc80b0b6a06dc1fc926b147e3cac411882f1ce61e543d79258a4d7397c92a893a9ec747c44b34d1782e2077254ec4fb1491202e4058a9d1a2e3b0c51e8e75143d345e959880b9d861b4440586bd153a12ac9298a190846345c21e85fd0c523492405ca9d09563d8c0f491f315ee108c2828629237a202c76392aaa3e7158c36192ae9ec728fc8f98a20953b2a7493592b7143e26f40f48f62a08f035c8238f4aa56f2a74935925313c22c0c52581ab02fa07a42d892b59dfa449a935ca9d03424ad435e85a924a63b0c4c981ab0cc249aa95ac5a9256a28844df817f03d206ac8938c8d0e8e1d241e48e731d8a08447b5820501f625a4063851b013a055a95ac56321b21b0c95789a0953b2a7495a8ec3143d4ad69298a9d25673b0c52552b182e246fa54eca9d0d7a1b4468583ed0cc234a417a92a58676339254ec5630a3e15dc25585bd254a1b0c51081e907f206dc71d8f530ec20cb43e68f170e821b841de84470c3e093c1348a9d013e0a84838848aa55f07a43fa529f8ace18a494f51db87f206dc07f91da955b18a455652ad8c5618a455152a988464aa2955c6bd0d86158c28f85bd12d206dc28d851315ee2c04314844921e90ec61e083b0a54b0fe495252a98ac616a429852a784820a9a952c56325471b7441787af08194a5e94b85a4a4a70fe40db9252a543114428891c2a1cb16bc872529f87f239a28e4c34123913f0618082ff0cae3f0294ec62b0db54a6e73386dca5333de420652978dea481c1f184a98caa12a2724c4fd1c91477619c81b723b94a562248ed2a527204435344b9a4ca12e2948c46121494a3e330866512b54a362e58688a5171b4467e52898ada3a8a943c57308a2143c24352858356495274dc41d1d35414e3e48ee120a5426621084b49fdf147c2b58fef0dba111c84c50d78b52435c7279283904a3caa940c17107a149fe2b6910d246549f61a88ce0a15b143c2288573215a477a93dc6030bf212127f7c56b0dba20944168e4f1d6214c47f781d0a4f315ac3e68f150dc2074430f806d23bd49de3148ae8a4eb2c8c3148fba958b39cc56252738e661caa938c7d9249949be1a48980a4db1ea4208526b87f60cec2088f530f4e163c37d52699a36488468c52678c3e0a8a8fec69309bd39d631491fc9a2739d409d480b9a26202c68c51098a264422932c4210d6a4682931c5130ced49862008b0a831316bc880405580aa07c40f987190e8a06228f5c1b71dbd1c568f5840c88cb119438a525f8d7a1bfa92ec40d1dbe3c463d3858f1e21496e1fc87471e2a39cc3ca87a924b3085c1de83130821495e1fc81ab24a2103292ac33923b9494e2d791eea4a315ac3d287a90f2a1f3478a83b91c620de40e6524f8c521414352524d89f6041c8f2524b89f6041c10c904123c93eee34f8fbb1025492636d8fad0d3d151e24987890f76151c41345e58ba6179436750918b9642423d0c7a11de1491e2e885e30d9d487e2e5921e8bb7174c2ed8634a48b17442ec8634a487184c31a4231853e08c415352418a0a108c70b523f8ba6176c31b50058ac6401291ec2e30ce541c60259070a47717f415352398b9a175431b51458736092e023824a8907120c31d43b184820ec21d5d145075548de3158cf886df)) (q (ReplayFast.packedGroup 6 0x18a424992949ccf1b7c41184210fda111c2434e43836e100c7bf47df8c0618047814799836e100c3cc8e288ecf13fc0cfc449020e34aa0aac04d02aa1d9c7f38b250c523c6c2b68a37166205fc2d681e910863b2a020c041033d1d9e0aa804d165628dc3b38b3102fe07a42b581ab152a435c3a38b251ce61e2472f82110b2a03ec721924d165d1d9e0268155165628dc0f481ab0cee144c597924d020e1f7c3b382108aa344949384155809a06ac7f781e902aa3c6c2b685510a323f9c2de8f39164618a47338b2d1cb603ec9514e67964618a427f844916c249720aacfef03563ce40aa41cda57a1f5c92641559fde07a40d5804d02aa2ca433081cd1c52100c3b0924b24f22cb20e6cb290ad62c8c314850524d2144c596868324e905567f7804d0cee144c28d84f70b6a16cc0f4856b0356399c9658629224a1d8440982110d4e03ec19686e11fba20b40368eb102aa07340b8927ea59715ac58f8b21259a05c47d292cb0e8d4b3624983d1084212c43e592cb8f124932733c1ab0cc22c7c7338b26a5730e5c1cc8f0a831319840c452998c0619ba7f7c1ab009a3fbc2db8f1b1fce14642a785510ada4a6435e8a2f0c5224dc27f8a33093a39a472d870701f616940f392a38422210c3b052999e3615b451a4fef809a4a6451a86bd14624a8c28d804d1fde4a66026867709ee146c289929914614aae120834b06114a8e8de8a2ea533198451792b914654a462498449203149762b590f4a4b7445c1cf8538a3673d843804fef8ad606ac2de85af146a1af48d98fef145d12ce24984b28bab175433751c38ab6470a859c6832165494e21d84d48f3b1e741ea52358ace48d2828c5af20a1475e2b188378b561af436e88371de147161cc81da9fcb159c7f250c78ac6431a8d8c6291331103e2078fb70411431606b8bf0a0c7292c51f8423148940ce0fe91c49c5f3edc2064d1381320d2c0f182a7053e06fc8624093812606540ed404d9d86013257cc6b51067187c36d4465867607ce1fc81b71ea5071628c8676809b013402bc057038e0fe40db925515f20cec20887a50f5239cc3c487cd042e493479580fb149228fc8da85951c85015e02681c506e616f41fd89a1114a22840d5856b24aa496c7d28eb5067610447a987a50f5216240f98e730f2a1fb43e68833077a015c7e9826b08c934467f38a449243344c10a45c58b561af47784055868a280a026cec31242071c0e2837300aa3b042e289210aea16dc2e0850d09ee3f9c0e2804d1d863444514892f259628922e2cec31c5e3b04761804d1456013476181c512420fe427b85750b6a06641e88f0b0c0e48c40ed83c1144e27e433085c49a2345846888e2f8cee40ca688c51b1d8228ac8b08575038e0dcc2da81990cbe48cc785863b0016200c89686c906e2076c1cc8d10809b07141b98921038e013476180558d7a16ac2b1851f0b7a0fe40db86dd1ee6401c4118415006a39cc3ca87ed1c5e085c11480548bb7176c0104ea587ce33c2445c769047d01364908575009a3b0c8198fe70b6e458451e85c1127213dc28692cb148d17161a2862b082247dc353404d838a24842ba85250cee16d40cc8ea50a2a466c1e886f5098a12f42d28ec303323c2c35a85c503be06fc026888b0ace43322e2c3c107321712819ca43205f0fe40db85af0cc24972752c921038a0dcc0e381990cee16d42ba83d11e16181c91881db07323ffc74e8ec3073a0f042e2847f1a2333a45ce8c8f195234140b180270bda09c40c58ea50479171631d871b1a090d8e1b185c5047d24864908d109a571a0c95549219d863f9c49090f7205e34ac81986bd035616f48eb9291126540ce51e9063127134ae7f385191a5606ac51e862907f246c48198823105e01b473987af042e104407d832d02b940be7f390f7133e34ae35e90cc9a3f3e4c2094d1981aa082249bcd1f205e3462490c9211d8606ac33b850d0a3215b42db8fe724aa15ac0d585bd126624dc75b862908921d8487a85891c5d248633b850d0a3213dc7f38921133a26649658916924319dc286851903d23b1c6958920809b07fc74a81930876200c02651a98682104a7e3c6630df934466888ec30b7a266c0d5856b1f8e290c2d586bd214a475c2308935235228e27f7c5731fdd3f1e0d5856d0b6a0fe475b8fc6a3ab28f427c8a469a23344433081ab0b5e0fec92e51b18dba3cac35e8a3ca35315cc28d8feea0f744340794e678892449408387f8886b10d4401910d009b44b40264d119d8619846888e67133d3d8e33085b301ae141c1048f598eae1d6c3e8884123a93b9627c907a9ccf1af41fd87149a570fec083833b235134461fd867709ee198495e87a71dc92cfe7d28efb03d22cfa57fc5ab1eb12be6522893b22c22682571c0ef09ad2b862168488937b159c31484490a3e43d24c2c8370df9202e73386da88c716ac77841c5930a07140db880b15fa16f47f385b715ee159c4de86770b822c0c2ba851f137e0f14314903319ee118c87a49bd89ee1464286896925962c020e2c80b130a07141fd8af915c22b8c35e8ae51d7e26f48b08f6295c7202c4c281c507f62be43688ae11a221c3c695833b0d0639a457f8ae30b563e8637591e30dfd39a62db850d23623fea570cae115f61bac2d586bd25321bfa57cc67709ee202c4c281c507f62be47f385190a1a) (ReplayFast.packedGroup 6 0x3ae4491856b035e38c47e98f1f1f52148c35a86bb0d6e187c310896702f601b48d591df130e014c4c185b70a2a1224246842f0aae114c40385e680a7198402984fb089d39fe3c3882e9893143496949f788f21c423dcc7b913061e868bf87a110811ee63dc87a1105d1ee67958fe712fd1e863d78f328f0f1ebc78247858dd61e823bcc6eb06b21e823b5c5b50e33200c91945c7882a40e22e1c5c30b8e27dc11f43cd99fe0f3466443638ef21dac3c383628be70b0c1a7437b8bfa486218cc641056509862ff8e7e81a30344671911118ad03460688319064e32e2068cc4d062a3122067c0110012028a066cca919b2098465e400586f614bc11385f3082a033c11f80cd000a1c643d187450f0a036c0c640cd819a0344967818c819f14bc20a87690eda1dbc38987450f7206340678784a5f717d41bd803304794606015918100f93cde2b48f36a5f315dc74d80210112121a97bc661067647a26f2c1bd03c6379497ac14903ee0872926c7891ce607a492651af8a2646ba979c1bf021a0872978c1db246219da967d2cf0855300e1c98c02a5df128c27a43698026006408d416d86d23a4c0b681dc9d57487c75552ed8f124792975c1e90f3146068c0823a9fbb1afc7ee52498c564922764cec925114ba641c852b90761f3486341a38a5614940d151ff8ae2065c8ff52e78e1e338a125c3a704954b960278025024a01f2971c0bf05813ec60c9928898033ec46005297880a07ec37a9296a2b315142a58474a19f433c8ac81c3044914f62b8853c886b15bc21a52e190821bfa96fc5b31d8a3b847ef92db1de14b763a888351fbe20e496dc1711ccd44762b885b9223a3c3296cc4ef09e6116408b520f873a483a8a9c26f22c53ec67d8915305a230ca7d8c2d705a63062600cd4f1802454a329c6530579201628588049f1b124c27e810109c63ec47c6416982d2067294cc09f23bd46be08891af0b2a1664278855b0439088e0de8222a45b11ac21347f583de1fd2912c0f51e693a063c48e731d01006e00a801b022d479627d91e48cab12fc91241c183ee07022c0c6552459014e2c08052a26f149489b50738ac241ca230c1af08c144a62809128a14b158c852507f8ace41fa774c2191dd142fe94c84d49f6b3ed423a4c6fa17e1e9a600c2d518012f965f2813118dd465e08391969fe30d2c15342158f1239cc07f8217042a152c7f852d78356085a951c3c12545482e288920aa15709041d445278a4e42aa96ac6290d3d394e0448e52a5a7127427952cf8e8a1eda966c6eb2597198c38052a3813e394a836c7891ce6163c2c5906ca52b10ec29d4989820e2622948c42120a13a0607f8e80a4f31adc35d8bb09d033a042a584e4a4eb01e45e4509d83ea4272938c49d0a164222934c49d0d0e3c9e2f386f91e4d493624980ff20d9427607e909c81270f040494f258ab206fc792453582fe14d23aec1e90eba3caa7edc56b0c563f6c54a40f7817603da2a0cf0b0a8215bc73e524b8c063a3291ac8430f51403629d900d1e1540ce0c790329a270f046894d17834e345a8e1c1b7232f0fe410b50758aee065c21a50199e9e3c2a789c3c10545399e35a92889a1b07a40be83de926f0d14315880a8fc70d2c0ae45518e1e343210cc23504660f720e6c1e91e2505560268155039a23e447a89d304322cc449b8b250c5245842ba8b2b237a14148e68551155602641e090750126078c0b8818f0ab606fc3f1802108922cbc2899196926f01340e68219166205544e9809b0aee458428d8e5f0b4e399c8e6855123862aaa2a8c04d039a086459885631fdd117e7318f2a843301340e6815513a6458459586770a262cbc28d8551164907360e6916102aa01340e68fe7139618a428c82190ac61af42d5852d0a3e16f40db86d90dbe208c3f6845f126d08660e69161043126160b88fde843307340aa804d038a27420e6c155009a16f40e68985139a2ca42ba851f0d7a158c80c8b1f0c5206dc36c88231ce61fb42238449164e144c2e08595080613c451880fb03d2086280cc6bd0b56399e04d851b0ac6147c2ba85bd036e1c7c36e861f1ccd26164c28e238ac61af40c44d138482344a4c2c9850b5e073402686611c462c8c2b39019239a440280cc5050c52198447688f10aea406455483c10132024c83a81e3031e156c0df80212496144c91a524b8a0a465c91ad291165940663148661066e48d2711c04d039a19844c2851b0136406436891cd15de474441d87cd0db6187c879848923be1fa486d8b2d0c0613ec7115019930a026c28d8575039a40648e1c3c10126470c7a350199cbe16544c2809b0a3601340e68aa90c563fbc2a19019165a42248ef92870d0e17f431b50198cc213ec2499018a1af036c61d4fef8c561b8441187951c853f7694e88251dc247427bfcf470ab643ca765ce611f6526162d781cd02aa01342de89d10d7a158c33091bd139615cc28d81b7130a187c315871f013a26b24c2c5630d7a261436c4ea39fc23e3a0e6c155009a16f433b851b0a2607344e68b1f164e18a42b384491d4606dc36e90f5104a161c2bc90be9d4715b435a86bf1d46066457541cd8cee144c28d84f7009a3b2c2b38b210cc20732765c04d02aa19dc27b851b0a2606242d7856d0d6a1afc75191a108423dfc0cc8ae91d962bb27bfc5af1396273c765c6610ace)))) (q (q (ReplayFast.packedGroup 6 0x10e6529307195d00ae97e802319f2011c16782c917e20b0c8c5828f19ad008e01a8047059e0b2466682c3004611ac233804300560e5403f82f9048a00f45bf407f85160a445cc402b994a2fac5c9802b0699010e66680470086008c233846b059e2fac16182c9194a00ac1a84043804611ac22e8047059e0b241618b9b19ae2fc4146803d019d00ae0a68151173d008e01a8047059e0b246668023005632945f792bf05f100ae2f98023808e0b3c66682c300fe008c015822b048e010c5f58b93029a423418e8c46808708ac12382cf05920a3418e804284570b3c1648ca5173209f4115831d197101fe02382c9199a01fc306825b00fe1834124407f808e0b24666807f04b601fc124c249199a093402382cf05862fac623814306a1093602382c9199a0c742f782c30cca109c3d1872f049a096e6528cb904f6335a126c25f048e013c03e812306a1092614582791975091e1238b9504f22e4a123c283051a3282115c2c3194a2fbc626803d262901fe12f8047059e1904164822b199a0b0c155831d063e0c6c03f804302c60a345f5814d06a1058e9738cda80870b0c5c98b9916fe2e240218ea880ff01442f784150d2e19946a785c70f661e8c389872f00fe01f40d7835f02760ee478b873a806b011c1648ccd1952336401a828b19e100d632b8ccd19524bd40218047059233642f7864104560b0c122918b04920dcc6828d0b048e323c678838519d200d422e8cd10f661d3c1549308806b1aa40b180350a5e17bc20a82c3049a33443d987b70e9e1fcc3a2881f2612188c0c686c71a562a8a126c46b231a2e72123c2c3008609141cd8cf0808f3324663824d19962bcc6668ca30cae0b0c1ca8609008e0a2c9898cc2808f33541ca824505f2091c003800b008e00f45f685cb0b9e17fc6458b97095e333c2978cc5153209ac12d8cb695332a6429c8a9a99a300d474c424d998e3334651804b0586182c126839519912bce6668ca319a24bfc6688ccd1946195c1618af3199e215c8c5930e95e7333465182c315e6011c122839b198d2bce89c8b97199a328c1618e79199611ac32b8c8b24a24bd45f684af2622002c9869141048e33542e7852f15e633161bc836d19892bce57a8af30b724442928c043048a4c346644cd1999a328c32b82c319a249440218cc9262233346518cc32626331a98bc5ff20d14c4e1498699199d44e66668ca30cae0b0c01e913919a2330c9288cc9262609f465b831318964c560a0908ca6270b0c01e9311a61a091289ccccd19460b0c01e865722720a34067930fa5ea4c361ca8cc6819f0534067434d852e0d32067c0cf01e1333611b92fd05a60b3466182c3199a4c1e14c834e999b195c98382d3059a330c16b8bed05861a5c666930b82a20d42984c16323113aa605a8ea8a5fb329c1668cc68c130b0c8a0860920d24c24668828b25f94c26928828b17e14bd697a8bf2a60f333c1668d20a60b00fc504530399920b2c654530181b21cc297fc28b198d4bf667d82cf198d4bd668382cf19914b4e49686bf12754b3e1638cc8a5970b0c33952bf872a335a936c2c301e9334666882d5059e330a668ccd1058e3382928cbef17f60b245f6522d9f6e3cca90cc3fb07bd48463d48fc91e2a45668ac8f3692ab06bc9284087837a024c1e08c9303c6077c28e8087031e2552900c7a91e0946967b08fdea2f706649444eb7835e3ada89ad2df0f4d10a62fb84290ee31dc411d512f80c6046a85bc071216d4446025912e8e7340542af42178a12428c07e87390e7639cc7e49159042d4386224850109c9425e0bf853293ef3cb420286f50aba27dc1104e2fa4ae48cc7f4817107de38bc10350959fd61c0225cc7570eb61f4442087010dfa162c25c45358b5a14d2807c7e50b1e403a7e1c17d1f86080a842c5b52369412e0cd8434a073032438987b30855409e2db850d09a908162d6817f04093f862d880d71c913c96825817103913c860de8eed25ea3d0a76fc1e901ae13f484b4eb9a49a1d42740c3fb2129394635a86fc9c6b3c549364e2d81b22fea70ac4c52269092e304824a9a9f17ac9164d3b83f61bd420283e299133224641846b17212e160158b849a6f17e43364d2b8b661bac0f783f11e661e943d3879b1d8a0f54167820899270f0404f8e5094d305c4944497f8942046a4bdc97f12f5262e11a823307c9261e0ee829703bd1e7e0808d2a87a71a3c37e433f8dd61afc1ac833f0afe3d7486588350a8a38d219fc3d30f2e42143cf432f865e1b1419f834312a125ee4bd8a6a9307030408d497f8d7e1b0c549497b8d7a29a2400c1bf100125c616b85f122f517562e585d492cf0bbc649494d83763c9249cc3eb19b1248e4918e2d1c0e1a2c70449239c16384434b8e1490b7216c87090271b0d216e69d8d4f059234da42cc6bd10723f8457f41f983f2087242bc28f1e4121560108e952421201e2818e8089db13b408e47b9837a4692398c05312f51b8e2db86e28c8716cc96541f38f3607ca2e4c6bf0ef1113e0f7920083e71bac90041e58dd607920f8c1ab0ad616f41fc92bf03e63b7c94d87a50f5a16242c6858f03e21aec35b8e730f2a1cc42e48217077a19f432c831d0c85014e029804d1299014e49c885b10aa216442b8e7f1e5625fc2b98f050f4a1e9c3d487c91dc23c544c585b30f7225c40fd84050dea) (q (ReplayFast.packedGroup 6 0x26ce8d2883892b71e9c799487191d221cc20d800f003e26cc43883d1234223fe0ce88fd873e0e946784871a48a178c2e886cd136e23f4438887710f21af469248fd92b618a447f8f7511f9256e4ad89151f9e210c3aa495b9eea256c47e49b7a29e229c44f86bd23f6118a4dac1af24b926ce48d89b28c471bac2dd84930c4526ce4bf88ff23ae23f24bfc62912b713fc8fc48e991d2222447c891b11e2256635e92e892af1af4478490f82fe2162486c6831a4523a643788f911121bac20d81ef0b663d5447883d1234205c435a8ed91fbd233e37f8ee11fa923163c490e091331d5c3e88fe0909b45844264873913221cc48748b18ad63ccc7c98fa890e723a443988c51162233c20d8fdf1eea1d5448687cd20c24682458c957116223a443986f50a4e16d444c890f1eea24324abc8e910e615ac4878899118a2cfa474c8e9037a3cb4467890f1236475c48648e991d2226476188b0927f15c429d452783f6149a49cc1af224d246e2da919a918b106c0b8817f07a22432461c6bd1da1215e06b8c3e8fc702743f142918522483a2b0c5612045207e0cc8f5a8fbb1abc1b647bd8dea0f923a0c1af0e811ede8fb86a28457141c11547938cf203ec624474180ee15a4309ce3503a116261a4929e8af318a48fc419f891a12242188e9a80a7014c53081550c25014e0298579078a26e42b581af006a184c5ab8b55033e46bc4118f3f15b115e630988c3118a1edc3c98a130e8207142c485791c5e1b123dbc793118a230c00380090e823ec45aa839916b11e4e56d851f0e83284c30991af006a2b6422485bb00a626e42b581af0f7a1fb43938823152a449c71892db15b5184e02989b912b613e68338034833f014c79489b882c706dc563405382c6256c362819f15aa014c509419f89f229844ad86c50b6e15d401a85c109ee14343148349033e2b6227cc95b0d8a16dc2ba81bd006a170431483491f0a0fac49c8d0521be0d5414c81e2869f112427c833b0d06493c3ee882682c7058c7c2815514c1058e1f588c5118615d48b08035069e05545ad8ad514c214140de86291a0634146f28f210c2638f431d83c1052605b486a8aba806b058c01a8793069f1ecc7f38e5f0ce6166428d8f9b0e823e141f5834e8f27058c01a8fe70f661edc3c9893f12b63e141f58ab68f273f9c3d987b701ea3f9c339881f0f26284c1f590e4903f035c5fd866114c23e141f58bf28f6f1b1452e89591f0a0fac1a4835119b11ece02686c48f273e144f24741a4ae297c7f38a5d14c219844f285b10d51188e874917e869f06f410f8f470e1e0d3c14c892282c71b145058035159e013452d8f85157a058c42087af0c462b248b08a4d12ad188e01a8acf0d8a013452d8f8507d612ac55b444d8d6a45ea0b1c5b310723d7c8bf86b50d7a2ae45648acd0b6e14f201ac0351366058c52d81ab0d8a188c92a895682c700d42268acb0d06058a226c6c5006a188c4ab8349089a2b242db850d1cd21704387855506a238e449c4163806a1b142268ac90c46255c1a484dd0e822af41a883f302c51d062db81fb1e5a1bd42028559038616944bf82208c4700d45678035089a2b240e28acd13663dd4505444d806a1b145678661089a1d0452d91af159613ec341833b0c461a8c4088ee122fe2af4202910a8e830554226c035159e198425586730d8a255c1a4927c80a703d42264035806a3f9c4da89910b6219cc4dc866100a626e492b89b70d53158c35e91008c4713ec07d91e880a726444da80f51e6a246a01acfe70ae600d48da8e5f0c461aa4362867301ea1d044ac928f1a0e3dd41f68cfb2572014a3a0c6730d8a0d2476a8ad1009a3dd452e8ad306a2149408086831272313467186f503f611e2354c6730d8a283449583491426198493e462381ea1b1456a8a1312b6113606b834906a22fba01acfe70b4e16d431186a915aa2b6c28f856502fe16fc3a08123006a055453091af15b216ec27d81af20b6324467b8fdb0e8e1d241e3839b0fda393c04e8cad089a14cc8c08b9e8e832b5407a895b0a0e2fda354c6230d8a3f9c33985b50d5203d43a086611e6a3dd402947418b6a1d02354c6230b6a3f9c35487419eea2b4a354c5bf0c461b147f386730b6a198468d84fb0e8246bc35447419eea2b5a311cfe70ce6284c50686610b7e484c49586230e7705544f246239fce19cc5068a130cc216fc909892b235e188c50746a9809a3dd452f462389f6346a304d1290e82162456345c783d23ae47b5438587f643e21afc0d718490d36280905485f319149468ed6855716b47bd427d82464892115c1e901fa08aa12dc6ad1805072e77d81ca849b00ec82142498d861e4a123c1af1f9e091677d8a9484570cf406b8920819f012421f407f83d23eaa023c5b11dbd010e1f88eee806b2aec36883ed034200d43618c9e806b06040be8a108057086c05e92d90239008e011802b25f9008e015802319ea00ac02382c919ae0b0c167804319ee00d45f84043858639e4147869719f100d60a880348057008c02382cf05923334161802b1952340466c828b1cf100ae015804317ea391c73c4043872a41a417c860b195500ae652802b17d500d626280f480570d440a18c47063a3284140834e8047011c16782c9199a0b0c01a80230056010c1ca807f17de4c5c66f407f872a0a2c42b82f917f1) (ReplayFast.packedGroup 6 0x33062db91f2997706640ed4cb799a6330418e8c56995b1a0c7c6478583de1e12655c1bf1ca51de635f83fd0ef12b661f88f3115b21032651c051194318345d84c91a2fe449441d4c8b8a0e198425b4c6f82fe392c54a4c4d8b664ad2625c0d70eb21f4c81d8f4a98930ce4623c3f71f3130fe2d9850701ae198425b8f4a980718a428486a48813102468c48d78d1a1a5467042bf87ee0ff42018a6c857b0af446b82be97f316cc809480da34220349444b599f523c549004b4ba45a3f3a0e8cd1f03a12b6e2b48fc91e2a3f2a54dc405153517be2f78031084d2b5605f811a8de317b41388bae8c6f1a0c4ce45ff8b723da22c6c5ff051e18da25bc58d0b1e425425b46e583de3d8a2d1c6cb1e150f360f785b3256620e21b7c3cd19d10dae8fd883883e74b340f9883483031bd41f4818106d60dbc0f78b4b0b461c2437286f115aa15c45ac875f1f8a400c5314ad5a39a1b4468546f18e1216cc37885a30b2e3f1435f8f5f234e20fc3ac8fdf02e22e243688a7d080237f2372c6e503020dac1b78b4b0de2165c2d98f5f234e20fc3ac8f6d1fbe27440b88b948dcb06041b5836f03de2d2c378859713763d54577856d172a2d640b8874912710dbe1b581810b662d2c37886f50dca165c56e86bf0dfe20fc41d87590faa1f347c78b0b06de29b437a85a30e123f1471889c086df2b742d98f2303d227047a78b88830306041b58b4b0dea168c5118a17132e1c247738fc513d506065a58a17038e2d2c37886f50b2e0fa45118181172a0dbc56a4181838e0684601818114690ffe0808a4886d70dac1ff81bd0b462b6a1ffcb4b17f229fc37a83e90de21c241ff4c258bfa17ec781436b97f22d2c37a83e90dea2c34378836b15ab0f1456a43ff961a0dac1ac83ff1bb5300e36883e9239a327a5fccb4b15e12fde200822a97eb478c3804b4b8dea0fa41fb8b4a97db1af450f461b8c36019a5f5cf4303b92e5e35f90b11eb92e562b68ea6971315c47534b8598de29325bfc6bf1bd92d662d986e50b2e3b1477082070c9a1bfa5a5c70919fd2cfe1fd83f314e92bce85f867295b71c2410f4ad98f361e9256bc9f503ea3b1c0aa893a89d71984275917e95ab0d646ec45c3879639aa1b1c48120490ace2e18363056518e622e863895a7117431d4ad188ba029a567c6450d11013e027812b00f92b2e1f383509593153c2d242cf9b6a30641678d8689df0b0c1a8402b89de00ac2744abd802e007408b4abb8aee027c77144e98aae13a42d24ab9964a108c5984a098026006408b43db88ba28221ecc3db07b12ade17a8350953707ec7a8498981fa26224b8c6bd2551051619d833d10a500ce05a814509ce44ba002c033000923fe017897091fb0cf447f423b8b5623f201bc037047510a601b84289533159484b476b8ada1daa530c2d122a510ae2fb842a94bf0ba4747437986f24c2229ac06d170912a60a28e148523159429a403d807a0a42062c0c5095129767eb80f2936f1a1493448318ace20c220ac4152179151e2dd8546922b13ec8f448ff8202479a47ec5631ee5235e0ff920691a716d493f442b806e10aa466d0c32005019e12e80671d151f462d887d10b1a162c8d98f4a8fa316c406b84b7208e1f442c7883d0e01230e06b85af1d8a3b847a582030b1e05c4764489f83d2346243cc1bd22aa3fa201cc039211908ee2fb9103047521ce6a3826b1a6121362dc92948e2f1cc4599807713b115768a8855d0d1e1a4c690455d99c21a2c66f40958aee02540ee455394fe1af453e4385838a16dc7f39194823302447f44105815a041438b40f381e615740f481190aa623e443c884d070a2452426c8790ad6106c1e881712431154e079855d0232106c2a9886f109a0f448d081710d6a3d9a426c86f118623c208cc87301e6157410785e3003a174400b891b0d9a055408c8ec311f223c442986bd1099219e3158d24909f177c2e8889e909b03fc62c455d9112154e02680f38aba03cc2a9888710ce106c46b8f7511a615b41e891a111fa22ba3d7c3d1073e46822aec84d0f5e15742ef85d9080a47ba3d7cf2d1099154e4268f85109a06f407985752396233446b891b11a6401c8638171105e154c3d7884f0b321c3410f484f8aea06f48e585c10e1a088c5268149109d1fb60d787ec917b3c0c1d3853a915f106c007801f033a491c29f48ab9e1e21962ae8f2c909b22f420d800f003e21341e891a1123623fa426c8ab117221f47ba88650d7a16ac2b186dd0d5220bc3d78a4d109a22ba44fd19f113e26da509c0d9187522be4578661117926e63168fb2936f106c20f85190b6e1352483c1ab03d242a2482c52f1a4923a60b886b51365227e077866e90e3312c18f8c5690c31a0c62b40f390e2467407946cf837a3d1a079c87111d221cc07986cf23ae2182367c6cf03de16b41a485031372227c06b8836913f158c48386bd07e24a6a41bc3f1081d1b3e2b18837114d118e7a0846281e721c4474887301e6227c42383490a0626e444a84ab083646841e885df0bc61744453866d0d9e19841cf83a51bd103ce43888e910e6003c2ef801d0ba226dc39883490a0626e448280f3122926e62b9841b001e107c20e801d0b6e145426a8485090e134c07891a305360bf46d840f38b6607bc25580d70cc2188c079866d169526de20d85e30ba20f448d088fd0d9d))) (q (q (ReplayFast.packedGroup 6 0x1c047e9852300a202bc35d8641194102ce054856b016606bc0818b1d027e07ec0e68731069248a47df8ab516061bd420290cf1e0a31243d483570f9a3c5454d8fd30a460f9c30f806d06a20a920e6c10302460f7a09fc1af039a2a4a081c1af122624442b583f11e6622c44aa87a50f5205ec0b987810f2a1f3478a83bd07721b747958fd30a4601441ae8b3b0c3e1884312806d0d8e477c40e8b430fe61c4c157867d02060cec19440b3815215ac1588731009a29343d387a91d8a3b843e68f15187e087c09f80b31e3e3f4c291861f00da105c3989067035e07ec2db86f5080a149c4c584990ae61454244848d0862156c22a84e91ca9126657a8acd18920f9c38b44178b66190a09dc6830a06040435184e30276195c7f640b385621cc452687a91e2a148c037806d127205cc0bd87cd1fa6188430f856b0dba1adc35d87a50f2a06bc11490670f4e312420b88d116220de48ef878b0f1a2c6438e8721020207b40594417835e29343d2879507ee0ef43d48f150a4601b43e68fd30c3e08a483387a71d8a1e243cd81ef0dd6189c1ea90c90832105c47d831f0266477c26f89088563048c15883cb07bf06bc2b58f0506760fdc3d287a91f7a4a6c3ca8f150c5618a41de83b91272148c129837902f601f4396878a8563048c2b581af1e0a0cec1fb87a50f4e1ea47de929b0f2a1e6c7708f150c42189431586290d6e08a41de83b91272148c129817b00fa1ca439582b10e9e3f9c1bc917f043d0ac658888fb03de1bac1ea82af0fdd07d62dd86291e56112441289b51dc2161c38040a993a22cc40fa82b107be1cc45a083df0e62419c5918573035e3ddc5779229155207ec47888ed0b6e14540548b2d24e2114445940a9867a16cc34185030202137423c86630d8a0f9c2cd8d3b1c1631f456a870b015111e6351880f10221e24770881709c50f7e20281fb0dea15ac47888ed235e442c79688ab1fd22cb42aa85590ab619e478d84790b0a087c2df8b230cc213ec04892031f750ac60fa83cb13a206bc2b58b3111de23ac53e81e908061f143cc83df0ebe1d840bd81730f9a3c5478b8f2b1c623f4c29183bd07722c8c35d86b70c3e1884036825306f2477c3c5878d165a1cb438e8721020e01f4059c49901920ac405941f583ea27422c2c5bb0c5213fc7958449104626d43c4858483eb2cc458581f507fa22dc39886e520ce087c7f38b2296ef49c4228901d157d22de37581ef0b6646bc5968683116e087c8bf84fb0a8e20d245bc5191fce2c8c27f87b18aa234720facb3116161bac0d785b311de23ac53e92611fa21ec491581f50ec205ec0b986bb0d6e0abc15687cd1e2a3c5c7e9852319460ef2459d01d136d04fe10f8731116622dc7f38a850a1204fa5b7c3e721552da62aa8f1a9683167c10f4b3d81f60cec48a490b8ad601dc7b7490993ba242448586268b37166c5b78b77156e0bcc26c4b338b664b347bc91a88eff026c950477ba2620c0213ec67304f9113e0f785b10cc20b667ac820a8553036c33282a906620b643bd877f0f361f4c840844e9653100c11547d1906a1a0c2a3459f8cc2141c3e843e18b3e16841f04b15a2fe2b1441a4afb81f64792558c5b30d7e233a545c6911b65290e314879f88920cf43cf49d98e1e3422481c58b09c5165e2cb859f09a924063d38a4c889f0ff42274773820e402a3b6c33d19c903b61a592a681d303a407642a5854a0a841ca91768c8734642c786428ea71314184471786ae2a6a204c3f7077109de06a8202843f2ca43a98a8b0e2e27645a08f85162a0fc419f8afb148607bc37581bd0b66087c79987310f4a1e9c3d4834908122e143cd8ec50f9a1dcc20786bb03ca3bfc79580d306b605c40c58b3313064a8c3a2806d15621db4315823f04ed1c5e5a08b2914861d4c54589011206071c10f8731149a1ea43e68f150c4e2c540fd86f5080a3cb4455910b0aaa15642ad84790a463f4c2df806d24061c5a313ca4d0f523c543e687a71dc23b142d986eb170a1adc77f90c90e0205ec0b980c90cb23f4c3128621176242dc0d68eb4843f087c594413f949a1eac39e87a91e2a0d2403b8d2b1e6e072409f8adb0c4e06a40d6817b20711d4e6988b28843f2d045218d311516087c3a98b151f0a15ac4ec47538b6634c4545856b1e66159c4ec87a716661d4c780421f9a622a2c8d78b3d0b760fdc69a8e5f0b323c1419d86831f7a1e9494d861f0c561afc5588afb013a43cc2ad8447043e324c38789d916d21fb269acb3324de3c12698cec3148534be1f48cd89a5701dc908841288bf13fc22f89b89a47383c6a682d718612ee61328bb89a1b0c2417f87df244533e606283d899ef3b2c4154cf58cc218a46f94ce78b6a15b48498c25101926e62b4807b137133862e985e51019334e2b6911f0fbe2032668c683202d260e2ba81bd03b91dc62db8f6889d301942ab85a509d2260a215c771085530ce2b881d70e3103de292910d01ed30461638d92858b32a466482c519b10b3e1b28e9085930d6467342458ad63432102c1e90356091410241d9859e076416482c718650b266ca81d985aa0b2460841d59a6a0c7c69741a383b2068c0ea4ccf81aa2fc2211c505084612d2666c019001603c23cec03b033907d60fa879d2005332e02d8e5c998b0cb409b812b17c9330e2e5902c997f32fc132826b1725) (ReplayFast.packedGroup 6 0x1ddc18c48b18d5a2e22456c0bb20f5226688b83a50a7107fe0ff84a11e4d21de49287ef12e521d696f895a906f39fc36e481d949a49643d392df14dd1ba6761894e827704ec54846e79d8629ba20bc5b50a7a1ad41dec34908261e9c3d484170f9a1b6c94e86291d86294452d83c11d49094e37383490b66104c40e8b850f4a1e9c3d4858f0dd21e547628ee10f9a082437e92bb0db60324069865d0c4218a476182290c7a22b41fb817704a60ef240ec5b308261e9c3d48ec517f21f3410386bf03d23cac53248179d8625223fec57b09bd1fde61292428fdf16d42b687bc8fa33adc78e47978cc216cc3cb47bd9d6e1ea47994065880a07ec37a85b50a4a01947b483688f6f16d42b687ad9d6e48023cbcec51dc2473c38086b514d23e5a3c2c62b246a3e02021c6bf008605f42c78bf9189a209495d4527a4620f42219c1b71e3238ea1c6c6cb086646821c5c38b071a4a22032c5b50a4a07ec37a85a5093e1284202898b0a4e15b43c2901500423dc40328e5d22861e4e36591da8f1b1a0c772478b83f627da3c2c19b10991e0606b85070b6229343d387ad1d8a312c826820283fb39cc96e40e98a3216d4292849d0ee244240fe80e924a63a52320c5b31d8a3b843208ec88ee722647a5474b837a3bb43fb8571033214f43a583891df11d2e0de8eed17d50de66d48dad1ace0e641ca8383072e09446de8d3d1b46325c1bc8eaf25f51d160de8e2a8e7f19843e48ee1096249948e747378b661e120ddc1bb00411ca674a8021056a1ef2391d2df12010da61b48e3e8e430fcc7d0455187ee154238ec0d719163d8a38bc5250fbe3a12377c25115651b1e8e786b50cc21b1c380425384a62ec2376c4fb25ed1b1e95b8f9708421ff233ed11711d214e2321ce830cdd0ac615885c08c8305c41014627837a3bb48d780f30c4d18ce1e0809920dd189e7a18021032a260a1d4c3e707510b5e16b8bf2875309048cc8f9f0751166e2868ffa8afb16b4391900f0521155628c8ae28a8b15d468944e38cd6459a26ec4ff0ee5105e7628ee1082d128e2db84998a1a3fda227c5ad152a3b3c54c43df828e442a1eacc8f1a0214bc68543cf87ce34ea1dbc40503f60f921beccb919be09ac5cc435d997e32f20ddc013037634520f2c1e5135509562eb825486572afc08e413d8202140c195813d0d4a093c0369266820b041483643298b3a0872158c59904390abe7b086fc855b05fc2b282a59a3e3ea212ac5dd0d11091e2b2817f16b1084627f89b883cb091c53a418b8e963ea209fc33b0cc22fd209cc6d3022a0082070c54f0ee1010e2d98b96805b04e401682550e620d2407085750086062c7c286e3027d062e45c88b507ee3c143d287a90f2a1f340dc8f2b14aa2a142878abb0c3e18cc36d86e10d6a151462483570d6618c455f84a32111010e09c802d04aa1cc41a480e103ca3e14021813f843e16c406b813f03162c72021c139005a095439880e103ca0d247f382110aea16dc2e084f71fce3e140de834908261e943d487890f9a3cac5888b3700861a0c08084e50e1e1c342238b6b0abd07961a48a8f03ca3c1212ac0e122c2087c2ba8255235e2a4c19d83f70cc2102c8f687a50f5225ec3ca87cd03723cac52a8a850132024c9504255a2c2087c1528f85055e0cec1568b1d04aa2c62156c33b07e6102c3d287a70f521e5477087cd05590abe19d9161043e15d404c906f13060f040b882af163a2b941fb86610d7e47b2157c33b07e6102c3d287a70f2a1e6c762878f1dc245fc488891303662c0a156c3f322fe06e455a42a586762a4c547825587ee198427d86830f6e102a111c62b09d508461a98aad1f71079634181e51f1a087a0f2c5b702021a0c3d287ab0f121cf440a90e103ca04ea070c15501c1010e2ba8fc50b32170427b822301f61e9c3d58ec50e7a04f4036898320de05c41e08fdf02da0fa40218b0283cb145454241b984a23e447c341b383de0fdc1ac8e371e620df471983b7079e06cc0dc857d0dda1bbc2fa8255055a082c0178bb080d70434035418b83de20da09cc02d031629f42ba8b311f0a2c2c0f786eb03ca1cc419e83fd0422087c28380d722fe113c41a883f107a05c43cd873f102a260c1ea901100da0c8c09c42118b6e3f9c2e08b2309ee1434314879f1659079637581ef0b6645848d7821f165a13ec0e6c7d122fd062e01681550e6207a43e28b290ec21d8c10f87cd1e2e1f6c39e88151c862aa42db81b708060554398833d0aea23c4476818b07722c8c1ab851502762cb45bb929915f21aca0c5c1b70c5214247958823105639cc40a8ac704221a943c98b2c82f70d5c20440e1a4d61cc2059c33d195902a65b48f2c805b02a4059802d138e278476189a9080a038410f8661027e1cc48d7910b167a277209fca4d1f6e30fa070cec31352101437a81fb10ee21d42db8f0506760fdc3d287a90f561e243e6873d102a3cac4ea85730a2a397c398813b13ba49c42288771136e2dc480e83c6805b27841f8833f0dd607bc2d98b331e661e943d387a90f561e6c3c48ec51dc21f3439e881503ca0f548648eff22fe1c04795835b015e031c016818b043e195c4ea87450b6e145439b8ff701c2242419d813a820706bc2d981ef0dd63ccc1f888b10f2e1e943d387a902f605cc1ae87950f363b1477087cd1e2a0ef41ea90c91072)) (q (ReplayFast.packedGroup 6 0x40462746e98d5222ec0d689aa8d530cec35446e78a06290a365c6310a2a40fc0cf46c1835e3122354c6f5080a07ec8678f850796048c08184130f523c5482d89bf07ee0de41a883e719fd0bbe6438c8519860bbc344465f8bde171a31ec6bd0c1b158c20a45ef8ac61af419c8415a58a1b720d6c17f0b5a158c7ca8413035206b43d387a9200a3b147278f1510861b041018319039211ac20a4103820600b47c787870fd5171e081802c897318ac8fc44b389660f42257d0d107c50ef63ed8826876f10347328e30876b09343b5438589fa171a1bfc4fd24990df637a83b6867f00a43784141895e17ba01cc14100710c662d68a98845b17b453040878c66021a0f8cebf03e107d62d784b883d714641c241b38b561aa20b6c56b0fd904e62d9889e820719dc09c8103038a495c2898155077a0c6409c81eb0206055433b851324ae071427b85b502da0fc419f81b30cbe14f439286b506d506ce2da83e919a6339c533863d1e5d05b62d986e714e207d45394103827207ac0b686770b6a15b4761894f1286212442585b307e20cfc0818941076a14f40cc837d0d960f441bf8937246246e449e413983d619dc2da856d0a4a0c6448d81bd23fe04e40e292570a263bb4806819903223a4c1f48ce1004221e408683ef0e1a1c3c30d81b30d8e08b41ac857995fa2bdc1a78b00845b35c463a83271bc106ce92b81c510ea0cec20587a70f523b848928adf23a22c3a09cc1eb02da0c640de891b045a04e442e885f12e625a41f8833b08161e943d387a90f2a1e6c762878f224a06cc958898082730c6448d822d03d605b42da867709ee04e47f391b50b6615e40f786eb07e20cfc4b181cd12c915e64b7895d0cc21afc1fb8714827316cc18c891b045a07ac0b685b5037a47fc33b84f70ada15e437186d3201a33840c881390042123c22c870d1cb915e62bc896d12c215ee1f8833e8af3159c2bd90cb0af225922bdc95d0c521afc1fb833b10150c662bd83190c1a19dc2899257038a07ac3f786c796362c5c1a78b128c1b0c6433b857b0a26495c0e289db13ae0d3c4ef43198af607ac92b81c50f6e0c622c3c83b22fd0c6643a89c50632270a2bdc1eb02da21dc0f5816d0f6e21d448e43b5809a24620f5c1eb00ca0ed40e2925724c605541deca8715220d3c54643b582da1ba20f5c1eb076a498c92b816d0b6601941bf804d0b6a0ef432f853d033218ec392876b03b60e6468243bd809a16cc33b84f70b6a15b46698ce7077a2a045418a650f2e198424986bf0f4e1f5c69091010826150c8fe43bd809a16cc2b391250c521d543ec87cf10763ef469086c70d1e2a2453384490ff90ed60b685b300ca07ac1bf804d0cee13dc2da88170cc20df48e79101106a150c2b38789128e46d4414894a86ff013433b84f70b6a15b429684ab22c23f9c37189471296159c89286291e5616ec22487a9104a20ac3c78e6108de1084781853b0d6a05c40cc88cf220225042c3866307020dfc87a842b076a3df21bec6b50d7e14f44a041f59e56124c39f882483d719dc0b6804d00ca15b40f581f524ae1edc4d389a506331e5c94141f58cee05b4026856d03d616cc27b85b51232205c75b87550f9e20ec36341eb809a16cc7f386e30a32251c4a589190ace18a40fa85850d1e3ef2032cf850b6a14943c586770ada1b8c28c806506f905b62bd83bd0af6183418c891b03d6048c2b6822d037a0fa467883c30676104c66c87a50f4e0a0414b89870f363b1465e816d02e2080c7cb8ce901ae0ecc58b8f3115f915ee3918fe70af51c8e2b683190dc63f9c306891b03d6048c33b84f7045a49645268b1316722bdc3d281010d062b643c489028c1b183418c8f85077918367f383191f0a15ee761857a86331c8c306831903d616d42b687810fde2c5a391c60d03d616d42b6878113b518367f384170c190f9675b87a886330f9409183190eee0ef2306c1eb24b2275a1f2c33b0ada1b8c18c8fe702461ddc0f584130f4a1ea473983e50af62624810457b83d6496454343e5a24a275a1ded26b03d616d42b6878115190df637a81fb1e5a1014110912103862b541f242538a7a0e6440f41eb824601341be83bd123607ac116881d1fce15ea116c19907a219dc2da856d0a4a06f44c191ff103e12041e080a3002a200402c81ed8e1a123a0f5c25306fa0fa41de81bd0ada1c8c091833919b20d4c4c381711d2633a41168cd90b6633c4209829705320a2c14087a7173a34146548cbd1d8a3b845fc80290bda014430682071f2e3d7438086b703d607b446390b48af716cc38e8a4d226a29c21dec37d077a105c19c857b0be31e9c209457ba5be230c4e243bd9fce0ef420bc5b50ada1f421dec33908261e9c96f925913850df602685b3024619dc2da856d0a4a17c42bd853d03321b2c1e8877706720ef438e8417246246ec23f835304ae0df452943bd8b6a14f435a8fe7077915ee2f88f8504a7013419c867709ee16d420987a50f4e1e2477088c304a63f9c8da8a67151215ec08090a684a70ce420987a71dc216cc92c8a650d7e094c7ae45f18be20c623bbc5b50a4a01943c545f1809a16d42b685250be21e2c3d685b30e3a269a2f8c04d024616d42b68fe700ca1eb492c89a486330f2c1e28cf107da3cec161812306a62adc17982ed05be097c67d8bf1194e331c2f880c922c6) (ReplayFast.packedGroup 6 0x141c20987a50f521f3401385bf08662d8c5b0816c804f034449d8573236a2924249834908261ea478a87cd0f4e1f2428380d1114a22842b58fa91d6e3ef47188523004e292c31086250d7214bc03785a902ea392425880cb07511ede06889a08d43252406889a1148a27d475f8a2d0d42014c1f38a2121b21edc52546a183560d0420987a50f5639cc3ca88150d420fe488391c28d4319941a080d123921a8492784fb0c3e28fc8ef8a48929f1ea43e687a501a205b47948433147d252e2838665142525262db80d1129205544fa80a9235e397c5168a4912fe28fa4a4c0d1134224ec1a484130f523f2478a89471fce28fa4a3c62900ee14248ac4433888e10cc2464943958a4b724a0c199238a14f237bc5af043d10d629292891d4e10d488b921d0dee3a548754135825e04d45be413382662f8249eca3112e228ba492c5ab119d24762ba8983072e41ba48cc0d1009a2632489c02d146924462d5925e921315b42da8eb6920715ac0e8c1ab03a12406068804d13c90c86190890085970b2c5c149019c0e2f4c2358dfe85972efc1658baa91f70c2c1888d8e858f0b1c61748ef8022430213fcd4d18620b2c6c9426184fe0982474c8e9173922d613888b4823f10b408f48ed81720b9c85d48eb80ee2e72474cbf3024a3142078c2c301e10096028802491ab41f426940618e720182468c49d22c90c861908e0108da2f4218dc31b11a10c86233846917a90b361668e0e86370c84631831b18c90c8619283211ab9234663c8d79063a363a461c8c31c11231e7088d93064631fa166cd4d059a364a461cd91059a352a40ed161146103160628cf9103922ee19c8333125122e62dc8c24844b205c51b40e59bba352c1ba8c9a81c74054112400181c600040724025804a01f245bc45d0a3922d623580368883117422041178246045a459c65105c242ba458c02901ba0cfa456c47f1cf9227e001807c81bf02b406f4877806204d42568f4501c9037e0948467095a17ac06f48759252263c03b89fc89cf139c72b485f87ee0ff4511485d867a0cec498484b83321daa424c91f139601e44d64837906e03f40838978906f25140808a7a905318a44f645818c96160440ec0f90581205e35e8a348ffb1af48fd413f8b5e04fa3f6ca790cc229fa3f5c7eb00a6199452247eb8cc62b0a3f2c3a3074215023e8c7d123411f5e1e887d1898619da3d6c0d10b6216cc595479b82aa29fa3cbc5ad15fe1fac3f2875b1076082c2c7925e8083333402042d98b66198406b82d88f0f41fc41d47818d7a27423abc5750ead1dde58586bd16191d961e8856d0b6a4bc23abc1bd03bd1cfe0688a7f079a29b20cec0d1128a035c53c4169833a05a491340238046341a392c2d119510b5e68382d71951190e3ef86428e47036c61444db8586136a38ac64921111be6331866516551bc606880d501b625da26dcc0121ba1f7c26d44b7896e41e2377cebd20411ba62b888b11e151b3e29288ac8d8f1d5c354c73d2145197e38e8b068cb72cbc3738b24893316dc17a82f30931189e2b686e28b8f171c4a8807b12e9171e03b8075154515e68928974895f1be425742d98a0e322c16c455f907e05c43e9909907a114ce33089cc89d3035c55244b98f2a06bc20444338c3e3f4a1d4c65b17610d7e35a86bd0a7a00b204ac19501290ab607a85b9226d091e283835e83cb3c3473e410382e2260a067d025019e260a068cec302060ab40f285c70ac6034427481e507520ab42e385ad0ac6040c1238e5f0d9e3c0428d809b0b3205c47e292f307de10cc0f7833b08161e9c7628e4f041614cc063842102be122414c83c3247e1042219c8d515ce10460c78626848f46bc0f291610aea0ea415681030d8e15e41238633166a2ce455784fb0971103e7c38e651ef9091e19d81b987e6343a068c10301a20ab41d481e512d225cc4a7833b07e606f420587a50f521e543e681b91e56254c649898083cb3b0c20883a9055a171c0f285c7048e46bc1d482ad0b8e16b42b189c913be07bc1f88f331f9a0cec3d289af1f7a103c3c48629018e275c28d809d1fce055c57d89da88230ea415680d10b8e24945a589728753157c0aa80d1055a10442af81e90b8e16b42b1810312d20fec71d84330f321d7c739835712a6393c3d283c1236e0ea4029455f88220ab406885c70ac6040c7c2894f09d329ac1fb8f050f4a1ea43ca87cd03721b847958a570c3e2a1c04c83c11efd104676182ad01a2171c20884e9048e171a274c9ab235e10140548f0513be442c4ed87a501f64bb2208c24712490abe0f08486855b171c35e8563106d034619c80d0827b1a0c09e40d181a207a41fd87651d0106b633182af027104ee5ae841281a3171c32f841101a229d40f788bb0b5a158c19c8b3f149a06b420787a50f521eac4d580d70f121f3439e8815151a16dc19c8fbd1f0e3cac30f8a57150e4a6428a813a81a30ce415681bd0b5a158c08186a903de06f42ba81231e660fcc3d3840f1d8a035c77f81711306077c06883c1130e34ba068c3530e6a2d4c66d8cb90e1e1c2438686ef01a2157c2db821b09d11aa65738fbd0c5218ac5898c9315410ab62b182ad1e0a3ef44e487a70c5207bc76289d71e963f9c4ed44118672040c3548a6b0246158c37483f708221ea43e686e10c3e3e1c7958a57150e0f0494c811d1522))))) (q (q (q (ReplayFast.packedGroup 6 0x9c1ad8f75005a15b4292855f07ce0e8409882310e1a16a412082a7053e185c03343a39d6e1d547ef41fd928a07f47e843a18b6625ac5cd871d00ee2c1c7f38b048463009c1ad8f75005a04c4254823125121ad41d1836b0c3e18ac153895084632144429856d0a4a0e840cd848f046216a64a882571ff912a64a2840119e504c633b8cd7173604c409583cd17e2313c35a84a92341157e36283b9082b198c67d435b804e0d6c1f38415005a19dc65d84f7123e27042d489cd0cc245fc16c80d70abd16a633b8fe70a1a11964e586e7139d10561f386bd07a627041b5861f0c564a9c4d643d38d7a076c1d28cfc86b71b141e9802d0cee32ec1ad891e87a71b1433185b30ac61af437e883f10761f543e68aff0a621b6c0b884210c3e18a40ed891f13960d6c2444041838e03545f8804119190ee633987d7074a1f421adc663068603546d58c17099219ca114c9cd0e3a247a0c5c0fb06622452065c355183d009e0c5835b22c2032c1e98027045203441dc80270316032c1ad822907a60cec20987a51ce606ac1f680ef0a3203441fd92c9232e4b5c50e80fb093205621e9c35b0316009c065822907da03bc0c083e9109e14648b080d110f6279c4c686bf0ad61b744128e4f1dc2413c37e89f30cae03a426b89f1085a10544f683d30b0908a6232822907ce0cec0c64229a2c203441148ebf1102221419d81f088cb034423283e713ca0d040c6446581a245844c680d113d20fe679980d10f4e1ea477085c513e62264414884286b7009c0c580cb06b6254c0aa866101a2279c35f91d1036620ec4f987cd0b6a1b6c72f83f887734b244c9435b86b60f9c06887eb02aa0f9c06889ef13ca16bc0d9834113e616d4152894113190a962b591010d6a4a240b882a486b7253c45d8f488197062c09180d10196458428c80a91fce0fac1f480ef06e6057c17a82ed06960b7c1e3871b0c7637cc6a38d8b184e02bc47f40cb804e062c065818b235e03cc1f483ed030210140fd8f2d220a262c2ac81c30f16471c2df815f05be1f741be40cb81a20d6c1f384051156032c885435b86760fac48e80d106b6266c513856b07e2475c207929b043e27fc35a856d0b6a1f9492b91a1251220841a5839724750d6e068866103660d6c42f840a86b703443d387a91dc21f348bf8f2b1456495c51242e581f61bb20c5c02708ca062c17280d112120604068834908261e943d387a91dc21f3431e83b90d7e1bf436d861f0d160fe48ef83b706b50fe606892c910510ee61a484130f4a03444f38a1f07f247ac292805703ce1dc450e43b78a2a2b821adc9f3100e291a172c18b07d23e1406882e525a6245c2b5885d08290b96013846503160fa41f68f8501a20d241e284130f521f342f7835b1326267c35f92c722421b6c4c7837d0c3e0b9416f82a686b71f342db80d10ad60d6c2b68eb686b73c7c50f418b88ca009c0c5835b07ce0de6452818d81a2104c3d487cd1e56431c1bc83f903190de606883b71132282c1bc89ec876f034450889f306f306dc2bf435b8316119401380d106b6249c760892e86b703441ad91dd13d10d6e79987a70f523b842e287cd1e560344760818d93e622644f6418b88ca009c48e818b07ce1014452818d033f03444c88663082606cc0cf418d87ce22941e583f708261e943ca8ff3049e0d441bc418b804e119448e80d1045215ac0c6892f07e2062c8eb83b702e216a2114c0d1132a3ccc8eb819f8f52267c3e688991e5626620c6c0d1149a1e943d387a90f2a3b843e68fc91e2a251c0c68a250776431c515418d8ad60dcc06885c5035e38c429186e11f5208a435a807100de187c0b89289113628f444e85730a2a06341f883b8831b05c41ad8357031a3be43a187130156067a232c02708ca199e06886b912a6199c484495381a227bc9648a1a9213249c964892c8ccf293433387a68d730fa40688f850d724b4c49a89170b5e198435046b981a20d2420987a70f521f34333899b1582286a333cee101a2141c8e891cf0d722fb22f8c38306f9119601380d11212254c1f387eb114a17c40688ee10dfa1af44aa85af0cce1c04493858f08c92556068804d13dd254e06888bb1e6627a477b892e917703443d287a71ce63b8445d9003205e289a484c0d1123a24241f387eb0ce6229493e46679dc21f2406885070cce1ae4508490981a224244cd87a11329242606889091e662934497490981a21e9c3d487cd121224bc5138507218e1ae451549098f4e3b843d4917f0b8a242410f494f81a227bc3d089e892932284068892713de27a44f182238a0e088a45dc9ef22fe27a22bfc663068246dc7a9857f1e2122960688341069224aa450c0d111751ede33980f51c5914be297892c8d73198495e44eb8c521414275462589261892350c56b220118967f584b08c431f2477092b68b53399c398452fa09e1cc2219c6bf1d650ea63c7838080af140c10a402781a2009c1d48f8500ae27d2206d1dd12750ea606883e9145a247456b417595b61ea2013c9490d421edc0688a45004e10144558f2d221615643c585b51496436451083e701971fac339902b06fa0e0c67d402781a228b40688027147e18a4065893b235e0d3c52440cb869201dc5cd8ba125a22e62013c0d10ae6009c28d91af24ae292452585bb0a3e0fc44a7840c804f15cc068893b0692) (q (ReplayFast.packedGroup 6 0x2c7c8ef8b26848f3ffc48d85b50aea3f9c371824717f205c47ce928907a2421c2f2921d212210e403342478ebe209436d92bb0c5229dc59081e9158d06162d9857514c61c740f48aeb0b6e3f9c37185c115d22bb427b80ff089244943aa87f91a2e081a086d1cd005a1b6c411882520da3b84488406f80820604013806f030a04344e941e3a39a1b440d08c98821b25f45cd810d00ee15b42da8b251fce1b3c8628b2a830b06144af8043123d06162d9871d1736061402186bf139a33f47f389cb21263cf20c2caeb13763f9c03b8ae8821b4734945406f80820fa40c080270aea3e140378af111f223d44be8a7f03d23d9401685b50219059e4be86cf048e2caa039c7cd224a01cc592410d8a4a076c0f18fff02e2065c0d381bf129a3a54010810d0b4a12843d6406f804e01041f483ed030201ba095c6bf0b662fe410388250eb61b6c420862923a225d4039897680cf10ec03340738a722be41db406f8b663e142ba81db03c605c40d38559037e059c03982f505e601bc01685b51236065c09588511d2a00842d284a1018212944bb8661106e31da095ccfb021a22a474a80210b4a12843f6410d83d22e6c1038bf1024a3aea039c1db0aea078c0b381bf0ab205c4039885310a2401c01685b5032e3a5401085a5056a128406089770e2e19846d58d8d061a31da039c1db0aea078c0b381bf0ab2069c0b885b305b201bc01685b51236065c03988a90bb629e2039c1e91736081c66b87510256407a037c52d0d7a4a2a033c1ff004101060138067146e019c0378073079601bc033818500de01041cc8397251200b41c18067004e23e447a83eb13a643fc53f91af1df22cbc1e381af069608fc592851b0fc6057c08691c6830b009c48e879a80df01041cc8397251200b41c18067004e25f40c28b0d07ce1b1406a806f14fe22ac202837d031740ac885406f8b5a158c0f4806f04120f043aa8fa7155506162b181ef00de24741e08a7f1556400c8478f8680df16b40c2404180ce01040378073804e1e6c58691af015207ec20283e7165e2cac11086c50cca062a037c3cb00de16d402081c50fca19dc28984f71976495c0338373004e23cc47b83eb164a1eb459589d3165e0b0c14f91250b76112424987d90f9e109426f89b50cfe19ec2908b4516da1fcc039888a847f16ec4de404180ce009c020856d0b6a08fc4be8b0d0dea0f9c89b8ccf0d890d6e5928eb711321d547a58b2a847f01042da852d00ce009c65d81ef079625f41f589d305862e6c03a807715562c941208fe7236a329c5958b2f08521dca020c06f005a019c013897d161a1bd41f386c5047e274c0bf8040847f25f436280d50aea076c0f1855917e203d42db903680df00b40f785ad00ce009c037818593a605fc103905d0ea901be0f7891d03b629fc0b88ebd2005019e013806f00ce0e641cb9289047e0e641cb9289005a2564944802d0d7a05541ad8185044e0f9c24a86c486b71af48b0822707ce02a436289a30cc60bb682b8f5680cf01bc0138067054e08fa159cb1514610a9e2da852502aa495c0e289eb145e28c43c591250b0e288a11fc02700de03b451a40f782aa27aa076c1b30476195c3308663084228c42aa86c480cf03b401685b50ada1494037802702aa071411f80670dea0f9c3c580f70d8a0ee453c87ed0e45019e03786770a2603cc2da81c50fca495c0aa838b0ada009c5368b05160e449433080671076394211fc06f01da00b433b851301e616d40e287e524ae05541c5856d004e0f2c1f5823f053e0dac35a8066853f187c7f892ac80cf14941d688210336172c2e987df184a3fa4386806705464ab46f98bcf1aee351c3308263154908fe53b8c9114f103b6037802702aa03b411f9161044e02a47ba89a2847f03b40aa8185044e0f9c36286730829089e7ba89c083532c1c8fa8b04830b24743f681b281db1af41e5890f10b20dac1f581710c3e18ac0ed80ed135904c62d9871d02621ad441c836b107618a475b8179939a22644e541318b661c7494481711fbe1d5489283a322b503260fd837d21421692037c02700de0e641cb9289019228d440b85ab026205e41a841318b5604c40bcc3e7144614ac7784131926204c436240c987320e5c944802d1eea06a41cc8397251200b435e8563072a0e0c1b9835105860f9c17982df046224744ac896b14da07a47668cb519de2ff466a818502f2032415941a987320e5c944802d03521b141f38231044e25644b542318d7a4ba44e042278d7a0e641e08959153e0d1c67241a9a51200b433181b282630d0c672406f804e01bc49881310352157c17a8cfb0cc205cc51841a99226205c2d5835107ce0bd45118ef110761f344188a2f19f63f9c3308a3082e719dc7f3850d02cb28bc3738a328263217466b406f804e04c41188f75005a16d42d983730abe0b0c1f382f505da0bcc1d081ef00de05944bb866122fe2dcc41d8623224a25e48da897482cb3f9c24c897512f201c6341858480df07bc375867709ee16cc67d8b5717362d5496e86e5194e2fc432e865900e201bc3dd8789044e08fc064812508321da424d87130d0606a40b9816506c2139422587f2846308c40168cbb123e157c17a8cfb0cc227347f3849908c908c6118835107ce0f4c4e042318d7a0dac1e9861f0c52247c4e58fe723be273447e89ce8263) (ReplayFast.packedGroup 6 0x458424d815502e603440d391af1f0a217c0d4821f23aa085a0d4c0d10d7a475c49b89f8834f10d422d91f513dd05ce0aa849b22c2026c0b98f85122616ac35e84a503523b6c49e4173874629e2065c02702e60f9c7c280cb01a222940d3832f01ea19cc3f582fd013e0d5460f83790b6a14f41cc8daa86f3087c9808a1085fb212c17e432f82e60f9c7c2837901950bf6068845b0e62162451e41a7914a18f2065c1731f0a0f9c2ba80270d8a198c17e80f50ce6069c0658a35093216d40cc85a30a4d032e2ba802d0b6a200c0cc835f24661bf422e883f0eb2032a0d3c0f50d8a198c2b186bd0dfa20fc41d87590faa1f3483980cb070624f2065c6730d8a1bc40d3809f065e032a17ec17307ce1b143318f85004e16dc17e83f5146a14f444c86b5145e1bf4314878687eb16dc331835f005a1bf444c883f10761d643e68831034d0bf636286630ac61af437e883b0f9a41cc17e8a2f0707027c7c389fa85fb1b1433186bd0dfa20ec839883f0eb23e147f381a684473e1c4a841a792ea04e453b4173804e05cc06881a705fa094c1118a27145619848fa86bd0dfa289441d809f0f9a4a744fc4223a3ae0e0c04f822284a706f42da825284472284068821f0e62088c50143839096034410f8731147a0d2427542fd837a03442ba802700da16dc3718fe70b8213dc12982170ac61af48eb8a29144a1b74224862920b1085e0688a3d148e159c3148cf70dc1069e0b980d1004e069c026843913d225244f78349013e13ac21a41a782e60344013806d0b6e069c29e819911320f4435a8421042e10e421a88290ace142423b8e6110561b7210bc04d02e5069e0d3817301a21cc422d91f11455069e0b980d10b561af40d3843913d20d2439041a78d7a05cc013806d258e16ac06881a7087627e41fd8217013e289210bc629042d069e06883f510ba3e820b9c1a71262288c3758173146245fc41d87cd0952205c51a85630db905ce7f38173145e205c51a85670705077e2db86eb102e28d428f85630b56244441a883f1076426c3ea84910a62108417e851520e628ba0d3c1a703be129401684a98b6a14f41cc83d2894b25647118b0683bf06f42ba802700da16dc3718fe70b8213dc0ef82530059077e2b18959160a2c243148fb31cc615820d3c1a7094a00b42da835f03be12a2252c6bd094a12a60ce873e894b1af40efc1df119a123a0efc43b048e10e20d3c5b706be15d4013806d0dc63f9c252802d0a7a06641cc81df034e12a42b3862922ae20ec41c843b14da0d3458444a58aea16dc7f386e306be129483984a9960a091c53b44a58ec220ec48888390b1e10ec53681631611126e8b0809b1095126651886c5129624c224ac6f90de22fea247c0d10b66197a17ec4d305fa1352237c0d11129119646f80d11121116e53e80d113e5112e06889e8887725ac068892e887325140688926886b29dc06889ec884b25d40688932882b245c917899a87a715d42da81990b461d921dbcfe70b6e15b4426928907a22e5437180a12122116c3558cca875b3cac51f43a394ee47d453e43a18a0e142458f4395a1ee274c4e589c10f02274437583838c5224921bec02d239a3b421bacfdd149d0d860aa8a4e861b05544d142f58e3a2732179c90f005905e61c585b30e3a21bc43589c1139a05e437587930c52159c28488cf0d6a468494486b3084205c47ef87551f9211bc2238449139e2afc2cd429f8ea21d6c83692e083fb25ac20081fc842318b43e18210848f400c4668e730d7a4b740164213836627420f1ca770dce29ea0eec62903131ff448841858b9a443a0b2cb9919be09c465240478a66274a020c5250c85009e0138041008e05940bbc9970ad6285c51b86bf02ee0a9c4988185145e3f9c0c48a30830b19dc27b856d0d7e18a489286db107620ac8e88e611462242c3718a3282ef28dc4cb8a172586244a0b2c027008e010450b83e9146e3e144f581650b6a0554498867709ee01bc51891d1106a20ec3c487cd224a28bc8da8a33092613842a18f1e82cb011c013804107d23e144f58a37146a01bc7118a3080df055449885751fce1b8c0b240478082009c1f4804700de05dc0c1c1830b6a14940e2878b0f35060e57889d302fa0f140f14177804e0104023806f07d201cc033412b8086298a082c6bf03d216cc31484ff0db6449441188250eaa20ec5fc82090dfe060c0bb810480e716d42928155038a495c3c58a7714c639d453c406f87d245847c2879b02aa298c53c86bf23a220fc41d87d50f9a3e3c36d802d0c52495c53b4047808201bc02383c480cf4734016857d234e26ea023c04107d2009c2ba8f8500ce2bc44be8a7f03d23d9401685b503d201cc59580471e962cbc3aa91b501834494592407383d21b8c0398b2f0ec2058a033c04107d20fb401380c11f0a25140f4885110a6257c2ba91a7005a16d433b8fff025613dc0b88f9d03ba4a241e886e9210e069c90e90910842181c0338977223e1984676862106ea1d7c6588213225a0fbc39440c18082009c1f48f85030a469c0168fff123616d429286bf0b6615d41f681810e3a091c46f8a79053e05c47ce86e9210e0bcc83a91b5086a3a543948b270b4a1c3c07f80c110c10bce0b883d119ce2c7c73e8629195e0dd4675429f83d216cc38e8bf9040e1d7c41287550db64aec892861f158e))) (q (q (ReplayFast.packedGroup 6 0x5c425b40c98072022400a807f004e0fac06991af01e6032401680c58a4a15b42da880324ae19dc3f28719029e054c1d291a1101a4c142e685d306063fa438480c4819301bc064803881a71fb45368a79021a45fc016883f10761d643e68fdf02e21dac944809d0d6a420c52740398112005403f806f004e268c4e68047235e273c27d80cb13820f9c202910b0d8a19cc01c814921ad032e27d85b30dd607bc0e64089802a01fc013806d0112032c1f380a90d8a198c086802d1132419421a40cb8112005403781c5005a032648782268113005403f806f134602a40e280d2802b01fc037801507ce1bd43628663011219cc37880f5169a032c086802d0b6a0e2c06489451e6a29e2044c01507ce1b14331806f004e0224086802d077203fa086c6bd05d902262db801507ce1b1433186f500fe01bc4d1891f03f60d0c06a80890cc6084a00ac06f002a032c7ba802d0b6a15b4086896b12ee04c675b8586821b16d42b68131091d032e2d98228802b01fc03780270b6e04340658f75005a15b44018899208a028400a801700b6017c0f68e5c819729b406582f2821b247c0bc80d3938207bc37585b70b661e0401683951de2147c2b185730a2a20fc46787d50c3e0f3429880c7084213544028491139e16ec2c84089959615b489b8041183d01fe013806d00fe022419d8902811301bc03f820f123101fe037807f02ee055403f8a3700de24c406983e70d8a198c0448931132e3f9c082d067145d034e037807f146e265c51182b300fe288c1f5820f00de28dc01380cb03bd01fe037802703d201fc1f683e90586034c2b5837d03560554036867701621eb41da81a509024a02069c1e913a626ec2d980670ada16d440180d3020a27347ee91d1135a20fc04e87591e9e4032082c9d300ce034c09189bb0d7e21ac434886d10de060425580e9139e04144e5809d222e26b40b8929d17f22092069c9d3123e167c4e680b19fce09341db407f82aa02c41f386c50dea07a4037802700da034c0d5807f005a15b42da83b9226e125407fc5b50ada200c2928fe70f26028402d805f2486397438583510ab9034e48f89d301aa167c0d68663139a1ad43c087d1234219dc2628bfa816305540f4820f00de009c03680b1035601fc01680cb01a62c340d4897c81a701b410781e9035601fc01681fd00da07a40d5807f005a250c24740cb8b6a15b440185251fce1e4c47780a10026016c02f82010e0a397424f91428163274c12389c081131edc518407f8aca0aac0bf81ca80df01bc06880cb004e01b41f48f8500fe022452289f502aa24ec1a4850708261aa43d5408980fe032c1f48f8500de0344013808913ce27bc35f91d11fba20ec4f187cd013e20a436d408982aa199a03fc0cb07d23e1403780d10aea009c036916100fe24ec4fa834904f901fe8b080cb07d23e1403780d1004e01fc21c89e706921afc044882902750226068809f258e278a03fc04d00df01bc01380cb07d2458404c8f850f360554531837514f101be065802700da0fb41f48f8500de01fc51b897d14fe2cac0f485070d8e3d2a03fc07f142e28c435f91d11fba20ec4fd87cd013e20c4517407f9f0a01fc01685b50aea200c04491b5201a334c6738c3302e202c44bb8cf5084902c616c8f3d163d01fe03f897712be3a8c8e8408981e615d42da88030cee147423d8089090246841e885e50322096c0d1870d0e5101fe2b1807f14c606740c3879680ff167c03f8aea80df069c06583e91f0a02c403789ea8163032c1f480270b6e3e142ba806d0dc63f9c2e084f7016225144bc84250892159c31484750f7e1e2426e40b18aea3f9c3718f8503c616dc2ba806d1f0a1b8c7f385c109ee0434401852501e616cc0f480b115d2236459086bf01fe0a7c1038171223a173c2eb85dd0daa07fc40081ba816316dc2ba806d1f0a1b8c7f385c109ee043431480b115da1afc08e883718b2424c62a40b18c52159c0f485bd0b6603fc7d9834d0f7e1f042a481b1036a41b43dd88070c822ac446784190162125c33f80d3119249e2086c02d0ac604345318a7b14ee3e3c3148ecb0fcd0436016856300fe2bb457480ff0c520432065c027019605cc06881b90132026c8b0849b02aa18ec38d809b204a228c4538a3f20c629144fa85051e42385a0dcc17301a2032c013893b069206e415889f504a6292c2b182df0b323f141f7840f081628143d4809f0f9a0eb216fc0d11f0a28b449d8a450a0e0d2445388a30aea17041b18087140a120c31582df236a47e452442dfa0c60d4c6e041b982e60344065893b06920ac44fa8f851fce28b40dc8a3e856305cc06580d1081909f62db86e31fce17045248a3f09ee03fc22485670c523ed20b9c0cb004e05cc04c809b255a28dc01391610936026c812802d0136026431d88f911ea1e6c5928b2b1e4249020b9c0cb146e032c4be817307ce1b1415886f904fa2caa158c0cb12fa05cc7c28a7f036e15d4013806d0dc63f9c5978b250ace18a41a64173819625f42ba8027161a0fac17e81bd02e62cac06b850706aa0ac42e091330b2616647e2870d0e1e186c61e8c0b067a0c7c60d82df18250d564be88f511f215d40438483155618ac1a383530e6a4532197cf8715550bf64be8a7f034e06a65fb8b2a834f25f40b9c5750dc63f9c32d40cb804e01b406580990136) (ReplayFast.packedGroup 6 0xc1c89e8035849a08fc28f8131141e16ec02b805322c2264401a84490c5226d2029c053047e1af450691bd006904c602b91af0e75015e362805706a2229402980151256091c11f86bd1b72259c6da87eb093a16dc28684a30262235202bc057132213e4495405780a6015c7c28a0723ae08fa02bca0f1256279436283fb04a6015c3d242539dee24aa11fc23f04a615b401a825b235e3c6c36280d1141e0d3c506425b848e1b14068892a84a7240436242478f66091c4f2824d81a21b12123c247024615b42da80150a4a06f401a845d0d8a18a41a483510fee36ca123c0350d8a0344833899081db16d4076423f8d8a03445084203865a080c109422981a22902113c8bf01a221fa10bc1b11b8e37343468dce836306c434b86911ba506c60d88dc884272ef434a869b1c49080e349869d1c41071e1c881c683ff07a44d890f0820303f408089f083fb4834411401b80362af419541f58ada19dc78184f7213107b634b8db283cb05c40f1d2890d6a03fa084c2510211073e2d0859909aa0bec269416582ca073c5c98273195d077e1cd854082d3130c3a9403b807605a2008c01d0022002400c81c8839f0594137826d1741073631583371ba1072e88d8e912231072610c8854838f0e3c0f2853e83771b248d541b9802a0b3a0dac393071232aa0cac6e71609063e249897880d7026c7808577037a3bb46498195031e06b403541b38ef60c22035c0211d3601aa0d8c68b1b9506b68ba832904ad06a629285fe834f0054955418b9156062c69d41a5802a0eaa0d1c0151a0d067e00a8cf0831b00541d84183802a0eba0bcc50b16ed05de2da8cd2805700ac2794175802a464a0b9c01519fd059e00a8cd8827714243cf4131893a142c7228f8b1fed01be083806e82570f0440f4119837a207a084cfe50c5e01e4415877504e9041677e893881b7036c7ef40ffa16220e207ac5af0c4503b628480770f9a3f2478a8f251061036e77d89388113041c04440c58b5e1892058c1e90ddd01d603a887500f2266203ac1c700ea21d2044c4490ace16f40db86090ff101fe52480d1165d01ce53f80d113e901be26e9041213d017e0ba8a4c80b711c43df81010d062312023d0492061010602f8e5a807316ac37b40278ada200c050805b00be397200ac02700fe005406880390082011c4fa91af1492034445388a30ad601bc502840f08be0fbc08c8a3e80df02740388a3e808f0054020803901a201fc037802700da011c1f48181011246bc20281fb221603cc1e29105131604240a48fe90fe219dc048863b0e361b4403986bd1be9022606889e700da10ca023c01500720344013804707ce02248d780a9080a22ac88582f90fd60cec1ef902b0be236aa044c04707ce0054068807f13ca198c1a08041036627cc0c689ef0b5e0a92023c0410ad6005401c80d1004e01b41f58047235e022406280b11456388c51340b1a3ae02c2062d1af01e6031401340b181a201b403983f1013a103c5014089a35e03440e28fe700e6475c5148a25035e08fa039c0d1042e291c27f8a3c808f005402080d100fe27a41fc894e808300e400a80d100fe01bc4d0898d235e267402083e90152101488582e51335010600a80d100de00e403f898d235e26744d08041132a02a41f384052216266c3f5833b0c6e03ec2d784fb08f1010606891af133a475c4cf867724ae13dc8d891f8807300e400a80d100de009c03680890082011c969892d1c6220947278ee10a5e474405889348083009c036801500720224068807307ce2294020892b0cc606cc39880d38ada03262da83e5082502260688041127501ce00a8039008e10ec8eb87ef0e61019e2da87bc808f005401c802700da01065268f930a4500e6037801501a2245c1a489a1004e00e44c986bf0c1a267c058866680730054068806f00fe263401c81fb0dea245c1a489a107ce264433181b3133e15b42da82ad00822b2c0cf84148073005403780d1122e26841f48995069203441f891d70816267c3d387a91dc244948bf89991132266a00ac015146e0054037802700720fa40c189d315e205f4036897d1f86072406b87491656393c0588f8f166100e6037807f002a00e44e9802700da29fc8d78b2f008e00b42b685b5038a495c33b8719164a13dc0b886290d623ca2023c1af0ad601b40bf823f039e2c94393809d105e0cba01cc047002a009c036897d00ce07bc58683e70dea1b1406a81af1d66419c01c86b5164a00b494491a10ae6226424085b5072e059a033c97d004e019c016856d0b6a419c1ad406780da16b40bf874c808f005403789d2807315940bf81cb04050056037801502ee005401c80ed054e244a01cc07f002a27ac0378027126200e41f3840503f61b1433183430366244c2b685b5071601045658dbb1b4a36ac1d983c7050e35aa01cc01500de265c51180390ada16d40238899026228c2023c931020a265a01cc01514461bac0378997102e28d42d590b124bd005603f806f004e00540c083e90072011c8d7840503f603cc1e2898b1fd201cc0478091239a1b4431d92ad1be9011e09589a30152011c0398212807316cc01c80670162010c4af871d15d500e62d9891f00ce02c417a401580fe0054044803901920f9c3628663021a00b429285b50f16198c0138a7901b607d42da856d0b66495c33b871909ee)) (q (ReplayFast.packedGroup 6 0x20ec3e68791107e1f4c2d786610dd6088c398867707ea05c40cc895f0d7e38cc4af43f589ee4a241e886b50842455c25884250926143c4bc4223926219842b18d3323ea3b740b8842512be46ec11143ed83ce0e162da8525074a0fe457683ed1cbe257c2818fe715d60dfc53183f515e10dfe2d880d7070a0dfc0b887cb09650fb61fc8aed15d2112427f83a515e216cc20581c515d6124c330927719ce159c769842107d9102e4af8ae907f21b9c57643f98ada16d48da86e315d62bc4330927702ee339c69043ed89560f440b886770ada46842da852515e2447c33083a507f20fb457643f9874a0fd45318155070a257a1fac3a509561e2c065821687db144c8da83df12be49dc42b40d98de224c406c8a3087d709ac69643e987d2357c1318bc087d309c41328bb487cf027c78943e581a201cc5958b2912f90f7e0c086ce879f1944322801c8773228c06888f4876f247c0688916876b1d8471443b3851e17ca1d8c33b067a25f21d7c33b12fa0cd455543ad81a2291202ac02d00aa28d21d5c9d101a2267a1d4c1e713750e9e00a8b5a858f36441638db0869b066449f42bb98d631a43488c6681f30d2c1ec834b069a03e415d43a583ce285a1d1c12324d9079e06883a3125a079c8ee89e6874703440f3815513cd079e0f3839b878a067a0f3c0d1037a0cec1cd892d235e45845108a1d14361bb4330868309f616bc07d86a30f720874407821703ce1bac2a3439b81a20cec1fb85751f0a085c510839b143a1b8c8778a1a873723f450d8fe70dce2862013c5b5004d005e37a80168113140404441138466044a17fd0dd05fd08d611a86ad03b104f619e813c856715cc159421189fe0842167c219059d0c16600830487332c840688a3a825b00b45154075824604b4068807486cb0d941e24041893a16dc02042778ace296209aca3f01a22c92099c6bd04ed04b62e38848825304b45cf813502522e32096c12d02650c5666c872517e504d609a8cc5173d04d6662813482271844089418b880a062a050c0d107e61bac799813f0f4e1ea44cd8ee10b8a267c2bd91251326266492d819e808f0d2c26c40418082011c050404180b20102161cd61062a3682052c45d0149084e6aa846b176504de6c48dd7063e35ba097c4670bd621da094c12f02522e02096c12d042504ce5f281370265037606e8bae85230cf448f41918322008213bc17f0522393413b4217942a034456e4213998a2f940928c1a8407085c10186990425038607086e2828b0b0c0a2439785864c2a0e7c2c31d2d00d60e78034872b438c01a416982d200d2008c011006907260e48034834f069c01a418b8586062a1c8c2c30ba90e3e16187ea855b0b0c15642cf859e00d20c6c18d00690e2e5b7803485570aac01a41d38586074a1c1c54500690df61e7803486f30b0c81b4375858642ea15ec2c305790d6e1618f0686ab0b0c579435185863b5a1a7cfc100690d36161865286970b0c8504343a33200d21a0c2c323090cbe161902a86570b0c8d6432985861872184c2c31cf10c1e334803485e30bc401a4243848600d2173c2e700690bde17b803485d70bac01a42e985d200d216ec2dd00690b8e171803485c30b8401a42b7856e00d215cc2b900690906120803485770b0c15d4305861200d2181c66b00690bfe17f803486030b0c33742fd869600d2073c0e7006903ae0758034856b0ad401a42fb8f9e12d217cc4db1a1a00d2077c0ef00690bd6240898285e71c6c40541f983f20082176cf1f0d7e0ea4412423d8052460c11e42d39a0e32a41698cd8822719440ec400f801e044a035c00f00d5072600781c880c3003c03042df801e1ce2071c00f01c50b3e00784ae8567003c36540e9801e03a2158c00f0e950aae00784e282f3003c0bc42a7801e21e2043c00f010d0a9600792f8853f003c85c4287801e474a13ec00f22b909b60078e9484b7003c7f44253801e18c2126c00f157d064e0078192847f003c78441d9801e179a010c00f004106ce54e8a44828b39dc02940f394f203444f7405781a2220a00fc233045e12ec86e8034803b0c0442d80348037172c8914017802a1014774400f802e03cc2ef85d90ba219b4007919d0c6a006c46d88f911c6141431486610a26386a00dc0d10ba21764007919d0c6a005c2ef866d01e6229c44a8661111a144c738400f801e246c2e880170bbe19b4007841b003a00542b683d1234222bc7138393074e08fc0ec80530582006c47c88e31daa222200dc0d1250a2a6c43e4017801e189c079400f801e094c0a280d1002a178c2e886cd01e6177c20e866d109e015c2cd801b05d60bdc3878d3b049a21746de83f3110d003e129801501e6106c0078a5d002e49148d1919d250e0a5414d81b2802f051452e80d10ba203cc856888d14ba096c0a280d1001e007c00e8017049a46f45db425b88de0512129c253118217442ef8675034505160a288f884a7177c2e8866f14b905164ab80150bc6174436685df04a6213c52e80570cde051417b8db884a7238c2e884ab0bbe19b42f186cd01e6106c1298661233a4a1c856814523460a6c6ea425391e247d446d424d801e007c00e8017114e1af45db401b81e6178c20e85d10b36006c72d4247979611ac6e1423f90de034443141d9908e0344429413183b20c1401a405781e6106c20f902680a7) (ReplayFast.packedGroup 6 0x541f04579802a348a17cc01505f10af600a82bc82630054098455f802a2a6a1b7c01506dd155600a9302869f00541a7454f802a34ea066c0150199152600a89228a8f005494b4305802a0c1210cc0150431151600a91488a8300548a342ff802a0bfa29fc0151cdd14f600a8c088a670054618452f802a2dea295c0151a99149e00a8b788a4700547064521802a37ea28ec0151855142e00a8d788a03005470244fd802a30b227cc01518f513ce00a8df689d700546d744e9802a3402272c0151c01138e00a8d7a89c300545ba44df802a31f226ec0151c05136e00a8e0a89a700545eb44d1802a3842264c015186912ee00a8dea896f005468444b3802a3522029c01500a5007600a801c896300546ef44af802a37e2255c015188912a600a8b4687c700541f144a5802a381a24dc01517a9126600a8db2892f00547094495802a379a247c0151b71120e00a8bd888f700546f64479802a354223bc0151ac911d600a8db088e300546be446f802a2fca22fc01517a5114e00a8c9c886700546314429802a32f220fc0151ae5107600a8bba8837005460c4419802a2f0a20ac01518e9104e00a8c8087bb005463f43d5802a2f8a1c7c01507b90de600a8d9686eb00546644315802a2efa187c015171d0b7e00a8c50858b00546d342c3802a378a160c01518d90ab633181a2854f114c16f4245802a340a102ca9f01a227e209cc02d0b5a41aa099c01511f5038e20280e281e30b0411f8f0e81b303044fd4033802a186401984e700a502ee088912a8047005409980bb01b223b401140bb826649b41d386f509a202ec0784133802a04cc27782c2826700540998a5f09de0c52099c01509de0a9a06acf8501a903c61ba80d989de091416240d581a203542db80d90445035609981e901a21bd4156854f0ada244c18780d501e208144e940f1802a07a418780d502722fcc3ad8379017603c4420804507aa1ad47e3430f81a20edc7aa897c855b04cc068830f076e25f41568f2312bd0c3e099820f01aa088c00a80d10dc620dc08e8c50855b00542e080d1076e25f433181a31eea4b2c1c784c30e622fcc8d088bd061e4c0a111c22324da4b2c5fd4133802a034437a818b0872268c03980d50266116c5f9856d0559103e0d7833b188d103600a913e81cb005407243df802a341216bc01517390b4e00a8022858b00541624271802a0b5a0bec01505a504de0be813681bb452c06e8bb9175103761388872805f00bc06e439b87660bc21bfcdb1151636da1b6c5d30bc219b41ef430f8c02192c180424386e20db415a824300410c2e1328d6a83db0c2c34d81ec8617381c34c8db085ab30c46088db2848b005412242c397e64b3c66c42a79a0e336416a8bf2849341c47f38e7a848b434c16941cb817240a20d0c2c11c821bca0cbcb6716ca1a2c5b541918e1e45e46c04187832e06420bec2c3061e0c2c6c24163847e1c4209ac29907850306274895080df01bc33b8b3102fa01fc51b8af1030e473436880151c1a327c0d0850312fa458427d8b2a80df060451b801500de05f4289850d0a1e2cc44be8b2b164a339c2da856d01ae18a43678c3080df2bc451b801500fe01bc59886d1239a061c06081a1193d030651b8f8f0fc239cc060807303d205540b1897c81833e141248b0c80df01fc57883b9002a15b41cd80c1161a01bc0de83590d0604d44be82a70e8a1c3c7498de0826b2bc40608b0d06b20e6c2b685b5030228dc00a81230dce04d428a91bf16561b3c74980d7184101be0608b0d00fe28dc039815512fa0dfc595851500de2c92060c39b018201fc51b8f8500e605544be837f165614540448b2482fb158c57886c3146e03043fa8b0c81832bc451b80c1206a2cc2060c17d15e228dc1f7840500e6091406089d282fb2bc42b685b5146e060400a80c113a6072c0be81af21f503067c2926312fa01cc51b83e51dea3f9c060876086ff13f41bf40c3818639b2205c00323010fd62fa85f71c310f7e117823300390e3e26492ca85db366418f8d7e855f28c427d8a3284471be4068838e831f140c2848b20823f25f40708945041624c479183b70b660dcc8f9818f206a1cc45c485d7023e25dc8e88661107e20ec3e983f4823f0f4400a8fe7023e4b044ba420b8b6a1cc4157840b12e9063e0b8897d126203844a28f23076e15d435f837303d216cc8f984f7206a1cc410582230786097c0c789771fce1b8c4ba89790ace18a422482ed220209dc331842a831f1afc2d991d10cc220fc41d87590fa61e448929079070225d421491b5031e12c2111c01512fa0dcc5bf8ead04463f9c4bb911f1845088e4ba90930c52379a105c93101c225140f480c707be082c7f385790ea903860708731126225f40f28f851eea0eda070c1e5002a34ec20281fb0dea16d4292878b1e5a038488581c315a907964b5897d03ca088c8eb873083cb25f449883b703ca3dd439841e5876e25f449885b303de0794082422392d625f449885b303de088c3bc895e844724c42d9917b0d6a3bc4111883b12ee455c7f38424855f15cc35e85630b5606dc2de89311da20edc81a895f1fde25441e085bf055d102e4be85b723ea25da157c563013e1c7c30f906b0dbe05c421082ae87f31c5c61442238cc216bc498917f107e20ec3ac87d304460edc48787310cee26141fa4223a2fe)))) (q (q (q (ReplayFast.packedGroup 6 0x2ec06880a9004e005c49d80d11f0a26842af835721da12e43a340c1817602a40688a2c817702a405d80e1002e2c3205dc0a9004e2c347c2906713a502a601380a9017610ec06080db20ce270206dc575004e159c2848629032a2c243718b07067a036633091d8818302ec06880a90876009c42f83390e8226542ba833901a2159c28486290dce476451486610dc6289a05dc0a9004e157c1ab8f85017603041db81af1e52208c3ca8408818302a405d9259004d02ee4328f850176009c1488f0f0cf218a407085090d4a204c89280268177009c4328f0f0cf2038403b85090c520cf4352881910263ac43e387cd20e620c448985b51e4902a606080179f0a101410c855f0a9e07ec37a91af0152062c796910b1156096c88290cf01d6070c05d8e5704aa090c90f8017060a069c0a38075078e0372060c027018203648d78b0922c2334458340d9818246bc5848071138103068d780d114521a0c80b8585144e45844ca40b182620bfc302866c80673bac01940a7866e01d2021c6610345009e060802701a2010c2128435014e28947c2855f13320d5c36040a7804e034451f802707e6034405386eb1e6604fc3d38a391dc214342e286771479010e02180b0818301340134043841e009c0688a3f235e029a013c027084a010c4e58b25027a02c60aa84348087009c2128a2f164a010c58f80b114ee46bc1cc80c1164614942da80cb0f162c12060ca2f02fe402459240b1945e02c459185b50ada100c06c90f0816328bc0d58f391649010e5178b250b66009c21285b70a32010c21a80db164605fc060842101621354063840303fd02c60bf85b3093a0e6408380b081b7010c21a8a2f164a250c5828043086a28bc01384250ada16dc46c86f501d20e6448380d99d6e1d82060c043086a06ac2278a2e8087009c2128b25145e071459180a9121e2c12013cb25018229dc517813d1396009c7ba8b22804f28bc0608a77027a272c0218ae90246236429285b50ada036c58281fb0046157c1be86f5080a433c15b82b50b4a48a475b849115461f64013819b0326038c07d811501b1009e2b681c70b6a4a242d18389046a03c411f8611004e0a8a06dca2f018229dc09e89cb03c628bc0608a77027a272c0b880da827b28bc2d98f85160a0ff40f781f312b22c8c09e81990b922ba209ec1bd0b6a47fc33b857513061d5c944853b246600f435a836b02d2261c95640c1945e1f145178b250b66030459180fd03d21d7c3b18ec51dc21f6c1048f4b040e031c58f817125121ad437f86fd0b16195c25180d98732063c85340c181fa28bc06089cb0aca40840bf87611e2a3e92060c563145e16b429681e902462c947d586bd15d2030458f80d9160a008c3cc87c508062a8c3af876307820904727873d0f06205457f8531027a05c42108399021b05d47ec40d9a1864272060cb250b3e28ba053c0d1014e10d451e85630d7a03044cc8f8508c62892060c0d1147a1af42b180d1035e1b748eb8823144a1e540bd855e814f0e6405385b501a2266421a81bd23e613dc7c28a250af6079c8fc881f07821c6a053c0d1073210d40538a39018220f433084fb058503060688a390b6a14942a3917f1449029e0e28417084901d611080d1021a03640538677021a01d411080d101b24ab431d80a7155616d42928aa50a260d845538547040a07bc29380f4814f2a8c0538aa480eb088406880d9154604345528075014f2aa48fa8aaa80eb043411080d1018201d42da822101a20364551810d154a2aac33080a702ee068a053c6610a0a0d341af842122ae0bea03ac22101a2254406c863b255a01d4053849a81b3088406880d9152e04345528aab23a2198441f81a30fa61f5488f8f8f155216d492b80c103e9036611080d115560884068810d154a03642da822706be397c0608951079a2a7c7c28b29149d089e11080d1021a2a9406c85b5044e08143728e5f12a1089e11080d1021a2a9406c86610442034437a89ad0b6a15cc08683c71d6e1d843e28a4f1cbe07ec06086cf07f1036611080d11552089c11080d123220434172820513660f340b880d91e020d82172c22101a204345528f85149e0d845948950821b3f9c08642279eea26b2086c63b044203449568aa3021a0d4c28c84a509fe2a9c8d78360821b088406892ad0c762aac551822705ca25448b08519135a129424c81ed09fe1a540868aa709a201548d7870f0e0e03a4527852108020812172c509067a1b9c6e3850d154d0b0e40a82b186761ffa110c9fb140a0bcc4f18221040a0fc48eb82b105861c3c25d86830676280416291af06a5088617989e313f63e142af898f06ae06bc1108c491251088620281fb13f646bc0548a0104420b944ff42f3809a27ea158ca030b6a27ec11383c7078645ec1a681990d6a47cc02689e31f0a0ac44c18205114212041f882f286ff11d420c846909d505160a282fc802b00541bf4321802a0c820f6c01503d90db600a836c85ab005416a435d802a0d72176c01505d90b1e00a82c6879f00541e7427f802a09fa165c01505950b3600a82cc8b2700544614145802a05122c8c01513b1163e00a88ea803f005400f4395802a0e5201dc015007505a600a81688023005400841c9802a07220c5c01503150c6e00a831a8b1300544634587802a23a22bec01519290b3e00a82ce87c3) (ReplayFast.packedGroup 6 0x13bc01281e7028606a207cc185004a079c1cb8192804b07e40128141030a052c0c980f92595052e01281410c960d6a07cc64b030a131c28b802703be03e2012c46f004a15520a0c271004b06140f381f9004a07940c9402589ee079c1968237004a195c0a082db0efa20440e2853d02960f5419386a28283079c16b81c5004a05041cd818503ce064c0e981f90296071a0e9c605004e13bc0a58517086619c41a8887082830b5c0128605038a0614092803b0282074c0c981eb004e145c1a88429064e0c741bc41eb830a07720e9c0250736079a0a0ca5f004b0b5c0e2818503a6079c0d1819303ba009427184e509de052c34584f9064a137438784f2804b13bc091814b03d605043d1872f03ea0f74219826b004907d60a087a30e5e4b9412f85f283d70f54299853d0d160c94264870f0a390796147863b0b1a146c2b98e9e83a70ecc0f341c583ce09e42f9418583f206140f381c5008a054433b817b03a617f48e084c103d5074e0d185491166164c34b82cc838b06140d186630cca07942db851909b20d2c0bd8052830b061496581c503f106160fa8603040a39ec221843d0012130c26584bf03a6009c2a082cb08da0d540c2827e840b079c27792cb0996397a0ffc6bd005907f62f981e683f313bc0f341f5899e4b2a0f9c48b004d079e198816683cb0eb437c41e38c5601d20efc4a909c211ac29741dd85ae0f7c23584e8833710640cd849883b30e740ef40f981f20af20e3c3dd08d613e20e0c3050c0205120dac4750d1e136a0d4c2df06460dd20d3c453120a13920d0c495058a09a420f419b88d613aa0cac4750932119c275419389120c840134191838207e20c7c0d1022a1b944e9418d81a22c1c2cf8b0c810f3f9c043418b946613fc07682ae82ff18a41ef417b8cee09220bbc32317cd0516182922305fd047e8ef80268117022c013411988a2009a070c32b03420ae4971403b8076047c1db80e1128a24c40f4897d04163dd4398856d0231047e01d80e1128a24c40f48145023e1e644a841458076079208fc03b023e257c1e0893101c2251401187c50ebe393c0a2834307161ad40b881990e6216b43814145807625f401d811f12be24c4011824101c2251420181b70f8a1d8478b8357077e093c0a283670f9a40cc37a885104160d7c36c85630ace1cc4013852522f60f9c12984a720ea06d401041458c3e18a41f380268077051421d80d1127601348eb843900761cc20bac61f0c524a640134145809a10e42af8f8506ae103c1db403b81a200ec21d893b01821e8449a403b81a200ec49a81fb0ada16d449d8717008500ee0fd856d0b6a034442285250dea02a47c284050abe16940d48fa30a7210b488b851506d21abc24f839300760acc7f1413f8ae6009a09ec25108ed04ee53d80d113e1046675b83b4822b266c06889cc820f099c082c2a100e903fe1b3838e81ef026c01340f58912009a078ca2901a22c2204fc09f004d033e93185130aea033c3bf40ed9fce009a071ce5f002d036604d809d0e6a01d41e38d74819f15cc2288091090e012c0228431086e3fe49058595211220248af8145060901868f084ed0e0e018405e8770816b114472285730b6e1a1c342870b0e0e033405a80bd1fee1dc493d85290499033603082a50a5210bc0ec40c19fce005a05dd089004d021e51b8027010e24c42b3801713d6419c4cb80bb03fa18a42b385610db2113451a40bb93d6285c0fe8f1e810f005c07b40418b6a15b401386290ace3ca48ec882d065a3ac449c817107a2234c73e82f8802f009c0548017010e265c0208071146501060548017010e265c01391af01c2142403b80bb008228c2015c70f0e1200aa05dc0a9002e009c070850910ba021c4cb8a370c5219848fa86a7146a03b44094087802e02a451b80270ace18a42ba8087146646bc37180e110ba28c428480d8810f1b9c34180e1202e207200bc0a90176009c314806f002e03044e98575037a021c8d7863300fe01d431d81ad07fa1a0c12881911b05021e05480bb0182274c0de857500de0ee400b802701c21424066802d0dce01fc37186d30762033c59582a901ae2ae48de86b5021201d4043818d1c4e30da066c1bd015202ec03785b5023206648bd91ff07820e744c1807524120d4c06640c1804e02a405d80c116563ca4411882d0f123ac487680e1235e1e3403f40c18176009c31480c1235e071403f802d0b76112428f89b4818302a4013906701c102ee05d802d002e1bac0ee80268177005c37580270176159c31485b50b66233c558835f07d902ee05480bb01c246bc060801703de009c07180f100e22c9a078cc91004d038e01389cd139e198431480f50346488429340bb81c6030400b80a9004e01dc05d40e3818216d42b680170dd602a401380e301c2036c2d989cd05b2159c31481711cce233a071c0c10152009c07889cd0ace038a078c67709ee46bc06080a9004e15a40718b270c5233dc79440e3818216d42b680170b661bac013866103461f7c40686b50c52233a06dc5b303de03fc32681048183005c05481c501c2030406d9067004d036e0e280e10b6a15b42d981ef004e159c31485090082273c7d987c11d8a3b8441c86b520310106286804108bd030605481c501c215b401380770c5204ec37189ce81771b944e640a9804e49bc79980178182)) (q (ReplayFast.packedGroup 6 0x35623e8026810b021401340cf8ade009a065c455004d02d658380d1144d026e4e080d1132902662258a6c8123273c068899c80e32374068888e80af015c465406f91c20344449406b91ce034444b4065812207fa016c62b00c900ae8e892af2021008e013851b0075005e04c803a802303440088017005a008c0308f75061a005c01680110046018435e903501a205548b08a630fda03cc8fa80271cbe026c067802502760e0c34184fb249201d2011c017005a004401d802300c203447ba89a308061f141158761022a1f347f38561004d008e00b80110046009c016802b0f8a1d843e690c700c100ae068803b005a16b40308553005603cc0ce87ed0a0e414c41290c680cb05d403a402b81a222a428a80b501a2154c01d813b023a20dc341850305dd008e01d833d002e00b481a801101a218a408486e700ea00ac0b982bf0806008c531813b00820f0412080f30aa601bc09c842102e20432015c03b0dce005c0168011008200ac3e287610f9a1584030402b827603cc2db849d0a1a00aa020d1f500c1005e00b802700ca00443ae802701a2268c038813b0082419c01d404181a222a403080270ada16d406d8a6d0dea03a407987ed0a0a0102032c0170b6a14b400880d100ca01ac8d083d1069a05c41c280270ace18a435a86d9104a3b843c788230f2a018484991d11f8e13941c080f31c8610aa035c065002e009c008806b0076055493180f302760256341901700c101ae00b80650842009c00880d107420184314809120fe1d843e7883b20a21f140794065802e00440329161084200ec19e802700c201ac94486b500df142419e86290dce455c13b87611026111c60186790b361f1409d406b804e14dc314809108f6125c968848e80cb005c2da91a1069a009c849817e802f3f9c92b806b0022005c20386f507de01842b685b5007601940db822b0f8a1d843e68eb7022a024407e822b03d2034436d86dd02ea150c03790b3164d02462da80d106be1afc1c2406b8022005c20386f50b6a01d472f92eb00c9005e2da8011002e0afc20186f51cbe019606887ed01e601842b685b5007606740a888fd0a0e04ec2878c3b0fbe457c38a866c802f16d400880d1236a397c08e80d680230184035803b0022005c2b98f75005a16d41dd80db00ca0632008c06b0076034404880170ae600b429285b5012a21ac065838d2096038c4e081fb01aa101437a81bb059e004436b82a681c719f40c740cb81a244841e289bb0abe0b244e04095812200b400b806b007603440de8f85018202541c291bf0d7e05c416c8b0707fa0d6439b40958b6a47cc0cc82f50699024600b903500d600ec19e80cb01c606f47c280c112b2024410b80f11926025428786d306a64452071c0cb206a03444e7886b075208c4035803b067a07ec06a84050abe153c37a90cf002206e41b382b7050e01d41e383531ac5032e035803b11fa02447f38114812303447c280c112b22c1a035c0d101c6005c92b8e5f0b320184016903500d63dd40488f851e02256497988cb0822085a048c06101a2045443580cb01222702035d257005a01848d780d115da23940358091139e243c07840e38b6e038a048d1af080a157c2a78f2d1156096c357855b0036044c04890f2819b145401340b5819a49c4004801901690336228850f0ae63914938870b23c228243428687019904a60f681a281f304a406cc1590075035e41b8c528153122401380a901ae03e45e340d788ce11b45e240a9891202a401340b389fa12cc16884ea8153371c5e484691b810226261924a80ff1314746407384522c9a037c5030a0e06140688b2680c302a40688061007601bc00b879a80df018401d806f0ae63c6a037c0610076146c2b980a901a201bc1dc8b2b00e646bc035925700fe274c59885bb09f61a0c0d7856b0a3e03640d981df0842111c18c90f31c9e187c4128fd280e702a406880610f3600ea030c0a901ae01cc0f481230f8a100c07e8763102a0184013808907ca0ec403f85090c52248406390770945018606b8073015207a43cc807502460ee42b980b300fe143c22883e51ff6396c0bc870b0a520182059c0a901a202cc7f38b2a81af048c09e8017024602a4068806f0772274c0d68b2b2452035c03a822303ca07bc58684050abe153c71c910b220a0d9c15a82b70386094c14f8ad483cb02a406889d3035e06b45958c6f016600b4842807e835b06bc2b980a901a214541dd8b310a3e416c22787470e4e10844178fd30c3e2014242807f088e16ec0b6413d802e15cc05480d100de06f46498075075e06b41a9813c83bf16ec1de854c83671224243861f088e26d2054ca3703ca01cc05481df00fe06cc01d850307fe1a0c78287a50f1243f468841e583be01fc51b81b300760d2428183fb146e08547c141b3946e077c03f815500e602a47f3851b03660fdc34187b083bf077c01d91af02aa01ca0efca3703be01cc05491b51fce143c2ca8a452112141c2a841dfa3ba28da0e9c50f004d071e0368902838b3f9c2b688b9248506d65ee831317fd06a62bb802682a315b40a841858a0e140c52041518b6a1b3a0a5c1b51a35050e26f84db064e11c20a0c2471b9903e66df846b1b8d00960f38025028222cc07c82d30bf2073a0a0c1e709de05040f3802521a612dc0d181510d1a09120a0c4b703ce) (ReplayFast.packedGroup 6 0x2dc2da871680ef2d345a4812516a1004e05e801303ee045a02fc3e9174a0fac69c405d809605a4182801d008a025202cc6f5002d0126800855c801f0184025800f009205a407886610346180c02ac441008a0512024c059001e018402f850d01e219840d186030cda457c90f82e3088200fc02e8629009200fc0048007018601dc0f38055022e4bbc2c4829903c1030e18a84d309360c7c142841c80bb01d431c862d00b9017e02c800f00b71b9c0f54059801e0184210817902b203c40f584490d061fea007c06109ee012c210800f02f2056402c8441023a011401f80490b6a15b417c832d02aa01d4316805b0cc21884949405b8c5a01cc3b3868301e608444c1811480b3012c30185fd03461984039805902aa01d400d862d12190166182801d0aba053c8008106801f13dc030805b0842003c01f8363088216d42b686030c0e068c785866100be016408a405f83ae067a007c06100b606341a4858f00be068c3308465022a25540de80550da604248b48fff001e161a02fc58f00c2180c32a866d0882047432380070012011402485250b6a16942c3928921ce1ad44c181fb022a005c2d7872080b7012c0b4815f009605a40cf829902fd016603b805e80971084305804b00b23a1c052817b09ee030c22081790a1a016c1a48167051a0a2c5cd80770dce024202dc1e703d615a403b844900b5030e0bd84f700b201840698e87084203340e980c30045031607888fd03d5030e06180f103d6474433080c481870d240cf828b02cd00560e180150d3a1a5426840a5814a0164305804b1d0e0e9c07c810d0c52330426184c5097a04e47a6806101a61afc03285b70302169406181bf038a3492061c22f030e09f40618587051a04c209cc6290c16424489d83de81f303b4052c0591d0e012c30590710882029414581390059029602c8e870c16012c0308441014a193c06986bf08f5029604f81da8147101400b40798abe005a02cc24100b201d483885b502f60764456923680b30904025860b037601640ff824880b303b41208ad30146090403a862d00b2061402ec0790935016602c82410c16012c08680750c5a06ec2db80a301de05e402e82f1094637c423984ff012101760bc807501f2029402e81a080b309040258075014601640d6862d068e057c93a41ad82f205ea051c2050c16012c0d6824100ca03b408680a303fe06fc40f4205848201d4032860b009606b4076810d00f207fc5cd405980b202920ffd20f228a3c32008c011230d07e6008917c831700440c540878022021a017c011005d04be008812e83eb00441124101802204020f7c011116107b6008881681bf004406f41278022049a000c011000107ae0088a3283d3004452341e78022265a0f2c01113d5077e301830083870054252869309b506ee09f856d021906de15680608367068c34584b6835b06a42b8810c833b103452f82c6833312747fb830309aa00fc0864191827e046409140d1813a03420c7cf85002d057603a815f0169052e22381f282730cf40b3412d8c7218543088ffa82232b4c89d839102a9040e0aa807481f7180c07e4057899a015a078c0111461034e00883a481a301d405ac16704be029a04dc14b11ae338c34d8d2681330bac5f74095817245a2046c16b03ae0e1c3ce408186de0e3c00b4057827e03342e0403b82f200ea016c0230ced005e00b802d0cee008c0bc815900c202d466880f0802f04b403086bd002e04b402b808d0b56030405a91f50cc204fc7188081104a160c37d408d802e04b404c80610d7a0044511856b2199020635e851f1c623acc11d882300da1184210816d088e03a202bc02d004605e402080b4805b00440308a230672005c01680d3025900b651183390d7a288c00b856b10be4a6a00bc09b002e023405a8061012a015c04d802d011a02d403086610102005c1a486a71f12206a04ac8fd01e1023604680cd0a1a03c404d86e7002d0236660809a8103026c283801680ab00fc0248982807703bc01d401780ca02d400b802302b20254078401780c2015403a8065016a005c02b8025009a055404c815d022203ec37680f080ab005c02a802323e601842d386770aea18ac04080d1009a28ac04c8103200d02065118b0b0eee04e436f817108421fa407440558c5e019402a80b480cb05e466040558a0a159c12f80610cc247d404082171fca20948ec87c91dc20d1402a8a2303320f44032929081033f740304017802e015e0088a22802f005c03a80f70102023402b862f031e06f40c8814722ea0ccc1288ad31ad1063e026809882e716440b94123804e470407440a38246028a0c6c123116d046e091811a830b048c568415f82460d4a01dc15f0075055e0ab803a82b7056c01d415d82ba00ea06bc0d70075027604e803a810b021401d40f781ee00ea077c0ef007505e628c803a82b3144c01d4149829200ea0a9c153007505360a6803a829f053c01d408f811e00ea0aac2fd0075020e041803a821f043c01d4111822200ea073c0e7007503ae075803a8103020401d408d811a00ea085c10b0075051e0a3803a82a316bc829407f808a01fa09ec5ed07e9028e22e80a2823b117421e410d88ba110a084c45d087d009e246802681fb121401340e9890e009a071c47f004d036e240802681af1444013409d813a009a04bc097004d))) (q (q (ReplayFast.packedGroup 6 0xee2f680f905c600ec05681f9005e0dcc12f862f01ee0f24162403b81f20b8c00082c1029211d2000c69d0002011c07c82e30c9600ec66e406794be03e4171820d020d011e34b81a280031a7434b84f7008e000403381b1065e31cc06f8329183d019e00c861f084213dc23380f5000202742f94001808e187c21084f708ce03d42f586910d2e000403382e105ba310c6029171181e099401b85070205019e00c80470d2e1a742f584670002307c1738d4109ee06c430f842101ea021404e807522de0c2a023c0f905d61a7417185eb08ce106c000c019095a00c421387b50001010608c80648077180c05b402b913e00ba004c061002e19840ae83490346002406980dd00561afc247847b01d20a041764009801a057412080090782005c33081a301c20134078809301b6010401d818e8083116c47e80410276027c0e98108802f005c8ee80f2802f005c0c78008802f0574004801723e203ca00bc1bd00c215ec8eb80d3025602ca007c6030caa030405d400980ce045430f8019001a18a4315813f00ea018400780710146016403c800903a60464013808b012e011c00b83f71bdd01c603380a100c101be1e8800701c9019e03081150c5204fc1a480c90cc201bc03881af03e203cc08b91d700ce02ca08bc07906ae3122064c061022a18a409f80c90dd629343d387a91dc21c042d38eb70071032603081150c5204fc1a480c9022a18a409f861f0032003408b8245009a001c0e9845b0276147c85290c70b7601b4411814b02d9045e03c8357081d04561a4811500ea059c0cf829907bd045612f815c801b01fc0304009801a0022062c00d018901560068054822300341bd410f801a1102086c00d074501be006806e80e30034038410b801a048a084c00d0321040600681c081ff00340a240b1801a02c207ec00d06d903ce00680f281f300349654039801a00e2078c00d07a503be0068d3681db003475540e9801a48f2071c00d243d0386006921481bb003488f40db801a183a06ac00d2435033600692168187003489940c1801a457a05ec00d21b502de006866c8167003410f4091801a0452039c00d00e5022600680f0810f0064122407f801a4b2c1564019801a141c00c821f01e20d2431e8060803313dc33b400b801a0064005916880f701a47794045801a011408484410c0e4a2203bc00d07b5003e48c81e6801b00340768509001e0912032c13f01f9016e06581f2802f0d9400b40578372005a023c1c9002d00fe1f0801680770f2c0d24035a116005a012c26d002d007e1e58e4080370f5c00b400f819a0034286805b001a013437380c1027500360bc80ed001e006c00685f9022100360438061001a003c19680ed003e13fc03280c1012204ec2b483fb035615fc0aa807500f6184a00fc01b001a003c076801f02aa0e440128acf028e0a0c0a1401f80ea18b4252401b81da003c006801b003e021c03a862d065a129427f80650182024409d856900f6074200fc1b702a9006e007801b02aa0a6c012401b95a603b2006c00f01da015c006801b053604b42fc85fd09ad006e006800f01da015c00f84d70bfa006a00fc00d001e03b42fc801b825a00940aa400d801e16dc02b849d09aa128c301801f0182019400d815702f617047348ea102161a1c38381bb0e1e073c564800d00160aac0aa820101fe01d48b783c901b9007e01f81bb0b81003e060805701da00ec023807701b2003c03f8016801f007c0078303060e08fc37a908b0166022401a82e907c502ce00f800f06060c1c11f908b0096022617f8089020e40044688ef28113184489d407f803e003c1818307047e0f2c070839500960dfc0c9833b026609840f284010a1501de02b801f008e003c1818307007603b403b82ff009600d42cb83e302c6005c03f808903ca10040ca851d0a4212bc09784f28113012c19d819480ef015c023815b0b6e03b402b80bf0cee06648b5404780ae03b4012807709ae0c14023903d0c1616e4086407780ee0bfc1a0862905a901de3258a5f06b6077c03b403b8e1e1c24076862900ae16dc023803b093a3fec26a855708ae180c044913b05fe0b5402540478262011c007403b80ca03b402b803b0662067427f81eb027602440e38024807716dc02b80b305fe012c26a84a1007502ce18185b70e12015c05981cb007700ec8b5815a816703b402b84bf01121494086803f231e0362044c3d90b01015e077808900ae0344012405781de01843318057034617e41c8913a81130224077405781de015c044c14d0049015e077833100c2198c02b8089099e18a46e6408981de0cc40ca80578112027402b80f4811307f40774081835203dc074400f801e135a03fc611052a18e203bc40d0166119c2a2405d856a005a00dc459021e13c2007c04b0609001e007802303a60334003867900c203141fb8172800f003c071800703660f7a004c11511fa0242003c603000e003c06686550cda191c00485bf0b49004e45580168013003c066921500ba0b8c17b802303a6036c2c3916d0026086c0fd83710101001e007802303a61564292859d003602240038009023608740808b4e8037018400785250046074c06680e301b6065c00d8e8d00fe001c004811b00ee198438780f107ee2d7a04ac68303d501760078023019a0354025805d0c060514022844522d2) (ReplayFast.packedGroup 6 0x92018cc1d1b9e34fc27381f918e100b629f81930a5602341bb84b08027004c03086bf0009004e17f8013006200dc01682450012053c00181dc805b00dc00980090006008c0164037806203e400980070c06030419d8dca80630bfc07c80d30026000c0028061001600dc0188444806f13dc01685050067468435e80b2805b002406880f480531414020818a8027004c0608603000a002c01280608027018404485af05fe031c001800501f2195c00580130a0e00a401687c9096a0d3c2108491092607ac08c84f5018607cc06781ec805b0224283881120bd00a6044850700521f2440892d4805302242838423096a244c21091a080270bfc00280f900c2002c075801300ee0092010d1a11225004e03080890b5e000c00980210232035c32a80648027022407c865703d6062c249834f0f961f243ca87891022479441386a3062e152c8894003800a038c32b80610c3e03bc2fc86450c92000c076913b0d7e008406983c10026062c04a81e70d3e3eb47e9401381de191400980d5019a03e4001806101c617e432586492276001435f86bb01da097c14e828900421adc31f802d00660cec5e680291ad900ce19d8d42805b3964016823906760752016c7690d061a0403587f28053014411e40038026031c30f80050cae018400580030012141c19e86a710221f2425a8421004b46840f6401381de192c00980ec8043035c05d401385260a6417f4005800a004c03a80210bf20a4c14c80fe8043002c69280210012004c03a8061004a0a5c013c0c50c52047a012c02100161db2010c01300ea001407c800b02aa008400080b105fe191413d81368043002c24b401384be03b40058866800b035406680f90016001400180eb0026009c2478479092e140434e88b50a46053c2414005804a2044071800b000a14140168021005100b606386570a0a406c07c80072342244c0048159056207a2014c00b0c52387a002c027027e03e417580cd01c6002c0028acf018204640e980fa800b04dc902825d00d2001402d4027804a209441940259dc2195c37e8060804317e489d401d8676374200bc33b039a351401b8dc48027022406680f9000e01dc007860300e6030419d86831bad002e35a800b0c3e018436d88251dc2005c00982930202031c010801d0cae1bf2010c0030a0e19840a8401d802e002c009829302fa04042fd80eb003a44ec0878cc30f5e424200ec01d005a1b4200ec0170016004c149810101d6007405c829d01fa1ad430f80610db62094770839f071217ec35a8023027e009c364803902163bc42ad80cb004200940b740278226026a009c00b0d6a004a00bc6b500160a64009c0131fea2b4c016400b8016005c014800d004e00c406d40278066002c1ce8017001a055400e8027029e041c0ac8048804f0e7400b800b00c200cc006815504060f3c07e80eb01ce0e241cf86b5004e011431487af0db6330c01c88251dc23bc434480590076020c010870f00ad00ee10181071de61c3c01f9164804f027409f810700f6009a019c00b002e00cc1ce810102aa03e42bc80470c52008c12240338016005c014c0dd212248740db8155025215740ac8688803f018402180888017005c35a800b00c2000c0048661003e037436881b70052040401e804b067a03140a081d3015100a600186610a0e002419680c5005205d47d786da805300240f3867720ce074a00fc00900c2000c33085af0d6a0f0435081e68017002c1cf80dd00c2010c001400b818e005c35a806100060024005810d0a0e19840a888250dba15ac2b181e712260f041f683d11d3a02940374017803e01d400b802906b900c63d7802b800e19da014c39d04963a1c1e886d0803f0f1c03a862b0a5e15d412b40178d6a01d40098017078d004e03a83350025005e35a803d01ee18bc36d882b0eea01b400b8101065a094413a4017829a02d2009c06100ea000c31586db0cc2141c7d74005800e009a001c0170111000607c80010bda00ec1378003000a0bac2374005815a00ba001c03b0d2600c4009814918ae004c07c82e3006200ec000826f00ea023c0418149000e17b41758a5f0466007c02e802102c20f5427c822d005e04043b4800308261d3c00284ab02d6013c20a401f802600c401d800104de17b40a480f905d62f6c01780ab003d004e31480f905d600ec349800104de00c400380130066035c800830f0bda0cfc014876f0e5a00ac03e805117bd00ce30f8b91190632245f4840b03dd004e07c803b000209bc52f82e30c3e02fc01980750542170c314806301ae004c0904031806203e417582e301b2187c0338014809f0ddc8c44001800200c6314809d014e00ea000c03b0d2603e452f82e30c3e00c43178001000e084c019804f08d6317c38783171aa5013e5c5870f062e2eb2019ceeb0209000601d869301f20bac52f82e30002187c019403180761a4c07c82eb14be0b8c000861f006200ce06c80671ab100c601d869301f20bac52f82e30c3e001c06b8033006240045d3804f17160c4c5d1404f8a6a013c62d83110e1e3172027c04f0e561ccc09381b480631a4c6aa8bb318c2301c0188273009e49cc093403381f2297c1718107006632ca01dc0f905c600ec52f8ca4807703e4171809901f20b8c0008475007617b452f80f905c6187c00381650832066c275840b005d)) (q (ReplayFast.packedGroup 5 0x60028003000e0a6403a861f0002018400580090dd6010c0c480b322f61e140484009800a001c0018299001a0004030800b001e0044569800900260e1c03c8171009a401c22d401380460f1c07b87e90101004691c923f0bfa012c088823f101202f402980350036060a007c003000e0a64005917b078d001e006800b000e00ac8d04007800a018400580070cc202cc35e92a4800f00040d140058002007a001c001036e003c0028003000e129400c80010006001c094400f800a000c0008061001e001c094829702aa0024013400f800206da002c0030002001400785f302f9003e0008003000e068c007800100c2198434b80890a921c3c1fb8520801f078c25240058612012a001c00b00060084030800301121984000800b0a5a07b469440038002002c0028003001e0024030807f02aa1af400880130c52005a009c00900fe055400e401180860182007c0030016018403a86bd10cd00160308003000a05c480340058002002c00280750c56069a002c28b034615f434c81a6800700040058061034619848d080b28003003c00080f905e2000c00280610d7e034c12080750c560d1424c400f800a01840f6800101f2012c00591a08003000c00280e301f201840008679002600940038603016e192c007852b002a033435f815f00ea19e42fa8011182a05dc0a38e89170e098c606401183f2004405782bb028e3a2402f400f804a180c07c80070002000c0078055010e055200cc01902a90096009802500c2001435f80d307821af400591a103da0eac73f8fd2804b01d4002800300164684030802509ee1af4059850509f6019408c81e8804b00140098025001646840fa83450cae1a9c40987cd00523f940114029804a004c001800501f2002c6e382e3019a00a2012c06100120014005802480270004001800500c2002c315862900ea003c01b8075013a008c07a400f8cf203e4003800f012a00240aa80148003001403086bf005a180c0608001019a03e41718003000a018435d802f0032055403a862b1b3e356c0098c40805f03e430180c1000e018470e8d591b3a30f43158629015e003c0178009018900b60028061001600dc0184029805a355c09e802880630004001803101f2055417180e30326051c8b9831b0e1e32da018c00101f2055403a800301c6054c12c835c8053366c61c8d57002702bc00840018006001407c80610016004c17580ff0c0600c40438001005200cc19d8dc6806700cc28280f5013a01d41a28c1d095a3702014c08900521292018c00b00c2038c0028003002603e417580ff0bd2180c018803780120092018c6bf01f20bac00080310676) (ReplayFast.packedGroup 0 0x33e00040018135000d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27266 : (runProg 6 (evenMask 217) (s27266,get4 s27266 0) p27266).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6255 := (m.poolC false [15, 27] [46] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6271 := (m.poolC false [15, 39] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6309 := (m.poolC false [17, 27] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6553 := (m.poolC false [27, 53] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h27 h28 h30 h56 h60 h64 h78 h80 h87 h91 h112 h120 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have u126 := (R u128 (R u127 (R u112 Z3293 112) 127) 128)
  have u96 := (R u128 (R u127 (R u112 Z3300 112) 127) 128)
  have good : Claims4 f s27266 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3765,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z665 u78 78),(R Z5081 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u23 Z1586 23),(R Z6937 u30 30),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u113 Z2553 113),(R Z7777 u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z172,(R Z4145 u78 78),Z172,Z172⟩,⟨Z1020,Z5277,Z1020,Z1020⟩,⟨Z1876,(R Z7143 u30 30),Z1876,Z1876⟩,(R u56 (R u23 Z2794 23) 56)⟩,⟨⟨(R u23 Z310 23),Z4625,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1143,(R Z5636 u126 126),Z1143,Z1143⟩,⟨Z2056,(R (R (R Z7363 u16 16) u30 30) u80 80),Z2056,Z2056⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z475,(R Z4874 u126 126),Z475,Z475⟩,⟨(R (R Z1333 u28 28) u30 30),Z6719,(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u45 Z2303 45),Z7541,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z774 u80 80) u111 111),(R (R Z5125 u78 78) u126 126),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1731,(R Z6983 u30 30),Z1731,Z1731⟩,⟨(R u60 (R u56 Z2633 56) 60),Z7837,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z189,(R (R Z4181 u78 78) u126 126),Z189,Z189⟩,⟨Z1038,(R Z5371 u126 126),Z1038,Z1038⟩,⟨(R u109 Z1925 109),(R (R Z7293 u16 16) u80 80),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R (R u56 Z2862 56) u64 64)⟩,⟨⟨(R Z352 u87 87),Z4744,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1162 23),(R Z5754 u96 96),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z7388 u16 16) u80 80),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z3328⟩,⟨⟨(R Z508 u78 78),(R (R Z4919 u78 78) u126 126),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1350,(R (R Z6774 u16 16) u80 80),Z1350,Z1350⟩,⟨(R u109 Z2326 109),Z7630,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3879,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z920,(R Z5165 u78 78),Z920,Z920⟩,⟨Z1780,Z7028,Z1780,Z1780⟩,(R u49 Z2688 49)⟩,⟨⟨(R u65 Z233 65),Z4340,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1094 u87 87),(R Z5465 u96 96),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1976,(R (R Z7317 u16 16) u80 80),Z1976,Z1976⟩,(R u60 Z2960 60)⟩,⟨⟨Z380,Z4771,Z380,Z380⟩,⟨(R u56 Z1216 56),(R Z5826 u126 126),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2206,Z7430,Z2206,Z2206⟩,Z3401⟩,⟨⟨(R u107 Z551 107),(R Z5002 u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1453,Z6813,Z1453,Z1453⟩,⟨(R u112 (R (R Z2483 u80 80) u111 111) 112),Z7668,(R u112 (R (R Z2483 u80 80) u111 111) 112),(R u112 (R (R Z2483 u80 80) u111 111) 112)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4044 u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z990,(R Z5220 u126 126),Z990,Z990⟩,⟨Z1841,Z7079,Z1841,Z1841⟩,(R u56 Z2748 56)⟩,⟨⟨Z270,(R Z4559 u96 96),Z270,Z270⟩,⟨Z1124,Z5600,Z1124,Z1124⟩,⟨Z2018,(R (R Z7339 u16 16) u80 80),Z2018,Z2018⟩,(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64)⟩,⟨⟨Z406,Z4829,Z406,Z406⟩,⟨Z1273,(R (R Z6269 u16 16) u80 80),Z1273,Z1273⟩,⟨(R u43 Z2244 43),Z7499,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3463⟩,⟨⟨Z615,(R Z5045 u126 126),Z615,Z615⟩,⟨Z1515,Z6889,Z1515,Z1515⟩,⟨(R u113 Z2517 113),(R Z7702 u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3774,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z695 u16 16) u30 30),(R (R Z5092 u78 78) u96 96),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R Z6950 u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u113 Z2557 113),(R Z7783 u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z176,(R (R Z4152 u78 78) u96 96),Z176,Z176⟩,⟨Z1024,Z5285,Z1024,Z1024⟩,⟨Z1886,Z7164,Z1886,Z1886⟩,(R (R Z2836 u87 87) u120 120)⟩,⟨⟨Z328,Z4649,Z328,Z328⟩,⟨Z1147,(R Z5710 u96 96),Z1147,Z1147⟩,⟨(R u56 Z2068 56),(R (R (R Z7367 u16 16) u30 30) u80 80),(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R u128 (R u127 Z3241 127) 128)⟩,⟨⟨Z480,(R Z4887 u126 126),Z480,Z480⟩,⟨Z1337,(R (R Z6732 u16 16) u80 80),Z1337,Z1337⟩,⟨(R u45 Z2308 45),Z7576,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5141 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1755,(R Z6997 u28 28),Z1755,Z1755⟩,(R u60 (R u56 Z2645 56) 60)⟩,⟨⟨Z193,(R Z4214 u96 96),Z193,Z193⟩,⟨(R u23 Z1044 23),(R Z5376 u96 96),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1939,(R (R (R Z7298 u16 16) u30 30) u80 80),Z1939,Z1939⟩,(R u49 Z2902 49)⟩,⟨⟨Z357,(R Z4752 u78 78),Z357,Z357⟩,⟨(R u23 Z1172 23),(R Z5762 u96 96),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7393 u16 16) u80 80),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3351⟩,⟨⟨(R u43 Z516 43),Z4931,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1354,(R Z6783 u28 28),Z1354,Z1354⟩,⟨(R u45 Z2334 45),(R Z7644 u28 28),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3981,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z932,(R (R Z5176 u78 78) u126 126),Z932,Z932⟩,⟨(R u43 Z1789 43),(R (R Z7054 u16 16) u80 80),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2713 113)⟩,⟨⟨Z249,(R Z4429 u96 96),Z249,Z249⟩,⟨Z1099,Z5473,Z1099,Z1099⟩,⟨Z1985,(R (R (R Z7323 u16 16) u30 30) u80 80),Z1985,Z1985⟩,Z2982⟩,⟨⟨Z386,Z4776,Z386,Z386⟩,⟨(R u56 Z1221 56),Z6014,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u43 Z2218 43),(R Z7454 u30 30),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3433⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z5010 u126 126),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R (R Z1465 u96 96) u124 124),Z6824,(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,⟨(R u49 Z2505 49),Z7674,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4081 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z996,Z5241,Z996,Z996⟩,⟨Z1850,Z7102,Z1850,Z1850⟩,Z2770⟩,⟨⟨Z277,(R Z4564 u96 96),Z277,Z277⟩,⟨Z1128,(R Z5608 u96 96),Z1128,Z1128⟩,⟨Z2035,(R (R (R Z7344 u16 16) u30 30) u80 80),Z2035,Z2035⟩,(R u45 Z3113 45)⟩,⟨⟨(R u65 Z437 65),(R Z4836 u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1301 u91 91),(R (R Z6281 u16 16) u80 80),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u43 Z2251 43),Z7507,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3488⟩,⟨⟨(R u45 Z622 45),(R Z5062 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),Z6898,(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨Z2522,(R (R Z7737 u28 28) u30 30),Z2522,Z2522⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3827,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z746 u16 16),(R Z5096 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z6962 u30 30),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2602 113),(R Z7788 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z180,(R Z4158 u78 78),Z180,Z180⟩,⟨Z1029,(R Z5296 u126 126),Z1029,Z1029⟩,⟨Z1890,(R (R Z7182 u16 16) u80 80),Z1890,Z1890⟩,(R u56 Z2846 56)⟩,⟨⟨Z335,(R Z4685 u126 126),Z335,Z335⟩,⟨(R u23 Z1153 23),Z5719,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2082,(R (R Z7375 u16 16) u80 80),Z2082,Z2082⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨Z489,(R Z4906 u78 78),Z489,Z489⟩,⟨Z1342,Z6745,Z1342,Z1342⟩,⟨(R u45 Z2312 45),(R Z7599 u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5149 u78 78) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1770,(R Z7004 u30 30),Z1770,Z1770⟩,Z2664⟩,⟨⟨(R u1 Z201 1),Z4228,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u23 Z1058 23),Z5391,(R u23 Z1058 23),(R u23 Z1058 23)⟩,⟨Z1964,(R (R Z7303 u16 16) u80 80),Z1964,Z1964⟩,(R u113 Z2937 113)⟩,⟨⟨Z365,(R (R Z4758 u78 78) u96 96),Z365,Z365⟩,⟨(R u56 (R u23 Z1205 23) 56),(R (R Z5777 u96 96) u126 126),(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨Z2176,(R Z7401 u28 28),Z2176,Z2176⟩,Z3363⟩,⟨⟨(R u43 Z525 43),(R Z4956 u96 96),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1359,Z6788,Z1359,Z1359⟩,⟨(R u45 Z2338 45),(R Z7654 u30 30),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4010 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u27 (R u23 Z941 23) 27),Z5199,(R u27 (R u23 Z941 23) 27),(R u27 (R u23 Z941 23) 27)⟩,⟨(R u107 Z1815 107),(R (R (R Z7059 u16 16) u30 30) u80 80),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2720 113)⟩,⟨⟨Z257,Z4531,Z257,Z257⟩,⟨Z1107,Z5481,Z1107,Z1107⟩,⟨Z1989,(R (R Z7328 u16 16) u80 80),Z1989,Z1989⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨Z395,(R Z4789 u96 96),Z395,Z395⟩,⟨(R (R (R Z1251 u87 87) u96 96) u120 120),Z6154,(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R (R Z1251 u87 87) u96 96) u120 120)⟩,⟨(R u107 Z2228 107),(R Z7459 u30 30),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3451⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z5015 u96 96),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R Z1488 u30 30),(R Z6849 u30 30),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u113 Z2509 113),Z7680,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3675⟩⟩,⟨⟨⟨Z152,Z4088,Z152,Z152⟩,⟨Z1005,Z5260,Z1005,Z1005⟩,⟨Z1859,Z7113,Z1859,Z1859⟩,(R Z2783 u120 120)⟩,⟨⟨(R Z294 u78 78),(R Z4568 u96 96),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1134,(R (R Z5615 u96 96) u126 126),Z1134,Z1134⟩,⟨(R Z2044 u111 111),(R (R (R (R Z7353 u16 16) u28 28) u30 30) u80 80),(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R u127 (R u109 Z3143 109) 127)⟩,⟨⟨Z459,Z4853,Z459,Z459⟩,⟨(R Z1306 u91 91),(R Z6538 u28 28),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u107 Z2272 107),(R Z7513 u30 30),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3496⟩,⟨⟨(R u45 Z631 45),(R Z5066 u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u27 Z1573 27),(R (R (R Z6922 u16 16) u28 28) u80 80),(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u49 Z2529 49),(R Z7754 u28 28),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3831,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z750,(R Z5118 u78 78),Z750,Z750⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6973 u30 30),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2614 113),Z7825,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z184,(R Z4164 u78 78),Z184,Z184⟩,⟨Z1033,Z5344,Z1033,Z1033⟩,⟨(R u45 Z1905 45),(R Z7255 u28 28),(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R u56 Z2853 56)⟩,⟨⟨Z348,Z4734,Z348,Z348⟩,⟨(R u23 Z1158 23),Z5732,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u112 Z2090 112),(R (R Z7383 u16 16) u80 80),(R u112 Z2090 112),(R u112 Z2090 112)⟩,Z3323⟩,⟨⟨Z501,(R Z4912 u78 78),Z501,Z501⟩,⟨Z1346,(R (R Z6767 u16 16) u80 80),Z1346,Z1346⟩,⟨(R u109 Z2317 109),(R Z7603 u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z905,(R Z5157 u78 78),Z905,Z905⟩,⟨Z1774,Z7022,Z1774,Z1774⟩,(R Z2677 u120 120)⟩,⟨⟨(R u65 Z226 65),Z4232,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1078,Z5434,Z1078,Z1078⟩,⟨Z1968,(R (R Z7308 u16 16) u80 80),Z1968,Z1968⟩,(R u60 Z2949 60)⟩,⟨⟨Z376,(R Z4762 u78 78),Z376,Z376⟩,⟨(R u23 Z1209 23),(R Z5800 u126 126),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2202,Z7418,Z2202,Z2202⟩,Z3392⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R Z4964 u126 126),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R (R (R u27 Z1383 27) u28 28) u59 59),(R Z6796 u28 28),(R (R (R u27 Z1383 27) u28 28) u59 59),(R (R (R u27 Z1383 27) u28 28) u59 59)⟩,⟨(R u109 Z2360 109),(R Z7658 u30 30),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4027,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z984 u87 87) u91 91),(R Z5212 u96 96),(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨(R u107 Z1828 107),(R (R Z7066 u16 16) u80 80),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u56 Z2736 56)⟩,⟨⟨Z263,(R Z4554 u96 96),Z263,Z263⟩,⟨(R Z1119 u30 30),(R Z5492 u126 126),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z1993,(R (R (R Z7334 u16 16) u30 30) u80 80),Z1993,Z1993⟩,(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩,⟨⟨Z402,Z4805,Z402,Z402⟩,⟨(R u27 Z1255 27),(R (R (R Z6257 u16 16) u30 30) u80 80),(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨(R u107 Z2234 107),Z7476,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3456⟩,⟨⟨Z606,Z5030,Z606,Z606⟩,⟨Z1506,(R Z6854 u30 30),Z1506,Z1506⟩,⟨(R u113 Z2513 113),(R (R Z7688 u28 28) u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3683⟩⟩,⟨⟨⟨Z160,(R Z4116 u126 126),Z160,Z160⟩,⟨Z1016,(R Z5269 u96 96),Z1016,Z1016⟩,⟨Z1867,(R Z7137 u30 30),Z1867,Z1867⟩,Z2787⟩,⟨⟨(R Z299 u78 78),(R (R Z4584 u96 96) u126 126),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1138,Z5625,Z1138,Z1138⟩,⟨Z2050,(R (R (R Z7357 u16 16) u28 28) u80 80),Z2050,Z2050⟩,(R u109 Z3151 109)⟩,⟨⟨Z466,(R Z4861 u96 96),Z466,Z466⟩,⟨Z1317,(R Z6581 u30 30),Z1317,Z1317⟩,⟨(R u45 Z2298 45),(R Z7531 u30 30),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3521⟩,⟨⟨(R u109 Z659 109),(R Z5077 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u27 Z1578 27),(R (R Z6927 u16 16) u80 80),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u113 Z2549 113),(R Z7770 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3767,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z692 u16 16) u30 30),(R Z5082 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u27 (R u23 Z1589 23) 27),Z6939,(R u27 (R u23 Z1589 23) 27),(R u27 (R u23 Z1589 23) 27)⟩,⟨(R u113 Z2554 113),(R Z7779 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z173,(R Z4146 u78 78),Z173,Z173⟩,⟨Z1021,Z5278,Z1021,Z1021⟩,⟨Z1882,Z7155,Z1882,Z1882⟩,(R u56 (R u23 Z2797 23) 56)⟩,⟨⟨(R u23 Z316 23),Z4627,(R u23 Z316 23),(R u23 Z316 23)⟩,⟨Z1144,(R Z5641 u126 126),Z1144,Z1144⟩,⟨(R u56 Z2059 56),(R (R (R Z7364 u16 16) u30 30) u80 80),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z476,Z4877,Z476,Z476⟩,⟨Z1334,(R Z6722 u30 30),Z1334,Z1334⟩,⟨(R u45 Z2304 45),Z7558,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3540⟩⟩,⟨⟨⟨Z35,Z3858,Z35,Z35⟩,⟨(R (R Z775 u80 80) u111 111),(R (R Z5138 u78 78) u96 96),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1742,(R (R Z6992 u28 28) u30 30),Z1742,Z1742⟩,⟨(R u60 Z2637 60),Z7838,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z190,(R (R Z4182 u78 78) u126 126),Z190,Z190⟩,⟨Z1039,(R Z5373 u96 96),Z1039,Z1039⟩,⟨(R u109 Z1930 109),(R (R Z7294 u16 16) u80 80),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R (R u56 Z2864 56) u64 64)⟩,⟨⟨Z353,Z4745,Z353,Z353⟩,⟨(R u23 Z1164 23),(R Z5755 u96 96),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z7389 u16 16) u80 80),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z3335⟩,⟨⟨(R Z510 u78 78),(R Z4927 u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1351,Z6779,Z1351,Z1351⟩,⟨(R u109 Z2327 109),Z7635,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z926,(R Z5166 u78 78),Z926,Z926⟩,⟨Z1781,Z7031,Z1781,Z1781⟩,Z2705⟩,⟨⟨(R u65 Z237 65),(R Z4362 u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1095,(R Z5466 u96 96),Z1095,Z1095⟩,⟨Z1981,(R (R Z7320 u16 16) u80 80),Z1981,Z1981⟩,(R u60 Z2962 60)⟩,⟨⟨Z382,Z4773,Z382,Z382⟩,⟨(R u56 Z1217 56),(R Z5841 u126 126),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u43 Z2212 43),Z7431,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3412⟩,⟨⟨(R u107 Z556 107),Z5003,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R (R Z1461 u91 91) u96 96) u124 124),(R Z6820 u30 30),(R (R (R Z1461 u91 91) u96 96) u124 124),(R (R (R Z1461 u91 91) u96 96) u124 124)⟩,⟨(R u49 Z2491 49),Z7669,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4052 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z992,(R Z5237 u96 96),Z992,Z992⟩,⟨Z1844,(R Z7086 u30 30),Z1844,Z1844⟩,(R u56 Z2749 56)⟩,⟨⟨Z271,(R Z4560 u96 96),Z271,Z271⟩,⟨Z1125,Z5601,Z1125,Z1125⟩,⟨Z2020,(R (R Z7340 u16 16) u80 80),Z2020,Z2020⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩,⟨⟨(R u1 Z414 1),Z4830,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1279,(R (R Z6271 u16 16) u80 80),Z1279,Z1279⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z7502 u28 28),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3464⟩,⟨⟨(R Z616 u80 80),(R Z5057 u78 78),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1516,(R Z6892 u30 30),Z1516,Z1516⟩,⟨(R u113 Z2518 113),(R (R Z7733 u28 28) u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3801,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z696 u30 30),(R Z5093 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),Z6953,(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2558 113),(R Z7784 u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z177,(R Z4154 u78 78),Z177,Z177⟩,⟨Z1026,Z5286,Z1026,Z1026⟩,⟨Z1887,(R (R Z7175 u16 16) u80 80),Z1887,Z1887⟩,(R u56 Z2841 56)⟩,⟨⟨Z330,Z4651,Z330,Z330⟩,⟨(R u23 Z1149 23),(R Z5711 u96 96),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2076,(R (R (R Z7368 u16 16) u30 30) u80 80),Z2076,Z2076⟩,(R u128 (R u127 Z3242 127) 128)⟩,⟨⟨Z483,(R Z4892 u126 126),Z483,Z483⟩,⟨Z1339,Z6733,Z1339,Z1339⟩,⟨(R u45 Z2309 45),(R Z7592 u28 28),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3862,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5142 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1756,(R Z7001 u30 30),Z1756,Z1756⟩,(R u60 (R u56 Z2646 56) 60)⟩,⟨⟨Z194,(R Z4216 u96 96),Z194,Z194⟩,⟨(R u23 Z1045 23),(R (R Z5380 u96 96) u126 126),(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨Z1943,(R (R Z7300 u16 16) u80 80),Z1943,Z1943⟩,(R u113 Z2921 113)⟩,⟨⟨Z359,(R Z4753 u78 78),Z359,Z359⟩,⟨(R u23 Z1173 23),(R (R Z5766 u96 96) u126 126),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7395 u16 16) u80 80),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3352⟩,⟨⟨(R u43 Z519 43),(R Z4935 u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1355,(R Z6784 u30 30),Z1355,Z1355⟩,⟨(R u45 Z2335 45),(R Z7648 u28 28),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3983,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z933,(R (R Z5181 u78 78) u126 126),Z933,Z933⟩,⟨(R u43 Z1801 43),(R (R Z7055 u16 16) u80 80),(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u113 Z2714 113)⟩,⟨⟨Z251,(R Z4514 u96 96),Z251,Z251⟩,⟨Z1101,Z5474,Z1101,Z1101⟩,⟨Z1986,(R (R Z7325 u16 16) u80 80),Z1986,Z1986⟩,Z2992⟩,⟨⟨Z389,Z4777,Z389,Z389⟩,⟨Z1239,Z6085,Z1239,Z1239⟩,⟨(R u43 Z2223 43),(R Z7455 u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3434⟩,⟨⟨(R Z587 u16 16),(R Z5012 u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1466,Z6825,Z1466,Z1466⟩,⟨(R u113 Z2506 113),Z7675,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3671⟩⟩,⟨⟨⟨Z139,(R Z4082 u96 96),Z139,Z139⟩,⟨Z999,(R Z5245 u126 126),Z999,Z999⟩,⟨Z1853,Z7104,Z1853,Z1853⟩,Z2779⟩,⟨⟨Z285,(R Z4565 u96 96),Z285,Z285⟩,⟨Z1131,(R Z5609 u96 96),Z1131,Z1131⟩,⟨Z2038,(R (R Z7348 u16 16) u80 80),Z2038,Z2038⟩,(R u45 Z3115 45)⟩,⟨⟨(R u65 Z440 65),(R Z4849 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1302 u91 91),(R (R Z6282 u16 16) u80 80),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z7508,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3491⟩,⟨⟨(R u45 Z625 45),(R (R Z5063 u78 78) u96 96),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R Z6917 u16 16) u80 80),(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,⟨(R u49 Z2525 49),(R (R Z7738 u28 28) u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3828,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z747 u16 16),(R (R Z5100 u78 78) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),Z6965,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2603 113),(R Z7789 u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z181,(R Z4159 u78 78),Z181,Z181⟩,⟨Z1030,(R Z5301 u126 126),Z1030,Z1030⟩,⟨(R u45 Z1892 45),(R (R Z7184 u16 16) u80 80),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u56 Z2847 56)⟩,⟨⟨Z341,(R Z4687 u126 126),Z341,Z341⟩,⟨(R u23 Z1154 23),(R Z5723 u126 126),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u112 Z2084 112),(R (R Z7377 u16 16) u80 80),(R u112 Z2084 112),(R u112 Z2084 112)⟩,Z3317⟩,⟨⟨Z495,(R Z4908 u78 78),Z495,Z495⟩,⟨Z1343,(R (R Z6764 u16 16) u80 80),Z1343,Z1343⟩,⟨(R u109 Z2314 109),(R Z7600 u30 30),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5150 u78 78) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1771,(R Z7005 u30 30),Z1771,Z1771⟩,Z2670⟩,⟨⟨Z218,Z4229,Z218,Z218⟩,⟨Z1067,(R Z5395 u126 126),Z1067,Z1067⟩,⟨Z1965,(R (R Z7304 u16 16) u80 80),Z1965,Z1965⟩,Z2942⟩,⟨⟨Z366,(R Z4759 u78 78),Z366,Z366⟩,⟨(R u23 Z1206 23),Z5790,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2177,Z7406,Z2177,Z2177⟩,Z3373⟩,⟨⟨(R u43 (R u27 Z528 27) 43),Z4957,(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R u27 Z1371 27),Z6790,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u45 Z2339 45),(R Z7655 u30 30),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4012 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u27 (R u23 Z953 23) 27),Z5200,(R u27 (R u23 Z953 23) 27),(R u27 (R u23 Z953 23) 27)⟩,⟨(R u107 Z1818 107),(R (R Z7060 u16 16) u80 80),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2725 113)⟩,⟨⟨Z258,Z4532,Z258,Z258⟩,⟨Z1108,Z5482,Z1108,Z1108⟩,⟨Z1990,(R (R Z7329 u16 16) u80 80),Z1990,Z1990⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z398,(R Z4797 u126 126),Z398,Z398⟩,⟨(R (R (R Z1252 u87 87) u96 96) u120 120),(R (R Z6246 u16 16) u80 80),(R (R (R Z1252 u87 87) u96 96) u120 120),(R (R (R Z1252 u87 87) u96 96) u120 120)⟩,⟨(R u107 Z2229 107),Z7461,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3452⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z5019 u96 96) u126 126),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R Z1489 u30 30),(R Z6850 u30 30),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u113 Z2510 113),Z7682,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3677⟩⟩,⟨⟨⟨Z156,Z4096,Z156,Z156⟩,⟨Z1008,Z5261,Z1008,Z1008⟩,⟨Z1861,Z7114,Z1861,Z1861⟩,(R (R Z2784 u120 120) u126 126)⟩,⟨⟨(R Z295 u78 78),(R (R Z4581 u96 96) u126 126),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1135,Z5617,Z1135,Z1135⟩,⟨(R Z2046 u111 111),(R (R (R Z7354 u16 16) u28 28) u80 80),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R u127 (R u109 Z3145 109) 127)⟩,⟨⟨Z460,(R Z4857 u126 126),Z460,Z460⟩,⟨Z1307,(R Z6553 u28 28),Z1307,Z1307⟩,⟨(R u112 (R u107 Z2273 107) 112),(R (R Z7522 u28 28) u30 30),(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,Z3510⟩,⟨⟨(R u45 Z633 45),(R Z5067 u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u23 Z1574 23),(R (R (R Z6923 u16 16) u30 30) u80 80),(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u49 Z2530 49),(R Z7759 u28 28),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3832,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z764,(R Z5119 u78 78),Z764,Z764⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6976,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2616 113),Z7833,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z185,(R Z4166 u78 78),Z185,Z185⟩,⟨Z1034,Z5346,Z1034,Z1034⟩,⟨Z1913,(R Z7259 u30 30),Z1913,Z1913⟩,(R u56 Z2856 56)⟩,⟨⟨(R Z349 u87 87),Z4736,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1159 23),(R Z5736 u126 126),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u112 Z2093 112),(R (R Z7384 u16 16) u80 80),(R u112 Z2093 112),(R u112 Z2093 112)⟩,Z3324⟩,⟨⟨Z505,(R Z4913 u78 78),Z505,Z505⟩,⟨Z1347,(R (R (R Z6769 u16 16) u28 28) u80 80),Z1347,Z1347⟩,⟨(R u109 Z2322 109),Z7618,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3876,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z906,(R Z5158 u78 78),Z906,Z906⟩,⟨Z1775,Z7023,Z1775,Z1775⟩,(R (R Z2679 u120 120) u124 124)⟩,⟨⟨(R u65 Z227 65),(R Z4245 u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1089 u87 87),(R Z5441 u126 126),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1969,(R (R (R Z7310 u16 16) u28 28) u80 80),Z1969,Z1969⟩,(R u60 Z2957 60)⟩,⟨⟨(R Z377 u16 16),(R (R Z4766 u78 78) u126 126),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u56 (R u23 Z1210 23) 56),(R Z5805 u126 126),(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨Z2203,(R Z7425 u30 30),Z2203,Z2203⟩,Z3394⟩,⟨⟨(R u107 Z542 107),(R Z4981 u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R (R u27 Z1384 27) u28 28) u59 59),(R Z6797 u30 30),(R (R (R u27 Z1384 27) u28 28) u59 59),(R (R (R u27 Z1384 27) u28 28) u59 59)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7663,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4028,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z985 u87 87),Z5213,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1833,Z7068,Z1833,Z1833⟩,(R u56 Z2737 56)⟩,⟨⟨Z267,(R Z4556 u96 96),Z267,Z267⟩,⟨(R Z1121 u30 30),(R Z5497 u126 126),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z1995,(R (R Z7335 u16 16) u80 80),Z1995,Z1995⟩,(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64)⟩,⟨⟨(R Z403 u80 80),(R Z4811 u126 126),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u27 Z1266 27),(R (R (R Z6258 u16 16) u30 30) u80 80),(R u27 Z1266 27),(R u27 Z1266 27)⟩,⟨(R u107 Z2239 107),Z7480,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3458⟩,⟨⟨(R Z612 u80 80),(R Z5034 u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1507,(R (R Z6885 u16 16) u80 80),Z1507,Z1507⟩,⟨(R u113 Z2514 113),(R Z7697 u30 30),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3684⟩⟩,⟨⟨⟨Z161,(R Z4122 u78 78),Z161,Z161⟩,⟨Z1017,(R Z5270 u96 96),Z1017,Z1017⟩,⟨Z1870,(R Z7138 u30 30),Z1870,Z1870⟩,(R u56 Z2790 56)⟩,⟨⟨Z300,Z4599,Z300,Z300⟩,⟨Z1140,Z5626,Z1140,Z1140⟩,⟨(R u56 Z2052 56),(R (R (R Z7358 u16 16) u28 28) u80 80),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R Z3179 u64 64)⟩,⟨⟨Z470,(R Z4862 u96 96),Z470,Z470⟩,⟨Z1327,(R Z6582 u30 30),Z1327,Z1327⟩,⟨(R u45 Z2299 45),(R Z7532 u30 30),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3527⟩,⟨⟨(R u109 Z660 109),(R (R Z5078 u78 78) u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u23 Z1580 23),(R (R Z6928 u16 16) u80 80),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u113 Z2550 113),(R Z7771 u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3771,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z693 u16 16),(R (R Z5086 u78 78) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u127 Z1614 127),Z6942,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u113 Z2555 113),(R Z7780 u30 30),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z174,(R Z4147 u78 78),Z174,Z174⟩,⟨Z1022,Z5279,Z1022,Z1022⟩,⟨Z1884,Z7160,Z1884,Z1884⟩,(R u127 Z2827 127)⟩,⟨⟨Z318,Z4628,Z318,Z318⟩,⟨Z1145,(R Z5708 u96 96),Z1145,Z1145⟩,⟨(R u56 Z2061 56),(R (R (R Z7365 u16 16) u30 30) u80 80),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u128 (R u127 Z3238 127) 128)⟩,⟨⟨Z477,(R Z4881 u126 126),Z477,Z477⟩,⟨Z1335,Z6724,Z1335,Z1335⟩,⟨(R u45 Z2306 45),Z7564,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3859,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z776 u111 111),(R Z5139 u78 78),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1743,(R Z6995 u28 28),Z1743,Z1743⟩,⟨(R u60 (R u56 Z2639 56) 60),Z7843,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z191,(R (R Z4183 u78 78) u126 126),Z191,Z191⟩,⟨Z1040,(R Z5374 u96 96),Z1040,Z1040⟩,⟨(R u109 Z1931 109),(R (R Z7295 u16 16) u80 80),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R (R u56 Z2865 56) u64 64)⟩,⟨⟨Z354,(R Z4749 u126 126),Z354,Z354⟩,⟨(R u23 Z1165 23),(R (R Z5759 u96 96) u126 126),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7390 u16 16) u80 80),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3337⟩,⟨⟨(R Z511 u78 78),Z4928,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1352,Z6780,Z1352,Z1352⟩,⟨(R (R u109 Z2328 109) u111 111),Z7639,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3978 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z930,(R (R Z5170 u78 78) u126 126),Z930,Z930⟩,⟨Z1782,(R Z7044 u30 30),Z1782,Z1782⟩,(R u113 Z2708 113)⟩,⟨⟨(R u65 Z239 65),(R Z4364 u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1096,(R Z5467 u96 96),Z1096,Z1096⟩,⟨Z1982,(R (R Z7321 u16 16) u80 80),Z1982,Z1982⟩,Z2965⟩,⟨⟨Z383,(R Z4774 u96 96),Z383,Z383⟩,⟨(R u56 Z1219 56),(R Z5989 u28 28),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u43 Z2214 43),Z7432,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3417⟩,⟨⟨(R Z559 u91 91),Z5004,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R (R (R Z1462 u91 91) u96 96) u124 124),Z6822,(R (R (R Z1462 u91 91) u96 96) u124 124),(R (R (R Z1462 u91 91) u96 96) u124 124)⟩,⟨(R u49 Z2492 49),Z7671,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4056,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z993,Z5238,Z993,Z993⟩,⟨Z1847,(R Z7098 u30 30),Z1847,Z1847⟩,(R u56 Z2750 56)⟩,⟨⟨Z273,(R Z4562 u96 96),Z273,Z273⟩,⟨Z1126,Z5602,Z1126,Z1126⟩,⟨Z2021,(R (R Z7341 u16 16) u80 80),Z2021,Z2021⟩,Z3105⟩,⟨⟨Z429,Z4831,Z429,Z429⟩,⟨Z1286,(R (R Z6274 u16 16) u80 80),Z1286,Z1286⟩,⟨(R u43 Z2246 43),(R Z7503 u30 30),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3465⟩,⟨⟨(R Z617 u80 80),(R Z5058 u78 78),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1518,Z6895,Z1518,Z1518⟩,⟨(R u113 Z2519 113),(R (R Z7734 u28 28) u30 30),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z697 u16 16) u30 30),(R Z5094 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z6954,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u49 Z2579 49),(R Z7785 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z178,(R Z4156 u78 78),Z178,Z178⟩,⟨Z1027,(R Z5290 u126 126),Z1027,Z1027⟩,⟨Z1888,(R (R (R Z7178 u16 16) u28 28) u80 80),Z1888,Z1888⟩,(R u56 Z2843 56)⟩,⟨⟨Z331,Z4652,Z331,Z331⟩,⟨(R u23 Z1151 23),(R (R Z5715 u96 96) u126 126),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u112 Z2077 112),(R (R Z7371 u16 16) u80 80),(R u112 Z2077 112),(R u112 Z2077 112)⟩,(R u128 (R u127 Z3244 127) 128)⟩,⟨⟨Z484,(R Z4904 u78 78),Z484,Z484⟩,⟨Z1340,Z6736,Z1340,Z1340⟩,⟨(R u45 Z2310 45),(R Z7593 u28 28),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3561⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3863,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5146 u78 78) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1768,(R Z7002 u30 30),Z1768,Z1768⟩,(R u56 Z2647 56)⟩,⟨⟨(R u1 Z195 1),Z4219,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1056 23),Z5384,(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨Z1956,(R (R Z7301 u16 16) u80 80),Z1956,Z1956⟩,(R u113 Z2928 113)⟩,⟨⟨Z360,(R Z4755 u78 78),Z360,Z360⟩,⟨Z1201,(R Z5768 u96 96),Z1201,Z1201⟩,⟨Z2155,Z7398,Z2155,Z2155⟩,Z3357⟩,⟨⟨(R u43 Z521 43),(R Z4942 u96 96),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1357,Z6785,Z1357,Z1357⟩,⟨(R u45 Z2336 45),(R Z7652 u30 30),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3618⟩⟩,⟨⟨⟨Z87,Z3984,Z87,Z87⟩,⟨Z934,Z5193,Z934,Z934⟩,⟨(R u43 Z1802 43),(R (R Z7056 u16 16) u80 80),(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R u113 Z2718 113)⟩,⟨⟨Z255,(R Z4516 u96 96),Z255,Z255⟩,⟨Z1102,Z5475,Z1102,Z1102⟩,⟨Z1987,(R (R Z7326 u16 16) u80 80),Z1987,Z1987⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z391,Z4778,Z391,Z391⟩,⟨(R (R Z1248 u87 87) u96 96),Z6086,(R (R Z1248 u87 87) u96 96),(R (R Z1248 u87 87) u96 96)⟩,⟨(R (R u43 Z2225 43) u59 59),(R Z7456 u30 30),(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,Z3437⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z5013 u96 96),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1477,Z6826,Z1477,Z1477⟩,⟨(R u113 Z2507 113),Z7678,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3672⟩⟩,⟨⟨⟨Z141,(R Z4083 u96 96),Z141,Z141⟩,⟨Z1001,(R Z5258 u96 96),Z1001,Z1001⟩,⟨Z1856,(R Z7109 u30 30),Z1856,Z1856⟩,(R (R Z2781 u120 120) u126 126)⟩,⟨⟨Z286,(R Z4566 u96 96),Z286,Z286⟩,⟨Z1132,(R Z5610 u96 96),Z1132,Z1132⟩,⟨Z2041,(R (R Z7349 u16 16) u80 80),Z2041,Z2041⟩,(R u45 Z3124 45)⟩,⟨⟨(R u65 Z446 65),Z4850,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1304 u91 91),(R Z6309 u28 28),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u112 (R u107 Z2269 107) 112),Z7509,(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,Z3493⟩,⟨⟨(R u45 Z627 45),(R Z5064 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R Z6919 u16 16) u80 80),(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨(R u49 Z2526 49),(R (R Z7739 u28 28) u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3829,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z748 u16 16),(R Z5116 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6966,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2604 113),(R Z7791 u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z182,(R Z4160 u78 78),Z182,Z182⟩,⟨Z1031,(R Z5317 u96 96),Z1031,Z1031⟩,⟨(R u45 Z1898 45),(R Z7229 u30 30),(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R u56 Z2850 56)⟩,⟨⟨Z344,(R Z4688 u126 126),Z344,Z344⟩,⟨(R u23 Z1155 23),Z5726,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u112 Z2086 112),(R (R Z7379 u16 16) u80 80),(R u112 Z2086 112),(R u112 Z2086 112)⟩,Z3319⟩,⟨⟨Z499,(R Z4910 u78 78),Z499,Z499⟩,⟨Z1344,(R (R Z6765 u16 16) u80 80),Z1344,Z1344⟩,⟨(R u109 Z2315 109),(R Z7601 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3873,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5151 u78 78) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1772,(R Z7006 u30 30),Z1772,Z1772⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨(R u65 Z221 65),Z4230,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1076,(R Z5406 u126 126),Z1076,Z1076⟩,⟨Z1966,(R (R Z7305 u16 16) u80 80),Z1966,Z1966⟩,Z2946⟩,⟨⟨Z369,(R Z4760 u78 78),Z369,Z369⟩,⟨(R u23 Z1207 23),(R Z5794 u126 126),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2178,Z7411,Z2178,Z2178⟩,Z3375⟩,⟨⟨(R u43 Z530 43),Z4958,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u27 Z1372 27),Z6793,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u112 (R u109 Z2356 109) 112),(R Z7656 u30 30),(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4025,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u27 (R u23 Z954 23) 27),Z5202,(R u27 (R u23 Z954 23) 27),(R u27 (R u23 Z954 23) 27)⟩,⟨(R u107 Z1819 107),(R (R Z7063 u16 16) u80 80),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2726 113)⟩,⟨⟨Z261,(R Z4546 u126 126),Z261,Z261⟩,⟨Z1111,(R Z5486 u126 126),Z1111,Z1111⟩,⟨Z1991,(R (R Z7330 u16 16) u80 80),Z1991,Z1991⟩,(R u127 (R u107 Z3037 107) 127)⟩,⟨⟨(R Z400 u80 80),(R Z4803 u96 96),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R (R Z1253 u96 96) u120 120),(R (R (R Z6253 u16 16) u28 28) u80 80),(R (R Z1253 u96 96) u120 120),(R (R Z1253 u96 96) u120 120)⟩,⟨(R u107 Z2230 107),Z7471,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3454⟩,⟨⟨Z593,Z5023,Z593,Z593⟩,⟨(R Z1490 u30 30),(R Z6851 u30 30),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u113 Z2511 113),Z7683,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3680⟩⟩,⟨⟨⟨Z158,Z4098,Z158,Z158⟩,⟨(R Z1014 u28 28),(R Z5266 u126 126),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1862,(R Z7119 u30 30),Z1862,Z1862⟩,(R Z2785 u126 126)⟩,⟨⟨(R Z297 u78 78),(R (R Z4582 u96 96) u126 126),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1136,Z5619,Z1136,Z1136⟩,⟨(R Z2048 u111 111),(R (R (R Z7355 u16 16) u28 28) u80 80),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R u127 (R u109 Z3147 109) 127)⟩,⟨⟨Z463,(R Z4859 u96 96),Z463,Z463⟩,⟨Z1315,(R Z6574 u30 30),Z1315,Z1315⟩,⟨(R u112 (R u107 Z2275 107) 112),(R Z7525 u28 28),(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,Z3512⟩,⟨⟨(R u45 Z634 45),(R (R Z5071 u78 78) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1575,(R (R Z6925 u16 16) u80 80),Z1575,Z1575⟩,⟨(R u49 Z2531 49),(R Z7761 u28 28),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3842,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z772 u80 80) u111 111),(R Z5120 u78 78),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6977,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2617 113),Z7834,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z186,(R Z4167 u78 78),Z186,Z186⟩,⟨Z1035,(R Z5350 u126 126),Z1035,Z1035⟩,⟨(R u109 Z1918 109),(R Z7260 u30 30),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u56 Z2859 56)⟩,⟨⟨(R Z350 u87 87),Z4740,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1160 23),(R Z5741 u126 126),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R Z2098 u120 120),(R (R Z7385 u16 16) u80 80),(R Z2098 u120 120),(R Z2098 u120 120)⟩,Z3325⟩,⟨⟨(R Z506 u78 78),(R Z4914 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1348,(R (R (R Z6770 u16 16) u30 30) u80 80),Z1348,Z1348⟩,⟨(R u109 Z2324 109),Z7620,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3877,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z907,(R Z5159 u78 78),Z907,Z907⟩,⟨Z1778,Z7024,Z1778,Z1778⟩,(R (R Z2680 u120 120) u124 124)⟩,⟨⟨(R u65 Z231 65),(R Z4248 u126 126),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1090 u87 87),Z5455,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1970,(R (R (R Z7311 u16 16) u30 30) u80 80),Z1970,Z1970⟩,(R u60 Z2958 60)⟩,⟨⟨(R Z378 u16 16),Z4768,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u56 (R u23 Z1211 23) 56),Z5817,(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨Z2204,Z7426,Z2204,Z2204⟩,Z3395⟩,⟨⟨(R u107 Z545 107),Z4985,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R (R u27 Z1385 27) u28 28) u59 59),Z6801,(R (R (R u27 Z1385 27) u28 28) u59 59),(R (R (R u27 Z1385 27) u28 28) u59 59)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7665,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4041 u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z988 u87 87) u91 91),Z5214,(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z1837,Z7074,Z1837,Z1837⟩,(R u56 Z2745 56)⟩,⟨⟨Z268,(R Z4557 u96 96),Z268,Z268⟩,⟨Z1122,(R Z5598 u96 96),Z1122,Z1122⟩,⟨Z1996,(R (R Z7336 u16 16) u80 80),Z1996,Z1996⟩,(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64)⟩,⟨⟨(R Z404 u80 80),Z4827,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u27 Z1267 27),(R (R Z6261 u16 16) u80 80),(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨(R u107 Z2240 107),(R Z7492 u30 30),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3460⟩,⟨⟨(R Z613 u80 80),Z5036,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1513,Z6886,Z1513,Z1513⟩,⟨(R u113 Z2515 113),(R Z7699 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3686⟩⟩,⟨⟨⟨Z164,(R Z4124 u78 78),Z164,Z164⟩,⟨Z1018,(R Z5271 u96 96),Z1018,Z1018⟩,⟨Z1874,(R Z7139 u30 30),Z1874,Z1874⟩,(R u56 (R u23 Z2791 23) 56)⟩,⟨⟨(R u23 Z308 23),Z4600,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1141,(R Z5630 u126 126),Z1141,Z1141⟩,⟨Z2053,(R (R (R Z7360 u16 16) u28 28) u80 80),Z2053,Z2053⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z471,(R (R Z4866 u96 96) u126 126),Z471,Z471⟩,⟨(R (R Z1328 u28 28) u30 30),Z6713,(R (R Z1328 u28 28) u30 30),(R (R Z1328 u28 28) u30 30)⟩,⟨(R u45 Z2300 45),(R Z7533 u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3528⟩,⟨⟨(R u109 Z663 109),(R Z5079 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u27 (R u23 Z1583 23) 27),(R (R Z6930 u16 16) u80 80),(R u27 (R u23 Z1583 23) 27),(R u27 (R u23 Z1583 23) 27)⟩,⟨(R u113 Z2551 113),(R Z7774 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3773,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z694 u16 16) u30 30),(R Z5091 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R (R (R Z1619 u87 87) u91 91) u96 96),Z6943,(R (R (R Z1619 u87 87) u91 91) u96 96),(R (R (R Z1619 u87 87) u91 91) u96 96)⟩,⟨(R u113 Z2556 113),(R Z7782 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z175,(R Z4148 u78 78),Z175,Z175⟩,⟨Z1023,(R Z5283 u126 126),Z1023,Z1023⟩,⟨Z1885,Z7161,Z1885,Z1885⟩,(R u127 Z2830 127)⟩,⟨⟨(R u23 Z320 23),(R Z4644 u126 126),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1146,(R Z5709 u96 96),Z1146,Z1146⟩,⟨(R u56 Z2065 56),(R (R (R Z7366 u16 16) u30 30) u80 80),(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R u128 (R u127 Z3239 127) 128)⟩,⟨⟨Z478,Z4883,Z478,Z478⟩,⟨Z1336,Z6726,Z1336,Z1336⟩,⟨(R u45 Z2307 45),(R Z7569 u30 30),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3860,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5140 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1754,(R Z6996 u28 28),Z1754,Z1754⟩,(R u56 Z2640 56)⟩,⟨⟨Z192,(R (R Z4184 u78 78) u126 126),Z192,Z192⟩,⟨Z1041,(R Z5375 u96 96),Z1041,Z1041⟩,⟨(R u109 Z1936 109),(R (R (R Z7297 u16 16) u28 28) u80 80),(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R (R u56 Z2866 56) u64 64)⟩,⟨⟨Z356,(R Z4751 u78 78),Z356,Z356⟩,⟨(R u23 Z1167 23),(R Z5761 u96 96),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7392 u16 16) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3339⟩,⟨⟨Z512,Z4929,Z512,Z512⟩,⟨Z1353,Z6781,Z1353,Z1353⟩,⟨Z2329,(R (R Z7643 u28 28) u30 30),Z2329,Z2329⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3980 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z931,(R Z5172 u78 78),Z931,Z931⟩,⟨Z1784,(R (R Z7053 u16 16) u80 80),Z1784,Z1784⟩,(R u113 Z2712 113)⟩,⟨⟨Z247,Z4427,Z247,Z247⟩,⟨Z1098,(R (R Z5471 u96 96) u126 126),Z1098,Z1098⟩,⟨Z1983,(R (R (R Z7322 u16 16) u28 28) u80 80),Z1983,Z1983⟩,Z2971⟩,⟨⟨Z385,Z4775,Z385,Z385⟩,⟨(R u56 Z1220 56),(R Z5994 u30 30),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u43 Z2216 43),(R Z7448 u28 28),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3432⟩,⟨⟨Z565,Z5006,Z565,Z565⟩,⟨(R (R (R Z1464 u91 91) u96 96) u124 124),Z6823,(R (R (R Z1464 u91 91) u96 96) u124 124),(R (R (R Z1464 u91 91) u96 96) u124 124)⟩,⟨(R u49 Z2499 49),Z7673,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4080,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z995,Z5239,Z995,Z995⟩,⟨Z1849,Z7101,Z1849,Z1849⟩,Z2754⟩,⟨⟨Z276,(R Z4563 u96 96),Z276,Z276⟩,⟨Z1127,(R Z5606 u126 126),Z1127,Z1127⟩,⟨Z2032,(R (R (R Z7343 u16 16) u28 28) u80 80),Z2032,Z2032⟩,(R u45 Z3111 45)⟩,⟨⟨(R u65 Z434 65),Z4832,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1287,(R (R Z6278 u16 16) u80 80),Z1287,Z1287⟩,⟨(R u60 (R u43 Z2250 43) 60),Z7504,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3467⟩,⟨⟨Z618,(R Z5060 u78 78),Z618,Z618⟩,⟨Z1550,Z6896,Z1550,Z1550⟩,⟨(R u113 Z2521 113),(R (R Z7736 u28 28) u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3826,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z724,(R Z5095 u78 78),Z724,Z724⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z6955,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2591 49),(R Z7787 u30 30),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z179,(R Z4157 u78 78),Z179,Z179⟩,⟨Z1028,Z5292,Z1028,Z1028⟩,⟨Z1889,(R (R (R Z7179 u16 16) u30 30) u80 80),Z1889,Z1889⟩,(R u56 Z2844 56)⟩,⟨⟨Z333,(R Z4668 u126 126),Z333,Z333⟩,⟨(R u23 Z1152 23),Z5717,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u112 Z2080 112),(R (R Z7372 u16 16) u80 80),(R u112 Z2080 112),(R u112 Z2080 112)⟩,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨Z488,(R Z4905 u78 78),Z488,Z488⟩,⟨Z1341,(R Z6739 u30 30),Z1341,Z1341⟩,⟨(R u45 Z2311 45),(R Z7597 u30 30),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3864,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5148 u78 78) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1769,(R Z7003 u30 30),Z1769,Z1769⟩,(R u60 Z2648 60)⟩,⟨⟨(R u1 Z200 1),Z4224,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u23 Z1057 23),(R Z5388 u126 126),(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1962,(R (R Z7302 u16 16) u80 80),Z1962,Z1962⟩,(R u113 Z2934 113)⟩,⟨⟨Z363,(R Z4757 u78 78),Z363,Z363⟩,⟨(R u23 Z1203 23),(R (R Z5772 u96 96) u126 126),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2175,Z7399,Z2175,Z2175⟩,Z3359⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R Z4950 u126 126),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1358,Z6786,Z1358,Z1358⟩,⟨(R u45 Z2337 45),(R Z7653 u30 30),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4008,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z936,(R Z5198 u96 96),Z936,Z936⟩,⟨Z1807,(R (R (R Z7058 u16 16) u28 28) u80 80),Z1807,Z1807⟩,(R u113 Z2719 113)⟩,⟨⟨Z256,Z4528,Z256,Z256⟩,⟨Z1105,(R Z5479 u126 126),Z1105,Z1105⟩,⟨Z1988,(R (R Z7327 u16 16) u80 80),Z1988,Z1988⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z392,(R Z4782 u126 126),Z392,Z392⟩,⟨(R (R (R Z1249 u87 87) u96 96) u120 120),(R (R Z6106 u16 16) u80 80),(R (R (R Z1249 u87 87) u96 96) u120 120),(R (R (R Z1249 u87 87) u96 96) u120 120)⟩,⟨(R u107 Z2226 107),(R Z7457 u30 30),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3439⟩,⟨⟨(R Z589 u28 28),(R Z5014 u96 96),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R Z1487 u30 30),(R Z6843 u28 28),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u113 Z2508 113),Z7679,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3674⟩⟩,⟨⟨⟨Z146,(R Z4084 u96 96),Z146,Z146⟩,⟨Z1002,Z5259,Z1002,Z1002⟩,⟨Z1858,Z7112,Z1858,Z1858⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨Z289,(R Z4567 u96 96),Z289,Z289⟩,⟨Z1133,(R Z5611 u96 96),Z1133,Z1133⟩,⟨(R Z2043 u111 111),(R (R Z7351 u16 16) u80 80),(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R u45 Z3125 45)⟩,⟨⟨Z455,Z4851,Z455,Z455⟩,⟨Z1305,Z6470,Z1305,Z1305⟩,⟨(R u107 Z2270 107),Z7510,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3495⟩,⟨⟨(R u45 Z628 45),(R Z5065 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1572,(R (R Z6920 u16 16) u80 80),Z1572,Z1572⟩,⟨(R u49 Z2528 49),(R Z7742 u28 28),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z749 u16 16),(R (R Z5117 u78 78) u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6972 u28 28),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2605 113),Z7818,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z183,(R Z4163 u78 78),Z183,Z183⟩,⟨Z1032,(R Z5342 u96 96),Z1032,Z1032⟩,⟨(R u45 Z1904 45),Z7230,(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u56 Z2852 56)⟩,⟨⟨(R Z347 u87 87),(R Z4733 u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1156 23),(R Z5730 u126 126),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2088,(R (R Z7381 u16 16) u80 80),Z2088,Z2088⟩,Z3321⟩,⟨⟨Z500,(R (R Z4911 u78 78) u96 96),Z500,Z500⟩,⟨Z1345,(R (R Z6766 u16 16) u80 80),Z1345,Z1345⟩,⟨(R u109 Z2316 109),(R Z7602 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3874,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z883,(R (R (R Z5155 u78 78) u96 96) u126 126),Z883,Z883⟩,⟨Z1773,Z7016,Z1773,Z1773⟩,(R (R Z2676 u120 120) u124 124)⟩,⟨⟨(R u65 Z225 65),Z4231,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1077,(R Z5433 u96 96),Z1077,Z1077⟩,⟨Z1967,(R (R Z7307 u16 16) u80 80),Z1967,Z1967⟩,(R u60 Z2947 60)⟩,⟨⟨Z372,(R Z4761 u78 78),Z372,Z372⟩,⟨(R u56 (R u23 Z1208 23) 56),Z5796,(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨Z2201,(R Z7414 u30 30),Z2201,Z2201⟩,Z3376⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4960,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R (R (R u27 Z1382 27) u28 28) u59 59),Z6794,(R (R (R u27 Z1382 27) u28 28) u59 59),(R (R (R u27 Z1382 27) u28 28) u59 59)⟩,⟨(R u112 (R u109 Z2357 109) 112),(R Z7657 u30 30),(R u112 (R u109 Z2357 109) 112),(R u112 (R u109 Z2357 109) 112)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4026,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z983 u87 87) u91 91),(R Z5206 u126 126),(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨(R u107 Z1827 107),(R (R Z7065 u16 16) u80 80),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2734⟩,⟨⟨Z262,(R Z4548 u126 126),Z262,Z262⟩,⟨Z1114,Z5488,Z1114,Z1114⟩,⟨Z1992,(R (R (R Z7333 u16 16) u28 28) u80 80),Z1992,Z1992⟩,(R u127 (R u107 Z3042 107) 127)⟩,⟨⟨(R Z401 u80 80),Z4804,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1254,(R (R (R Z6255 u16 16) u28 28) u80 80),Z1254,Z1254⟩,⟨(R u107 Z2232 107),Z7474,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3455⟩,⟨⟨Z605,(R Z5027 u126 126),Z605,Z605⟩,⟨Z1503,(R Z6853 u30 30),Z1503,Z1503⟩,⟨(R u113 Z2512 113),Z7685,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3682⟩⟩,⟨⟨⟨Z159,Z4100,Z159,Z159⟩,⟨(R Z1015 u28 28),(R Z5268 u96 96),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1863,(R Z7133 u28 28),Z1863,Z1863⟩,(R (R Z2786 u120 120) u126 126)⟩,⟨⟨(R Z298 u78 78),(R (R Z4583 u96 96) u126 126),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1137,(R Z5623 u126 126),Z1137,Z1137⟩,⟨Z2049,(R (R (R Z7356 u16 16) u28 28) u80 80),Z2049,Z2049⟩,(R u109 Z3150 109)⟩,⟨⟨Z465,(R Z4860 u96 96),Z465,Z465⟩,⟨Z1316,(R Z6578 u30 30),Z1316,Z1316⟩,⟨(R u107 Z2277 107),(R Z7526 u28 28),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3517⟩,⟨⟨(R u109 Z657 109),(R Z5073 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u27 (R u23 Z1577 23) 27),(R (R Z6926 u16 16) u80 80),(R u27 (R u23 Z1577 23) 27),(R u27 (R u23 Z1577 23) 27)⟩,⟨(R u49 Z2532 49),(R Z7769 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3847,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z773 u80 80) u111 111),(R Z5121 u78 78),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6978,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2628,Z7835,Z2628,Z2628⟩⟩,⟨⟨Z187,(R Z4168 u78 78),Z187,Z187⟩,⟨Z1036,(R Z5363 u96 96),Z1036,Z1036⟩,⟨(R u109 Z1924 109),(R Z7263 u30 30),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨(R Z351 u87 87),(R Z4741 u96 96),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1161 23),(R Z5753 u96 96),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7386 u16 16) u80 80),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3327⟩,⟨⟨(R Z507 u78 78),(R Z4915 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1349,(R (R Z6773 u16 16) u80 80),Z1349,Z1349⟩,⟨(R u109 Z2325 109),Z7624,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3878,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z908,(R (R Z5163 u78 78) u126 126),Z908,Z908⟩,⟨Z1779,Z7027,Z1779,Z1779⟩,Z2681⟩,⟨⟨(R u65 Z232 65),(R Z4274 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1091 u87 87),(R Z5464 u96 96),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1975,(R (R Z7315 u16 16) u80 80),Z1975,Z1975⟩,(R u60 Z2959 60)⟩,⟨⟨(R Z379 u16 16),Z4769,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u56 Z1214 56),(R Z5821 u126 126),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2205,Z7429,Z2205,Z2205⟩,Z3397⟩,⟨⟨(R u107 Z547 107),(R Z4989 u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R u27 Z1386 27) u59 59),(R Z6809 u30 30),(R (R u27 Z1386 27) u59 59),(R (R u27 Z1386 27) u59 59)⟩,⟨(R u128 (R u112 Z2475 112) 128),Z7667,(R u128 (R u112 Z2475 112) 128),(R u128 (R u112 Z2475 112) 128)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4043 u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z989,Z5216,Z989,Z989⟩,⟨Z1838,Z7075,Z1838,Z1838⟩,(R u56 Z2746 56)⟩,⟨⟨Z269,(R Z4558 u96 96),Z269,Z269⟩,⟨Z1123,Z5599,Z1123,Z1123⟩,⟨Z2017,(R (R Z7338 u16 16) u80 80),Z2017,Z2017⟩,(R u60 (R (R Z3076 u28 28) u59 59) 60)⟩,⟨⟨(R Z405 u80 80),(R Z4828 u96 96),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u27 Z1270 27),(R (R Z6262 u16 16) u80 80),(R u27 Z1270 27),(R u27 Z1270 27)⟩,⟨(R (R u107 Z2241 107) u111 111),Z7496,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3462⟩,⟨⟨(R Z614 u80 80),(R Z5040 u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1514,Z6887,Z1514,Z1514⟩,⟨(R u113 Z2516 113),(R Z7700 u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3688⟩⟩,⟨⟨⟨Z165,(R Z4126 u78 78),Z165,Z165⟩,⟨Z1019,(R (R Z5275 u96 96) u126 126),Z1019,Z1019⟩,⟨Z1875,(R Z7140 u30 30),Z1875,Z1875⟩,(R u56 Z2793 56)⟩,⟨⟨Z309,(R Z4616 u126 126),Z309,Z309⟩,⟨Z1142,Z5632,Z1142,Z1142⟩,⟨(R u56 Z2055 56),(R (R (R Z7362 u16 16) u30 30) u80 80),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z472,Z4870,Z472,Z472⟩,⟨(R (R Z1330 u28 28) u30 30),(R (R Z6715 u16 16) u80 80),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u45 Z2301 45),(R Z7537 u30 30),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3533⟩,⟨⟨(R u109 Z664 109),(R Z5080 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u27 Z1584 27),Z6932,(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u113 Z2552 113),(R Z7776 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27266 ok27266)
