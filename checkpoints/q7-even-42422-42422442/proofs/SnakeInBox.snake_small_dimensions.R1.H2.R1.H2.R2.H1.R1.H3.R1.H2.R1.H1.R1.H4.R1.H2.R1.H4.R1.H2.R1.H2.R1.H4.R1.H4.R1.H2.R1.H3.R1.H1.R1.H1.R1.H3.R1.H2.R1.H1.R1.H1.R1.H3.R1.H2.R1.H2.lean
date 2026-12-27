import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s30942 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008913528579162128) (lf 57349) (lf 57349)) (node (lf 92919941079177) (lf 1117005965339246620) (lf 92919941079177) (lf 92919941079177)) (node (lf 100949364644899552838074382) (lf 639588116121894924) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15839592656) (lf 15972810800) (lf 15839592656) (lf 15839592656))) (node (node (lf 900799099506311300) (lf 139651063988252) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4362477609) (lf 7822320312737077985344) (lf 4362477609) (lf 4362477609)) (node (lf 2023641) (lf 6272631653468280750094) (lf 2023641) (lf 2023641)) (lf 8523849851)) (node (node (lf 10035389090457605734408) (lf 7379472327789397770256) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 35737953558569) (lf 116011631378500) (lf 35737953558569) (lf 35737953558569)) (node (lf 1843423) (lf 11409817642) (lf 1843423) (lf 1843423)) (lf 3440925)) (node (node (lf 8191210140077751713934) (lf 139650191573046) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412670170696942895236) (lf 13154017348) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911047) (lf 104464745103398) (lf 16040911047) (lf 16040911047)) (lf 3424597))) (node (node (node (lf 1335443) (lf 12214255651) (lf 1335443) (lf 1335443)) (node (lf 876587) (lf 7600878300367170224158) (lf 876587) (lf 876587)) (node (lf 6510223433) (lf 738667307924226060) (lf 6510223433) (lf 6510223433)) (node (lf 139104933028083) (lf 1556668) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13624500363) (lf 1008911880586788928) (lf 13624500363) (lf 13624500363)) (node (lf 12685090995) (lf 9298276022413756923988) (lf 12685090995) (lf 12685090995)) (node (lf 8120967257) (lf 882783596853985294) (lf 8120967257) (lf 8120967257)) (lf 139105067245805)) (node (node (lf 3422724115) (lf 11274616860) (lf 3422724115) (lf 3422724115)) (node (lf 172631513251866) (lf 1098994318561935396) (lf 172631513251866) (lf 172631513251866)) (node (lf 1013431976446263456) (lf 15570567272) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3162407)) (node (node (lf 1400995) (lf 136353267253326) (lf 1400995) (lf 1400995)) (node (lf 99135754527527676485877828) (lf 720654014831771656) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16712016101) (lf 8781695105466144456742) (lf 16712016101) (lf 16712016101)) (lf 3490145))) (node (node (node (lf 13221568645) (lf 15033172003) (lf 13221568645) (lf 13221568645)) (node (lf 59926403915789) (lf 9372062969021915398174) (lf 59926403915789) (lf 59926403915789)) (node (lf 680003) (lf 1044912086343614476) (lf 680003) (lf 680003)) (node (lf 2023543) (lf 13154893892) (lf 2023543) (lf 2023543))) (node (node (lf 94567463469188) (lf 1135030264486920288) (lf 94567463469188) (lf 94567463469188)) (node (lf 16443220117) (lf 1044951121154342920) (lf 16443220117) (lf 16443220117)) (node (lf 1827037) (lf 8707908115977032499214) (lf 1827037) (lf 1827037)) (lf 140204578889919)) (node (node (lf 10671546503) (lf 113260301500446) (lf 10671546503) (lf 10671546503)) (node (lf 139650863194270) (lf 1044951123972915250) (lf 139650863194270) (lf 139650863194270)) (node (lf 1990819) (lf 93469494558756) (lf 1990819) (lf 1990819)) (lf 3178809)) (node (node (lf 6912663591) (lf 900806791724777500) (lf 6912663591) (lf 6912663591)) (node (lf 7969930299079227113608) (lf 6789149491433807593480) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040943819) (lf 1098981674580869162) (lf 16040943819) (lf 16040943819)) (lf 3277173))) (node (node (node (lf 11208417415) (lf 107212987154460) (lf 11208417415) (lf 11208417415)) (node (lf 3288686607) (lf 8265069181109560524844) (lf 3288686607) (lf 3288686607)) (node (lf 9003002017000365523092) (lf 12751831052) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528306077753) (lf 130857453863016) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 927828394321764486) (lf 711647907975233552) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 105015777091735) (lf 1062965520066510862) (lf 105015777091735) (lf 105015777091735)) (node (lf 8389402717) (lf 765703206855852070) (lf 8389402717) (lf 8389402717)) (lf 3227913)) (node (node (lf 10478164980977407000588) (lf 100067101294636) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 869299194305118368) (lf 129756533588076) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15638241445) (lf 1044938478649671716) (lf 15638241445) (lf 15638241445)) (lf 3293509)) (node (node (lf 26940786663433) (lf 1116987273641295900) (lf 26940786663433) (lf 26940786663433)) (node (lf 7315529797) (lf 882808890184990728) (lf 7315529797) (lf 7315529797)) (node (lf 8523735119) (lf 12752224304) (lf 8523735119) (lf 8523735119)) (lf 3539325)))) (node (node (node (node (lf 1106053) (lf 1335324) (lf 1106053) (lf 1106053)) (node (lf 128104447402121) (lf 1135023662652096540) (lf 128104447402121) (lf 128104447402121)) (node (lf 8781650092566125297862) (lf 8559928838321111941132) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16443662515) (lf 882809992917844024) (lf 16443662515) (lf 16443662515))) (node (node (lf 900812294115631236) (lf 900827138461597726) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 26941055115281) (lf 8265096213702441074752) (lf 26941055115281) (lf 26941055115281)) (node (lf 1728663) (lf 7674584203072756809742) (lf 1728663) (lf 1728663)) (lf 16980599027)) (node (node (lf 88520417992841) (lf 7379562399781945344016) (lf 88520417992841) (lf 88520417992841)) (node (lf 1405189058262908968) (lf 747687703667327012) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 1843297) (lf 127554087092272) (lf 1843297) (lf 1843297)) (lf 3359007)) (node (node (lf 123708011454609) (lf 123158187999296) (lf 123708011454609) (lf 123708011454609)) (node (lf 6912794631) (lf 1099005866588143720) (lf 6912794631) (lf 6912794631)) (node (lf 9076870068535266164902) (lf 11140464678) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359063))) (node (node (node (lf 1409359877) (lf 12885426211) (lf 1409359877) (lf 1409359877)) (node (lf 1053936882281627786) (lf 9150449838557864919070) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 123709085573321) (lf 90169349013516) (lf 123709085573321) (lf 123709085573321)) (node (lf 16443662549) (lf 1071964476071067716) (lf 16443662549) (lf 16443662549))) (node (node (lf 24740957921293) (lf 1135014321366990912) (lf 24740957921293) (lf 24740957921293)) (node (lf 12685041813) (lf 950336496316022792) (lf 12685041813) (lf 12685041813)) (node (lf 16711885013) (lf 9529851918) (lf 16711885013) (lf 16711885013)) (lf 139104127525053)) (node (node (lf 46731190509573) (lf 13422362652) (lf 46731190509573) (lf 46731190509573)) (node (lf 12953559213) (lf 116011094556710) (lf 12953559213) (lf 12953559213)) (node (lf 106994141370981130044981282) (lf 747687701318516772) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3457327)) (node (node (lf 10773348923201055662114) (lf 136353669906516) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 99135754527527676485861384) (lf 8781289765007005958152) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16712016073) (lf 103365501911082) (lf 16712016073) (lf 16712016073)) (lf 3195235))) (node (node (node (lf 11074183301) (lf 16643981347) (lf 11074183301) (lf 11074183301)) (node (lf 130303739125925) (lf 9150512894450206359592) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728659) (lf 7674674273965792755724) (lf 1728659) (lf 1728659)) (node (lf 8523800679) (lf 15570813032) (lf 8523800679) (lf 8523800679))) (node (node (lf 43432789811215) (lf 86871082516496) (lf 43432789811215) (lf 43432789811215)) (node (lf 1098981675520901268) (lf 14161084424) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1810587) (lf 846770198366470164) (lf 1810587) (lf 1810587)) (lf 1148555359906676926)) (node (node (lf 2080612379) (lf 138549069316126) (lf 2080612379) (lf 2080612379)) (node (lf 175926222979120) (lf 116011228921912) (lf 175926222979120) (lf 175926222979120)) (node (lf 7852597349) (lf 882795691481890852) (lf 7852597349) (lf 7852597349)) (lf 3391803)) (node (node (lf 127004935774343) (lf 1116979577059786780) (lf 127004935774343) (lf 127004935774343)) (node (lf 8560262142083443753096) (lf 7231889363602151653384) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9224444023324234301610) (lf 7674728333653995716650) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3375481))) (node (node (node (lf 9740061023700435124228) (lf 100066497314844) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7449485327) (lf 9371954890327439704108) (lf 7449485327) (lf 7449485327)) (node (lf 729111) (lf 9002947933666353479692) (lf 729111) (lf 729111)) (lf 13872496543862660726840)) (node (node (lf 26939175854093) (lf 864770297587531792) (lf 26939175854093) (lf 26939175854093)) (node (lf 105015642841255) (lf 950349691261059092) (lf 105015642841255) (lf 105015642841255)) (node (lf 6241820701) (lf 11141382182) (lf 6241820701) (lf 6241820701)) (lf 3244301)) (node (node (lf 1288081172555055126) (lf 116559775957036) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 565315) (lf 1728700) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 1062953976670814244) (lf 16443547845) (lf 16443547845)) (lf 3457353)) (node (node (lf 57727112241161) (lf 954863182198259740) (lf 57727112241161) (lf 57727112241161)) (node (lf 12249124504285802479684) (lf 882809989696618504) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 16040911055) (lf 129754989428784) (lf 16040911055) (lf 16040911055)) (lf 3441023)))) (node (node (node (node (lf 1597573) (lf 10940039198) (lf 1597573) (lf 1597573)) (node (lf 128105521160329) (lf 1144050653250650140) (lf 128105521160329) (lf 128105521160329)) (node (lf 8781650092016033906830) (lf 738678309214519308) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007157) (lf 8707746009480191049784) (lf 2007157) (lf 2007157))) (node (node (lf 5033517067) (lf 1144008874291871788) (lf 5033517067) (lf 5033517067)) (node (lf 1466419) (lf 9371873840927309676616) (lf 1466419) (lf 1466419)) (node (lf 1630359) (lf 8560036925811680657422) (lf 1630359) (lf 1630359)) (lf 1144052860663513322)) (node (node (lf 114909770817677) (lf 9298059812248247402512) (lf 114909770817677) (lf 114909770817677)) (node (lf 106115288719529) (lf 950360687451242532) (lf 106115288719529) (lf 106115288719529)) (node (lf 1585320401457315920) (lf 12349341752) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3490079)) (node (node (lf 1008911880453079184) (lf 113263120072776) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15503843527) (lf 15839420524) (lf 15503843527) (lf 15503843527)) (node (lf 13282128667113555558440) (lf 104466222465062) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3473755))) (node (node (node (lf 2483134469) (lf 13423108168) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131661) (lf 9150485867354883948574) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085573265) (lf 846770197829599244) (lf 123709085573265) (lf 123709085573265)) (node (lf 136905641205973) (lf 1071984267280367720) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3020136461) (lf 1008916280780783688) (lf 3020136461) (lf 3020136461)) (node (lf 12685090981) (lf 1004392885984198664) (lf 12685090981) (lf 12685090981)) (node (lf 1117015867454554312) (lf 936852086116188174) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 1139548160517701820)) (node (node (lf 116558232961156) (lf 16643981340) (lf 116558232961156) (lf 116558232961156)) (node (lf 138551351550124) (lf 1044951123167608870) (lf 138551351550124) (lf 138551351550124)) (node (lf 1876163) (lf 8560036937906308562980) (lf 1876163) (lf 1876163)) (lf 3309873)) (node (node (lf 125905692598437) (lf 138553498501216) (lf 125905692598437) (lf 125905692598437)) (node (lf 128106595147913) (lf 10738532360) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150634525732254580904) (lf 8707691958588081111082) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3211625))) (node (node (node (lf 1006706695) (lf 16912449571) (lf 1006706695) (lf 1006706695)) (node (lf 130303739076749) (lf 9298167911833444024360) (lf 130303739076749) (lf 130303739076749)) (node (lf 102762974726248130400632900) (lf 882808890453426188) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712130791) (lf 127556503011396) (lf 16712130791) (lf 16712130791))) (node (node (lf 113809185431691) (lf 105562780467216) (lf 113809185431691) (lf 113809185431691)) (node (lf 1499191) (lf 950350790370050062) (lf 1499191) (lf 1499191)) (node (lf 1728667) (lf 1062952876085444628) (lf 1728667) (lf 1728667)) (lf 3195139)) (node (node (lf 10671579275) (lf 105564391079976) (lf 10671579275) (lf 10671579275)) (node (lf 175926222979120) (lf 1062965522885083192) (lf 175926222979120) (lf 175926222979120)) (node (lf 7315693637) (lf 11006246948) (lf 7315693637) (lf 7315693637)) (lf 3375425)) (node (node (lf 8486322021408760414342) (lf 900812289282998300) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15772278987) (lf 828737101985349640) (lf 15772278987) (lf 15772278987)) (node (lf 16980484331) (lf 129753781469226) (lf 16980484331) (lf 16980484331)) (lf 3506553))) (node (node (node (lf 9740205152083120300036) (lf 109964249595932) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 7449403407) (lf 8265069186607118663734) (lf 7449403407) (lf 7449403407)) (node (lf 778263) (lf 129751768203276) (lf 778263) (lf 778263)) (lf 136904835801273)) (node (node (lf 44533509398543) (lf 1134986279256293392) (lf 44533509398543) (lf 44533509398543)) (node (lf 135802505322663) (lf 1062965520469164052) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101305045) (lf 103365502828586) (lf 15101305045) (lf 15101305045)) (lf 3457297)) (node (node (lf 88521357582479) (lf 139649520484396) (lf 88521357582479) (lf 88521357582479)) (node (lf 1663171) (lf 134154580115572) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 127554355527716) (lf 1892455) (lf 1892455)) (lf 3490125)) (node (node (lf 31338833158153) (lf 1116998268757737500) (lf 31338833158153) (lf 31338833158153)) (node (lf 12249124504285399777292) (lf 107761266884616) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 16040960209) (lf 936856480001851440) (lf 16040960209) (lf 16040960209)) (lf 10939924496)))) (node (node (node (node (lf 1597575) (lf 11274838056) (lf 1597575) (lf 1597575)) (node (lf 1044936279962468488) (lf 9150341752166807830558) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 5436465169) (lf 882793497290637324) (lf 5436465169) (lf 5436465169)) (node (lf 68727597867093) (lf 130854232637496) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13624254603) (lf 900827140743299136) (lf 13624254603) (lf 13624254603)) (node (lf 12282388627) (lf 9150593980134220103758) (lf 12282388627) (lf 12282388627)) (node (lf 6510288981) (lf 855777397218557966) (lf 6510288981) (lf 6510288981)) (lf 1711436586065756252)) (node (node (lf 936836693155233932) (lf 9298275985030361579536) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 16711688377) (lf 1044951123033391140) (lf 16711688377) (lf 16711688377)) (node (lf 1013431976714764496) (lf 1556640) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3227941)) (node (node (lf 352291) (lf 138551887888456) (lf 352291) (lf 352291)) (node (lf 57729796874309) (lf 630578717843881992) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257865) (lf 12617826342) (lf 15638257865) (lf 15638257865)) (lf 3375457))) (node (node (node (lf 4630814725) (lf 14227767331) (lf 4630814725) (lf 4630814725)) (node (lf 59926403964941) (lf 8265096195010743402526) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027399313) (lf 103363488645132) (lf 14027399313) (lf 14027399313)) (node (lf 16980549861) (lf 15973449838) (lf 16980549861) (lf 16980549861))) (node (node (lf 774698310208405636) (lf 954876381639639118) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16443187365) (lf 950360685572194312) (lf 16443187365) (lf 16443187365)) (node (lf 1007691) (lf 1071961174449176590) (lf 1007691) (lf 1007691)) (lf 1720444884832141406)) (node (node (lf 3691241495) (lf 94568603549726) (lf 3691241495) (lf 3691241495)) (node (lf 140200551833759) (lf 14161362986) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892547) (lf 6789167521225479897124) (lf 1892547) (lf 1892547)) (lf 3326259)) (node (node (lf 15369347237) (lf 139654889193596) (lf 15369347237) (lf 15369347237)) (node (lf 128106595131529) (lf 846766899026231304) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846266603) (lf 936852087995236394) (lf 16846266603) (lf 16846266603)) (lf 3195245))) (node (node (node (lf 11208302727) (lf 17046683683) (lf 11208302727) (lf 11208302727)) (node (lf 1062952877763674252) (lf 9150404810258172526636) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 9003002018649834406084) (lf 12617613324) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114783975) (lf 129756331606096) (lf 17114783975) (lf 17114783975))) (node (node (lf 711647915559436422) (lf 123154966773776) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 11437512781245968597014) (lf 104463134777358) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 9224371956932425629850) (lf 828752502127525924) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3318163)) (node (node (lf 1279038238836817932) (lf 123156577386536) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691389089) (lf 107764756668484) (lf 106115691389089) (lf 106115691389089)) (node (lf 6778560549) (lf 8781478931584518651940) (lf 6778560549) (lf 6778560549)) (lf 3506497)) (node (node (lf 31338833174565) (lf 819749693805658140) (lf 31338833174565) (lf 31338833174565)) (node (lf 5436432397) (lf 1044909887320358920) (lf 5436432397) (lf 5436432397)) (node (lf 16980484269) (lf 1044936275599491120) (lf 16980484269) (lf 16980484269)) (lf 3391869))) (node (node (node (lf 110510650499205) (lf 123156241842204) (lf 110510650499205) (lf 110510650499205)) (node (lf 1360147563424301070) (lf 9150539923744552026166) (lf 1360147563424301070) (lf 1360147563424301070)) (node (lf 103367511432038938879508502) (lf 87970460073998) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 9187586568371679461560)) (node (node (lf 44533509398537) (lf 7379409277394614468624) (lf 44533509398537) (lf 44533509398537)) (node (lf 9076626847213796245654) (lf 116009618112550) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 794719) (lf 1044928582776586282) (lf 794719) (lf 794719)) (lf 3293461)) (node (node (lf 8191075032088930599054) (lf 116560447045686) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 97926681115941660810297348) (lf 1044951125180874820) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577798375) (lf 855777398829170726) (lf 16577798375) (lf 16577798375)) (lf 3457359)) (node (node (lf 57728186064937) (lf 1135017065582231580) (lf 57728186064937) (lf 57728186064937)) (node (lf 100949364644900102929465414) (lf 130851011411976) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15973843176) (lf 13959299120) (lf 15973843176) (lf 15973843176)) (lf 878288798419763216))))) (node (node (node (node (node (lf 90119) (lf 1135014318145765392) (lf 90119) (lf 90119)) (node (lf 128104447402149) (lf 1135020364117164060) (lf 128104447402149) (lf 128104447402149)) (node (lf 131405666967695) (lf 846754804666581004) (lf 131405666967695) (lf 131405666967695)) (node (lf 7852679219) (lf 16375513136) (lf 7852679219) (lf 7852679219))) (node (node (lf 7379454313395251101828) (lf 756694358199435294) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3288670225) (lf 8265042170506912530496) (lf 3288670225) (lf 3288670225)) (node (lf 1777815) (lf 738668407435853838) (lf 1777815) (lf 1777815)) (lf 1024123)) (node (node (lf 79724190736521) (lf 7600833256674315042832) (lf 79724190736521) (lf 79724190736521)) (node (lf 66524816023607) (lf 130856044986478) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827023) (lf 101165807632432) (lf 1827023) (lf 1827023)) (lf 3473693)) (node (node (lf 106113677910161) (lf 109964048269376) (lf 106113677910161) (lf 106113677910161)) (node (lf 1026937276495052932) (lf 14161576004) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911015) (lf 936839987327270950) (lf 16040911015) (lf 16040911015)) (lf 3473749))) (node (node (node (lf 1597587) (lf 12215148598) (lf 1597587) (lf 1597587)) (node (lf 94569476931722) (lf 7379562407478526738462) (lf 94569476931722) (lf 94569476931722)) (node (lf 5436416017) (lf 846766899294666764) (lf 5436416017) (lf 5436416017)) (node (lf 16712114419) (lf 936856487249707076) (lf 16712114419) (lf 16712114419))) (node (node (lf 7453250302387237781643) (lf 1008913531800387648) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12416606373) (lf 9372081013107238862932) (lf 12416606373) (lf 12416606373)) (node (lf 8120901705) (lf 936826793187737614) (lf 8120901705) (lf 8120901705)) (lf 139105067180221)) (node (node (lf 12013707411) (lf 11543085084) (lf 12013707411) (lf 12013707411)) (node (lf 172631513186330) (lf 14161313828) (lf 172631513186330) (lf 172631513186330)) (node (lf 843877) (lf 15839002732) (lf 843877) (lf 843877)) (lf 3391789)) (node (node (lf 1466531) (lf 138552290541646) (lf 1466531) (lf 1466531)) (node (lf 99135164195684672269221896) (lf 6124958618387998687240) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241481) (lf 127554489745446) (lf 15638241481) (lf 15638241481)) (lf 3514795))) (node (node (node (lf 10000375941) (lf 15033720928) (lf 10000375941) (lf 10000375941)) (node (lf 11068532859376786292748) (lf 7822239234749645635624) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1745107) (lf 1071933684510490636) (lf 1745107) (lf 1745107)) (node (lf 8523817079) (lf 1044949475510779984) (lf 8523817079) (lf 8523817079))) (node (node (lf 94567664820356) (lf 1144037463741677664) (lf 94567664820356) (lf 94567664820356)) (node (lf 16443023509) (lf 1044957718224109576) (lf 16443023509) (lf 16443023509)) (node (lf 1810643) (lf 8781695092272004923406) (lf 1810643) (lf 1810643)) (lf 140204578824383)) (node (node (lf 12282224791) (lf 116558836432926) (lf 12282224791) (lf 12282224791)) (node (lf 1144019871287656606) (lf 1062965522482430002) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 8929278100447367282850) (lf 828752495148138532) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211577)) (node (node (lf 88859811120682653817520134) (lf 927828389891653660) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8560226109437932765320) (lf 8560036922513145774088) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943787) (lf 12617859114) (lf 16040943787) (lf 16040943787)) (lf 3309941))) (node (node (node (lf 13356032135) (lf 92369915805724) (lf 13356032135) (lf 13356032135)) (node (lf 7449485355) (lf 9150512896649229615148) (lf 7449485355) (lf 7449485355)) (node (lf 729171) (lf 8781532961585907662860) (lf 729171) (lf 729171)) (lf 13872496543863466164312)) (node (node (lf 927828394254614662) (lf 756683904920027152) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 135802505339063) (lf 1071972719321268238) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510321693) (lf 91270202916902) (lf 6510321693) (lf 6510321693)) (lf 3293449)) (node (node (lf 1279072873654419468) (lf 105564659515436) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 106115624304800) (lf 130856045215854) (lf 106115624304800) (lf 106115624304800)) (node (lf 16443613413) (lf 1062952877159186468) (lf 16443613413) (lf 16443613413)) (lf 3375433)) (node (node (lf 57727649128487) (lf 1144008871808172060) (lf 57727649128487) (lf 57727649128487)) (node (lf 5436383245) (lf 936852085713534984) (lf 5436383245) (lf 5436383245)) (node (lf 17114718443) (lf 107764756545584) (lf 17114718443) (lf 17114718443)) (lf 3359103)))) (node (node (node (node (lf 1138821) (lf 548892) (lf 1138821) (lf 1138821)) (node (lf 101716168319113) (lf 1144030862041055260) (lf 101716168319113) (lf 101716168319113)) (node (lf 8191291231262545068174) (lf 78074720927756) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577880243) (lf 936853188446388280) (lf 16577880243) (lf 16577880243))) (node (node (lf 1138699) (lf 954855490918711336) (lf 1138699) (lf 1138699)) (node (lf 35737416605713) (lf 9150593972437638709312) (lf 35737416605713) (lf 35737416605713)) (node (lf 1827015) (lf 8560027918612425900046) (lf 1827015) (lf 1827015)) (lf 16980599019)) (node (node (lf 114909770817679) (lf 7600923328666862616592) (lf 114909770817679) (lf 114909770817679)) (node (lf 12953526455) (lf 950350791846445092) (lf 12953526455) (lf 12953526455)) (node (lf 12986944728738600517712) (lf 130852622024752) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3408159)) (node (node (lf 105563922088080) (lf 136352327729216) (lf 105563922088080) (lf 105563922088080)) (node (lf 13893181639) (lf 15570985064) (lf 13893181639) (lf 13893181639)) (node (lf 1908841) (lf 7674674288259443916838) (lf 1908841) (lf 1908841)) (lf 3424599))) (node (node (node (lf 2483101701) (lf 12886237248) (lf 2483101701) (lf 2483101701)) (node (lf 128654337392778) (lf 9298023791147809767454) (lf 128654337392778) (lf 128654337392778)) (node (lf 14027448521) (lf 846767998806310924) (lf 14027448521) (lf 14027448521)) (node (lf 139104933028069) (lf 13154877508) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1946296333) (lf 1144021520621748288) (lf 1946296333) (lf 1946296333)) (node (lf 16443220147) (lf 950337595827666952) (lf 16443220147) (lf 16443220147)) (node (lf 15101272265) (lf 8560117990604973473806) (lf 15101272265) (lf 15101272265)) (lf 1139548161054703836)) (node (node (lf 1243008891726479364) (lf 13825064988) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 16980123837) (lf 116011228774438) (lf 16980123837) (lf 16980123837)) (node (lf 1892581) (lf 6789149506826970382372) (lf 1892581) (lf 1892581)) (lf 3178801)) (node (node (lf 88255274378863047984037892) (lf 138552693194836) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114912455614661) (lf 78074452492296) (lf 114912455614661) (lf 114912455614661)) (node (lf 16712016041) (lf 104465013538858) (lf 16712016041) (lf 16712016041)) (lf 3260771))) (node (node (node (lf 13221666949) (lf 16644333688) (lf 13221666949) (lf 13221666949)) (node (lf 130304812884139) (lf 9150539916047970631720) (lf 130304812884139) (lf 130304812884139)) (node (lf 1744981) (lf 8707691942095406694412) (lf 1744981) (lf 1744981)) (node (lf 8523800631) (lf 9002947964452679057476) (lf 8523800631) (lf 8523800631))) (node (node (lf 5301739535) (lf 92368640737296) (lf 5301739535) (lf 5301739535)) (node (lf 1098979476094877844) (lf 14161117196) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 2056415) (lf 103364025516052) (lf 2056415) (lf 2056415)) (lf 1148553160883421374)) (node (node (lf 237595) (lf 139648580960286) (lf 237595) (lf 237595)) (node (lf 175926222979120) (lf 950367285863284792) (lf 175926222979120) (lf 175926222979120)) (node (lf 7047258181) (lf 936838887815643172) (lf 7047258181) (lf 7047258181)) (lf 3506491)) (node (node (lf 819747502366670982) (lf 1134993975837704220) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1663051) (lf 7674611221371986198536) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 8560172049193664806954) (lf 1941613) (lf 1941613)) (lf 3408249))) (node (node (node (lf 79791760605864921497911300) (lf 107214597963804) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 2886000655) (lf 9372062976718496792620) (lf 2886000655) (lf 2886000655)) (node (lf 680007) (lf 114358605185036) (lf 680007) (lf 680007)) (lf 136905641238745)) (node (node (lf 44531361898509) (lf 900799095143366672) (lf 44531361898509) (lf 44531361898509)) (node (lf 105015642841239) (lf 950360686377500692) (lf 105015642841239) (lf 105015642841239)) (node (lf 1024093) (lf 93469226172458) (lf 1024093) (lf 1024093)) (lf 3293453)) (node (node (lf 1288081172555055118) (lf 123156845821996) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 614467) (lf 1540191) (lf 614467) (lf 614467)) (node (lf 16443547813) (lf 1071961175925571620) (lf 16443547813) (lf 16443547813)) (lf 3375437)) (node (node (lf 31339370061861) (lf 927847081589604380) (lf 31339370061861) (lf 31339370061861)) (node (lf 12249052440094292082700) (lf 1044939576282251272) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 17114718415) (lf 134153036005424) (lf 17114718415) (lf 17114718415)) (lf 3473791)))) (node (node (node (node (lf 1138823) (lf 10603749406) (lf 1138823) (lf 1138823)) (node (lf 828755251310133384) (lf 1144052852273938460) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1712209) (lf 765699906978791436) (lf 1712209) (lf 1712209)) (node (lf 68727597867123) (lf 107764488110136) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9597722763) (lf 900827140072210486) (lf 9597722763) (lf 9597722763)) (node (lf 3691405331) (lf 9150593976835685220424) (lf 3691405331) (lf 3691405331)) (node (lf 2023575) (lf 8781397854696597929998) (lf 2023575) (lf 2023575)) (lf 2072701)) (node (node (lf 114909770817673) (lf 9371846788543219826704) (lf 114909770817673) (lf 114909770817673)) (node (lf 136902151184567) (lf 116011094540324) (lf 136902151184567) (lf 136902151184567)) (node (lf 123709890961569) (lf 12752224416) (lf 123709890961569) (lf 123709890961569)) (lf 3522847)) (node (node (lf 123158188531856) (lf 116561655005256) (lf 123158188531856) (lf 123158188531856)) (node (lf 13893165191) (lf 15973638254) (lf 13893165191) (lf 13893165191)) (node (lf 13282196222757367775272) (lf 882808892198256678) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3490139))) (node (node (node (lf 4630618117) (lf 13423370312) (lf 4630618117) (lf 4630618117)) (node (lf 59926672416811) (lf 9298059819944828796958) (lf 59926672416811) (lf 59926672416811)) (node (lf 14027448465) (lf 855777397084340236) (lf 14027448465) (lf 14027448465)) (node (lf 16712114405) (lf 15570796648) (lf 16712114405) (lf 16712114405))) (node (node (lf 80999653353768227677749252) (lf 1117002671837872200) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12685090965) (lf 950350789967396872) (lf 12685090965) (lf 12685090965)) (node (lf 761931) (lf 1044938477173276686) (lf 761931) (lf 761931)) (lf 9335178535360133824700)) (node (node (lf 1237015) (lf 16912449564) (lf 1237015) (lf 1237015)) (node (lf 106115691372703) (lf 1062965521677123622) (lf 106115691372703) (lf 106115691372703)) (node (lf 1876131) (lf 8781397866791225835556) (lf 1876131) (lf 1876131)) (lf 3162419)) (node (node (lf 11342749829) (lf 139653010145376) (lf 11342749829) (lf 11342749829)) (node (lf 128107132035269) (lf 6125057697579801018376) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976939) (lf 8781478934883053535274) (lf 7449976939) (lf 7449976939)) (lf 3228009))) (node (node (node (lf 2617319431) (lf 16912769148) (lf 2617319431) (lf 2617319431)) (node (lf 846771849111306380) (lf 9371954888128416448552) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 102762089264516544363790356) (lf 936852085981970444) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16712130743) (lf 129755526299716) (lf 16712130743) (lf 16712130743))) (node (node (lf 87420906365063) (lf 109960827043856) (lf 87420906365063) (lf 87420906365063)) (node (lf 31339772796967) (lf 950357387439915022) (lf 31339772796967) (lf 31339772796967)) (node (lf 2056395) (lf 12617678868) (lf 2056395) (lf 2056395)) (lf 3260675)) (node (node (lf 86871821664394) (lf 109962437656616) (lf 86871821664394) (lf 86871821664394)) (node (lf 175926222979120) (lf 1071972722139840568) (lf 175926222979120) (lf 175926222979120)) (node (lf 7315693605) (lf 7674674287159932289060) (lf 7315693605) (lf 7315693605)) (lf 3408193)) (node (node (lf 1035927981061849222) (lf 1008898681950502940) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893197963) (lf 103363220209672) (lf 13893197963) (lf 13893197963)) (node (lf 15906726061) (lf 1071954575231434800) (lf 15906726061) (lf 15906726061)) (lf 3187075))) (node (node (node (lf 92918464454791) (lf 113260637044764) (lf 92918464454791) (lf 92918464454791)) (node (lf 1360113478563840014) (lf 9150512902146787754038) (lf 1360113478563840014) (lf 1360113478563840014)) (node (lf 974919) (lf 134149814779916) (lf 974919) (lf 974919)) (lf 1121531563521933528)) (node (node (lf 26939175837705) (lf 1143993478645252112) (lf 26939175837705) (lf 26939175837705)) (node (lf 7010591510958326464662) (lf 1071972719723921428) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980386013) (lf 104465014456362) (lf 16980386013) (lf 16980386013)) (lf 3522833)) (node (node (lf 105014166282391) (lf 105565330604086) (lf 105014166282391) (lf 105014166282391)) (node (lf 1613893) (lf 1728702) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 129753378816036) (lf 7449944167) (lf 7449944167)) (lf 3539277)) (node (node (lf 57728185999397) (lf 1135012667535654940) (lf 57728185999397) (lf 57728185999397)) (node (lf 12249124504285802430476) (lf 114358336749576) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 16040927441) (lf 1044942872669356080) (lf 16040927441) (lf 16040927441)) (lf 13087408144)))) (node (node (node (node (lf 1204363) (lf 13087604776) (lf 1204363) (lf 1204363)) (node (lf 1044936279962452104) (lf 9297915704756752678942) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 53331750412361) (lf 1062937482385784844) (lf 53331750412361) (lf 53331750412361)) (node (lf 68727329300565) (lf 134152767569976) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 11476787339) (lf 927847087293972544) (lf 11476787339) (lf 11476787339)) (node (lf 16308953267) (lf 9372062995410194464846) (lf 16308953267) (lf 16308953267)) (node (lf 5973385289) (lf 7231889366900686536718) (lf 5973385289) (lf 5973385289)) (lf 1711436586065690716)) (node (node (lf 936836693155233928) (lf 9372062961325334003728) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 16711622825) (lf 1044957720103157796) (lf 16711622825) (lf 16711622825)) (node (lf 8302034753247350751392) (lf 1071964474192019524) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3260709)) (node (node (lf 417827) (lf 139651399532616) (lf 417827) (lf 417827)) (node (lf 44535120437257) (lf 846753704886501384) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257833) (lf 12752044070) (lf 15638257833) (lf 15638257833)) (lf 3408225))) (node (node (node (lf 9463472261) (lf 14228414548) (lf 9463472261) (lf 9463472261)) (node (lf 26941055082509) (lf 9150539910550412492830) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206673) (lf 104463000272908) (lf 15101206673) (lf 15101206673)) (node (lf 16980549845) (lf 16376103028) (lf 16980549845) (lf 16980549845))) (node (node (lf 79174300680324) (lf 1008922877850550356) (lf 79174300680324) (lf 79174300680324)) (node (lf 16443187349) (lf 116011094310920) (lf 16443187349) (lf 16443187349)) (node (lf 614427) (lf 8560172033800502018062) (lf 614427) (lf 614427)) (lf 1720444884832075870)) (node (node (lf 3691175943) (lf 100066161770526) (lf 3691175943) (lf 3691175943)) (node (lf 105565935550622) (lf 127558314950704) (lf 105565935550622) (lf 105565935550622)) (node (lf 1990891) (lf 846770199440212004) (lf 1990891) (lf 1990891)) (lf 3359031)) (node (node (lf 8412490009117514285188) (lf 756691601501437980) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128107132035209) (lf 8560027915313891016712) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726091) (lf 1044938479052324906) (lf 15906726091) (lf 15906726091)) (lf 3342701))) (node (node (node (lf 13355786375) (lf 17046986878) (lf 13355786375) (lf 13355786375)) (node (lf 8707709974640019669132) (lf 7600959372857044434988) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8117540287063797563540) (lf 882809989965053964) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114783927) (lf 130855843250256) (lf 17114783927) (lf 17114783927))) (node (node (lf 7600770206283894702214) (lf 136349106503696) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015777091763) (lf 116011228577806) (lf 105015777091763) (lf 105015777091763)) (node (lf 1810525) (lf 103365100175396) (lf 1810525) (lf 1810525)) (lf 3350935)) (node (node (lf 10478164980977407000588) (lf 136350717116456) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115557171361) (lf 116011631607876) (lf 106115557171361) (lf 106115557171361)) (node (lf 15906709733) (lf 101166076067876) (lf 15906709733) (lf 15906709733)) (lf 3522881)) (node (node (lf 22542605918217) (lf 900814488306286620) (lf 22542605918217) (lf 22542605918217)) (node (lf 7315480645) (lf 9127198728) (lf 7315480645) (lf 7315480645)) (node (lf 1135037413930598572) (lf 1062950674377408560) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3416479))) (node (node (node (lf 110512261111941) (lf 123158389325852) (lf 110512261111941) (lf 110512261111941)) (node (lf 3288703017) (lf 9371900852629469298742) (lf 3288703017) (lf 3288703017)) (node (lf 1777875) (lf 1071944681774759950) (lf 1777875) (lf 1777875)) (lf 1121531562716496056)) (node (node (lf 10035389073414974177288) (lf 9371657637358869921808) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9076653869361651826838) (lf 116010826072120) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778319) (lf 1062942981286101034) (lf 778319) (lf 778319)) (lf 3326229)) (node (node (lf 8191210140627843104918) (lf 123157516910646) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1026937276696404162) (lf 1062965523690389572) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15638257863) (lf 8781415882289246978086) (lf 15638257863) (lf 15638257863)) (lf 3539279)) (node (node (lf 57727649128457) (lf 1144024264971190300) (lf 57727649128457) (lf 57727649128457)) (node (lf 100948774286038799349235726) (lf 134149546344456) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 130857723298000) (lf 1071984262045827120) (lf 130857723298000) (lf 130857723298000)) (lf 774708755769425936))))) (node (node (node (node (node (lf 155655) (lf 1144021517400522768) (lf 155655) (lf 155655)) (node (lf 101716168335497) (lf 1008922871206674460) (lf 101716168335497) (lf 101716168335497)) (node (lf 131405532717199) (lf 7231763265011608305676) (lf 131405532717199) (lf 131405532717199)) (node (lf 8255332403) (lf 12617924658) (lf 8255332403) (lf 8255332403))) (node (node (lf 900812293645844612) (lf 774708756708950046) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 4362477585) (lf 7822347334334842257472) (lf 4362477585) (lf 4362477585)) (node (lf 1728711) (lf 855774098683625486) (lf 1728711) (lf 1728711)) (lf 1040507)) (node (node (lf 88520417992845) (lf 9150359758868735950864) (lf 88520417992845) (lf 88520417992845)) (node (lf 66524279136297) (lf 1310803) (lf 66524279136297) (lf 66524279136297)) (node (lf 2089183) (lf 12617777200) (lf 2089183) (lf 2089183)) (lf 3490077)) (node (node (lf 123705863954577) (lf 113262583201856) (lf 123705863954577) (lf 123705863954577)) (node (lf 1630279) (lf 14161674320) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 1044926379994775590) (lf 16577781927) (lf 16577781927)) (lf 3490133))) (node (node (node (lf 7158066364012550996100) (lf 12214362166) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128654404575394) (lf 7600923336363444011038) (lf 128654404575394) (lf 128654404575394)) (node (lf 6510223377) (lf 855774098549407756) (lf 6510223377) (lf 6510223377)) (node (lf 139104664576213) (lf 1044942878306795588) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1155085) (lf 1116999922857476160) (lf 1155085) (lf 1155085)) (node (lf 12416606357) (lf 116008006967310) (lf 12416606357) (lf 12416606357)) (node (lf 15101272277) (lf 1044913185855242254) (lf 15101272277) (lf 15101272277)) (lf 139104664527069)) (node (node (lf 1220629) (lf 12214255644) (lf 1220629) (lf 1220629)) (node (lf 1414197356559417370) (lf 950357389050527782) (lf 1414197356559417370) (lf 1414197356559417370)) (node (lf 942183) (lf 15973220462) (lf 942183) (lf 942183)) (lf 3522861)) (node (node (lf 1351717) (lf 139651802185806) (lf 1351717) (lf 1351717)) (node (lf 99135754527523827993837576) (lf 639585917098639368) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638241449) (lf 129753513033766) (lf 15638241449) (lf 15638241449)) (lf 3539297))) (node (node (node (lf 11074117765) (lf 15033172035) (lf 11074117765) (lf 11074117765)) (node (lf 103915460059301) (lf 9297978760649094119464) (lf 103915460059301) (lf 103915460059301)) (node (lf 1728707) (lf 9395634188) (lf 1728707) (lf 1728707)) (node (lf 8121147447) (lf 13960200272) (lf 8121147447) (lf 8121147447))) (node (node (lf 1171471) (lf 1144052856904466556) (lf 1171471) (lf 1171471)) (node (lf 846777896962130068) (lf 1062965519663857672) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 1810635) (lf 130851414065166) (lf 1810635) (lf 1810635)) (lf 1148555360443678942)) (node (node (lf 12282159239) (lf 123155906297886) (lf 12282159239) (lf 12282159239)) (node (lf 139650796011678) (lf 14161428530) (lf 139650796011678) (lf 139650796011678)) (node (lf 1876069) (lf 103365099257892) (lf 1876069) (lf 1876069)) (lf 3277113)) (node (node (lf 100616656707719) (lf 954849988058529820) (lf 100616656707719) (lf 100616656707719)) (node (lf 8560262138234951729288) (lf 91268592222216) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846250155) (lf 1062953977073467434) (lf 16846250155) (lf 16846250155)) (lf 3342709))) (node (node (node (lf 1122313) (lf 94568939094044) (lf 1122313) (lf 1122313)) (node (lf 3288653839) (lf 8265096202707324796972) (lf 3288653839) (lf 3288653839)) (node (lf 729159) (lf 107761535320076) (lf 729159) (lf 729159)) (lf 13872496543863466033208)) (node (node (lf 1187857) (lf 774698303697944592) (lf 1187857) (lf 1187857)) (node (lf 101717107859607) (lf 1098994317085540366) (lf 101717107859607) (lf 101717107859607)) (node (lf 761941) (lf 103365234393126) (lf 761941) (lf 761941)) (lf 3326217)) (node (node (lf 1302559) (lf 109962706092076) (lf 1302559) (lf 1302559)) (node (lf 106115624272032) (lf 134154580099188) (lf 106115624272032) (lf 106115624272032)) (node (lf 15906676933) (lf 1071960076413943844) (lf 15906676933) (lf 15906676933)) (lf 3408201)) (node (node (lf 31338833174537) (lf 864791188308672540) (lf 31338833174537) (lf 31338833174537)) (node (lf 7315529741) (lf 1044938476770623496) (lf 7315529741) (lf 7315529741)) (node (lf 16040943823) (lf 114361826410544) (lf 16040943823) (lf 16040943823)) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 1597468) (lf 1204357) (lf 1204357)) (node (lf 128105521160357) (lf 1117015860944044060) (lf 128105521160357) (lf 128105521160357)) (node (lf 8781650092566125297806) (lf 846758103201513484) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846315699) (lf 12752191544) (lf 16846315699) (lf 16846315699))) (node (node (lf 1006739467) (lf 1008900885470511148) (lf 1006739467) (lf 1006739467)) (node (lf 35737416572945) (lf 9298276011418640646208) (lf 35737416572945) (lf 35737416572945)) (node (lf 2023647) (lf 8781388847497343172622) (lf 2023647) (lf 2023647)) (lf 17114816755)) (node (node (lf 88520417976457) (lf 9150449830861283524624) (lf 88520417976457) (lf 88520417976457)) (node (lf 12416639145) (lf 122606552743972) (lf 12416639145) (lf 12416639145)) (node (lf 1585320401457348696) (lf 1310768) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3440927)) (node (node (lf 123156108132496) (lf 138551351017536) (lf 123156108132496) (lf 123156108132496)) (node (lf 15503794375) (lf 1071986467847127148) (lf 15503794375) (lf 15503794375)) (node (lf 66527500509225) (lf 8560118003799113007142) (lf 66527500509225) (lf 66527500509225)) (lf 3359067))) (node (node (node (lf 4630585349) (lf 12885450816) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 9371810767442782191646) (lf 1417261) (lf 1417261)) (node (lf 114912858284177) (lf 91268860657676) (lf 114912858284177) (lf 114912858284177)) (node (lf 139104933028053) (lf 1044949475376562256) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 3020038157) (lf 927851487487967304) (lf 3020038157) (lf 3020038157)) (node (lf 12013838485) (lf 950340894362599432) (lf 12013838485) (lf 12013838485)) (node (lf 16711950553) (lf 104466222268430) (lf 16711950553) (lf 16711950553)) (lf 1139548161054703804)) (node (node (lf 1243039678052057092) (lf 14227767324) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 139101174472877) (lf 950367284655325222) (lf 139101174472877) (lf 139101174472877)) (node (lf 1925349) (lf 846768000416923684) (lf 1925349) (lf 1925349)) (lf 3211569)) (node (node (lf 10773348923200854310916) (lf 139652204838996) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 128106595147973) (lf 81372987424776) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638012073) (lf 11408900138) (lf 15638012073) (lf 15638012073)) (lf 3309923))) (node (node (node (lf 13221798021) (lf 16643981379) (lf 13221798021) (lf 13221798021)) (node (lf 130303739125901) (lf 9371900844932887904296) (lf 130303739125901) (lf 130303739125901)) (node (lf 64327403610133) (lf 101164465455116) (lf 64327403610133) (lf 64327403610133)) (node (lf 16712130803) (lf 114362363281476) (lf 16712130803) (lf 16712130803))) (node (node (lf 5301854223) (lf 94567664025616) (lf 5301854223) (lf 5301854223)) (node (lf 1098981675118133396) (lf 950340894765252622) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1728715) (lf 9932505108) (lf 1728715) (lf 1728715)) (lf 9408965512754617893054)) (node (node (lf 253979) (lf 94569274638376) (lf 253979) (lf 253979)) (node (lf 21475369016) (lf 950373882933149752) (lf 21475369016) (lf 21475369016)) (node (lf 7047258149) (lf 1044925280483147812) (lf 7047258149) (lf 7047258149)) (lf 3522875)) (node (node (lf 1035927981128999074) (lf 1144001175226662940) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 647243) (lf 8560054936911655288840) (lf 647243) (lf 647243)) (node (lf 8389500973) (lf 8560226092389193351210) (lf 8389500973) (lf 8389500973)) (lf 3424633))) (node (node (node (lf 9740205152082650513412) (lf 107215269134364) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7449436199) (lf 8265006136212335362102) (lf 7449436199) (lf 7449436199)) (node (lf 974931) (lf 8781695091172493295628) (lf 974931) (lf 974931)) (lf 136905641238713)) (node (node (lf 26939175854089) (lf 927820693310242832) (lf 26939175854089) (lf 26939175854089)) (node (lf 135802505322675) (lf 950367283447365652) (lf 135802505322675) (lf 135802505322675)) (node (lf 761885) (lf 801734202898137130) (lf 761885) (lf 761885)) (lf 3375377)) (node (node (lf 1288081172555022350) (lf 136350985551916) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1614019) (lf 1827004) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 12752027684) (lf 15369543845) (lf 15369543845)) (lf 3391821)) (node (node (lf 26940786647049) (lf 954868679756480540) (lf 26940786647049) (lf 26940786647049)) (node (lf 12249124497688330010636) (lf 12751798280) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 1144045712696983758) (lf 1540144) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3506559)))) (node (node (node (node (lf 1204359) (lf 13087522846) (lf 1204359) (lf 1204359)) (node (lf 1044936279962468516) (lf 7600815249972386922526) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5436465225) (lf 87970325856268) (lf 5436465225) (lf 5436465225)) (node (lf 68727329415253) (lf 8707800052675719594040) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10403029131) (lf 954863187500105782) (lf 10403029131) (lf 10403029131)) (node (lf 7717969971) (lf 9372081006510169096264) (lf 7717969971) (lf 7717969971)) (node (lf 9076798002143725928598) (lf 91268994875406) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 14020088513050675347548)) (node (node (lf 720655664502898824) (lf 9371873810140984098832) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 136901614297257) (lf 116011228758052) (lf 136901614297257) (lf 136901614297257)) (node (lf 123709890896033) (lf 129754989854828) (lf 123709890896033) (lf 123709890896033)) (lf 3178789)) (node (node (lf 303139) (lf 123158724870216) (lf 303139) (lf 303139)) (node (lf 8486430125394151096454) (lf 16376291444) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196222757233557544) (lf 1044938478783889446) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3539291))) (node (node (node (lf 2483200005) (lf 13825761358) (lf 2483200005) (lf 2483200005)) (node (lf 24741897609229) (lf 9371846796239801221150) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101206729) (lf 8707628891700623392780) (lf 15101206729) (lf 15101206729)) (node (lf 16712114389) (lf 1099008064067895404) (lf 16712114389) (lf 16712114389))) (node (node (lf 95117487743115) (lf 1135017070347386952) (lf 95117487743115) (lf 95117487743115)) (node (lf 16443220153) (lf 116007603929096) (lf 16443220153) (lf 16443220153)) (node (lf 1007709) (lf 1071960074937548814) (lf 1007709) (lf 1007709)) (lf 1139544861982818492)) (node (node (lf 2080563219) (lf 17046683676) (lf 2080563219) (lf 2080563219)) (node (lf 140200686117047) (lf 1098994318696153126) (lf 140200686117047) (lf 140200686117047)) (node (lf 1925351) (lf 91270471270436) (lf 1925351) (lf 1925351)) (lf 3277107)) (node (node (lf 15369314469) (lf 138555109113976) (lf 15369314469) (lf 15369314469)) (node (lf 114912455598217) (lf 6272631650169745866760) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742763) (lf 104466222497834) (lf 7315742763) (lf 7315742763)) (lf 3309929))) (node (node (node (lf 9597689991) (lf 16912449603) (lf 9597689991) (lf 9597689991)) (node (lf 1062952877763674276) (lf 9372062974519473537064) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 134705007206549) (lf 1062952875548573708) (lf 134705007206549) (lf 134705007206549)) (node (lf 17114783987) (lf 130855037943876) (lf 17114783987) (lf 17114783987))) (node (node (lf 113810124972175) (lf 113259361976336) (lf 113810124972175) (lf 113810124972175)) (node (lf 11437233557518980268054) (lf 950360685974847502) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1663131) (lf 765702107344224292) (lf 1663131) (lf 1663131)) (lf 3285391)) (node (node (lf 15944730714125) (lf 113260972589096) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691421881) (lf 1098994319904112696) (lf 106115691421881) (lf 106115691421881)) (node (lf 7852564549) (lf 8560118002699601379364) (lf 7852564549) (lf 7852564549)) (lf 3440961)) (node (node (lf 1384489) (lf 1134999473395925020) (lf 1384489) (lf 1384489)) (node (lf 1053955576127045770) (lf 882780298319101960) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16980484325) (lf 103366441500720) (lf 16980484325) (lf 16980484325)) (lf 3219847))) (node (node (node (lf 110512261111943) (lf 116559171977244) (lf 110512261111943) (lf 110512261111943)) (node (lf 1360147563826987046) (lf 9371873831031705026614) (lf 1360147563826987046) (lf 1360147563826987046)) (node (lf 581655) (lf 747685508603494414) (lf 581655) (lf 581655)) (lf 1121531563521933496)) (node (node (lf 44531361882121) (lf 6346391609265000529936) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653869361651925158) (lf 14161182740) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980353237) (lf 882798996190953514) (lf 16980353237) (lf 16980353237)) (lf 3178773)) (node (node (lf 105014166282383) (lf 109963377180726) (lf 105014166282383) (lf 105014166282383)) (node (lf 5704851525) (lf 936856480203276356) (lf 5704851525) (lf 5704851525)) (node (lf 7047274535) (lf 765703199339659302) (lf 7047274535) (lf 7047274535)) (lf 3359055)) (node (node (lf 57727112224777) (lf 1144019866924613660) (lf 57727112224777) (lf 57727112224777)) (node (lf 1695823) (lf 127552476479496) (lf 1695823) (lf 1695823)) (node (lf 15906709713) (lf 13153894448) (lf 15906709713) (lf 15906709713)) (lf 89619861569552)))) (node (node (node (node (lf 1335435) (lf 11544059948) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 9371702681051725103134) (lf 1400875) (lf 1400875)) (node (lf 44535523123217) (lf 10738565132) (lf 44535523123217) (lf 44535523123217)) (node (lf 13724918087124272316500) (lf 127556101046376) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 13624270987) (lf 954868685058244672) (lf 13624270987) (lf 13624270987)) (node (lf 16308920467) (lf 9150593983432754987092) (lf 16308920467) (lf 16308920467)) (node (lf 8120901717) (lf 8781415869095107444750) (lf 8120901717) (lf 8120901717)) (lf 14020088513050675347548)) (node (node (lf 936836693155217544) (lf 9372080975723843518480) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 136902151184553) (lf 1062965521542905892) (lf 136902151184553) (lf 136902151184553)) (node (lf 1013431976714764448) (lf 13154648132) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3309861)) (node (node (lf 1351843) (lf 116562057658446) (lf 1351843) (lf 1351843)) (node (lf 57729259970569) (lf 7674476113383164837896) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835915977) (lf 107763280150566) (lf 136904835915977) (lf 136904835915977)) (lf 3440993))) (node (node (node (lf 10000343173) (lf 14227767363) (lf 10000343173) (lf 10000343173)) (node (lf 59926672416805) (lf 9371900839435329765406) (lf 59926672416805) (lf 59926672416805)) (node (lf 1008921229322158224) (lf 882782497342357516) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16443547861) (lf 936856487383924804) (lf 16443547861) (lf 16443547861))) (node (node (lf 774698310208405636) (lf 1135023667417153620) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12684927125) (lf 116011228528648) (lf 12684927125) (lf 12684927125)) (node (lf 1007643) (lf 8781532962685419290638) (lf 1007643) (lf 1007643)) (lf 1720444884563640414)) (node (node (lf 10671546515) (lf 105563719991326) (lf 10671546515) (lf 10671546515)) (node (lf 139650863194294) (lf 950367285460631602) (lf 139650863194294) (lf 139650863194294)) (node (lf 1925315) (lf 855777398694952996) (lf 1925315) (lf 1925315)) (lf 3408183)) (node (node (lf 3691323431) (lf 774706000279355420) (lf 3691323431) (lf 3691323431)) (node (lf 128107668906121) (lf 90169080578056) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726059) (lf 1062952877561839658) (lf 15906726059) (lf 15906726059)) (lf 3285391))) (node (node (node (lf 11208351879) (lf 17046683715) (lf 11208351879) (lf 11208351879)) (node (lf 1062952877763625100) (lf 8265042159511796252716) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 9003002018649834406036) (lf 936853185493598220) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577781943) (lf 8781713156148537688168) (lf 16577781943) (lf 16577781943))) (node (node (lf 927820697673220230) (lf 138548129792016) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 101717107957927) (lf 950367283044712462) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321749) (lf 1044925284241702948) (lf 6510321749) (lf 6510321749)) (lf 3178761)) (node (node (lf 1279072873654468628) (lf 138549740404776) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 869299194305118368) (lf 114361826435152) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16443580645) (lf 882808892064038948) (lf 16443580645) (lf 16443580645)) (lf 3547567)) (node (node (lf 57727112241189) (lf 927836086473162780) (lf 57727112241189) (lf 57727112241189)) (node (lf 5033730061) (lf 8560117987306438590472) (lf 5033730061) (lf 5033730061)) (node (lf 1957999) (lf 1071957873766367280) (lf 1957999) (lf 1957999)) (lf 3441021))) (node (node (node (lf 110512261177481) (lf 136352529055772) (lf 110512261177481) (lf 110512261177481)) (node (lf 4362477613) (lf 9371954895824997842998) (lf 4362477613) (lf 4362477613)) (node (lf 1827033) (lf 10738581518) (lf 1827033) (lf 1827033)) (lf 1121530463204868280)) (node (node (lf 82209907429028706310520840) (lf 8264898028930557345808) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 9076653868811560468630) (lf 12617777235) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1040479) (lf 1071950180540858410) (lf 1040479) (lf 1040479)) (lf 3375389)) (node (node (lf 8191210140627843104910) (lf 136351656640566) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 954873085387358340) (lf 1071972722945146948) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15638257831) (lf 828753594659766310) (lf 15638257831) (lf 15638257831)) (lf 3375445)) (node (node (lf 57728185999369) (lf 954876376337989660) (lf 57728185999369) (lf 57728185999369)) (node (lf 100949364644900102929465358) (lf 720654015100207116) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15973843152) (lf 15570108464) (lf 15973843152) (lf 15973843152)) (lf 878301992559493136))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 286748) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128105521160359) (lf 1117009263874179100) (lf 128105521160359) (lf 128105521160359)) (node (lf 131405532684431) (lf 7674485122781442850828) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846332147) (lf 12617973816) (lf 16846332147) (lf 16846332147))) (node (node (lf 900812294115631238) (lf 878307491057238046) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 35737416605737) (lf 9298086860234290741312) (lf 35737416605737) (lf 35737416605737)) (node (lf 2023635) (lf 7231862345302922264590) (lf 2023635) (lf 2023635)) (lf 17114833147)) (node (node (lf 114908697059469) (lf 9371720687753653223440) (lf 114908697059469) (lf 114908697059469)) (node (lf 66524816023593) (lf 1728672) (lf 66524816023593) (lf 66524816023593)) (node (lf 1826975) (lf 12751994928) (lf 1826975) (lf 1826975)) (lf 3522845)) (node (node (lf 123708011454623) (lf 116561118134336) (lf 123708011454623) (lf 123708011454623)) (node (lf 5302198343) (lf 1062977069569114216) (lf 5302198343) (lf 5302198343)) (node (lf 15503777959) (lf 1071947978161651750) (lf 15503777959) (lf 15503777959)) (lf 3539285))) (node (node (node (lf 872488965) (lf 13087719478) (lf 872488965) (lf 872488965)) (node (lf 1053936882281627786) (lf 7822284265248361283614) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 53331750363153) (lf 8707601870102859120652) (lf 53331750363153) (lf 53331750363153)) (node (lf 16980549875) (lf 1062957276816310340) (lf 16980549875) (lf 16980549875))) (node (node (lf 1946263563) (lf 1135012670153392192) (lf 1946263563) (lf 1946263563)) (node (lf 12685041829) (lf 1826899) (lf 12685041829) (lf 12685041829)) (node (lf 14564368585) (lf 1071934784022118414) (lf 14564368585) (lf 14564368585)) (lf 139104664527037)) (node (node (lf 46731190509587) (lf 12885426204) (lf 46731190509587) (lf 46731190509587)) (node (lf 1414197356559417370) (lf 950360687585460262) (lf 1414197356559417370) (lf 1414197356559417370)) (node (lf 942187) (lf 16375873652) (lf 942187) (lf 942187)) (lf 3359023)) (node (node (lf 10773096719422698307588) (lf 123159530176596) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 99135754527527676485877768) (lf 846754804398145544) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136904835899561) (lf 828755793683021866) (lf 136904835899561) (lf 136904835899561)) (lf 3162467))) (node (node (node (lf 13221601413) (lf 15033983072) (lf 13221601413) (lf 13221601413)) (node (lf 95119232770189) (lf 8265069178910537269288) (lf 95119232770189) (lf 95119232770189)) (node (lf 1990867) (lf 7231952416195958210572) (lf 1990867) (lf 1990867)) (node (lf 8523800691) (lf 1071984267414585448) (lf 8523800691) (lf 8523800691))) (node (node (lf 2080514063) (lf 9663905808) (lf 2080514063) (lf 2080514063)) (node (lf 1098981675520901284) (lf 1071972718918615048) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 2056413) (lf 765699907515662356) (lf 2056413) (lf 2056413)) (lf 1148555360443547838)) (node (node (lf 819742003734659206) (lf 136350046027806) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1581121) (lf 116011094704184) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 104464610885668) (lf 7315726437) (lf 7315726437)) (lf 3359035)) (node (node (lf 127005875314855) (lf 1008893184392282140) (lf 127005875314855) (lf 127005875314855)) (node (lf 8560262142083443769480) (lf 846770197561163784) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15772246187) (lf 12752076842) (lf 15772246187) (lf 15772246187)) (lf 3252619))) (node (node (node (lf 40134926016521) (lf 107213926793244) (lf 40134926016521) (lf 40134926016521)) (node (lf 7449485351) (lf 9150593961442522431532) (lf 7449485351) (lf 7449485351)) (node (lf 974937) (lf 8781587004781436207116) (lf 974937) (lf 974937)) (lf 113643491687329514818043960)) (node (node (lf 9346855575561) (lf 819734300642738192) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802102669479) (lf 14161133582) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389369941) (lf 1071947981517602854) (lf 8389369941) (lf 8389369941)) (lf 3195149)) (node (node (lf 10551960965571011592206) (lf 113261241024556) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115490054304) (lf 1540179) (lf 106115490054304) (lf 106115490054304)) (node (lf 15906676901) (lf 12617809956) (lf 15906676901) (lf 15906676901)) (lf 3424585)) (node (node (lf 57728185999399) (lf 900819985864507420) (lf 57728185999399) (lf 57728185999399)) (node (lf 7315431437) (lf 12617580552) (lf 7315431437) (lf 7315431437)) (node (lf 17114718439) (lf 127555966140464) (lf 17114718439) (lf 17114718439)) (lf 3408255)))) (node (node (node (node (lf 1335429) (lf 10603487262) (lf 1335429) (lf 1335429)) (node (lf 128104447385737) (lf 1144037459110920220) (lf 128104447385737) (lf 128104447385737)) (node (lf 8781650092566125265038) (lf 81373255860236) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9224480056519836713138) (lf 7674728341350577111096) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2885787659) (lf 1116987273641484332) (lf 2885787659) (lf 2885787659)) (node (lf 11215908654132547092496) (lf 9372081002112122585152) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 2023623) (lf 846767998940528654) (lf 2023623) (lf 2023623)) (lf 17114816747)) (node (node (lf 114908697043081) (lf 7600959357463881646096) (lf 114908697043081) (lf 114908697043081)) (node (lf 16711622839) (lf 950357388916310052) (lf 16711622839) (lf 16711622839)) (node (lf 1585320401457348688) (lf 1044936279357980728) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3473695)) (node (node (lf 123158188531870) (lf 139650862661696) (lf 123158188531870) (lf 123158188531870)) (node (lf 13490512007) (lf 1099008065611399276) (lf 13490512007) (lf 13490512007)) (node (lf 13282196222757368004648) (lf 101166210285606) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3391835))) (node (node (node (lf 1409392645) (lf 13087801408) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131685) (lf 7600959365160463040542) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101206735) (lf 765688905688498188) (lf 15101206735) (lf 15101206735)) (node (lf 16980582645) (lf 13960183888) (lf 16980582645) (lf 16980582645))) (node (node (lf 1946263557) (lf 954873083104755784) (lf 1946263557) (lf 1946263557)) (node (lf 16443138213) (lf 950349690455752712) (lf 16443138213) (lf 16443138213)) (node (lf 16711885001) (lf 882808890587643918) (lf 16711885001) (lf 16711885001)) (lf 1139548161054572732)) (node (node (lf 14295408773) (lf 15033171996) (lf 14295408773) (lf 14295408773)) (node (lf 16980091053) (lf 950373881725190182) (lf 16980091053) (lf 16980091053)) (node (lf 1990885) (lf 7674593222366639472676) (lf 1990885) (lf 1990885)) (lf 3244337)) (node (node (lf 11611218085) (lf 136354475212896) (lf 11611218085) (lf 11611218085)) (node (lf 110514274869385) (lf 765699906710355976) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835670185) (lf 8781451913285289263146) (lf 136904835670185) (lf 136904835670185)) (lf 3178857))) (node (node (node (lf 1105927) (lf 16644595832) (lf 1105927) (lf 1105927)) (node (lf 103915460010125) (lf 9150593959243499175976) (lf 103915460010125) (lf 103915460010125)) (node (lf 64327135043605) (lf 104466222252044) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114800375) (lf 8781695121958818873412) (lf 17114800375) (lf 17114800375))) (node (node (lf 87420906365067) (lf 100065222246416) (lf 87420906365067) (lf 87420906365067)) (node (lf 1098981675520786580) (lf 950349690858405902) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 2056403) (lf 101165002326036) (lf 2056403) (lf 2056403)) (lf 3162371)) (node (node (lf 10671579283) (lf 100066832859176) (lf 10671579283) (lf 10671579283)) (node (lf 21475369008) (lf 1044951124375568440) (lf 21475369008) (lf 21475369008)) (node (lf 7852630117) (lf 1071946878650023972) (lf 7852630117) (lf 7852630117)) (lf 3350935)) (node (node (lf 1035920284480454790) (lf 819747494782369820) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7181295691) (lf 93467615510536) (lf 7181295691) (lf 7181295691)) (node (lf 13429788191944845590572) (lf 114360618450986) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3449251))) (node (node (node (lf 9740205152083120300038) (lf 109962102112284) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 7449436175) (lf 9371810780636921724982) (lf 7449436175) (lf 7449436175)) (node (lf 679959) (lf 127552744914956) (lf 679959) (lf 679959)) (lf 136905641107641)) (node (node (lf 44531361898505) (lf 1116971880478375952) (lf 44531361898505) (lf 44531361898505)) (node (lf 105015642742935) (lf 1044951121959649300) (lf 105015642742935) (lf 105015642742935)) (node (lf 8389369885) (lf 828755800662409258) (lf 8389369885) (lf 8389369885)) (lf 3408145)) (node (node (lf 105014166282395) (lf 138550008840236) (lf 105014166282395) (lf 105014166282395)) (node (lf 1630403) (lf 130856045232238) (lf 1630403) (lf 1630403)) (node (lf 9003074085041038983332) (lf 8781695104366632828964) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3457357)) (node (node (lf 57727649128485) (lf 1008911876090232860) (lf 57727649128485) (lf 57727649128485)) (node (lf 12249124504285802479628) (lf 7674728314962298044424) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 16040960233) (lf 1556528) (lf 16040960233) (lf 16040960233)) (lf 3539327)))) (node (node (node (node (lf 1335431) (lf 11275624488) (lf 1335431) (lf 1335431)) (node (lf 1044928033423917192) (lf 8264898036627138740254) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6510223439) (lf 103364831576076) (lf 6510223439) (lf 6510223439)) (node (lf 68727597867109) (lf 8781695115361749106744) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 11476770955) (lf 900825489529700416) (lf 11476770955) (lf 11476770955)) (node (lf 11289920813158002606098) (lf 8265096221399022469198) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1777753) (lf 846770197963816974) (lf 1777753) (lf 1777753)) (lf 1711436586065756268)) (node (node (lf 936828446616682632) (lf 9150593946049359642640) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12953526441) (lf 950367284521107492) (lf 12953526441) (lf 12953526441)) (node (lf 123709622460577) (lf 1540256) (lf 123709622460577) (lf 123709622460577)) (lf 3195173)) (node (node (lf 319523) (lf 136352864600136) (lf 319523) (lf 319523)) (node (lf 1646665) (lf 5239505895649074839560) (lf 1646665) (lf 1646665)) (node (lf 16712016103) (lf 1071960076548161574) (lf 16712016103) (lf 16712016103)) (lf 3318163))) (node (node (node (lf 4630683653) (lf 13826023502) (lf 4630683653) (lf 4630683653)) (node (lf 59926403964965) (lf 9150512888952648220702) (lf 59926403964965) (lf 59926403964965)) (node (lf 123709085524113) (lf 93467883945996) (lf 123709085524113) (lf 123709085524113)) (node (lf 139104664461525) (lf 15839232108) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 95117487743109) (lf 1144024269602144328) (lf 95117487743109) (lf 95117487743109)) (node (lf 12416491669) (lf 122604673695752) (lf 12416491669) (lf 12416491669)) (node (lf 761883) (lf 12617629710) (lf 761883) (lf 761883)) (lf 2089087)) (node (node (lf 2080563207) (lf 92369580261406) (lf 2080563207) (lf 2080563207)) (node (lf 140200686117023) (lf 14161330214) (lf 140200686117023) (lf 140200686117023)) (node (lf 1990887) (lf 765702099828031524) (lf 1990887) (lf 1990887)) (lf 3309875)) (node (node (lf 11611185285) (lf 139654620758136) (lf 11611185285) (lf 11611185285)) (node (lf 119310502109321) (lf 738665108900970504) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040960235) (lf 882808892466692138) (lf 16040960235) (lf 16040960235)) (lf 3342697))) (node (node (node (lf 10134560903) (lf 16913031292) (lf 10134560903) (lf 10134560903)) (node (lf 1062944631225090188) (lf 9372080988917983051816) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 134704470204565) (lf 1098981672567603212) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880247) (lf 134153572876356) (lf 16577880247) (lf 16577880247))) (node (node (lf 113810124955787) (lf 116557896908816) (lf 113810124955787) (lf 113810124955787)) (node (lf 11437512781245968695334) (lf 116011094360078) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 2056347) (lf 90170691289124) (lf 2056347) (lf 2056347)) (lf 3293443)) (node (node (lf 51129237020685) (lf 116559507521576) (lf 51129237020685) (lf 51129237020685)) (node (lf 106115691421857) (lf 14161526972) (lf 106115691421857) (lf 106115691421857)) (node (lf 7852564517) (lf 8707691955289546227748) (lf 7852564517) (lf 7852564517)) (lf 3473729)) (node (node (lf 26940786663461) (lf 1144006672784883740) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436432453) (lf 936823494652854280) (lf 5436432453) (lf 5436432453)) (node (lf 15906676909) (lf 936849882931986480) (lf 15906676909) (lf 15906676909)) (lf 3375485))) (node (node (node (lf 92918464454789) (lf 116561319460892) (lf 92918464454789) (lf 92918464454789)) (node (lf 1360147563826987022) (lf 8265096208204882935862) (lf 1360147563826987022) (lf 1360147563826987022)) (node (lf 974871) (lf 765699907113009166) (lf 974871) (lf 974871)) (lf 1121531563521802424)) (node (node (lf 44533509398541) (lf 7084261372214724771856) (lf 44533509398541) (lf 44533509398541)) (node (lf 9076653869361651925142) (lf 90170691575844) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138553499295956) (lf 936842191719497770) (lf 138553499295956) (lf 138553499295956)) (lf 3277077)) (node (node (lf 105014032031887) (lf 113261912113206) (lf 105014032031887) (lf 105014032031887)) (node (lf 55531042054213) (lf 950373883738456132) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040927463) (lf 846770199574429734) (lf 16040927463) (lf 16040927463)) (lf 3408207)) (node (node (lf 31339370061833) (lf 927851479636181020) (lf 31339370061833) (lf 31339370061833)) (node (lf 61028331806735) (lf 129751499767816) (lf 61028331806735) (lf 61028331806735)) (node (lf 130857723298000) (lf 1044949469739221040) (lf 130857723298000) (lf 130857723298000)) (lf 107212047613968)))) (node (node (node (node (lf 1597579) (lf 13087637548) (lf 1597579) (lf 1597579)) (node (lf 368683) (lf 9150359766565317345310) (lf 368683) (lf 368683)) (node (lf 53331750412305) (lf 6272631652368769122316) (lf 53331750412305) (lf 53331750412305)) (node (lf 13724936101522781798484) (lf 129755124301932) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 11476885643) (lf 954870336271843392) (lf 11476885643) (lf 11476885643)) (node (lf 1089971177395601554) (lf 9298167936022699835476) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6510288969) (lf 103363622862862) (lf 6510288969) (lf 6510288969)) (lf 1711436585663037532)) (node (node (lf 1543675923) (lf 10603446300) (lf 1543675923) (lf 1543675923)) (node (lf 1116998273120780456) (lf 1071972720797663268) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1013431976714698912) (lf 13959954512) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3326245)) (node (node (lf 1368227) (lf 123159127523406) (lf 1368227) (lf 1368227)) (node (lf 57729796874249) (lf 76974940848136) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835915945) (lf 114360350015526) (lf 136904835915945) (lf 136904835915945)) (lf 3473761))) (node (node (node (lf 11074084997) (lf 14228676692) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416781) (lf 9298275992726942973982) (lf 59926672416781) (lf 59926672416781)) (node (lf 696403) (lf 936825693676109836) (lf 696403) (lf 696403)) (node (lf 9298276040563618513108) (lf 1044942878441013316) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 94567664820362) (lf 1117015865977405536) (lf 94567664820362) (lf 94567664820362)) (node (lf 16443220133) (lf 950367282642059272) (lf 16443220133) (lf 16443220133)) (node (lf 104576584825608356753915930) (lf 114358739402766) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 14093884496544902529118)) (node (node (lf 12282159251) (lf 109961766567966) (lf 12282159251) (lf 12282159251)) (node (lf 1144019871287656606) (lf 950373882530496562) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1990851) (lf 8707628904894762926116) (lf 1990851) (lf 1990851)) (lf 3424567)) (node (node (lf 30239321546759) (lf 864777994168942620) (lf 30239321546759) (lf 30239321546759)) (node (lf 8560262142083443769540) (lf 747672308155727880) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846282987) (lf 1071960076816597034) (lf 16846282987) (lf 16846282987)) (lf 3482023))) (node (node (node (lf 13355835527) (lf 17047249022) (lf 13355835527) (lf 13355835527)) (node (lf 3288686631) (lf 9150485875051465343020) (lf 3288686631) (lf 3288686631)) (node (lf 9002984002601856041108) (lf 1062953975060201484) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2039929) (lf 129757942218856) (lf 2039929) (lf 2039929))) (node (node (lf 927828394321764490) (lf 139647641436176) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 105015777091751) (lf 1044951121556996110) (lf 105015777091751) (lf 105015777091751)) (node (lf 794717) (lf 11007164452) (lf 794717) (lf 794717)) (lf 3211529)) (node (node (lf 1279072873654468620) (lf 139649252048936) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 106115624304824) (lf 127557510332520) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638241477) (lf 936852087592583204) (lf 15638241477) (lf 15638241477)) (lf 3260741)) (node (node (lf 31339370061863) (lf 954857684640038940) (lf 31339370061863) (lf 31339370061863)) (node (lf 7315480589) (lf 101164197019656) (lf 7315480589) (lf 7315480589)) (node (lf 7449927759) (lf 12348489776) (lf 7449927759) (lf 7449927759)) (lf 3506557))) (node (node (node (lf 756683911430455428) (lf 138551552344092) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3288702993) (lf 7600959383852160712768) (lf 3288702993) (lf 3288702993)) (node (lf 1777863) (lf 6125057700878335901710) (lf 1777863) (lf 1777863)) (lf 2056315)) (node (node (lf 10035389090457605750796) (lf 6715389541134645952528) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1515577) (lf 14966833312) (lf 1515577) (lf 1515577)) (node (lf 778271) (lf 1098971778305130538) (lf 778271) (lf 778271)) (lf 3391773)) (node (node (lf 8191210140627843072142) (lf 138550679928886) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1026930679425286276) (lf 1098994320709419076) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577847527) (lf 103365233475622) (lf 16577847527) (lf 16577847527)) (lf 3391829)) (node (node (lf 101716168335525) (lf 1008919572671741980) (lf 101716168335525) (lf 101716168335525)) (node (lf 100949364644900102929432590) (lf 6051171644292049518604) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15973810384) (lf 15838576688) (lf 15973810384) (lf 15973810384)) (lf 878307490117713936))))))
set_option maxRecDepth 524288 in
private def p30942 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3cb27eac7e51fa71f8c35c46b389ea1aca7e8c4f909c21a047cb4fcf8dfa057a17ac7db0f950bce179849305e93f3638287a30fbd39de73b81689f97196c7d0c5051f413f2618583609f8f190c7964fc582d23bde77b83509f87100c06f4fc19dea0d3a7dfc28506a53ef62808f949f77164c3e54fb98c863c52784c4f909421384784473d86421cf47dbc7db0e913ed621f837508a11cee3f2873a9f673cd43e447898fca1e2423c4fb18caa19642a14faf9df23d9a7d6cf3b06a13eae25e8f309f53140421a84ab0a313e9e3ae875a9f4b1fac3bcc7bf0ef13e8e73384bb02bd3e8634386c69f3f18ec27a86ae9f3b02ac60e4f7b89fe3dea7cdc4a109c614327ccc4f90c8a1a147cbc6b91e6e14327cac43b0a3d3e4e1818f9189f212842718f3d0a193e3e219840e9f1b1a0479847ab8b423c342a147458e8a14a43de87aa9e1b174434586aa9dd70524340815d1dd63c327c5ceeb0fc53dee3408f7b1cd13e2624f84270a15117627a845c9f0f1a147c24f558ea21d643f287a30e121e847aa81689dab110c76a4f8589fa3e12389c75d0e253e163cc87a10fca1e8c3a387e30eb20c8c35d8f8384c60d3a7c0c4d70d5d3dfe3e7873e9efb194432685429ef739d47984f799df205a27bbc6811e573cac7984ef59dea1f8a7bac2851a193dce2f584089ee3141419b817b09ae1b1a7a3cf470e113dbe347868d0a853db6223868d0c1d3dae06a840a9ed3110c22e4f6782723c7a7b2c7590e2205aa7b1c0a50229116622184589ec31e8c3d0408982960572043c087001202227afc4f30d5d3d76142834e9e0f16847834f5b8e121f947acc751069d3d5e27f80c702d93d56234850c9e971d743d2462b8c4618cc2a146218c9e1414310862b0d0e3d2a7a9c4ff02d13c662708f189ea31e6c7a7c7db0fb23d3634186989e971b147a4c5e30bce150a7a1c4fd1e853d1e3f287989e1b13f47864f458a0e0ccc0a1817a9e8714343cc87e51e1b1c243f18f0c9e5313f47944f0f89de3c3a7a0c151019e05e279fce6b1e7b0d3479dc7a10f461d6279cc4af0b5219ea3bfcf110efd3cde3cc8f358fca1f8a799c7991cd53cc627e864b0d713cbe2d485fe9e5b1ae4795c7e30fca1d441a64f2989c23bc478a87d908ce1f6c3cd850c9e4f192c78a4f0b8a023c2a792c38b078d3c8e74386989e431f6c3ec4f1f89fe05340b44f1d8efe3c6e3ed87649e331a0c78bc6991d0e39aa3c0c7cf0f013c5627e86811de21ae4789c7d91e231f6c3f34f0f89fa1a0477887d90fb61c2c3f38f0d82d211dc35c4f0b895a3bfa784c6990a1a3a1e74387d89e0f193c28285970a861a3c2f186c49e0b188431585428e231e8c3884f038ca619da780c7db0dfd3bfe279851c9dfb124c33b47d18f421e8c3e84efb9cda3be61a68ef78e123bd63f287509de7141432786c69de31a0434c4eef829239b40ae8eed8e123bae3f286fc9d6714047594ee98c9e3b9e31a8ee5895219da0d5c03903553b8e04b8eb49dc3161c2c284949dbf196c36346db833e161c36d4edd812e02e276dc7330e2908a62de8097049a08a2396c72d0e2d1a9e35385630bb5030e04f84d8817f02fc00580c29db316f41124e9d88fe120474e4ed782ea0cea76ac4f108b93b4e25785af0cf13b4604d82269d9f002406c47618f2e1d821bcc369089e0de2766c1a30a6a14ec0e98015053d3b2e0d180130036074c29b829e9d9316cc2e747c5811a03a405946db80c6074222bc04b08ad19f636d87c48ceb19d4240867c8f671f1c3d946e78faa1b9a367c6cf000d3b1e02e82270a6a074a368c6d1000d3b162e284d88f87129c22e47338fa61cca1e4c3c90f851ab635684c70d690e0e1b683828f83018c24a475f8ebe1ef43e046d582421d7c36a86f702593b0e02e81ce8e5b1f5439647bb83960734009853504551c8636d87ba880f1f4c390405f86de017c2038581072916ee2dc85bb09b13b060a282fa9d7f002400581cf0a6a089a75ec5bd044d1cd636a87348e831ccc3e987409d770db4026856d06fd1be61b6804d0ada0e0236cc12d07931b6437c40058336079c16983c9000a0a5a375c7970dd53ae60ce804d0ada06ea38cc7c70e3100d62a9803503593ade2e380a104513ad62e182269d6713c4252851a9d631f943844eaf8aca1aaa070c4790e1a1f3c3c540df81be004c0704ead860e0c0c4a74e199cc2198470c4eab81421362754c6090aba18fa753c5e90a853a9604d85bd04553a8e2c185b70bd93a86321866906a23a7e3e687cf0ea93a7628085170d8a134c20447698f7e1da274dc5010886129424a4bbb83c6075c5dd4e998a0212b428e4e818a063a0274bce6f03023a560a880249d270e341c781d2879315d40e143c3879211fc1e1445786da115c2b483829d1f031c7474e918b8216fc26c4e8f819625022cac79b0b271f6c3bf45238b2a148c2c94e8d82a2028a745c4e302b6142c744c6ff1d0f1f6c3cd4e85879a0faa360c505092a1b0426c4e83895614042148e7f098a1462238c47708e21ae2740c38b081d39fe1c585010852102a73ecbbf17a2079c5ec4e7b8b8608aa73cc4ff029a1a140b58e778d7239d638887a30fd939ce0a583209ce3027c1144e6f827a053c0c04e6d89fe05247344e6b89f2126426e850c9cd304e40b44e6789be10941f54e65832a06aa731c0430175) (ReplayFast.packedGroup 6 0x12fa23cc78b08f1001e3698006a0cf190c0e1c685029a39da0cbc1970385142e27c850a8d7b13f435e506583123ef2768c1a11da13b0e0cf8ec29dc706847714ea583423a92749c19f1d2539ee0d08e7a86f70db41bd438186da0e02307c4470c1d39c60d08e70837706740dd41d1833e07420e9c19f03a5088e0d082228a3f140428f451d8a02147228dc5010a3514662808518839f067c0e741cd833e07320e5c19f03951186221846088b7110c22d445f8886117a1eac37107a90df61b6837c86ff0db41bf440b8a06102a290c5010a410e561b7839484570684115422583420892113c1a1044d1036281840c8813140c204440f8a06103a208c50308211b3628286cc8d8b141436246c98a0a1b2214fc1a3053d05fe283817e82f3141c0bc417b8a0e05ea0bec50702f91b1e28286c68d97141436550638d0e3bca7e5c3351f953db632a8f6c845306841144eb783423ada737c5071cdd1eae33b86751fd219343d55061895e16a433c505f8d1e1a342f38f070c5619d20c0c50703014176257905b8b5219ca7d9cfb30cc941660898086a0af18dc3128f48a0ab1a1c76f50538ba23ec2828c5790b611ad62ea86390d69413e281838b09293f3e7db870a9e83141c7a047098e121f947e7504d8a0212bc21a85208fb31e6c3ed87d90dff13bc7a6450d89de13e4286879b0fb61bfc825c4ef011141260a48f7aa08b1f7c3b8c7a30ee1410e3c287dea083184433a4f1b870e3a141d18f1b0ed940fe33b867b0c463c1a81cc0cf01a60092807c7e50e123fea800c4f90a193e1630c8f089e970c1432286649e131a0c78447a18fb61f6434c475b89323e123abc68b0d12150a23ec963129a1e843ab847d0902125c25484ad095e25ac81f86870d8a17ac3ad82ff103e25944b489670c5e0a0420d86750b4217cc1ba837b1be11d6e3d08757092e258c256894d095e25ac271903f0d0e120423e86c50bd61d6a3b3c7cf0ecd1d6e27c896512ce3f7420d875b1e96142a534d0010ce9296631786768eaf1e843ab864f14b218bc3394a598f421d5c343864f0a0a1b142d085ef0c5e19dc35686ab0542130c307881f103a3d223abc7a112c625343ab903d12d629a452c4ff98baa40e23abc7a112c625345348a5912d641142798963129a1e8453485070a32411c20988cd051a3fdc1a487570f7e1bc4080c0ab020129a6180903112c129664b886851f0a119c79647a192c625343d08a59095629a27b2d00d069129664a689630f42410c343848108fa1b142f58a59201e25ac0a58ff912ce24e414084fb1ec93fe64a6900f0d0e3b7c823831f1ff11c1e3ae87068f43258c4a687a1207a29a64b58fdf12d91e864a689630f4229a452c904512d529663438fdf14b2297a534d04114d2411627990128f4325344b1900f208a1a1c76f831f0f423fe44b5904789e63e527fcc94d05023fe446647a194b21e8452f5045929a258c821d00f12da3f1c4b84a6994d22972820c96d094240fe7c28970a07317442a147a189f23e6c3d087a30eb240e281ec4f31f513d960668f64a07718e47a45029860e3f1e27e86851f8d29a65338a690b1a128c1838fd49fa719a43e48eff8fca13f47e94e698a023bfa52cc4f9093e052c814864114b20c1c7cd858d206529660a590290cb613e452c903d143e39a438487e50f32409c81d503d89c613e481c87590f461e847c4903b203a2412814c50509f21b142f5903b0f321e843f287a30e121d6481c8edf1fca287c8148a62a077127c27184f91f36142c20d8a62a0733f9452c903786023f7281ac4a11f0b052c27184f90d0a3e1428650338fa219a23f1c7e50fc63c42818c6530c5e0c3c33b4f118d0a3cc23a4d0191e221d22817c4e30d0a40b60a58f439e8640ae23484671ced3f5627e86850c8619a47ea87c89f2b14040c28f94a05303340b550278a0a17ac36286c90cb60cea812c4a10d0a3d0a7b5c507071610b47b55023860a191433450218f361f6c37f815e9dbf141c19c8edea03f175431c86aaa03b141c2f580d50d8a123c7c7501b8eea1d8a80cc6850d7313f435c4453887e114a80bc0ab02bd405625084e31f2f190c34284fd1f2d404e280851d0a32404621d818aa01f0c1c4b64fc589fe3f120b4c4ff06a21d443aa87e50f9e1c243e6816908ee19a2806cf010ea51cfe38687cf0e7e3f8a7b2cf650691402e1c383a68ddb1dd4376445d89521172804c19d058d0d4e3ac8352a00f193c33b4fff858e3ffc16450058e6e1b5e00387970dad3ad60d08eb4a007156c2a150018bde1ab247fc0ab11fd3ffe02481ba9ffb02940ad4ffb89fe39a27b9c38b1ee51bbe78086ee8f0b1e8c3c246f38eba1bca3bac7e50ee93fe64a6808717a23fde03389649feb00ec05c4ebd83423af27f9c6731eda3c1a7f8c73b0ea13fbe25e84b502b91176221845c9fdb107c27184f9079a03fc37686f10fca1efc3ba879f07f611942854feb88d2119c16c4fdf860e3f7a07fc0ab083203fa7efc2811fbd3bf62418efc9fd319442cb86729fcf125433985a907293f7e27c8fde8f87110c27a863b0f851176316845c9cfb36140fe8e7c9fcb0c1c7ee4fe3837a0b627f0c42b1d013f7e7d68f9a9fbb0a041a847298f7e1ca27bcc4ff1ef10bd617a87d89fb713fc14280c71eca0d3a7eccf210ea539de27e8e769faf3eec3324f2d89fa)) (q (ReplayFast.packedGroup 6 0x25ac27486ad0b9639ac3cd876d07ba060c46680bf084a02ac1f983ef06ea12ec1e6896518d21f521eec4e9226a25ac7d089611f9625c435685d50ba239ac3cd85931e021e6427c843f127205248c283dd08a546164b5881f103a13a4092830b05920a6c3e9854312da460e2cb86749f430cac7d0503b8e0a1d2a7d0cfa112e213a481d862f22971f344b6503b89d21ab42e58e6b0f321e6c7588f010eda39b449c8183119a02fc21280ab07e60fbc1ba84bb079a25940ad8c6992ce113c2158c689f430cac40e881f0d0e3e8432a90530d5a40ec3648337127217f4209914aa19b3d1c8a84fa18d0e3e8436283370bd624e44b38139082e0f3406690cca30318bc8765163924613a421f916309fa25ac4b786811cd61e643cd8f011e42052c3c5815f22ff0f7c34d517d8c3219928bdc6431cd61e648bccf352031459625785a9077d458e89a892312c625ac4b7897122c6207c40e84e9087e193c0a58683063240fc79c847f12ca417c19b893922f20cd48b2517989f21c2c75886d30f320f2c28584130836453c4b3505f8c9e1b1c82f86caa2ef0c6433a51758afa074a8b9c00b010145c632180c71cf145be4b6916d895a40c28b5c4ad1e070c4c78143dd8d0a056c1ee878aa2d3026c01247ad81361eb28b3c55b0d5945967b38960a2c73e144b65161a1960ffa8afc4c50a31457604b8226a2b73eac3cc515980820e0a8abc37109b14556188835ea27f44fc80051538b7a176a8a8c4dd0a15453e2f58408a29b3d1c735514b89ba440c7b345a78b4e19d28a4c64b1fa1451e7588f66a28b207c40e864f1ece258419a83130d8e1b2c803867b0d1e1a348a1c5770aba150a8a0ce6b227f0534807d00f0f3144f60a6816a9e8705343428f42a277158c89cc5b70a8516be2d7867aa26f07b46ef513592d212644b54ccd9bea113c66651338aca0dfa893d12707fd44c60a48f52a25f0e5424a41c38272070a896c0c9214d424e228909307e544ae2728e85212611427ddc4511f76198a894c78b0ed5449e3bd871302d5449637e8eb10eea43de87b8166a247031c0b551218ad20dea88fc321223b1d343f0511b8fba1bfa88ccf612001445e1c58408a22b05240ae51139ec2143a829c5d520a544461e6878aa21f011c1be510d819205aa885c387204d442602e81d2a0471634811510781960fea882c64f0cf540fe327903ea2073d1c28551018d0e43fe32786c4a1fb169c2a150fb8ada0e0a87cc2c51d520b3a3cfc7790f3d43de23a83faa1eb129477550f380b20852878c4ab086a1482877c33902f543b62d58674a1d7011c1bf50bba1761faa874c3f921cf3e9435f50e59db2086a871c09301794386249817aa1bf10ac85550dd8b560c6c33a50db861a344286cc1430cb60ce417b50d7838e19742c450d58ede1c0a869c0550101434631a831b0ced433e3088676a19b1b142ee816d07fa432e3bc870ea1931a0435f50c789e61462862c4bb07d5430e32b829b0c1d430625c86be9f573ac479a8fab1ff542fe2a190bd87a2179420447978f2e1ec285dc77907f942e634086430d7d42de01e8080a16b14dc31f50b387523c7678e84509d6b026c75a50b19f621b12857c685215b190c35c4e918bc21af2202ce91080a0f52855c38b081542a63218fd0a14f0e1c1fd50a58b1e1e443d850a380820df2850c07d0b5a047408d83c3008e427e04980c09d7f051475f509d8e2205b284dc4ad0a31426623f8518a12f1a0434a45958b2a1142351c6a309b14256271900102921e647588166a1271dbc3c1509187fe3e9435d508f8f36142a846c78d0fd9422e09e8024a113190c843c6810d7142162b4837ea10713cc28f5081895a1482396ce650e5a0a3a83fc3cd07f541f625d83faa0f7160c0e9507988c23aec16747938dae1e4a76dcedb052d41de32d86c6a0eb12ac28c50738abe0dfa838c10900ee1f6a760c1c51d8141be27884a50a3141b62f5906b8d0e1b12834d0570d89409e1e683f8a04b0ab410182f89f3711647b4812f06fd3e661f484b90d353e3e025837e9f1318d433a4f738abe0dea7aac1b503660e0a78bcea70bfd3bae278851c9db300f4020845a9d93049422f4ec78c22172c34a4ebf827e0092753c5b71d4d3a5e80e90269d17138478b4bbb89de3baa3f2c4f91ea91f6e2838e968fab13e474547d3829a40923e7c64b1fc51f362508f988f8f10ac7b947bf8a063e3a3dec4f91f1106ae2ac81aa8f7713bc77847b989f23e6a3dbc1a10f751eb60d08ec68f53151c76447a783423b623d1c1e117751d760d08ebe806b065401a416b89fe05aa288c4f90a210a5e0cd8296835306540d441ad832a06b21fdc4fb07f5114621f84508a1f13e4287416789fe059a0b6c4ff02d91aee27e86ba8d7f13f435f440189f610021ffc4fb07fd0fe627d83f887fb13ec1fe41a7832a069a392c75d0e491d363ae874c8f1b1e8c3c647058f461c12370c7c70dc11e463ea87908da31f5436847178faa1c5a3cbc7d50f711dbe3df876e8de31efc37844798f9e11e23cac7cf0f991b4e3ed86d28edb1f6c3b647238fb61c8a3c5c7e50f151d1e3f287468e4f1f94393474f8e9e1eda371c7970dc51bde3de86f68a531f4c29446cf8fa61b3a294c7a70a511e4e3d685288f231ea429444bf8f2a12fa3c7c791097d1e363c984be8f171e3425f46d38f1e) (ReplayFast.packedGroup 6 0x2a3e5478ac303da2c6a547c1ef151d2cee1dd8082961b1c640d64ab7961a2adc0fa8b3a9447289c1ba8a22a4f70ba416f82ca9db715f402c81d09563180c0908edb03592a3e0fd8ab0950f2a3c2f08a86a4f3160c0e6527780ba072a931c57d24c549d602c81cea4e701640e5527180b249be2be81cea4db03a4147526b822617fa934c0e700a201a2933ce750d7d285606580c71429296618c8a588387192c0e14a81893e2a0292dd25b16d949962708f428e331c64059515b89c6127c8ad5263839e00642a152618dd602ca92fc7991d624976066816aa4b70ca457fc5050a02141c1a0818f15fd49661a082f6a05b13bc341902ca4af17b42fc5255814a087412b52538b06073a0cbc053032d475e07280de835315342b991d7035149462b98590a49f039405d524d8a0a141c1a0524b8cf619dc2cb862aa2a312648a852498b063b0a923c031034d0b5e04d805d01c50b5616b847705a949160158e64a48715cc2a691d7248300c4732523f876a3aea91ec68309de05247fd870b1e023edc790815f064608e434e523b8bc21aea91cc38708360fea8fcc03b020647e291bc4a909ea18b422c52358bd20e4420452338772157c0208380a127126c8495231893e106c285522f88ca11d42858f471ea548b60a18333030605fa1fcd22b0d7e119c239850b0f3e0fe2915c7eb0fda1de47b083f908ca142a79ec4e31e7a4002914cc391a8a09046f451c1a3820892913c0410abe0ee41bf52258812038c08b5223848e011406052218456094a90fc00f003a02e2884c5650ad21ab25d9d10903de078c0fd8bb2a21344240fa81dd177d487690e8deca21344245db521d9ace08ec62c4ecf9d9e02ea6ddcdbb1ac208bc6f3521b9abe08d46295219859e048c14f4d3ba43234ec6188237184534ee11c8d3aa43331546b182351b79485e005801b0261485600480150261484e0ee81e31a89484600f80110181483e0a984d8a41b159c0dd51bf862e0d7a4ecc5c3237d23fe47f89d8a19b0cac7104eaf8932433269dc2411a7518de27a86371d5e1162847cf01211d482e6a88c29047e35ca904cd2304723402903c21f1a0139c675b85c31ce213623e8c7d10cd1466e2e18224a21307a4694416189da02c40b041638b0644220acc159096e058a8c4c6b72312466a902c4a12001480e10f8dc2a4030ff48ffc4b30a1547f602391f8a3f703b463e51f9812602ea7d1c79b0eda3c042718fa2a3ef025c05d51f58c02100c2fc51f381da302a8f8c04908c147be024804d08b5451609c864509421f8c8a290008fc71f8c3cc515ba2b64002834c6b120d21aba8a3d1470f9147b621c85ad078d47ae00480ba9cdf39bc0a081810fb613541c9840a828312440a0840b07a600928f4c4a7078d33f6130826919f9339e1328ce6a3cf010c023845aa07317841c383cd21d105ee0bd9038a3cb1d5c35850698d0e414c83451e384d6327a81cd0391d2b05ec0bf817d02823a528f0cfb10d9501de03b80730049477e04980dca3bb10ac2f585fea3b737e40798c6aa3b301f408d51d78b2247563a7871ea3a716b42ff51d1813639ea8e7c11b022a10e4887514da29a3fea8d1c07d234547367e7832082f7053c09e817aa397164403586e30f69428621c90a0a39300ec05d51c7879a0ff28e2c27f1bd9470e12a91c184ba46fe04b822aa37b1764358501789da405a845c141211546ee78889aca1c3127425189929ee3438428e848109063dc28dcc4ab086e0f1a870c4c9098e0cdc87091b7866e1b1a7ebc6191fad46d621b807d09560f1a8d9c4ab086e14828d8c3751a393f5e7eb8450a2c303348b08166a12713941ba9092a35f1e343ef51ad843e371a8d5c68f0d9946a6111919e8e331c6437451a78b9a1a6a8d2c2531d4a09728d1c5ad08720f0a8d0c5d904b9467e8cf91a3234236a28d1c22f047630c28d0c2351871467e6a28d3b0462308a8cbc4a1232d46762ec8254a337192c4be5199896a400279bcf370a15465e24e89a6a32b15ec2bc8494a327126424d8994a3231db41f751678aba459a8c7c5d901791f563ea850aa31b141c282834488a70dd42294fb38d023ecc35c518b8cca1f463e8850aa313190c322898094fb190c3228a7c974303245d051878016089a8c2c3752255458e217851ea28b12dc25a8e76a26b0e7468e4bfd829613bc0af4ba197fa2e840798c78a22b138c88a43dd87ba25a2893c087173d3fde8ac83be98d31b1c364865520a63d24384c6390d5911e60a5815e87bb248c4b183dd0312061c49c847912de13cc81e8965119a0cac35a80bf06f602ac1ba8c6488f3052446684e908f22584384897118d225b47d0c6190c861a0437f8f130d7131a6256916b0626194c3088f390cf625942c585ab06ea108c24d894d1fee42ca384c65b066a1b1c36584c70bba17ac7d4896712ca031c1c3841d224d11e6274870912da1864322849d027213fc21f8c690e161c342c9879508f211441c2837306ea25942558435077e162c2d68667060a2532634c1391ead1c2609c814909fe13a421f84ad01561c244b886811cda192c385870d0e221b4c3f683cb079a1afc4b385dd085e10241c2838b08f2126c4b2470982921c248a243dd9246258c8b1832b226a25ac7d0896118d20f728bdc3130ca63ce2634cfcb12e218bc8bd896c8fab3bfc3cc43dda26a))) (q (q (ReplayFast.packedGroup 6 0x3f6434c53b184d20d429d7c4ef02b94eb62709000a31712848c553a18f321e9475887471f4e4e829d5c4eb22fe1e2a9d4c2851a093e662758f98a74f3f340af536986e64da29d2c4390c014e8e6868bb103da337a892c0c9079a44940af4fdb82923f6a9d0c14d273f1a0c9cec16b27370d3c9ccc26106454e5e21d85209d430a047505395860625fa9a6d34d271d4e4e1ba938ea6e30f349b85391818e0a1477b538f893a1394228538d8b5a086a9c5cc4517b6039c65453898aca0dea9c3c687270b0cec363538389d63d3231cc6390c4e150a9c0c4a309ca0dd4228866107414dfe217906e9f7712747dd4ef7829a3bdc0b5537d895610a428c537b8b8e0f529bcc4191d094d860a68f4d0fae3ac420283cb26c205aa0b3c0c9079a13ac27f814d0d0605ac0b3870b08de1b4a9bbcebb04b94dd6870899b259e26b29b9c61926390fc682283f0a6e310641fd535fa6be0fc2896c423079a44b276ac4a51da94dbe255838b08520f029b6c27d06a14dae1868ec0a6d3049487e4ff788520e2c2558ff71f894d9e2b2855b077d1b9e37386de9d3b17ac21791631d3a14620b3c4ff02cd4d967a486c4a5db196c3624167879a032420c92ed02ce11ac9b1c6d30e154d860628e7ea6bf0dcc9aec611255d4d6e32283030cc94d6618181391ef14d5e1e68f1ca60b13ac98253558c321a62683c2851a0d4d4e3ba8400a6a31a1c8de534f80fa0f1a9a6c7790f051e3e3bc878ea04f0f343ba878b08d6409a9a5c5eb2625447e88f8f4ca693074c1c8858308212ece29f853d06e22eca1edc4ff029a1a0c1ed534780aa03629a2c95700ce235a9a1c31706cd4d061da83b31ea943ee02690faa67f0df41bd8ebb0082157c10d533da2120dea99dc07d04310c9e0cc819b064d486690c82c6a673024c06c4075a1e601d410d5337839607340308ee0a10b129476a908521f94cd61da8ed906fd3afe75f84948967028411543f3833a068412943ed87da12cc1f946958c761a52999c48109060be2998c1af04b941ce1d99072a65f16f411551fb976247ec686532d8902120c17b46078c0e1a42995c05500fd4ca63a38320a63b1a0498e5327935a0dd44cd5077866a41da992c52d0a7618fa991c2e9053d4bee10a92fb04354c8617682eb09294c7e32d86caa63b4ac4844531b8ac61594230522b879a105c2f0922b0d794c6620b8510a62f0a0c65453158b960962989c43308194c462b1863ea16317ac858530f86b2345a8eec2550d1647020e2c1c5004942c60d591dd09a60f442d190b0a61b09ec6f650f3a1e6086a985c5ed0bfd4c261c68588a60f0cd41af53058d06469a981c5d30a854c0694b81af21e743cc040511da23a0c8a97fc33506c14bf62e680ad07dd41e60b380c508210f6e790859309d6127430c845107b63c722cac42106ea16542854695a0f23da21edc3db0d2941e62539078a5f701640e952f9884a144297bc19d05894bd610f8322a5e712f40b552f1829a3f6a7eccfd9069d4bbe004800b01b13f1625584291e493a867e284691d414bb61e680c902ce4bae86583fa9f8b190c1a88fc50ea212f477f52e99d623cd40b584bd21594b9e33182f50d294b962cd85a51edd4b8e322864314dd4b8618681af04254b7e1b7844509294b7605a80b700493d567aa821a93ff105421089fea5b737f42fa8dfea5b314b429a85b09ca30dd42c68e509c372fb472481f51ad9384e0d1819f05f1332e6f18deb089e332a667ce1b199e113c7094f1d887e1394369487790ea21dc0124071894613ac1ba861900df3c741d0400180de000403852d78d7a471e7d291c6a5ab0b3c1628609053d42ae21690aaa5a7190c27286191e294b4625584290a353f5e27583751fad4b3e275861906ea3d348218450a3b310e48ec52cd8862146c23f8483081613540bc445389ca114a931c19f24c506a60f781a8a54f0c749535297862e4a5a965c329237d4b268cb89a8a1a312a48684f0f82923c3a963c32b2569488e04b9222a58b026c11150ef895a401a3e3c14321dd06ae28287c6832b06540d550fd894a43f27b8c1871ee14b0e279909a9d373a6c837843500bd4b061488325043a09641538256a57f0c0c77d52bd86421d2c7db87110fce4ab295dcf5b02d54ae632c86551ede3d2436444059d6213fc3418f1f029a11bc3c5409d89b2027420252b7859e0b14304863ea4730f3491c52b58c5e1ab2959c0e302314ac63f38f210d294abe25284f108b14a76194836697671a4426c47a397664a743d18d3103da2f0a90dd21b1b714ab60a692ab8d724aa623b8f52a54f16ac10c52a5865a0d9a6d8cddb1b6208f46d34ddb845e08dc6ed52a388264594456c417084222b2950c43306e20dbc8a7529f8bb20cbc356529d97662f646a681db1b0945961b6836f22c94a6e26e902122a13abe7578f52a533050c17d5297835e086a068c0d107a6102a87ec4f108b5167e2cf90fc8d3f15dc2df85428d2f1a5c25a869ea52b143c7a3816aa5271e6479a923a951f4a045475291808e4a3e2b28382a513002400580e2956f088c112800b25112a3e5478ab6a51b09f44a64aff868e2bfa945c00f01814836022920ca51314b40dd5287812e088a942c561250701140dd52818afa0732586c031161949fe2be82df039949f62b0820f1db700fc0dd4b1b84123b6a561c6e30e39) (ReplayFast.packedGroup 6 0x110c2538f5302d604cc066904f13094e6e0398926a57b3da423084a71d754ae695c86c6a26b3edc19150b199be075c6744fef9e5a3fbc1a6442d86820bdc1488685257901ce4288fbd00e644d421689b31fa7190c0a490af0d0a39e43f387ef1f6e3e9c9cd442d885a44d403993b702921ee43cc8eb11ea604d409b847521621e743b3879b0b263c04271902f0112216442e815f005e023400386f71fa604b29dbc073226a10b49ef8fc7136501ce4288fbd00e54ba6181897a9a4f0dd44d3407380e621449748d0c80e701cc89a87b90f323ac4736879b1e02138c0a488511a2e0cbc0af816981622582039c65b226a1ee43cd8f010f323ac427188510d0e14140a48169085a128c32f8e970d8a179c7a9816b0266031479e93b70be6348433080730c76349a9c0c303124944d689a8850a39f11fc20551359a1a345c197827d12450e062b68380a04b0864812821280e72c1c1cb84b1092a0e5402f8073239e44d45d84fd388424e02750d1190eb127fe3218fd282d321447de89ff02d23a844ac902f12bd3a860b4842d0b1a0c1c9ea8ea113654f567ef89ffa7ba05a4490892f126a3be47ee416990a23ef44ff814902d20c1c4ac84e30f721e643cd8eb11e0205ac0af80c5014a046421993d482d327fc216816910a14f7e2518f3c82d3052434384a30cbe344418f865b0d8e1b1416f85e719d23cf44ac84a3072e197c2c68d2102d216c40eb856119bd3abe20d8eae93ff27fc428842d072e197c9ee86871d2e2c1c34385051a220c7c32d86c70d8a0b8416f85e7092a33a402f839518fa004c73d826b1a0127fe428865f085a0e5c258863b09ea12044ff53dd860e24824ffc6871d2e1aac36285f113fe347a9edc2811bbd4f665d88cdf03b633a277cc4a10ea21d6479a8f611df14f5e0d1819f05f93fbe3a98f011fdd4f4e7a38e6c885b10b44288fbd89e63ef29c7c63b1da942ae3088ed49d030c340b1442da1564e3c0a688511d020c1c4ac92e900fa4aec06280cd133e10b408d52e984fa25ac8ecc32f1a2d3a060a68fc7069a26cc3a88eb102d60314066899f085a17ac74050b19d624ba40b58149126942ae9c781651f22128442893d30f323ac40a6816b215642c418380c50d0e3a5c8ec93d5819a2552858cf3d10120334858892aa15703141b890ab019a20da9e9c4a127a3137c80053cfa2120e0a9e6c2df0d8d1ace31d86b28d2b13d434a538fa71e265473587991d621374428814d1e8605ac4cd86871d2e03344c8538f932a264c428863b12521ee43cd8f0102924e8494f896490a321449c7898c8f431a0c27387a0a7570e1c20a83a2a71f4eac9e68851130e186442893cf271e0dd48d98982a79f186488d8926a79b43d49d5511b8f02446a819c645060a40ca7f1c1391fc5158e2b2856308b14eae9e688512756262239fc1390e7e3fea9e6c851124d4b9e340864325cd4f2e26393849f9b13bc7e6534f891e12042d6934e9f9b17349d08fcd0d354eae25093ad160a1e6c780814909fe1a0c9d58bfca78b1fa43ca86629eab01f42d68f55234518a631490c2a783105c4c253af86160d9a9cecfcf064545f624e917c9faf128c7eb42f5893a139c30c935b05ea3d32811c4a320454e561a79199a01a057a86dc13912fd21469ce88509df34664856485190a2047c9ca8ef9273d214686d830710a2047c4ae93af1a194ede9db815ea75f0bfc14288dd08763acc87889ab13324e4699f91b0a1b7047c86d89b8a697098c19150db823e0d1c86d8ef7018a4e4406688dd13464d2c2698e96a1b7047c86d828112b94e8627680b102bd214608f885113614e7e0a68ffb12fd3e461a08d1890ab0a441904851a73e1ee43d28fa70f3a1d9c3cd85931e021e6475884e31f22047c42a8851060e25740a48f1f011205ac1a7815f08ea04d409b80c5014a00bc074808d11ba1b3c08c81150dea104c03e812d270226629cfc11f12654e7635b8d19068e05941a05329829a4af2967c1bd19d14736148932894cb4bd453246d982421b6208fd2cf2742047c30c81492739047e0a4811f09424eb43cc87a51d621d1c7d3939e823f4b3c08f4af78f1a1d2a08fd3c5275e13bc0a4815f005e1a0c08f812d0dee1c6c37a8841108a13fc05880a712d64f041a6830712b206bc3678137034e3c7c57b870b1e4245fc369411f823e04848e653c18ea21d4c75893c0a74324bc25093a127594f262a681aca7571e643cd8f2127554f1e17f8f2ca78b3c043a986fd0e8e3ac40a4939e8db31b6439b52cfa59e42243f78fa70fce3edc3408643029a4e6c73c510d829a44329e1c28b069d4f067908f0109fe0524277815f1ea61a6c23783df0da54efe49181af12414dd606f8c7ca5e34bc446b53618152057a967d2cf21ea13ac4d6861926ea4e0c9b087d7134a0f3420253bd80ba03629a6c375269a442a8f3d1e701754b3e96790f121ea24a449683750c3234748908d26a73b1a0c37f87d70fc23ac43a38fa727393d6e7ad8f52a59f43d427790f1277a4b3c9dcce9d0bd610bc26284c70812123c36252cfa1c24ee40b388d7259e234a9ded0f108764e5c68f851f0902131c36285eb27720f3420a840513261f5c9ddc61927054ee6870899d259e26429dbc0a50231442e20a910aa39b473478f53b589424eb29d7c149275d4ece2738f4c9f5f0c0c7d74fd98d06)) (q (ReplayFast.packedGroup 6 0x518e195863b09ea4e3c95786ad025e1594a30cfa906fd517e31790dca8bb0c0c795545b802e007406e5457a8ae335aa2cc2391a6d515e6758235182951560a486811e5a11dc7bc5453a80a466c36254518c864f14857544fa66e3662a26ce3b0cc238ca859c42306ea42ca384c5d50e11512e2f29116a80f17cca15474186121d0456150bb8aa6090492050538bc2032c85d86be8d6b1a1c27994070d621ad4313905326c95126189865305ed1cfe182873ea84710bc2fe5161870e45822bcc4ad063213cc19592c70c5e508c2bc47498e9250fa743c747287d144624f8421260a3a1c28854478d0a4ca2a22c1871e15510e196835ea883052c97a543f8d064bd2a1ec6831ce54ad62ec92b4a15312848544ea19d420d3a88cc467223150ee3f386b8a87318443dd54379dbe135c0c987c688d71c2c38784018da61de42358400a86b062c78554338dfe04941488611059550c6758874727334e6489e542f865e4d42a16c3030699018e03181cea8573c1c34690fea23f1a0c88f50c1a1821e627cbc4a11f2d15e635786750cee15e43ab54299c6e359c11b8dc2a01f403c9558798a84f02c462c542589e23b6484254238c66156c33a5421882e1444a0fd4010f31507632786caa83715f47615345a68a264aa0cc3b306f51d7e22783790ebe1872917c22d0445339e36d81d100c2125263cc3b9245d31d663a8d0b19ce31ea63acc7504d209c46714c7598f2099c63a54178026002c04154158026002c03f43bd877a021aa09c12102592b0e3018296805b00b4561806a832f0b4c0cb541182861b34975c4d7030148be2af85b0886f10dc83a50cd866e4332827c7751d6205248275039886240e27adc0cd02d648bc975461f829a3d6a127c24f25090f26090844f0c0604b41e4861e8257048409541db83b607b46c4540f97ce0e747155295803e004405e528d8292453284ac6450e7d2b0e56181948fa312843e84a8f951e4cda684c4a1212933660a492948d53342466c452585024a320cbc4070e66065c29282968d471aa4351508f89d602ac8478bfca81b014401380e700d5343e04d822a9847343c611540b830a43c29f0c7990f4a1d1c7d38321069a0a449f04eff8d0205247ad834f08ee3bfa860c7751e6a4302855c4ef1e023c8482590ab1e99502637e87d720961bfc855c12521553f261998fc88fb31f6473552298bd644026b1c1ef2481355602c8201010933766a18d5503c634aa66cccd719b207e466e4d0f9a1e48a411d8c549a1f090411e8c389847358c61192289a1334240f781eb1a1d342668481f31a0544be770912ea80f1a1c7af54058b8a089295ac32f2569500e26f84250a1d500627d84df22214ffe7e090ae87fb0f3420c80cb07fa03fe37680fea7fb13d434386aa8d9b196c36650c187fe0ff423990c09f071aec7c18322a073035481c8185098a132420593fb892205e2873c55b0b6111d60b6816b08ea11dc25d84bd21ce10029fcc2df03fe072a9fbc31d06cd4fd67e08f8ca7e710ec840539b8b7a3b429a7cf671e8e4ed283cc4e3200105160a282f6a0c704cc2489078a0570cec831500f829a1a14815851088cb1c3c807877908ca0ffa966c4e10a1d40e60c292cc9d9b12649cd45c788724d3a229c49b08a512ce2e384b29d970ba47658ecd04553f9e7f48fe68283105481c413d827a0502859c49b21653c6e20a8f1a9ea313847a893aca5e711c43cc52ab829a3cd47588685255511c675892f308e14ef604d93bca5e7031c9794fab9f564fca3cfc0cd0f3d4aa62d5867a9dff3bfc3a84f579d623cd435d86bd097a4aa2238cf351d6211c47ab4c23847e308a9f9c7990a1d328e340869a980f301c0798ca286a30c041a8509da4761fb4066909ca227444c3f653f18032007c1b780d908154fbe2d08674a7db1dd475880c920fb05b40b5847520f94fae18c835ea7d33ac48ff53e7861a3d529efc5a327bd4f96186821aa7c701f410d53e185fe0bda9efc5990a85455e2229156a7bb09f41a753d589c23bc297bc1a325ed4f0634184e1275a4ede743869aa7371374228539185160a344a6526d819a2352915c5dd0bfd48062d683bea3ff05348914277843e09da8a7c70f1d621de43cc91ff07f509de0b582770e521c3a3cfc6c50bba403c0b584b70976142c3cf83fca26b107c26f850b0f323ac43ba904ea1ef196c19a86caa09f0f3406490f6a01f1c3c75887790f3248027f1c5ad1d712146219914e905b0444300439187221efa414d00f0a151cae1978258874744d43f3415b89be48aa057cf6d1e9101ce32283051fc501a64288fbd00d201cc9cd8989205e263a034c0732736262425084ed200201a44c388510f323ac47b3897302b6254418680af2722260a0adc07309424e6c27690010f3a1d9c0a4815b130610842c68375245e0e820adc07310a202be21c8f632782347a034d39b00e62624428806902b5029e0b1821880d3075425084ed20021e743b3879b1e021e647588829105a0524072904f130610847a9816b245e04dc09a815f2742029c05789630d9e1b74395806907460f9c93685d91bfd3d8e3438e9682b701cc4a8885109ea4e6c4c484a109da40043ce87670f2a1e6c78087991d6205248278983084216347a9816b245e11dc06283a1074e198c1b980651ec61844230812502b5413e7b389730cb6) (q (ReplayFast.packedGroup 6 0x405aa31c30312d94ff67858187124611f418d8923230211f2216c42d12c123fe4b788ff28c606249fe546391fe518c072818aa91702ac8495463885a258449c8963124639b47588751295e50b44b6477b89e61dec80948ff92de3ef44b7842d1cd212042799163017e307447f9463291641ac06f919b2985522e48380ab13c5518e0e189389d3b0cfc68c477b89024e1a216d46312de10b44b886871dbe4bb42ee8923029213cc74e903d12ce2594066877aa8c725bc21689710d0e3b7c49c53fd8316518c9fe516f83b23762609c627291510b64b7916f085a190c46690190fda1fbc3888fa723fe24e46098f5d12c5304e60994c8885b13cc8239065087614644918481090611f4186893902921adc216516fa2de25baa64c32b1f91531e25694c58ca616ac18a867aa987340463e82611a1953060c390f4a97f1e947d38f5c9aa7354ca0154bd8156500c74481589e673d5c79954bba00211a478f52a9895a4aa21f7c76b07dd52e68788964a96f3f0435d51afa35e1a6aa5ac42f0a4142368469018983302fc60c54b3830a4fcaa58c64b028152be466896f08764b0aa4ecdd70ce94ff60c5834707b9330e2568fa9086a16a479c84f10cea123c661531f86724c7a9b3c619269948260cf819d04291dee885877b0e2605ac49c515982ea037a661c3bf198615a48ac50bf891e193485f512f8f8244ba037c49b06ea10541c3806ea2af0dd462d4dd7a0de3b549578d8b809641ca6c1c149222a3bb47a94d539d12405a6a5c6510b2e19ea697cd2f1bae362c0eb8d529a5f360c6a581df1a5d360e0ec81eb1b0542ce300913b0bfd42560c183649ce71d1c739506989ea12a431687aaa0230d1c1ee83649053138c0a488288b93178c2e44f3b8c764ff274ac3dd023933fe00c8023028e4b7a67ccd8d03de35f267bcd7f193e09ac6d44cf58a0a49e499b84cf21fd1cf616f927885ab1cf416a4cef829a425232cc1cd24f21964835449382fe05f424984d7236d33b60e69277039614e40048e9499c3007c011815322ad331e215911698ef14dc2d84c1b80ce13948594c13830e24e25d7c4ed1cc129769b386008ebf43d4808906e8df70d2479d91508dbb13d434390688dab10d48374551850a032c1c380fe8a470a1406580fe87fb3a742f583c9898e43fa1c0c415082e29721bcc2850bc20ff2127c40b0bd901b62af90ea8053087c67894af19aa00a467a8551049e0e5c0364037806e0de2036c381057a00dc6634029849e0e5ca578cd5045a3ae40ea806d19de00a45d7927d040233e467085470aea164467887af057e0a9c203873319fe33b43018004805301b467794af19aa00a467f82bf19e101b6a578cd5056233c2014d4af19aa01341168eb903aa093c1cb85cb00da3384101920919f2306c3308cf10a460af43da8cc70dc600a4a58406da95e33541168eb903aa093c1cb80530792331c014806d0dba065c67682a719e1065e0908196879352bc66a82bd19e10e0615e82bf198e33fc1bc82bf19fe113c36a424f8ebe2ebca578cd50b9608b49048ceb183633c41c0824f1d7233e467a839d03f6254a1c0d4af19aa33c415e81d5295e33542e592091836011467882bf19fe153c3af8baf198e00a41e48cf50702112c15382b119da33bc0908603025a1bd437d81970cfa338430e820318251b5636a82a719d90f2601494af19aa33c415f8cff0a9e173415383c919d91d7ea578cd50b9608b401f927d19f2151c9048ceb183633c43af820119c2099463b810321c51d7e11682bf19fe482460d927d19f23ae467a82a7057a0ac46768cc719de180c01b86610ebe0e6467b810f2939015e02b807ea96301b4000805101ca438c63b54af846e3402a54d4a9182d52b60209132a95702b405888c6a953345411c8cf09827198467c4c11a952304c1178c10a95308ec1188cd4a94f5284a52cc1d1a1a08c468054a38a76176aa50c22d017d527e1cb8080a93b08b490480bf1837305460d82331825526e1468350a933052489154979d72117a74fc49d0c320d3474f935aa92b0d34810d0ab0ea539de271814b01524084287446f88de11b473b5493895610a48af9116a55b1f9c3858685255941f63bb870b20f94f860a593e0a90f017406e4453a90e114a8f8c04d23e1524619691bca117422c24a4f59a5563d621f6c0ad0b9a0fb21ffc387083a0ffa848c5e12121523e34286baa5fb0f3497e50c1a18245427f9c64f1fe55236327942b0ce53ece25086190c863ecaa45c6892185469e27791a6a913063c03454878efa1dd4885548589e2129431a92af1b923e6a9afc18921e91a5e38187070ede1f8434d869709724d7aa41c18306cd0d760c1835ca9030a44a3fc1af059551f6254863528f70c64803547980760204a3bc013017551d60c38e68a8e713b40559378a8e3052c3c5546f89ea1362a36c6fd1e023cd43cd86b908ce4002a35c14902be1bf47588f3528d344c423b9086a30b128c30c9184a7671a1480c87e71f6e51027d6c7b9060e3eb2892c4c309293f3e341843f0c321e343ef93b29cc3052405584192249170605591ff1dda2ff21eac5c107a939567e7943e9b93157c3394cc3895e0f1a65ec1a3033e0bca07fc3cd01fe0fea5d4ccc3197a0e745d44bf997f239841ce8e54979737241ce8bcaa8cf38e46e1826d1b3151963408fc12159) (ReplayFast.packedGroup 6 0x165230fc023003243dc3658337028d015e064864f0a0a12bc96f827901ca015a2d7c4af063a16ba02bc4af06da00441b78f390b520c7402b83c48193059c4178319106e09e463d841f0c3e03940088019019243b433a807f0b5210f440d88330b2b019c5f940c998f6184431a80c909be20fc419816f89321652064c8370c3e09e40b3885f18f6039420f8967019214f429c85a924ad032618c83cd083e1a1429e85310bb60ca492d836706be032464c8635102a11140b784f7176532662e584df01ca004400c90ed0cea01fc2fa8bf32806476c3cd80a52321259e18c836d002214f400f8531246e4b1c317832b256a463c876867512ce089c0dd85f524360f7263dc61f108d09e613c885f101a31ec41b87f328fa32d4189833529c2007c00c80e327d60ca4808853d003e08ac40a80cd043e326265ac14b106e187c63d87f3108e20fc18c8c9d104e193c2828cff102a12bc09c8eaf1065329e29c801903a5327619b909499270e1c20d914e98f7059c417427982ce09e441747298f324c6213cc6b70c3e20dc29e85390bc217b43f9884718f6141c64980c504f2050ca6d917d095e20fc419841b218109e62f0853f004614e400c829f104e074c3258e910fd61ca413c821f103e32741948d96993b06f412f881b1ba60c741698ddc84f314f400f822b04f236bc0de82d310360c5c6d94c938a7a007c115853f004614e400c922d053e209c0e98c93193a36bc6bd82d3063236ca64ec26b04c2361a649cc9d1926097c6534c7b8a7214f42f6801f106e006440a80e3019a32e465a83570a7a007c1158c7b19fa342a54dca9b1a8e34f41188c24a0fb444c78840c989be0f3420f84fb029a032483e913508c61b4a881d1032261403e0fb81e51b1123160a6814b10c1187e41b861f02ce20bc1e694eb095a13ec41f880d102a052c7b8947529b6231442f88271e3a192ca1d461f82ce20dc30f882f1e1613cc1b6923702ca14040c48ce10f3f19fc1e6814d09f620fc3f98f1d0e16443230fc82f29d6070c41f87f310ae20342738e60838706249f941678f3e12b40b381c310ae40c441341c38f3e403c40a82d1095a140467f864f0386217a0b3c79f095a14048078815029a20dc0b3882719fe193c7bd885e82cf059c3f9814d29c604cc008801929ea531c21d88331036021420a861f1ef207dc5f9479f8f3e211a8c0c64f2795403e3cf900f106d231634286831189403e42394b329ea53ac40687f3106620fc0a5901706ea1c0c3b794729d9302ac9ca479f9d9220dc40a879f09c2403c91894f70a1d403e0a6925e8f3f3b2440a883706da215c9519237201e20fc42f84990c9e1a1c3cf4ec9906e0db4764940110ae48dc343880d107e3b7c24c8f3d104e0bfc180918110355006327850709c250044138143067245f441f94f90f321d1c18782f7052250f4406540189c21a0c29f802305a20a7ca00880d02963cf49d682ff06021e643cd87a510361d1c7808f211f4e0c8c5fe80890d320d3c11881250c2251fc40f54f9a4624544a7bc83308264592a00c80d08c61a0c0a59293882e50043cc92cc9d930db494984e110be20340a58f290c2253dc4138f1122921f9c24b84991e0220fc7648088a9ef536c24b8f8727594a4e42b883706da48dc42f883f0d0a4a8c9499150a9eb10d48b254f389e612b4809446fa55a11bc36954f188724592a77c4ad0ced53b61b680110046007c00c8877246e21faa75c36d0c6a4abaa71c65329c545f6254865325bd1f2e8be86190f421f2aa74c4f329cf1a1c67054e586524cc2a71c501095a4b7aa70c18329bf0ccc1b254dd830633b2a6dc65329b3141c0a192dea9af031c60554d5899e132c24a4dab9a1a078c6744a9b953608ec11a8daa953730ec1178c32948329045d78a9aa9a7044405f53038bae4c0a377c6ef020153462a4839d006d533e2568672a98705d49a352cf879a1e2c8f5c6fd202d0fbe27d83cd0f160fba731ce6304a5408e15c8672a037024c8f591dea0130e1c1ba83cd2756406c1fd4fff8e8e50f27d9d3ad08ce421a763c6751d8e17e2676c32b12cd01e603c81ba992b40247ff496786320d9a09ec94d027a0b4440e818319da4b3a09ec183129a0cdc09e89711e221f9c7908fb7060a25b417f81bd05a2532c4b7833712e21a1417f894d1246052c37f83230c2219d49408d8904c207dc0f58c95178a34d406985a912cb00fc042413d866e25c44a681bd03060b44283864b1e221fa43f68f7f1ec23fac16c8133027a25b41aa86db24ee49e40bc89230992134426a8e99266e10444b584af12ce138c285841b12c904f60c1894d1e221fa43ca833705a2141c81194b912ca25ac09e8fb312d2110c253933706ab06f46c78d9b06aa36628bac1eb1b11452e1099175043504f640e881f229625c4a61896701aa10cc08d8119007604f47a080c0a99b03543df54c392de0b441958367062e25342f081bd1a4a49e4674514b91fe25ac491897109c6452c4b7847d29860c6c68854c385fe4602a57c5ab0c013dae0bc84d51ed523fe4b788ff208e10b29fec7eb0ef2442a216c42d11fe25bc49194c327fa52bca66946312c5533617f94caa95f530ca5c93fd295e3dc4a3a849712da25c434289ff0b1a253418b94cb86560d9aa57c8cd295e258aa61d3fd030e258ca3188cd295f052c1a687531e02))))) (q (q (q (ReplayFast.packedGroup 6 0x358e19d92ed0681311e1f08c469aab3f0c28c4d4d804e03d40354123824604c2608cc1128ad351e1bd91211b9134c627084a11e6e42e23d4c6192725100e04981070806521a3cbc5470ae61ea43cb85909a5710948474d29804e49a241bc4eb106d342e2778ca299fb026ca61459582ca1652037c4e500dd172634785c889270cdc2494cf9894a509266ec65b28a5336611d8d6282df137c0b74ccf8c9e533a2aac10723f90f461e8944a877b08441de40378aaa00da666c03f1aa93316103927e997313cc8b14bb386e22eca65ac25124190286050937a981f4a8402b4bdd80ae3f9a5e8c30d20492f0e27d902680eb002403a4bc1a6824cfa5d9d3f100ad2e8603e91ec970313cc8de4b758d7e2c167d283fe8f833bb480b4061a31a074c03087c0954f138c88148c5829a39548ff427b843e09ec67548bb857e525a45bc047252247a489941e9999a380a0f2c1e503d239f40fc81f7178507a60f28bc11afa07ec6c641e583ca07a40f081e317b907a60f28bd103d237620f2c1df03ce07945ec41f383e622dc66e81df03ce35320f9c8bb19f207ac0f98d84917734ac69481f91a6122de0eb81dd22dd22ce2de86a6916314b48c3417da58a05f2456c5532489224e0a58fcc906f106497e417d82fa0544111483384ce099466248299456289c30c8a28900b138c66c416782ce2302401c1af21f11ff60c4843b1a3d1fe6240906a8f3f032c65b445b88b20b0c22d4777889e303a229c5e121710fae88587770eda13b41e684fb06ea114c78e815507d51ca60c491b28d8305240b544758c96499c7364465893e442c3ba872887f3137c1e683f8883f17c463580e91bf103ee3d286f301f50aee06685e108ca11d20a9c5ab2081015e02b8153109d059e30c88ba82a7054c4238167106e203415d841f0296128498c87991d621e7c42f86850d811e7e8668fcb102a3fec41346c1a6321e6c1e6814b09f6508478e8b05154e20fc0c184f5102a3384817868710bd107e42b84a106da4ed43cd8f211e02138c0a5868317fa508434d83e717010aee40684e3029612840a98167106e0db415d841f10061a0c7c293b511ae1e6c7808f2117fa412c34d8125116610f445683e716ea508220fc4e30942107c4028643240a1e6479a8e908a470c2c1af441fa19a3f2c3fc87fd082e20a215dc80d09c612840b38837083e142c3cc8eb10576148c42f883f1f0a215c8668fcb11262052291c41f10be1414291885709ea4334a7345238942423a15dc80d09c620dc20f87d484f3087c18e415382ce015c41b853f0a62054c0c491b308763ef487a863f06da20cc42b883f082a18641ba8e4a82a7054c0b3883709f601fc406881510661fcc0a584ed1ee2061c1e6885f21ea1a1441f843f06ea09e20a9c1670a0220dc0b288b10312054c3cf8ce109b6203473087f282a7007c01181530a020db41b8844506de006425290fd255e13c429182bb05822ecc1af8335028e1b02458c8b1002243c40b28837003e006445b80db01022e843f948b79162059400f801908764aca458c01102ce43c40b2801f242202ec21d832902ce004400f801926860214071811a91273d9c41346b986164c1a18ec1bd04f635d20b3c893063a20bc02b86b91162211c35c88b7089614fc298903d0c7e059c1b6801100463ab418f8131199d22de42386d5107d22c640687b90f4a3e9ca1688268d730db435c880d1162468c7ef881a8d730db4406814b0d72141432d88b72346211c25592df29b204cc40d8815060e3de245bc84700ff0db4008836f003212ac0b3843500fd1ae6423903d0d7122d67ae88d69167052c1b684a708be184437f9017100522c63f994bf0f71224e02b884e911313bc82587070fc23d323d0c7a10f35148e1b6863b255d11be6b98c71046a374218ec82f00ae20dc18e8833101a11bc29146b9909e215c277836d10be215c3218fa11e2a4d7441f446f9112052c28084fb0d72411c2798ce10cfe0f34276885f08de2052444c5010d72411ca7446b9887641bc0a584fb079a13b442788571f9e20fa291c415070e148c3f9431d905e015c41b831d10e222c4459814b0f721e6475886b924ba222235cc8b11166138c7cb88b70f721e947d3942d1126196c82a8143067222d41fdc68327c10c764178057106e211c24f83fb02961ae442f849f26321e947d387990eea48e4062910b0bba213ca1688c5063a209a462c81509be052c1e6841b1eb51ae698c87991e6a1a1435c846d28410fee423883700ae21f426f83cd08360fec4628f5b10c10fee24f93190f323cd485788810eea442c2ee9239018a14f400f853900320c7411583fa9933370c6f682331c6d31ee20a83cd070e441a4b3c775220d0fee0e98415079a0e1c885896707f50f0620a83cd070e1e643d287751f4e442c9d883fa80ff01fc1e047d58c861a1425087d492cf09c4134826f1ae91b2e21d81851d65187e87e82c3255d1656284818e863b0ce4a084279a25251ca0b3c36d06de12ac21a920081930ce476f814325d5015e0b3882f106e09e40728011003e006402b80811066032440d806701ba032c1418ba48193165413c80e50022006402b8081019214e418e81d3254d0c7618e864f066a0bdc8aa82ab21d9165613c8057019231ec32784830c3e0c6433d8837083e16ac41980e500220064040881b0be6) (ReplayFast.packedGroup 6 0x2d545a88b4b047e3762302cb610ad20f9c5ad45cf857e0ae455d81f7168d15be1348aaa8ad3110c87d45278342111c22285bd0ace150a16ec57d05ba07dc0fd8b4f05622d7a16ec57d05ba2b040fc8de885bb07540038b390a5600fc0dd84450892068402c80250136091456b81d5000e2ce4295803f0376091401a826916c50b3601a800716720684222844915e60b34293857d15de07ec556803f00b2009404d82dc8a4f001c59c82cd006a2bcc0ea81c5155a07ec577941b05bb09a456642cd8342111c222844315d207bc0f68aef155a15f4919852702af16f4801403595ea001c59c91d1006905560eb8e4a806b15a4571822d02ae2ae40aa80071672029422182cd049600d45938b510b0639ec00981cf0dae0f9c5e08b4a806b170c16e8b0b15a22ccc01a871d0dc60f941f38b2f165a15bc005822a8adf110c839837d16620e5c1da81ef186a2aca16ec5831cf6004c6c681ce859b08b42e181a1088e11145a38b13165209742c18d3f0a861cd45af85570aca0b345b2871d16b60b743b094d1039a081455d456984ca2b9a0abc5690562055a2b4c007167205542b48b468a8b08b48cd415582aa001c59c85450ad309148cd454582aa055e0038b390b860684223844502ae160c2a181b92335055e00381571671055617f8007167206840aa82cf15c6029412e87350b06055e8e88ae704ca2ca20aac00716720bfc0ab84470b8606842228155042a15dc2a2415595c6001c59c824b02aa0bfc0ab85c30342111c22285830a8615a42b78443178218022b4c5c30342111422385830a8b16942a1415782ae13462c181cf052f004c73d4157a3a22b9c1328b3682ab001c59c8ae323a20cbc125822d15720bfc2e181a105562b6c14b821503e62b9417f848709120be459c81a10b862b6c30891d11bba1c7438f86eb0e9e05543e284ed02ae13441328b2482af052c0ab44d188860b4c59983e7165a39ec2b4800b0705055e5228683223a3d320aac2ff090e122417c844315a62b345528ad115c22b7c16985530aea273c5218a450b1e05540ab83df1f9d0a5e0038b390342170c1558ae323a2092c1168ab9088e11142c185431cf615a400981d315f20a5c57083e715b90a5e59c85c30342111422385430ad21844293829709a22cf2293caf107ce2bb214bcddd0e3a1bac3e284ed0e3e1c8438a873305a22ce42e181a1088a111c2a1854502aa048414b85270c0a0c8c3a387d71e9a173c5c84af9963a2bae1f38b1695cb2b3c1328b0a95c7001c8cd8b3895b7111c2229142899b08540f9894c800f001c12f8b73099a2cda56ac2a705422c422abd3c9035a155c5c44ab9806200bc57448198a9a152459046f987c635ea36bcb5107ca2d32003c007168913461f183e7168617c459f44cd888e112499141a58ae615240d243698ae606960fc86610b1d066616f9276800f2bd413181a5000e06641488487091209841b48b4716922bec56a82f91ba10da61b48e55056a133412f8b34899b08c492387150e66048456182d104be39621b4c121006208c40eb8b2716522cac56882b5166a155c0d687150e662b0c1688af8833306940908007006208c40cc8b4916ae0ad45b88557035a1c543998ac305a2098456d4199834a048400380310462133437c924704c21c7426886e3011e066422182df0e7a380c102907b1556002402780f30dae01ac1b4839706fa2b72268cb4715f6134456a46f98b0607540f6873d24ea2ae2266cb5316c60b7c5818dd104c22b8a0d2c007034a0a4417f82c5099a098c243848904c21be417b8ada8df32c1c13086f915cd1cd6223844522751be600381a505220bfc1628357099e05d46b184d182ea0d5c261847b09a2042c28c818e89a305d4261847b1aaa0642266c2ff0522121c24482f904be098472c400796462bac13180071cc107161009274800f06741488231011e08740cc80a509a21334222844904c22dbc16886f9057e2e540518acd15c62b9401781210b062b0c39a800703660712003c1cf24ea013c555800703ee20625cac291090e122417f82f7099e2e54581835702ea358a5cac2bf2492080c0d7823108f60bfc243867912da2e543308b8a9cfb05d40c746f9833a0bfc22384450886121423d82c916c62b5c2b585832492150c0d782010b6e2aec5b080f307ce23345ad8ba10df12dbe56d8e7d16c6058c56b4adb95b6058c5b74e7d95ce058c6e88b029cc32bac17f8291090e122417c825f04c22ca472ccb2b15a22be657c8dd186ae3b5a575cdd11cb208c4221826304c239845758b4716a62b5415f924916aa06bc6ec90fb1695398615881ff16c6492456b4e599ba22c4458a82df04c6098458f8163159d392e0f18b189ba3392c6e882b11cab097c5944e4b84be2c2a701c5831d023b0a6f4cab905622aea6eec03103d6069a6ecc443089e25a26e9c3e71589374612f8b269b9301049474db38a9a07742ba85909a7f15dc69f4daf85be49ca6c6c30d03a534fe22384450ab644e261ac05101da01aa613cde9187208e46d44c1f983e08ec11f82311a7d307e60f8c27045e30d260fc233047a307a6c3c23b047e2c726c2cd7520861eea6bdc3e516f5036600c801f01b135d624d8fb49ae74bcc7354c4b898a1022624cc4918ca39341f28e529893312472c83e318e131261f083e718d5311e6248c471895)) (q (ReplayFast.packedGroup 6 0x4c40dd8503159e2c0c9f3810904320bc417782e925be0b2431784b096032bb41958c130e1206740c181891f9613d431d86ad253e47c40dd8b01038e3fe44238815101a40bc42f4b079bd6315c1188dc0960313d431d92bd055a0cac384929f23e206ec3568f9f09a60c2c609819d03062c04581933b26663e6a581c19d24fa17d42f7859b1ff2006400f836f24492c0608692110432166c3ab4afb822e2be68e885fc95e72bcc57bc23118b12bd626992350ead2bce6df82671aed2bc66138af115e608c462a4af39b7a2bc611f823318612bbe01d80c095db0c2ca654aeb8a5a17b2574c44328dd2b9e9d1894c95cb42c46864ae3a50e088c9628119022a004c005843901092b3e219840a957b2b3c55e431d8cb20c7255ecabd1a852b762fe85f908724b62014c02919f505f60be8adc95c303549894add843e33ca237cc1f08dd2b6e0a58ad495af088c962809f02f12b5632183a38d0a087c1d1901895a713d42304ad18ca63bf417d423b845e08ec61b4235846a3542237c46f15a20904a2c4ad1984208dc6174acf9b6234e41198d56959b231c13f8dee959346542d84ac7a7423a2498c42359b5a08d46224ac59bfe09046224ab9957230ea560cc291aa208c46a04abf829a4e747b34abd9bb6369a55dc0f901da301a55ccc5f047a3092559d20b047a08ec63847f98a5642d2179c7f91cd105161798583039a073c32d8144948f294c2f08a469563052c88f4aaf86ea255a556c0cb212111b6843846d0d0213f4277814928d251ac3858f210da62aae1ef8d0a954b1f047364a4b949624da3a6d43f0e9a1e1a525c94f124225647b3870b1e022ff43418eb10f323c842778a45a59a0f9434d4a43830a3c2a4e7c6210e6d03ee07d91508ee302ac3828771218a405a458c34f111f1d443ac88199e6a3d847d947af850a51923d6c7531eb91d868cc83488ebb3d949b0412382460b1a39cc7390eba34f411c8c248ebb090411b8c328e73317c6b482351b891be637c8ead060225f239bc4af0c9e416a39ad2af1f1e3b52399c42f21011c8604d80dc8e2b256c4ac92c312b91be64a88ead12b51b6679c84af056a19ca36bc54d03ea399233ec31b0cf518f617084948c3b47e45f346058c7a3da2301d2c9232e12644d745cf9a1a0d5c6f64573829613bc9d386fe8adf021c9a28be68ad31a343478f4923c1157e01c872c8abb37b465b82651b310b560de82d48aaf071c17d45278952149a2a4c36f00ae303c06c85eb0821149e22c86310ce512262b185f908b3157c2ae8458890f3ac489e440789c61ef21becd97035306f46c8903719ca1d440ba87470352323a090c121005e1b645614369831e345a16ecee100c10b4e825903b28790ac62c08394848b058c6cc41a984de0c8a0cbc253233e25ba0aac7470ea100de342834d1e5a44643ac403586fa22c41bd40078d06052c57b8322800b2da40038b39000a092c3d34005806e00d40028155032e2e44122844317162e4c0d483e7072e2e0c1bd837d21464cfc29580091b1a085a01bc03702aa00d40038b39129a092c2fc824588862e441f38b8307ca157ca0c8b84832f00145914157876a428a0aac23b000a001c59c8d87045a00d458f939b0aad00165b48155000e2ce412282bf0562055c00287a7032e2e1a002c15708f6055415f8487056219e40038b39048a00dc01a8443090a001475c8a4b05a6159c29381bb0eba1622169caf1171e113c5bd400582ae0ac415f800716720a9c1228155006e00d41698b8715e22e345a18b8f16a20484301854906d21ebc3da84070e661b8c561800505a22ccc3d6820115c234a456242d3800e2ce412287a6859b518c4b04197971e19845a84157888643ec11f847b02aa0afc24382b10cf2001c59c82a7048a00dc01a83e716fa2de459e8b7f169616cc2b985470336180c330888f2149055601b80071672055c2b48b69048a0a9c15f82b124fa065c11f894d0406121c24482f907ce2cf45a581551659065e2b4844315e22b145bd8b43171e2d44017844f2826255c37a8203032e2cca0abc561000e2ce429382490b3606ec0058ebc82ab0b4c4b04037806a001c59c8485090e00dc0ab81e102aa0b3429382490b1249f456442cd82ae075c591415582ae07840eb8443059a05545578b1d24662baa166c15703c607840ef8007167237a43028245056249f45a74157966e00de0ea8035000e2ce422182cd005e0b742e78037283615f40ab8d870c3a07ac0f6856f163648cc168867d16a22dec15082b50ab22d0c5588b8e8cfb110c91983e70df22ddc1dd9059160115be2b78ac68c3b0754a0d8b1f0aaf09a456741578342111c2228156806f173c16e82cd0dae155c11d8d87163207e45888ad5056a2c3c59088190242180c30e8ac30e6e1ce43b0867d006e1c5458b461d83aa1cd201bc037089e163430e4715888637222abc2dd0dae173c166802f03aa1c840f581ef169e0a8415a8b410aae2e2409087150e662b0c39ac2d124e51c8636b81d5163207e458882b524e649ec58a45cf85ba173c2be8b1303de2d7a36bc6d703de07b456046d7955e07ec58c45cf85ba07540038b3924ea07342e782df1d960b122e7cb1503da2af216ec2dd038a001c59c82dd0a4e07542e78abb048a3ae46e98abe8b9f173c0038b3905ba149c16681d503ee181412282b11d72) (ReplayFast.packedGroup 6 0x4a0455342079472046c1c0813f040e084408e8acf86b22a9e6f78d9b04be371a51cc11b0702467c03c834706ce0f7440f84f50c4a29dc4a68a3902122c6c54eca9d1b5a32a41358d88953b32dc53ec2611b8529de53b81f1163607646ef81d71b1d07660ec917494ef356c6a881f703be2ef458d8d348703046c1a3838106ce4844086920307ba13d43128a39129a29d60f88d5b1aa207dc5de41f183e22f7c0f58bda83e307c489b4a39a2ce166c109819f1ff247921c0c11b240601e41a38317129a0e0431283dd0cdb2b9458d93a2870319b434988ff027e17442f78317148e253444291670236150c2bd857d15ca04143df8380910b0dbc1b8840900ad19b609f811b00f21ab4a1485fd062e0d1c4a6863b07ba49e4572413f823617d409f8111021e0d9c333866d28522b9a336c13f02224d0a333c20d250904fe2fa86ad0872046c578813f06ce0ae4356836722ce0c5c333894d0afa2b9209fc5f502362bc435683470c760f7208dca39027e19b408d8a3914ea04fca698ee30bf9046e53a832b0b1604fc1a38a7707ba28e435686110312046c611927d15f610e42198885134d29d6a65813f14e929de27a813f065609c2539c5ff0226086208dc32b023518862e185ec8237142431084f514724b1c301811b027e466c2fe841314e60d9c53ac31715c529ce271834707ba2986285879b1e0222360a593a090cf254c23289548c43223451c86b08237188434585d10b86046c2fc84390866162c494892b06561ab4358861109ea01bc496411b827e17f475a88670232046c04b8aee90cf0cac4334a5b8812292675a8eb7081528e609f85d1044928868c381ba90cf04fc0d083470bfa180454c85c31d6a459c771811724fa308c1ee8867112318942a1488d827e5012336d19b0bf1199e18b866d0b61188609f822489832a6431c426d89ca35d209fc32d04da060c9a1813f00f20cb42ec826d03061ab43db82b9234247042e185fd020e31d2136c13f034209b419685d90d5a303c31083170e12189c15c8f4915ba470a136c13f05fe0cb42ec86ad0c2201e44488a2104da0ae48d080971cf617f42fc8413087610e4219858b0c062234260888514fa28e48a38666911b137c28587991d622232510c5d90d5a19b42fc85c30572470a136c13f11220cb42ec86ad0c2201e415c91a1012e39ec2fe85f9087210cc2c5843b04d9224619685d914c104fe03c813e911b3d9c4a38f97129522164ca806f133d09b64ba826d14ee29e453d886589be3e5a136c4e500de28845388a750fa629ca09fc32d06ce060c1af85d90d5a06841a28c0f0c4204fc2b5826d1f6241ac2f3863884db0cb42ec86ad0ad6178c2fe85f920d606bc21c9050827f0cb42ec91a1238204442f185fc80f30cac03c813f09ea09b413885d923ba5242138c7a7280a1ac2136c07915da060c0c4832b1f9646741368a47233e22444468865205e2212136caa70ba217541958079233a0c2c52d813f0c4a150c1369203153909b655385d10baa2bb41958079233a29240c4830b06be296c09f862504da17fc088919f099a0ba431d82c684db150c2fa857d0702467c082826d1b7e35dc1388c9684db2b3c6b2826d1a592b3e1178cf6954f0cac530813e953b15dc2c184cc953317f42bb8600905b044441685770bf92926195813f1492298631d86ac94b748448cf881e94930cac09f8a490c4b13d434486250d5d29262ea843315da0cac09f80791492207c40e85d515ea3e7a1c0c05727be0e046e78e5b04da367a1c0c38114c2108452d4a939aee08bc6bf4a1986de2b3c02b41c798464a1ca14413f827e0cac1898c13258e2c2c52a8a1900ae3fe209fc1c715da060c0c48fcb0c06286409f41c7838e286603c8aed06560d1c18587091826295450c85d914920f7252ac00f004204c497b4a498ba21e9c8cf81052422291c75383910a85291e00e928a838f071c57644c195322a740378a9280f30d1c576832b033a1c246098b0100f2286426081c7830606247e581c6943310cc30085fd0aee17942a1801f06de0dc41158acf020a096457883dc89832bb40c48b0100f24b1c30181831f9604fe26f813f1f2e24d44a589a5019a4c647a386c0827f268498c879b135224c40a582bb0d0a26da03ccb0115da0cac185835f18261c240ce818303123f2c1a385d90ba20f7458185431616180c03c8611055e04fc58781c7098224c40a58ac71341130626f8f97126a052c56389a4857713ec9ab41c7934e267c4978945136610fc27484fb019a0f340a5868526c61b0209fc65d0b1649f42fa859b0afa4a1417c81170266031409f416d88422a9a09fc603027e26bc26f90010f323ac40b68946827f51444d984df20021e64758816d129501e6185819d18262bb419587090ba206240c1835f16022c0c2a18b0b0cba176409f807927be15ec25884c0827f197464a82c90366071c098813f05f101e60ce8aed06561c2460985d90312060c185835f16022c0c58785d10a862c2c32e90fb068e0f747e582e9057617fc2c084c109623d5403c83c28577044408982190575130617594d50d5e1304261932085771e9c5838603037600fc0f29289022e104c2f882bb1c32291c26f850b0f323cd4857895e857729245278a1905762952587c4331e2d2c2e317918296071764609836f00460dc400880572422))) (q (q (ReplayFast.packedGroup 6 0x1e947d393dc900b052c27187e5069e2c040af80f701d22012580c6fd1e023ac43cd94ba94773cd475891ff14752bde32583a295eb0cb468b4029843e00a2579d2c105952bbe0a5936090ab21541644aed8f321e6c3a38f0115cf3c840904ae5867215a476f4ae389c626b47cb89a8947728f48578a3a95bb45ec1898993135a1a14817894302860ccc84a944911ae0a442038e730f312b3e271913f12852abe341814b09c60ca4710833712863d9c55f870b0db7087436d4aa793523e4c4c34a9383263dd253cd1bb14f642bc53c47498296192c4d5874912d129cea1585fe94330ca41af46cd8b4a4b947a486cc905b06f4180949b0ea21d6439d8f611fd6400240fc5c30b0217b23e8d21d0f7f08a4901473d8822015a36dcf011e42057c34d80a526291a869e987b885130a241828dd48d2b135c76f466786524faa312c79b20f1182e19585228ba33164a0a8ff48b9302a40ac45859e9e1c2a26ac30f20bd13363d28fa71f7d11866fa839d17b50e4607b834e870302a462c4121a87a1bfc825812117f90bc62f08b7485df052c3418fcc85872abc4a942ad85de0bc4897429f9d76116a14ed1ef21c908662f4839083e306740d0942904aa20720f2c4211251078e93c86db0f7d07461f28c46827f0354219840d0f7e13549fd411b8c8a1f42053c52f18ed01e653b894c80c311944ce403980720cb408d919d033a176412c86ad00f201840c18111105a04142fe82b9040e510c31c85e30689018601c832d023646742ec86ad05724a9201cc32b00f204fc0308039008a1c240dd831706ce044408680450bfe0c5c0608219002641ea01cc03903ca01e409f8061014e078c14e85ff03e21e8c2c181d0853b044466b41e3823600e40f28079027e018405381e3285217546dd81f1176e0a7421c90eb053e352214ec1e5007204fc03080a700f2046c69b85ff19ae0414641826b24f234b20f8c10d19ad079601c813f023601e403080a7053a079408781030bfe320493c82651a59079614e811b00c200e40f282651902041466a41e5827e046c03c8061014e078c6dd829d00722ed40fd94290baa079469681f10872254a14ec13f00c201e4053803904be34b40f8811119b507c693c85fe83cb0e5c8758d5d07320e746af810f177100e608d8079027e018405381e3285217546dd81e5045e00e41cb90eb1b6e0e641ce8db9021e2f1a01cc079027e018405381e303ca08bc08d8dbb007210e42ff81f1053907d645b83c283e307bc2a680e504ca325c0818bc70056014a01cc13f023601e403080a703c636ec0f281ef045e1534a1485d501ca43ac6db803903e217fc93c8a9300a62f1c0818265192d07c60888cf083cb04fc08d807900c2029c0f18dbb285217540f281f117a607d421c90eb1bc60a7e1ce895283eb046c03c813f00c2029c0f181f117a600ac6dd81e50a9a50a42ea80e50bfe07d4029829da4f22a4a0e8c1d1041b002400980c083eb0e5c1cf839d21d637c2029c0530aea472a0f8c11b021a043c081836706c617fc39e8a9323c633aa0f2c1dd03ea2a4c9398bd283c725340f181f11bfa07740fa8d8903ca2f6a0f8c1ef03da075c5fa81e51b45078e6b88d5103f6078c5de8d3503cb043c02c907b0bfd029e03c813f062e029c1b34061827e046c03c8061233e079418b8079027e018408d919f03ca25340f88acf15c907c64a6927327460d6470d41e586ce13340539279129a17fc21c9059039307c46b88bbd03f63542053c2150436016483d926a814711fc240858880c301842b5807903ca067409f811b068e0c5c8df863b0c4e0d9c1ee818315e2174435086a5014629cc8c6834519c23d22051cca70a8616142c18ae280c3079409f80790d5a01840269133087201f48e98317014e045a030c1e5033a04fc03c8061055a0adc02491bf06ce060c0518a7303923e7c343834483931ab42ea8131004602bc1a240a38d5a018415b8367030607948df819d00f2329c10681c9242a18947fc406183ca468c356819d027e01e4569831706ce0d7c33a8189030612c40518ca7041a07247fc82c9088e182c030420d80f241ec0e9858515c5028e1b381e5033a04fc10c8a7302120b24051820786e22862051c3670212060c1af86ad0baa046c03c820700ee028c3578689053d028e26284c90145081e14e8f490689079609f83471d721c240dd8009007e01241038aa7129a08340f282b90d5a2b4c2f88e94840f1c240dd800900f2072c103420d868e08341b3869507b908361a382b915a60f749fc8362840f04fc38481bb009200fc75c8347040e25340f282b915a60f746d58d20840f046c40f413f8236459c09f8207033a49f41c0818308c20b0c333820d022e2bc40dd85ef06320ae4004800b0022038c57a86af098a48d488b85b0858704fc1038381030606748b3807906be172416182ad0d5a32542f7859b110a3fe47b683448b930d7c09f82070702060c0ce811b00f22b7494280452422166c06080990b921ab416485ef1ff2182c571d06b068917260ce86390ba217241a24add88c22a9e08d8a398cda37b240fcaf31bd919b657b8dc288c304fc1038381068e0f7440f8461033a459c7cf8695025e1d5c2cd81ba88c313d410682b71d720ae42304381a4fa0d9c333811c840f046c03c8381233e081c4a6866d040e28e408d807906b2) (ReplayFast.packedGroup 6 0x430a20dcb41128a25243d093ac879f0d1c19d88110fe62cfc82f41a983520df6327814306724f5c98f84d50bd6015a0d4c34703524ad40e582ff06360b5623e84e90a4a052c0588760839718bc39b919322024ad48cd85dd2452015c3498347089629a433a90ed05961684a0385ef08fa02bc1538abd03960b544bb846512e90b56180814b158e25520e5c715060225ea0d4c1cb06360bfc3f982d50c66188c15a866f19ea0df4429897f12ba052c7a481bd21fe365c33f81a886fb3cfc421897b12b20dde7a4814b0d0606f41be42d58e6e0b544d8895d13320a0421086fa85ab3cfc39b87f30c9e210c4bd88d912b22d1c0a58683206e19cc3a9847f0576267c2f594cc852b0a4416a41cb8c9e3ce43f98b490c2218cc3118b4f039626c446e885312fe25744cc8f49207e0a0418090ff08fe1bec269841b10a2268a0e5c7f3169218443198623169e066c0cf8817104606f418082811af9066e3278f39232613a47a4903f1e0e43fc23f8b430cfe134c7b785710b12072c93b804f08222d440cd919309d210fc4ac897b132a21144cf8969206e0a54149814b09f604a43a887530e8e1e2c2c9832301220f3c22883770f252d3e3278f3923261fcc274843f0b5619ec23f92091e9243fc33f84d3169e26c446e8851029617fc4d18413283e142a5a7d0ff0cfe193c79c919309d22d3c5a8cf2327592d3e87f84d30cfe193c2d5867b08fe13a421f88d902962144763899f169b1f5c5a5c4fb22212d263278f39089619d487682cb168d1fce60787f2968f16848c9942b015e17ac1488b43136225fc4ae89a313320a04180841b0df52d0e5a193ad1ffe1e625a1c97b16862d161808958968725640a5868305a90b2e0d1800f0042067409882ca967f0bfc59f4b418932251259fcf3f12892cce15a8d1695e73dbc87f4aa7824a02942e58af293533c842ef49938ea240da4b4c089201a40da45aca4b14a113de19d8d18813b13dc04e483fa4ba0aec385483d89e64404343862f199e17bc355483985fe0d3202fc05f1351177ea1e94332095017e02f8b330bbe26b44a18149107e20ec0f18fdb257e235c034818f2772267492e80cd0e164aec7808fb71e4209f4090896913560cbc35a45df9fa6250a110c5d70b4a180202fc9a91666078c45a805f134e2a9c3dc897915da41544d5405fa772267402f89ab208e40f446b899301ff0a140658387083a03fa02fd3b9133a20e441e822112f2050c19c865b263e3b7c68c84c709ae06147d4818111ae264c02f841d29aa145c722422189de052c341942d0ea21d4c3a38f011e4250f41918bfd20961bfc34d8295052608840178617025a1bd41f285290bbe2f0a571cce91a02097c68648b5935a42bc57187ef134e3e9c59f89ab208e22d259fc9ad0d0a42bc3f38fb71e423c04a2e8120967b12d457746ef911a108c3774b39a38e42e2553caa7134d0ffe06583fe966f1e6c7808478966b052c9ca4ae79f6e2b9a599c1e3130d2cbe32b82f6963f16ac0d792fa95bb47dc12a4acfa25a432c8864aaf9e2642ba0f1c1e312592a8e214914a9543311460580f118d51b6e2eb85a30c0115be9a2912688530024a3b4401885214820f1c4010db6078c279818722c626740f1904711ae061c84184131e163dc41e689ad13521a142b746db8802078c01c88d70156250c550899d0db610bc4d692c30d0a26a485687ed0e2247fa550cbaf11ad28f695591ea8db7235c27986872772524406f80bf29ad15be3219052880326ac36d8a3d03c610040f1818721e20bbc4b483290add1006340818709da40e47ca843b099214842418179018a052c4ce84fd079a178491d87e708021faa51ec1e30db63dc44d646db83c626ac4a186db0386170446b46db928626ac0a589a9147a1b6c4bc4a79882a458236dc68309da3f347b38abf12d21b6c3854a3d93560b443418fcd12d228644d692ab163e42ba50cc3290d711d260c4929c8c1728f47368a7a83c724b40f189a70e92286486689ad09da537430588d712f228ee212907c943320fc41d8943205e26b47e58979159e127c4e7c9cf13251d264d58683107e20ec0a584ed143228ec4d68add12f23c443f38fb70e920c8c36dc3290db52866341814b12863f348178969135a286455789788c170ccc3054a3b86320cdc82f4a098176002401d914a83c7269c26f81e314762824503803911ae1094a0187991d622cbc3ea8a0a9477269c0f18b33147626ac01c88d728061e6479a8a7894770d1c1858aa10072235c2128e7728061e6451d94c90666510c1ee4a3b9476235a550c4df15423e5c5514b3383c626ac1958039219a2cc60c68d16965f43347e589c51ece27a203bc29900ed2cb61948183275d078e49689a70c062cb40a58d2b0d06235c4bc8acf03060bbc4b4832926862d9c4ab9421133a06f406a81e31b312cb61688aed27a12cae80b91790df92ca63a39440960b3a442f080cb16092c9e82489ac964b0524591d1231cea4222590c2c904b204947fe4b1f8fce1bf43eb8fb70241148e1998522963b0c8c13186ba8ad315a495c4b19a336501487f4b17843a4c5258ac5cb29c915be9a1856e82ab055497a4b138e8e4bd250cc33506262862588c5cb24a92c3e0a68f7a8f8f055419046958d2a1f1a1c8c6850296138c798907d28da1fbc0af8fa707212c2e57687b89607)) (q (ReplayFast.packedGroup 6 0x253a1a9c4ad135213a41a988dd12fe25740558301051b0a340a5876086a713a43408a670e0e1844055835305fe19dc32084791f16421a1bbd4b311be0ddc38186f10e022604a63895f051a04044cd8781861e330a080c42300ce0402380c8df06ee3c043a987010f0225a466182ff06360d24146895e92d313a44cd89691aea184486e4aab86f2268a1a9c4e91eee25d44a7837508460a343b883528e0f233c38388ca935312b42d590dd06361844319867b1a96482453388dd10ae2664055849b06ea108c89589a91345299e2748f270f7625d43ef87851ae926a621790be92d3257c46f84e90896266c99384230ee21d6481b484d80ca21344b4875b135105a6735879b1e021e6479a84e91e2211e495a8168935325a4342814b256a25ac9d08b130df921560a584e9256a43744b583cf10aa25624b4c9b3029618bc4b4865320ba266c21092b5253602c44b84969829613a44c08955a56a43744b8895f0fe2215605882870ec12136032884d0eb6019442689b109fa13a421f868110a21d4c3f3834f1eba1aec91d88d90bba098c4cf8007086603541e5840c90a3052c34084fd09d210fc7808f210da62aac5fe484d937213a421f89b302961a0c27c8499275a1e643cd878b1e023c84424d17f17f9206e168881b0b120b4427483470d023c9c7c686111e561f9c3f682ff1e023edc7908f611cd60f3c413c7930bbe06bc198481b937213a44d9814b0d0612649d68f3f1d421e643cd82ff0fe21d1c7808f2106462ff42ef8231035e25c2402c28511611fc6180895e8f8f3d7477a90188f27052c342879301111e8603182f887fb052c34283fc8f27049442a4787850a3b2237ccf0f28aa1be45dd43a5889e1d9c1d24063892a3b8403145c98b9210b23bdd04916821332383c3011e551bee91d82bb0fcd1be699481270e811b463ad89b08b1326c473587991e6a3c444bf44f78e8e3cd43a98f8281c3192c27e8e6d02720382266c945129625248a4893a884f0e1c20a877520fd0ff63e3834e87f717ac7f043eb96d2513a1a8c3011df50b0e0d7870b022b3c047db89a881ff0a1c1a840fb89323a82032c0fb1096213c08a865b00ca03fc4da868709e6304c80f936481ff03ec07f894700ca052c34193b9107e268209ac1850d29045603280fb068e03fc08a877b1369045607d897d01fe251c736870b029201949dc89a10d060aea07fc0fb00ca4ee44d08115136a411c81e88db01fe265a08ac0fb00ca052c9dc89a109f613a421f8683022a4b3c46d4115a77226840c28f9528164e5c263899709021b1420a85dd07d5019616183fb05a203ec424884d128e26bc1a3818f0896180c27490010f321e6c3ce87a51d623c043b38fa7100a3cf478f913d011211e41a788db026a04dc062808d02520294368811502321d0c0328413086610e418489a1132e07e480543fb81f60ff4161c0fb0896180c1a384e907f60ce44d790011e7a1e643cd87a505fe1be43a38f011e423e9c23c93dd014a0b0c0d785df136a0cbc8d043fb81f6112c30184e9135e4004213865b028641541fd89b4884f03ec225860309d226bc80087a51f4e1e6c7908f010f321d1c425884f068e3cf49ee82ff0df20b0c0d785df136a1a1c1978c6887fb26bc4a3928d12f901de9eb830d05ee01dc10d43c985420bf216ac65b06724a62166c7870e0e11e2161c2cd1e7e299a0cdc03b282e02ea07dc19b01f5072e341883e83530ff402b84ad0c9e14145ee80171fe5066e256864f068e0b5417f830f0636072ca598cf5033618bc3198623056a06a4161801d001e205c41180bb015606f461542c3895a0d1c32781cb07fa015c225856926ca131c74c8fa902ea351c161828d06921d4c78083778296405a161c2c312aa032c65741a9895a0d1c32781cb19ea52cc1fe8057119e23743f883771195066e16a830f063612b41a3864f039633d4a5982ff07fa015c2258737033620f404382950352205c41a88311046516c0de80cb00ce2e8a0d4cccf035212b4327844b0e6e351c18d83fd00ae3fcca4682a10546178c8e1939103d10a5646788dd0fe2232c0a58683052a3fca16ac3fd00ae12b466190ef220a40fc308858b106a01bc41841cba796404a0d4c5f50bde0f2484d419b854a3fcc0078021026103ee0d48fdb068e06a407d82ff0636066c95a82d483370c6c17f834701ca064c599834701ca064c39b9193033626c44cc8285084e1bea0cdc19b099a4eb20cdc0e5010e26544ac8067176103ee3278f3923260d1c0d480e5032613dc0e580fb0b122d2430886330c461e4c3d0819b12fe0c044ae47a190460c0440b4793850a340a2c4c8271036211c1808f3c81f70d1c0d480e5032613dc0e5864f1e7243b42d586110cf6106c2418d1706620afc03a8b1f2296179c03290ff0bfe17e426b84130b9605e40628589015603ea2c4d48b132913de22586950b1106a60d4844b09ee059429284650c4618cc31786110c9e0c3c79c9193029213a43c987d910a623744cc903f1e9211fc87f84d310a2268c0668c9324b91e4e18781650a4a112c23286330c4619bc3178611136225641408fd88cdf193c2d5867b241211fc7a490d715e513de1a38165031e13da1e7cb4512f506a622581a9079e162629284650c2218bc20d4465861e0b2c232452586e21522232c30f0cea165c2d08f071ede) (q (ReplayFast.packedGroup 6 0x2a4a3f6c11d11b11c0e032811d11ae1c0c3ecc0ab09c61eee59b94028f5702ac271828516691c0e03289a688cf032c7f6428d815613b42549403297a1e6c0928f010eda3c8480b84bb097a399c1b9845f0c221a644dc411da96604740328467051a1174092877b0e060f3c4bd470388ba049418a83cf89c61a14a368088862b48dc1b6845d024a18b427a84a91086192c3818fee851b119c1e7828d0de21be44bf428d8c6a12a4221850712f6194c0a1830f062a018c4ac828d05f11bc634084e315da51b47d98ae70fcd0f3e1e784e30de21e044ae8301006d1e0627184fd0d023e348a4946d0fce118c23c814b20fa0f6436946f1879e138c31a83470636052c3428f1128da1f9c0448fb7024a1e4c190948106610f3e16889b11eee1bc41e7477b895240c218ac653062a3b92378c4ef0c6a0d1c18d90d10c82421c3f38f010de10e562cb839488cf13f44d3814b0d0a13b4a3684791f0e4f44287846308ce0f6484646798bc24ff491d44338ca60c3c33c411da966019408e8433136626b43b8c62d0df2138c4c0814b12a91c567f88fea8867047403289ad08661be4276871509f226e44c0814b0d061fc43b1c34d1e7a1d4c7d384631e023c8442484be8e2b18d425484ed0b560c6c33c86510b8e1c443cd8f010112049422f8ebb25f510ce4d9811d80ca10cc08e4061a45244042ee80611076273a23ec3d90f1910ce15284ed068e4ad4a2f847d0162255c1408b34854b1a1c25484f50c5a1c5422e411d80ca303c3278433088612a477386350e6e19cc2d08f9b098e43fc80e86c70bc617cc2f7811d00da117c15982b7054a470c5238ff2823b19cc2d0850718920dfc9138009023a05cc5ee475d837a0a046c44433981e13b44d3883b1356052c3ae899d0bd610cc5394761948a11e23aec683082e4a4c28784630f323a843a3934b17851d6e20580568e8320740d092028e2b401c15986ae8e23138c800849f13351be6329830f1dcd1b461bc8a368c9b510481d888c8c2b126c20a900880cb1c1c03245df8bb247745c045c981ca23fc2e4900d27850bee0c58d1681ff1054697406580ca03fc27482fb02921a149558f59255a4ca43a886fd050209f44288291069a05744ad896d136a0bfc09281af065e0b1217dc06505f603fc4a388db2072411c4d089b50bc21a04a5b86bb050209f43f387ef12b625b47808fb71e423e9c0d7834d05fe177a226c96f0152246220dc4c91f01101621583d1246a18e21fec1490d0a4ab47ac8fb70646098c35d82610fda1c4489e42fb85f61d6c03242fb81fe26ba032c06501fe26da166c2cd1ae90a36148828107f905a67be924a82a71944326930281ff03fc032834702a6101414694f3061e05a43178854851b0c3c17f82fb051910164a5830f06360ea64c0835112bd0d4e758899285f751544bf90db1cda1c3418d8f7f0f9e2572146c2ff12923ddc187893a82a703fc0328153068e53cc0c78f9082a703fc274834702a60bec1468653075212b466194c72026352c1a9867b0cee131421d858b0c223c3c42b8853133218ac6ba806f0efa268c75885e50f5644f21d4c28d0ca60b4407f815305f6052427f84e9087e106c4d88761080a1a1477f861128d651545dd92ab255a41840fc81f7089a113c3b186d3132a0f641d4441ba05a1b42202c9b10d0a1be2146c0ff02a60bec032844b068e0cfc202850919860a3421d841b0c2a1c0689093ef06f51856274861512fe266438a83750602382230ad46b0b1339041f18e44883712b46a58cc309d216ac95490ed2412190432686111e2a1d72202c589205a1dec4bd43a58ca653ba17dc15301fe01941a3885b10be2bfc1d28653083610142568cc32026492c33d86771336130c263858b0c2201bc4d2842f217a17942488d6300c60bea202c9b90d0613a44d98e6b16021e643cd8bfd080a3c848bf441b85a201944dc8683029213a40ea94c7136639ac79f8b010fb21e648258747024e1d0419043a593721a0c0a484ff09d210fc1a3833f1302206c3808e6d198610ec385899b1e02164c3698d7517fa0f643088e0b21da1fc20a9c0ff00ca054c329894b0c2a1dc449b89490d0213a420d8b41128a18447358f3d28da22c47e890610f3a412c0fb81f908e60e9449f461581fe0b440ea94c70c2a25123b8c4ad1986433c3c0415381fe01942748949129624ec3b881531e4d1eae062840c8f0313a44a48d85127d1dc64a48f770e8b0c0449b461ba05a25fa30ace6b0f363c843cc8f35093213a44a48813101e3cfc7e886811de2328c30a861b0612192435d85b30e891d864a28f0f13611d762d589a910ae10ec85942418482305a383c285029613a476446f19f6e3c8441346efa606095a216cfc11d210dde14294b686930a1413e890681ff019442694b306ee45b437892c3085e015c20984ad09e640f434984e90c5e4ad4a2f842d272203fc4ba895302960c043ae40ff89d20dd43b8875901fe253c03386ee81ff03fc1a488170e070bfc3d546f1a58610bc34988df119e23540a5868505764ad4a2f8753085a03fc4654377909a52cc0328377051a1e04a59828d298e12b41a9c653061e19dc33d86110b160d4c46e8999183625721a9c4e90d021eec3eb87471e6a052c58e8fd8851b13a41a98cc305fe0c6c37888dd12ba02ac14646f18d021c1c79580ab051a) (ReplayFast.packedGroup 6 0x42ba032ceb10e8e4e6425d406180ca012c030805e86f3097412985d3045501862b7854908fa01849bf83cf06f213322b7c0610a9211f43438693271e3e7c092832f0b9111f62a4828500960d3c3a9847d136910b6065842c8a93152402588db0d9601822a4c061068e1d7a25fc2b3097d133602589b6897f0ad476a44b989de02c434b93a0885b17841428f5d085a52dc3a8847309724d4a25dd021069d11f6855806088db050c32d83391dbe4c7c26b8e9b0301116623683ffa1561f9a1bcc06100964dfc82389a106f2236a1e7c04b14820f3c0a480c70f821b021e7c04b0da10d462f083fe862b184491e429589da02c413e939483530f341a84155893e4eb2030c061009626bc4db84e300961a14a368479079e049401b82ff0296019402f815509ea18ec7b4849720023a843cc87470f260c8c197823112d905560258065136a1e043784089829605549b6406188b2022432d82d100c2138c032804b00be14940a5884b128e1f941a793dd12da0a540d489b4852b138c5808065062a0a540908261090e1f5a22cc08900c241540a183390cb6012c4da8391852a50f414882f705fe0e421a9c65b02860ce49eb86cc8113018404487d90096236a044c06109c613e4032804b00be11640a5834f1d424e543a9875908c6127c7808f61132e022428781250f860d4c341847c88b309f422c83530d0e0194025805f12da0cbc7cf4459809625f418a825f04fa0a04271804b12b625b40d7845905fe04543cd9001093e265c03e938c88b30d3438a8f3c86a7012c4da431582961a0c19182958d06138c3a587471ec21c143eb8760835313d434385d920d6415c35541918bae0c5208ec14b09de1a0c5fe832316221a6a07fc36f06e21cf2030c9af009701940258061095a0d1c3af94f301fe047432981910cee184425d894283230a544a1411d81fe0d1c3af94f312861adc08e40ff868e1d7c4d684ad068e1d7c80984c7032206a4262854921fe179c2f193b9095a531418786330c4618ac661910524c6067445c888b115e17cc07f41a9868e1d7c4d68347095a46048094191868e12b480984c709861d7c0c88653135a19dc36382db05c206a20c8c4bf068e1d7c0c884590c1629ec1a98a4c88b312b47f483472026131c262875f0c9e152436390ef08b20bfc77d8894897f0d1c3af894288b3193c33b86731fe6168416d845889773c3c4d5429585fe51544d5411d823a25e20c8c5ab199e26b20a3c4ef1561047659389aa80c3012c08e8061095240c41a3818f068e40ac74e4061823a012c0328943134e138c0a3922900ae01820a3cf43135904760258065023a051c14a84bb0df205240c844bb8df2250a14ac9450df24bc20c8cd5311ad051e025811d00ca051c0c8829509c6186c8168fab084a237214ac6b70c4906460a38949128612a44a282951191051e0c884bb097e138c0a381491aa6237a0a3c6350952110c57f83470c9e33fc1f88fe908b2005c010814717ba17ac87f84c71ed204947778822897f26cc31a84a915fe0d1c3278cff07e23fa442184588977052446b8d53134d06461a381911286252c31a84a908862bfc1a3864f0e6e33fc1f890d11fd2021c67384bf08b10fc625486310b4219ca1a8c415214d047608e86f906a10ea62e680b11f9a469c25d83f086a30474025856f0c82133433785c7075225fc1a8895c875340b41d445c78b8e4342337c66f137225fc8ad89988cdf40b438887991d6239b44c044cd929213342b7866f0e8a24ea266c56f21a2171c49f849f099919be49d8f7712951906025811d0ade2514312c9b1029225ec7bd89b28adf0d1c607864f0a0a12a422186350df219cc7f485a108b2005c010814717ba17ac19d941c897f06749ec888288b33dbc9c243918d06052c27184f90ec50dce88a8d831e0211a4312411d809601944d3811d068e063c4d58943205a26b41878c0f08ca345c68886230c660afc3378cdf1a1a07ac4ab411d92f2269c08e84e309f2052c1a3864f270a19fc4a18e6d0e163ac43898f010f32057c83c850f08c60f6425f43158372095a146c62b21b904764a189ad205a26aa025c065023a0a3418a92c309e60dcc316845d246e012c7d490730e6a19d4159910886e7235c05584f31f524ad4a2f80bf0add0c5608e828d06e613c418a8459213610bc1c889b8862b0a341b9811d062a149e85587ac862b116418a44f78d02052c85584f72811116631a8dd7199d0c562788fa911be1a0431a831486e701944d58065023a0dcc46b43919556237218ac4f1095a1cd422c85270cea19049e3428d823a01941468391062a1c0c22e8125079d1c0e18a84e30f56235a18ac8d9062a1c0c3bd897a8e071a140a58f5d0ea21d1c95a8a64862b0c544d34391851a047403287710e061e1c1c886f9100a25fa3c3c7870de223723c3c78111b91dc608e88d906e626c2381c8d7054a235c54f837389de052c3c342a5a97e500a14ad403052a52f43cd8373024a3c84a1c845e851b0474032828d0e061eec15287708f770a944d947ab81561eea381c8d70f56269a14ac0ab1f46500a146c11d0e060a543f6828d11bd1fb638189b3052b04743f68347032650dc14a8f75119d0a561a39437052a193c31a8ee921a21cdc17f84e31e7a127c4168952852b1fcc32784a90c6a3ba486882ff05291fb63f6811d068e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2512025c0610096190c9d9811d00ca018481a896a80970474096804b00ca05841a389b306724154198827d1bc1012e096804b02c32c0c2e4404b825a01944d98065043e09f40a5897b00c21914974808900960d2c3a887530eaa1d1c78087230eda1e54a1f9441136212d4360899f0162058412185cb1e76180c02f86650cd2113c2c58e85026b104c300412d823a25c4096905505a20474032896b0b921e6c7908f010f321d1c03082cd12dd04b608e806512d619bc4b040898112018481a8065023a25ac46c828b0da1022609680890b921e947d3811d026a4f7446641358b921e6c78087991d62138c577811d293224e2044c12d0112019408e89b312d623644a2865b0516052409a906d133e41ac06685dd04ed04b60448065068e064c08e812d09c617243cd8f01052a1a5446f429580ca0d1c0c9811d0d2a2bbc4b8412d868e064c4d9896b11b2415414583311a090226030829500ca0474030896b11b24ba49b687531e022cf4044411d80c204b481a8061025a01940a58685215e1a5c3f383071e023edc7908959064606bc10e811d13620cbc8ce412d825a04d40b28065068e11e209ac06100ca0d1c0b2818f023e05244d885c90f3201a4758912311b904b60968065068e0d2409a8479831e476209ac1350bb2415419785c90f363c042718479014a13a4998895e826b04d434385c90f36164c78084e30096176419786b3253e017c3088ecd08f20e461f38e36869304b403289b3128a019482a897b0d0e018402584f70eaa1e54197929f1f3e1844301935a825b018409682d1069213343dc87990f361d1c7808f2107220b344a443918672196c0a193d700c21ee43d28fa709420e4442b8f3d1eba13a417f88dd0baa2572274c2810dad133632d82d100ca01844218847128a26c419c8143099a13a41a68fe505fe25642eac2f7035e0a6c1a980779d82050c03b821b20e23d02274c0610ea21d4c3a38f011e424eec09044cd868e064c68388d8869304b4168806500c226e44d983219f0a2c2a096c34900ca0184422884113624ba44bd814b0d0650b432287510ea61f2c39d87471e023c84191832120962ff408e808f052600bc0d7812d12b21bd40de86cf02760b6214ac4e30f721e947d38294869301843dc87a51f4e1e6c7908f010f321d1c1a6830312fe0b367c28120852b1284750834d0606133209ac065136619bc4c0406580ca012c1a4813500be13a43498295059a175447f42cd80ca012c0308349026a0b3402f8295093a190c21d85d90bfa18042ee858b1eae1f2433184c18c224a7a14ac4c1026a1a4c47f834902920a52260c135059a0cbc279843b285e2e042ec929f10be216c34584c08bab052434292ad0da23c047db847904620c8a166c5d505990d261a485d580ca012c02f84e9026a1a4c030814b0d0a42bc36887e71e023edc23c8323014a087411888ff0bb21caa1fece4d221e31aa1a4c2cd026a13cc1a3843b208e431c24083490d0e303c83593870bce178c6098811079f18e47fc86aa86930b3409a904712950b36166870300ca012c02f84e900c2127409a93b9207a1a1c279869311a62354a1788ff06ea1054a55827d043e3a1489587730c221c9435585cb04850b3616688df069204d434988ff00ca012c02f80a909d22cd2166c13500ca012c02f903d253e184446f80ab09d20b344cd4135826a0ff42ea83cf026a0194025805f129240e44d1814b0d0a1bea2eac70f079f04d4030806500964b4c02f4135826a0f3c0a489b92772268c92e8eb10ea21c0c46e85d500ca01847f2895d27ce11f44cc45d58baa04d638387150e220f3c09a89488e2b1c4438383cf129206149cb8f950902120c26384c91e821b140bc8e7b02c62b8a388c3cf0e1f1c0c46e4707879e26e22eac3cf0292436c7a98eb10ea20184a16897e879f17541e7814900c21864274868327763f64a1887d6879f17543818707079e0184274843f0e1e04d40a5868327761f5c9dc8b4b12811c3e32d80610c3223240a183392776051c3f082911f4e20e417b43cf80c21c3c388893b079e3a7a388c061030a40e430c939723663e5424084c70d8a177417a8977269a25d2387c2f5119d1c1e2ea80610e0613a421f88df129640e40a5868327762d344d247038e0e17521e4c3c905a91756032804b00bd11f692e80cd08fa1c3a032c0650d2612942788fa91cd2146431d829f1e1a3e6c94f82250baa534c23788fe87f3105c1fc46f1857a22ea36bcfad00c11b469ff80608d9b106482746c180723d8a34bcfc700c119be7c980608c8300ac36b424b849622ca318c10919f918962a68cd88c37078c4f6460b808e41ca1e8c42b07a117263dc80608097197c02545c78bce178c2f580570a8515be2f58ae109a604fc0c18e968aa344042f185e72452015c7824549862e4c02293c651217d13dea168060897710548c2406580ca43d21ffc4f1094a097412a809723cd0f3e181893a80cb01941e783ff00c23f4c4a443ff879e01940c280610c861f1c46e43cf80ca0ffc4dc406587fe0f3c27b894b02961a0c0329408879f0ffc0c28061079e12ea266c285119d12ee29388de8973173425c43ff87fe41bc20986d5277212ec4d18551133112ee1ff906f0876237223ec779035111b60748baa87ff149c1a3875f08da0184837843b119e0c0ca4a43cf87fe) (ReplayFast.packedGroup 6 0xb46f680270f7e0e5c6b381ed0056069c38e86e30255000e1cb80e51bda359c0f6802b004e023462c921d006638ac1d98e330a9a18943d9871d0dd2000a046cded1ace07b40158107196e30d436f86e50e2e1d3c2fa8e330a9a1904928822d10b6480a016c05317ce00b4717808d243a31640728ded1ace07b40158195103a1c740d34195884201fa046c02d1c5e2f9c6f68d6703da009c40989d1011a085c10d822910a902360168e2f17ce204c6f680270bde38e43df80271076276a016c02700a600b490e8c5917ce37b46b381ed0056023440d402d81ca2f9c6f68d6703da205c0838e2b196e01442fa8e33281e220c116802c80a72f9c6f68d6703da009c0298c59243a03cc47288e303ea0e5c0198e2b032a38bc40e871d0c4a16b47194195872e0ecc0ca41f580fe137c01385cb11d6108424f8e2f0a161e6c2fa85d90eda3c8471988f1073a3e62029cd671bda2f9c013807f017e08b40298397072238bc30e841711da0e2c42881f48723359c6f685f5032b38cc3da864080a737b45f3802700a638bc30e881311d5014e2fa81951c65010e04d83d10455009e0218c591c6e0e440298027104e2f9a013c0530086316471b8ded047e009c2a3839707ce38ac1d98e3303f610f43738cb68a8f010c62c87bb1c6d009e62c80271c6e37b411f8d6703da42ec046c71d0dd6023465b843d8216345a029c04318b238dc029839187ca38ba029c05317ce010c62c843d04ba48fc1c88e2a887b014c5f3804318b238dc6f6823f00fe142447280e907ce1f0465b8e2b087a489c8fa40538086316471b8ded047e009c07983e511ca38bc1f387c704b238ac1cb83b31c66151c0fd80530dce36642158cb700db0174390404380861fb402191f9196e00ec3d68dec808737b40219223008a370c407806c8daf1b5c6f6406d912a02ea021cbe71bda38dc6b3802b03da08f4456871d0dc6010c3f28ded00da0e5c095cc351009010e5f38e371bda359c11e81ed115a1c7c3a7871d0dc600ac05f8255012e02ec021804719a638ac1f08e2f025638e42f98e33281e36cc61a8d99080632da095cbe7047a07b4456871b0dee099c6cc802b025638847658e04849b097c6cc40bd9bda00ec087824d1dba02f46e18895812611e2126c24d1089222e2db85fe9107359c2a68be700a237b40f6802b1c56503c61a802d0dca480c3a7925110b73b8c71c48559b8604b416f8e2090a307b42f785ad1c72253441dc24d0ee11ed62a681ed107506566b3854d17ce37b40f6802b0be238e440b8e2b281e49443d887b50e2e1b8c0ca8c35045a480c9cd8cb685cf0b9c24a484d8076043c59d406d9c6e38bc1f08e2b00da1802424c2631c72098412f8cb71b32080492440b3884a02ca40ec0270dd61b8c40e80b28dcf009c04686e71869000e37180b3000601aa422cdc30be21b5a421c83918b1210631281ef10771c7c3a7883a8f6707ec3d9883ba4a217c471c483987c638ba019cc591bda03cc0198d67243a07b40ca802d0e3a000c930482d9ace156401981ac904f044c68b481d8006353240dd2471acd152e0fd82631b8616f41ce854b24a21ec43da87170dc61894a068d67196e092476848178aca43aa409c39f073638cc0368e2a901f0984402ccb7020a345a3f9c2691c711fc61f283e31c6e52b471547ed821a345a3f2c1111a2d1f8636b8dc28c6318c471047c7814a38dc12e87bb87ce1eea3e1c8ed0bc223ca3e0c3e507ce38bc1da8e2a811b023407380b28f773aec71541cb95120dd4541407f839624bc3cf807e8f27087c491407f9a2e01fc3b9c1751c4101fe6f68cb700fe231c07680e90ee501fe65b8ded1a2e061c21a807f1d0638bc3c9861d04d21fd471c826104ca0a0413e8dc31b32238c47285c31cf6160c11085ed00262b940e947ad8176025c53e4297852e41ea3d5c2671b311e7e0c28d168f2723a406589ea8f0f503c7194401895610023b9cbe728f23162392c12d06450bee2e28d0e83971c9448f877305f61e1c383843b25861d7c9dc814d125624b40e589328f0f1c1c3af8b6b277224c40a6892b125a0f3423e84e51f9e24a481e89328ef701a449847738e4a0da23b8c2631b851d8e468898300ce25423b0c93f00ce24da3aac755018e0334485475591ee032c512473d9a4e2652392cd17125e06246f688c70c3a38bc21787248c3b03dc07880f90c391c9639e87248e8b38e465b826f1b851cf606f8cb70e57031c06688ec8e4b270c47080df0f3d1c8e3db8d988e2b27041ba89c48e230dd44fd412d84be0984131812c8e1f250c1ba893e8e0f0d04710461d996e187462c470389663b1236bc2631c710af615f82bd25791b462e286908d672a340348a2a8d57261c30c898a80cb01947884697809602ac47b42419a2a090466d466f807643ca334c1e11a690d76199835c8ccb14bca51465da0861ea22eac5cd21251726703930f1c41155e025898889ef4aac3eb44e98096263a266d3e9281111e61308cb687930a0c6f64349814a2c5a166d1d11c710a562f0841901964b5a13bcec31951091632e85568487075c6b3416182860ce432d83c882a306bc10b412d9c72091465b411d8c8a0c0c334408980ae03541034065822a1f9a030c1510301012e025808900c20d1c032818f025a01a408e8161127104b60328061068e012c0c7808900d2)) (q (ReplayFast.packedGroup 6 0xd8e02592d312590c46025891e85cf266c4b889ad051f1974982423781e203dc5cb40f581ea30020f6cf1300d5066602f861a80d7139c9aa40518096231a016c04b12661ebc49a402b881e103423f84c50a35009e51285e11459000e46d8067132d00065f38ded000207dc2e440018002009c0018cb70332492471c941b0bfe042c01584171c4100ae3b88dec800700046f68be70fe603b40288003009600b42f885ef1c5e38cc1cf802b0dc61cc41478261045a466c6e14001800238e403581ec800307b40ea8ded004e2f9c001804b005a17c42f781631c5e38cc188915501f20e7c10d836705ce08dc336828f0e5e1b8400041ed9bda2f9c65b87f3196e37b407681ed1c660754001804b005a17c4717839f06c6370c1148c59281a1b8c3988545051d0d8e65b82611bd907b601685ef03d901ae6f6802d1d4a1dc2015c02d1a9a01ac62c802b196a359a0ccc36703320d8a2bac65b279913462ba84d085cf09249cd42e585ca0b9a095cf39025516462de82490ace28822afc55f10f11366223868d09b21b1a282cdb71992113c6e044d98a0a1b0c26c44d19c5a2f8c1ce8e2288f3021c99584af00820efa189c479062613422afc04b1141154e1b783710eb511e623c8c028067156c01944d1993e03ac6f24479987203c462943bb802645ca189c0f701d232c2100c5af0101020e2d585a9010507fe6068c51089e315a019cfb10c3900b601380031c6e012c0ff802d1bda00cc0ea820117ce0c4c0298c59047e03cc147872f0dc2474465b919b281a0e5c3e34313805a009c01982030bf100ce01381ff09a2009c0ff8e39006632dc76185351a1d07b671c803384d237b2016c1ff005a170c8e0402d83da00cc6f680271c7200b412e82691c4232dc11b9342805b07fc6f68e3904d200b20f6cd671c6e37b411e81ff0006012c4b1825d012e39ec001804b1ace38dc6f6823d12c609740138e3904d2388465b82371a2d00ce6b38e371bda08f40ff802709a238e401981ed129a09741348e21196e49dc11b82df06cd07b60198e371ace37b40f581ed03de381c5f38e33198a2c6c2be8363062631e471583bb07c238ba1ddc3bb20b100ce6b38e371bda08f426880030096258c12e8e371bda08f42a98003009611e42fc85fd2836182c0198cb71c562f9c076855e88f337b40f681ef0cad07fe6e18e37004e19f4337808d03fe37b41b3835f0c4a32dc0ba823718b2098c71c83e51c5e042c7e14237820a18c2046c0271c6e370c33e866f1ace08dc6f685530dae023430086df040a0d9c1af81130b2211e236fc21b0c4a0c440b18cb6811b0754001804b041217cc0468be68cfb370c001804b004e19bc33e82031932258c3128259196e1b5c20186008cfb38dc6e180030096359c11b825512c519be6e180271bda19bc92484788cdf1f846f646579c6649c45f34641a4f21d12318c05d02ea4ce220bc175277902ce059841717a5009e6cc8ded059a009c6f6462594fa37b20b6c49f02d9187697286c489b3136404f8e7a882f105c6f242cd84ca099c1668cb6811b00ac0468e2e8b2347d48ac458f8c7643ea2bac5751c4a0e7c5f0457587320e6c5f2426b995a36441358db48a9715d42a6858f23aa49022a3d4050d910a7e252829e887b16bc21580571ef9105e0778c9e82d306747be81690c560a8c30743af8026002c04243918aee15fc33e424f845a0892126d0230cf5091e329830f1e7107ee283908a83eb15dc2b085b0834f47442e184b3049d02ce0598be301e22e9a0cac2150b064bea095c66f0435041e52589d4817b0e5c1bf40b381f203b4658408d81f21cb203fc33306bd014e1238ee280670164104884c805b4b1465b4027849a370a001c003004e01fc6f6802d0ace00fc029808d1c5e187401980b3108638ac1d780bd037601f4472866d082e17fc52488ec817b00b400180271bda09244248dc2816700cc62c808d1c5e1fc4001408d800600b401f80270ace37b405985f10376023471c40b3805a009c0958dec811b08043d54053805a000c013927d244e0944715808d108500b66f68003004e01fc5b48b6d1ace00b4717803318b2487401883e31c560db491385651b9252b40208e33094e0e5c1d7854d0c4a07bc921871d0e3e38e4375874f0b6e1f140598db30b2232dc0458d990ae2067c0b185430cae3afa019cded000647e465b8027045229f2016cd671bda000c01380bd18b200b41cb83bb1c661534420402d9ace000c01380bd18b200c490e8ded295a38ac416871d0be21bac71c87c5196e098c6e186311a2d000e5f3802700fe37b4001802d18b2041c7178195034e38cc1e181fb06da43ec2538f25078e0e340fa8053006616f433641f5832a0e5c07980270ace067403f8509045a092440e8dc30e62098c1478e39025a0d1c2db85ed1a2e2b940c741a7820e38bc0d38003005a31640ca88391fc638aa0d3c0031bda009c1248dc304c617bc71c41959d760f8c7154107820e10e45f38ded000600b462c80f3004e065447287a70cd90656013812b84922112083cbe71bda00b462c802700063aec715808d1c6617c42a58e38811b17d401340538ace067444885da8067105c4ee402d9bda000c9118dc3004e0944022909f08f1000e6f68be71ace07b402980e5005a0e5c0018e2f0066316490e881d0e3a491a019cbe700a6) (ReplayFast.packedGroup 6 0x19c4944035805a00140c390f505820ca4256868503c652d401a42f9815a09fc61e414193f223ac4ed841713ed00d605f82f906ea0e14a538141006a466c3e18d1a870b19e44ee42f991d6276c0a0c0ad04fe3052002c02d000a4b0c78583c702220e1417c8141009645b419783a9067e258c2e480b118b6288c0a493a10dfa3ac47368972878f0be4016943500090e1681e80058282012c002898e81c33dcc9c48600800b00140a0802d05f2012c25690130ebe13141e3843b0baa263449e89731306261c34081491cda126c21f84750e1603842ee82bb070a10244c243c7809624f44b986a711a10be60a084ed009600b425694b307520b044c1882b105e261c4688375093602ac21182f90b56437418d86110c6619ec8958985085e149a17cc98311a2108c4c3849b06ea021c4a880671e3626142178b9d221e2fba160c02d075252cc2568435198616a418d82b50db23fa424783bf078e01046e48479070617dc7418aea800b00b40a080050ca612b418786770556184433d858b0df2012c2809013048e531c26184c5105620bc49e89871306492c0a4826d00de1df44c28eb10bca418c3d04005805a194c256830f0cee0aac280814305f2001481c940b030a44bc261851c800b00b432984ad061e19dc16082ab0282012c329830f02860be425686770c2219ec2c586f90a02091ca6380870f4249bc26184290a3210bc0029345130601bc4c240059552001455a4141805a13dc0a08a4329e513de27b89348bab12b4a59875f087616a436c848f077e46e46e493a489ef00b42ea84f71266247c587892489ef12b480984db0ca60c3c33b86111266247c27b8ef08bab00b4a5981408b934e2487d80350e7113a6955877d04d91166056828b1889050649a88c7124e00b40a092c3085e11620a0c141118d12e6308806e8283249c49a802d09721ccc499818b050a4fd40a089248973116449a446d884610644fb4459885a24aa226c76b106d0ea625f83638c6a5272173c46d173d0a3e5f88b9f07ce2fda117c3e71be905061238331095a140432994db02861be4a63830f1a8e19dc33d8d4b1c26188c155930305f249bc031842917222b2c1f38b82805b08bc195802c81b702c42ea402d81b608bc016935f02820ca44da8683051e078c2768375075225b2147c729132d00b6117832b028200b448c8141005a246c340822f01b60ca44498904845f036c025898b0283036c02581410656263c06d8141065e1a4c1474141828208bc1b1832913724d7c39482e686c708bc27480da845f050406d822f26be078c7d080db045e0ca4147cadb11fd08be0a080db045e3e8402f843b20dd08be06d804b1319050606d802d02820ca4117891d05de241a117c0db02820ca405f802d045e235c87a84bf030e237412580b108b223d2117c0db005a05042768329045e1a049aa87df0e0a2234466422f81b6190c0a08329276623fa0a0c0db009600b446840db926200b406d832b065224cc0a0872926be0d1c30d822f13c60a3c4fd422f868e19b20a0c8f311ca2abc98240db81b61d7c0a0892706c624d20a0c0db126613cc809848109061c5a06dc02d01b643d40c288c681b7036c2758141068e0ca430d8187005a08bc3948619089a27ec7a690432725113630c8fb8845f02fc47294ab1839050606d802d0282502c3378363141619744fd414180a223a206dc02d01b60cac0c38a1311e246cc32190390d0a27e40a08a0281b700b406d9047118d036e28d89f2805b08bc06d802d0b9243d41ab832b030e41bc27880e506520af40a580bf089a251c5d784b9085e298a226c4f1094a113437288fe845f036c01685c921ea0d6c0728329017e08bc055824b989a19842b9422f805a172487a832909e20af406d835b11fe02a447f80e5017e31346148c450cc208bc5598699049630da372ca9b1572158c8a940db926200b42e490f506b6061c83780e5065202fc3728435085e03946268c450cc231cc160908519f200240058b9f01b647ca330d06f0c2219849578ed51b1631ba372c0ad1245172601685c901ca0ca405f80ab183a1b9401685c906520d1c17783dc8b93172449846e5805a1724372471fa1e210bc51a8baf15211a6607280bf11fe02b463945c9805a0cac2e480ab01ca00b419480bf183a0d5c63045c9926a00b40f1802d09ca0d1c0728329017e24cc34086190d321f7c3c287a90b920f74a5c45c9815a17220acc0ab0dfa1dac0ac936928e51a9e0a48aa48b9317346398c71264a1a9a016c02d0b92262a38ecb4b0ed651ca2e4c02d131e249c0a58643165500b6348804b126a00b485787ef1f4e012c9e185c88c6f18dc39a4717924e247c0a689351f8e511c9ac82ff0522496449246eb9456012c4e546e98c9e12b466782b50cf51b9e25f8ee88dcb0cac4da441d9332268c4a488ff083a2bbc9f686fc8dc7190c58246e18b1617da36fcae5263e03240b08221249119be33789f08daf012c49a4691809624c232ec65d277519f634283228cdf27d4336c6810c3601ac3eb8f352111195e0a68b228c7b289c02589c48c6305341d14625927a1506034898a8a6714cc2a0863f05950b9e17389b68c3b1a1433c44bd9e4201aa08ec11d13d10bde25e935885530acc15482f68c1714d429b86908b930cbc49142e385c618f228dc04b1265105e9829045106d))) (q (q (ReplayFast.packedGroup 6 0x10fc7b8822d2772036c832843b0312131c290907709021b142ee8225045e1d343d4422f89da10a2112c9991346436c53c40db816213b411682250c3208bc46a89910846036a117c4bb175e234a112c41d11b905160f18f7101624ee44a08949097624fa070c02106560384002414186560b048784021806a08b4002804b00420cc441e898a804308b400280350096197c1988687207a0ea40cc822d006a0cc4002814102ca00820a0c0b109da012c81e93b9127a26144c1904706ea23449bc80cb07d90386116906f21ea129427882bd29a60d5c22c40bf800a4ee402b84ad005a1ba2033cc45045e37fa01ac005006a059405f806701c246cc87a8005277210ec08e93970a3e120426386c50bba0f5a08ec3e90009038600293b900ce00d40b2872b26e9019e0028067006a059405fc32b00431404279868719c24ee480983cf08f6120400e802120d60f5490740af828a43da036d19b0a8d019e00293b900ae019c0c4806d095a0be4374406d815e00d40b2875f087600149dc8427017e24a41eb85dd0bfe17f42c585cb00da13ac976867f0d361f7c3c287a9125901b6870892709d6038408e806d05ee1a6a08ec7df0fba1e143ca87a9023903867d789e6815f0014200803502ca1d7c00293b91266249c05780bf940e2804341814d107d02be0028035277205943af8437066210ec36d8933098e015c05f833b0d9215a40578532817f10dc26d84c7098612ac00293b900ae00d4280865b27ce4bb4057853326ca430c14d86110f4204cc2c28f1e815f0bfc15a82a1069a02bc3a983db10e9019e00293b900ae00d4179872b017e12b437486e7005a16ac3fa886f10ea21cc43180670c2902fe01a800527721cac0b280df05e61134194835b06ae02fc499814101c2145428b8225057a248c22cc4590d92151c244868f0bb611ba22cc5f1233611ba112c34703c60f7422c87a9090e1df2070c3472772015c83780e103c60f7429985690a5a08941ba8ca1180a08c464d4459918a23ba226c03502ca062a213ca0313f2105e0a6847c85e7001417984018b521ba2179c03502ca062c160cfa9098e001436a843509564ee402b835b06ae14cc3638569091e168c52e4035806a0b04279851f087600d41608e6908f60014343832f0a0213cc1798e710d26529c47f42c1806a001416083e98c9e3a643749081098e17cc36242c1806a43d400293b921e20b044e289cb1392270c4e0871509ca127430c83cd082a1ea425d806f269a1df43c1858b0bba1dd43b4876f03524eac1f480e70b96238421d85f687af24c4499892d12564d9c49442c1800a3dc449380050d2a43d449882c112650f3e34384f32026120483593870bce178c60983ce806b00d40c2891e806b00d41958927065e02fc4638693065e116447f43a9894a18ec31b4035806a001437484ad2772015c17cc809005900d60028933006a0be44df88e1065226f49dc841713850be60028f71124d0bd63ba8c7a806b24cc1a38331031624c40028035098e13c476f82c1925a0bd4492406da77627a201ac8c7000a4ee47d48035125611b44948925079a0e1ca1689670ea100d600293b900ae058476f931f0192067c2c1805d00da3b0c34691df035e1bba016d03f1e0e0ad41508f6c800b00b41d493f30582237c17c83a9000a43d40f1803506ea0e5c055844c806b001401683a921ea078c21f82f909da420420982c108f200d419494b907ae1ca42188a95146a2a4405885cd02921a0c1f743d78752001419494b9005a43d40f1843f05f213b48408413058211e401a80b107ae23ec48e891302921734200868307de24521ebc3a905f20b040169081006a1c7a1d4c3d7072e00141ab835b03120be4016834706520ea405f83dd03c61c04058915687af00141ad82c1005a330c4cd42c187ae0be41608479005a001418c832907521c040f1843f0992109c8d881492102104c27694b90162070c3998911121e1a042e683ee884f00b426493f3005a00d417c83d7000a0ca426482c109ee23d4058842689ef4fcc47c44c9800a00b41d481e305820c64380832907ae0be41a3818906ae02fc1ee80b122ae234a213c005005a43d40f1837505820c641948701017e31921f6c4270ed50f5e17c83d7000a0fb487a81e306ea02ac07282c1089b43d4016800506320ca43808c1887db0be41f6814914790fb600283d705f211e401a802d12921324211834708960dd419483dd111a43541f643d785f20b0401683d70e6611345d78990889b00b41eb8733058200d451783cd08f20b0401a8a33000a43d40f1843f05f213b427e8329297211d422643d7800a0d5c1ad82f9015613b407282c109fa11e401a802d06520ea405f81e30e0210fc49f8999175e2ff44c886fd18b610bc23a83d718b913261d481e288f30cac00242f985f200b400281c3118d0be601682f9006a11e448f8733159e24aa23cc2c112510be600280e506b60d5c0168005058224a419483a9017e248c0f187012956455a160c005005a43c41ad8cc2806b00b4a5982c1006a00b4002818721ea0c641948701017e25c446f932705f111d63419470806b00d4a59802c806b00b40028187095a51d4160803511ba1a0474c84c91e8a52d446988d52962233a01ac035000a061c19480bf1f3910a64c894b9079a087c00343c78e961c1457743859242) (ReplayFast.packedGroup 6 0x12c0a288c7125a0a1407d41218042012c499802f02420c3c86c82ab181e0702090c021009615bc492802f0042012c60784e10c9e2024495811d032224844948301078248c208ec31b21ba40fc308811c805f0084025802f126102460a5868309f20dcc83c8f510f321e6c5768eb10e8e04f4094812722620c8ca1e8091158604dc802411d892e3d42057c499150100b60d091690fb5008608e802d00420c640c085250242070419a82ab015d0486016802103020ca458c83191dd2078c08e8121004214941948b1906320894429822f12b90896194800514961a0c1128793124a2afc48f42258a4a0c64774832916320894117d05f06ae09ea112c81105960c54411412187ba04846808e6b0f2625849e9893883030ca458c83191dd2193c8db8337193a135ca0e85eb00ae417c0ce945b243e124c0c083dd090611bc2f79104824300144b5402d805a04740178331000a262c417882b12a20c3c0e0903f02420afc335818f0d51070637c846482c3058498f9249019100b6002802d131106b64b9895112c60cec58c941d037a087c93c8d78832316a436c402d835a00b44b98927127a05240a2914d130d0516327863509520fc4774873705660a840a2402d805a06b4327898d124e1384341814b0db206444c18987093e10fc1128799169634ac0e04225a462101c0e0c9850ade23420c8c635095219ca016c1ad0c9e04740c8882f105625442d08597005a3c1c53b8f6f0cd60a9c3074191835a19c415082b5105e20ac7f9414588be0db41bf800f1fe5047600281450cb60c3408e8021066a32f4363868d0d1e07042cf8191108d070619a865b22ee19ec155932c8323051432d811d066a0084363868f0d1a0c3465e86f9283a0ca42f7859f03c6064430881c110ad0646011801102620db40f18ad104060d940f483dd24222aca08ec191023906fe31a84a9086506b6017898a828b00140a281ad004226c486e8611062e3ba40f184e7065200143418f4d0fae1d1c497944112d506b60028989028b064418b80211dd2078c0d68611028a06fc4a4914112fd06fe18b8ee91e32078a0a2c191004206b430883171dd2193c0a291b7066e19fc0df94052359070633f8e8a837f078c26e849916a225ba0d6c19121ba00820c8c331028b0ca44938329005e26340d78329028a262c18d898702b339ac08ac1150f350516194898b0c6a193c18d8ed3035e0ca40a5868309c605043cc879b0e8e3c047908bfd20962a9c34d4141a75a127c4c1413b800a04ea08fc005125d00be08f8005005e04ee025892e809f129c027412182c21b7c98f80c915ca100c8e88190823f197c010802f023b00144c4404f80fa2e842d68e9302a100be027802f0a35013e017865f00422632017c04f005e197c010804b023e247a027d3b50f4a3e9c3cd8f21005e197c0108005285a4eec19880770672050c0b0865b0552023c0279436811f012c496404fa76a1e947d38c0f033e012c0278fe5124101de0258924805f197c010802f124d013e32d8339035e0c34760807721b20a6414d92dd263e3b7c06491d10d3e131c98d8256805f4ed43cc879b1e023c843a38f85024213e427093b50f3205143cd8f012096052c0af802f0e8e1cec78486170c261a0c05f8f850cbe008408e896309420b443228327287a0c8c14985b5011e504c37a86f70a521b3c38d857103820e24027813b028206b40e9878912a206bc584414586d6110423a411f8b2a047a0a0c645060a06fc16c413d887e139c369411d845a008419840db82ca5222010c3290042248c06d80210652247c19b806d2359036e0108005125e24c4499814d276a3a1c3cc402186520014010811d12de25b406d89390306327434a8317027a258206dc0db12d504761778021065204744a48183066e05f208ec2ef000a26c44da84a120f21e647588f6712fe196c19a87470d8e19fca2040dba76a3e149a78aec817f4edc9da402186520014010896f12d625b446684a11a5500862768005016202fc4d789b511b634ac0a5868309f210942e68463093e4e841f789970dfa00844d040bf89da001417789b111ba00d6250842514c1008623a83cb0355001601080350096001405f832901b61b9c1ee811c81b7008405f8329000a3dc49dc80350282036c5318a1f14be10545d787fd1209036e01080bf065223fc00293b900ae00d406d81e320de43d425284f126be12fca698357049650243ba80ab1202240c3fd910b0ad2177424440db804202fc194803511fe1864225804b07ba52e488d87a8817f008400293b9006a012c4b1832f01b61ba437380bf0b1616a44538897113622741c38375082a126c0a5868305761d941d040db806a012c06d898a81c31df43d440db800a4ee401a804b01b6066436a875f0d9626144c188d105ea056206dc035009600844b1832f09da00149dc843f089612744c689850d5613ec1e6868308ea1bf43be87d708a21a741f38bfc804300149dc802101c2078c06d84ad0dd202fca3d858b0b5220c425c883481b700d4112814901b6008407081e3087e0cac05884ed000a4ee40a089a1136a05144cb4225800a00847b88225102202fa112c0db004200d407081e3087e0cac0028f71016213b49dc814b147e050451b8a31028b1a0c2e6841507dd036e010803501c2078c19580050cbe05040a2814909fe)) (q (ReplayFast.packedGroup 6 0x138405f41dd83ba152a15ec03524310aee01a92d4856b00d435a4157a66a055a159c5531cdd0a7e278829e855700d452a42a9806a1ae2153c03527d50a8600283668527078c31e427b806a1c2213cc0051701095e01a8f9e847700d41644235806a0b3a0fbc035058d070601a82c4835b00d45b641a5a31a0b720c8c0351005060600285de8043008495b4161800a38820a2c7e71e023edc790814482bf052c39241458d0200d40a5943d1de2328c19182910c22172c10e8b20827b42a446d413b806a37b2094c0352905047e01a8522815f00d468b406d9f9200d60028035125e001401a80210656155a01bccdd067601b201ac035015e00dc34884a1023e1d647b093d0823f50b403b4037804200dc01a804b065e051426f812920021e947d3811e8253126449640af804200dc01a804b065e0cac002905519ba063c3c98d00806f00dc010803500960cbc491813b126900de01b80af006a012c010832f04fa278201bc0af006a0084197804b006e24c2057c021006a04a4a2f832f009602bc09e8287124504f60258920815f012c349834f0ea202bc79a844b08ba53b415986d720d23c444344129804240c424b84df20021e947d38035065e047e02593dd124502be3a887591e6a3d847358a0b1e2227a201bc04b069e1d443a384a11df23a8401789e2806b00841958927023e052c01b84e300420cac19789630162057c37e8f011d621e6c49e8129006a008419582470df202ba094cf6712e5047e01b8021065600140c7893d205e263c6078625004200dc195832f0c5e517c0e081ac815f138c057850b25f210844844037823e00dc0a5802106560cbc4b1898f131600d436084a1158e261208fc03700420cac19789630c5e517c4c7816122022c6491487370cb21774433827912e500d627188d1006a262a01bc68500420cac197864d12c50086010811f006e26e2093c6852881047e08f804b006e24ca08fc037131a00dc194896f00cb24cc342864c806f01940028021006e26ca032c11f00ca00dc0c84065824e019401b8329000a25ac002892f029613bc340800515aa04a448b4127865200dc002896b024e019401b80050302283409e89c6830300140a58ad5135d049e1948037000a25ac01b8005125e00dc09f81830d02049a09fc30b29c104de43d804b114504a61e3944080cb019408fc037023d01960258037000a0194094898880cb08b4198806509de4aac37e87d717fa328c11f813682530014194896a80cb00dc002822d066204a44a2813f0632001403290dd0cea06042d48357010e38346f78bed03ee2562032c319000a0afc032897a83030c641168efd046904fe18c800502860ccc8bd944905560a9c86e808714ea2562094c22d066200dc0028129128904de2e78dee82531a040c18181024f00140a5944115ee3edc3f3923b0d7629c42ee813e80f327340258a2c806f008401b86d70042049c01bc03709c23d0c18884e100f200dc7a1893c824f01e44c74037806e008436b803700f204a201bc03709c2049c7cb8690824f01e409b8037824e08ec270803700961a0c46381a51476249211dc12700f2249c3ec88d0824f049c34184e1047600dc17f804b034a24948a48301093e24849df89290b564f8a0d2c04b100e202c79484e102b2328c2a782ff1162197c16886531e7224a424f93ad1fa21e643ce84730c8e192479a87670d7616cc3c884210e861ec418481a503ee0e9a11dc0790d061384493814b047625cca36815920fa057c1f28ca28477249c1688653061e3ce40a0879915da10fc34184e109f23cd423a86bb24760f2c2ee8ae1130901e60938329004225c4854823b06b6049c1a3832907ba095c19486f900f108ee0938329004208ec4b884e11e8624e211dc1270652008411d897084af0ca44b6423b824e08ec19490a912d908ee0c08319065208ec0f180798c6a12a486e86750de201e211dc329093245244b0423595ae481a117c22d045e1e9c5598ac5241508be11a823b158107362c185fe824f049c010817c80c34b14030822282fb1a0c4498934824f08b4093833082b31f5c40c87de824f05640be822f029640b4270893b1e221f9c7808fb71e4219f40938ca282fb05640be89251e221f9c79093d50c22073409d8930839b249411683191dfa19d486e8597039a24840de82791b360d5c56b424b8f9a236a112d189276505f60ac868309c2052c0be8225047351b4577422595ee233a0bec14b0306510457b8fb70fce523c91d85dd027e25da0acc15909c23d0c48f868304721be40f1824b1cd505660ac817d03060d5c5664159829605f40c1814306ae1a0c2708159027651b49b088da82b30c2c37c944903c60a9c0ac417d84ae05f411284e11e8604ec4e4425782fa089411cd02d0471092e594879884732b6c4a3417d866608b40be422589c2091c0c086f903c608947a18511138108be2708f43123d089624c868309c251043a58fb70e8e3d843f387d70a161aec65184130bba172c2fe4191800a155a0c0c31929bd04f632186308277190c1d184b71f2d04de854898a825300844c7412784722ff2090c18f1a3100be25b84b525e90086017813b004103ee18d86330b4d00be010804b005e03ec499804b02421be429281c10c223c644964121828a012c48f8925228224b207dc021024200bc025893309c2) (q (ReplayFast.packedGroup 6 0xa0c6c487b724f249dc6d68e0104de32a2155c2b72579076e15e82ab03b619a215fcbfb17e2113c5d642bd85562ef40eb8bc485572f6c0ed8d50853749cc54742898bc22ce208ec11d0006252408e829b0512128483c87991d624e7a14dc4e305121f4c08e82a913710a2613d89b5023b0a2401a93b50f363c045fe84f90f321a0c08e80be85130a24001827b128d0a2601a81490006138c28484f90d06345c0008b67031a044c0868e2f18b20f941ec91ae84f7088c125c27b205e092c4dc427b8512092e12580910006142401a8635063243740008e070cea292c58d8ded04af077c6cc424b8d06052c04884a909c613e478186110dfe15cc7a887df08c63d843c683d90a1d08ee185823a844751f4048415f860a0b72048c7d90121049e31781b8812302442848003007208e2048c15f024e078c111809084730634057422383c60aa473587991d623d9c13d415f82be00e411c415f84ae049e18c812703c6000c28482ab0446057c292824b20bd05b60b689988497052c24c914d0495057e09381e30a12000c1118091829612648a6902f1372216442e8090824f000c0f181270a4a0c6401a85090556417c19a815f04460a220afce6b0f321d1c341815f1bd9049e0018509024e088e01c818d19d9049e18c8499000639ac3cc879b0e8e3c04790812704462522093c0031272049c4a542898006252213dc97f1f0a25f212bc1e3000625240018f85128d092e19a8821104a02444bf423980062322111c03509c60b1c28641b9834606740fb419795ba097206ac0d51ed5057629b87f90579056602280ba828352ac62c407582260efa001c159000600d4025882b105e050436e8003009601d44c58509032e1ee43ce879503260504349815d12e61914250882b02b206e4116805f04464a7c13d8d230c22189c0b786631e96171c3cb8d24844705042ec81b8832f0504001804b105e20ac0ac8075037200d42ec86dd00be04a494f86110c4e05bc2e38983087217f20aec14120aa056603a800309c6012c4c58f97131d0506001804b131a000c025807513161ee40dc8683000600d427184f90f321e6c7808f210d362ff41f383df02822d6415f407580ea4ad40dc41418b96029428484f907ca0f7c15f8afd16ba064c21c9376823b2d9c1ef82be80eb000c025898d0282012c0018973105e20ac01a8781131e047468b8e2112a205d40de872300e90506001804b131a012c001882f032e263c329830f0d06052c271815928da1bfc79c815d0c2205040928799239a08ea0dcc04b0006258c01a9203250e509a0cbc30f06721be4155905e822b29a488040758c822a72032c68704ad000e0018317006a01940d78075007246848ce811f012e282203ac003006a0c5c0be81151372045400180650372088c0d78317006a520c2d58b1f252e01d429a8651040204ac005822b032d019601a8003062e05f4032803928be047c271824b047247144b8423989c63e5c11c4065822a25bc01a8003062e05f403289b8837300d4001831702fa04544dc8333054e088a054c29b165d000e05480030372433408f85d905124ad401c895f11be26dc4c08283037a0c1467182cd06b235f2166d29f006a510c6c082b90f6e46720dcc0030152045409481b884ab00d418c9482837326e44298857066e15a2094c0350a5a06e4080c5d72385000e0548101023e4a7c31d81e3087e4ad409486b70a0e138c12592b50a124a7c31d86030d6e138c27c814b0d0a3e5c179884b109e256c0de828300064be4233879913421e2c1e584048007021c2588003156a4cdc5df410184aa0ccc09480a9022a138c4ae88dd044625fc34282830632192c94e8175084a119c4d181010f7a45444cc81e30b523e22080c7990f4a3cd437986bf020217747f08998851349e494085f884ab02a408a86670447138c7cb89b4825302a45968039022a138c4bf895d02520bfc18c89b509421f547ea84130b1617fc93c83548153045405482d10152045401a82d9051209541114289a61a295a054c289063202a480a896c85935134703428985920454166828885bb0a0c6ef42d98072088e10f80011b865054111428985120b464b790cd12e10a2601a82d1219a00e403f895f11be0a244c042d1806a0b3c4dc42c9859204541668337006a26dc4dc8ced258e18bc53481750f4e1d12166c2c90666045427180a912de258401c907d084a2332054c115006a019401c80a9261a232a054c0a90ba2000211cc6b70d0a08e2164c03506bd0b1e16386fe8583184416c4255866e0b0208ac115044b0c2c18b8035000237b4939812d1b320b346e14115806a04540bec33706bd04f601a81af04aa539404b85ad23924a5a08ac7d9027a0b7427182c905e6045427182250f9a05f44b84225936e08944b642c985ba00d486e94830c22237c0ac86fe8497233c12588de827b0b7401a82d106660d74153813d05ea04560d781150d06138c4db815928da0b2217ac683064208e627189b7047225b216ec035059e1f6416e42f393023e5c4be42ef8d06051485642dd823e00d4283948311be232c4679149037a125c1f542c7858e184409282d9852208ea09ec13d11bd0b3e19b8e20859700d471042c997fa1a0c34d80a516290b1e0a58bfd0d061a6c1a48324822b04543dc42c5810e0002160c1831a250afe2778474817f) (ReplayFast.packedGroup 6 0xc2c01a84e10a12063497f814681f71a041fc40d58002248a03ac0750789020e75c845a801b1a4c08e40018106003401c81451362020c0a282250002035437c917b0e0200d439e8e2a81ab003401c81450106000450c80d5044a0c244d74001801a048c12a80350106051401c80fb0001048e06a8083028a0034112812b193a0bbc091412b8106051406a8225128a25ec4d782f31cda0b0c52540fb844a00d40068367035e16ac07d929681ab05144978083801a00e404180031266020c0068225193a051412a84e101aa000c091893103ca1f5206ac083001a08940c1806d02ba020c0068225193a060c0368003028a0954091812b126224843408643060a0352041c00d00720474041415b9292436c0b640838106056a07dc19524d5020e27080fb0106286437c81078122051a041c00d007204742708925028e03eca3e808303c503ee083800d007203ea083c00d007204740838a1905ee42a400680391432047449a4107801a00e408e8925020e24c20aec04f1ea9056e00680391265020e0418e6a8003089445a8e07000237b49398256828f247c7a18934828b00341128748820f4ed4041c7991d623d9c48f403d91020244461400d801a4ad4041800d020e3f2c0a28187007a056c4a38931136e031c0a491230d0a39e438984770fde427435d85d9028e26820adc03d11b5051e2ee9422807b00340a2803d035e060201ec00d065a089408381450106061c7e581470bb240f414f86ad010e184499e803d02b645c44af415b850643846ef8bdb1bea07f4a289326828f13cc46488df1196419c32184691cf249b49be88d30b1a1304a284145820e051c00682250666510a083c083028a041c0ad81871275056e083814702572494001897a824726cc0018934820f041c095800d0106061c091412b81060634095813d935e000c498412b810606340a2815b020e003419682250bb21ab40af815d12b206bca72813d02550576001893504de137431d81e282b7232446c81578006231a083c00d0d0e09e4083414582ca00341968225028a0d141af4147831a020a0a2c083001a1a1c0b282790319048e11283452885020e57a800c80ff0cd4190403d810e23240f3893680434e2c17380ed01e6302a00ac3e12639003603f800d002a531c0414015801a01fc11280830542061c9658345035e0894a3e8015057648540ae400da4b601fc1128083001a4b2c0108443094a13c483781571f5210bc76c82ad25c1008601a8101035e00f4010932502450036041807f001a0512041c08302b624ca07dc11d1265020e03f822501f6001404184a509e206bc837815707fe17d414e412f8e0608aa041c12f01f6001403f8225035e020ca63803d264a04a40108123a42e08ac731403d846a07dc09182ed05d60ba401e8bd0825f03ec03f8147001b41bc006812f02af41bc27881af000a3ea41ff85f50a91003627884a5035e089415d90fd0c0a00348398157252d051e03f81af01f60014112929d06be061c0a28147242a0d140aec2250c9e452c2d790b6828f089494e8187000a0d7c0d782bb068a00560068015044a193c100914a828b01fc0d7822502ba4bec0c89215229616b485b412ba8f22a8a08fc49d05b103ee07d807f035e08940958125023d04ae1698889052218440fb411f838208d43088291028d03ee03f8225020e00d40d781450b5643b49fb80fb252e085431a805903c604ac83d811f031904ae11290ed0c2216ac00785f90bfe172c2e98413087a05f443d815302560eec910417d89ce45443cd85931e423b3484b8710828b24bc1668107844a00d494e817d031901fe03f895d047201fc0578107030e24dc2e088ca820f08e403f82770472041c03f814522f6047401a88fd142e031c15e8000828b08e40838a1900fe047417a8a4e820f01fc0578107030e24840a280052772037c4658a15196d0af617c8cb6820f01fc11c827700fe041a13bc00312b108e603f892083cf1c3c3b0828317a901fe01a83c900fd020e112835e80ff02bc041818700fe08940f388df119223745dd92ab024a1f5ca2382c10dfd079e35c8083044a0f2418a88ce810701fc11c80031bda0a0c46c407f815e089415e81e700fe061c13b84ad22d6330c37c8d4b0c22078c1678083123d0b3e47088f309d223aa13bc187118e24cc49a891f0cae24c203fc0af044a079c03f818c84df3e5c49840838506031c13b808283cf249413788c681070a0c0638ddf1b1232a480781e725de2f6c6fe805501050af650c8225059e3dc400793b90a4a0af4256903e857b0af4191815f12490b3e05782cf03190c8e47088e711de0c1467742ef85de26ba190c00506c10516112895d129e257c27781451f190c560028501037a381c6cc8b69060a4cdc25688da861326cc17789b085eb0894184811d14a223f417a8b2514a50c264e989d52152275a17cd417268d0bde4e4926514210bd650d89bb05de2872083c8b5023a041a177c4ef05dd0bce0a482dd8c8a1cfa16cc6430c324f1484442d19b9e37e412f8d9e8363137c8c541018a5a06c4080426f837a09ba0adc11d136104ce01a800b036e02dc1bc40d5894224d485789ff0fd216347bf892902b61f3c495813301a90b3649a90a912610a7e81e85d9053e0ffa163c0051a2d003e00e800f01760fca15ec0df11de2724063931684df))))) (q (q (q (ReplayFast.packedGroup 6 0x54c03042958db60182110c22100c10a46116909e851b08b4523420d845a0832138c22d04e109ee116928684f308b475e4195832a018213bc22d273509be116940484bb09e4030425ba6a2018212cc22d0f4d095e94f806084ab08b493e4253845a4a12128c22d1d69092e11690a0849308b475b423d84a201820dbc1b700c108ee1248060835f06bc03041bb845a06ea11cc5d300c108c611685da818308b4060422784ba0182112c5d700c1088e1298060816b02d403040b7816e0182103d1250a31080620c829508e62ab20ffc32b000208042b581bb00164a0c03081ff1d7a28e20ffc32b000208042b5928303fd080600082010ace06ec0058ebd1d720124569832b03c60004030821f0a09080619586ac83ff2adc03f41fd960e332c0ff82311992113c6db41fb999607fc11f8cd11c4e113c71a41e79a2a336c11e8d04805b170c09b400d801a00b2019c00d006505a6006816883cb003457941c7801a0a320e1c00d06a5054e00681528373003426a41ab801a15a20cac00d260506460068ff8830f003436e4183801a18e20bec00d0af105ee00682b482ef00340bd4171801a1d5a0b7c00d207d059e006862a82bf0034783415b801a3ec20a3c00d1d4d051600687da826f00342a14025801a0092095c189058d04762739372822b00048ae40b98002071c03040b1801a12540fd81711d190226639877718c902060028f5e807300e400cc0191055015e2ec8060807b4674030403980962022011c65b033e068c19c814305f9007e0d0819d07e6467c0304019806a00043a040158c960a52008c0010f4d0036006801502be015c9bf80110072036c0088089002a00e40bb4011806a004429e801f04550046008801f0176051c0008a3900c100560a380150002018429e85310bb6484400c88c110f617340588c70803300341b680050c3e045200ac11d1019003601e8057002a10bc44285dd277202e4006804b01020044011801f003221f4438888101fe21da05cc0b9001b003409588a90002018400a800500ae004429e8531026e10c40c48553110a427c75a85db295104de006812b1152000400a800500ae0dc429e836f0a6210bc52d85db252a01fa095c12b0102066430c884e81ff42e43bf87a8807b015c00a842f110a154c1b6853126de3fdc8fc85ef18910056006808100ae0dc401e80ff002a22a4452889f0c3205bc44c81ab02890056025800d10fe057c0258015026e03fc0ad84a1110a104c285879b1e424e0a00ac0570bd6003404085dd02be012c07f815b0a7e14c431f836d026e220472b80151a6102e602580b882bf0204427415b801a137427088bc826f003404080110046007c00c887f10fa186443b412b8102003429f85310c7e00d471d40ff807a04da06cc0351c6d00f601e880c8173003443f403d806a00340488081117e059c29f85310c7e38ea006c08102b60034025803d117e0244452403d801a012c0ad803d02be02e409b888711561ee40a487991d6211c40b5812b018a081a05cc03d00720004008853d003e02e406c400d82b600f40af80810022008c00f8019110221f443b886110f603fc006914510d503fe6b987f7010221f40348f330bba221408580fe82ef221c025886082b713cc01e815a82db3e9c7f2403d82be004400f81470002078c0b6803d011202e40bb8003006a2004000838100c105de43d800d10d61fdc21287e322a105b60a3805709e6061c8b1415f828e433429240d9844e03620adc057085e2ecc832814681b3015c1b8836f01b10516455886d1152000c8168886810302040a281c3028d05160408c0f10be211c0a28081011253c440a880d105e0034816803902b5057695a8060810302040a3c82f028b012c406413f87322faa095c7f700961ffa040c0010022007c05c805706e214f41b78227010203665d980d9027e1042040c2a70a7a000400f8227002202e403085390a62006419981d3025604fc2a9916502ea020495381bb182104fe2f8812482570004008801f0172018402b850306e21114298801901fe331c0bb8081254e06ec095813f0d4611ba09fc01f235104ae29e8531006a176c08a4125806a01fa08ac53d003e089c035407f95e20964030406b84b634ec030c06b1246012c4b1806104460244254844300fe0db4125862d09ea00d418c8a59258e442420d81b9091a16ec7be407f80c2248c025896300d6024491b827a80db00d4317811480d701ac4b5406192da01ac4b5892300c2000c350893880c301844b0406b806a248c025806b07ba345a030c92302560184025807f12c601b449c40618256248c025806100ff01ac1ee4061924604ac47f804b12c60c2c03f812511fe018430c86ff0fae4aac4b841258096258c53592ab1776511c3eb81248257248c0258963001a25aa092c6ff024a0a44308823a8247131c7d441078ee632da06ac68115590186030806b80d603544b1935f119901ae035893901aa53044b140d58096248a035c923099a23fa030c1e312c6012c4ef400d801a00e403581430666000c000879300c2371a035c0350a122cc2006c11d126601ac09f800c80d70aa4083400d80d6003404880d480d71a0c091800d03c639ac3cd8f21006a0244035812a824700d4091833322f646fc1624107801a1384083412ba38a23ba006c2a90df200341664123801a) (ReplayFast.packedGroup 6 0x13ec9b883cd0f1d034e0698bf31c7a0e7472140d381a62fa41cf8e3e81a70e6c09f40cf84160a7204ec22b1cf646aa048cc4707c607447084025812206d404e80cf02ea0092067c19d0355024601a8091063616ac2f39209038d02760d781b3006a151404e819d019e083451c40cfa0f60ce40a18144813b06bc2a2806d806a2a72012c31b06fa193c002850701a6033c8e88163034a06740d9802502ee01b4224814f0d86434404e41a5863600d410981030445064619c81b8831b0aec493414d829605344df41898672050c16340d982fa08fc06c417d806a316204fc09f1d5505ce11b808282df0114150416182b61b120abc4af0ce64c240b3414188761802093c2fd0123170c2db808c80ff24ac490891f124e03341408ef6800b00e400284ad02de01fc18c80830c9e10eca5993cb213501fe187816e800b024409380051ee220ac25680e502de0c6c11b808702c1001607293b900fe1d5406f8005196d01fe07280050002004414f94a100fd049e07293b90c9e12b400287371f523ce482684c3098e3bcc87f835922b2179c2f1818b02e63b7c0d2816703422a72048d3b9095a001404884351f52413426184c701ca3bcc8ac864f0b520d1c0c581731dbe0694300831304522a72048d3b90c9e12b40028141024e02420a0c64f2909049e0728d47050a37846f19159193e032c0c84091800a4ea2041c141000200d404188dd0022173471b40838282020c46f8687006a024446c84f300221ac2048c08311be019404888c68107049c4638083119205f481788d91e16055a093c8c700962344041817d031a049c0abcadb11b5020e0ab88d900a22344a22808311b505f6000814180a22342093c17d0632049a095c18b236a063a08ac03516d1023e0f1808f130d00460088001006a28e40008101806a1efa024c567009206ea05ccc2304f650a2041c141000a0d9c080865f000204aca50800503fa020c05c4101828243d415c865f000200140c493250202023408a8240820304049884189800200147de94a10312088a041c001068e0014041819921f60c5c0ff82b703f609be2de85670461020e00084a509e20c5c04141fd800a088c03f8567057207f42788fa90e6907f61118001068e066487d82b703f909262ad85fe831313cc000800504e105060c48001294200140a040c3849209bc061922e8173000412c80b8860b10e47974279885e41bc035419180960d1c0c8827885fb470404642f98c1a1b42016c1a10059068e0d18609026d05a6278829281cf14bc0b440d589da1c72040c65509b1001e277800680d7039c0b2804b05ea01ac4968809125224ac2118081070e0354499406b81ce0594025800500d50bd607381650096001417a806b885e010c496892906ea108c1fe8e4d014a4e2403542239472088a17ac2f101ce059402589290dc624c2178c04b1255039e02582f101ce24aa035d0fb00d50bc6216816481cf43c40b280e5068e062c7d484c51cfe03148788005020d020624d8375095a431c040842f0c2209b43c1876901ce4eac49540e792561e0c3b7877d0eea0dd4272937901ce06a20b2c04b118e0594a5986b7000a0d1c3834165800a0594028879f062106461ba89fc82cb01443488165009610ec837892d0d6e0d1c0028191207a4cf44948375068239020c8c04b125a4b4c4994081895a001404086ad1fd21a240c842279846089a13cca7f009627da11bc0e50ec6012c1c241dd931e26144c186810c860bc20e6c6c30bfd05860028be681f315f40e640ef898a473a070c0ef17e608dc07c404383ba010c9bf80e11d4a10bc7b9816118910776070809b085e077412882790bed077621781dd05e708ec30041dd82c2038400282a6834f0c1c4984043808603820b0c0e102c2026c76781050e66012c1a382f481c30384124842f0a8a1032070d3b902c20774179838b034e10bc17785dd20de038207cc0f917490776217909b098a0bcc32f839302c20d1c9dc82f9298e16aca578343269208ec11481dc85f3012c17c828112410be61a383411bdd0bde21782ee85eb1dec48f42f3885e12cc20540e1809624d448f8933126224a44968f5701c1069e21793b9218e0bbc23f85e9034d05862178161218e11fc85e8d0f0816134c124825c82c30bcc39982f502ea058217ac51b085e0bcc84d84c52072012c9dc840d0bba231c02589350d020dda179c04b126240e402588c70a361ebc9dc86d681eb012c9c040ef81de03d208ec11d0c350bbe207840d08fe457a11bc23715762fca176c9f100062a2a175cc1d1a4608fc6864237957608da016c57700590b9e31a873685b329b400189e485a709dc08b41dd9ada077472442cf872e02120eecd9b03ba3182161c8d7084a106454b40fb93ea27cc4f780fb13d503e607880eb173103be07782c281eb301c07c80f4806717bc01942cd8e323992163c65b05f90b1627d846a85872aec60380e7187d08ce70f8db504663782160c0351c710af610786008577000c4c442b582ea06aa08ec9f113e604744fa42ad806a28e2154c563046108b6116915c820308b43324083845a020a030c10100c1003e0078060826704cc03042a7a34a01820cbc19700c100060008060854308b487141298252018201bc22d006d0a7e1168b18809f013c030429d845a3b6a0a8c15100c106060c0806082a7)) (q (ReplayFast.packedGroup 6 0x3bc01d842f044a52840868521018211fc06840d5885e0354074822520de3fdc0a383bb0bfe39ec111414781d20894217906f1fee035401f808321a60c4a074c42f01d2059c0ce85ff0b6e17a40a381830461059e074818d0b6e059c111418d885e17fa074c5670419035606a8567041a089206ac42f20de37242e593b91fee0d94074819d0bfe16dc2f48137030608c40c6804b00d603545088a0b1ca202a20c6c42f0bfe17a42ee818c8307067434484f303060cb20c6c19d026e10bc83793b902ea426c25684c701cd062611d816782f608c2074c42f20de3fdc6e485cb277203a408482f70432007c11185dd0b6e010c0bd823102ea054c25681670ce505fe000893c82f7096402b4175833201c4000815d131a190c30c84e70d024ac4864415d8002263a074c42f01d20d92077c42f02ba040c086852101de147a0aec42f20de3fdca3c414b8c7605da09ec2c900e104b61e1836481d3348468f83991a39035613c8005126902a60d7836080e31a4403840a7822e0b5c111409d801a3ea42638ede80e300044c5406983e60d82012c001001a1d7c000800d00d2062c032800506ca017c04e8001087600144c5882b004a05ec4c64025882a0e1c30c802500e1027600093b9130901a69dc8065000a00341b280691f7a4e5c21d805f0902147c26386c50bba027400080050a8102760008a29144a20a49a6406980024ee40328005001a0d940348a290d2e289451381c7097628aa034c00101064ee4032836500d22a1405583751a3a443c60e406986ca019404184ed011e02ac36683750ed64de201cc00100d100969a6858b2455008e000818a801f00043af400d804600340028365277200942768039013a129427886cb21ea020c0f1856302760744074800f056a036204ec001130a1a0c0a5805f00020c4420a8b4b06ea06d43be80d508761ea448640398002008c01c898c80a300044c6402580ca008e011804b124a0ce41654023804600e428d4023801a008c0c28051050a04ea011c0250606191400687cb21ea023a006c00d059603640ba80ae801b003409d812d04d2099410982c1052e07a2006c14300460ce40c8813d013a0034186815c813b0d8432d83390286029c05481db010e0ebc04e8223020604340bf40a9814e008c0c880a925b215f487382fc815302a419c832a814f02a401181910672062419592d9014e15f42b0813683130b54151818881530d940118191027a162c2c68361001b0c3486c800d055e0b22006c02302860ce418680a9048a196c9b590d9053200341a48187835e0654046415d8152070a08dc001031901960008926807300e482381c68073000482a86870d2601940ae82ed00720b6487f83590a8a087ca2f831d06c1019682a806506660d940c3800309be0c941ba861b13d2191418184210362004408d86110b1a0cd40bb825706c2082c106418780020d942af8187066606dc0e58324836f00042af818700960d7c502415f836e079a012c6910372057c012836986c20a7e140813a82bf1a4414f800502ba012c497836505e2138487f868d0cfe48c43cd8f210d36172c2fc81f102bd0a7e2b781b983721a420aec15d0d210036006800b01390576025893302ba06ce14f81b2867b000419e436586ca00044c141c789e6071c12d4367836a05f41f1832486cb012c49441938002064a1b0c0011242012c4a8435f86ea0c9218fc001063d0cc62fa835a85770b7c15d839b06450c260fd830903de0cc21aecda3073a3672079c13b01e605f21adc325029e0e6c0da41b9800a00040dc434580020d121acc0570aa205da1abc7370bce178c0b3435580022a1a1a9c00106810d3e156825902890cee000833a869b383c70a83e7188d0d2610680b8868f09641564035806a13421a2c03506d107c601a81f0868700d49e740b3806a02ca19bc0350f0d08ce01a823284b700d412d403d806a00f2007c035001d007e01a801e820f00d40834061806a0182153c035054d065e01a8196859300d41644313806a0c4a135c03504d504b601a812c830f00d40c34335806a503a199c03526790bf601a82fc844700d41114331806a34b2197c0351b290cb601a86ae865700d470e4329806a313a193c035195d0c9601a8e2a864700d46f14321806a364a18dc0350d610c6601a8e28862f00d47184315806a3592188c03516cd0c2e01a8de6861300d46bf42e9806a351216fc0351bc90b3601a8b9a858f00d468242bf806a30e215dc03517a50a8601a8cb284ff00d46564271806a300a124c0351b69090e01a8da881b300d465b4011806a381a000c0350022000464c827b01b1090601a855c847f00d43a241a7924e012c0d3408d806a023211bc03528cd089e16f82e90381084e01a8dc2841b00d43e841ff827600d40a781e11b3107f601a82431bd907ee01a92131bce075c6b041e9806a3662093c035024d079e01a822683c74ee40f180352036316404181250e4201545f380f31bd9078e01a8cb7010600d46f680e9806a03b407480f117ce3164717843528f1074613f8082838f00d4a50801f02f506ee118843b049106e60c980ae836b00d471741b3806a480a0d2c035193105de01a86ac817300d405c4163806a079a0a7c03517cd051601a80d8811307a415f80f3011100c601882cc805b18042fe82210059036606c8dec827f) (q (ReplayFast.packedGroup 6 0x2ea2043c087175502861ae8bc4813337c41ce8df6812b02a405c80bb008e205c2b29291094e0a34060809501320284073848b071a0eb40568ae90165039e05480b90176528440b9291094e02845d088b704a60832050c0a9017202ec40b8439014102ee07380b9015201ec1b2843901760d22073d4a10151035e08d817e817700d48d18252817302a41a49223034902a605481448167222c11840ad898e16e40b882a881530ab405680a9016610e41b283491d7601ea059c11704a217fa056c0a904ee17d408b40a9810603cc05682cc8143020c09d814f069203b40b780d881270ae4155409184de08ea043c2a1073a0c9a042c58d00e102060fd8309065d01fe16f830b07320c8a03dc331066d00d61e1803480eb10e41b2405b87160d92027c1fd03d1010e2558364807741d41b2402f801a502c017811a806f16a439b864f095e33d41ab863302ae14d40f2402f80ee0b2c0178043006e0d840cf875c806f00ec1ab8071060600dc021c1290266468c0278382807710e418285ff00e216b4181803786c20c7c9ed402fa81610e4017807d0496070c08b827b043e09f4121402f806e0d84143830100960d2c3a887590e4e1d1c7b081b300e2128410f81bd005e09cc13a850b018a0fdc1fd892a806f012ca05892e80672a8401980eb01ee32a2019c41f197d001e015843b006e11fc02d8521007600cc00382b10762050201dc43b0056001440f85ff060a0e52003c43b006e11fc2908185218e41bc02d8485091e124410e802b0a0200cc15885ef00fa0d84031859103e60bfc003804b00fd001e0038064806f10ec01b803b045217f201dc037007610ec2fe85bd0876343c08c403b806e10ec01d83050bfa17fc2de85ab075e08aa01dc0370067061421d80e5034241bc2fe85ff0b9616f42c5855b0076015c0218033035608ac1d781230345010e038802b008a06640ba80430c320d52022c04b02ca24d2021c02b00e206640ba849d02ba13949738354807710ec2fe85bd02f606ea01bc03b030a010c01b843b008600ec0c289d900890156048834c808b41bc2f385c3005602840d085010456004c0059217008a06ac09b815b07060cec22380810a26015499082e1038206246244007833210fc0c1805109f60f340034045844a088414a896503cd010e01d81850b8600ac2f6822b049e0d4c00585770a56177421d906f15320e0c2e58057008a144c03a83af0722010a02ac501040d0116837909b1f52010e0438174807710ec4ec91d1023100ae21793b90076011402a807b0106023402181e7020600ac08685dd0e6632e40388085081613140f1408580e23acc81c838b06ca06e401c8079052606c40ee826c80f7039402a8045007601eca0a91c903cd01ee042836501ca0154022803b00f602e40cb4085872e039402a8045007651e40f3405580aa00ec02285e505f9015602a808506ca0f446878fe0810b015404980a926fe10bc84d8043033201c401d93b902ba190c02884eb0c321b8404240a980760c6c17d82f6812713146638365085e4dfc01d85f71ee60d6a042c3751f750156022803b01190116042808300aa0114217803b01c22be40924085885e0154022803b15f6049202ac0d7098a10bc02a840b0726021202ac055010b00fc049803b085e0af40424093808a035c262803b21be051c663404581ae13c487d84c5008a437c8fc936e808b10bc06b84c509e64ee41b2804523f210342ee8093207204343998071007201e40e380ff02d1024e217804500760af40cd404586ca035c02284f309b64ee4049903901660a44082873300e200e403c81c702d20dd432186191f76163405440b38126488c21780d7098a1034205849108fe179481c9235098e130c01d93b90a0218041a98233033a158407381368127011421780830176024c05940e781ce06bc56441e3a0723acc968803906ca01e40e380ff052507763bf90b8806b00d41b24001800249320d3c001034d0476000811c829b00040a64173800205ca095c001025501fe000807e81f7000407d41d1800207720e5c0010abd00de0008036824300040904079800201e206dc00101b5071e00086ea804f000401341c3800239f20dcc0010d6506de00087548363000441441a38002358a0c8c00125c5063e0009012831b00040c7418b800229ba0c1c0011309059e000898882b300044b940ef80020cfa06bc0d7085e00ec30040d7885e426c7d480d701de0f4c0b380830306083c0ac80e0830715842d881f50af6103a0b3c00101ae3ea475d83650ac210bc84d93b9207208642d8820f022e488c1a082bb0492098413f40ef885e426420540d7885e00ec077851f01ae04140a3d1d10249035e21780ef0a3e00ec000818b01ae47440ac812481df10bc01d85fc810f012c17a8a0b0e22390201dc1670076021c2f7842f028d021e01d85ef085e1314204839309e603bca4982ef20de042404390b7041e08440c18234810f10bc01d85ef05de03bc0849493010d060e2d58211041e3aa40e04167885e00ec2f780ef29260bbc2ad851908fe42f40b380550212021c1de90b70b36083c11a81a30381059e217803b0bde051ea49836520de4e241ad403b885e00ec7e2836520de4e2401a40ef8a42147c23f8c4a81d3067c0ce80d081ab17a405140d18f46085c1b0402b82060434015403b81aa) (ReplayFast.packedGroup 6 0x43ec278856d009a518202fc011021e43ec2b6804d017a012c7754011835e017c008836080bf02bc87d804d035e0ae42b682b71daa0c7c1b080bd031a01d402690fb0ada024c2638629098a02f40258033035a045404c805f01560b941718def17da07846cd4099833a18042ff823d012206542c0857f016100460848010812f04b4067809880ab073419e83530286135c26584cf098e1714687812f00aa05e4009800b012e035c07080e50075015626584c709ae133c09780970b8a343c07081cd00aa030c2e2860101ce0244303830d03ed030e26584c709ae133c097800b0026030c16781290996131c26b84cf025e07341b0801301860684076860b05e6073c04040ed818203b40b8807101fe125c08d81672052044208dc4df20023e5c3d2816d02b9015626584c709ae133c0978097039a030c16d8ecb05f201a406080e701da06bc1b0810900a9000e0018b0c8063000c01841198006047207dc00301f5045e00189fc8227000c497406580060192088c003141d029601780a52615043e04180ae821b02dc0af410b812e493a084c003034d041603a8103854e03ca037c06f01fd00ee007803a820301d409640ff805e031a03fc2c701b601fa072c0e5293d037607280dc810703940c9407580ea020a03bc077010503f6085808281ef044404140ef820a020a06fc43b0105036e089808281af061404140b5816a020a05bc0b70105034e0868082807b04240414029805200f2066c39706f5031e1df8364818b10ac1b240b387660d92056c3b506c902ae1d68364814b0eac1b2407d8b5a0d9203cc5a906c901de03e836480e716641b2406f8b3a0d9202fc3b906c9015e1db83648097129c1b24039871e0d92017c38d06c9009e2578364804b01dc0ac402385e2060a00ac6d702b9001e0ea829a8007000c00383448007000c0258014800f000c003804b0305001e015810e8007001c081800700060d12003c06f0046001c028807107ea012c01280270106032c0e84027804a0d9420a838700de008c003805100e20f3421d802f018a033401381850d96046405284bb00bd009e1fa804b00f2009c006864321d100be20a806f0046001c028807100960a240ae402580de008c003843520de0144038805f01ee003401c4007800e02740258025005e020c20c83f501be012c0db8435197d00be0118051079a13b4003804b005e10dc07f814d098e4bb40b585dd0d060b12017c0cd01fd008e053802909da0fd40258023207a015c12e814d06a60d9433f802f070e020c0db80df15b204fa011c02306c240f48238083019602ac1418072804700a401140a789e600a412d406f814e001c32984ad087641bc1238365061e0e9433d86110b1601bc04740a7800e020c06580ab298e0d84141824700e7020c20c817306ca03f437681a8805f10ec2fe8a990096131c2df8437004a17b2007c43506c9003633f868100a200a412e4007800e003c039802f0106012c01580a7001a10d40c180cb083202ac635901b197d029e00780f6805f012c017815c80e7043c003400f800e012c08d804b001e00560158182801f001c02585e102b2046c32586bd0fce1fac00a87790106003ca5986cb00a201c402f8681097900e60f68452801f411c81e80d30105001e01c8007095a00140c784f300a2003c015804b02fe05740c1808f02921a0437d4039800e012c060805102b2035c0b390491cda4a340ae8eb1011e1e64173815506c9001e025800701fe05640808070800f012c0bf804b02b2001c01480711cda1c347bf807306c2008e0d78180800f001c011804b007200ac06f81b718f900e60258159000e020c07f80c700e2012c09c8d0902cd001e038804b000e036c06b4007809605fc038804b0292001c1b082dd02b1001e038803900a2012c08b8365004a128c0c880070b16169405387c90cc6184430c873500bd029e038804b1d623cd473690890315001e0258117004a03bc015843b000e048c04a81af015a029c05b80b282473334091400782560254084800704d504ae0d78151024704340038222822f16b403e812b012a3a4c0a8410f8006040e02581668203012c7368eb10f321ee40b340ff809605fa07bc04b02b9038607080f3822e020a076c041068603ae0a580e78052015a019c02900ae163c0bb4029805200cc073834e805300a41a340e786361a2c11681a4805300a4a5040cf97960e641cf8bc8813337346e5839b179900a6014834f021a0252044c3c306ca0224067809917ad033e1cc839f17a902261e183651bee2f641cd8df28053033c01480cf0112488c0b140cf8202022617582592949012672f8bf7073a394a019c0cf006604d41a48255012900ce27a8349019e13cc26286a501ce020ca50842306ca020c87d8413006617fc66382550b5a012404482c280670ab4128803281cf0d2435280cf01d6030403880ed01ce0ab420982d281db0d240758591055903ae1a486a5196a0304038809501cf095410582c8819f039c06780a50289033e07380a50d4a0254117856704aa0a7406790ed0279039e0be94a1012a043c0da40519266012c02840d386a20d92059cebb06fe44cc05940c18c5e05dc02b834901820ab40bd81768183517c65a40bb840a36ba01bc037001902e610d81c906c101a610a8068816714b417e40ad81a604b2054c26104c6)))) (q (q (ReplayFast.packedGroup 5 0xbe08080890152025a013c0270007004400183370201000e06d803d033a000c29b81c5006e1802003c007004f037c02080f700ea01ec0f3400781d200d40088027047206540038d0f045203ca013c1270bf5001e01a801101a2088c2c388b68007000c06d80d3007a049411185cb01ce06540d7801106c2001c0178031004e0a0403f403180a21a0c03883071f8e02fc0228110805f179c11f4007800e179c2ff4007802206bc07385cb000e00bc0a9824c805f057402884eb00e204647cb845b09e2059a003c5cb01ce001c01f847f059e016405180d50bba00ba003c02701fe012c08c40038252012400185c30b8e04dc2c18e7b0016036c003823b153100be0c1815d01f61874041400781a6036c094806901020d8403b830d017a0cf40234003809200f406980db025217ec0738195265e0244005808b000e00bc018854d00060afc134827080630ba41348267191232145ff8c7f01763b2c1f181c103ee115c643402f825200c402b8d4f191a0994017405783de15340018c4280630d8403b80bd062a15340188c630732319a017c1f903de356469980bb1ad5001e0428077005e0d8400380ab1bf635bc13281eb1b42391c05d8e16800f06b46458adf194a01740eb81eb00ae324465582e5000d021605e805d061609a418b405d991632ec604855900050126024809b00ba0214752822901e6037c0208bf9010e02ae1348dfc810b017404d8129021a17ec05e80f701fa17ec0428e4f1cba0f9c6364085810a4b6c62083e71be502161348cbb18120f9c660405d80ba0d840d780850bf6028607b81e6810b026c752822901e6037c0208bf9010e09a4230405d81360174042409b80ea04042fd80110452041202ec09b03aa1edc187805d0171026e068805d847617e2024c1290b8639ec8e88137016a160c079807501be01042f8808700920284132805c813305744328166812707646a881df1a69023607a80648107010c063406f8c423a8c092405d9bea0f9c62240478b120ca2013c02700dd0086010800f008300840628021015a01040598011008e020c111809b01ba01740684083808200840568555008f020c8fd404180ea008600880af008203dc0f3802100164cbc1114041815e002404140218aca02f2004c0110056037c0468225017a0024005804700820374010408d83ce0234023810a80bf18442758fd8809b3a3c8eb80d8806f08ec036403382ce056425090332769004603281af00220d8401990fb06021be40124033806600442b6804d21f602f402f819d035e01e41a281bf006e005402883610226223c7ee405f802243ec278809306c50046008805f0106) (ReplayFast.packedGroup 4 0x64001801b0042162c003801301ce0654028801f0b2e01cc1b080710946024c0ed80331faa063401e80c902b900a629682250ac20bf2013c369000200842d5807d00e2128c013819d034207c40e580290b964f0402840278b3606540c381af014200b2010c021035e000c1b0802703fd00c601780311bea37fc03383e101ee37e2018c25f03c22f3c911828e805f36946ce83e107ce367c07b8c2c804f0004001852f0036036c0698c490042164401e800300d9008600080030a5e006c29d82fd003e013c1b0401f8bea01f403d80d306cd006e0108011244e040c0ed80b706c202f403e400b80e20144022815d023e0662001c00306c20a7c03240038002018403e8209003617d400180b70015006e0008203000e004e0f380f70bf9002e05e835a800f17bc09340038afa000c761927501e5000e101820902050006001800701b6034c01e801f0446079c99782250026002c00d802701f2074c9298195040a111c00081ab00de00ac1598120804f001c01e82408037001c06d85fe8003006c00580551d960004113809f03ee11540984007804e000c003853b088e14dc29780d101720bf408180ef016e00bc01a853b0a5e22dc05e803900b6029483d868d0ae900be17e822901a200bc94888b7017a012c248848f091600e403193e503a5)) (q (ReplayFast.packedGroup 3 0x95415682590a8a17ea000c0010032035c0158011000e000c00b801d0342038c11f40038002006406b80df20de0044003801301ce00ac11c80290006002c066801b06ea045c20b829280370c6419082670645002e06f906f0b1601e401d800b098e0582008c0030002004407385ef012208da008c01901be17f40018011189203bc029806c8033000c00080210052006c013801902ce007c016802f006204dc01985fd0bba17942e380fb01820264038403381ee03f42f9883300cd00c60008003004200a4013801902ce007c016801b0b362a641b080db006100b607385f5032a0244039842105a1007e0008029004e) (q (ReplayFast.packedGroup 2 0x3ac035400780020a2c09d4005854a0002001c003021e0002001c007000200140078003020e06d4078813a800b001c04e8025000a01c4003809d011a029c028864500163f5c047400b800e000401590f50046032c083400780020d14015804c8007010c2904001815e000404a80d3045e000404a80d301b6) (ReplayFast.packedGroup 1 0x20014087802b0306000c0ae800d0401001600281130006005400082850016014403584f120de00ec003805f255d001e00380088017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30942 : (runProg 6 (evenMask 217) (s30942,get4 s30942 0) p30942).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [40, 46] 1 0 (by decide))
  have Z5950 := (m.poolC false [63] [40, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 30] [40] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6293 := (m.poolC false [17, 18] [40] 0 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6629 := (m.poolC false [33, 39] [40] 0 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h12 h16 h23 h29 h30 h31 h38 h64 h76 h78 h87 h88 h90 h93 h102 h120 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s30942 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4032,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1018,(R Z5175 u78 78),Z1018,Z1018⟩,⟨Z2022,(R Z6889 u88 88),Z2022,Z2022⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R (R Z7686 u64 64) u88 88) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4188 u78 78),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u23 Z1206 23),Z5755,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u107 Z2229 107),Z7069,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u45 Z3108 45)⟩,⟨⟨(R Z379 u16 16),Z4804,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1418,(R Z6266 u16 16),Z1418,Z1418⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3454⟩,⟨⟨Z776,(R (R Z5001 u12 12) u76 76),Z776,Z776⟩,⟨Z1781,(R (R Z6649 u64 64) u128 128),Z1781,Z1781⟩,⟨(R u113 Z2613 113),(R (R Z7504 u31 31) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4073 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u29 (R u23 Z1057 23) 29),Z5251,(R u29 (R u23 Z1057 23) 29),(R u29 (R u23 Z1057 23) 29)⟩,⟨(R u38 Z2060 38),(R Z6934 u88 88),(R u38 Z2060 38),(R u38 Z2060 38)⟩,⟨Z2973,(R (R (R (R Z7775 u30 30) u31 31) u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R u65 Z239 65),Z4570,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1334 90),Z5860,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u43 Z2248 43),(R Z7111 u88 88),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3189⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4905 u12 12) u76 76) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R u29 Z1489 29) u30 30) u31 31),Z6342,(R (R (R u29 Z1489 29) u30 30) u31 31),(R (R (R u29 Z1489 29) u30 30) u31 31)⟩,⟨(R Z2486 u128 128),(R (R (R Z7391 u16 16) u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3498⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5039 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1858,(R Z6732 u16 16),Z1858,Z1858⟩,⟨(R u120 Z2665 120),Z7558,(R u120 Z2665 120),(R u120 Z2665 120)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4101 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1114,Z5311,Z1114,Z1114⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z6977 u88 88),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2999,(R (R (R Z7802 u31 31) u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4704,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u90 Z1352 90),Z6010,(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u109 Z2313 109),Z7163,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3250⟩,⟨⟨(R u107 Z556 107),(R (R Z4930 u12 12) u76 76),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1622 u87 87) u93 93),Z6514,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u113 Z2519 113),(R (R Z7422 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3581⟩,⟨⟨(R u23 Z954 23),(R Z5064 u78 78),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1885,Z6796,Z1885,Z1885⟩,⟨(R u113 Z2719 113),(R Z7603 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4124 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 Z1151 23),Z5489,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2206,(R (R (R Z7015 u31 31) u64 64) u128 128),Z2206,Z2206⟩,⟨Z3067,(R (R Z7847 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨(R Z351 u87 87),(R Z4751 u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1392,Z6154,Z1392,Z1392⟩,⟨(R u45 Z2332 45),(R Z7307 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3353⟩,⟨⟨(R Z696 u30 30),(R (R Z4954 u12 12) u76 76),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1674 u128 128),(R Z6586 u30 30),(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u113 Z2552 113),(R Z7456 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3639⟩,⟨⟨Z995,(R Z5099 u78 78),Z995,Z995⟩,⟨(R u38 Z1955 38),(R Z6849 u30 30),(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨(R u23 Z2807 23),(R (R (R Z7652 u30 30) u31 31) u88 88),(R u23 Z2807 23),(R u23 Z2807 23)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4050 u12 12) u76 76) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1025,(R Z5181 u78 78),Z1025,Z1025⟩,⟨Z2043,Z6896,Z2043,Z2043⟩,⟨(R u113 Z2928 113),(R Z7741 u31 31),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z193 u76 76),Z4220,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1213,Z5774,Z1213,Z1213⟩,⟨(R u107 Z2234 107),Z7076,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u109 Z3137 109)⟩,⟨⟨Z384,Z4859,Z384,Z384⟩,⟨(R (R Z1437 u12 12) u26 26),Z6293,(R (R Z1437 u12 12) u26 26),(R (R Z1437 u12 12) u26 26)⟩,⟨Z2435,(R (R Z7338 u16 16) u88 88),Z2435,Z2435⟩,Z3460⟩,⟨⟨Z823,(R (R Z5016 u12 12) u76 76),Z823,Z823⟩,⟨(R u43 Z1804 43),Z6682,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨Z2626,(R (R (R Z7511 u64 64) u88 88) u128 128),Z2626,Z2626⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4081 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1093 u93 93),Z5274,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2080,(R (R Z6945 u64 64) u128 128),Z2080,Z2080⟩,⟨(R u90 Z2982 90),(R Z7779 u30 30),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z261,Z4584,Z261,Z261⟩,⟨(R u90 Z1339 90),Z5954,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u107 Z2271 107),(R (R (R Z7117 u64 64) u88 88) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3204⟩,⟨⟨Z477,(R (R (R Z4912 u12 12) u76 76) u78 78),Z477,Z477⟩,⟨(R u90 Z1556 90),(R Z6366 u30 30),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u49 Z2505 49),(R Z7399 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3540⟩,⟨⟨(R Z905 u26 26),(R (R Z5044 u12 12) u76 76),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1863,Z6745,Z1863,Z1863⟩,⟨(R u120 Z2671 120),(R (R Z7569 u30 30) u88 88),(R u120 Z2671 120),(R u120 Z2671 120)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4109 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1128,Z5400,Z1128,Z1128⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6995,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u43 Z3016 43),(R (R (R Z7811 u31 31) u64 64) u128 128),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z309,(R (R Z4734 u12 12) u76 76),Z309,Z309⟩,⟨(R u90 Z1356 90),(R (R Z6026 u64 64) u128 128),(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R u109 Z2317 109),(R Z7218 u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u45 Z622 45),(R (R Z4935 u12 12) u76 76),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R (R Z1646 u16 16) u30 30) u31 31),(R Z6538 u31 31),(R (R (R Z1646 u16 16) u30 30) u31 31),(R (R (R Z1646 u16 16) u30 30) u31 31)⟩,⟨(R u49 Z2524 49),(R Z7427 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3591⟩,⟨⟨Z972,(R Z5070 u78 78),Z972,Z972⟩,⟨Z1889,Z6811,Z1889,Z1889⟩,⟨Z2731,Z7612,Z2731,Z2731⟩,Z3858⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4142 u78 78),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u23 Z1158 23),Z5502,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u43 Z2214 43),Z7025,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z3077 u64 64)⟩,⟨⟨Z356,(R Z4758 u78 78),Z356,Z356⟩,⟨Z1397,Z6174,Z1397,Z1397⟩,⟨(R u45 Z2336 45),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3375⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R (R Z4960 u12 12) u76 76),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2556 113),(R Z7464 u31 31),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3656⟩,⟨⟨Z999,(R Z5132 u78 78),Z999,Z999⟩,⟨(R u38 Z1964 38),(R Z6856 u31 31),(R u38 Z1964 38),(R u38 Z1964 38)⟩,⟨(R u120 Z2819 120),(R (R Z7656 u30 30) u88 88),(R u120 Z2819 120),(R u120 Z2819 120)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4054 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1035,(R Z5191 u78 78),Z1035,Z1035⟩,⟨Z2048,(R Z6917 u16 16),Z2048,Z2048⟩,⟨Z2946,Z7750,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z213 1),Z4366,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1254,Z5801,Z1254,Z1254⟩,⟨(R u107 Z2239 107),Z7090,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3153 u93 93)⟩,⟨⟨Z394,Z4874,Z394,Z394⟩,⟨Z1444,Z6310,Z1444,Z1444⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7361 u16 16) u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3465⟩,⟨⟨(R Z827 u78 78),(R (R Z5022 u12 12) u76 76),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u107 Z1827 107),(R (R Z6698 u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2651 u56 56),(R (R Z7531 u30 30) u31 31),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4086 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1098,Z5282,Z1098,Z1098⟩,⟨Z2084,(R Z6962 u30 30),Z2084,Z2084⟩,⟨Z2986,(R Z7788 u30 30),Z2986,Z2986⟩⟩,⟨⟨(R u38 Z267 38),Z4604,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u90 Z1344 90),Z5972,(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R Z2294 u76 76),(R Z7139 u30 30),(R Z2294 u76 76),(R Z2294 u76 76)⟩,(R Z3208 u128 128)⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R (R Z4918 u12 12) u76 76) u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R (R Z1569 u78 78) u93 93),Z6382,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u113 Z2509 113),Z7406,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3550⟩,⟨⟨Z922,(R (R Z5049 u12 12) u76 76),Z922,Z922⟩,⟨Z1873,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1873,Z1873⟩,⟨Z2678,Z7593,Z2678,Z2678⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4113 u12 12) u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1140,Z5410,Z1140,Z1140⟩,⟨Z2176,(R Z7002 u30 30),Z2176,Z2176⟩,⟨(R u107 Z3033 107),(R (R Z7826 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z330,(R (R Z4741 u12 12) u76 76),Z330,Z330⟩,⟨Z1360,Z6114,Z1360,Z1360⟩,⟨(R u109 Z2324 109),(R Z7261 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3319⟩,⟨⟨(R u109 Z659 109),(R (R Z4942 u12 12) u76 76),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),Z6554,(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨(R u49 Z2528 49),(R (R (R Z7433 u64 64) u88 88) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3614⟩,⟨⟨Z986,(R Z5079 u78 78),Z986,Z986⟩,⟨(R u109 Z1930 109),(R Z6819 u88 88),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2762 120),(R (R Z7629 u64 64) u128 128),(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3863⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z4156 u78 78),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u23 Z1167 23),Z5688,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u43 Z2221 43),(R (R Z7033 u64 64) u128 128),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3098⟩,⟨⟨Z363,(R Z4766 u78 78),Z363,Z363⟩,⟨Z1404,Z6218,Z1404,Z1404⟩,⟨(R u109 Z2356 109),(R (R Z7323 u16 16) u30 30),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3395⟩,⟨⟨Z755,(R (R Z4965 u12 12) u76 76),Z755,Z755⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6622 u31 31),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2575,(R (R Z7482 u64 64) u128 128),Z2575,Z2575⟩,Z3677⟩,⟨⟨Z1003,(R Z5154 u78 78),Z1003,Z1003⟩,⟨(R u38 Z1968 38),(R (R Z6868 u64 64) u128 128),(R u38 Z1968 38),(R u38 Z1968 38)⟩,⟨(R u120 Z2869 120),(R Z7667 u88 88),(R u120 Z2869 120),(R u120 Z2869 120)⟩,(R (R Z3974 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4059 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1040 u88 88),Z5205,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u38 Z2053 38),(R Z6925 u16 16),(R u38 Z2053 38),(R u38 Z2053 38)⟩,⟨Z2958,(R (R Z7767 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R u65 Z227 65),Z4556,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1283 90),Z5844,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u43 Z2243 43),(R Z7099 u31 31),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R Z403 u88 88),Z4901,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u90 Z1452 90),Z6330,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R Z2482 u128 128),(R (R (R (R Z7376 u16 16) u31 31) u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3491⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5027 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1849,(R Z6719 u88 88),Z1849,Z1849⟩,⟨(R u120 Z2660 120),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4097 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1105,Z5298,Z1105,Z1105⟩,⟨(R u120 Z2094 120),(R (R Z6973 u30 30) u88 88),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u90 Z2990 90),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R Z294 u78 78),Z4650,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u90 Z1348 90),Z5990,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u45 Z2309 45),(R Z7149 u31 31),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R (R Z3234 u31 31) u64 64)⟩,⟨⟨(R u43 Z531 43),(R (R Z4922 u12 12) u76 76),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1617,(R (R Z6446 u64 64) u128 128),Z1617,Z1617⟩,⟨(R u113 Z2513 113),Z7413,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3561⟩,⟨⟨(R u90 Z927 90),(R (R Z5056 u12 12) u76 76),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1879,(R Z6784 u30 30),Z1879,Z1879⟩,⟨(R u113 Z2712 113),(R Z7599 u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4117 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1145 u88 88),Z5451,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2202,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2202,Z2202⟩,⟨(R u107 Z3042 107),(R (R Z7839 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z347 u87 87),(R (R Z4746 u12 12) u76 76),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R Z1385 u31 31),(R Z6137 u31 31),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u109 Z2328 109),(R Z7297 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3326⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4947 u12 12) u76 76),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1657,(R Z6573 u30 30),Z1657,Z1657⟩,⟨(R u49 Z2532 49),Z7450,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3618⟩,⟨⟨Z991,(R Z5090 u78 78),Z991,Z991⟩,⟨(R u38 Z1947 38),(R Z6824 u88 88),(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨(R u120 Z2775 120),(R Z7647 u88 88),(R u120 Z2775 120),(R u120 Z2775 120)⟩,Z3874⟩⟩,⟨⟨⟨Z180,(R Z4170 u78 78),Z180,Z180⟩,⟨(R (R u23 Z1174 23) u31 31),Z5695,(R (R u23 Z1174 23) u31 31),(R (R u23 Z1174 23) u31 31)⟩,⟨(R u43 Z2225 43),(R (R Z7056 u16 16) u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3102⟩,⟨⟨Z372,Z4775,Z372,Z372⟩,⟨Z1410,(R Z6238 u16 16),Z1410,Z1410⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7327 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3418⟩,⟨⟨Z772,(R (R Z4996 u12 12) u76 76),Z772,Z772⟩,⟨Z1755,Z6634,Z1755,Z1755⟩,⟨(R u113 Z2603 113),(R Z7493 u31 31),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3684⟩,⟨⟨Z1007,(R Z5163 u78 78),Z1007,Z1007⟩,⟨Z2017,(R (R Z6882 u64 64) u128 128),Z2017,Z2017⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R (R Z7677 u64 64) u88 88) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4044,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1019,(R Z5176 u78 78),Z1019,Z1019⟩,⟨Z2032,(R Z6892 u30 30),Z2032,Z2032⟩,⟨(R u49 Z2902 49),(R (R (R Z7687 u64 64) u88 88) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z190,Z4190,Z190,Z190⟩,⟨(R u23 Z1207 23),Z5756,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u107 Z2230 107),(R Z7070 u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z380,Z4806,Z380,Z380⟩,⟨Z1420,(R Z6282 u16 16),Z1420,Z1420⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7333 u16 16) u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3455⟩,⟨⟨Z811,(R (R Z5012 u12 12) u76 76),Z811,Z811⟩,⟨(R Z1782 u102 102),(R (R Z6650 u64 64) u128 128),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2614 113),(R Z7506 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4074 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1089 u87 87) u93 93),Z5268,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R u38 Z2062 38),(R Z6937 u30 30),(R u38 Z2062 38),(R u38 Z2062 38)⟩,⟨(R u90 Z2976 90),(R Z7776 u30 30),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z244,Z4572,Z244,Z244⟩,⟨(R u90 Z1335 90),Z5862,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u43 Z2250 43),(R Z7112 u88 88),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3193⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4906 u12 12) u76 76) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R u29 Z1490 29) u30 30) u31 31),(R (R Z6346 u64 64) u128 128),(R (R (R u29 Z1490 29) u30 30) u31 31),(R (R (R u29 Z1490 29) u30 30) u31 31)⟩,⟨(R u49 Z2490 49),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3528⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5040 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1859,Z6734,Z1859,Z1859⟩,⟨(R u120 Z2666 120),(R (R Z7560 u64 64) u128 128),(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4102 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1119 u30 30),Z5357,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6979 u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u43 Z3005 43),(R Z7803 u31 31),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z4708,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u90 Z1353 90),Z6012,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u109 Z2314 109),Z7164,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3252⟩,⟨⟨(R u107 Z557 107),(R (R Z4931 u12 12) u76 76),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1623 u87 87),Z6518,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2521 113),(R Z7424 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3582⟩,⟨⟨Z960,(R Z5066 u78 78),Z960,Z960⟩,⟨Z1886,Z6801,Z1886,Z1886⟩,⟨(R u113 Z2720 113),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4126 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1152 23),Z5491,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u43 Z2210 43),Z7019,(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R Z3073 u64 64)⟩,⟨⟨(R Z352 u87 87),(R Z4752 u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1393,Z6158,Z1393,Z1393⟩,⟨(R u45 Z2333 45),(R (R Z7308 u16 16) u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3357⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z4956 u12 12) u76 76),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R (R Z1675 u88 88) u128 128),(R Z6590 u30 30),(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u113 Z2553 113),(R Z7457 u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3652⟩,⟨⟨Z996,(R Z5101 u78 78),Z996,Z996⟩,⟨(R u38 Z1956 38),(R Z6850 u30 30),(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨(R u120 Z2815 120),(R (R Z7653 u30 30) u88 88),(R u120 Z2815 120),(R u120 Z2815 120)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4051 u12 12) u76 76) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1029,(R Z5182 u78 78),Z1029,Z1029⟩,⟨Z2044,(R (R Z6900 u64 64) u128 128),Z2044,Z2044⟩,⟨(R u113 Z2934 113),(R Z7742 u31 31),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z194,Z4290,Z194,Z194⟩,⟨Z1215,Z5780,Z1215,Z1215⟩,⟨(R u107 Z2235 107),Z7077,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u109 Z3139 109)⟩,⟨⟨Z388,Z4861,Z388,Z388⟩,⟨(R u90 Z1440 90),Z6294,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R Z2457 u16 16),(R (R Z7340 u16 16) u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3462⟩,⟨⟨(R (R Z824 u76 76) u78 78),(R (R Z5018 u12 12) u76 76),(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨(R u107 Z1815 107),(R (R Z6686 u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2628,Z7525,Z2628,Z2628⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4082 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1094 u87 87) u93 93),Z5275,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u120 Z2081 120),(R Z6950 u30 30),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨Z2983,(R (R (R Z7781 u30 30) u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R u38 Z262 38),Z4588,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u90 Z1340 90),Z5958,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u107 Z2273 107),Z7132,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3205 u128 128)⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R (R (R Z4914 u12 12) u76 76) u78 78),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R u90 Z1558 90),(R Z6370 u31 31),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u113 Z2506 113),Z7401,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3545⟩,⟨⟨Z906,(R (R Z5045 u12 12) u76 76),Z906,Z906⟩,⟨Z1864,(R (R Z6747 u64 64) u128 128),Z1864,Z1864⟩,⟨(R u120 Z2672 120),(R (R Z7570 u31 31) u88 88),(R u120 Z2672 120),(R u120 Z2672 120)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4110 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1130,Z5405,Z1130,Z1130⟩,⟨Z2155,Z6997,Z2155,Z2155⟩,⟨(R u43 Z3018 43),Z7821,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u23 Z310 23),(R (R Z4735 u12 12) u76 76),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u90 Z1357 90),(R (R Z6098 u64 64) u128 128),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u109 Z2320 109),(R (R Z7229 u30 30) u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4936 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R (R Z1647 u30 30) u31 31) u64 64),Z6542,(R (R (R Z1647 u30 30) u31 31) u64 64),(R (R (R Z1647 u30 30) u31 31) u64 64)⟩,⟨(R u49 Z2525 49),(R Z7428 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3595⟩,⟨⟨(R Z983 u87 87),(R Z5071 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1890,Z6812,Z1890,Z1890⟩,⟨Z2734,Z7613,Z2734,Z2734⟩,Z3859⟩⟩,⟨⟨⟨Z164,(R Z4144 u78 78),Z164,Z164⟩,⟨(R u23 Z1160 23),Z5507,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u43 Z2216 43),(R (R Z7026 u64 64) u128 128),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3092⟩,⟨⟨Z357,(R Z4759 u78 78),Z357,Z357⟩,⟨Z1398,Z6194,Z1398,Z1398⟩,⟨(R u45 (R u38 Z2337 38) 45),(R (R Z7320 u16 16) u88 88),(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,Z3378⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R (R Z4961 u12 12) u76 76),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2557 113),(R Z7465 u31 31),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3671⟩,⟨⟨Z1000,(R Z5150 u78 78),Z1000,Z1000⟩,⟨(R u38 Z1965 38),(R Z6858 u31 31),(R u38 Z1965 38),(R u38 Z1965 38)⟩,⟨(R u120 Z2821 120),(R (R Z7658 u30 30) u88 88),(R u120 Z2821 120),(R u120 Z2821 120)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4055 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1036 u88 88),(R Z5192 u78 78),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2049,(R Z6919 u16 16),Z2049,Z2049⟩,⟨Z2947,(R (R Z7753 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R u65 Z221 65),Z4480,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1266 29),Z5808,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u107 Z2240 107),Z7092,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3158⟩,⟨⟨Z397,Z4875,Z397,Z397⟩,⟨Z1446,(R Z6314 u30 30),Z1446,Z1446⟩,⟨Z2474,(R (R (R Z7362 u16 16) u30 30) u31 31),Z2474,Z2474⟩,Z3467⟩,⟨⟨(R (R Z829 u76 76) u78 78),(R (R Z5023 u12 12) u76 76),(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨(R u107 Z1828 107),(R (R Z6706 u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2653 u56 56),(R Z7532 u30 30),(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4088 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1099,Z5283,Z1099,Z1099⟩,⟨(R u120 Z2085 120),(R Z6963 u31 31),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u90 Z2987 90),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z268,Z4612,Z268,Z268⟩,⟨(R u90 Z1345 90),Z5974,(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨(R u45 Z2299 45),(R Z7140 u30 30),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3209⟩,⟨⟨Z512,(R (R (R Z4919 u12 12) u76 76) u78 78),Z512,Z512⟩,⟨Z1604,Z6386,Z1604,Z1604⟩,⟨(R u113 Z2510 113),Z7408,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3553⟩,⟨⟨(R u90 Z923 90),(R (R Z5050 u12 12) u76 76),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1875,Z6779,Z1875,Z1875⟩,⟨(R u49 Z2682 49),Z7594,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4114 u12 12) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1142 u88 88),Z5411,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2177,(R Z7003 u30 30),Z2177,Z2177⟩,⟨(R u107 Z3035 107),(R (R Z7829 u64 64) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z331,(R (R Z4742 u12 12) u76 76),Z331,Z331⟩,⟨Z1362,Z6126,Z1362,Z1362⟩,⟨(R u109 Z2325 109),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3323⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z4943 u12 12) u76 76),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z6558,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2529 49),Z7447,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3615⟩,⟨⟨(R Z988 u87 87),(R Z5083 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u109 Z1931 109),(R (R Z6820 u30 30) u88 88),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 Z2764 120),(R Z7640 u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3866⟩⟩,⟨⟨⟨Z173,(R Z4162 u78 78),Z173,Z173⟩,⟨(R (R u23 Z1169 23) u31 31),Z5690,(R (R u23 Z1169 23) u31 31),(R (R u23 Z1169 23) u31 31)⟩,⟨(R u43 Z2222 43),(R (R Z7036 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z3099 u128 128)⟩,⟨⟨Z365,(R Z4767 u78 78),Z365,Z365⟩,⟨Z1407,Z6222,Z1407,Z1407⟩,⟨(R u109 Z2358 109),(R (R Z7324 u16 16) u31 31),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3399⟩,⟨⟨Z756,(R (R Z4992 u12 12) u76 76),Z756,Z756⟩,⟨Z1731,(R (R (R Z6626 u31 31) u64 64) u128 128),Z1731,Z1731⟩,⟨(R u49 Z2576 49),(R (R Z7485 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3679⟩,⟨⟨Z1004,(R Z5155 u78 78),Z1004,Z1004⟩,⟨(R u38 Z1969 38),(R (R Z6873 u64 64) u128 128),(R u38 Z1969 38),(R u38 Z1969 38)⟩,⟨(R u120 Z2872 120),(R Z7668 u88 88),(R u120 Z2872 120),(R u120 Z2872 120)⟩,(R (R Z3976 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4060 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1041 u88 88),Z5206,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2054,(R Z6928 u16 16),Z2054,Z2054⟩,⟨Z2963,(R (R Z7768 u64 64) u128 128),Z2963,Z2963⟩⟩,⟨⟨(R u65 Z232 65),Z4562,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1284 90),Z5851,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u43 Z2244 43),Z7100,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R Z404 u88 88),Z4902,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u90 Z1454 90),Z6332,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨Z2483,(R Z7380 u16 16),Z2483,Z2483⟩,Z3493⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5028 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1850,(R Z6722 u30 30),Z1850,Z1850⟩,⟨(R u120 Z2661 120),(R (R (R Z7545 u31 31) u64 64) u128 128),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4098 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1107,Z5300,Z1107,Z1107⟩,⟨(R u120 Z2095 120),(R (R Z6974 u31 31) u88 88),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R u90 Z2991 90),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4676,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u90 Z1349 90),(R Z5994 u30 30),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u45 Z2310 45),Z7153,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R (R Z3235 u31 31) u64 64)⟩,⟨⟨(R u43 Z532 43),(R (R Z4925 u12 12) u76 76),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R (R Z1619 u87 87) u93 93),(R Z6476 u88 88),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u113 Z2515 113),(R Z7414 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3572⟩,⟨⟨Z932,(R Z5057 u78 78),Z932,Z932⟩,⟨Z1882,Z6788,Z1882,Z1882⟩,⟨(R u113 Z2713 113),(R Z7600 u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4118 u12 12) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1146,Z5474,Z1146,Z1146⟩,⟨Z2203,(R Z7009 u31 31),Z2203,Z2203⟩,⟨(R u107 Z3044 107),(R (R Z7841 u64 64) u128 128),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z348,(R (R Z4748 u12 12) u76 76),Z348,Z348⟩,⟨Z1387,(R Z6138 u31 31),Z1387,Z1387⟩,⟨Z2329,(R (R Z7298 u16 16) u30 30),Z2329,Z2329⟩,Z3328⟩,⟨⟨(R Z693 u16 16),(R (R Z4949 u12 12) u76 76),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1663,(R Z6574 u30 30),Z1663,Z1663⟩,⟨(R u113 Z2549 113),(R (R Z7452 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3619⟩,⟨⟨Z992,(R Z5093 u78 78),Z992,Z992⟩,⟨(R u38 Z1949 38),(R (R (R Z6828 u64 64) u88 88) u128 128),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R Z2785 u102 102),(R Z7648 u88 88),(R Z2785 u102 102),(R Z2785 u102 102)⟩,Z3875⟩⟩,⟨⟨⟨Z183,(R Z4172 u78 78),Z183,Z183⟩,⟨(R u23 Z1202 23),Z5697,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R u107 Z2226 107),(R Z7065 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z3103 u128 128)⟩,⟨⟨(R Z375 u16 16),Z4783,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1411,(R Z6254 u16 16),Z1411,Z1411⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7328 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3420⟩,⟨⟨Z773,(R (R Z4997 u12 12) u76 76),Z773,Z773⟩,⟨(R Z1778 u102 102),Z6638,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2604 113),Z7498,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3688⟩,⟨⟨Z1008,(R Z5164 u78 78),Z1008,Z1008⟩,⟨Z2018,(R (R Z6883 u64 64) u128 128),Z2018,Z2018⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z7679 u88 88),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4048,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1023,(R Z5178 u78 78),Z1023,Z1023⟩,⟨Z2038,Z6894,Z2038,Z2038⟩,⟨(R u49 Z2911 49),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R Z191 u76 76),Z4194,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u23 Z1209 23),Z5768,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u107 Z2232 107),(R Z7074 u31 31),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z381,Z4810,Z381,Z381⟩,⟨Z1422,(R (R (R Z6289 u16 16) u64 64) u128 128),Z1422,Z1422⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z7334 u16 16) u30 30) u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3456⟩,⟨⟨Z812,(R (R Z5014 u12 12) u76 76),Z812,Z812⟩,⟨Z1784,(R (R Z6670 u64 64) u128 128),Z1784,Z1784⟩,⟨(R u113 Z2616 113),(R Z7507 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4075 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1090 u87 87) u93 93),Z5270,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R u38 Z2064 38),(R Z6938 u31 31),(R u38 Z2064 38),(R u38 Z2064 38)⟩,⟨Z2978,(R Z7777 u30 30),Z2978,Z2978⟩⟩,⟨⟨Z247,Z4580,Z247,Z247⟩,⟨(R u90 Z1336 90),Z5883,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u107 Z2269 107),(R Z7113 u88 88),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3201⟩,⟨⟨Z459,(R (R (R Z4909 u12 12) u76 76) u78 78),Z459,Z459⟩,⟨(R (R u29 Z1491 29) u30 30),Z6358,(R (R u29 Z1491 29) u30 30),(R (R u29 Z1491 29) u30 30)⟩,⟨(R u49 Z2496 49),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3534⟩,⟨⟨Z883,(R (R Z5041 u12 12) u76 76),Z883,Z883⟩,⟨Z1861,(R Z6736 u88 88),Z1861,Z1861⟩,⟨(R u120 Z2667 120),(R (R Z7563 u64 64) u128 128),(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4103 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1126,Z5361,Z1126,Z1126⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z6981 u64 64) u88 88) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u43 Z3009 43),(R (R (R Z7807 u31 31) u64 64) u128 128),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z300,Z4732,Z300,Z300⟩,⟨(R u90 Z1354 90),Z6014,(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨(R u109 Z2315 109),(R (R Z7171 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u107 Z558 107),(R (R Z4932 u12 12) u76 76),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R Z6530 u64 64) u128 128),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨Z2522,(R (R Z7425 u30 30) u88 88),Z2522,Z2522⟩,Z3585⟩,⟨⟨Z970,(R Z5067 u78 78),Z970,Z970⟩,⟨Z1887,(R (R Z6805 u64 64) u128 128),Z1887,Z1887⟩,⟨(R u113 Z2725 113),(R Z7608 u31 31),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3849⟩⟩,⟨⟨⟨Z141,(R Z4130 u78 78),Z141,Z141⟩,⟨(R u23 Z1154 23),Z5494,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u43 Z2212 43),(R (R Z7021 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z3075 u64 64)⟩,⟨⟨Z353,(R Z4753 u78 78),Z353,Z353⟩,⟨Z1394,Z6162,Z1394,Z1394⟩,⟨(R u45 (R u38 Z2334 38) 45),(R (R Z7311 u16 16) u30 30),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,Z3359⟩,⟨⟨Z724,(R (R Z4957 u12 12) u76 76),Z724,Z724⟩,⟨(R (R Z1676 u88 88) u128 128),(R Z6594 u30 30),(R (R Z1676 u88 88) u128 128),(R (R Z1676 u88 88) u128 128)⟩,⟨(R u113 Z2554 113),(R Z7458 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3653⟩,⟨⟨Z997,(R Z5128 u78 78),Z997,Z997⟩,⟨(R u38 Z1959 38),(R Z6851 u30 30),(R u38 Z1959 38),(R u38 Z1959 38)⟩,⟨(R u120 Z2816 120),(R (R Z7654 u30 30) u88 88),(R u120 Z2816 120),(R u120 Z2816 120)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4052 u12 12) u76 76) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1030,(R Z5184 u78 78),Z1030,Z1030⟩,⟨Z2046,(R Z6908 u30 30),Z2046,Z2046⟩,⟨(R u113 Z2937 113),(R (R (R Z7747 u31 31) u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4350,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1218,Z5786,Z1218,Z1218⟩,⟨(R u107 Z2236 107),Z7079,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u109 Z3143 109)⟩,⟨⟨Z390,Z4865,Z390,Z390⟩,⟨(R u90 Z1441 90),(R Z6304 u88 88),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3463⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R (R Z5019 u12 12) u76 76),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨(R u107 Z1818 107),Z6690,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2648,Z7526,Z2648,Z2648⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4083 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1095,Z5276,Z1095,Z1095⟩,⟨Z2082,(R (R Z6958 u64 64) u128 128),Z2082,Z2082⟩,⟨Z2984,(R Z7782 u30 30),Z2984,Z2984⟩⟩,⟨⟨(R u38 Z263 38),Z4596,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u90 Z1341 90),Z5962,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u107 Z2274 107),(R (R Z7137 u30 30) u31 31),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R Z3206 u128 128)⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R (R (R Z4915 u12 12) u76 76) u78 78),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨Z1560,Z6374,Z1560,Z1560⟩,⟨(R u113 Z2507 113),(R Z7402 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3546⟩,⟨⟨(R Z908 u26 26),(R (R Z5046 u12 12) u76 76),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1866,(R (R Z6763 u64 64) u128 128),Z1866,Z1866⟩,⟨(R u120 Z2673 120),(R (R (R Z7577 u64 64) u88 88) u128 128),(R u120 Z2673 120),(R u120 Z2673 120)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4111 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1131,Z5407,Z1131,Z1131⟩,⟨Z2171,(R (R Z7000 u64 64) u128 128),Z2171,Z2171⟩,⟨(R u107 Z3028 107),(R (R Z7822 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u23 Z320 23),(R (R Z4736 u12 12) u76 76),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u90 Z1358 90),Z6102,(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u109 Z2322 109),(R (R (R Z7237 u64 64) u88 88) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3263⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4937 u12 12) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),Z6546,(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R u49 Z2526 49),(R Z7429 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3596⟩,⟨⟨(R Z984 u87 87),(R Z5072 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u45 (R u38 Z1892 38) 45),Z6813,(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨(R u38 Z2754 38),Z7618,(R u38 Z2754 38),(R u38 Z2754 38)⟩,Z3860⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4152 u78 78),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u23 Z1161 23),Z5667,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u43 Z2217 43),Z7028,(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3093⟩,⟨⟨Z359,(R Z4761 u78 78),Z359,Z359⟩,⟨Z1399,Z6206,Z1399,Z1399⟩,⟨(R u45 (R u38 Z2338 38) 45),(R Z7321 u16 16),(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,Z3392⟩,⟨⟨(R (R Z749 u16 16) u31 31),(R (R Z4963 u12 12) u76 76),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2558 113),(R (R (R Z7467 u31 31) u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3672⟩,⟨⟨Z1001,(R Z5151 u78 78),Z1001,Z1001⟩,⟨(R u38 Z1966 38),(R (R (R Z6862 u31 31) u64 64) u128 128),(R u38 Z1966 38),(R u38 Z1966 38)⟩,⟨(R Z2839 u87 87),(R (R (R (R Z7659 u30 30) u64 64) u88 88) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4056 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1037 u88 88),Z5201,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u38 Z2050 38),(R (R Z6920 u16 16) u88 88),(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨Z2952,Z7755,Z2952,Z2952⟩⟩,⟨⟨(R u65 Z225 65),Z4490,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u29 Z1267 29),Z5816,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u107 Z2241 107),(R (R Z7094 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z400 u88 88),Z4888,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1448,(R Z6318 u31 31),Z1448,Z1448⟩,⟨Z2476,(R (R Z7366 u16 16) u30 30),Z2476,Z2476⟩,Z3488⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5024 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1833,(R (R Z6710 u64 64) u128 128),Z1833,Z1833⟩,⟨(R Z2654 u56 56),(R Z7534 u30 30),(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4094 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1101,Z5284,Z1101,Z1101⟩,⟨(R u120 Z2092 120),Z6967,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u90 Z2988 90),(R Z7792 u30 30),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z276,Z4616,Z276,Z276⟩,⟨(R u90 Z1346 90),(R Z5982 u88 88),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R u45 Z2300 45),(R Z7142 u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3210 u128 128)⟩,⟨⟨(R u43 Z525 43),(R (R (R Z4920 u12 12) u76 76) u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1605,Z6394,Z1605,Z1605⟩,⟨(R u113 Z2511 113),(R (R Z7410 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3559⟩,⟨⟨(R u90 Z924 90),(R (R Z5054 u12 12) u76 76),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1876,Z6780,Z1876,Z1876⟩,⟨(R u49 Z2688 49),(R (R Z7597 u30 30) u31 31),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4115 u12 12) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1143 u88 88),Z5416,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2200,(R Z7005 u30 30),Z2200,Z2200⟩,⟨(R u107 Z3037 107),(R (R Z7831 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z335,(R (R Z4744 u12 12) u76 76),Z335,Z335⟩,⟨(R Z1381 u31 31),Z6130,(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u109 Z2326 109),(R Z7294 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3324⟩,⟨⟨Z676,(R (R Z4945 u12 12) u76 76),Z676,Z676⟩,⟨Z1652,Z6562,Z1652,Z1652⟩,⟨(R u49 Z2530 49),Z7448,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3616⟩,⟨⟨Z989,(R Z5086 u78 78),Z989,Z989⟩,⟨(R Z1939 u102 102),(R Z6822 u88 88),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u120 Z2771 120),(R (R Z7643 u30 30) u88 88),(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z3868⟩⟩,⟨⟨⟨Z177,(R Z4166 u78 78),Z177,Z177⟩,⟨(R (R u23 Z1170 23) u31 31),Z5692,(R (R u23 Z1170 23) u31 31),(R (R u23 Z1170 23) u31 31)⟩,⟨(R u43 Z2223 43),(R Z7054 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z3100 u128 128)⟩,⟨⟨Z366,Z4769,Z366,Z366⟩,⟨Z1408,(R (R Z6230 u64 64) u128 128),Z1408,Z1408⟩,⟨(R u109 Z2361 109),(R Z7325 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3412⟩,⟨⟨Z758,(R (R Z4993 u12 12) u76 76),Z758,Z758⟩,⟨(R u38 Z1742 38),Z6629,(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R u49 Z2579 49),(R Z7489 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3680⟩,⟨⟨Z1005,(R Z5156 u78 78),Z1005,Z1005⟩,⟨Z1996,(R (R Z6877 u64 64) u128 128),Z1996,Z1996⟩,⟨(R u120 Z2878 120),(R (R (R Z7672 u64 64) u88 88) u128 128),(R u120 Z2878 120),(R u120 Z2878 120)⟩,(R Z3978 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4062 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1042,Z5207,Z1042,Z1042⟩,⟨Z2056,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2056,Z2056⟩,⟨(R Z2970 u26 26),(R (R Z7771 u30 30) u31 31),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u65 Z233 65),Z4566,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1290 90),Z5854,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u43 Z2245 43),Z7104,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z3183 u30 30)⟩,⟨⟨(R Z405 u88 88),Z4903,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1457,Z6334,Z1457,Z1457⟩,⟨(R Z2484 u128 128),(R (R (R Z7382 u16 16) u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3495⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5036 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1853,Z6725,Z1853,Z1853⟩,⟨Z2662,(R (R Z7551 u64 64) u128 128),Z2662,Z2662⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4099 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1108,Z5302,Z1108,Z1108⟩,⟨(R Z2097 u102 102),(R Z6975 u88 88),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨(R u90 Z2992 90),(R Z7797 u31 31),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R Z296 u102 102),Z4688,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u90 Z1350 90),(R Z5998 u31 31),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u45 Z2311 45),Z7155,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R (R Z3236 u31 31) u64 64)⟩,⟨⟨(R u107 Z551 107),(R (R Z4927 u12 12) u76 76),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1620 u87 87) u93 93),Z6506,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u113 Z2516 113),(R Z7415 u31 31),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3574⟩,⟨⟨(R u23 Z941 23),(R Z5058 u78 78),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1883,(R (R Z6792 u64 64) u128 128),Z1883,Z1883⟩,⟨(R u113 Z2714 113),(R Z7601 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4119 u12 12) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1147 u88 88),Z5476,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2204,(R Z7010 u31 31),Z2204,Z2204⟩,⟨(R u107 Z3045 107),Z7843,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4749 u12 12) u76 76),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1388,Z6142,Z1388,Z1388⟩,⟨(R u45 Z2330 45),(R Z7302 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3351⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z4950 u12 12) u76 76),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R Z1672 u88 88),(R Z6577 u30 30),(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R u113 Z2550 113),(R Z7454 u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3620⟩,⟨⟨Z993,(R Z5095 u78 78),Z993,Z993⟩,⟨(R u38 Z1950 38),Z6843,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨Z2787,(R Z7649 u88 88),Z2787,Z2787⟩,Z3876⟩⟩,⟨⟨⟨Z186,(R Z4180 u78 78),Z186,Z186⟩,⟨(R u23 Z1203 23),Z5701,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u107 Z2227 107),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z3104 u128 128)⟩,⟨⟨Z376,Z4794,Z376,Z376⟩,⟨Z1412,(R (R Z6257 u16 16) u30 30),Z1412,Z1412⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7329 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3451⟩,⟨⟨Z774,(R (R Z4999 u12 12) u76 76),Z774,Z774⟩,⟨(R Z1779 u102 102),Z6642,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2605 113),(R Z7502 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3707⟩,⟨⟨Z1009,(R Z5172 u78 78),Z1009,Z1009⟩,⟨Z2020,(R Z6885 u16 16),Z2020,Z2020⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R (R Z7681 u64 64) u88 88) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4049 u12 12) u76 76) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1024,(R Z5180 u78 78),Z1024,Z1024⟩,⟨Z2041,Z6895,Z2041,Z2041⟩,⟨(R u113 Z2924 113),(R (R (R Z7740 u30 30) u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z192 u76 76),Z4216,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1212,Z5772,Z1212,Z1212⟩,⟨(R u107 Z2233 107),Z7075,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u109 Z3134 109)⟩,⟨⟨Z383,Z4812,Z383,Z383⟩,⟨Z1431,(R (R (R Z6290 u16 16) u64 64) u128 128),Z1431,Z1431⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z7335 u16 16) u31 31) u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3458⟩,⟨⟨Z813,(R (R Z5015 u12 12) u76 76),Z813,Z813⟩,⟨(R u43 Z1789 43),Z6674,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2617 113),(R Z7509 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4076 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1091 u87 87),Z5271,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2067,Z6942,Z2067,Z2067⟩,⟨(R u90 Z2979 90),(R Z7778 u30 30),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u38 Z256 38),Z4582,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R u90 Z1338 90),(R (R Z5950 u64 64) u128 128),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u107 Z2270 107),(R Z7115 u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3202⟩,⟨⟨Z466,(R (R (R Z4911 u12 12) u76 76) u78 78),Z466,Z466⟩,⟨(R (R u29 Z1492 29) u31 31),Z6362,(R (R u29 Z1492 29) u31 31),(R (R u29 Z1492 29) u31 31)⟩,⟨(R u49 Z2499 49),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3536⟩,⟨⟨(R Z904 u26 26),(R (R Z5042 u12 12) u76 76),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1862,(R Z6739 u30 30),Z1862,Z1862⟩,⟨Z2669,(R Z7568 u88 88),Z2669,Z2669⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4104 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1127,Z5398,Z1127,Z1127⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6994,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u43 Z3011 43),(R Z7809 u31 31),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u23 Z308 23),(R (R (R Z4733 u12 12) u76 76) u78 78),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u90 Z1355 90),Z6018,(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u109 Z2316 109),(R Z7175 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z559 u76 76),(R (R Z4934 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1625,(R Z6534 u30 30),Z1625,Z1625⟩,⟨(R u49 Z2523 49),(R (R Z7426 u31 31) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3589⟩,⟨⟨Z971,(R Z5068 u78 78),Z971,Z971⟩,⟨Z1888,(R Z6809 u30 30),Z1888,Z1888⟩,⟨(R u113 Z2726 113),(R (R (R Z7611 u31 31) u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3854⟩⟩,⟨⟨⟨Z160,(R Z4132 u78 78),Z160,Z160⟩,⟨(R u23 Z1155 23),Z5500,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u43 Z2213 43),Z7024,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3076⟩,⟨⟨Z354,(R Z4756 u78 78),Z354,Z354⟩,⟨Z1395,(R (R Z6166 u64 64) u128 128),Z1395,Z1395⟩,⟨(R u45 Z2335 45),(R Z7317 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3373⟩,⟨⟨(R Z746 u16 16),(R (R Z4959 u12 12) u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1677 u88 88) u128 128),(R (R (R Z6597 u30 30) u64 64) u128 128),(R (R Z1677 u88 88) u128 128),(R (R Z1677 u88 88) u128 128)⟩,⟨(R u113 Z2555 113),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3654⟩,⟨⟨Z998,(R Z5129 u78 78),Z998,Z998⟩,⟨(R u38 Z1962 38),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨(R u120 Z2818 120),(R (R Z7655 u30 30) u88 88),(R u120 Z2818 120),(R u120 Z2818 120)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4053 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1031,(R Z5186 u78 78),Z1031,Z1031⟩,⟨Z2047,(R (R Z6916 u64 64) u128 128),Z2047,Z2047⟩,⟨Z2942,Z7748,Z2942,Z2942⟩⟩,⟨⟨(R u1 Z200 1),Z4359,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1227 u56 56),Z5788,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u107 Z2238 107),(R Z7086 u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u109 Z3145 109)⟩,⟨⟨Z392,Z4869,Z392,Z392⟩,⟨(R u90 Z1443 90),Z6306,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7357 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3464⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R (R Z5020 u12 12) u76 76),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨(R u107 Z1819 107),Z6694,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2650 u56 56),(R (R Z7530 u64 64) u128 128),(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4084 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1096,Z5278,Z1096,Z1096⟩,⟨(R u120 Z2083 120),(R Z6959 u88 88),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u90 Z2985 90),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u38 Z265 38),Z4598,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨(R u90 Z1342 90),Z5970,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2276 107),(R Z7138 u30 30),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u90 Z505 90),(R (R (R Z4916 u12 12) u76 76) u78 78),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1563 90),Z6378,(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u113 Z2508 113),Z7405,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3547⟩,⟨⟨(R u90 Z920 90),(R (R Z5048 u12 12) u76 76),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1867,(R Z6766 u16 16),Z1867,Z1867⟩,⟨Z2674,Z7585,Z2674,Z2674⟩,Z3793⟩⟩,⟨⟨⟨Z88,(R (R Z4112 u12 12) u76 76),Z88,Z88⟩,⟨Z1138,Z5409,Z1138,Z1138⟩,⟨Z2175,(R (R Z7001 u30 30) u31 31),Z2175,Z2175⟩,⟨(R u107 Z3031 107),Z7824,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z328,(R (R Z4739 u12 12) u76 76),Z328,Z328⟩,⟨(R u90 Z1359 90),Z6110,(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u109 Z2323 109),(R (R Z7256 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3317⟩,⟨⟨(R u109 Z657 109),(R (R Z4940 u12 12) u76 76),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),Z6550,(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R u49 Z2527 49),(R Z7431 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3613⟩,⟨⟨(R Z985 u87 87),(R Z5076 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u45 Z1904 45),(R (R Z6817 u64 64) u128 128),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R Z2756 u56 56),(R (R Z7622 u64 64) u128 128),(R Z2756 u56 56),(R Z2756 u56 56)⟩,Z3861⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4154 u78 78),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u23 Z1164 23),Z5671,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u43 Z2218 43),(R (R Z7030 u64 64) u128 128),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3094⟩,⟨⟨Z360,(R Z4765 u78 78),Z360,Z360⟩,⟨Z1403,Z6214,Z1403,Z1403⟩,⟨(R u45 Z2339 45),(R Z7322 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3393⟩,⟨⟨Z753,(R (R Z4964 u12 12) u76 76),Z753,Z753⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6618 u31 31),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2574,Z7480,Z2574,Z2574⟩,Z3675⟩,⟨⟨Z1002,(R Z5152 u78 78),Z1002,Z1002⟩,⟨(R u38 Z1967 38),Z6863,(R u38 Z1967 38),(R u38 Z1967 38)⟩,⟨(R u120 Z2867 120),(R (R (R (R Z7666 u31 31) u64 64) u88 88) u128 128),(R u120 Z2867 120),(R u120 Z2867 120)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4058 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1038 u88 88),Z5203,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u38 Z2051 38),(R (R Z6923 u16 16) u30 30),(R u38 Z2051 38),(R u38 Z2051 38)⟩,⟨Z2957,Z7760,Z2957,Z2957⟩⟩,⟨⟨(R u65 Z226 65),Z4554,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1278 u26 26),Z5838,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2242,(R Z7098 u30 30),Z2242,Z2242⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R Z402 u88 88),Z4895,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u90 Z1450 90),Z6322,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨Z2479,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2479,Z2479⟩,Z3489⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5026 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1837,Z6713,Z1837,Z1837⟩,⟨(R u120 Z2659 120),(R Z7536 u30 30),(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4096 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1102,Z5295,Z1102,Z1102⟩,⟨Z2093,(R (R Z6970 u64 64) u128 128),Z2093,Z2093⟩,⟨Z2989,(R (R (R Z7793 u30 30) u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨Z285,Z4620,Z285,Z285⟩,⟨(R u90 Z1347 90),(R Z5984 u88 88),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u45 Z2301 45),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3211⟩,⟨⟨(R u43 Z530 43),(R (R Z4921 u12 12) u76 76),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1608,(R (R Z6398 u64 64) u128 128),Z1608,Z1608⟩,⟨(R u113 Z2512 113),(R Z7411 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3560⟩,⟨⟨(R u90 Z926 90),(R (R Z5055 u12 12) u76 76),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1878,(R Z6781 u88 88),Z1878,Z1878⟩,⟨(R u113 Z2708 113),(R Z7598 u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4116 u12 12) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1144 u88 88),Z5417,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2201,(R Z7007 u30 30),Z2201,Z2201⟩,⟨(R u107 Z3041 107),(R (R Z7832 u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z341,(R (R Z4745 u12 12) u76 76),Z341,Z341⟩,⟨(R Z1382 u31 31),(R Z6134 u30 30),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u109 Z2327 109),(R (R Z7295 u16 16) u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3325⟩,⟨⟨Z689,(R (R Z4946 u12 12) u76 76),Z689,Z689⟩,⟨Z1654,(R (R Z6570 u30 30) u31 31),Z1654,Z1654⟩,⟨(R u49 Z2531 49),Z7449,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3617⟩,⟨⟨Z990,(R Z5087 u78 78),Z990,Z990⟩,⟨(R u38 Z1944 38),(R Z6823 u88 88),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u120 Z2773 120),(R Z7646 u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z3873⟩⟩,⟨⟨⟨Z179,(R Z4168 u78 78),Z179,Z179⟩,⟨(R (R u23 Z1172 23) u31 31),Z5693,(R (R u23 Z1172 23) u31 31),(R (R u23 Z1172 23) u31 31)⟩,⟨(R u43 Z2224 43),(R Z7055 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z3101 u128 128)⟩,⟨⟨Z369,Z4774,Z369,Z369⟩,⟨Z1409,(R Z6233 u16 16),Z1409,Z1409⟩,⟨(R (R Z2381 u78 78) u102 102),(R Z7326 u16 16),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,Z3417⟩,⟨⟨Z764,(R (R Z4995 u12 12) u76 76),Z764,Z764⟩,⟨Z1745,Z6630,Z1745,Z1745⟩,⟨(R u113 Z2602 113),(R Z7492 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3682⟩,⟨⟨Z1006,(R Z5158 u78 78),Z1006,Z1006⟩,⟨Z2006,(R (R Z6880 u64 64) u128 128),Z2006,Z2006⟩,⟨(R (R u120 Z2887 120) u128 128),(R Z7673 u88 88),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩,(R Z3980 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4064 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u29 (R u23 Z1044 23) 29),Z5219,(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨Z2058,Z6933,Z2058,Z2058⟩,⟨(R Z2971 u26 26),(R (R Z7772 u30 30) u31 31),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u65 Z237 65),Z4568,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1306 u93 93),Z5855,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u43 Z2247 43),(R (R Z7109 u30 30) u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4904 u12 12) u76 76) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1464 u76 76),Z6338,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R Z2485 u128 128),(R (R (R Z7387 u16 16) u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3496⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5037 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1856,(R (R Z6730 u64 64) u128 128),Z1856,Z1856⟩,⟨Z2663,(R (R Z7556 u64 64) u128 128),Z2663,Z2663⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4100 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1111,Z5310,Z1111,Z1111⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6976 u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2993,(R Z7798 u31 31),Z2993,Z2993⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4700,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u90 Z1351 90),Z6002,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u45 Z2312 45),(R (R Z7162 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3237 u31 31)⟩,⟨⟨(R u107 Z554 107),(R (R Z4928 u12 12) u76 76),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1621 u93 93),Z6510,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2518 113),Z7419,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3575⟩,⟨⟨Z944,(R Z5063 u78 78),Z944,Z944⟩,⟨Z1884,(R Z6794 u88 88),Z1884,Z1884⟩,⟨(R u113 Z2718 113),(R Z7602 u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4120 u12 12) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u23 Z1149 23),Z5478,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2205,(R Z7012 u31 31),Z2205,Z2205⟩,⟨Z3052,(R (R Z7845 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4750 u12 12) u76 76),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1391,Z6150,Z1391,Z1391⟩,⟨(R u45 (R u38 Z2331 38) 45),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,Z3352⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4951 u12 12) u76 76),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R (R Z1673 u88 88) u128 128),(R Z6582 u30 30),(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,⟨(R u113 Z2551 113),(R Z7455 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3637⟩,⟨⟨Z994,(R Z5096 u78 78),Z994,Z994⟩,⟨(R u38 Z1953 38),(R (R Z6847 u64 64) u128 128),(R u38 Z1953 38),(R u38 Z1953 38)⟩,⟨(R u23 Z2806 23),(R (R (R Z7651 u64 64) u88 88) u128 128),(R u23 Z2806 23),(R u23 Z2806 23)⟩,Z3878⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4184 u78 78),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u23 Z1204 23),Z5754,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u107 Z2228 107),Z7068,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3105⟩,⟨⟨(R Z377 u16 16),Z4801,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1413,(R (R Z6264 u16 16) u31 31),Z1413,Z1413⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7330 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3452⟩,⟨⟨Z775,(R (R Z5000 u12 12) u76 76),Z775,Z775⟩,⟨(R Z1780 u102 102),Z6646,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2612 113),(R (R Z7503 u30 30) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3708⟩,⟨⟨Z1017,(R Z5173 u78 78),Z1017,Z1017⟩,⟨Z2021,Z6886,Z2021,Z2021⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R (R Z7684 u64 64) u88 88) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩,Z4012⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30942 ok30942)
