import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s41078 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309863) (lf 8707746005082144538672) (lf 77978150488493595035746308)) (node (lf 10551960982613777399822) (lf 9297843639466133225488) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 7010609527555859234970) (lf 1008898681950699560) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12986944728738600517712) (lf 855785093665898508) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 92918464454791) (lf 3408225) (lf 8781713142954398154832) (lf 92918464454791)) (node (lf 128105521160359) (lf 918817891967795224) (lf 128105521160359) (lf 128105521160359)) (node (lf 99135754527523827993837576) (lf 1008908577555349562) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638249700) (lf 103366442254356) (lf 15638249700) (lf 15638249700))) (node (node (lf 2080497671) (lf 1134990677303123992) (lf 2080497671) (lf 2080497671)) (node (lf 8707655931444491223180) (lf 954849988058529820) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 936862535504150670) (lf 14161313828) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16846315699) (lf 15570763880) (lf 16846315699) (lf 16846315699))) (node (node (lf 83418980732527781374738436) (lf 1135006070465912884) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 64324987412501) (lf 7822176178857304195102) (lf 64324987412501) (lf 64324987412501)) (node (lf 974871) (lf 8781388844198808289288) (lf 974871) (lf 974871)) (node (lf 16980484317) (lf 846770199574429734) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 1089541) (lf 3522869) (lf 1044938479589195826) (lf 1089541)) (node (lf 1466531) (lf 711647910256951312) (lf 1466531) (lf 1466531)) (node (lf 4362592315) (lf 9297996777246626889772) (lf 4362592315) (lf 4362592315)) (node (lf 1990891) (lf 91268994875406) (lf 1990891) (lf 1990891))) (node (node (lf 9597722763) (lf 3441009) (lf 9597722763) (lf 9597722763)) (node (lf 8560118009301034123400) (lf 6346436649659320827928) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 42336231399437) (lf 113254932742208) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234301610) (lf 12349374500) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 927828394254614662) (lf 10939334684) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 4228210703) (lf 94562832187420) (lf 4228210703) (lf 4228210703)) (node (lf 5436448841) (lf 1062965521542905892) (lf 5436448841) (lf 5436448841)) (node (lf 139104664576181) (lf 127556503011396) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 2080579607) (lf 112155286831139) (lf 2080579607) (lf 2080579607)) (node (lf 103916265447573) (lf 9297969747952281223198) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510288921) (lf 1044936277747367944) (lf 6510288921) (lf 6510288921)) (node (lf 3293443) (lf 8707908129171172032550) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221601413) (lf 3342661) (lf 1098992670636671056) (lf 13221601413)) (node (lf 6641602578041397330052) (lf 7527082309176361648144) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1614019) (lf 837768491032854580) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 8781415869095107444750) (lf 6778560549) (lf 6778560549))) (node (node (lf 24740957921293) (lf 3219847) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941055131685) (lf 837753098406936600) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301381) (lf 1008918473160097864) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104127393965) (lf 129753513033766) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 114910844559503) (lf 107212987498526) (lf 114910844559503) (lf 114910844559503)) (node (lf 532529) (lf 918836583665713180) (lf 532529) (lf 532529)) (node (lf 123159329734800) (lf 116012436914256) (lf 123159329734800) (lf 123159329734800)) (node (lf 206716105818200) (lf 8781397866791225835556) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 10330573011789929414664) (lf 112163272884296) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12819308711) (lf 954849988058873886) (lf 12819308711) (lf 12819308711)) (node (lf 1810635) (lf 8707529812508821061644) (lf 1810635) (lf 1810635)) (node (lf 3440913) (lf 936852087995236394) (lf 3440913) (lf 3440913)))) (node (node (node (lf 7305658333200028598407) (lf 3457359) (lf 1071971073140834384) (lf 7305658333200028598407)) (node (lf 57727112241161) (lf 1134986279256588304) (lf 57727112241161) (lf 57727112241161)) (node (lf 1026937276495052932) (lf 1008905279020531764) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040927463) (lf 114359142055956) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552868493) (lf 107212047908880) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915460059301) (lf 1134990677303164952) (lf 103915460059301) (lf 103915460059301)) (node (lf 61028197556295) (lf 116011094310920) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449976913) (lf 104465416306736) (lf 7449976913) (lf 7449976913))) (node (node (lf 12013756563) (lf 107213926957100) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 927853678659469340) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 828743704423596040) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056379) (lf 855785095276511268) (lf 2056379) (lf 2056379))) (node (node (lf 3959676955) (lf 1008922871206674467) (lf 3959676955) (lf 3959676955)) (node (lf 11584834533905444192282) (lf 774711499716657192) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 8389369941) (lf 8707601870102859120652) (lf 8389369941) (lf 8389369941)) (node (lf 3440925) (lf 1062950678941237296) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335429) (lf 3244331) (lf 8707800048277673082928) (lf 1335429)) (node (lf 87421510402190) (lf 810727101253779472) (lf 87421510402190) (lf 87421510402190)) (node (lf 9224218816401005428890) (lf 1008898681950765096) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101272273) (lf 1098979473544347660) (lf 15101272273) (lf 15101272273))) (node (node (lf 92919001325701) (lf 3514795) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104984289445) (lf 1134990677302804504) (lf 128104984289445) (lf 128104984289445)) (node (lf 5302231115) (lf 1008908577555415098) (lf 5302231115) (lf 5302231115)) (node (lf 15638233256) (lf 1062950677062189076) (lf 15638233256) (lf 15638233256))) (node (node (lf 87420906365067) (lf 92361661374492) (lf 87420906365067) (lf 87420906365067)) (node (lf 3288686631) (lf 810740295393411100) (lf 3288686631) (lf 3288686631)) (node (lf 1712209) (lf 14161428530) (lf 1712209) (lf 1712209)) (node (lf 7852679253) (lf 12752224318) (lf 7852679253) (lf 7852679253))) (node (node (lf 117110136283283) (lf 927848738104918074) (lf 117110136283283) (lf 117110136283283)) (node (lf 1387172460461588500) (lf 774706002158518302) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1777815) (lf 846767998537875464) (lf 1777815) (lf 1777815)) (node (lf 9335178535360133824700) (lf 846773498109362214) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1409392645) (lf 3375425) (lf 127555966795880) (lf 1409392645)) (node (lf 55528357404677) (lf 8264852992934283558928) (lf 55528357404677) (lf 55528357404677)) (node (lf 12819325087) (lf 954857684640202796) (lf 12819325087) (lf 12819325087)) (node (lf 1990819) (lf 12617629710) (lf 1990819) (lf 1990819))) (node (node (lf 10403045515) (lf 3539313) (lf 10403045515) (lf 10403045515)) (node (lf 3959775243) (lf 8264898033328603856920) (lf 3959775243) (lf 3959775243)) (node (lf 100344827939109294114947140) (lf 927853678659469376) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315693613) (lf 114360215797796) (lf 7315693613) (lf 7315693613))) (node (node (lf 44531361898509) (lf 113262784528412) (lf 44531361898509) (lf 44531361898509)) (node (lf 7449600015) (lf 1008900880973791260) (lf 7449600015) (lf 7449600015)) (node (lf 6510223433) (lf 116011094638640) (lf 6510223433) (lf 6510223433)) (node (lf 139104664330421) (lf 134154378182736) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10268893331) (lf 113254932676643) (lf 10268893331) (lf 10268893331)) (node (lf 134702591025301) (lf 7600896314765679738910) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101272277) (lf 882808890184990728) (lf 15101272277) (lf 15101272277)) (node (lf 3514795) (lf 7010555475006696325162) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7231862348606289805445) (lf 3457353) (lf 1099009163311087726) (lf 7231862348606289805445)) (node (lf 8412526040113556504708) (lf 9297969740255699828752) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 46734412161093) (lf 7822257255745224917044) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241477) (lf 1098979473678565390) (lf 15638241477) (lf 15638241477))) (node (node (lf 42334217674757) (lf 3441021) (lf 42334217674757) (lf 42334217674757)) (node (lf 59926403964965) (lf 8264979098121896673304) (lf 59926403964965) (lf 59926403964965)) (node (lf 121510062301325) (lf 1135020364117164104) (lf 121510062301325) (lf 121510062301325)) (node (lf 1135037413930401964) (lf 12349423658) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 114910844559497) (lf 954849988058832926) (lf 114910844559497) (lf 114910844559497)) (node (lf 4362477613) (lf 1135009369000722460) (lf 4362477613) (lf 4362477613)) (node (lf 1728707) (lf 130856045215854) (lf 1728707) (lf 1728707)) (node (lf 2056315) (lf 8560054952304818077732) (lf 2056315) (lf 2056315))) (node (node (lf 1261056275853246472) (lf 138551552344136) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 104465954128022) (lf 7822338308443889827870) (lf 104465954128022) (lf 104465954128022)) (node (lf 2056403) (lf 97865930522636) (lf 2056403) (lf 2056403)) (node (lf 3358995) (lf 8707746001783609655338) (lf 3358995) (lf 3358995)))) (node (node (node (lf 40134925950983) (lf 3391829) (lf 1099005865044639848) (lf 40134925950983)) (node (lf 57727649128457) (lf 7822338300747308433424) (lf 57727649128457) (lf 57727649128457)) (node (lf 4899528711) (lf 8265060178308352278580) (lf 4899528711) (lf 4899528711)) (node (lf 16040911015) (lf 828752501322055700) (lf 16040911015) (lf 16040911015))) (node (node (lf 918828891648401546) (lf 107212584484888) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 130303739125901) (lf 7822347312344609701912) (lf 130303739125901) (lf 130303739125901)) (node (lf 100949364644900102929432590) (lf 950350790235832332) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449747505) (lf 129754184122416) (lf 7449747505) (lf 7449747505))) (node (node (lf 46730922074131) (lf 1135001675037114412) (lf 46730922074131) (lf 46730922074131)) (node (lf 12550840499) (lf 954876376337989660) (lf 12550840499) (lf 12550840499)) (node (lf 9003002018649834406036) (lf 96766150443016) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 14020088513050675347548) (lf 1098979475154960420) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12550627475) (lf 1135023667417153620) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124557991190806554) (lf 9297933724652820332584) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8389369885) (lf 6494019602851450667020) (lf 8389369885) (lf 8389369885)) (node (lf 3359007) (lf 882808892869345328) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335431) (lf 3457325) (lf 9003056039848619868208) (lf 1335431)) (node (lf 855771350710796430) (lf 918813493921284112) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 139100906021037) (lf 9298113868637915480104) (lf 139100906021037) (lf 139100906021037)) (node (lf 1925349) (lf 1044938477039058956) (lf 1925349) (lf 1925349))) (node (node (lf 756683911430455428) (lf 3342691) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 101716705222793) (lf 6862900447727854010392) (lf 101716705222793) (lf 101716705222793)) (node (lf 13893214411) (lf 9298077849736501100602) (lf 13893214411) (lf 13893214411)) (node (lf 16846266603) (lf 1098981673104474132) (lf 16846266603) (lf 16846266603))) (node (node (lf 113810124972175) (lf 107214463729692) (lf 113810124972175) (lf 113810124972175)) (node (lf 4228259879) (lf 918826688060915740) (lf 4228259879) (lf 4228259879)) (node (lf 44535523155985) (lf 1540179) (lf 44535523155985) (lf 44535523155985)) (node (lf 8389566517) (lf 15839232108) (lf 8389566517) (lf 8389566517))) (node (node (lf 117110136283269) (lf 1008908577555300387) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702591025331) (lf 9297933719155262193694) (lf 134702591025331) (lf 134702591025331)) (node (lf 118761350283414) (lf 846770197561163784) (lf 118761350283414) (lf 118761350283414)) (node (lf 16779165886) (lf 1044936279760633894) (lf 16779165886) (lf 16779165886)))) (node (node (node (lf 4630683653) (lf 3506497) (lf 936853188446388286) (lf 4630683653)) (node (lf 88255274414894044026257412) (lf 7822176171160722800656) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 175926223028272) (lf 927836086473392172) (lf 175926223028272) (lf 175926223028272)) (node (lf 7852597349) (lf 129751902421006) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624500363) (lf 3375481) (lf 13624500363) (lf 13624500363)) (node (lf 129205167038635) (lf 8264916047727113371672) (lf 129205167038635) (lf 129205167038635)) (node (lf 100344827939107644646129676) (lf 954876376337989696) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68726792233005) (lf 134151425392676) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10035389090457605750796) (lf 123156241842204) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1450033) (lf 98960878764060) (lf 1450033) (lf 1450033)) (node (lf 123709085573325) (lf 1044951123838697520) (lf 123709085573325) (lf 123709085573325)) (node (lf 1135041812513849524) (lf 130857722298476) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10671546515) (lf 116553870213155) (lf 10671546515) (lf 10671546515)) (node (lf 134702322458773) (lf 86866250956830) (lf 134702322458773) (lf 134702322458773)) (node (lf 761931) (lf 1098981672299167752) (lf 761931) (lf 761931)) (node (lf 3293449) (lf 8707664936990316838954) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10134560903) (lf 3375437) (lf 1071961177536184382) (lf 10134560903)) (node (lf 15503532199) (lf 7822257235954015617040) (lf 15503532199) (lf 15503532199)) (node (lf 97926681079912863791333380) (lf 918833285130879028) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676901) (lf 1044938477173276686) (lf 15906676901) (lf 15906676901))) (node (node (lf 81000834017446539126980612) (lf 3383707) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926672416781) (lf 927825091357048856) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306960629901) (lf 8265069198701746569292) (lf 130306960629901) (lf 130306960629901)) (node (lf 909419) (lf 114360618450986) (lf 909419) (lf 909419))) (node (node (lf 936845489248256140) (lf 1008893184392585246) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 4362477585) (lf 116553870213148) (lf 4362477585) (lf 4362477585)) (node (lf 51132995510293) (lf 1044951125986181200) (lf 51132995510293) (lf 51132995510293)) (node (lf 8255332411) (lf 7231916400593078714404) (lf 8255332411) (lf 8255332411))) (node (node (lf 972861642219094152) (lf 954875276826345539) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12416622761) (lf 8265069173412979130398) (lf 12416622761) (lf 12416622761)) (node (lf 2056347) (lf 107761535320076) (lf 2056347) (lf 2056347)) (node (lf 3375385) (lf 9003074050948594499626) (lf 3375385) (lf 3375385)))) (node (node (node (lf 40133852274697) (lf 3539285) (lf 8560226103384309628990) (lf 40133852274697)) (node (lf 97318121824421) (lf 9298113855443775946768) (lf 97318121824421) (lf 97318121824421)) (node (lf 15503777927) (lf 9298086853637220974644) (lf 15503777927) (lf 15503777927)) (node (lf 860263) (lf 8707628896098669903892) (lf 860263) (lf 860263))) (node (node (lf 1140973579) (lf 83567380529176) (lf 1140973579) (lf 1140973579)) (node (lf 103915728511117) (lf 756691601501437980) (lf 103915728511117) (lf 103915728511117)) (node (lf 131405666967751) (lf 950363984375562252) (lf 131405666967751) (lf 131405666967751)) (node (lf 7047094321) (lf 12617924658) (lf 7047094321) (lf 7047094321))) (node (node (lf 15944596496389) (lf 98960543318068) (lf 15944596496389) (lf 15944596496389)) (node (lf 12550824083) (lf 1135023662652096540) (lf 12550824083) (lf 12550824083)) (node (lf 974937) (lf 127552476479496) (lf 974937) (lf 974937)) (node (lf 1711436585663037532) (lf 1044938478649671716) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 10478164980977407000588) (lf 6641512492847125954576) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 103916399648939) (lf 7822230227550390878248) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832804045) (lf 8707628891700623392780) (lf 14832804045) (lf 14832804045)) (node (lf 3490079) (lf 1071960077219250224) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597579) (lf 3309875) (lf 855785096216035378) (lf 1597579)) (node (lf 417827) (lf 1134986279256293392) (lf 417827) (lf 417827)) (node (lf 138551150198964) (lf 9297969755648862617644) (lf 138551150198964) (lf 138551150198964)) (node (lf 1925351) (lf 8707908114877520871436) (lf 1925351) (lf 1925351))) (node (node (lf 1006739467) (lf 3342701) (lf 1006739467) (lf 1006739467)) (node (lf 6789194545579406164104) (lf 7600770210677578252312) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13893197963) (lf 8265096210403906191418) (lf 13893197963) (lf 13893197963)) (node (lf 16040943819) (lf 91270471270436) (lf 16040943819) (lf 16040943819))) (node (node (lf 7600770206283894702214) (lf 4295254044) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7449485327) (lf 1134999473395925020) (lf 7449485327) (lf 7449485327)) (node (lf 6510223439) (lf 15839420524) (lf 6510223439) (lf 6510223439)) (node (lf 68727329300565) (lf 127556100358206) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 954862087049461892) (lf 4832362531) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 99517816152213) (lf 7527082316872943042590) (lf 99517816152213) (lf 99517816152213)) (node (lf 729173) (lf 7231916385199915925512) (lf 729173) (lf 729173)) (node (lf 3195139) (lf 936852087726800934) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074084997) (lf 3195205) (lf 1062957276547874884) (lf 11074084997)) (node (lf 99517145063557) (lf 774698305577123856) (lf 99517145063557) (lf 99517145063557)) (node (lf 175926223028272) (lf 9298086849239174463532) (lf 175926223028272) (lf 175926223028272)) (node (lf 7315693637) (lf 828755799454334990) (lf 7315693637) (lf 7315693637))) (node (node (lf 42332338626571) (lf 3473785) (lf 42332338626571) (lf 42332338626571)) (node (lf 1053936882281627786) (lf 7527082313574408159256) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114912724082829) (lf 1135023662652096576) (lf 114912724082829) (lf 114912724082829)) (node (lf 130307900154029) (lf 12349390886) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 97316511015053) (lf 138551552344092) (lf 97316511015053) (lf 97316511015053)) (node (lf 4362477609) (lf 1008905279020367900) (lf 4362477609) (lf 4362477609)) (node (lf 123159329751244) (lf 116011631575108) (lf 123159329751244) (lf 123159329751244)) (node (lf 974951) (lf 6494001601647080685604) (lf 974951) (lf 974951))) (node (node (lf 1237127) (lf 123156241842240) (lf 1237127) (lf 1237127)) (node (lf 9002857884217955877012) (lf 1008893184392560670) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 614427) (lf 78074720927756) (lf 614427) (lf 614427)) (node (lf 3244301) (lf 1044936280029069354) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208351879) (lf 3490125) (lf 1071964476071067716) (lf 11208351879)) (node (lf 22542605918217) (lf 918813493921579024) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111747289221) (lf 1135006070465888308) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 93468420816916) (lf 1892455) (lf 1892455))) (node (node (lf 112709673787531) (lf 837748699420712976) (lf 112709673787531) (lf 112709673787531)) (node (lf 97318390292645) (lf 918817891968155672) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132620) (lf 9298113889528636407886) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943823) (lf 134151828045866) (lf 16040943823) (lf 16040943823))) (node (node (lf 82814444134824463330082835) (lf 927848736896958504) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 97318323159184) (lf 113254932742172) (lf 97318323159184) (lf 97318323159184)) (node (lf 102762974726248130400632852) (lf 828739306377019400) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980599019) (lf 9002803831672416895012) (lf 16980599019) (lf 16980599019))) (node (node (lf 972878684850651272) (lf 954876376337989699) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 101716906541208) (lf 9298167906335885885470) (lf 101716906541208) (lf 101716906541208)) (node (lf 6510321741) (lf 6272631652368769122316) (lf 6510321741) (lf 6510321741)) (node (lf 3490073) (lf 855785096081817648) (lf 3490073) (lf 3490073)))) (node (node (node (lf 79791760533807327459983364) (lf 3490139) (lf 9003056050843736145988) (lf 79791760533807327459983364)) (node (lf 101716705222823) (lf 810731499300290584) (lf 101716705222823) (lf 101716705222823)) (node (lf 57729259970569) (lf 102259413745722) (lf 57729259970569) (lf 57729259970569)) (node (lf 860233) (lf 8707655917696434176020) (lf 860233) (lf 860233))) (node (node (lf 5301739535) (lf 954870333587488792) (lf 5301739535) (lf 5301739535)) (node (lf 130303739076749) (lf 86865713807388) (lf 130303739076749) (lf 130303739076749)) (node (lf 113813078204559) (lf 950356288330924052) (lf 113813078204559) (lf 113813078204559)) (node (lf 1657385142991847472) (lf 1540280) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 46732801155093) (lf 954862082686615587) (lf 46732801155093) (lf 46732801155093)) (node (lf 8929061900174174208146) (lf 6862945487022662680606) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 679959) (lf 6493992579054663139336) (lf 679959) (lf 679959)) (node (lf 139105067245805) (lf 8560226089090658467876) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1279072873654419468) (lf 7526956208386795044880) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 105015911276699) (lf 92363809095720) (lf 105015911276699) (lf 105015911276699)) (node (lf 778319) (lf 8707655913298387664908) (lf 778319) (lf 778319)) (node (lf 3309861) (lf 8707718983484380266544) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 1106053) (lf 3424553) (lf 8781532981377116962864) (lf 1106053)) (node (lf 10551960982613777367054) (lf 711647907975233552) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 9224227824150620029098) (lf 1134999473396121640) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1585320401457348696) (lf 882806691430170636) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 92919001325703) (lf 3440993) (lf 8781713156148537688168) (lf 92919001325703)) (node (lf 128104447402121) (lf 927825091356753944) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135754527527676485877768) (lf 1135009369000771642) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 128108541542568) (lf 855785094202769428) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 43432789794823) (lf 1135014318682636312) (lf 43432789794823) (lf 43432789794823)) (node (lf 8707709976289488486540) (lf 1008893184392282140) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1071971074416656526) (lf 14161330214) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1126034063570387122) (lf 15839199340) (lf 1126034063570387122) (lf 1126034063570387122))) (node (node (lf 83418980840614172431630340) (lf 102258876825635) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64324987297813) (lf 8264898036627138740254) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038938879508502) (lf 6272640657369000624136) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16980484285) (lf 8560054953404329705510) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 872488965) (lf 3359035) (lf 1098981675117740082) (lf 872488965)) (node (lf 1351717) (lf 711647910793822224) (lf 1351717) (lf 1351717)) (node (lf 35738356244511) (lf 94562832351276) (lf 35738356244511) (lf 35738356244511)) (node (lf 1925315) (lf 93468018163726) (lf 1925315) (lf 1925315))) (node (node (lf 10403029131) (lf 3457393) (lf 10403029131) (lf 10403029131)) (node (lf 8560118009301034107016) (lf 756688304577249304) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 59928551710733) (lf 116553870278720) (lf 59928551710733) (lf 59928551710733)) (node (lf 1941613) (lf 12617809956) (lf 1941613) (lf 1941613))) (node (node (lf 1187857) (lf 13086818332) (lf 1187857) (lf 1187857)) (node (lf 7449436175) (lf 918828887084204060) (lf 7449436175) (lf 7449436175)) (node (lf 6510223437) (lf 116011094556710) (lf 6510223437) (lf 6510223437)) (node (lf 134706483601589) (lf 129755526299716) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1677910023) (lf 112161125400640) (lf 1677910023) (lf 1677910023)) (node (lf 134702859493557) (lf 837756396404949022) (lf 134702859493557) (lf 134702859493557)) (node (lf 729161) (lf 1062950676256882696) (lf 729161) (lf 729161)) (node (lf 3318163) (lf 8781695105466144456742) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 3375433) (lf 1062977067757174888) (lf 11074183301)) (node (lf 8412526040113757855906) (lf 7600869285471334072336) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1630403) (lf 837768491569725492) (lf 1630403) (lf 1630403)) (node (lf 107598678076773038304034852) (lf 846773496498749454) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 42333143965709) (lf 3375485) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941055131661) (lf 7527109335172172431384) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323589) (lf 1135019264605519944) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135037413930598604) (lf 130853024677926) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 97316510998665) (lf 927848736225869854) (lf 97316510998665) (lf 97316510998665)) (node (lf 401425) (lf 927843783054671900) (lf 401425) (lf 401425)) (node (lf 696403) (lf 127555966140499) (lf 696403) (lf 696403)) (node (lf 1693418338862825560) (lf 6494019616045590200356) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 1261056275853262868) (lf 113262784528456) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12416508055) (lf 1008893184392626206) (lf 12416508055) (lf 12416508055)) (node (lf 2056413) (lf 90169349013516) (lf 2056413) (lf 2056413)) (node (lf 3457297) (lf 1044938479052324906) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1122313) (lf 3490127) (lf 1098992670905106512) (lf 1122313)) (node (lf 26940786647049) (lf 918813493921644560) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412670172895966150788) (lf 1135006070465953844) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257863) (lf 127553281785876) (lf 15638257863) (lf 15638257863))) (node (node (lf 112711552835717) (lf 954842291477176336) (lf 112711552835717) (lf 112711552835717)) (node (lf 95119232770189) (lf 7600977376260437671960) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929465414) (lf 1062965519663857672) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449976881) (lf 107763951239216) (lf 7449976881) (lf 7449976881))) (node (node (lf 7748434236364146507923) (lf 918841537910636588) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 32439150206995) (lf 954875276826345500) (lf 32439150206995) (lf 32439150206995)) (node (lf 134704470204565) (lf 90169080578056) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846315707) (lf 936849888569327652) (lf 16846315707) (lf 16846315707))) (node (node (lf 10671579283) (lf 1008922875703066708) (lf 10671579283) (lf 10671579283)) (node (lf 11585104751532957909034) (lf 7527046293573482151976) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6241820701) (lf 828753600296828940) (lf 6241820701) (lf 6241820701)) (node (lf 3473693) (lf 1071957878195994672) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597573) (lf 3309867) (lf 8781587024572645507120) (lf 1597573)) (node (lf 104464276209814) (lf 837748699420655632) (lf 104464276209814) (lf 104464276209814)) (node (lf 9224227823600260169882) (lf 1134999473396187176) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709823844560) (lf 855787292689154060) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 92919001391241) (lf 3539297) (lf 92919001391241) (lf 92919001391241)) (node (lf 101716168319113) (lf 6198817661073102192664) (lf 101716168319113) (lf 101716168319113)) (node (lf 5167996939) (lf 1135009369000837178) (lf 5167996939) (lf 5167996939)) (node (lf 7449976939) (lf 1098979474081218580) (lf 7449976939) (lf 7449976939))) (node (node (lf 113809185431691) (lf 92369915805724) (lf 113809185431691) (lf 113809185431691)) (node (lf 4228259883) (lf 837761893560287260) (lf 4228259883) (lf 4228259883)) (node (lf 44535523156041) (lf 1507411) (lf 44535523156041) (lf 44535523156041)) (node (lf 7852679221) (lf 13154877508) (lf 7852679221) (lf 7852679221))) (node (node (lf 99516071190661) (lf 954865381221548067) (lf 99516071190661) (lf 99516071190661)) (node (lf 103916265447603) (lf 7527046288075924013086) (lf 103916265447603) (lf 103916265447603)) (node (lf 1728711) (lf 8560036922513145774088) (lf 1728711) (lf 1728711)) (node (lf 2056431) (lf 7674638259462424887334) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2483134469) (lf 3408193) (lf 129754990051436) (lf 2483134469)) (node (lf 88253503491431971867082756) (lf 9297870661063897497616) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564859) (lf 1008900880973955116) (lf 1564859) (lf 1564859)) (node (lf 8929278100447367282850) (lf 104463134605326) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476787339) (lf 3277173) (lf 11476787339) (lf 11476787339)) (node (lf 7181131819) (lf 9297915701458217795608) (lf 7181131819) (lf 7181131819)) (node (lf 100344237589254090412032012) (lf 954875276826345536) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8389501005) (lf 127554355527716) (lf 8389501005) (lf 8389501005))) (node (node (lf 26939175854089) (lf 116559171977244) (lf 26939175854089) (lf 26939175854089)) (node (lf 11142328850567661961254) (lf 1135001672419213340) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 53331750363153) (lf 950363986791481392) (lf 53331750363153) (lf 53331750363153)) (node (lf 134705544077493) (lf 129757942218856) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10671562903) (lf 113260637044800) (lf 10671562903) (lf 10671562903)) (node (lf 103915996881045) (lf 7822257243650597011486) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564368537) (lf 936852085713534984) (lf 14564368537) (lf 14564368537)) (node (lf 3547567) (lf 8560081977201117233194) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006706695) (lf 3490121) (lf 882809993186279486) (lf 1006706695)) (node (lf 1368103) (lf 837748699823554576) (lf 1368103) (lf 1368103)) (node (lf 55531042054213) (lf 8264979113515059462196) (lf 55531042054213) (lf 55531042054213)) (node (lf 15638241445) (lf 855787292823371790) (lf 15638241445) (lf 15638241445))) (node (node (lf 42334217805837) (lf 3473789) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926403964941) (lf 9297996766251510611992) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306155323533) (lf 1008922871206674504) (lf 130306155323533) (lf 130306155323533)) (node (lf 9298226494919463764140) (lf 12617859114) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 792713258540826760) (lf 954870333990141982) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 3288702993) (lf 4832362524) (lf 3288702993) (lf 3288702993)) (node (lf 1990867) (lf 134154580099188) (lf 1990867) (lf 1990867)) (node (lf 8389615731) (lf 8707628904894762926116) (lf 8389615731) (lf 8389615731))) (node (node (lf 101715094446217) (lf 927853686511222860) (lf 101715094446217) (lf 101715094446217)) (node (lf 101167016493206) (lf 8265060166213724373022) (lf 101167016493206) (lf 101167016493206)) (node (lf 1728667) (lf 12349177868) (lf 1728667) (lf 1728667)) (node (lf 3178773) (lf 8560226092389193351210) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13745036271621) (lf 3424597) (lf 1071986466303623276) (lf 13745036271621)) (node (lf 10920940892388331929636) (lf 8265060158517142978576) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 6912860231) (lf 9298077846437966217268) (lf 6912860231) (lf 6912860231)) (node (lf 15503777959) (lf 846766899831537684) (lf 15503777959) (lf 15503777959))) (node (node (lf 918828891447050372) (lf 837759151089598488) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103915728511141) (lf 9298086838244058185752) (lf 103915728511141) (lf 103915728511141)) (node (lf 100949364644899552838074382) (lf 950357387305697292) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315726417) (lf 130853695766576) (lf 7315726417) (lf 7315726417))) (node (node (lf 29139004465171) (lf 1135014320024813612) (lf 29139004465171) (lf 29139004465171)) (node (lf 12148170899) (lf 1008919572671741980) (lf 12148170899) (lf 12148170899)) (node (lf 9002984002601856041108) (lf 12349145096) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1711436586065756268) (lf 855787294299766820) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12550627467) (lf 684626310076760080) (lf 12550627467) (lf 12550627467)) (node (lf 105016045559987) (lf 810740296198815784) (lf 105016045559987) (lf 105016045559987)) (node (lf 15101305045) (lf 828755799320117260) (lf 15101305045) (lf 15101305045)) (node (lf 3408159) (lf 936852088397889584) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597575) (lf 3359023) (lf 8781713125362212110384) (lf 1597575)) (node (lf 303139) (lf 927820693310242832) (lf 303139) (lf 303139)) (node (lf 139100905971885) (lf 810742495222071340) (lf 139100905971885) (lf 139100905971885)) (node (lf 1990885) (lf 1062952875548573708) (lf 1990885) (lf 1990885))) (node (node (lf 756688309476966532) (lf 3391845) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 128105521225897) (lf 711652308303462424) (lf 128105521225897) (lf 128105521225897)) (node (lf 15772262603) (lf 7822347331036307374138) (lf 15772262603) (lf 15772262603)) (node (lf 15906726091) (lf 9002947938064399990804) (lf 15906726091) (lf 15906726091))) (node (node (lf 113810124955787) (lf 102258473984028) (lf 113810124955787) (lf 113810124955787)) (node (lf 3288653839) (lf 927833887449874460) (lf 3288653839) (lf 3288653839)) (node (lf 53331750412361) (lf 1728700) (lf 53331750412361) (lf 53331750412361)) (node (lf 7852564565) (lf 15973449838) (lf 7852564565) (lf 7852564565))) (node (node (lf 810731505810817156) (lf 1008908577555374138) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103915996995749) (lf 6862999530218191224862) (lf 103915996995749) (lf 103915996995749)) (node (lf 1777753) (lf 8560054936911655288840) (lf 1777753) (lf 1777753)) (node (lf 2072801) (lf 1062950678270148646) (lf 2072801) (lf 2072801)))) (node (node (node (lf 4630814725) (lf 3522881) (lf 1044939579503476798) (lf 4630814725)) (node (lf 99517413531813) (lf 8264898028930557345808) (lf 99517413531813) (lf 99517413531813)) (node (lf 175926223028272) (lf 954857684640268332) (lf 175926223028272) (lf 175926223028272)) (node (lf 7047258181) (lf 130851414065166) (lf 7047258181) (lf 7047258181))) (node (node (lf 7453250302387237781643) (lf 3408249) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 129204227498123) (lf 9297933715856727310360) (lf 129204227498123) (lf 129204227498123)) (node (lf 100344827939109294114897932) (lf 1008919572671742016) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 110016824868412175078228012) (lf 93469628776486) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10035389090457605750792) (lf 123151745310748) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 4362477613) (lf 918833285130780700) (lf 4362477613) (lf 4362477613)) (node (lf 114912858316945) (lf 1098994319367241776) (lf 114912858316945) (lf 114912858316945)) (node (lf 1103514964915290292) (lf 134156257230956) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1237139) (lf 116559171977280) (lf 1237139) (lf 1237139)) (node (lf 6936804533563976614036) (lf 918821190502973470) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1007709) (lf 8560226073697495678984) (lf 1007709) (lf 1007709)) (node (lf 3326217) (lf 103366442434602) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208302727) (lf 3391821) (lf 1098982775300456510) (lf 11208302727)) (node (lf 1035920284480454790) (lf 8264979093723850162192) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 97926681115941660810297348) (lf 927840484519837748) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 8560145012202737745934) (lf 16443547845) (lf 16443547845))) (node (node (lf 81000834017453136196747268) (lf 89619861569552) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 59926403915789) (lf 954846689523925016) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898132676) (lf 8265096220299510841420) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449927759) (lf 127554758180906) (lf 7449927759) (lf 7449927759))) (node (node (lf 936845489248256136) (lf 1008913529518686238) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 97318390276241) (lf 123151745286172) (lf 97318390276241) (lf 97318390276241)) (node (lf 64327135043605) (lf 1062977069569114216) (lf 64327135043605) (lf 64327135043605)) (node (lf 8255266875) (lf 7674638258362913259556) (lf 8255266875) (lf 8255266875))) (node (node (lf 972878684850667668) (lf 954875284275494988) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12416622745) (lf 9298086841542593069086) (lf 12416622745) (lf 12416622745)) (node (lf 1126020867216195738) (lf 127552744914956) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 3408153) (lf 828760199782613040) (lf 3408153) (lf 3408153)))) (node (node (node (lf 40134926016521) (lf 3490135) (lf 8781587032269226901566) (lf 40134926016521)) (node (lf 101716168335525) (lf 711652306021744664) (lf 101716168335525) (lf 101716168335525)) (node (lf 1035941177349128326) (lf 8265096207105371308084) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7047274537) (lf 828759098391920660) (lf 7047274537) (lf 7047274537))) (node (node (lf 1140973575) (lf 107212584779800) (lf 1140973575) (lf 1140973575)) (node (lf 130304812916909) (lf 774706000279355420) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912858267791) (lf 1098994316951322636) (lf 114912858267791) (lf 114912858267791)) (node (lf 1657385143260479568) (lf 127555295051826) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 29139004497941) (lf 107214463828020) (lf 29139004497941) (lf 29139004497941)) (node (lf 16308986035) (lf 1135030259721961500) (lf 16308986035) (lf 16308986035)) (node (lf 729111) (lf 129751499767816) (lf 729111) (lf 729111)) (node (lf 16980599029) (lf 1062952877159186468) (lf 16980599029) (lf 16980599029))) (node (node (lf 1279072873654468628) (lf 6862873421732043227152) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 103916399648923) (lf 8264952085320225423400) (lf 103916399648923) (lf 103916399648923)) (node (lf 16980353237) (lf 828759097855049740) (lf 16980353237) (lf 16980353237)) (node (lf 3522847) (lf 1098981674983522352) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335443) (lf 3326259) (lf 882806693980307506) (lf 1335443)) (node (lf 1351843) (lf 6198817656675055681552) (lf 1351843) (lf 1351843)) (node (lf 138551150198956) (lf 837764092986343468) (lf 138551150198956) (lf 138551150198956)) (node (lf 1990887) (lf 8781695091172493295628) (lf 1990887) (lf 1990887))) (node (node (lf 2885787659) (lf 3285391) (lf 2885787659) (lf 2885787659)) (node (lf 8560118009301034123428) (lf 7822131139562495524888) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15772246155) (lf 9298113878533520130106) (lf 15772246155) (lf 15772246155)) (node (lf 16040943787) (lf 93469494558756) (lf 16040943787) (lf 16040943787))) (node (node (lf 927820697673220230) (lf 10939269148) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 4228210727) (lf 810742494416699420) (lf 4228210727) (lf 4228210727)) (node (lf 53331750412305) (lf 16376291444) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727329169461) (lf 129755123646526) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 954862087250813060) (lf 10939334720) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 134702322573477) (lf 7600869293167915466782) (lf 134702322573477) (lf 134702322573477)) (node (lf 5973385241) (lf 7674638242969750470664) (lf 5973385241) (lf 5973385241)) (node (lf 3227907) (lf 1044938478783889446) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221568645) (lf 3227973) (lf 1098986073566904388) (lf 13221568645)) (node (lf 125906229469349) (lf 9297933711458680799248) (lf 125906229469349) (lf 125906229469349)) (node (lf 21475369008) (lf 8265096202707324796972) (lf 21475369008) (lf 21475369008)) (node (lf 7315693605) (lf 846770197963816974) (lf 7315693605) (lf 7315693605))) (node (node (lf 24740957888523) (lf 3506553) (lf 24740957888523) (lf 24740957888523)) (node (lf 8633913990596238000266) (lf 7822230218754297856024) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130305886871749) (lf 1135030259721961536) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590605) (lf 12617826342) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 114908697059469) (lf 878304192522305566) (lf 114908697059469) (lf 114908697059469)) (node (lf 3288670225) (lf 1135006070465789980) (lf 3288670225) (lf 3288670225)) (node (lf 114912791199888) (lf 129756533555308) (lf 114912791199888) (lf 114912791199888)) (node (lf 7852597337) (lf 828753601907441700) (lf 7852597337) (lf 7852597337))) (node (node (lf 1253401) (lf 123158389325888) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424645268) (lf 1134993975837982750) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1007643) (lf 846754804666581004) (lf 1007643) (lf 1007643)) (node (lf 3293453) (lf 1062950678538584106) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355835527) (lf 3359055) (lf 1098986073835339844) (lf 13355835527)) (node (lf 57727112241189) (lf 927820693310537744) (lf 57727112241189) (lf 57727112241189)) (node (lf 1026937276964839618) (lf 918833285130944564) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7047274567) (lf 97866467393556) (lf 7047274567) (lf 7047274567))) (node (node (lf 112711552835723) (lf 837748700024881168) (lf 112711552835723) (lf 112711552835723)) (node (lf 103915728511147) (lf 927825091357114392) (lf 103915728511147) (lf 103915728511147)) (node (lf 8707854107422429315212) (lf 9298167936022699835476) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911055) (lf 97868346441776) (lf 16040911055) (lf 16040911055))) (node (node (lf 10134659219) (lf 94562295316515) (lf 10134659219) (lf 10134659219)) (node (lf 11879678096) (lf 116553870278684) (lf 11879678096) (lf 11879678096)) (node (lf 134704738771141) (lf 846753704886501384) (lf 134704738771141) (lf 134704738771141)) (node (lf 16980598971) (lf 828760198977306660) (lf 16980598971) (lf 16980598971))) (node (node (lf 1269787) (lf 954876383787122766) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 6641602578033813061672) (lf 1531963) (lf 1531963)) (node (lf 8389402717) (lf 6493992581253686394892) (lf 8389402717) (lf 8389402717)) (node (lf 3522841) (lf 882806693846089776) (lf 3522841) (lf 3522841)))) (node (node (node (lf 79791760605864921497911300) (lf 3539291) (lf 8707908152260916215888) (lf 79791760605864921497911300)) (node (lf 97318121824393) (lf 837753097467166744) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729796874249) (lf 918836583665762362) (lf 57729796874249) (lf 57729796874249)) (node (lf 860201) (lf 9002803822876323872788) (lf 860201) (lf 860201))) (node (node (lf 2080497675) (lf 1008895936929988632) (lf 2080497675) (lf 2080497675)) (node (lf 130304812884109) (lf 86866250678300) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405532717199) (lf 116011094409236) (lf 131405532717199) (lf 131405532717199)) (node (lf 1657384043480219696) (lf 12752191550) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 29139004465157) (lf 954862082686738484) (lf 29139004465157) (lf 29139004465157)) (node (lf 1482805) (lf 756691603112132638) (lf 1482805) (lf 1482805)) (node (lf 778311) (lf 828752500516749320) (lf 778311) (lf 778311)) (node (lf 16980549869) (lf 8707908128071660404772) (lf 16980549869) (lf 16980549869))) (node (node (lf 1302559) (lf 7600743184681767469072) (lf 1302559) (lf 1302559)) (node (lf 105015911211163) (lf 918826688061112360) (lf 105015911211163) (lf 105015911211163)) (node (lf 778271) (lf 828760197366693900) (lf 778271) (lf 778271)) (node (lf 3326245) (lf 9002866888664269963312) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 1138821) (lf 3457321) (lf 9002893910262034235440) (lf 1138821)) (node (lf 86441664369572064459407374) (lf 756683904920027152) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9224227824150620029082) (lf 918826688061177896) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1585320401457348688) (lf 1044936278015803404) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 84122371432581) (lf 3473761) (lf 84122371432581) (lf 84122371432581)) (node (lf 101716705222821) (lf 954846689523630104) (lf 101716705222821) (lf 101716705222821)) (node (lf 99135754527527676485861384) (lf 927843783054786618) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 128108541542568) (lf 882806691967041556) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 5301723143) (lf 89620801110044) (lf 5301723143) (lf 5301723143)) (node (lf 8707709974640019669132) (lf 1134993975837704220) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071971074416623758) (lf 14161362986) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2007157) (lf 15973417070) (lf 2007157) (lf 2007157))) (node (node (lf 99516071190675) (lf 102265520652346) (lf 99516071190675) (lf 99516071190675)) (node (lf 1387172460461703204) (lf 9297915704756752678942) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1777875) (lf 6494001586253917896712) (lf 1777875) (lf 1777875)) (node (lf 16980353213) (lf 8707628905994274553894) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 2483101701) (lf 3391803) (lf 104466222612542) (lf 2483101701)) (node (lf 29140078370853) (lf 7526983229984559317008) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592287) (lf 918828887084367916) (lf 4362592287) (lf 4362592287)) (node (lf 1925283) (lf 96766553096206) (lf 1925283) (lf 1925283))) (node (node (lf 11476770955) (lf 3482023) (lf 11476770955) (lf 11476770955)) (node (lf 3959791659) (lf 756688305114120216) (lf 3959791659) (lf 3959791659)) (node (lf 44535388872717) (lf 123151745351744) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501035) (lf 104464611000356) (lf 8389501035) (lf 8389501035))) (node (node (lf 9346855575561) (lf 112161125400604) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228177935) (lf 927836086473162780) (lf 4228177935) (lf 4228177935)) (node (lf 53331750395921) (lf 1062965521677123622) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104664461525) (lf 127557308317776) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 2080563219) (lf 112155286855744) (lf 2080563219) (lf 2080563219)) (node (lf 101716973625493) (lf 837756396941819934) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973286937) (lf 1098979473275912200) (lf 5973286937) (lf 5973286937)) (node (lf 3326211) (lf 828759099868315690) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221666949) (lf 3408201) (lf 1099005864776204392) (lf 13221666949)) (node (lf 8412490009117514285188) (lf 7822230214356251344912) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663171) (lf 7527109350565335220276) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 8560081961807954444302) (lf 15906709733) (lf 15906709733))) (node (node (lf 42334217707533) (lf 3391869) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926672416811) (lf 7600896311467144855576) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912724033677) (lf 954876376337989704) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135037413930598572) (lf 96768432144426) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 114908697043081) (lf 954849988058570782) (lf 114908697043081) (lf 114908697043081)) (node (lf 3288703017) (lf 954865381221548060) (lf 3288703017) (lf 3288703017)) (node (lf 679955) (lf 127557510332520) (lf 679955) (lf 679955)) (node (lf 206716105719896) (lf 828755800930730020) (lf 206716105719896) (lf 206716105719896))) (node (node (lf 10330573011789929414664) (lf 116561319460936) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12819259559) (lf 1134993975838048286) (lf 12819259559) (lf 12819259559)) (node (lf 1810587) (lf 93467883945996) (lf 1810587) (lf 1810587)) (node (lf 3490065) (lf 1062952877561839658) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13745036271623) (lf 3539279) (lf 1062977068025610344) (lf 13745036271623)) (node (lf 57727649128485) (lf 1008885487811231760) (lf 57727649128485) (lf 57727649128485)) (node (lf 1630279) (lf 7600977391653600460852) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 129752305074196) (lf 15638257831) (lf 15638257831))) (node (node (lf 774698310208405636) (lf 954842291477438480) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130303739125925) (lf 7822338305145354944536) (lf 130303739125925) (lf 130303739125925)) (node (lf 100948774286038799349235726) (lf 950340894631034892) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449944145) (lf 114361021104176) (lf 7449944145) (lf 7449944145))) (node (node (lf 1220629) (lf 927848737165393964) (lf 1220629) (lf 1220629)) (node (lf 63225878437907) (lf 1008918473160097820) (lf 63225878437907) (lf 63225878437907)) (node (lf 9003002018649834406084) (lf 91268592222216) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16846250171) (lf 1044936279626416164) (lf 16846250171) (lf 16846250171))) (node (node (lf 10671579275) (lf 1008922871206674499) (lf 10671579275) (lf 10671579275)) (node (lf 11585104751532957909018) (lf 7822194198753371848744) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8389369933) (lf 846767998806310924) (lf 8389369933) (lf 8389369933)) (node (lf 3490077) (lf 1098979475960266800) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138823) (lf 3326251) (lf 8707908134668730171440) (lf 1138823)) (node (lf 104464276209806) (lf 79169132396560) (lf 104464276209806) (lf 104464276209806)) (node (lf 103916399665325) (lf 7822338313941447966760) (lf 103916399665325) (lf 103916399665325)) (node (lf 106994141370981130044981282) (lf 882808890453426188) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 6198790635083801870468) (lf 3162467) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128105521160357) (lf 6346391613663047041048) (lf 128105521160357) (lf 128105521160357)) (node (lf 7181295691) (lf 7822338323837052616762) (lf 7181295691) (lf 7181295691)) (node (lf 7315742763) (lf 936852086518841364) (lf 7315742763) (lf 7315742763))) (node (node (lf 87420906365063) (lf 94568939094044) (lf 87420906365063) (lf 87420906365063)) (node (lf 3288686607) (lf 92363272028188) (lf 3288686607) (lf 3288686607)) (node (lf 53331750412365) (lf 1728696) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389566565) (lf 13960183888) (lf 8389566565) (lf 8389566565))) (node (node (lf 117108257235077) (lf 954865386523361338) (lf 117108257235077) (lf 117108257235077)) (node (lf 101716973740197) (lf 7822194193255813709854) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728663) (lf 8781397851398063046664) (lf 1728663) (lf 1728663)) (node (lf 2056383) (lf 8560081975002093977638) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4630618117) (lf 3440961) (lf 134153036562548) (lf 4630618117)) (node (lf 88255274414894044227608610) (lf 6346436645261274316816) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12819325087) (lf 1135001672419377196) (lf 12819325087) (lf 12819325087)) (node (lf 1876069) (lf 114358739402766) (lf 1876069) (lf 1876069))) (node (node (lf 13624270987) (lf 3309941) (lf 13624270987) (lf 13624270987)) (node (lf 90068884532266470469812234) (lf 774702703086764056) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 100344827885064449117683724) (lf 1008918473160097856) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8389500973) (lf 129753378816036) (lf 8389500973) (lf 8389500973))) (node (node (lf 26939175837705) (lf 116561319460892) (lf 26939175837705) (lf 26939175837705)) (node (lf 11142328850567661961230) (lf 837768490630152220) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 5436416017) (lf 950367285326413872) (lf 5436416017) (lf 5436416017)) (node (lf 1135041812513980628) (lf 130857453863016) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10268893319) (lf 113254932701248) (lf 10268893319) (lf 10268893319)) (node (lf 134702859460773) (lf 8264979101420431556638) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101272217) (lf 1044938476770623496) (lf 15101272217) (lf 15101272217)) (node (lf 3178761) (lf 8707655929791062081578) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617319431) (lf 3539273) (lf 936853188714823742) (lf 2617319431)) (node (lf 10847144904496058220550) (lf 837748700360425488) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 46734143692805) (lf 9297996781644673400884) (lf 46734143692805) (lf 46734143692805)) (node (lf 16443613413) (lf 882808890587643918) (lf 16443613413) (lf 16443613413))) (node (node (lf 80999653353768227677749252) (lf 3506557) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 83567716073496) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306960629957) (lf 1135023662652096584) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135037413527748780) (lf 104465013653546) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 936828446616682632) (lf 1008893184392323102) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4362477609) (lf 112155286831132) (lf 4362477609) (lf 4362477609)) (node (lf 1728659) (lf 936853181668393022) (lf 1728659) (lf 1728659)) (node (lf 8389615723) (lf 828759099465662500) (lf 8389615723) (lf 8389615723))) (node (node (lf 119307280490633) (lf 954875276826345507) (lf 119307280490633) (lf 119307280490633)) (node (lf 104465954029718) (lf 9298077834343338311710) (lf 104465954029718) (lf 104465954029718)) (node (lf 2056395) (lf 12617613324) (lf 2056395) (lf 2056395)) (node (lf 3277077) (lf 8707908131370195288106) (lf 3277077) (lf 3277077)))) (node (node (node (lf 40134925950981) (lf 3473749) (lf 1099008064067895404) (lf 40134925950981)) (node (lf 10920940888539839889416) (lf 9298086833846011674640) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 15503843527) (lf 7822347327737772490804) (lf 15503843527) (lf 15503843527)) (node (lf 1071984270166769830) (lf 828753600833699860) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 918828891648401540) (lf 83567178965016) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318390243469) (lf 8265096191712208519192) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405666967755) (lf 116010825908236) (lf 131405666967755) (lf 131405666967755)) (node (lf 7315726385) (lf 134152230699056) (lf 7315726385) (lf 7315726385))) (node (node (lf 46731190509587) (lf 98960341893155) (lf 46731190509587) (lf 46731190509587)) (node (lf 16308936883) (lf 1135020364117164060) (lf 16308936883) (lf 16308936883)) (node (lf 9003002017000365523092) (lf 12617580552) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1711436586065756252) (lf 882808892064038948) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 837756402512576650) (lf 5829855753602429288464) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105016045559979) (lf 810740296735686696) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101305037) (lf 846770197829599244) (lf 15101305037) (lf 15101305037)) (node (lf 3440927) (lf 1044938479454978096) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204363) (lf 3162419) (lf 9003074054247129382960) (lf 1204363)) (node (lf 319523) (lf 954842291477118992) (lf 319523) (lf 319523)) (node (lf 103916332548268) (lf 810742495758942252) (lf 103916332548268) (lf 103916332548268)) (node (lf 1876163) (lf 1071960074803331084) (lf 1876163) (lf 1876163))) (node (node (lf 756688309946753158) (lf 3244397) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 128104984289417) (lf 711652308840333336) (lf 128104984289417) (lf 128104984289417)) (node (lf 13758980235) (lf 8265069188806141919290) (lf 13758980235) (lf 13758980235)) (node (lf 15906726059) (lf 9003056024455457079316) (lf 15906726059) (lf 15906726059))) (node (node (lf 113810124955783) (lf 102265520603164) (lf 113810124955783) (lf 113810124955783)) (node (lf 7449485351) (lf 954855485616750620) (lf 7449485351) (lf 7449485351)) (node (lf 5436465225) (lf 14161526846) (lf 5436465225) (lf 5436465225)) (node (lf 7852564533) (lf 16376103028) (lf 7852564533) (lf 7852564533))) (node (node (lf 954846693886673028) (lf 1008913531397734458) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103915996995733) (lf 810734798640676894) (lf 103915996995733) (lf 103915996995733)) (node (lf 6510288981) (lf 8707628889501600137224) (lf 6510288981) (lf 6510288981)) (node (lf 2064608) (lf 855787294433984550) (lf 2064608) (lf 2064608)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 1062953978012991550) (lf 9463472261)) (node (lf 95119098552453) (lf 9297915697060171284496) (lf 95119098552453) (lf 95119098552453)) (node (lf 21475369022) (lf 1135001672419442732) (lf 21475369022) (lf 21475369022)) (node (lf 7047258149) (lf 134149948997646) (lf 7047258149) (lf 7047258149))) (node (node (lf 1155085) (lf 3424633) (lf 1155085) (lf 1155085)) (node (lf 837764100167843978) (lf 810731500105793560) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912724082885) (lf 1135020364117164096) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127639757) (lf 96768163708966) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10035389090457605734408) (lf 123158389325852) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 3288702993) (lf 927840484519739420) (lf 3288702993) (lf 3288702993)) (node (lf 123709085573265) (lf 116011094655026) (lf 123709085573265) (lf 123709085573265)) (node (lf 1135041811574325428) (lf 134156391448686) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10671546503) (lf 116553870237760) (lf 10671546503) (lf 10671546503)) (node (lf 9002857885867424759972) (lf 927828389891932190) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 761883) (lf 8707908112678497615880) (lf 761883) (lf 761883)) (node (lf 3178765) (lf 855785095679164458) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355786375) (lf 3440973) (lf 936856487249707076) (lf 13355786375)) (node (lf 1384489) (lf 9297996761853464100880) (lf 1384489) (lf 1384489)) (node (lf 97926681115943859833552900) (lf 954862082686713908) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547813) (lf 8560226076996030562318) (lf 16443547813) (lf 16443547813))) (node (node (lf 81000834017453136398098436) (lf 107212047613968) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11068262641749675245580) (lf 1008889885857677336) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8117504253868195217548) (lf 9298113888429124780108) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909415) (lf 129753781469226) (lf 909415) (lf 909415))) (node (node (lf 936845489248239752) (lf 1134993975837745182) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 97318323159184) (lf 138546787123228) (lf 97318323159184) (lf 97318323159184)) (node (lf 102762974726248130400632900) (lf 1099008065611399276) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2072827) (lf 8560081973902582349860) (lf 2072827) (lf 2072827))) (node (node (lf 7969822186296669536392) (lf 1135019269370642508) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12416524441) (lf 8265096195010743402526) (lf 12416524441) (lf 12416524441)) (node (lf 1810525) (lf 129751768203276) (lf 1810525) (lf 1810525)) (node (lf 3424537) (lf 8707664940288851722288) (lf 3424537) (lf 3424537)))) (node (node (node (lf 40134926082057) (lf 3359067) (lf 8560226106682844512324) (lf 40134926082057)) (node (lf 92919941079177) (lf 756688302966538264) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874309) (lf 9298113875234985246772) (lf 57729796874309) (lf 57729796874309)) (node (lf 860261) (lf 846773496901402644) (lf 860261) (lf 860261))) (node (node (lf 2080514063) (lf 107212584845336) (lf 2080514063) (lf 2080514063)) (node (lf 130304007577741) (lf 810734797835190300) (lf 130304007577741) (lf 130304007577741)) (node (lf 131405666967695) (lf 116011094360078) (lf 131405666967695) (lf 131405666967695)) (node (lf 1657385143260479536) (lf 129754318340146) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 46731190542357) (lf 107214463893556) (lf 46731190542357) (lf 46731190542357)) (node (lf 16308920467) (lf 6346436652957855711262) (lf 16308920467) (lf 16308920467)) (node (lf 680007) (lf 6125057697579801018376) (lf 680007) (lf 680007)) (node (lf 16980599021) (lf 1071960076413943844) (lf 16980599021) (lf 16980599021))) (node (node (lf 1279072873654468620) (lf 684626312492679184) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 103916399583387) (lf 837761893963087912) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980353229) (lf 846773496364531724) (lf 16980353229) (lf 16980353229)) (node (lf 3178789) (lf 7674701315354766327856) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597587) (lf 3391797) (lf 1062950679075455026) (lf 1597587)) (node (lf 1368227) (lf 6641539514444890226704) (lf 1368227) (lf 1368227)) (node (lf 138551150149804) (lf 837764093523214380) (lf 138551150149804) (lf 138551150149804)) (node (lf 1892547) (lf 9003074034455920082956) (lf 1892547) (lf 1892547))) (node (node (lf 5033271307) (lf 3375473) (lf 5033271307) (lf 5033271307)) (node (lf 8560081976655523119240) (lf 8264852997332330070040) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8634004080183119200394) (lf 9298167921729048674362) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846250155) (lf 96768029491236) (lf 16846250155) (lf 16846250155))) (node (node (lf 927828394321764490) (lf 4496818204) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 2886000655) (lf 837764092583575580) (lf 2886000655) (lf 2886000655)) (node (lf 5436465169) (lf 950356289404665892) (lf 5436465169) (lf 5436465169)) (node (lf 112434676543674628493180980) (lf 134153170223166) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1237015) (lf 4832387136) (lf 1237015) (lf 1237015)) (node (lf 134702322573461) (lf 7822230222052832739358) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510288969) (lf 8560081958509419560968) (lf 6510288969) (lf 6510288969)) (node (lf 3260675) (lf 1098981674312433702) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10000375941) (lf 3260741) (lf 1044949475108126800) (lf 10000375941)) (node (lf 99517413499013) (lf 6862999522521609830416) (lf 99517413499013) (lf 99517413499013)) (node (lf 565315) (lf 9298113870836938735660) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 7674611224670521081870) (lf 7852564549) (lf 7852564549))) (node (node (lf 42333143932939) (lf 3539321) (lf 42333143932939) (lf 42333143932939)) (node (lf 1053944578863022218) (lf 9297969744653746339864) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 112713566560397) (lf 927853678659469384) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127590573) (lf 114360350015526) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 97316511015049) (lf 89620801388574) (lf 97316511015049) (lf 97316511015049)) (node (lf 401449) (lf 102258876825628) (lf 401449) (lf 401449)) (node (lf 1008921229322190992) (lf 134154580066420) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1693418338862825560) (lf 7674593222366639472676) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 13745439023113) (lf 138549404860480) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819308723) (lf 918821190503039006) (lf 12819308723) (lf 12819308723)) (node (lf 104576584825608356753915930) (lf 8559928838321111941132) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3375377) (lf 1098979475557613610) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208417415) (lf 3408207) (lf 1044949475376562256) (lf 11208417415)) (node (lf 26940786663433) (lf 954842291477413904) (lf 26940786663433) (lf 26940786663433)) (node (lf 954875284410613892) (lf 927840484519903284) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7047274535) (lf 12349243412) (lf 7047274535) (lf 7047274535))) (node (node (lf 95117487743109) (lf 878304191582781456) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318390292621) (lf 954846689523990552) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898083468) (lf 14161084424) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131407344877774) (lf 12349472816) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10403094675) (lf 94568939257900) (lf 10403094675) (lf 10403094675)) (node (lf 11879645328) (lf 123151745351708) (lf 11879645328) (lf 11879645328)) (node (lf 119311307415701) (lf 8559919828922833928200) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056435) (lf 846774597486788644) (lf 2056435) (lf 2056435))) (node (node (lf 2080612379) (lf 1008919579315667022) (lf 2080612379) (lf 2080612379)) (node (lf 34638576115755) (lf 6862963506918730334248) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321693) (lf 828752500785184780) (lf 6510321693) (lf 6510321693)) (node (lf 3375389) (lf 936849889374634032) (lf 3375389) (lf 3375389)))) (node (node (node (lf 79791760605869319544422404) (lf 3318163) (lf 8781695128555888640080) (lf 79791760605869319544422404)) (node (lf 128104984289447) (lf 83567178907672) (lf 128104984289447) (lf 128104984289447)) (node (lf 99135754527527676485877828) (lf 927843783054721082) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047028777) (lf 828760197903564820) (lf 7047028777) (lf 7047028777))) (node (node (lf 43432789794827) (lf 1008913529116033048) (lf 43432789794827) (lf 43432789794827)) (node (lf 6936768500368374268044) (lf 918821190502694940) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131405532684431) (lf 1062965520469164052) (lf 131405532684431) (lf 131405532684431)) (node (lf 7852679219) (lf 13154844740) (lf 7852679219) (lf 7852679219))) (node (node (lf 46731190509573) (lf 1008913530995081268) (lf 46731190509573) (lf 46731190509573)) (node (lf 29140480991253) (lf 756691603649003550) (lf 29140480991253) (lf 29140480991253)) (node (lf 974919) (lf 846766899026231304) (lf 974919) (lf 974919)) (node (lf 16980549853) (lf 8781695104366632828964) (lf 16980549853) (lf 16980549853))) (node (node (lf 10551960965571011592206) (lf 7822104113566684741648) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 138001528610987) (lf 927833887450071080) (lf 138001528610987) (lf 138001528610987)) (node (lf 1843297) (lf 8707664920497642422284) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 7674728336952530599984) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 1204357) (lf 3162411) (lf 8560226095687728234544) (lf 1204357)) (node (lf 105014032031887) (lf 774698303697944592) (lf 105014032031887) (lf 105014032031887)) (node (lf 9224227824150619963546) (lf 954855485617012776) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1585320401457315920) (lf 1062950676525318156) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 92918464454789) (lf 3490145) (lf 92918464454789) (lf 92918464454789)) (node (lf 97318121808009) (lf 1008889885857382424) (lf 97318121808009) (lf 97318121808009)) (node (lf 1663051) (lf 954865381221662778) (lf 1663051) (lf 1663051)) (node (lf 15638249640) (lf 936849887495585812) (lf 15638249640) (lf 15638249640))) (node (node (lf 5301854223) (lf 107212987154460) (lf 5301854223) (lf 5301854223)) (node (lf 8707709976289488437388) (lf 774711497837576220) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1071970524325265550) (lf 14161412144) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8389566579) (lf 16376070260) (lf 8389566579) (lf 8389566579))) (node (node (lf 117108257235091) (lf 107214866481210) (lf 117108257235091) (lf 117108257235091)) (node (lf 1387172460461703188) (lf 774706001621647390) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1777863) (lf 828753600028393480) (lf 1777863) (lf 1777863)) (node (lf 139104664527037) (lf 828759099599880230) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 114361827262544) (lf 4630585349)) (node (lf 55528894308389) (lf 7822131135164449013776) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228341791) (lf 927836086473326636) (lf 4228341791) (lf 4228341791)) (node (lf 1990851) (lf 12349194254) (lf 1990851) (lf 1990851))) (node (node (lf 13624254603) (lf 3506545) (lf 13624254603) (lf 13624254603)) (node (lf 7181017131) (lf 7822176175558769311768) (lf 7181017131) (lf 7181017131)) (node (lf 59928551661581) (lf 138546787188800) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389501029) (lf 107763145932836) (lf 8389501029) (lf 8389501029))) (node (node (lf 26939175854093) (lf 112163272884252) (lf 26939175854093) (lf 26939175854093)) (node (lf 7449403407) (lf 954857684640038940) (lf 7449403407) (lf 7449403407)) (node (lf 5436448785) (lf 116010826203184) (lf 5436448785) (lf 5436448785)) (node (lf 139104664461493) (lf 129756331606096) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 2080563207) (lf 112163272884288) (lf 2080563207) (lf 2080563207)) (node (lf 134702591025317) (lf 7527109338470707314718) (lf 134702591025317) (lf 134702591025317)) (node (lf 729113) (lf 855787292420718600) (lf 729113) (lf 729113)) (node (lf 3350935) (lf 846773498377797674) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3424585) (lf 1099008063799459948) (lf 13221798021)) (node (lf 8412526037914533249156) (lf 8264952072126085890064) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1613893) (lf 7600896326860307644468) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 1044936278150021134) (lf 16443580645) (lf 16443580645))) (node (node (lf 42333143932933) (lf 3416479) (lf 42333143932933) (lf 42333143932933)) (node (lf 24741897609229) (lf 7822257240352062128152) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306960662733) (lf 1008919572671742024) (lf 130306960662733) (lf 130306960662733)) (node (lf 1067481769849749676) (lf 97867943788586) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 114910844559501) (lf 954852741804097566) (lf 114910844559501) (lf 114910844559501)) (node (lf 35737416605713) (lf 1008908577555300380) (lf 35737416605713) (lf 35737416605713)) (node (lf 1745107) (lf 129756533588076) (lf 1745107) (lf 1745107)) (node (lf 206715971502168) (lf 846770199440212004) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 1261056275853262856) (lf 123158389325896) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 104465954128038) (lf 7600977379558972555294) (lf 104465954128038) (lf 104465954128038)) (node (lf 1728715) (lf 96766418878476) (lf 1728715) (lf 1728715)) (node (lf 3522833) (lf 8560145027595900534826) (lf 3522833) (lf 3522833)))) (node (node (node (lf 40133852209159) (lf 3375445) (lf 1071984267280367720) (lf 40133852209159)) (node (lf 57727112224777) (lf 1134986279256653840) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302198343) (lf 7822338320538517733428) (lf 5302198343) (lf 5302198343)) (node (lf 16040911047) (lf 134150351650836) (lf 16040911047) (lf 16040911047))) (node (node (lf 918813498284261508) (lf 89620398440472) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103915460059277) (lf 9298077831044803428376) (lf 103915460059277) (lf 103915460059277)) (node (lf 100949364644900102929465358) (lf 950349690724188172) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449944113) (lf 127555160834096) (lf 7449944113) (lf 7449944113))) (node (node (lf 15944596496403) (lf 1008900880973979692) (lf 15944596496403) (lf 15944596496403)) (node (lf 11289920812058490978322) (lf 1135019264605519900) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 8117540287063797563540) (lf 93467615510536) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2072701) (lf 1062950678135930916) (lf 2072701) (lf 2072701))) (node (node (lf 12550660251) (lf 1008922877850550356) (lf 12550660251) (lf 12550660251)) (node (lf 11585104751532957843482) (lf 8264916056523206393896) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6241755165) (lf 8560036924712169029644) (lf 6241755165) (lf 6241755165)) (node (lf 3522845) (lf 855787295105073200) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204359) (lf 3391789) (lf 8781695110963702595632) (lf 1204359)) (node (lf 104464276177038) (lf 79169669267472) (lf 104464276177038) (lf 104464276177038)) (node (lf 139100906021045) (lf 9298077839840896450600) (lf 139100906021045) (lf 139100906021045)) (node (lf 1892581) (lf 936852085981970444) (lf 1892581) (lf 1892581))) (node (node (lf 684626317392527492) (lf 3309923) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 128104447385737) (lf 6641539518842936737816) (lf 128104447385737) (lf 128104447385737)) (node (lf 99740291179273090748661770) (lf 8265060181606887161914) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040960235) (lf 1044938477575929876) (lf 16040960235) (lf 16040960235))) (node (node (lf 113809185431687) (lf 98966985670684) (lf 113809185431687) (lf 113809185431687)) (node (lf 7449485355) (lf 92363808899100) (lf 7449485355) (lf 7449485355)) (node (lf 5436465229) (lf 1507423) (lf 5436465229) (lf 5436465229)) (node (lf 8389566549) (lf 15570796648) (lf 8389566549) (lf 8389566549))) (node (node (lf 117110136316053) (lf 954865381221621818) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716973740181) (lf 8264916051025648255006) (lf 101716973740181) (lf 101716973740181)) (node (lf 1630359) (lf 828755799051681800) (lf 1630359) (lf 1630359)) (node (lf 1958079) (lf 828760199111524390) (lf 1958079) (lf 1958079)))) (node (node (node (lf 2483200005) (lf 3473729) (lf 882809992917844030) (lf 2483200005)) (node (lf 88255274378863047984037892) (lf 756683906530738192) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564831) (lf 918828887084433452) (lf 1564831) (lf 1564831)) (node (lf 7315726437) (lf 127552879132686) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476885643) (lf 3252619) (lf 11476885643) (lf 11476885643)) (node (lf 102815948431499) (lf 774702703623634968) (lf 102815948431499) (lf 102815948431499)) (node (lf 100344827939109294114947084) (lf 1135019264605519936) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315497005) (lf 130852890460196) (lf 7315497005) (lf 7315497005))) (node (node (lf 44533509398541) (lf 123151745048604) (lf 44533509398541) (lf 44533509398541)) (node (lf 11142328850567661928462) (lf 98960341893148) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 6510223377) (lf 950373882396278832) (lf 6510223377) (lf 6510223377)) (node (lf 1135041812513980596) (lf 134155988795496) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1253527) (lf 113262784528448) (lf 1253527) (lf 1253527)) (node (lf 134702859460757) (lf 9297996769550045495326) (lf 134702859460757) (lf 134702859460757)) (node (lf 123159866671256) (lf 1071960074534895624) (lf 123159866671256) (lf 123159866671256)) (node (lf 3211529) (lf 828760199379959850) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9597689991) (lf 3162443) (lf 1044939579771912254) (lf 9597689991)) (node (lf 11342766215) (lf 7600896307069098344464) (lf 11342766215) (lf 11342766215)) (node (lf 55531042086981) (lf 98960878862388) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676933) (lf 936852086116188174) (lf 15906676933) (lf 15906676933))) (node (node (lf 81000833945388945089052676) (lf 3539325) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 59926672416805) (lf 918817891968090136) (lf 59926672416805) (lf 59926672416805)) (node (lf 130305886822541) (lf 7822347340931912024140) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 107763548586026) (lf 1957999) (lf 1957999))) (node (node (lf 7674638247921714299016) (lf 1008895937332641822) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 3288670225) (lf 113254932676636) (lf 3288670225) (lf 3288670225)) (node (lf 1744981) (lf 1062965523690389572) (lf 1744981) (lf 1744981)) (node (lf 8389615675) (lf 846773497975144484) (lf 8389615675) (lf 8389615675))) (node (node (lf 828746454143238280) (lf 954875282128011340) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 104465551376534) (lf 7822347315643144585246) (lf 104465551376534) (lf 104465551376534)) (node (lf 1663131) (lf 104463000387596) (lf 1663131) (lf 1663131)) (node (lf 3293461) (lf 8781695107665167712298) (lf 3293461) (lf 3293461)))) (node (node (node (lf 22541666230281) (lf 3490133) (lf 1099009163579523182) (lf 22541666230281)) (node (lf 10920940892388331929608) (lf 8265096187314162008080) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 13893165191) (lf 8265069185507607035956) (lf 13893165191) (lf 13893165191)) (node (lf 1908841) (lf 828755799856988180) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 89620398735384) (lf 1171471) (lf 1171471)) (node (lf 130304007577765) (lf 9298113859841822457880) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912858300559) (lf 116011094343692) (lf 114912858300559) (lf 114912858300559)) (node (lf 7315529777) (lf 12349489202) (lf 7315529777) (lf 7315529777))) (node (node (lf 46732801122323) (lf 98966985769012) (lf 46732801122323) (lf 46732801122323)) (node (lf 133603213615283) (lf 1008922871206674460) (lf 133603213615283) (lf 133603213615283)) (node (lf 729159) (lf 114358336749576) (lf 729159) (lf 729159)) (node (lf 1711436586065690716) (lf 936852087592583204) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1279038238836817932) (lf 6346364587667236257808) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105016045559963) (lf 7527082322370501181480) (lf 105016045559963) (lf 105016045559963)) (node (lf 16980386013) (lf 8560054939110678544396) (lf 16980386013) (lf 16980386013)) (node (lf 3473695) (lf 1062952877964492848) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335435) (lf 3277107) (lf 103366442500146) (lf 1335435)) (node (lf 352291) (lf 1008885487810871312) (lf 352291) (lf 352291)) (node (lf 1135011022429913260) (lf 8264952087519248678956) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1876131) (lf 8560226075896518934540) (lf 1876131) (lf 1876131))) (node (node (lf 756688309946753156) (lf 3309933) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 128105521160329) (lf 7526983234382605828120) (lf 128105521160329) (lf 128105521160329)) (node (lf 15772278987) (lf 9298086856935755857978) (lf 15772278987) (lf 15772278987)) (node (lf 16846282987) (lf 9003074038853966594068) (lf 16846282987) (lf 16846282987))) (node (node (lf 711647915559436422) (lf 107214866432028) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 4228259855) (lf 1008898681950502940) (lf 4228259855) (lf 4228259855)) (node (lf 44535523123217) (lf 15570985064) (lf 44535523123217) (lf 44535523123217)) (node (lf 7852433461) (lf 114361960628286) (lf 7852433461) (lf 7852433461))) (node (node (lf 954862087250813074) (lf 1135009369000722467) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 134702859460787) (lf 810734799177547806) (lf 134702859460787) (lf 134702859460787)) (node (lf 5973385289) (lf 846773496096096264) (lf 5973385289) (lf 5973385289)) (node (lf 3162371) (lf 882808892198256678) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000343173) (lf 3178821) (lf 1098982775032021054) (lf 10000343173)) (node (lf 125905692598437) (lf 774698305040252944) (lf 125905692598437) (lf 125905692598437)) (node (lf 175926223028272) (lf 9298077842039919706156) (lf 175926223028272) (lf 175926223028272)) (node (lf 7852630117) (lf 846767998940528654) (lf 7852630117) (lf 7852630117))) (node (node (lf 15944059559947) (lf 3449251) (lf 15944059559947) (lf 15944059559947)) (node (lf 1053944578930204834) (lf 810731500642664472) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 130306155323595) (lf 1008922871206674496) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127639725) (lf 97867675353126) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 79724190736521) (lf 138549404860444) (lf 79724190736521) (lf 79724190736521)) (node (lf 401453) (lf 954862082686615580) (lf 401453) (lf 401453)) (node (lf 123709085556881) (lf 1062965522482430002) (lf 123709085556881) (lf 123709085556881)) (node (lf 974963) (lf 6272640672762163413028) (lf 974963) (lf 974963))) (node (node (lf 1302679) (lf 116561319460928) (lf 1302679) (lf 1302679)) (node (lf 9002857885867424759956) (lf 954849988058808350) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1007691) (lf 8781695088973470040072) (lf 1007691) (lf 1007691)) (node (lf 3195149) (lf 882806693443436586) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10134610055) (lf 3457357) (lf 1044942878306795588) (lf 10134610055)) (node (lf 26940786663461) (lf 79169669562384) (lf 26940786663461) (lf 26940786663461)) (node (lf 125908377247941) (lf 1008905279020466228) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369543845) (lf 90169885884436) (lf 15369543845) (lf 15369543845))) (node (node (lf 95117487743115) (lf 734173610343907344) (lf 95117487743115) (lf 95117487743115)) (node (lf 11068532859376786292748) (lf 1134990677303099416) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8707800064226900869260) (lf 8265096221399022469198) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909391) (lf 130853293113386) (lf 909391) (lf 909391))) (node (node (lf 3422724115) (lf 92369916002344) (lf 3422724115) (lf 3422724115)) (node (lf 11879678120) (lf 112155286896668) (lf 11879678120) (lf 11879678120)) (node (lf 102762089264516544363790356) (lf 76974940848136) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16980599027) (lf 8707655926492527198244) (lf 16980599027) (lf 16980599027))) (node (node (lf 972878684850667656) (lf 954876376337989667) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 101716973658265) (lf 9298113863140357341214) (lf 101716973658265) (lf 101716973658265)) (node (lf 6510321749) (lf 134149814779916) (lf 6510321749) (lf 6510321749)) (node (lf 3473689) (lf 103366442483760) (lf 3473689) (lf 3473689)))) (node (node (node (lf 79790579942186610048679940) (lf 3391835) (lf 9002947964452679057476) (lf 79790579942186610048679940)) (node (lf 128104447402149) (lf 774702701744455704) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535120437257) (lf 9298167918430513791028) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258185) (lf 7674638249566820237332) (lf 7047258185) (lf 7047258185))) (node (node (lf 43432789811215) (lf 927848735823216664) (lf 43432789811215) (lf 43432789811215)) (node (lf 103915460010125) (lf 837756396002066460) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405532717255) (lf 14161182740) (lf 131405532717255) (lf 131405532717255)) (node (lf 1657385143260282928) (lf 134152364916786) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 46730922074117) (lf 927848737702264884) (lf 46730922074117) (lf 46730922074117)) (node (lf 133603213598867) (lf 6641584558137745408030) (lf 133603213598867) (lf 133603213598867)) (node (lf 974931) (lf 6272631650169745866760) (lf 974931) (lf 974931)) (node (lf 16980598973) (lf 1098981674178215972) (lf 16980598973) (lf 16980598973))) (node (node (lf 10478164980977407000588) (lf 684626313029550096) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105015911276715) (lf 8264979106917989695528) (lf 105015911276715) (lf 105015911276715)) (node (lf 794719) (lf 8560081960708442816524) (lf 794719) (lf 794719)) (node (lf 3227941) (lf 8560145030894435418160) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 7158066364012550996100) (lf 3506485) (lf 1098979476094484530) (lf 7158066364012550996100)) (node (lf 1400995) (lf 6862900443329807499280) (lf 1400995) (lf 1400995)) (node (lf 1564735) (lf 8264979109117012951084) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 90169483231246) (lf 1892515) (lf 1892515))) (node (node (lf 2885804043) (lf 3408241) (lf 2885804043) (lf 2885804043)) (node (lf 8560118005452542083208) (lf 9297870665461944008728) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1679437) (lf 112155286896704) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 97867541135396) (lf 15772246187) (lf 15772246187))) (node (node (lf 927828394321764486) (lf 13086752796) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 7449436199) (lf 94562295316508) (lf 7449436199) (lf 7449436199)) (node (lf 53331750395977) (lf 116011094540324) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104664576213) (lf 114362363281476) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1677910035) (lf 13086818368) (lf 1677910035) (lf 1677910035)) (node (lf 103916265447589) (lf 8264952079822667284510) (lf 103916265447589) (lf 103916265447589)) (node (lf 794713) (lf 8707655911099364409352) (lf 794713) (lf 794713)) (node (lf 3285391) (lf 8560226090190170095654) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074117765) (lf 3293509) (lf 1062963873617641552) (lf 11074117765)) (node (lf 125906229502117) (lf 810727102059282448) (lf 125906229502117) (lf 125906229502117)) (node (lf 614467) (lf 9298167914032467279916) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 8560054940210190172174) (lf 7852564517) (lf 7852564517))) (node (node (lf 15944059559941) (lf 3187075) (lf 15944059559941) (lf 15944059559941)) (node (lf 1417261) (lf 837753097870065688) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 954875276826345544) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307497500845) (lf 127554489745446) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 114908697059465) (lf 107212987432990) (lf 114908697059465) (lf 114908697059465)) (node (lf 4362477585) (lf 102259413696540) (lf 4362477585) (lf 4362477585)) (node (lf 123159329751184) (lf 116011631607876) (lf 123159329751184) (lf 123159329751184)) (node (lf 206716105818216) (lf 8560036937906308562980) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 1261021641035644936) (lf 138551552344128) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12416606375) (lf 927828389891997726) (lf 12416606375) (lf 12416606375)) (node (lf 1810643) (lf 828743704692031500) (lf 1810643) (lf 1810643)) (node (lf 3408145) (lf 855787294702420010) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13356032135) (lf 3440975) (lf 1062963873886077008) (lf 13356032135)) (node (lf 57727649128487) (lf 1008885487811166224) (lf 57727649128487) (lf 57727649128487)) (node (lf 1026932878448541828) (lf 954862082686779444) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449927751) (lf 12617678868) (lf 7449927751) (lf 7449927751))) (node (node (lf 112709673787525) (lf 89619861864464) (lf 112709673787525) (lf 112709673787525)) (node (lf 130304007577771) (lf 1008889885857742872) (lf 130304007577771) (lf 130304007577771)) (node (lf 1695823) (lf 116010825875464) (lf 1695823) (lf 1695823)) (node (lf 7449976937) (lf 12617908272) (lf 7449976937) (lf 7449976937))) (node (node (lf 12013707411) (lf 94562496806956) (lf 12013707411) (lf 12013707411)) (node (lf 97318323159184) (lf 138546787188764) (lf 97318323159184) (lf 97318323159184)) (node (lf 134704738771093) (lf 78074452492296) (lf 134704738771093) (lf 134704738771093)) (node (lf 2056427) (lf 103366442385444) (lf 2056427) (lf 2056427))) (node (node (lf 3959660571) (lf 1135020368882270286) (lf 3959660571) (lf 3959660571)) (node (lf 67623924949035) (lf 774711499179786280) (lf 67623924949035) (lf 67623924949035)) (node (lf 6241820749) (lf 846766899294666764) (lf 6241820749) (lf 6241820749)) (node (lf 3391773) (lf 1044936280431722544) (lf 3391773) (lf 3391773)))) (node (node (node (lf 84122371432583) (lf 3375457) (lf 9003056057440805912656) (lf 84122371432583)) (node (lf 101716168335497) (lf 83567715778584) (lf 101716168335497) (lf 101716168335497)) (node (lf 99135164195684672269221896) (lf 954865381221597242) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047028777) (lf 846774596413046804) (lf 7047028777) (lf 7047028777))) (node (node (lf 5301723147) (lf 1134990677302861848) (lf 5301723147) (lf 5301723147)) (node (lf 8707709976289488486564) (lf 927828389891653660) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1071971074416656582) (lf 11006533668) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16443662515) (lf 13960151120) (lf 16443662515) (lf 16443662515))) (node (node (lf 46732801187861) (lf 1135006070465789987) (lf 46732801187861) (lf 46732801187861)) (node (lf 64324987412517) (lf 7527028273677414498334) (lf 64324987412517) (lf 64324987412517)) (node (lf 581655) (lf 8560027915313891016712) (lf 581655) (lf 581655)) (node (lf 16980549821) (lf 828755801064947750) (lf 16980549821) (lf 16980549821))) (node (node (lf 10551960982613777399830) (lf 8264825971336519286800) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 102816351084699) (lf 954855485616947240) (lf 102816351084699) (lf 102816351084699)) (node (lf 12986944728738600517712) (lf 103366442188812) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211559) (lf 8560172052492199690288) (lf 3211559) (lf 3211559)))))))
set_option maxRecDepth 524288 in
private def p41078 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42c44595237810a01fc00f5235836e48ce2e29231885e082a854c5f70b3e176c8544825918e2092917c8b30e8148b68d58438a45716ac2b4522997c2489e34392258cf23c02419c835106521864528860a44705d43879180a44301c40e3521f905a48761a8843aa43717dc8d69216a43305d40e152178b3e177430150e9a1d2101a90ac6790d564192909c18f0ad148462d1920f8cf21d122ffc59d0a5217fa906c54b0ba5482e844801ea41315f4241520782e607ca902c64b0485480e0f1801ea40316742958600a3ff17748cd51c7905220c446888890fd2221c8e381fea277151c89d51fda336068444581ff0fe720d43f951fb8bda14dc30551f98852424a8fbc5dd0b42466c8fac1c323e7220c8f8c8b70fa9459e8b381fea3df231c462876ea3db20a441888d111121fa444381ff0b6a180a8dbc5f703c2180443f88d10342109c8db51b9a3721fa28f5c4f50db947a63af875d0c5546a62a5875d0e051fc63f891a9086d479e3b0842d0f21478e2a391e2a3cb11942c851e38be215a28f0c5470ad1477e299849109a945c641891710401477632286c4a3b7121c26d51d981de07d405a814aa3af0d0421d51d58a8e15928e9c889110d47460ef81f2a39f07cc8e6d16d0fa5472e0ee81a122c207fa04bd09f0385025604a8003012d472619f8436a38f15cc30151c583c2470e2fd842703fd47060ba917d8a8645f28dfc369080146f63a7876ca3770da420251b991a221fa8dbc7e903fd46d60db820aa3670d7c1a88edea36307940848208a303166c2a19180a35f42348d6c4352357221c8d4c8891061469e2a1859b034205e40e187d10fa6234446387e910d207fc2da8558a343175c8d051a586d20f228d1c12503e146860bc9184a33f10a48cec1b72125466e2d08602a3330d0421b5197918e23128cac5fb084607840ff5193919221ac2ac5191910242328c7c6c9231b030c3558dd4a31712148c4c869230f231c422486b916e21aa8c2c5430b2a15648c1d0b3211946062ac81c322ff21a446387d2a2fb156443588b722f71f840f950a98eda180c85488c4a2f306bc0e9517786d210728bac0f7026545ce382876ca2e322243f8516fa15607ca8b6c8c70fbd45ae3a09169910e222445d5167886a45963f488d11051458e0d783c8a2c307cc8afc7e911a21f728aec1ab2125456e0f2820a845f00cc11751598b4e071a8abc0a521cd1ff603d87fd117e1eb2335c66b0b2144e610e85910cd644e2312c6210c4a05841bc5155807a03aa8a9c8bb22a322243ec514f814a03928a6c6450d05452e32286c6a293087c05282e70575451e09c80e481db02bc2e940e981d2001407651458d2a0ada89ec2212279450e329872ea2831dfc3ca513f822e015e02b8590a27b057c1ce90eea27717ac2b4513980be094a89bc0ab057144d621e84a708a944ce2e99089097a03aa41fc87d107d44c63229104a25f44243fa512d81d644ae25f84d10ba544a60af9127807a064a892c4bd0ba5448e34686b2a2430b7415d511f8c36184c341511d887a154c229511b8d1e1b1288cc1eb03d2007a3dbc8c10f6d1e5e3cb80008f331e6400051178ca21b1288ac69d0ba5118e22084cf08c5444e21e863d0aa61152888c21b00860eac1244815917e20523d5c7ab0fb522b62e684d88f471e8c456510f8882118a886c05f0b2122ae21e84550e3a20f444d88aaa217086c01f82f70481226602c82528f4f1e9c44c5109917e1ff2883c21b008e195c12346378c6e10f401684a708aa1c6c35951058cc21a0a448c60d0f4e2242881c44300b613f43338472a2031b0c87fc6910d26174a87ec1b9079943ee00a82af06f143e637f872ea1ef1dfc39750f58cca1a0a40bc69505711e7e3cf8816a1e71104023865708bd225e22080470cae11823e7c1830f471e8c3e74807917e201a26ec6950d8d135e26e85c109ad034e35980d3112e1eee43e87baa1e31ee441dc8af107543be37f8378a1db086c02386570489225644a87f7915e1fda017c63b005e08c2875c69f01620aea3dac7b5106e034c0bf8454a1d302ac873c69b05711b362f585a90c151b2636486110d9943963de90e391a21fa2870c6610d01047e3248680823b0474006811ea1bf1bfc1cd8732a1bb148433c907aa1b73dc41c18e8ea1b3192c34050d78162174a86ac585015202b42e950d381561a5415e50d18872433e45a88b71059433633c867b16f9432e45c90c9914a2122863c67915291a2633c8b968d0f1a243078686a18b151c2d485909aff097c12b8d7ea18714c4860c4910a0142fe34d86dca17b34b42c84cf199e2164285dd0bb0de21bbc82150bb9fbe1bac7f050b98eca1d8c31550b7a136084485ac1e5003d1a5e34c86970ba542ce44090b1918e21a2857c5e30aae07c443588b70fc142b62ee81f10c0242ae3ef90a9918e2202853c4990a0d3a9e75382851dc5218e6e182851b8d1ea63d48862a14b1d6c3c450a38d360af2380c61b0c421c0436e8790a143071c84fc7e911a21f4284ec1df07c9076634f85d2839f07642c481ce88070fd405782ba8803100c2e88400a13706c40f18210a133191c34050978d6a1aec31550958d6e1af4315509383ce082a848c5a70e81423e37286e120c942362fb85950bae180a845c5f70a5e168430350898146029c2e95087842608ba842c03d01cd) (q (ReplayFast.packedGroup 6 0x178c0ba91d0a50f144c96852858a521be2902c21b24091fa6942928703be4a243c987e8a61f19ec96d47e98ad20d3433d8421087620a446887e926224c3c5c75311a60e4652987c5690cf61a1c21783571fed4a1e943928525121e4c60f530d884210da985d1f1038d4c260b291e0a60f15cc96d530587a63b72981c7590eae18aa980c5c50ba21e2297fc8b7108d47ce8f981bea5fb20b421a47e7906a1f9a97dd2d9038d4be68b48744a5e31f848f881bea54b078c85a52858ad24a949788aad0bee169c33d91ff110e220c44488b711761f543a2858125094a9695292f0a5d728dc1af834f255d476e37984e30d46476a952d2eb170e17742b4859f0bf6180c4438889117619ec44188b7108e2204463886918461a1c29492f725824a9297bc67b25eb11f4979c57d0e894bae97592f18f2630aa975c7550bba4baa977c6cf25db10bc3c852eb8ad2308c33d85f70bfe14a44438889114e10bc3c892e98d9e4ac2909c5ab24254b9e06f801e8aaf150c2ab52e5869a109496d52e382e64b8694d843aa5bf05cc2f192dd8e2e46028d9c5fb23654b6e2fd8439105220b446888b70fd222d40ff92d98b021d1296bd16d10554b561ab8ee6a5a704cc42388b70f814b462338482a50f1e4c94352598bce4962967c6fb259b22d4965c8b7114145f62f1917ca59305fc8be52c7889211f2962c04303294b0e0bf81f2a58317d42f98c25089230a295fc52918454aae2e28788a5230e040f95287a52215a4955842503ba10d48b3882d0ae6160445b88b5250d4af640c87a1800221f43d0528b88564a2a95dc5dd03ba47f62fd91fca4271ca490952b983d6439e10f90e6a56f06840e1522b8a8e17cc91552b583d612542e952b380de071a958c33d0df14abe3438ee6a55b150c0b28558a55715a49488c2b0b3e17742fd8603110622dc3ea92ab155a4ab44238887111222ec44088c710d2308c34385290cfe4a9668b87470e8a3c04382857d08fa111c1e98c13254a30a42d58564a55b4a442cf85dd0bf6180c443888911762204463886910fe23443f481dd0ad217142f98c29254a304c33d87450bf616040ff841f23754aae0d09284a55306bc2c852a7835e0742952c54302fe1c5c2ac52a38b1e0742950c483253f43243eb52918f264a42949d293117121be444886e8f8f20d43e34d8d80b6046a6c0cdb71b02096c6c6485b91a2216a8ddc75b081e46ea40bc03501c9072610f8816837f07242b981be8fb71f6c2fc84e7106a2192948d19f25214a762dd85b303e54a6e0e19299a3e220b294bc5430b3205fc38b85e30ab14a56419843aa5271be4451c8a511454a465c78569170e4a3e2fb9217069a4a364438889106210ea945c36924e14a262fb9217110e2224418927d0ad14a1e33d8744a50b071c03a8c22a1d343a48f3515d885a4572941c1db03e54a064148438a433166c90c52138a8e17cc909527f835608240eb81d30212061491b527d867210ea93dc339087149e62fa8788a4ef05d40f95275834249ce21291678bf6459a938c3d322c547662a39212918b4764462526f8846068421a9165232945c62fd833f01ea45c421b526d886a2f94935d1971055481e2f48173240e47340e150e98ec210ac0f390e924cd49a691c8740945b150c0ba8a2c831306440c4801ea4cf06dc932c1e70421498e38890a8a4c319e4241525f83be481a92ec58f0791496e2f98788a4b3030c0f852578922174a92ac4212359494e2e784daa4a3061c00f524d87760efc1dc516b8b3e423438b916aa45305fc2f1871722f9476646388b297d31f9444488cc97cf178c0ba81a123012f963a78be38e221db25f0d2090e792f7e3438f0e97b706bc5bac5ab03a52c1e2e185c508092a862a18a2d8e1e15622eac6790df115a62ea8bdf160e2f9c5ed8aa123b22fa45f18b7503ba48cc5f285470b521b345f08a2d06be48a41a883d91dbe0e8c1d08568a46717a42d3870f238146ce3f881fe97c706dc8fc923297b72f9c58381af0b5a2f6c5ba81dd23b22fa42f4924d0baa2f9c2d6860b23b22f845168bdf083a46ca5f0cbe90a6e2f843438be30d9219e4927c6ab1e5547663c98be697bb13d408e4bdb97ce16b40d78b0717be47e45ee81df0f262fa42f491d917b649361e981d302ca063c5f285990e1e45f28ecc5e90e2246f446288c710564762919cbe717c21a1c33c8f0f0f26106a5f3cb0717be2f9c2fb921710fe221c46888890fd220c49198aa123b22dd40ee81a1084a07fa8ecc1b723b1492e2fb92172493221c4448831243948ce5838bdf17ce48cc5ba92478bee48fc90b524582ca07ca920c5ab23c548ce5838bdf0bee485c4438889106206bc8ecd1f917ba1f7e21084348bab175458387df246a17ac2f78b7517ca2fa40ee85990e1e45f48e0816502fe2a845ed81af0b5a0f4c0e947df960e2f7c2ea8be70bee485c44088871106231c44488b70fbe20c43ea91d9145a4904550923322b210ec21a812d083e07d48da81dd16e9490e06181f4a3b32c1c5f385f717be485c44188b70faa221c44488311102231c3ef887f11a21fa42ea9241154248cc8ac8063087610d4198841f236a2dd40ee91d903f946d62e291b4a46706740d0923316e9469621591a4a4832c1c5ef8be70bee485c0d7923316ea48fe4438889106248f62128434a47717dc8b79216a473) (ReplayFast.packedGroup 6 0x30ac993887f10b606f40ce857f03422e1c217820f041603bc08885d1184e4e043c841bd837a2ab461591f5264d480e55691f58b4247d20dec735234e2ab44ae8961037a018c0408087027e480c61585a1267d4d6e2339260837b469c5568b1f02e6304c9ad81bd07a235aa9adcc2b155a2c7c9ad8794a70f06c400f5203833a06845c391b1240608229c2d29d0ed94e0e35586f6a7031b3c274537f8dae23429bec8c90ed94dee33c8f24a6f31ca42b6537786d6058a9bac65308bd4dce91c8554a6e3124427f536d8d9e03bc9abc46709d11cd69b693570d9a3bfc73087930e694dbe36b84e88e6b30a4616870f1e520ea4398c7350c261cc2917c59b0e1e17842ac918121621604917536da6ae1b346148aad02ea2c7a9b5c48909c94da62dc84e4a6af2ab49b48c2918561e549ab8b1ea6d330ac5568b1f02ea175c55685a1234e3bfc30088812162156438b83d118254d9e30090b30ab14d960d88162a6c71a5c36e52a1a542071a8e3c5e702ea486422491c6a6b7480444191f10b4e48640e1935b18514d863d08872a6bf192422f5357a402220c8f888530b4e4d6c0e1858126ae1d129aec6df09c54d6e2f985a702ca4d2c6115359a3e2214c2d392d924314d5e33c8c22a6ab17a48de53538b4e05d45169351a2fe0702979d2f3090543f612790fca69f02940755343a6861cf29a6c67909094d2e42993312682111c9a4c7050ad91f2e3cb87caa67f4cfc0e35347808e195c124533fa3e24cfa9a2d1690c0d4d0e2be847ca68319e43a3533f9106181a998d2ff10a619e497a53278b4e181a964c6d709c5485e24484e2a403177499f51f786d20f1a8f6d1d523b7011422f479b8f3603428e5c6a309b1471e8bf8556896f12dc2e951c18c92116a3cdc79b0f7146de3cc87aea34f071458f5185806e00ec2b35145837244d602a8590a243042c00f50fb8dae1bda857c1650ad542b60d9801e9aff143c35584a909c6216c42848d18bf2476a3dac43d0f69231e2fc9330918316ac99348bf8bc64b222fbc5f723ed22de2fb91ec916b17ec8e548af8bc64702455c5f7238d229631e88aa9137150c85748938bee42b2447c5a1236d22362eb9184911317ec8d3487d8bee4802117c641045d21ee2fb921690f3087c8a24877843e448243ac6392269097612e8d7e906b005c87d402f842600ba100c5fb0401181e2fb860686cf08641b342ad842e0ab2228c43d08a1114e21e845288ab10f422a422d842608b2118c213046113962fc84e48ab3150c2ac45558a861552302c5f70c0908162fd820483fb17ec0fe42038bf6080a275c5f909d513a62fc84e889c717e427144e78bf2139a115c2130455208641a8820909f222442745839112160a3e2c8890f891f9644487e490972224425479b915e1e6a3ccc8c10f3120e6460883890af229442b4811914a20423e1c8a50f8520164528804900722dc4014853916e22d2321c8c70c851e9646387a49083231c429481d918e2072407c8c7101d1f2646887c882b323440ac482391a2208a409c8d11025209e41388408f6321f43d847cd91361f32306c8bf0c19123e45f848e8f2f22fc3cb46439126190a306c88d0c1921ce447860c8b7b21ec2de484f90f216f23e4c8750b791e9643b85bc8b0721cc2c1448f909e123a0acc7c902b100063d280008f3b1e74000479b8f360002126c65d042b085412645ff8bee17fa87bc64721ed07fe2fd81fea67f1684300c5f70c014cf61fb82b70c420ad499dc01506f14ce60d5820aa22700c48895137843e44da44cc21d1131455e10f9156a1a7087c86950df8caa437a877c22121dd4cde33490bea147087c851424984360922123c21b048d116e220845a88c3110423047038a961c0a201c21f0805058e2a681628487086c121424584360912120c21b04810ad610f82b484a70874129456d8a8e15b22b3c5470acd15ae2a3856a893b111424e445d8882117222fc44108bd11ce2218472857b087c15e42b7843e0ada15dc21f05750ae610f82b886f308841bc53358852499a875c21f21d54cce0d481d0a66307f42dc84e4a65f124426c52dd82f24b722b2c67f0ac94cb61c18f5ea65720943f5532783a6075c0c39236a643121c05a84d89a67154c69948878e36221a965c34f0df1493e2f491d0a3ff1c6c993519b8df2211e9658846a327233442cc88910b1221e2a185e9110d462643788cca30f461c42948878eda05fc8c94869a31211f20e2c7e9185a17a42b49325155a493c0e28c290b5230ac61187d58bee466c4438883111222dc45d87d525f507160e28c22909317dc8ff41c580ea19fc0e247d9a4721d1a2b2c54700ea169c99085810afa071c3eb87d9114a222442488bb09021d1c22387050ac91d0e452857d1092120a0e2c5a702ea28b43a188690b02231c3e981c48e87169c3878a2d24721d0a994c109021a007a516c5a70bd228b297dc5a700ea19fc97d53258fd2493c975c5ad0f29493e2b4867b264a1fa497585690cf630b48fd8c250d921a1c92753278bd24b22992c7e90f29180e2fb8602a1531d3c8545323a39e06fa990c5470b4e19fc98f87450afe22e445d88a5111221243ec8481037e111c0b28566a63f169c03a867f263b071c8a98744a637124498cc5ed0a62134a98bc36907654c56459873ca6270f4c0c78bdaa62317ec0d081fea513))) (q (ReplayFast.packedGroup 6 0x12ca0e2c95d184a30a40de8b1f038a0f5c0e7808b011228dc0748c2308ba030c2248dd0970f1d3c3e4495d889a1e4c4ae496190a61d124aecc23037a30a42cb8c2d0bc250840b29423170e06ac613895d18261c6c58f88870b7622fa4aec1bd089a16b44ae8961030a062c58f801f038a020c1eb81d6984f06f40d5844d184616b42f6860b0a62309c23385970a1247ec51b849503ca082407780a106861b5c274885d10b642c444e8557283e1bdaa11d42102ca30a461685e1089a308c0de85ad0bda182c2988c2708ce165c28491fb146e03dc38786790ab242c443588b32762160439e5421985a30a40de844d0b5a2c7c0e29421170e06ac0e983d718261074398871b02fe3a42a10c44d184606f42d685ed0c1614c461384670b2e14248fd8a3703ba03dc8ff8c1307ae073c0e98063033a4e749d8541f8d46111c26d53bda77a07f2a0ec0f50401506e32390992833186c3975417892a136aa0ad405282742ac30154119176503e8e98602a81b02840724c2b8ec21e42226cc2b163e17742cf86031106214c22687052682308a998c663213111360de844d0b561e542f991d5088e2c7c61585dd0b3e180c4418c230a524cc2a05c67b0e8d4e168b69197270950262db84aea80f214c97f9342a80b07740f9540389121f22a00c5cf09b14fee3298460a7ef119c90b53f58bae165428f844910d14e3e9c78558a583118432784d8a5074f643c451a78eb6103c3c44c1b88561e42226cc2b185216542eb8c2327f619e42268a37234e059458f85ff110242c42ab8447258211246129283170e45b40de915d23a2306a941c5ff110a228c44192ff110245b443f885b0a5207749fb81f1184e02d424884db0d461bec0968127090615fc9cb51a7985630a461193f50bae17fc44192ff10a622048b6867927f614a42ca81bd039e018c242848308924b042be8467184a1cf4613855309222c7c67b87552506174a226cc2b1852308c2eb85ff110a228c44090b122da19e49fd85290b2a06f44ae8961234e05949c48557163e304c2238449258207140c2818b184a0954045844d170e06ac8d8801f021a08240ed85cf280202d40fb54018296136c198895f8d461bea226c5950bae17fc44090b10aae112461292c1088e048c8b681dd03e211344af51a7985630a461193f5037a073c04591a6a7eb175c2ff888310a616540de83d327ea4d029ffd1b90c014ff604581cea7f730ac6118c290bae165461685ff1106214c33c870f0e8d257e61380b523bd256e1b987028f6f161c2c781d4889b19e40ee85290b2a175c300888325fe21fc42d81bd0376257c4ad846708fa120c9b7844d009603f403b87ad0f5e1e5c3db816d01a2224a9ced2ff10a64e729fcc4910a0d4fde07a936f88ce4dba9fac71718254fc64308884a7a706ac0eb53bd8afe13929d5c50d242d1f663ec8558a6a706bc0eb53498b1e4aa2901c5b903f92ab634786c6837b06f451b8aad0a5a308a900c4470e0a4752556d2010f262ab28c7d16d03e12ab69008aad037a28dc616918f184601c42d2920318521b342988c2708ce19e4241884321c6216c9e98b87085e06dc10780ef26dd480e5568c230b4a06f451b8071163e28b433c935310da15fc9de5201a75630a45568c2b0b4206f451b8b1f0a5e4804441885325fe47c490185f32691480e5568b1f037a28dc615852f2402220c8f892ff10a64eac61485a1231e17c461180710cf2120c2bf857d27e2480a8c7cc2d037a28dc58f8c2501d2463a9d5caad163e06f451b8c2b0a5e480444191f125fe214c611807127551f6e0d080f70fb6070a9f9c6610db9462e22485df2316155a934d2690ab14d26611807126914fc639e816527b54fbe3d0867110e54fb6020845ea7d746243b453e9a3e24ec29f3c46701ee4f949d85351a6a215629f2d2ff09054f8e25785b70ed14f862f081790e3615629efc1b7085e0f229eec44702ca159a9edc5a50e0a15b422393ada75a11fa9ecc5cd09b54f5e01d808ea7ab12bc42b87e2a7a70684463c0f7118d4f4604793cf801e064a9e6c8610fdd4f2e98185d2a55b1c1495653c98b4205e49c453c783864f162c08740a78700ec01a84d6a78316e425553bf86da1c0a9ded0c909054eee00a8192a73f45149cf53b9806a13529dbc64721324ed630d872ca6ef06cc9bb53b38156439a9d8c7ed10be231a9d7c6a70ed14eb62bf81c6a69319e42428483088e15fc2be81c10e7a05949a453ab8b4219e424284830afe15f40e093a98aa61cf29d3c44709ad4c26382930889f71a5c27d849ca74b129c37b53a3892a13529d0c03b08b94e7e8c2808ea73b1c3c5f0c67917c14e561a18132a57f124c2e941bd837a4afc6128521184542b60dc90aca57f4afc0de8aad23f614243668c290bda161c2c28c230a2a309c24890c309fe03bc0888b870f260684616878b0ba6076c9ce939510cd4e765168b1ea73706840ee81fca73342cc2aa52bf98564afc0de53978bba180c0ee887f272b438c0fe5393a2be07f29c8c557271f42c44408602a71b11242ab84a92717215c43653898bae1c5c9b3538181de139a434c5572162220430047358bbe21a20dec1bd0f261cd2434c44910d2155a39ac735037a308c33c8535184e119c29b8c25091230b4355933f8dae47d627186f30f531ea4453518788fa461c25441bd955a) (q (ReplayFast.packedGroup 6 0x148c65e555b8a1e14546604cbd8a3214a465e55598d1e1b0aaabc45709a54f2e2fa93caaaab1924aa9c03b08c128de2cb8a36aaa30574054801eaa9f1674a6c554d8b3a181aaa5c40d283d55262b7857f0c0246e40ff55478b4619e4a0355458b5602140c681d0aa871774aa0d1ad0c0554fe6fa8f4f05a63fba81fc2b7057a02941834fdda07e3f74376903caa7b19ec33c8c089e633cc477586ed1e5954ee171803f01d554e633c8922aa6f0af417e55359eca368412c8f90a9bb167ca6e8606aa67228c44254dda9ba221279cc5f30bea443a6c2c67b180d35e633d8b0e97db19e45f64d759af2099412f82691ae935e66bc826704b636126bccf391af154c632a83a70e6554be7e18f7105823fb2a96cf711c220b347f6552b9ae23afc12c8eaaaa5300dc0494eb79d3e3adc12d8ef2aa4f072c0cb55259ede0b1c707550daa4a54346f682c91bbd5436165950caa4b384c7b982c71f89548e12d822caa4319e44e3551f807254763288244aa3754642948523138154664e3851513b94d9e2ca9366aa2f413c1ee8fc2aa2b1f1c4455513818604d2a88c6550485208638b8820aa1f3dbc70782cd1fd554361698f46aa1700fc1204e6d870239b2a84d0ab03e9208694b817f10e220841c45507854a312aa82c69b056d3ce61308f38aa07167c33d92f9a5f2180aa22d44524bd54061438240a03f00540cc4f5ba112530c0724e7da03e39f41c18f5aa453166491454ff8ca2090aa7ec03d033107e62f380cb03ed07be0f785b503f153ee2cf8602a9f3139c2d88600866b0cd476254f78bb21802a7ac7730ba553ce2ec85230c01045608a8113003d53c602080a101cd53be021856ca9db010c0238566a9d7187431186dca9d34be430054e78c361a02a72c617001218a40c9872f23c1538e330868129c3184436e54df8a12181a9a2c0fd0f2d483e2cf8529268a483aa6ec8a30ded536e0f582b8a9b3176c30054d78b4e19e403881c7253e12128c7d18f0fd5070e2d381c2a9ab16dc27154d390a64842a68c64d0e5d532e8ea94cb23c1533e39786530acd53368f091d502be532e0228192a993426ca648211216e173c2378500a993163c0da8501298f126400f54c58c321a02a61c03d0082159a994d4ad265242d6a56820f041a06d485a54c1810e020400f5477807e51daa5fc6c90d5a3ccaa5ec5b909cd52ee2d08602a973173426954b78342516aa5ac46f021e1402a59c6210e6552c67788e5f06fa3a8aa57d32b07c952b60f181b104154e3e2eb938ea95730a4228536583c64d92a54c741118a1dc2a53c1a128a1513e05f944ea94b05cc72f54a383c6174a29ec4f50a795286286949f8912139a9c6c0f5068604c29c3c1b5270d4d76290848926ba4e32a4ec5990b462b72a4dc235003d5266351876ea92f077498854958d561d3c3b7465b8cb64d82a21d443040928de2ef8449146d524e38890a8a923213c466548f824214d408b54678ebe1e423fbc55928ce0e1a3dcc7f70f715236358876ea1a70bf48698306a90f521ca47948d1f4d523e16082cd1bd952361638df4a90f3d3ca438f46a9170b041678fc4a9130b247f754878586377aa42c61b0e65520e02194818caa0922a3fc59f28fd025e0d08097262151fe2cc85a715d951f63318590a8f7175c2ac54798a42462aa36d46d1e2951de32882f9049151d638b85df24d151ce2248556a8e3169c42991f10e8a16040e1546f800a0ae2a36cef106fe3a8aa35c2e9039151a6158862aa8cf21bc40f54658e2e1c44577546383be17a40fa4db99b72357c0968e24a8c314bc302545f8b3e504aa2ec8b7086946462ee887b21565012859d0b3252d066e8b69190832f066c0038196a8b705d42fb545986c246a2a2bd3f109d151563878740a6a34d548cb87eaa34706840ee859b02ea178c9a8855910ce21c487187e7234607f2a29d1970ed951460b985f6a89f030c05b84510003209c000544d807e0392a25c89100ca0002a24c175245d511e27a853ea5730da43b0941f08024ae43c851178d2a445aa22d0ab1091510e9e684e8a883029415c543f8922308c27f543d888a174a9abc85b26ad50ee08381fca87345a48465437833a0f22a1ac555088e1352a19c5d70c0150c636b84e682670d0c07a8132a85f1c6c8de542d8922136aa15c67b069e01bc13754298d3e02c415c542783c250962138200a847079c8dd52c586d246ec1db83b502ba4b12a10c65110e700fc124483f90e620fc228541f86d24e2e3b08404a69343c4228520381ee480c273533181ee07f2992c1e1084e4c42616c6ab164530a641387fa98471b6c36c862a9827193c22f495d803e11360f28113041107163648f10837b11343c9844d184607146168679037a25740c78c130e2210742d685471e2a3c3c99892a892bb11343c9895c963f07740ff495d985206f422681c512ba17ac2d6856723c2194c20e90f3163d30a62268793038a11342f581bd0b5a159c8f0865308b22574124841d163d30962398590963f304c72f8ea306fa43e4778495d837a11340e285ad163e151c99283d72692074a0e2c44d0f2630b44ae8c25185207140b2938b1826166438d85df0ab221ac46486ab0ee14e2e614895d038a06f40c58c2308ba309461684490d561b247914c2791861da20e2cc29038a304c58f841d02fe397a51bc5552716) (ReplayFast.packedGroup 6 0x5a4e2d4913b26ea2e2ab48d18508bd41168238fe50dda4112b47c0b1057912ce87585d2895b12b42d884b2ad1b16241e5568b8cca4262ae9d5d311952fb633d8becad13598c45d568782be1012b42c59915415a0e3a78f8c8d27193c34986c2ad03214c3a3567f8d2a1b0ab3ec6450d0259ee30c86c2acf316241e4565d8b120f2cb00965cacef1844310872eaceb03dc272566d8c420af2a68d66d29a159ce17c86c8ab3319541769598984f1d3c5c38c26ace30bd4364566f8c9a193c2b6566d8c2618843614b878bf62e1ab35c5990b46332ab34c7112cb1599e1578406accb19541235663a2a24adab30c46f0a0d597e33f85df08924dcab2ec24f003d596e2cf85d90e2e4e62b2cc59f0c06220c42991f1278d4e6628f844927321802b2bd55928ce1b0ab2ac76121ae101ab29c67f090952ce30894b2aca3086c1d9564f8e2e1562b26c2a507cd592e389870926c159262ec94baac8f018c0b2918aac8b46140e85643869a0d4451a56418e22586c462c8c50e7d58fe1a084210dae10cc37c963d914620bab1dc70f2bed58e638b95f6ac6f0784aef5635886a459c41585bb232e2f8ab19d26b0ed551d636b96310f521bda96ed4750b024b72b18c6d7293d58be2f294952c5b49ac21b562b8006001408b562981ea10943f88202a60f078421193072c41589e1a683470ad1568e1a695a2ac4b49ac21d5623824a07f2b10c1e1084646caa04c76f0b665022b0fc379079d4b762ef92dcac3b11b4862561b8e225866355876aac2f169c3a2531d8b4e4c72b0ac1e12c27108caeb5611ac221c443878c54ac23316438b8cb8ac1f0f441198298ac1b0aec3088248ac17110c2a48590ac131abc37b56078bb217fab02c5470be61d54844560381ae037400f53338b56061c99953738b324dca0b1c1a902c55806110821d079557fe2a58379079539d67f48ff30aa639d2951c587254557f6324910eabf724ac496801e9af319e46bc5573835e55ca39fc73f0ae21d1a8c5c5210cf2462aafbc5df0b3257daafcc7170b320d3433d9293281557de33c844926e74dcc3a34b8783c22e1aafac1af01160f540eb4f8d8b323e32af9c3d727f957c61a48432abdf1aac33c85210912119c8fa54758b4e05e4a3a55ed841e08342c485c50c1557ae8c48554abd3161c30555e7a3c22e2c38284470e8e432c23e55e58a6a182c2c385890a02173c10450bb8bbe51ca552c67b0cf22a927eed0bb1fb9578e2f29494a487179c92152b38b4e4acaa3cc59728f157862d3940aa713167c9c4518b8b2e462a39ac5970e694d062ce9340abbf10948b8558d82925632aadc5192ab5552e3239104a6cf175c9b341b183620822a91c6352a455226215954aa83f0b04a4454058856507a2a2c5dd280905662a28158891f10fc24743e38ca60f8aa9dc0a52a75540601c9500a93b169ca4e55dd81560ad2918c1b72461508e2149422a7c3166c9f0422f842608ba43ac02d10e921a62ca85d710d12e2e2d48b8aa9070ec4a4151a986de46a2911c5e92445576e2cc95c8abb305fc4ea55d78fe20802a63c5050a0611bca6355d58bfe14a444295d391461beaad9c369047608e4ad955d18a26119c27155cfa1c617ec3a7919503c257362bc87c889f7174c05684faab9701542394d7f891217946bf55c9a3fe16ec44355c783ce1d6c2fa85d2a72b01c49ca55c58356075c8d8923693ab175c2ca9414908f01d4423496392c625ac35789d492c71aac3568962ab87465c3b453198882111498c4f418b5217ac8ea4d81888211142f6853709a535d66ba8d8104c2099c7a053eb8882189c30a85ab0ace47540c7872e9f4746243b54f8d8e1e4faa79fd07b200e1b8c83e4db781de018c0a54d8b8cf223d26bacdb71f4609647be425d9aea3e3412e8f3f04c6362aa92d5251f810fee1fd85d2ab8356fc7dd82cf1f4956fe16082c91fc156f62a48443255156ee6f98e07058a37aa7c6cd751b3a3d5412c8f8cab73175ca849432ab6f0a24acd4e5b836e0f3272bce5b06fe395aadac3371f5921de0528876ab670f1c1278251223242e420255b1881a08cc1da48478a2a4b4442386faab5f042c24c8500a6bb119c2f385a5089205d42ab873510ce216c9ae53eb8bc24fac2ac53838a4e4e0a5c5c5eb0acd22be06080c317150f8e2b1846087c30f8c2dd83e08ee3166c457476b8ed616cc3b855ad8c0a46e410055ab88c2134a231c0410c9e118aad4c003000a0482a35c0a528d5569e350862aab4b050c1aa48b7916e10e2ad1c3330ad1568600480eaaa3b00fca8e559f84f60f32acec0a50569566e3259599807e0912acbd28d211903361e88356805700ac066559583c24c42ac9c64b051e564601c8244ab1f1864363558d852a0d7aac5c02b013203360668230ab13055c1b3558785ca1e2298ec1a1263956160c29376ab07014c12947b9824a012c03b40cd8f720332ac0c611057955fe13d80532afb19a4129557b809a0852abcc4cb027614f2abbc04f024155d609180e6aae70f4c0eb55718d7218aaab7c0a1023155b605590a2aad707742ee81f0aad3167c30354338b2a50caab3c669113108ae015822aa1e302ac02c8120819f00b422890f1019d559602f80590a0144de34a82df226d47ae347866923d5558e0159086aac343cc22f803b0545557e2d691faaabb1b5c28c84e6997b)))) (q (q (ReplayFast.packedGroup 6 0x19c3ca81dd0bca1b342d4850917da1c1489d8f4102ca111c0f987e30fce215c46786ab2ed717943b785b709515da65f481f4aecf228c4654bed8d9a077424f8bed0a7610ac61584f1218a06749394bed83ba49d45f6576588ce5d6633c975897db16a455b873f1166465cb0c4ab78cf22fb4afa8ab6aeb3168c2f585a924025d62bb1d5c92d8f1094b635761a83259dc36e56c78e225b1cb888434a40f07740d085a7240d5c4641685732e215d7e8818590ae8f10948e455c98f2a5d1cae45759abce1f8492257558bce030c1a881f525ae10eab6fc1dd0b5210d48b3882b105a16048b688530e825b7c0f9574780ce1b342158c2b084a5d1aba8c6790b46214c900857d24215d1e36781dd0a1210d48b38829105a06742b9857f0b02216c42990c5242e1d14278867919915a560ee95deab93019c2f585a9093e10ac5af86792b9244ec8ea80452d2a5622ae4cb5f0cf210aca0c90992b13109478c497f83c2108c3a78201086e0c341f34067ab1225fc033873108325724ba35749ac6e2912ba3cc492e475d1441591972bc557263888f14ab13019c4bf8c9b18ea108c0f0841916e2179cba397271e123be463bc82b077a45b49488ef097e305940e8498188323c524bfc0670e6210644bf870f1e2925fe03384190bbe1cc45f88b3b189a3c54384871308463c240ee897f13021e3c78983410daa1b4421b95d7112220a441583231036208c8b683e12b1247425f8c5990e2e5c8cba68b4892f7077421281fe80cf5d2c0334979884a3c5a033cc772e921794ba881dd2eaa317c4bc897b085630ac29086ab0cf21b3c37995c9113e229c45088a9148a45b48cb915110a620cc0f981f50ed61dbc0b280c7017a1c1c386874d17e24ff455d81a102ce585c8ac873900ce4d825f8d27d17e15d563988c772e925d443888f072eaa0f540cb8e6702e6105c56e57558d0e3614797575196b6105c59b574998ee336c6668b712eaa16b40ee842b18561b3cae48a712bea30441a6963d2d8557262f380c306a207d4b6188a30fc5570e7838f2f238f0f543434c778e6231dc0cb8599238e1c3c73395c32b9205d4afb8ab6ab87471c38785df2b864b74b1d8a7ea38f1664bac975118c62af40d091c698ef1cc463b870f2e915d763438d791e5d31debac974d18ee318c2d686790a4211242cc849f035e1cd40b281d103a60f5434393a11e415d6e05e9360ae9b166438b974caeb32d7cb1c8b3aaeaf077493a53d581864f54921575595de31d45b881a102e607742f39753a39e070aae1ca7903421aacae157518b324b7438b974d15115d3e1a08eecae9b077445f574b8bfa1e52ba4c42b084a3c72ba3cc9b2e8b108c21a5743883e10e29b5c50d26d55d0635585a30cf21394a4a4d858cf23612b9fc67b0cf22fe2b9ec4492e6d5a0e0b29682ae770f5cb4f5739867e5852b9bc5990bbe1552b9ac23305455c56b8a85d2ae6710ac61553438b464d0ab98c1af07aa0752b97c063039d4ff61ea93fca91b1794a46572d8e4e1c84315572b86a25ca633c9306ae4f078421197232e4b15cc8b357238846078421a91672e2220b2b90c7050e7d5c7e29092c6adf743ccb7d845ea687155443690b1219222cc9a1571d8cf61cfab8dd0d10e815c6621191bd2e2f49ac21a57158ec2595420397138d3e1272b12c3512c4956c61b495b0ae23214c9e2562f884658bab87c44708f95c362339186ae17232442988c321c65c2639e858123295c1e3678c2aabd757ac3b55705913e4e0ab81c89f0df512c6b6e84b089cb119c244852111862334465885b10b2212c45184e5095e4b4437d80ef016a018c198814aae03183c36e56ff8b5244eab7ec1a12c515bde1b496f6adf7193c17f53e39082465c9f156f9888e12b2b7bc3d1076d1cd62ef867928e61cd4858857d11664842b7ac7bd02615bce1e890fcade30d6c774563dac7a10eab77c679189d5aee6518cb10cf21224b5d56ed85260f62b75d0e326495ba642f96c0a403214c97f8747240211f2b73c35114cd5b967928eff07a21a1ab20c82d0871570e2128341087246cc41585bb2b853c9e793967d1e494fa603880f708ce4fa48ac5625ac4a586a20bc6792c81071620b81c4a63b43940984743a63a1d0c3eb56e3a1460c12b70c53529695b7e0b287052275535ea6b91532dbb111c3828f40a2a7169c0388679038e454c39f56db8a6a1b32613c42718fd15de2f294a90ed615dc46488530e8e5b6c2448c270cf231e2b6dc67919415b662138c40adaf191434056d5869a19ec98356d38e0a5782b19d63308695b46387876cad9f10d48b396cd905616ec8f756bdad7a007ab65c72523c158a619f9628ad930cfc77056c78bca58d2b62c7250d7a1e22b61c6790a421be2b60c50f2d7f041cb1856bda15a093c040810f08de0182b5dc6f323ea22842be8960a59b1cfc96686f2ad73122442d87c90aea485ab5bc6170c521cbab5ac425084e3202b59c03f2cc950663079418acf719fc7804e978c2a189c3974e958c1e59ea73dce7b1d2e1bb474a56b18c2a187434056afa8fa1a02b56c521089241d2b55c6170c3e1a0a934c59924d15aa60d783ccad4f1a1c79056a5874a5a8e021824687d31abc37d4219842e08641f456a1866e3ba2b4fc23307755a760508116ad3719ec780569982be0de2b4bc6871e015a569af941b1e81) (q (ReplayFast.packedGroup 6 0xa5e1a0930680cf1f6c39d806718d6318c2f68761085630ac3678679188e182c2c285ad157a068414b976518e10a5e63186790a2a4fa47928eff14921a1c14982971dca05541a480e11831311e28485370a622924b218c708e771cec3ca4c4582ca4642520c8ab233128f623388d08e77019c3ed873b084a28f45208c450e1e31249378abb2abe5d22622c0670fb61cec2128a3d0e62290478e878f1e6a0d0436b8a4318da311c2f08c438e9e58b43b64a438bda14c4af4937094833114633874f0bc21c3cb8b876c947b1b3428480670fb61cec2128a410a6e14c41a08a3d03c258dc52195d6947b310c51e8c470cf2319607a86d708ce303a520cc4503c258dc1a08a412bae14d40838c648e771cec3ca535fa35625e268ac5ab2be92ae6298860a8e7710943b087db00ce10acae4870f0e762ae477d4bef8b5a182a55cc70f1572317c1a086791dc2222478c4ab98bda1c1468a86cd0b5244ec7a08537008a12d426284c30ba607a40c98f0907aa10741fa835d220e0c0239dc70518ce0d042d4913b1e820594022935f1e321cec33d8efb08722fbc41683d523e24adc55c55c9885630ac21287db00ce3c7439894192cee1b3436e85310a6a13d4bb88a40ab87115c7a05465916222cc42d919709c616dc2d8876c8fb71f6c3ca52fd8bd207ca648c5b70b622f8a4bcc5db0c051f6e03396350fb625e42f68c910b5a557c305853128ca19e497e87312b925cac64d87172b8557265388a550e2e5c9a97ed6350fb6019c4bc8c912abe17b42d6860b0a6251942849751105a4bf2a32cc8b2dce299c66480f72c29324664885a30cf25724a3297270e7e2b2c64d88bb02f2598aa32c71728ca49bc64d55c9992217b436685a90a1214dcba8882d2e8a2954bac8aca9923322c9378ae092f332440f084232e8a459c416858110a6484466147dbac6a1f6c2d689792abe17b430585090a62572439895f8ae4b10e438b9711905a214c39f56898e2e1cfaafcc42b18561b3cafc86792b861c5c5388cd92c870d4423380f7181d57e666687172bf23c1c1ea8c0aab93151c21581af1856164436791030cce11cc02f83cd07aa590cb4486792ea25722b44c68714ce332460580f70cf638ba4bcc7db2c6a019cb9285ad0d9a17ac4bc4c0f8df21ea427449798a12151c66186792ea22284284842b12fe30ac29d86cf2bea1be41a68c0e91130a4c34347dbac6a1d84b8897410e6210ac61586cf0fb6222433c85ed0c1616144bc85152d121c5ca328cd903425d9624885d32ec7076c93956899e0e3cbc1ec866105265b5c77686ef1e6522265708ccd0e2e109444447dba93a142429b85310fb619e4b4483512c7a1be2b44ca712d1228023edd49d15c2299c6648ccd03421c5c0bc91810b621f6aba0c5ed0d9a14dcba057598342535aba0c6cd0a1216a42158c2b0d9e5d04b6fc6792dbd5d0657096fd14cd5c46b1a806715ce10ac61586cf2e22330ab92ccd52e9a2d9ab88c5a70cf25c4466a96898e2e05e4b44873eae2319e436685a90bd61424b6fd75111425b1e1a086f8a7d306849f45635884a4f12b17d71d069a4a5694a88bcab9f05e49174c858bda573c36685a90a1214dc298962f06a210ec414882b105a438c42d919710a65d443b5873f1a22321436f9202ac5f16a44f98a4d149e169c95b867908ce0594af355cf8fa647c43d59197105a22f43b5843b0dda1cfaae4c8a10df14f163888435105a214c68896350b6a459a688c57327892fb6b889166956f5d4490f497f835e30ac251c4f10b21105eb8e834d0cf64a4a0e2cad92eca2b8a033cbed082e019c62681e1156e577c5244067882e179403381c51672167c301887f1116438c411883312fe105cb6f81c580ce179455b841717da17ec0ee96c7083234443a784a32c6e291a033cab7082e2fb40338a09165a0d44b17406797da106403386cd0a122adc20b81c52e8a07742f288291056573c8b695c92db9071624f8a3d01861aac1a88dcd038a3c4417a8edeadbf2fb459644a38b3e180c43f888122da465c25181f4956f2adc3ca56c797da179420b8c4b0b3e450e91f860298ef20cc91e44a38bca1f24251876e956f105c5f680670d9a14d42848ab7189a31c459d8c6303c2119c2f39758956f019c3668535082e2fb42f28ab7165a2cd4ba08b30956f2fb420c8067082e31dc21181dd0b525d149379167156e20b42b989618b02258263bc49f18861aac33c8f112cfa3c3a20bcbed082e450c63b96c716e6167c2ec8603111620cc97ed7452e8e295263bcc772287105c5f6914325fa2864b12d63716914bf638897272c4a282a8a1c067082e2fb40ee85e72d8e5b7cbaa8a54882f2fb420b91432d8e2dcc2cf85d90c06222c41997451691450e20b8c7797da179c20c96c7248e31da64ec5672286478263bcef903ba32742119727086a31dc784441797da019c36685a90bd614d42849725082e2d7c5a484232ea24bf220bc7112e4e105c59f572597da106403386cd0a1207742f397632ede5b7e21197252dbd5dbe64b976519155d8e24f87111e2a53443558f10ab93128c0fa4a43820e290a5f6c7952ec62fb4033976f2b915dc607a8e2aaedf1aac36685092ede28241a896dd1056109421b56dd9082465cbb596dd0ed55dbe35586cd0a1214d459a8b312edb1224233933f8cf24cfa5f6d7632b92) (ReplayFast.packedGroup 6 0x10e441691f122b201d45af4f358ea20d9a642c5332b5d31b69458b4898cb108caa14bed81fa2d2256ed31d04012a962f08a698e1e46f2527cbed086907160ab81c4949b124429984d893f30594a3840fd81fa1e522c1c34d162903f64fc858301fa019c526870f0bc216b4ab981af11b20594b42886b119246f45278b410bda557c59f860b141619e4296853118da2d0a527c5e10e1e5a1443588c9237a018c8c58b3e949b27e42c180fd00ce4c4c5a28a4d2c6e2852526d55f2e462d8a4fcc58303ba03f42d68067149a27e42d685ed0c1614c4284955f262655cc46c806302ca3cd43f1916d0f8620acba28a5119260d448ba4a4d83ba03f42d68067149a27e62cc870f13f1293607e85ad00ce4c4c1e988d902ca3cd48b687e71056233c0ee8a4d149e323453484232391293e2f494952b922942526c5ad2bea1a1c6c28f0093f707744fcd17d13ef059446c48db86923b7a46cc3d322f11f3eb148a148b0703f49458066838b1f3c40c416994ee08cc53a40fd838a3214a4e8aa513f227dc033926f13f61c3c2f081a101fa5a0452640fda45e05a40bb870f0bc2150c93781a10bf614242988add0cf2454c9a1874711b2236c527844b116622ec4298467232e160c9d887390e6e040c07e93610e9a1a943b44add83422936b148a4c93f7321c528867921a927de55289f9190a2b742f0870f293a17b44fb860b0b0e31940f08423237a27ec46184910a02438c077820098cb2b04b6f89f293ef178438785090a6231940f091bd2bbe230c46489f721c6214c33c970898cb2b044f98ac50cf20d4463253e98dae303a56ecac72c6e27f24fccaa513f23214a4e8add24de068429b8b450bc21c3cb408b3e95bb32144fc8aa50a6e52742f6806703f629fc53d96e703c22a0c28a8adc954b27e4642949d00ce2a94b8581a10bda10acb098c2b0b121b3c30585090a624fa438797190cf2454c3a38a1308ce5192b8cc1a12c52283a9f4cb5b142a4fa45b4570b80ce47ec2c49612ad0319e49b98747117645448ac84771e51584e215972b25ab0f448d24c6ba2a24562552caa5293a10ac5428a7f13d630ac38786790a5a0d4436786f92d022282552c53725aa47ea4fccc8500ce07ec0ee89f9154a49bc9198c870cf231ac52890d58a5a4fa4b728531192531ae64385372dce5b9428a8c92954b27e46428aa503ba17b40fd8c6b0c1616142c389fb0922290c280878b21aa174c08b800f03d931aea4e81dd0a6231ac38795df13e627dc9aa86792e1531ae5638ae92c2627f2552cc8513f214dc2f4806703f65b9c5524add9e1a106c0708add0e1e31acafc8ac495bb57e45744aa595ba2a92b73d1fb0b12161c2c285370bda124452186db2dc256bc3c7878b0ba607b41b596e707912b7656e870f2e322b0428a8ac495bb2b7428a8ae8954b5b9477f83d1154927e6bab89f8ad174a6421d49f98bda019c4fc968b25aa182ab6fc52d0cf23ca296ac58708564b5461584910db6535c280568b8a625a2a9dbc0c103e927e60ee806723f627e496a4f299e524edc79249f9a3f6161c29b849113f21402a6bc58906d246941e792fd87a2226296ac58908560da48d28c2b079e0f4499b86870802103455295a325a9321636685372dbe49bc64292fd0342142459f94d714154bf6366853700ce14c42d485ed08564bf41e8972b8d0e35e4ac44c85adbe49bc2d381a10d9a14c429b85a90bda019c0ee943522ce059420f913b17161c142208459190a0da497e8c2b07461004b21933703720f3ab6fc6cd0a6214dc28496df2e562a0c4f58a7b01ee5ce2b95ca8314fe27ac07b846706a219e460797178d9e5ccab6fc6cd0a6214dcb45561386a203dcb09568b83ba27eeaef95f913f54bf63b08547234a10ac1b48c2b03720f1c10e93370802102c20685cf1eb64bf430a862308821b1426d52fd83d644640c48459230a4bf263bc3490875071663b81c515025b7c5b1870f24de2d040d0806708560da45ab86790e7e22ec8a8915900ea2c441e88f01078e5a2c78356df8d9a14242f585a924de2d042158c2b0d9e5b7c5ab4c7798ee5b3e35581a10bca1094b67405980b2045ab73c3cf07a2094ab31d4c301cd58ce2339751020e4ec297ed4ed009131de0e28c7724d75c8c53d4c77838a1aac0338c772c662a1263bc6ab0d9a142497e96dd105610ec1a683d114e907160ee927524d60714572870f15b219e439f8c771179572635585e90186149c0fa94098fc61f9c42b88cf281127e6077842513f149aebab926aa7ef142c9fb526b838a17a4ae4926b158e1c3cafb8ac0a4d75d149359494ac671c3c2129632ab93019c21584252b9157e6212810713f30d04aeb41c5abf2077493a86cd0a1217ac2d485e903ba07144fc8351087620b4ba88ad8838b142429a81c4ab933c2420695c8ac870da4a028401043e4462afcc4250d9a142435596dd2bd320ac8cc533f8912119c355933eab931b243558f1aa86b4adc8e68f34a5fb3be420686c90d563c0a868c59f12f13cd60ee92fc9e3b1784b424c718cfe1cfa636c70f0e7e17842d188b3117242c4864968525a2059403181d098d717842a191bd118623345c3886f090e50d2633c5150df1318e2c585d2988f038426b4c19a1a21cfa602c8c910a65c723edc5e123791cee33d86791809019e3ca87db0e76019c6268c630cf2))) (q (ReplayFast.packedGroup 6 0x30661a6867b1831536e3c78f16a9af19ec1a686f8a8bb088410f8400a4b71094a2e52398e52496a56fd23915be06845ae94bb83ba49ca91cd23926e7068491f94bb0b6a49ca91cd24714fd25ee1b494050856536c2004747834225ea254c369081e0ee2113c22700ce1d1c65c84a915ae1e54aaf85ad195e329cafb96112ae6591c46c47d98cf61f62794d0c911091d1e033822709522b5c3ca955f195e1b3429a8cb5194e14242f585ab1e51089e11392390e8d26860318165039d1d1e4d0870f0a9e089c254806714fa1e542f68537159a1d1c3988ab5032e05fc94b8e931d2221ac28a841d11922b44070876b0922472a3a3c4a900ce089c3ca8acd0cf214dc2f689a10e1e17840fd94d715a214549a1844726e61d1cba08abe8e8f19e42cc8746a9af47ec2c38a4321865b9c3c786db29ad268611389a12473557c3ca4aa182ca493a4d2d4b52231268611384a900ce2b4c272d1750f290e26233847d088e4dfa113c4a900ce1e541138389159e32ac64f870f0b5a57d45fd8b4d09ca314494b923918e113962cc870f0bc22364945816518f62a848c4935487132684b1d89a10b461e541c485ad2bea089c0338bff1b0a1394b088c5510eb21d4b8e44e58a421aac4d989b70b5a1794945957311b231fc031808500fe06143a7801f0ede2334272884b1962120c29a84652b5d26863ca838900ce26842d695f513494cfe2158c2b079e4cdc205513b8cf62c324d2c70f16962fe435589a5189e4a5c91c971c934b4a2c46c968318f126861138067194521d645991972c35214686492d08aef462494b4389844e019c2548ad30e1e57dc56642278f2a12a40338577159e44ec62888510d9a327c29a8ca908ce168c33c89a1134a14242d4854f035e57d4aa28bfb169a5a4ca0581dd0bd2059445988b922da20748cb90c9114607dc1c4876b0eda11f42418875044e098c352874b106e1be4369860ca2771b3464f85351952119c2d186790a1217ac2d4818f2bcd21462d487050e2244ec0c78c508aef1e5436685350a12019c2bb85a319421aac428457780ce12a43ca933f0d9a142429a970d0d9a14242d495f52e721aac33c85772e8310ac61586cf259915de36686ab0a6a15dab9ccbf90d56502cb6e88b2a67f1b342848535159a4cfc568570d8bca16a4382871122763d042239739031e313cb868c52ae7317945668ad12e1b1aac2d1867909125c32b91c64f0c9a4752b83c5152dd3119ca21c10727d112a603384a92e9632eca218ca70cf247ec2d48b55197205d42f181dd22f74d648bd56e583ba169cb5dc427012d58ce01e8194a88712a40338caf16aa510c65c81750b4e1cd4653544380ce12a4ba58cbb195e2d540ee81a10d9a14d465a96c1020e21943f981fc9e535d44b744f278a2a119c08394428953019c0d08f290f2a12a48fd85a90b0e14dc2f692072446328c62a86792c6632c42488a4321861e3c36d94d718fe3c9c07084d509b2193c34084271e3158ce65186790a2a5b92793c1bd08361ab47888f0f2dae1914b0944a99e52068491184a890a35b7442e96c089533ca43ca80672e4612a465586ab1956169c65186790a423c9c29a8cb10dae5aea254cf290f2a019c36685350a1217ac2d485e903ba0684b1984a90cf25d443f688a103fe1bcc20f97068953169c64f8ca10952059495b97390fa112a62448b8b088e12a4428973990b65b02b19c1a10d56327cb198ca8ae4717a40ee81a12e4632ac63f86ab0e9e1dbc46190e323855c8e2d386cd0b5217ac28485352e725c8c0b291e10e0a4d544649751193e1aac2bb57398d9a14d428485eb0b52068463c963318f95c8e92791cd256d4ae621592b8a6e71a8c35684d701c206f23a3c74f0e1e17842a193730e8e111c45888b3170e465c24387690d46134ab8cc64f0d893ca63ca81a100ce07ecb8c85ed23f614dc2c285870b525c8c3878b4b0cf23ca428a8b4f0922290c86186db0f1e1e2c07785d303b607f43f590b127c22cbca6b96e6ae4747ec2d48b50ae33019c5a680672e465c645a8572380ce1e5436685090a6a5c8c5a6572b84660d4c18357238d562d2cbb68b4eae3358ec5a5570b97d21dba860c53321815c262138bf4a93f1434083949ea96f2b34a5b8ca2adbf052c065835303795a1658687d514f95a0656787d517f5584e30c86c4998b14a428c8cc4abd71a8c22395eaa887109c36b9442aa471a8cadd82cb05a23e92a4ec67918c1525622c84d4a143068485081fc80af016c02b47238e464efa8fec5db23f9519624384d8a8ab0cdcaea47358a421cd298ec04f003d4c1e090814ca5831664a2a518b807605528bed5d30ed52fb633c8a7e96e310dc96b81f48e772dc45af844916cd093696084d481fb4b5c21a406797da108c0f0879500ce0dec07e85ad07a62364ab9816506824c1cb1084391dba069c415916d0e760954045827b050e0d6c75c8ea1057e548c897824c8e770d74aaf873b1af2179c0f940fd97da03f41a093072c42068433c8ae0a2f302240c581ce98db19bc39f4bed97da31b4033931303ba03f49458c9b0b3210941a092db0cf2322a636cbed18da10940ee80fd00ce10ac77d83d1068246cc2b981a125b619ec55551758a6e1b3286ac5e7019607d2636cbed03ba03f493a8aca97db03f40338c6d084a2fb42158efb15120f440d08b19069a) (q (ReplayFast.packedGroup 6 0x26c44da817102ce012c291807b0f5a1ebc3cb8839017a122c25584af0c72114a84cc297213232928bdc5e703ba1f443e990e322da07f40f880ef2389426684c829722f6089a8e2c0b52dbd45ee0d09451189e06842078729238a5bda613c849257622048b6854502ea309a84cc297194a0a5c96e44a983423c6414b8227095245ec2ee90990faa5a045ff91a982ea4fd28bdc6790b4e4a8284cc5f30b4e212429491c52696220a254d31f1e32077414b82272352426420f917b0342514442488851146220c429875528b617dc6558bff18aa0594291867b2bc2103c1f48705037a50141b484a90b8a561c20051a9834232948e294510be61d545fc899f1336313c343867b0e5254f48d491a7183659bc611531f9e320a5cb9285a7034219e4b8492a1980232b498f80750a4215f495057098bba4aec3ea9708ae4b0a5cb928f18a2f730046568cb70cf6179c0ba917aae4b329496ed5af257547160b285f6a13306840ee931125761fb465b91f124313c661138793052e2d4c96e8a7d123e246c78c822721322d442eb9473165e2d2c1e891c5167a103cbae52c583664b128e2c529111d42661138755052e169c0d08b4b0a525dcc43f888321c6216c8e28c1b0d9e42642998b4f08ce041c2745099969619e42fa8f250cc21a0484c845713f215b28e2d1c516795926879856ca5bb089c3c98227052e2d3453e8f1916a6148cb92964925ba2d42baed2d5257206cc21592c586a6103c96295b321fa1decb018306a5bb0a5c96e8b2f044e103c5a585d90b4e4fd49cc81650e0a5bdab24c5232c92220c8f885a70be64adc0b2934b16955c965a685d9111e2cf2b42c3372dd156be2138c78a8e7175c0bc87172cb14c3e2ec86af28a944ee2948523193d3c6614b8f192276429e1ec96969e33089c3c9829716a629f489d8b0d044e1d5478c90a716a2175cb428b4aa14f44ec1bd87670a9e1ca45a5930f2eb93c662ec85232c922214451833d111e1be459e86cf18350fa61a283e892c35ad404b489385923b2a2efc043033108b631d822c852f224c33c829703ba168c2128960852f0a5c44982271e325e1c3c986790bbe2ce4afa85ab16de10941a097248bbf1e4c90983d72be645e40c28b6f02ca19e449889350b4657d42c395af06825ba45b596bd190a042c5b290a70bbe51cc367886d11465b0a642cc852d7956be49889350a1214545b595af2d7949e63519278af0f5e1c44943e3808a0f8abc5c24f00c1496ea38882c9e330a5c449822724b619e4215842506823bec78c82931dc15e2684a960306055e1e294923f2a995e0e29485a32f05496e1a0925aaf0717cc9a5577f85a63ba2bbdc83123a65532b94c40f2571496e2d197290342496cb108793168d5ca6b948a7a915722ac21b525b8342496abb9c5290c0d0a5ebb988932ef60a5c113977f0f265e0abc2c67912c15e0e0ee85a317ee19e42118960a50b19e4942578182ca4742bbfd2472ef55df62b3937523c15dee4498297044e5df4bbf86871af214a4aa6888b106631dcbbd8568aefb0a5c44982272efa5dfe3c98b16aefb168c6bc8b0b0a520784211954d281f21fc44190e310a64b640ff496192c210d2972d40f106125868b3896110590a5e449867f0b464b9414b577b88223c3abbcc5f501c21b04526573980860902ac4c4670a2a303a14bc8930cfe0a5c3439588852f089c3c98755112619fc14b8b47069a14a4b9c954d0d9e222c3c8977790665d0ab9cc5292e725532972c1dd25c95dd61ec9226aee7224c34386792b115dc69df966ba12e1e22ac4c42b2b1154f629c8cbd1e4950e62948f24a61f168c294954d1106214c97f87450afa1cdc23e8483004e2292449c2270f26224a604c4110f112fc62b9930e95bf06745f84893844e59ac56f889316ba06bc9458c612e9a332c2a385ab2a8a57d42c8976f18121a1ca9e807f00be3c3ca9584110481224e56f8893011601fc042966b044e4a2ca1c976f835e10acbb68c2b0eb6151c2f985ab2b7a164488c866708e613dc2e94893acd62b7c113842b2516224ca1c83d52ee150e69238b5b28725dbabb8c4251df55dbe5ad8b31161e1c5cb8e4893835e10acbb6928b0b3e16ac99995452eca56f4afa81d10d0e224abb6c221043a0f3a449c42b1856151c2c8910302ca224c0a6814b0a120cc49468606912710ac61585470b22199c88185f30eb602d4b0280e1003e090402f83cf06e6425c89287890e4a18ac1ab869702a609740ed850911262c3a892c5f30a8e1d6c3bf83f3224a4752bb2c42b1856151c0d785ab0b22440c0e881652bea56f4aa285f30eb65d940a68153016a5814075841105ea0b743c484070802076cbb6871f0e4a08846118cbcaedb1a1c2cf88931af23c92bb2c5ab0a8e10ac4bf8538ae9319ec37c5739ae722212b35d66b15be5d240f084232eca2d74630974d086a459c665882d0ae616042d588532bea54f43a25765884607842cf8c6516625c9cba291670e2e20b42c08b5b10a616ac3a295f51af159ae56f822724265d240f084232eca2d74b358ccb0bc6459c21a8581105620b48b6885323a21d140b295f32a795d9621181e12426167c6328b5b2eb3175c52057499912491c59f5741aa661be2b9cc8a329ad5c363c9822695bf089c3c98adeadcf1ca4b7f56838e0a5bfab23c1dd02e6025aaf3c71f12b5) (ReplayFast.packedGroup 6 0x2042fe87350f5e26d46db82272cb62d440ee859f0bb2147c30088851146220c429887f21c61d5433c87450b0207fc0fe841f09161e4278cc67f0e8936de2cf8c5118aa147c2ec93f5089218040b2888327fa214c97f92f717d5309e2ee92f8936b089c14b80810bfa1ebc2f985ab035e151c2cf859108ca19e44da8b4d0bba180c441852912c126d62cf851f0bb2180444189618b5648023d7c297194a0a5c0408961193e176439a808b00fe021411389b52ede1eba4b0c29712c2327a3ecc59f0bae1c5c3ec4c1b8bba50524b0c73501020a5c4b095f527fa313c2d5816522764e2465149618e6a176414b896113693026ba48bfe936b167c6278bf9194644ec38b860122d25c724b0c081044e5d942ec82970f5f167c5fc8b4b0cf644ec0ee86012b5e503a39ac7af0102089c14b8961195a484c65b844907a61cd4af981cf1802021433f845d2d4d1cd66569213196e168c0b2873492c325843d7808107a617742d18603110245b433c89b52d2d25863d78081044e0a5c1e9921312c2073c03185a3227619e45a694f711064bfc242844916a125860b28b4d27ea2d423d7c297194a327c11380810f5e484c651908d110245b44da8bf90cf625824dad5f312f705942a249618a46328c846888511462fe41f481bd08262f7a3d7c2971695122e36789608103089c3c98f1909160a5c0408ab503ba089c56a859f0bba180caec888111062b4c8b681f30f5e2b32040c2270f263c6414b848b01022b4c2f18599044e2b543018885114625ec55f8acd0cf214a43aa88ef11e6306c4da86cf25622a8a4bdcf19052e122c0408ad30b32178c56a860311064bfc429888122da2b3433c852912f615fc2c0847d0e7a154c2a2497b8b32178c56a860310fe438c0ee91c28103122c0408f19052e089c8ba849f0e522b3433c87550b4623b447885f515aa17743018885114614a44bd841f084e2afc8d386a30fa21bca4bdc5a30bba180c44192ff10a622048b6887f21c6153c0ee81ff040255242c081a7034a120c23e873d088e009c31e856d08aa059441b956b01321e5a245c2270f26122a254c1750ab1122e0d08f19052e122c2548c090d6a516c62b46b583424b7a254c48b0952089c78c8081052e1ad445281bd2e52309c65b85e302ea25ea613c75503ba177442492bb1102221420f916d11461e4436786790a521bcc37c82d103e91ad62d781dd0d0e19e468b86b5180232dc03a81751ae2398c8a295288d6b177442487d511022ffc8b692768917122c11382971e32020425487550b4e06842fa81dd0d6a306caf386cf184e26ec4dc8c5702e619e404b94710fda22840fe8317020e1be437a8cb30a121a8c24895571845309e3aa8c1b0d9e06840ee8849257621fc44290e3114619e429481fd12c30c5c37c46b589160a5c78c85a703ba1ad462b817312c11ad624582971e32068495d94512db1122e11382971e320204254848b114a5ca435a47d18d9e1e4235ac297044e020478c84a909161ad4b5a87d0914b1b0407084132e551f460ee93110fda4bfc429837b0cf20f44394854f0b4e127c3b38f07238a025c908878f02ca05c42be87371e0a478c45286d70b0e11f4659850926e11ad639487550bea07742ee884925762204442841f22da228c3c886cf0cf214a437c86f30d461e2420981f505a206f2245d7750bea1ca424585a703420774b848c0100ea071c3e890e32d6a4c42254cf19052e12a435a4c09996e514462a497bad6a22d23d5c42725751ad6a5b8ca489533c640408297044e06842fa8ca52576514462787292b5e122e20791a70d821ad44bd4081ae1a3c6414b808115aa167c56785e70c0622144518881216223bc479822709522b4c94b8ab50f56122c4dac40f08564b5495c83d12589122e3aa8aa30a4619ec24547ab81020a5c78c8ad50b3e2b3c2f38603110242c42548ad3252e2ad411387ab15460f4456690bb273205943828679261e06f43ebc4132d3d1eae14b859f1e32179c3018abf11064bfc0ee8acd0a3e19fc22484ab88fa109caa444a99e320a5c0408ad50b3e2b3c2f38603110a228c43f885b044e12a4566851f0be61d5460d86cf0cf212ac98786f30e4a06f43518c0889571d5447788f31836579c61196bf15a112a62cf85e70c06220c429887f21c6077455f8acd084e07fc2c0921089174ba460d4087a11203aa040c4a90b4e068478c81dd052e122c0408087195a32dc0ba84492176226c4338871016a032c87187ab037a07f40e083531b6d021e0d0829728a2021c62a91a918a1021e14b85a7044e309c0ee81a1109221fc87181fd01de220c8f8888122da4aec20f81c700c60f4425540818b4e068414b89b5195a020462b8173256e1f5c3d5917b219222f403186790a424bca040c297136a089c950840f195a26ec2d381a103ba4b7495b809722f6107c04080872c854b761138729081e0594b7b52a1844e0a5c4da8cad2542169c0ee8960a5431ca42f985a703ba05942b684472d6a4c443f6885325fe19e429092f4a38b0f4477d49b5936a089a84cc529090926d64248883034217dc3d7c1652f05122e2548f19052e426465282550b4e068478c81dd052e048c424887f21c6122c0fe44ab881e12acab580b502960d4c95c44ab82ca05d44db89b32b664c5a245c849110647c444088410bba516c2fb81c71956))))) (q (q (q (ReplayFast.packedGroup 6 0x140a890c6c10f11444e2eb964e907b06840e147cd8f9a20f284cc5d70aa9318e2488c630a0d3bce3a786ad0edd398e42d90e30b7616dc9de4db388b2159a68bc10714d927e62cf86792ee614a444189f9269526d607b89b4990b1c1c3869360983701c45f049b5a40615fc27449b181ea4e524cec70f0e7921a621391fc839b07840e6448b8e2e5cf21c4c62b21724832196c48901ee4ef2113c2a5065908163f790e310c221fca7c41cd81ea5092036c227052e0204102955f09160734036806301160e2462b8c010cfe21a40e5808b2d2d21a6aaf8c010cfe2d4c4348cb712c31c5c4b04869aabe300433f89b9137617d42d591e30ace1c1438f8725088e21a42328467196614cca1f438993622674040806d0116018c0e6848b0b46089c10282970d0e19e429489b51de6177485985ff287221fc44188850a66216c97f88a3071126d662a908d2872220c29992ff25a2314a4d8c06d028a020404589b4933b0204036899d0396122c040806d0116489a4cec22701020814245806d0b56018c2d185f523c6159c38284470cf21cfc45c90c9213121a62d1873f21961202036c29701020814aaf81cd00da315c4348cb70e2e122c33c8b5312c34a5c85888b30e7d21a604085ab2bea02042d581cd254e063414b806d040a557c600848b0d0e26e44dd93330cf2315c4348961196614cc248814d296a44824b0c297040a0204aaf806d091619e460084670a2a45ea434c0e1037a0904112834506ae3d52036c06d039a122c2d18227040a17d404082972bea4ff42c385ab02ca25844ce80b50cf214a4434853309224dc479284d90cc25b5a434c5290cf217742d18603110a228c44192ff10fe216c4ce80b50bea0e24859886918a6111c233937e92c32cbc5a88529271101b614b848b0cf21a1c0e685a3044e08142fa8081093e06bc4da85090a6632140ee85dd0c0235c468b887f11062214871885b10a64bfc45189611b6601a403691a91c5e26c40b2899d016a0e248598c1a9363168c731873f0e8a15f423e843d0aa6444c4d88c55196220dc0b59344a35303bc96c81fc92c3168c2d591e512c1321610289b50a661424245829719093bce3d78b509b672ffc3d78bea9837306c6294c858cf22c3460d8b4e936b122c33c868728711ebe38b943322d24d02126cdb31ef209647cf41cd844e02041029213091617d4aaf82970f5e022c12689b9180219fc34389b5039a14242998cb31837119c8bd49b58116557c60089b91376038406c8145028604dc0de9237136a0d140c293770b0e401c2e785150a0232ca126c0810f5e022c03183d3035e089c909848b0b4608142fa829718361774301888325fe1a1cb008c85039a142429981490cf24b44773833d17f90736042824d088a173c24a89b5246e07349bb4c858bba180c440916d03ba02d40fa4c1b81021ebc045808500c6089c10292130916168c2fa829716a22c342eb867f0a5217fc44192ff25a2120c5a784650a663bca3d7c081044e122c102955f052e1ebc33c8c1b0a1214cc65991a9114a32128d4c48b08ce0204102955f052e19e4600917b867a510a60dd55f07a6073c0c592130bea306c0aa824d06621244b838cb29837557c1e981cf030a55cc2c280e101b206f42fa81fb0eaa4a2c0f685d3092232cc28a96848f5f1ebc04083d3039e059424585a3183545e633c95d48713168c2fa8cb10cf20e224cec5dd282655aa3d7c08107a6073c0c5818502ca06bcab98587044e0814909848b0b4617d4aaf829716a62d442eb86790a5217fc43f8881110a216c85888a30aae111c4ce87af0a662d3c233937f0a662d3caaf8b530a520384642d6850379267648f9601114a32140de9685169d1ebe5a985290d0e40f2245c2970916328c04082052abe32944ce87ae93ab1464650499d852e122c6518081040a557c65282270bea0f4c5a589d502ca05b40be95f3039e2fe434380850cf6267446c858722f126764ce8999093e048c299813f029205146508e2f1dce374c04c8103068a1e6a8bccf250a323284779c491049a04dc28049d593aa32926dbc3d722f126d6ab988d9010a01fc0c2801f092a036412647af989e42cc5a5448b810216acafa81af044e484c2a382050bea557c14b87550b22122c2848533194a313c5fc86870b3e19ec5a581dd0bba1804780888111062214a07916d10a6228c20f940b0f221c1494886cf0cce475477986f9220e572c1df833104b9122e2a380810b5606bc2c882272a8a57d4102955f052e32945fc86870b3e19ec5a581dd0bba180c792940f0a323284237976f2b5d081614b8227091626d4113879304091cd6ab988d900c60594a3c42058f5e081424582970e6a315cb1c8cb6840b089c14b848b040a26d63c98cac87d311b42c84205844e17cc04081af0b561ebc2d195452bea0a5c24592130a8e1d543c995bd137230045a985910cf2077423286870a425d4442f88a12d820fa465981bd08de11b4bb7820511724324241847d00c6111c99991d5003e1c7c3928499212a18ac61182b30d4108162908c010b565d4445083e9037a1fb44dc85a30a8e31c478c87050b0247548f0910708be061c327801f2c0612642e980af06020cc4b6196b504a6081419383231f051ebe11387930f5d122e4da85fd0f5e1cd404082971b6e122c6558b4d216742cc846448b852e) (q (ReplayFast.packedGroup 6 0x289e9958a26af3b03146ea52838bea1b0494154f1898a53c2214c1ab08515a5e32a9696af37088410e83c6a9f318cca7c579983ce1d84bcbc42d080d0936bcb8f3d04c20932bcbc22304ce0932850c1dd01ee4282bcac4212be147ce8f98602a59719ec9655793a35a2122837c1250381288e33c8a22a0db41b483786df20d15e4624a811aa9f7584ca7d578d8442087c20556bf972e11245ce56678a960de29f4c0f927d1568ead181bd068a0d2c51754fba9f62e82056c0ad0235584e388871717ad558e6e381251ad1033e23c80cea9f71c3c5ce5135835a44d27a1c2cb1e85522e3079612a83f1c3c3888b9ca65b106c76f508f8b5a57d2835d06b211e417436f905ea0d7418483386eb20d53dce7b9948b283e3e9a7b9cf4f1ee60b147a351898e1e4d548c48f1ca5cb0794104501781d217d48444e81a5863a027afcf5f06fe405a961d32d20594afe1449204a4db007c88c9666a3af178c961512f8a3a15ba843c4fd02390096012957b225e421a811c285204545be1759500984f0fc41bc4ab98c760b4cab14a718bda2ae2537c59f184d29762139325265628c2528c823144d21a60f08868948b05cc8b788489463077cb26402f805e2972513c74f2c9928563a7909c93fb222c472c83323ad00be4728a51005e467c2128a2691cb1084017d1ad11ca00bca7d8a6e91cb00bc53785dd1429238e9728436805f1e4c0178067144d1bf695f862a8ce713ec3c8402f84d600ba214c5ad2d7e1e62135c5ad036e10bc91892350f32456c2e5860b0b2213cc6c6402f942a06dc47188e5085229440ef842f0f2629c43a785e9084210d49368829105620b4522882322da465c40183e707ca493c9aa876f054a0aac1b086fd02ae1c341e783c906ce092c1e8881b102a28c444887f5067219cc017826a885310a43c98a70885310a499a89fd142a06dc3b083412f1a29141b4978fa5aa5dd2bc6c43b105a214c2d387111a224b8ab5fd6bf04154c462d09311086934ae3c78d2aaf0f4614bbe56938bd64614b4954f781b6038c00f54038a1a53dca01887eaeeb1e44ab383ceacdf51743b0840721fa446241fc43d107d126eb37856d099e4fb2059c49b0d42174405955a78a92152c2e385c92b4d5d9632484608d8f0afc3634eb186fa0e0475843dd9e120f74765575d878644e2ba4c2bf06ad43d60a3835ca0470bac1cf8242855b1a341564f5d8c9643d2017c383005d39fe0068005012139ae73f8e6b1eee0e047ae4e7fa04639fc1bf8e90a0470e0c1be9022ae5700c43e657258dfa0d9ab8cc1b70f22174410852218b4a4882b48c6ab068251d2ae2c1ab03ae5714891c13f03c60822196c85b21c6077419648018a6a20023d1d691039d1c7616491228307055c2a986fd03061e8c38e47cd83061f3422a5715892e141ab87c00f002a046ab86c15d03d9453674a914cae13175c2ec85dd16c52dfe5c286ab16fd1d6617f8789214a1d6415e48758e2221d2a74c59f29d156b60ee95acadbf555ca8ad515026145ce8b996feab5f56bc75051698b3e19e42ff91690e795b668e99432ad7f075c0e9804f006e5542b5ac0392d4f192c12356a38a9a151c0cc56458b560634b224eeb8f1e3baab4fc0df02a95a5e1d896a2ad1f012c011812500f55a1605582bcad070624b7f553fa52e05fc43887e703dd377ea9f8ddead0310b40f387612e2959d62b9857f090559860f3876123ce4ecc20351d98b564762b28c8cf0ed9593e34e82baac8717a48b69197249e58848de56318fba230c92793552c430594b4154cf8b5617c4a6791e2abcb13fc281846f022d57561d39664ab673d347b2825f1e7539a673483811ed154fead9953f059a384aad9c2d3059e37d26efcf731bbe54faad7cedd04ca3c02ac3c66b18491f2e34e82b683031f2c0c055578bb2149430254038bf21764a01554382ba064a9cac52d272915d6210954289c315d427087a490030444af285c10b8a14042c782088f3306ac10740b9887a1ffc40088390f321ec422880b900f554f6003800507e20b8415d862106f11ed631c84a70f6954a6011862f094e53e623c8450a9cb048c906852d194922fe0ef88bea4ff49fc0f195c4a96f0d449469460a1531c3c854547b8bba180aa29c1b90791510e0ba88b48adf216c87189b4840b1fbc10288610ade13a29ded31f10fe4ef2a1fc011002e045aa1ec50f2c6150e62ca947a82c707a40b150998b2a4262349c4bb0d2542ee2cb90ba8363078c0d8469f8d3e5a3a9a5c5a326953d6e2a38f5aa84b006ca72539d8b2e4e729e3c5a7278d1ed601687b4a80f168ca03535d8a1e4d72a0ad71909a9504e24986a0a77b03dc28d93bd0c0e16d42d8856f04024f34b3a540f84fa0d72969d2d30905502e295954ca77b146c302931f10fd4dfea29882aa6ef19f4aea4ddf85a2377a97bc10725ed4da62368500a69b1244b305345820e2ff24eac52913a94c7e42d90e301ee080c100857f26d14c5e0d08202a227167c8894c0994ba2ffc1a78c08a62346ac303530f88924d3297cc59f256d4bde2128202a5e716241e752e987a20a8a96fc7250f114b7624a80b2a5b31aec61152c58a9250f2950c1a12c41489e2978606a41b14a42978a56a40719e437951fd89b6135c248853e82c70dc40b148d1ae1e23428f2c2212ca1470e530921314b946a6299917b8922) (ReplayFast.packedGroup 6 0x424c99641b5837a0a5c6178fc714720d4426f81b5183a0d6c2108dc4836b17b40f391f90ec210b42c681b50ba65e441064fc79f8e1e4c61a4fc7852e30bc8ba8c33155e51245904297837a1e4c61a86ab22be0a5c5c488011862143c36b83411f8e1bdc44f91972bc64cd460e4297a2be0a5c0de515f8f2630d4355849f0d9206f451c83512de1394e0748e529f8f143c07794749ca7030c1a8835b1b8d0cb60ee832d24b10c5e212886286170c2c18683171f8d0c2e729830b1c7d44ce28b93e6a23b1a3cb808aaca21b53b4a4050ab8b4a01c49f34f918bc649da77fd10d2b0d3a9e0ee80f51d4d3bf60ee854522be07fa775c54d29453b6606f97649d9f42ac92141d983b2102a763c3ad2a2107068e681c09d6b00dc9e84eab804e53e2753c34301862b7272ccaa123c1387e7c882651f0d374e2618c129ba3006400e81ed2589359e0ee91fe9abf05e488948638bc6510a04bc1dd012d20562178b908f9b081c05486b1abca04721aac04122650c4e18986b12fb10c4e35883551dfa1ac418982c51dba0afc16588151dfe1f346e54815857e43b414486eb1e011f360a387cc8d630d5418982cb058a5f5415f86b11d463c2c76f828521d91ac635888151ba2218c8764815873e21cc88586571d4d1ac674e86b11b851f3626280e88d630d6c09c8e1f063a3a6413c835686ab0c4c16582c52faa0afc40a83550d621f341cf8d5f1b8e5f9c7734d5f873e0a1495f910b1ba51f3674e97dd1d551ac635897d8813f085c04f804b0f2d1ac61aa86b11e01060e2a9863903051ac618982cb058a372c15f959b05123b720c1c15703061ac43e64355902a0c4c16582c52faa0afc6af847908ea39641aa839f1ace442c12080391aad359e142828b1ad10d5674e8dc31ac6359c1aa4e7f8b56475272cd7d5062639646af847508f20b2c6e182bf058a3a746b3835a9cb3357c23c831305960b1415f8d6b1dba372c14380391cfd359e0a181471add357e40a831305960b14bea8d5f1ace3a746e397c32215359e6af97489acb3af418e8e2c9abf0c4c16597d5057e359c01080271cb235946af8dc31ac6050ca06831d1c3d357e72c8d6505960b14143831d1abd396616582c51d3a35a413a8e59063a3ad26b3c313058a5f546b3865d1db2359c32e8ec69acf0c4c16297d51ace3b646b38ec79d8e5f54767831305960afc6e18e1f02720d6a767c313058a5f5418e8639057e1abc22888270f663b3c76cce9d1d6a09cc76e4ecf84aa3594025807b02460d6a763c28504e23ae26b2cec71aca09c46b14ec784f60a1c74c4e59857e3a746e38e2500725fa26b3c25506260b2c16297d5057e0c7418f831b1ace357c6e282871b86050c1ad4dc59dd63b826afc2bf1ac635a46ab8d5f007e451a6b3c6af29f220dc62fd1092af5205618982c52faa3a8c76f8815050a3be240ac6a32faa3a8cbe4803f06260b1476f82bf0482566cacc837b1e1e3c5462f8e5f1df20e3477881570c720afc6b38c5b106e2054b924d6788f256946b64c5f857e00fc12083a51df1316e018911c86275f5474d95012f965404bea8e9b0d460afc1898ed3257e566cbf14313afaa3a6c15f8313008609041d28ec886270c4c6b397d51d360afc8768ecf08f21a8c72c97bd2f9237142539529106e4424bf297e12a223b642a98ec918b60e0476383bf1d660856026865d04c2085262dcc5f18b617c4a7757bd807e0904bf08ecaaa035f5474d86a3057e5efcbde803f1d965f94bea8e9b1d8a540476457e78c9621caa80c28d0dda3b4a189d7d51d361a8c15f80392a025efc76297bd1d965f9c13a8eb30626388cbf4c13728195f9e15f80392fcb5f841205501afaa3a6c15f80390d4654041438e7f2fc75f24bf0c39f1d9139fe0a18e7e86ab0a441aa57df801a039273fce7f01c95f5611197d9059e0b2476282bf2faa5f761498356afab1a8cbea82cf05923b141698dc5057e1bac76897db828e0d6a8a3c0a1228d5f6675082c91d915f5e41387b300f95f26be48dccafab3b4c1648f2a9127224c78857d38522072c1ec57d18076304abe7c3f30c495f3676582c71d455f2e1428ec8af933c441658ecaaf8f0b0c76557c5857e1b22be1c39f1db95f0615f80e8af7f5efc16882cb1d895efe76a82c31dd15ef66e38dd5058a371296bd2d70fbd1d0e0d085a70cf214b4038874324415eee038852d0cf210e4bdcc82d25fe47c4b3ad67524415ede419921c92bb06ac6db83d703ae074c29d8083030a2572bdac4211fb15ece5f4924eaa1317740ef80c12a121812614cc29045d512e035944aa9df011ca7757b1a462174497657afa70e1642101c52d026603d43de87c121c64bfcb3a8202af5b119c28b84e8aef75dec21c535fa6be10da3abc757277d155e0ba85568ce710b43b0867304195eae07e81f2a327464c3b744b18fc61f9c42b88cf0ede1dac2db84b0a91b43542dd948cacd317a40b996688953178c254537d90d616ec9be529988764a640df52f182e64bc40f757a9816e1e5c41b845481cf003407357a78bda14c426a41f18bc605d40f853dba7b605940df528d8be6174a91bd28d10f53b962898ee4a24706ac8d89123246d5e96a8a8604af471d9c3ca484f8e9e150c387884f119a1f6a196c32d0fb95e863c98066af3f0f9c79a83e0a83b1094a0e56418d321272995d1f12c81))) (q (ReplayFast.packedGroup 6 0x24ee33d8f2e91bb097474b47db8c4618544be45f7a51647344b99297136d146e8bb851a868b19ec1a286f88a3724ec03687db130e24ec2fb88dd24aa265428d8d8aa4ab5e844c3521797160ea47a04f698a2a13a249dcf6912753a5e6ef85688ad71104005801d03263a5c2b5507382e659626c0c175271d276e387876a92771f6c8bb893a92fb36044be89da9cd307741004e2386263ba2710c50d0bb215c42be860127e2485a4e0c59d1381362e21293bc93d319f496849db8882111429b85ed09a927260d081dd2875271e2ee9276938b154c797497d81c21b124a0ce211c460c7c719492d851a5a9247cd7b326a923d6925802e8fb725048e685f71cd21f6c496894111ea5484a8c963e91eb17dc2cf85190c0e17dc28c888122da23d40b2897d11f223a24bec5f313f2248c47cc5dd23a123d644185f3088215b4382872911ea4d2c44191f110a617cc9e388f9124523d6bc188f491f305cc47c49418fb625f473485f70dae546c29c96b1128219e4a75907c938353cc9f893f69283546c29c89c7138a2704a19887f10b617dc311861d0dba1084b609073085e25024bec92d0bea0f6c3aa8f691ba125d692a887a925b1f6c3ca48f992fa27e44ba47db9cd217dc220800b003a276c3ed8b8b1e82064c1d483af1df11f6e3c996b10c4e185439687db125a362c47c89030e1e3cba496c92d0cf22724a2489c4925b24b44f4928926b21f82496d449247627123edd539127224b438788c50fb54a66220800b003a2e2c7a0928f8e52064a14bc74f0bf2122414b52878cf248ee28a963ea4131084b2651cd8a92110c2d592a89f8f16ac2f985669ed3188c30e86dd2f613cb638789b69e4f041ca134e7d82ea4622734c9af0bee188c30e96b10dba319636b8f2c93bf078479349dd885e5c624edc549088648ea4e5c76d232e4c524d7c679133d26262178977836e083a4acc85b2f59250e2ca939892533da473e837f1cd123de9ff8b1e8bef24a42fb8c6512b223dc2fb8fc712862624220924f28921f844ed885323e23d0438293c6928748244ac88f70b4e17dc4a189df12523f1ca1a496583ba473c95b49438f2617de311861d0bee250c3aa91cc9287256447b89dd0b42277c4bc8881232e45b42fb89292cd251244bb89db128626243b089c303ce17c44e5948d291225924a1c95911ee27742d089af13be49544bc45f793ba26bc4a1806712b223dc0d0892912b223dc220945b28a217dc4ed897702ca17cc9bc4959888615244ac89dd247716b49544c658f26277a4acc9af12521524221859f12b2262495485ab13b642a44ef923b18ca250a91dc7550c4618748e6c6dd25d925664ac91cd2413467c4a151cd93be26bc945963512ed2566494875b12b2270c4a191cd251625da8e6c4412e9a46444ed8165238f16ac2b349c383ce4b124acc92910f6222c4198881216245b42e285f50be6272c4ed929712ee270c0b2895922ba250a4acc40f135e077486a896506d20f4c8dd83b3083e08cc93d8958938724a443d8881216217cc4ed85f5139642ec4e151778c46187436e9732a2cf17ac9f54c318b5630c28afc1df0bba48ea7b4ce7d1d160df47b450ab851e5ad2449c8931d45424e0db960a9f8f11040b281751716276a78cc5c90b213b3e2ce92869c33030c70c4ddd9bba37ac1648e069d8f0bac7634ea78be64752729c1a12155371606595b898b7010c1d582408c6318c423c8c5a9aaf119c2248d7e9a2b1774a8185810bed30fe170839307e2583261ec28b2ba930e62979508933b165c33c899c824f049c6ab489b83be169422480c302ea226a61bc18f16e930d63b0840a986717d492b4c218a4e3a9a60ed32b038d0d7e3c9835e972305cc94c408da28a4614046496980e219e42969211117222ec86491512ce92056ba8885e8eaf1c843ab435f92d206f41af8b91102a2abc610841b165710847844ab386b63f9a557d33503ce5ccc3b08aae86bf0d7c55981bd2eae2caa51dc5cf09a525ae1ec956707990d7e4b5835f187e307451d81bd249242321b9c373079125ae61e896b186925ee767955692d7307451d835f187e502c619856907aa25ec5c881ab0b5630dc044808303a62e440d5896b12d2061c00f881522b530de1ea81ab0b56075a619c35f187e307451d888325fe214c295859d00e630ba618c18f0ad525ee4bd8b2a985f19fc9048f1892f725ec5ed8c1d14760d7c61f83d5037a589c91b497b86be30fc440916d12f50d7e60e8a3b037a0d7c61b8e5316550d7e1af8b91147606f42f685ad036a182c28485310cf20d44b748c3886bf28ec0de85ed0b5a06ac0da860b0cf20d448ae841b265a3c3cac6835f0526075a60ecb2b183a06f23d4c0f5272d142e233850b06821b5cb6187a9242d307660e915d00da2e4260ec41b12d625a460e8c3f0b5a557c0da806d186e2e4429086791e1a3c3c8e395c4983b01b45c8915d18424a3c2b48c1d1a2a30f260ed2552119305641987de971307748b34aafa1d24ecc8bb840a9473030c9c64297a922578a0dac1bd164206d43c98c3500ce2e248ae8c1d155e233c4198297185e557c90e8a38955f17a49aa8be52bc61c143878c15185e30cc2f691d8836b2abc0da8b89034206f47e39629147106d66e28c310dae06d26e2c1bd1f8e28e41a88297185e17b42988a430c161e3c3c9858906b6) (q (ReplayFast.packedGroup 6 0x2cf45978f4704ea1e34388886914fa06bc8b183cf07aa092c586867b10ea5c745a688b92abe2014506834f04de01cc5a542758f1a157c5978b790e221d8459e886914fa1d5420c875d0b865a64adc8c4d0e622d449ea88c910a63d1c0d785ad2e3a2c341ea9731258609d41e64f47a9262d4a434c55f165e21a42af875d0eaa1d842e18b53167a169c7a395c502ca566c57c81e12d753d1e0dd8197189a31160bc8b5090d32de43b08c45165a566c4348af4988b2de4388876129264344441885326822cfa5bcc75516f2157c5aa4b79a0a22de40d585d12b492de68288755188a157c5bc8cbb0b5a1d843ae85c90b861e340d78f472d3252968b195ab079d31163aa8c450abe2eeaa22c6490c8e4752622c7550abe2de4828875d0b86576465c8c452b714146acd8b7920a205cc2af87550ec2320cb728bbaa0a31d542af8ad69e8f56e465c817f189b1cc420c96111d212e4e2ee944496f31d542af8c5890ef540c43b487d884e308243bc5dd10f9157e3c6855f0eaa21dc3b08c4d084210647844a69ac5a1dba43bd59b10ed23e63878b3690ef157c43b88f914d22bd40f084351052438c036941d141129a647c85e910ee157c3a48b7922da20948cb8a1514d21db45c981bb23a2518c0e2c15700520714b924b938bd2465c5349451151e2e74bc99643173d2de643b95e891f31d842af88f890ef1d842af887691f351445c94877884a10845c9455f8eaa1d8420c95b30abe10d441591970e221dac41688530f161e34388873f0dbe4142112c225054a3d1a2afd5b30ba248c447c876128a21c4457b8b792bfe1d74adb969902ca529420f875508321d7c2e687490b863bc45f18f1507ba17943c5855f0ac61cbc57e97230c8e136c43b8f3091f31094ad985e90ec256dc0b285d124622de43a488f917c71c445f188cd1192454442993c691f32a4438888f8ab6f17449188b790eaa1d8420c8e5f2c1a05cc21295b6ac1b174491895b30ec251442108af6a94b17449188b792b661d543b08419032e5294398960cab7705e454354a5ab76529454d8423158d583638d8e9102fe05e4affca7b084629caaf3c7550f29574e2108b1cab8b16a464e55bb968a108c58055b78ec210845484b79884a107cadb85d1246256cc3b08af70e2217a42e89231035e1d743aa87610e92170c5f188cd119221bc4299297175656e4b4c971d07920f545bc55b78ba248c43aa876108321d742e184232b6e5a64adc87312c263c52adcc5ab193956de21185d1246206bc20f87550ec210642e485c3079256dc1e75517aa2e4082adbc3d52b6e3c5439885ab2eb956de382961328da16ac88391d4a6ff4dfc90e53098bd21d242e1916d232e07cc984876cab671e34acd87610eaa106478495ad884a10845d75415a82a1b22ad5c3d52eb956963c6820aab371744918558d904620a2ac3cb0503c2577c0368a18aaf702d428e8130aaaf0d841e7553d8a9a599aa8fc6ab2ba6578a0eac3d303a9387e67e8d550aa6353a66fd51f19bd34f63dd881885370a6c70f85689a7334f42a98d38a5fb19a497e4cdf99be0e7c6705539851a5a9aa94c5470a9a177aa91c141288d548634786dcaa3b16342c2814303ad4c7601e96a2814300d42a4854d01424c727f7c5850ba537d67f78df505963e9a7a5d5232b760b0c7dd4df1aa463f826f0cde1059a0b441618f4a9bc337646f082c11be1376616282cf1bb1348616682d11a41546e15f835aaa3343ccb4b91d4aa2308fc1da47cd89fe1f34a7c55098026006408b5503a3720732a80d5010a4e148c532550194c614bc66054f98b1613e42e9502d90a647c497d4f5f9ebe40b2a78c00f002a045a1fec7a70d650fee1fe83faa9d7057c0ca54ab85e60d6a9c5c1e72715345e07a8d16a9471c3cb9e457b86820d0c470445388f2114a270c57b09c14c3e2169660a58b1484987403380664b123dcc0230f71099617082649b0316546c045578b36155aa3ac5a92d251c7631d871c928717644a153e78a9a4f9a22ac64108a9445e1729116987f51d461f5491827653c2254c59b095151d61c9953ca8b71d8caf354518ece019a61ec0391879513e17695b6a8870be4a8e543b81625c4a98cd3190a3548062d19200a86b17d4bb84c1b8b46306aa17c43d289d4d2e294934aa61f1664987533f8ec24cfa4bfc42b12fd50362fc96b8a7ff143ca3a53eb83d659529f3c58d2bfd4f562f0942ea7a31674bb953bd8756010c0c94455806611529ccc6f92a6650ca47bc5dd11ed289e2138a26a71f1494b6f48578bce215c2dc85b72e16490a42bc5e7018612bc9ea88570b76232c3b7537983ba4eda455c1e10bb622aa996c1ab2a8a4ca2995c0352819256e3b1895aa62b00d4052814501c94b1632094ab045d3e2e02183a504813d4ebe786969e773d941308f3a9e7b0b3c1688dc29b6717c46d94265873e4b1212bc26504ae3d4c12f8f7884af096c12b900684cb3e7c7c582651e79387e70f93152b65387e70f8f3aa62b095c12d8fdea58b090c1208611000a0aea92ad5dd24a949de2c685d29e633cc493b86e30dce3caa93bcee90dbe3b9a92ac20d03ca0ad218ac37d1ddd0c3e18a8ec3061e3aca18ac31506123b5a8bbcbd50e1e2f6274bd1750bda56aa6c5c5dd2b591e6e29b95ec82070264081879a9183066400f81ad118125f611983d70531) (ReplayFast.packedGroup 6 0x1d1c4a3894b18ee2e34b99842b23fa46fc38287272bc2308c5c0933723930f448fb51ab8b422edc0d0939700da03d40174cd3997e334c66ac9fd1091334e62a94a7176d333e440947a997f2b4c655c9fd10f5323606c92e6981b13141834bc98b1a49925b1cb27005e5de45b44ae5a4ae1b724e9c1e1084e52bc99246778cee2f246068caa8cef19dc669919f191a32ac4ba8b6293a310840e249cfa44e46ac8e449cd8cf214a4a74467793a62f2433b89cf15c919de3c98cd519562d8c4e98bc9139a274433b802f0e0e467c6464707a43a20b48f888531056465c8b685e90e9e4dfc38391d128c61dbc0b88167016e1a9465f870d2c2e160439c944b22b132fe33a867126c2512c0d191588cef32fc6554135a43a20bc3e1882d23e20d440389793244206fc09a93ad0cee067c0d181712f51274e4e98caa997f30345e48801199e467c6469287197d30365b189d3248e334a4e9c9d315ca5d5c5b14a15adfa00ba4e9c9d30f2633524e9c9cf28a22f22214c42f0851273e2d681af13a6273c21797b1246248d46558429041e1b3c2e5860b07aa03bc27a85910a12303466784650cf60d3460741c583be28542f49355249e518c94881c4af2701c4bdc843aa1cb14b407a89b121ca4e6abc8d0651ee20b4c7084d8784b6361a6d0c3072f220bf2131c2631b415e46b91967eaeff50ec1fd57738d5619e482157718bd616a4a0d94452b6d27a62d2807513d15da62d494d12e4656dabb2c8c92c355d7636b95ee83a316b40d581d0985317b492b40ad80b6162c2e994f9015911566148454aea7521c17e85689f1f088410d8e6a988b09747b985688ebf1d7c6228a7c9b470b2c6d14e6d9cda3e3ab06d4b509225c4a8f9c5a123e53776b068fbb1bba0b1c7b35725adbe53f2b8cc5ab03965e1a70ec5ab010f151ca6180869bfb38741c08dfcae27000c00680eaae17161c33657018eb61022b74c2c31f855b967518ecb05823b7a27fc443088a13fc28d55a19606041c5b5546f8eb61f2a7e2c0a50575384ea3782449beb005cad04ded9bea37b47e282c31c253f167e28ded85a20b146f656df802a001c075528d8a8e4a32b0fc61b2c3d3d36004801b03313d167a28f4cad97003c0018198ad7703046e555bf86263c0a7a6d5bf1e993ebe2d58faead73407cb8655c18a4211242564f3d86263b526f4d59d1bd23cf475682cd1ba937a674e977f1b8d37866f08de8a21b0ad4aee8209815e08227d7c5f3268e44347534f4b8be615b27a1ce6f1f7a0e047d74df19e9637c26fcc16103d937a66fc8ddb9bb60b4c7a14ddb9bb60b246f44f45ab823d12896c00702c244b27a2cf45058a3d9aa2fd45f03e9407e002901ead6b00dc0c94d2785a2349a99dd33b05753a0e81b8e8307063d82888c64b22215ac632a8872ad2743ac07682b4ad1700e412055bfab7e3e92028c05121894ed630793b4accf14bc100c4270401358ea95825b04c2358aa8ac52f2a2a422a3dcc5ed17dd1ec63d887b8a3730f1c33491b8acc306dc1e69659af62559c10754538d9e5ec276bc18f039d3b0e76b8ec3063a38ca605c679181547f63ad91218bea44828dcd45304a5080607a81e1040246e4ab44f658d8217d48fe42639fbe098c7b254178be2505ab2ad5e32ea22322962c5270d5612ba7d6c5cf0b8a037c299811109aa00ec0a649a193424b127abc5e92ea537e66f08f571f5a0b1c6fc53c181861f9442c93c1248559362f4852701861aac2579242ac5b19e429686f8ac4f01b45ea561380da2c0aa75c19729d60ed2259c2b928520adc0f585d28807100c259560d9bba0b2c1698f44abff42248aa55e9856e4fac15c44fb89f60842aeccfe51e9a0dfc7e955cd8be65b2aadcc71711194e162f49384ab6f3d048ed96fea5af4b5c94455b390561f7aad5d68b038d4eb62d292ff23e24eb29c5c42d2715114631c802d08a1569627a853aab371b5c541558f8c1e563aa81c5f509b14f3e1898dd51daa0b1c75651938be2495a2dcc5f1265d12be2dc85bb232612ba9ddc1df2b914ce639591e09a7b034469e9724a613077c2f4976926a94b0e74096991ebd3bc62d494ca87bb0f74778523380064f3a3fbc17f0fed414e0ef9228a0a323149aa4ef38a6613fa528cef314a2230a7a3c1cb04b236b278ac25107992de60cd89c68ebf05fc0b98ad28e9300149dd455f835e0d3e77f83ce84eb1d543b0841904ea2de41a781df0bd2157c3ae875f0b92170c3c6874920a225cc4b78f152b7216ac98481652d3222040f98f470fce233c9aa95e30e0a3144ae181af2a053c563aa96110e623c52828c78d0bd21d743aa85d10b864ce43888be52bb623343f2924f02ca56e43988bb7084e414a3a4c27516f20d3c0ef85e90abe1d24919959b258641440f9559ba46609d45bc834f0abe1d743aa85c30bd22f94aed88cd0fca497c9278ad302ca5712919c78d04ea2de41a781df0bd2157c3ae875f0eaa1d842e485c3156a25cc4b7923318aa579c2d495c502ca5a640f987e7119e4d54af1870518a2532cae181b32a0718ac9eac66b079d4b0e0b9926315a941463f388cf17c93d1e8688c56989b57343ee434f96f209d42f4855f0eba1d543b087490b863104388876d119a1f94437929718fe0d3cacd8ba2869f31042f4920703ba0d3c55f48698a525d421a7d2452b7109d62af8b790ec2)))) (q (q (ReplayFast.packedGroup 6 0x467cb9986cf13162e044e4867b2912038437a85cf23952a9e55397572c6a2aea553c1dd155e5d5c5538341084a2fc49394aafa5aa0674a5d49c997022e3433d86ad0de9262e96a88b58b1247ea42bc171196e215c017842b136622d45db8bcf03ce2abca448d85032e1cc462a96110ebe3a4a45acad3116a00ba42bc06d248d1e96b6093cd139105c60b8898b158e31fc64d8c990d561e9442b802e8f4b1aac3d281b7085e20041078c9301de0d049ff498b82e2262c574802f03be5d52574c17113162ba44e9870719b52ba64e98aef24de2f5a4e9d5e3131f3054467498b83be32e465b95e311862334871885b0fca490c017898b176e06dc2178801041e4fa4658498ba64a2b4a0b8c67702e2262c4c78ac718fe32644e9802f15d204d46434ae98a5a321a4e9cc7f13a610bc400879b2f62324c6438a5181de1b3c1a089e58cf256224e9cc7f0f4b5f5493a8baa82e305c465c8aef19b649bc5eb842f179e1c1c017921d105a214c8f889d30f4a278460883d1084240c24f0c67b25661604b0b47a595de065c20c87a518e927662d3807126b5274e017852d19991c1e4008cd9250e33320b8c1710cee274c3838a5093af0f441ae47a582e63a32383c02f0bd21d3c0ef835113c217b44f2842f179e275c38385f90a3a4874210882b16e241346a68ff5016a1e94a55946493af0d442f4874f03be4874210882b16e2465c05a8d3c8e0f2ba44eb89d90e0d279654d894512921c1a4f0caed13c227943834a51805e32dc5db81b7085e2f3c1a18d85278a2942a4cc5c71a5e3504a5582f109b14f16569802f194601c433c918b06ba02546cd518b87a20f346b7828304f6401a6c2c52d19452f3e21781b724625ec410785cb220618242c84a5188321cc4b08906293a719dc4e987950bda14dc3ed8a51068210848fd8589179e10bc918976d265241347fa85cf01be106c17984d8979f10845e0867929b658fc5218bce94a319dc3ed85370bda17a43a781df0682108452891fb0b12462c217880124625ec4bb693290b9e037c26c84d50d1e00ec36e941502aa19841a982f31b0a413a8c5c5e9171a2f0421d80e10a2a20ac5e791971a7b526499749d3936626dc65b8bb70bda14dc40081b7246210bcbd88cb11946173c10793290d9e119c33c851501de037c60784d50662462a0b8c17128a22b4c45ad0e5194505c60b888b5084649bc9e28aba916b2b4c9038c5482e317a43a781df06f6109c528978f15a6274c99288b502ae1fac0b8916d104a465c0fa83e726aa0aa469e578f884e49bcbc787de892f125c35057e58afa4f92bf1c1ad03ad5026a0481f6afc3167ca7940e78006039abeec8c32fb31b5ca0657d583ba077c5d5538f81864e3abe7c6ab10af149c42b57cb8b9a173c202548da32e45b4a4657bd81de083aa74c1df21a95186af196eb11854fa6077943ca3ef17a438889ca998b1b947f64c098cf225d6233834327d11f3e3e788f512e9273e2cf89ce92eb2d44210834129d210e247ac7cf0cee30244ba85fd0f2a47dc47a842f28c206ac2ee820f02223314302888122da47440b293fd26c21fa2a30c3db11ea4d5e360875525da10bc0d585f501c246c4918820f2146173cbde51f7835617744d989b72e9647dc0de842f0eaa4bb461c859f0d9e00bca3093292462083c3008fad01de21fc6519357196147de3aa92ed0d9e21ec43f888510b6228cbe5802f0a5e0d0c8fb86f8af971d5497686cf085e06acbbc9461041e32c407784e908ce328abded50309b60504bde578f90525e3c41557c98f1e3c4abe1c70522d151862948ca2a5231774a30521b81820d1c5b849758f9e25d460481bb2522486c5eb887b08425e4a90dc7cf181225d490d9291976e32e421381bb0bba5e4c2ff8ca292eb1f3c4ba92912f86486e211921a92eb19dc3e78975176e21ec43f90e3039a509c01781072ef232c2948c87b1106214c43f90e30b3e2edc2139290af872e3443d888b10665e52bdfc5c30b9a1352bdec89706015ee61528f3c9bb7077c9db4c098cee1f3c2fe87952f52212443f90e3264a222c41987df176e10bc0db8b9318aa2214451888310a622048b685dd07b61d543c886cf1bb600bc61c852f0686456c10781bd1812428c07786c1082608ccbd296d3816a0c126edc6cf0eae06dc4db89b303be0f6c0fa80b52da606f4a8282a5066e376c1e883cd0cd2425c79e4ddb837a2ffc1ab867b1f4e3e9437a839f1bb55ece1f0832b06c2092c1e756d38bea1b0420988a50f125b4c5ff57a992ea2b4abc9c87f11025e3e411916d19a7465c0e247cf8f9e2d146698b51247a53a641891d3295f4f445ad4cd3a33e2c023e7c7cf19a5512e21790fd0356084485b85cb0112062c3db92a8a6df041c9b747cf8f9e32ac923d19f176d47f620891fc8f9f1f3c9238676a6c321ec445883318ed491e92385fd0f2a5ccc367887b110a228c9b0841128954d86b9986cf10f62214451888310a64d84a25c1bd066e4a146515361a3fa1c14b8e8bff25cf0f5477c5291963e16043a291f78cf2328a520c68f0601251e2128a408f9f251c5a2919f150a2d4458081a100da1f3a4a3c94719a732ac63f474798fe1d1c43d4cbf86a65cd23a3c87f21c61d1c5d54947928e5d2a4a5c3690ec25e3a4a3d19f197e19dc669884910fe220c44590e310a620cc8d5840f0eae) (q (ReplayFast.packedGroup 6 0x47d688c869698cf1b5c63351ef8de647d444f85b723dd333e2a28efd22da15cc667408d8a8e0232907d70f2135477e765831f1e25233ebdb88cea397108462146258c4a1a5a37ed0b90df946ae286917f294146a606192c52b9115c62c08571253544062a39723220145fe9f88604a20b45b442091970edd42be2878c948edf586438286ab215e1dba860c50f2d2142bebb5929d088e42ba35cc6b92a6d424e87f86c4a07b05940f7503187ae022c9e94e9387a256c2746d1230c15326664c83b49cb71c9ca884d8d88260d5a6c2c51f258d358e1f683f10791355e04597309a9b0b4c6e64d3d8b7e171c26d4cdb894a4e9266cd1390795335e0c58413047a0eea66ac5f523bd334eb5f8b98989352648c58591083e11946248436999b11942404ccba4360d7a64dc53109225594129846d0cd24dc264cd2ad07651dc629893708953178c3b8937d0951311e29b8c46992710844714c75979a2e1463a8bc4990f10441ad44298b5a56f40d79601085131d633e947898e754141c98de093c706bc1e99601085e2bbc10796590222146c4f14c49a7ca20b261dc6bf2ae130968868eca982b06dc2178aef071e0f3a5f1c42f17c5304628a936e97e317b45f4c531265d2f8e0db894b26692f5e2d790929783178c90c917f0aad2eae294977a973b04f49334b8d852609f45774b8187160f3a577c42f1cb52bb63c1879495d310bc5604ac78cc253848824ac1abce1e4255dc42d03ce102a104d0a32ada082255ccd631d752abe25c84c90ba52a9e00781a918492a6e17f96b30605274630d89d093bb06ac4ee83cc912b308c08e471d9572225438e49dd95364bb44ee85c90cd6226254dc42f035619a4ab382530422017c2e592a894d30d441a68a32947303bc19741038206398a50acbe90ed527a65658ac51582355c56149d18c421b724c6c11123511f3e08890c08f3319f437c47478a2a27a2383c6d72ba117561a085230df109ae1a086ab14d1089e2f4817317c507162d6842f24625ec43cc85cb22064aa209ac6d701f25eb2098c135038a04c43e78227005e09ac1a8843b1056465c8b68829104606ec3c98bd713a22eacb99928b0d9e53ec3a38bc0844f1f3caaf8677211e16b43c98a150e0e2324429898d10022e042ea83410cf6089a4c6d08f2abe19dc3c9898d142b467c9458b8117ae21d45ce498d8682557c33b87071186233c42d88330866107c2108bab19264fa43cc47078f2616b4ade955f0cee26345eb870719352636af1961b131a31245d583d324fd22d62f68bcf0c1517565c094fb2e39089e1e9957317821a1c2908fdf029240f20e2c131044e00bc9258131044e22d409a8bd5038a467c64c41c5805e0d440dd921d084220a4415882322da465c21781c519b61d5497686cf0baa0f541ae8ee08bab077c90e8351105e228c4148823102610840d783cd22c6092c1b0832f07ca16cc5b881290baa332a113c8b5026204d465581af17aa089c33b8ccb0a16335c08889e7885e083a113d19f193210841a081af086620a44098795085e5ec49ab820f0d9e30ec077822693c757d42c393fd07aa022c0d791b11b6e0614994965d003e0f144e4c10d00c122d609887cf80da5a54017457583be07d2098c5750f2615d409a8cb70f9e148c2cf94f311161f1c45a89c9005e0d0c061813101de278c99a8c7e93c7167ca79888122da077c92149458eaa10bc9768757128927260d587cf0b3e53cc43f885b0eaa10bc976820f0d9e03bc08894a1196122d62cf94f311161f1c2918bb7116a28e401748b580da2eda2bac795026a15d45db8cb922ba31fc45a826a931713d46c648b58e9e077c2f4955f100219dc658850f10af5f74af14575826a15d4b99928b0d9e5844036802f0686328c3a3c6790a5a4a4c39f457580da00bc65c81bb18fe109c0e687eb22da20946694135916a215c09a8cab15d904d609a8cab10ad04d642b89c9026a2bb4bd48ac6826b215c2ba898b026a335421785e71932077c1a087df084220ac5b8916d0196497c61d8c7308263c222bac85713161d1c2ba802e8e8f179c1a894b719324a845ea457590ae51fcb1385750e8d262e4c588570f9e2bb44e4d19f2eae2f524c5c8570f9e2bb4a3f8ccb131600bc90e896900e220b42c0930a93171f3c42b8aed193249bc5ea842f026a1d5497689e313ce19dc2fa898b19ae14cc0889779299230eca82842101be0a9499787831f7d262e3e78ccb0cf2215c91d8c98916b1e4c09a4857826a1e4c42b8ad3196e467c8d54857826a31fc3c98135196e1f3c5698849110245b4a7481bd1726315442b81b7085e22d401783430186083c0779514916b1d5497686cf085e06dc3ab89b7136625246588e21116925263aa84130222251636d86d904224254b9692aa916b483c651485795a632dc424887f21c64c945db44e7916a47e20b8c6d70a3a03e437b84e702621a8c9904135ae9605c442b898b026a25148cf8bd6928b28545774135a8a204d48cf8a9a826b5144017921d105645b4b26919f005e25144a48bc10a5a04d24c5c85702e2467c4c58aef2eae2f5a4c5d19f2e661b3c2f48aa7131619dc3558341087620ac417916d232e523445196190ede2e3437a8705283e4a74206867b02ca5bdc5c0498b8f2a467c5538a9b068210ec415882f1146262c5ce941f02e64e124c5c5370bda) (ReplayFast.packedGroup 6 0x77c20b96430d1222cc9f88db9177a2efc5be8d17052d36e633c97510e7e1f843828e589a2f0f44685456f8d9a33242d491fb0a6a22aca2885e90a1206cc5d48ba7174a4fa42b74cc9915651440d98119283e287a455c5a90a8e06dc8b985908a23108c455432d8a220cb2012c259004913fe27f94c69987104c72d4c1b885e5982605c2d11bb1114e3198452978f050429e4abb8ec22aea228c4a708a104de09b932a8aaf178c2ab4ab78b56491a4aed03112b902e601180b8896317942584a6d885659ba512c52d1835286e29b8e96936314b44d849c386a25eea126c0630499145e28b8e5291af17a49bc48c78e0a414220bca952caa2a5a0ebc8c92bc506ce0eb81b3262606bc8cf86cd0bd616a42a391750a6a423c036930b2a325da4bb890cd0ec25ccc21592a924ea157c33384732b960034b2085d307e63dc46d690651f3609645bf41d78366467c08c86cd0b52151c0eb8a2b03ba25fcafc8a6c83af06cc0d7919f02321b3428485eb0b52151ca28876f12fe5ccc95486cf0cce572c0eb83d5082e286a0d9d19f0d9a06cc8ba853500da5ccc36788c7179a2f1440a8bd2918f467c0d991750d9a14d403697330d9e231c21587610a3614242f585a90a8e17a434493e527824d6c0f581b9215a523cb41918529861c140a58331087620a4415882d10b6465c429876b0eda42442db857d09c61aac5e346898bd65da4bb88688918f2a5c54a881515311a26a4686ab1e561a2486341b3a33e04640d98a2b2eae28020d9d19f02321b3428485a928a227b446b8227143a0da4b99842b27e21b3c50d83d125aa40dc0d9923b0682441451248af978a2f4c2858bcc8edf1c1438891d9143915be3f0885511921dba08cc1190ade4c4c20c8ef907aa22bc3438f0f0cf6302a3a0ca711dfd15be08c81230d9a16a42a3856f12fe14ea2b7c5a914e204648ae88af0d9a14246dc97330d9e2adc90e8cc90ade20a208cc119115e1b3428485eb0b522adc9d28cc2823304642d48d17116a22bc36685091b7249bc55b8c8a8233231c091811913861d0268bc8af0d9a142455b8ae0918f0d042d48a710232048c4e188af0d9a14242f5843b105220b487188c71b72345c9cd4db9915e1b342848ab71789231eba88ae0823317ac2a381190ce61d06b4a88af0bd616a49d28bcc823317ac2d494250ad6048c538919f0e8210ac0f493d528321d249198eb5023211cc86290ad2986049e6dc95630256049a3a0c3310b5229c48cf88af0bd650942b586cd0a1210ec414882d21c6216c42991f1085607a49ea870502ca1d0468893c70afa2bac4638a9e986f47641d18c36915f22bca4c94510d9a1424a3c54bb92ea2a62a4ccf5302461b340db97b1085e56941074f538b5222d24c5d7b1246210bc2c881e51316083a344c2270d1122be4579313115e048c36685eb0b52151c19f81af2e6610ac4bf92a9255a199c36e95cb1ea6075c76f8f5787aa0d72457d451024616a42a38f5713860da49ad842b037206cc9e0923b29320f440918ef9081a22bc0748dcaa93316a436681232e662f742f5835d011a43343438e2f1ae204ac773523b8ec217ac2d4854714e2064428d9119247630d661a81d90965270e2f58547138619caa4ac5e923522a5a7abd4510bd2467c7ab91a9291b2e641138a969eaf51442d48a711ead406684496629de30da41e883c704a2093c88c86fc8ec71d8c39141e98bd616a42a394cd1de2256cae181e9036640623a0d0910e82168c57053d58bd62e2cb7f948d08ae5064b3b8388a0334f5480c438983d612541c4548d8bd616a42a396ff2b8a36cc37f90ad069d07560d781d4a8f3487455b882b2c862e9255bc5eb0b522adaa32c6790a5a48025c4ca551456108cba28b89105a1604429921114cd120633c85a30901512ea2296aea7e319ec93e93f11059507eb2195b2a7e3214c907d4712c421cfa4e1c42d03ce1d842f585471386495c90753e98bd616a428a9750a7835e6c9e0945ca4b719ec92d927c902b143c2f585a9102a4fda7abcf57151e1c441a0843b105a214c863873e9eaf089c5cd83410bd616a43448b970a2a5d444508c66844f1c4411381730b764e147ab88b31a214f962f585470ba650ec2059265080d0ff61fe87faa4cb0e541cb96fe938717ac2a381e70ec2174c24a842d2f1a270c2d48191270e007c932805b21894f7639595c28ce7079c33953c187424f029e2d4450d0106460c88db2a7830e8cb7f53a58186149c2f3921d105620c48b693c127ba07ba0b1c18702c521763f5885d13694df68719630a6df30a42379118a6b70da421592d522720f3a990c5370bd6151c2488c292dc207a464694952231441635585e90dee441444f5173885e06dcbd89103041d40f62f4916d232e40f48b9530b8b525e1c95352c78c561c9422b8e7ea5675e54ac68a30a557151c2d592a92b7a06bc574842f0cce5db495587950be64ab431286dd09fa11bc84d90b721de06348f052ad835e5292955c1af085e5db42a385ab255256f41e989dd2206512a94dc5470b564aa4237976ea5271ca43eb527f8826425491c52758a8e5b6c77f50378372093c1e55019a17207643154f619146319a76dd0371ec20dfc80c4e9d9db63bb41bf8e9ca4bf00bc4bd88f4a4972a9c00f51ed8d42504c2e091ed23c1491e0c68db2a477446400f82af1869))) (q (q (ReplayFast.packedGroup 6 0x20a44178b711026228c1978129293a1be23fbc5e30b321fda46dc0770682178c367835d087620ac417916d2162228c94b8a4718962fcc0ef84210aea19ec96592431fce02d47fb850918d21e0c3c2932f158d1a0ea228682919f14b4ba847f186ba3b7a3d6c75305560f9a214c7f10f5a233c036842926c22a32467c0770fe21eb40368a9c8fe31fc41a4842900ee467c9b08ac9085e2ba421082a52a0a3ea47df8357082a0f447da47f78e2e1fda457c4211fcd205606586af05ad1fc6214807719562ac23d6c7f10f5a01dc4ff969515391eb63d687f190f6222c41985dd085231dca5b89ee8f5b01dc2148ab106921fc40db8ae9085e083cab6835b0f591fc61a48077266a479c1ad93b30f5b236c5768e228e3b08d417e8783060110a665587ad00ee2b240ef8429153a01b4aef89fe885301dc57486cf085e06dc3d68ac903be23f447d83170ece0d043ef8421105220ac409882322da5ecc214871d08261d5c7f3894906a62b1c554867b209d1c7618b876700ee1eb456481df085e10843ef882b22da0d0457486cf1052208c0db88132f6610a438e83531dc11c760db83d912d62aa41e4909b0cf60de488f9032885301dc4ff84291e12490c17582f129560d747528dcf1e36095438e47ad8f5a32ac03680772d2a27fa3d6d19f00ee32ac54e4429ad9227fa18bc79500ef1e4c03b4119a9d61f5a07ec5e3119d01de07e806d062e046407e842503ba01dc2d68429102a178c52a83412daa1f7c8d98a35105620b42bf858122da214c97f91d102ca5cc403187f114cd03f603b85ad0232205447280fd2abe07148478ba111b255cc0b2806318e903f6214811900ee07145154077902a10a408c831701fa07742f1842510c62b2c48088ff06821f7cb6a91b32bae20ac416857f0b0206940d380fb22da214c97f91d102fa1e5c3d6807715c21fc62cc86792752120207ec7f1062e046440a80fd100206dc21797b12462083c36785cb22e603bc2c88609115e0d0496b8c9713ca322a457cacb15d62b84210851529b503f654f8baf251256b407e47f1862e0464214881514024b5c52a43178fe201b42148119062e23949458a488fe3239408c8317233e4a2c5d043178fe2077408c881511ca0c5c2cc8abd084a0d048d992db033a19ec96a8aaa8fe3046440a859911ca467c54f8ba102ea0d04970925b033a4b545c24119a8a2205438785e30b32239408c87f1131616b40e288af2abe263c5529189119a059443788d919a615524c7cba72bee2e92457c81508521fc44c581c5143e263c457498b902a10a43f894491316265c4ba8a90932f512438785e30b3206dc21788012eda146c91897b1246a083c99485cb0b9e1b3c8b980ef0b2218244cb89e9154a230c46688c910b621bc42989db29462674571857d1ed1276e56c90c115b5265e06f84d52bd613624c5d44913e625d64c78aa48fe32054a24870f085223943f8915d25162874aaf908f17322ddc60296188fe31c3c3f8919f151e25d454b95f7152925d68cf8341085647ec2c38589152a431c4a590c30e7e2a647b088b88fe327c45f189ec88530cfc21481dd084a1fc4a0e49558a5a4e7246bc6ad142a235a481d711087510a640a842913b6240c5d781df11ca2e844aa81230bc6166408c833f2b5a48744c58ccb16e220ac54f80c322da16b45e691d10bda05940d783d303aa018c4cb8bc50cf214b44ba8c490a622f4a4cbcb8506ba19ec5628ee70aa655547ed4903867e07142f1890313164b5c4cb4903885e06dcbb6812311ca240c55e8acb0fbe10840ef8829105e2dc4665885b0f86228c05a80c315ce17b45e7817115d64cbc54583d115de0f24128836d18752a2e21781b706ba326c7f38a2397022bba4edc33f11ca467c5d0928b233e25544c58a9e9303147460448cf82ea288a214c81513b60cfc46784290e1e178c4c091a91515260646785e30e1e10a48e585ed158614c4248898117492b0e5d4851d18122e92545d1cb174d276e40a88cf08521c3c2f188e502324a2c398835123522e642f689db0a6212444c08b9693b7048c08e8b9b01f238d24c0c70f0cf214b49a1844709a61a8c8be44298e1e04648ae898107a610a24c0c7311301233ea2489db15162a444678aa4951751244728a8f0e1e52541a88ac515162a5486392d50a5a162453894ba93b7512438785e3233e0cfc4ed91a923962b0a562d2952e39276e4ed870f0bc6472a4edd19f179e17b4a24870f0bc610ec9bf8829105620bc2dd885b22da465c3e188a303ea05c44ed80b5158a1a8c5f44a23a3021604934498b82ea178c2cc92e1087616040cf81a3105620b4934916d216247c49ac871303de155c0df8479285d239608c8131252e239443848af943e2a945154815823204c23b7d469080d1a269d3847c82331e4c08c456f89220fa49e54417886a433c84841b39d6a51d208cc5a90d9a105c2b781190a6a47ec03681c517a62f345e286d7102904662b78417036604640e28b888adf105c36685a90ade14d48fd806d115622ba2b7c11903661b3420b85a90a8e280452a926f145606dc4c54417a8a206cc08c85a90bd6105c98981af083215bc34491fb2bea4c2c93a97692ee24334a8c8f9b20ca3dc48148f4716fd1a26a28876f143e288c828456f838a105ea2885e90d9a14242d485eb1156332429a91fb0ade) (ReplayFast.packedGroup 6 0x1dc57486cf085e06dc199843b1052204c2b8824b2f7a0cba0e1c09700ee2f8c60f8421085e025c03b8795238a1fa207eccab01fa025c20a827500ee070c5cf8c17189610bc9769507084254147df41c3812e02f403b81730da2077c21084352f56105c414882b105a16cc3858715104645b48f8947125660f9c10c83e503de070c0df896705560aa41b1802303464fba368c0bd012e169c03b8c1f066610ec971882d0b02214c9088c8889d7108495940fd812e02f42d38077233e2e7c5c7817306664b843f8843a812f32ac07e842501fa01dc05e806d0342077436883170b4e025c43191b302ca04c453483d1252503f62758077062e1b4420980bd0eaa0d0407e8bad25ae108476f8ef902623c241e092390f1e3aec16f91de81fb01dc27586d1062e1d5420980bd2e66522421585c5237e22bc09880fd0e0a3a4c3de91a6915f104c39492391d261ef689882df170619ec77346d1995601dc05e84eb0f7a2e7cb7e86d08f7b01dc05e84eb0b4e1ef4036834108764b8c3f8c82d0b02214c9088bc28f7b13ac05e85a70f7a1094b2347bd817a01dc514833f172201c45e146d180da291a20bc0bd02e6105a275c341246e0d0403b8ae90d9e0c5c3aa84eb0826508c05e86d1026203f438291210e3b02f40ba8077087620ac417916d2162228c94481ef0aae336c64746d180ee2ba418b86d109d606dc21784132eda1d5ca11843b105e228c5958755082648e4351872922421b3c4ca8c8f0dee252485746d1862e13ac20983411dbe275c77c44eb99560c5c05e81bb00ee13ac574842f233e06dcbb691b1041252b41078111021a25ac28d9603003e0d4c38e44eb836e01dc05e842f041e03bc1a0843b105e1f0c91885cf03b648d457484eb148e4e5463044eb836e01dc05e820f01de10ec416882b22da20a442d86cf062e169c0b992e303e651c40f7857f0b62179c05a84eb0cf233043608cc1198e13d426c4571836e10bc5114417886a15c420b465f8e0a1ca46c08130823308cc209811888d31c1438791d9026110c61f383e10f3e3cd2157c4112c064254bc48307055e526a089c3d517b502f66558431017a01b40ee807714ca10942d19784817b0c5c218811300ee02f451444298dae319c2338515113a208c42d94d5146102f603b811308521ef41ea81af0fe22e7c8d28bad0842077c9098bd50bc616643ab83410116254c4a78951129a10ec5b8882b105a20bc05a916d25fe228c0f9816502da05f43db8bc30cf2319c5e887f717965c7c05e96c32bee197c23486d12c951fde2fa8533265e4b649b847f180ee044c3de834108520f540d787f117aa1fdc94b836110e25ddc1e447f180ee044c3de834108520f544a9894f035e151c2d58d5702ca063421d88291056208c8b6929d0fe22eb421091d1213a28c42f38361171e2f2c1e597791dfd1fc62d58547255217cc1ea842b2e664a6c87e866723ea1b723dec077022610a45c183390f7a0f4c33d8687205236347ef47bd80ee044c5c18429173e19ec4b08bd50fe21ef45d647f98a425d423dec42900ee044c5c18b9f0cf625845ea85ab0be6108460c870523c2059493d882b22da20a441181df035e151c89c929d07ca0d8466c86870f791fc60d785ab0a8e44e495485f308565ccc1e686670d061ef62f985ab0cf658bc3828ea723c2441c0e5952a88635a5421887bd00ee044c5d680770226108419f842902464c4c5ea85e30fe21d540ef8b71243602d40618b8f1796104c8908edf06ba1c9c6db84611ec91fc65ec9177188510c6b4a87bd00ee044c5d68b9f085201dc08981df24522f542a385ab25521194210833f086220ac416916d24862f2c2f8946517851ef63de831708520f5419f81231df2321c76e47bd862e048c19f87bd081e1fc23dec33f08765a5441788a3105642c403b812302260c5c19f842917062e7c2159733252e1b3c1ae813129ae19ec29386f51dbe341c2d585f30a1214745e586a3255a44949978bd0845706141b593648227044c9b0822a830700c40c1422b82260afc21481ab00ee08ac8ae842f13c648c4bb6820f082a076c0888c250a36541c996922902611ec615f82c105863a8ca108dcc8457044c214822b0f621ef41eb82bf06b60ccc76e47bd80ee0ccc21481ab07a610bc57789dd049616ac57481310d9e559c2f1821103b610ec414882b102645b49db8a5308420a9419547b197c608ae089842922ba0ccc15f835b082a3b7a094cc13060d044e6558429035601dc8cf83170eaa10bc97692ab0262044c4f19231041e076c088922918de305c625842126ae0d047708c69178e143ca6d4113885204a41e9842f00ee0d0495581310bc6044c115835b2f6908ae217842907a61ef43aa92ed15de0dec1a086cf082608cc12a81df049610ec21088291fce3dac5b8881304f608ac1978da70f621fe23dec34106ba1fa420988ae82271d54976812907a62bbc334875700ee0d0495581310bc61b3c21781ab2eda307c4ca8a530826425446d823321fa044c85f8c9511ca0c1407c851d0f7a1efc05a885b22da52f40fa411388261d5497683d315de19a4217927106d606acbb689450db2044cb968cd7003d239685f8c95060a03e4abd48db86820d747eb412980ee0d0495581310bc61d5497686cf085e236c1ea8aef22c6092c1b087f7148e312c21d81df0842)) (q (ReplayFast.packedGroup 6 0x55ca4cbc9970e852f1e000945115f9274e0008afd13a62bda4cbc9970ece00045e3840d13261b245d796f0978f00045e2882b232e514457e95e315ed265e0008b9117c615c40db842f0496265c54089eb14f60d445d48a7e932f265c5e2c00113fe10ea4cbc0011056465c5e28a0b1682149cb0c8bad132d2f1641688031056465c5e180012bc62844552942b0cee2c4486296ff07a20e5c92e4bc387420e541e44bbfa47a459497b4bbd8d5a0d24af891b30b6a5b325d7c00106920d445034a638002298a074c6c901d25e725d6c6ab2db92ea633c85212a3d2e9e42091972ed51d0e3c987429743147498f474380021d0c5d0915d160a01b450c8351000210ec41688532c5216049088b5e9743000420c8b491722561a4a6d3ad10591bf6248932f09aa2534a4594150c9e1bf4347858b26e11d0e5d08743174e1e4c0008b6700022d7c33c8ba9143220042858b6c97530d440388d6b1ae222246b44ba780021e4c54447438f2600045448b0500da28643a18b5e974b228437d4ba18f2600045d0806d160a139c4008b4916da4a1c5af4ba180022a2450c8351087620b497f91f116be2e7e33c80710a5a59d25cdd6eb2c612e662f28676972f2d34a518b4a97132e246ac4b918b5a07441d093d2971f0004544945114e52e266d18d8e970b04c45a84b838bc25b425c0c5a716ff0684ad54b7d80022dde1af945115e52bae0d085a1272d2a3e5478aea96e30f0c2c84b2b8d2a0b943288e12858f0b1c6ad4453804e114a571cae312612bae82e8dab08f241524f9ccbd13e50b1e6c882c71af90c4618483111f7d2b9e01c824695cb0b0c7074ae3800226e256dc69515b621e2570cd1f1a520b346774adb8eb612ca56ccf711c220b1c7e14acb9ed63efc1638e0a95935f346e64ac784ee3d72558cab11ad928d6aea8047074e5a5c51a4a2b84ce28aa562c0032fbd0ae615f82b895870294171944c957b01c46b64ab19b9a04947144aab80725992072c2bf01c928ee2e28a3a80f7013403d48ad8b8622b2554c5c327b12a7e3af8ab4953b1714a004a99af5e44fa54bc52d2a012a562489564825f000c0974a8f952a415c23d8da8951b2a3c5464a9588ea11dc6d64a6b94d64192548c14301292a3e5478e37063638ea547c32506423e02546ce4b1f2a0c747df4a6794ce417a545d0671f860c8c7284a6b9ee20b247e14a69a0be3dbc1698e0e94cf3f041648f6e819f1a6c9f940998132049406749a5a8765dfc4d24a63867e0ce45024a558be25112529c9a116a9292685683ca948f00fc02384da80f7008c03d4a35aa623f1c1ec44ef89de0fecb424a319a9634fc2a98cfa945711e40194a298246045a511c29306b9287e34d862f85ba5102252c52f0c5d04be307825281ab00b409784a526920352317c523143d033e31784a7019d287e2948a62943b193c9f64a15940a29d40388b0e94030d0c510465989ea42fa012c6590c7600924f2c9e5167927fe1a18341141927ceaad8cc70a4233424f8c52114d527be0c7947493db27d45668073154527a64f480f5020e296a4f4ca2101f22ed24f2c2a50379277607a81071425276e33c8afa93af1a5434f89a581da0af24c5c98b197526863878b50918b1c3c462426b8bca09aa4cbc70f168926565d986ab1775264e4c9835f0d5e2d9a4c9c6ad1859264634f9114931f2dcc3558b6493171aac6564967875a0eacb244953a1d6134c26c804108c218448a4494f929e3d024a8cb8b129f130c366494d8c261884362487180da2e8a2f3c0010bce17a4657486b80da2eea0fbc5e31e3a21c443587e7119207dc2dd96d08e831d041e540bb8bd21aac06180ba92931c3c569494580024eec5d948ff8b5a23fa480cc7f0e1e320a3d1cb8b0b5217ac3d148ff8356074a47ec00117764c245d148fb800228840618bb291cb0afc85287892c9e3dca46dc1932a865a1a457c3131e2121661668ea28fe33c446a68ea28f7b032c70344af857e12ba3b7c70502ca48aa38ec5330922269492b47159b86375c9e7837f07e23722368c15f29f915d635686af195d137600080c101962962257cddf290e5c8c26e41f9895e07e2275d161273510d64d090ba88533e2418d8fa6882f151c80c43efae9a04c21f2c7e306c71f0c0994333996a26046534317abb600ba155c3ef07e60f22154c5ed05e60bc45f442198b5229c20e1c1c3145e01d452b41c380e201bc5fc41a392d216048a9411ba1721dba07ec11b036102f629380c31c1d02ee29392c52811025e466816510b25be45c5407781862fea000c0bd2eae32ac03b809700022e3c199894f12a602f407e843b105645b418b87572e522eb4275842129d24a242d9929d179604c42ba8ddb02ca17d439480b5145247845e185870cf21fdc2148bd0800332ac07e81c300ee2f8c05e8333087620ac416916d216247c418b8ae90d9e0864210899113260aa409881750e3a48642ab935903de06fc24f819f0346009c75580bb00010aa603b8be315d21b3c3aa843b105e228c15492390d461bd433c8c88855317cc2a3807717c6265457486cf0eaa10bc0db976d017a10ec41788a3105a47c4429882b22da070c2b887830cd20aa40ed85cf03ca078c86a8c8f19124bec33c8bf70df2093c284801f2a06010426942a98d2e2b9427d4219885e025c0e18333043240940668fe68433) (ReplayFast.packedGroup 6 0x67c20684e7037a2a4c35682a99f4628b2035ce7d00d504ae0958212846351845a641d78bd616a42a3806d0d9a45d457c8b4b0a122d34339975103ae2cf2109c0cd00ca1d9c3a6816780da2be2095c12b026217ac2d4854700ca1d9c066806d22ea084c0b38761081a19cc04381bd128a2ecc4ca87bc82cf01940368767019a059a109c065025604c436685eb22ea142403685a90ece03343a68bb12caa2eca095c065019a01b4095821323f6067c2c491a4842704ac0368767033e10340de86c91211067e3b381678e9a2e8a095c70f0ece0f6c73e918920a2106c0b2866f0cf6073c65f8aa280d70f6c1e9816680cb033403283a3073e0e84b7f812b16a226842f0806b06b6103459e91bd1192214c39f867b07a22c32035c5e100d6103459e91bd1192214c39f866f0cf64ba4586406b941a01ac0de412b87460e84b7f8131289204ac1d183a12dfe04c40cf835a82570e8c1d096ff026204ac0de819f881a2f2c0b3c70f157e414433d815987a22a8a095d6ff02621c3c0358bcb13e901ae1a58eec80cb03340328a0d00d6056452082f31e061aac0958b4c82b32f2c53e8a0d170a26842f0835b081a2cf48de88cd1192212c4298a25169504ae3668531016f2d2c04bc981169d01ae4ff8edc80cb033404b812b289204c436685090bd616a41bd8a41057e103417982eb05e22efc032806b1ea62964af188c92ea2295a035cb35083e2f42032c1df0e9e1b3428485e91e06343c6b58d0b2c624eec7508dcb0d4e1a9403580650f92216c1098231016e049421f87f5091e1e5c36b819f02ce05641b284e908d61832095c12b02623b5c4fa8a4105e63c0c3558acf0552293a095c12b06b610344a88abe82571c3c82889510cf22b3204bc0cd012e51240988a41081a2efc09583ad083e10bc5e8ca2126fa56525dfca4b1ad601c463c43ad819a025ca24813102562cd45df96ff0e0a0eb4828866f0cf60a8c5174bbf87560ebc7a08c1b05460a64128811e966b28842138efa82571b3476e8d6b025a04ac9848dcb1c4e1c14a488f4094831d9c0de894512131ab47814097819a24242068a4102621b3476b850913ea2afc59a8acf0d56578c05d80c3012d2cd63668531149f2b344c08ad0948310343878951157e4144337867b2e6a2a8a4a8c70f039e0ebc78349098ece06f44a881310d9a3b5c48489f492a306f4356870f0ed62334464886f10a63c7439f81650cf2073c56649458d9225441d7894e92131ab41a580c11fc237cc26586c88e8706840ee85e302ea473c90c46fd8a6e5a7a205cacf235227d2197c0ef066e4ffa0b4cba3128a2882066c32f019a557c484840b0e8605a40008bd10e860cbc48480cd02d2102c1a0843b1052438c0d08767083a038429b8001084a58d497b9317166a03bc154814e88171d0c3b3832f121203340b4841908565ccc0008af52abe29cc48282750fb6573c0f4cb0126425d840f441698ece1f6c29b955f17a605a4206876100025ccc21586cf081629dc1a486ad087620bc4518bed0de9102e1b485ed034210343b38001084a49cc5df8bbd03b62434592840b22ae1bf20b4c7670836038415f85372abe00045208a7b03c2108cb6a8a4f02d229d4382870f06a6583c54292e904a2047c7a04a4194820d4c0a780ef084a48f48b2931697a700045e9840d15e60d243569717000210ec41788a313b61bd25e9c0012abe29cc0008bc595ee1f7c000882b105a465c4298aa51602276c90740cd8e860cbc48480cd00da2f125e8d63514f12f160008b3395ea2bf438889d3ac36232442989db0e7d03364e9840d2e6610ac3678b330ece1b2400089930682109481a80cd1ff12cce0008afd15e60d24b1e834900025b0c57d49d39796274a520c00124de2c2cb17925b0e0a1c3c0b296ff1689274e00089d3148249ac5404a41800249bcb678b40932f1d3420c49098e860cbc4848bd30e8524263b3874d9002146c8cf8571036e10bcbd8841b043a19a4b2c824f266e52b436e83530466580c520474b81de4302197c743132e0cbc5e2800113122ccc3b38419085606bcbb697330d9e16b4ade835104ea107424f8001087620a4415882d10b642c48cb88530e961d343888c910ed61cfc33c86eb12122f44862846509c62d625e8cb01225e2da2484c0010a620aa47fa842513b51d3659b8af50a8e2adc862912f26de2cd23a5c0010bc216643878f1d17064b042aa962f0ed61cfc0b2874d0e961ce401886390cf25cc4484883e978b1d0c3b3832f17a12e7eb9993350d9e4e02197c743065e2e7c94589898ece0004a288b8f1312280a5cfc32f0e8600045cf945114052e7e3b3800106a226245c785ad035e07540b2818f1786107c21b882b21623c7451ccb452c6e2c024c4c3510002514421d882d15f64bfc8f88b9e865f2f8c000857104965ec4367832f141627fc5e28421105226244098a38865f0d442b897b10d9e092c5c88001087620a44098bd914f6108419780ef13112f661a8843b105a47c497f8829102600045cf83c9175b108459f43c98ae25ec45d6898886db4efc1b683a307912f561e88fd8975b1b3c1258a38932f1d0c4cb88f98ece10645e980012e661b3c47c8b33940658d450448f9800223e457e9635166523e61a89705232e0004293961b2c322eb447c4bd38ece2f468cf8418979b0e2c55d4bcb8b5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16641ca8b95176a2ec494b867910a221b21cac1310b32359c6298c4f01ee19e41d0420380ca080c1ca800111fa022caaf8a0f00da1a1c6bc8793274224dc49c8b5f0e762d9c5828521224641d247ec793072a0004101806513de23f458289f7246a000450c8351127224dc2d6860b2742257458c86870cf61cec1ae8ffe93df0e5400082030b5a23f445a8b0491fb0e540008203143223f4206962491fb4a2c20d47e78bda29c43058b6d16be142407b84670b4619e49694395840616b40328395011601b4b9f87e716aa246c48f8af90f0a3a323f3c0652abe283c9d081310f26022c34389bf137a21ac6538caf22465ab21cac20304264a2c1018793190607143c98a6117760e5443e8cae872b1e4c199ca610b5a29c4199420380ca080caaf8a0f00da0e5400081c50e8324244ec963b15f90e560368a0f2abe07143f38bb284074a2c03283950002080c3a089f711fa2d045a2963b167d23f647e89ee93ef06ac2f58c3693df27bc0008677005e2d6c1a88ba891fb16b455288cd10de27dc78e4203a626080c1ca8001147200ba101c395000217843878203128a2bdc1a891ca84071c3c1ca806500c6178400088fd12a2109459f8679040523f6000842313fe310a1cac76708360e5459e88fd038a2be247ec06511fa27ec4f78b5093f72d34af188cd10de2e5a47eca0d00ca018c2f682fb23b2063c5c587051696111c2d186790a5a121486488b90e7d0bee2f6874f00ca018c4d08b510a8616642f08b83118623344648b8710de121c2aa844705f614249ce8b4a872b07141ca47418b5a22d21cac065072a1d044f781308e831c3c3b3874111f623f23a0c70f0b3216b44fd43958b5a17b423483d3035e23641ca83af1a361d02507d55f13dd0bee26982fb09a9268e0008926924b268c000892493b32edc0008b00936b000457b49519496000450549459442000450149099762000457d48c594ae0004507483f8b4649823d1c5ad0bd6063c99c87a28feb0d2c0608dc680a316a46d996ff14e2023ca0c95cb00a11f9e5d8963b176d1ef664684d68f2f04c4b088be68e87077473481fd083e50da364c87516f51a9e0368b7a895301b4549448f8cf2145a235c7dd0fce398cb2844038cfa466c3a343ad83ba2e8a1d5c74f0a5a168c33c81dd0bd204c44a496d12612272c46188c90b02438cb11939c874720fc2aa439f976226045da438b8cf20cbe4628b8282f73ac477b83831d3d033630894c480d714dc5304065819a0194035817b0f26075e53e8b2f16aa0cbc0eb8a0d16961b3428485eb0b521c4433c88cf0e7e232445c961b21922d344ec8a71169d0cbe5aa8a7d165e573c5c2417b8f2603340358065165e10645aa915d15f205ec2f5806d141a16b405b8b4d2c3623244678b4a82f701ac06680650832457457c8b2f16aa2d4438880b7169a57dc5a540b780da28342d68a71016d01ae03280cd0f261064035832f02f6021e04385eb0a8e45d4339886a810f04c48cf808682f70334032879300d60cbc20c838b06c905ae1138b9482071c440ee85e90cf2145439f9751116222cc3f088c9270a07d43b6817b02d6040a1c5c5eb0b52151c03691750d9a19cc5d88509172a2eccba89764865f1064aaf915d10d601b45ca8bb30e22586c46488530e7e19e45d8406b80ca1e4c20c80cd00d60e2c530919f010e2eec09885a9065d0e2e1cf87930bd25ccc367919f06ca16a42f5838b044e2a4c8d48acf14e22b3456888cf01ee217cbd6438b8bd22ad45ca91a90b4e31441c58a712142314a1b2d611026212a4aed8ab480d701943c98419019a16b48ae806b18b229845dd81dd245204c4197c5eb03ba0d946579243065e1f821b2c6cd0a1229c41b28cb50fda217cb8b89b480d7019406683a3147e16b41d6806a874701940668793083245741d195db02621c442f485ad23520eac5d983ad03ba17a48d485eb03e61f844678c9e875716b453883ab270a0eb60b292a687571fac459873f1a2219e45d88ca103ba4cc21d1c5e90b5a2e548d481dd18a217b4538860b189e314c284867901ee119c1d088cf0fc24ec456f81f287435844098873f116222cc731919717050e7e51f822713e90e2e55a8071189d0d962f5832f919e329a035c711270a22cc39f867914ad0196066806500d6084e3c98b54810f2b5c3a18bba80d7021c03282130f26021c03583a307425bfc0988065019a2b5c3a182f38e9a2eea109c0cd172201b4095c7931775021e3c9806b07460e84b7f813107160194066812b190610340438bbb23ce10b455d820da766499a043c1dd010d04ae0ef808787a629842f18ad702ea4c8c03783d1180501ae032812b00d61e4c066886b1906200427381e7085a103465a8caf041a06f4357832e80d70f6c09580cd00d6151c2d485eb22ea259c109877f0f061ddc20995b7010e06f430884031bb9084e0958065019a1d34435412b80ca033403585a90bd604ac1798777081e104c7ad821314950bce5308c830ec210347ad8213ad7606f2095c3db00d617ac2d48065019a3b5c09587830eee104cb738f5b037a0eac6ee90eb251a02bc15a412b94c22b5c6b58071194d01ae098879300ca03345e58ad702ea1d0c72e8bbb072a4f7a032c0cd00ca04ac10983a307425bfc098806b2dfe04c4387876700da0bcc0cf840d297e06f2179c70f2abe) (q (ReplayFast.packedGroup 6 0x21e2f08b9880cb06bc1ea81d280a302ec02880010f26021c0328b05233e265a032c051011a021c3c980bb013a019420c919f00022bd4388809313a62bf2049c001120e241413a9733085607a400095cf15e9019602880870f26000403280bf081a024c40084e7085a479c933911d13260d045ce93b3179a3f82049c0bf081a1d84028800101760194482890708560da404980b71602151c2d485eb230a451488c8c34812702fc0288001017610ac2068af30d5a241c482808d013a019403185ed02562c042a385a9230a1d8c9ee91451de2024a095c5a70bc21c3ca54876b0b0231ac46640bf810e1e4c3a68051011a000405d8bc4816f00042a78740811b021c3c98051000202ec04e8a8914e62004541808d0832139c21692670e962a02046c0510002027404380bb14e61e4c3a640878f26014400080bb010e1064046919f160902363c980870832014404e919f1311021e02880870f26000405d8065011a2c1450c842f17c615c41a8921d1692092c416880328562c641e8827b2f690236028809d011a2f8c4c4408d80a202744c4808d12a20144000842f0ae20194bd8957f0cd227fcac1842117a9023604e8051010e262421781b717860004032806306a24874414882d1026214c8f891590792160468892c10e0a5bfc2108b44810f014400080bb013a29cc8cf8051013a000405d8a730f26019420c8571000227ac1a8809517da0f44141827b1fbd014605b8213016e0274032808d0f261064043879315ae31640b9806314c24bc40df80c30fa632bc8588051252e32e2046c793017602dc1798793025602fc05b809d011a077c5f18c82811b01940b4808d026105a603185e302ea4c8a095c0b7017604aa05fc0b7013a1e4c56b40b7813a1d9c05b81d7017602dc57c87670e9a02ec05b8af917c602ec05b8af9013a019405f808d8b5217ac932808c817f02dc59e874f013a29f405d8af900ca26845a885e12da2232442995e1161a0f442b889ff27be09ec1cb8eec816f1d9c05d809d016e10648cf816b233e2a4a05bc0bb033e02fc05b840d037a1ab408181310a8e17ac33986ad00ca2ecc06584b10bd616a42f486cd2f0e14240b281f8816f02fc0cf80b70ece02ec032841b03ee200428d81690262151c2d485eb230a1b344b39787028a05241d78f412b6e5f44308861706024ca43c689a482d302dc05d8169017d07de3b3899517462ecc08195e3026223343f2924f02ca51d20d9c50f0bd21d3c0ef8856833f02dc2f4876701761f6c05f819f081a1d8427381bd127a1ab40818131264224245da867908ce1454b8b91ee833f02fc05b80bb22ea04c40b4ce7d033d02fe05b8767017602743a68a92816f02dc20681bd0d5a027403280bf03ee040e38782a8817f02dc05d809d17c62a4a05bc0bb013a019405b80bf289204c42d485eb24ca05a4046c57127be09fc04640bf8bd2102a05bc767083602ec04e80650bda02fca2480b7026102fe03288f311de2a4c2b881b7179e10bc02997b10f1619a41b68c3b2786023a05dc06500c602ec05f8341170102fe04e8793017607ec5c740bb813a02ec3c981d700da02ec3c98b55013a01945068103081a06f435680bf141a29f404a8b4b0cf2145c5a7836908560f44b3c8a708207027405d879316aa29f459e823101762cf43c9841b013a2d5403281c105f502ee04e80650f2602ec20e8419057e040c3cb806d00a206ca081c1dd15ae2ad42f483650b5217ac8c28103159e586c46687e5248a5df2081cad706ca080c09185eb0b522ad447788ed11e223cc13a849f26422b440818acc84072b5c4fa97cf159e014675a8050817701b405d40e98a2a4e7205dc0e9081a06f43c981dd013a019403180bb13ea2b5c06097cf11ae1ab456787051292253c7a086cd098a3752074c06d0f26077404e806500c603a405dc1a1017607de09881c18bd602da074c9f515ae2afcbe78acf0bda2b3405b83aa817f03a45a640bb8b363e440ba81c0816f151c2d4939e813b1e4c04e800104060194031841922ba02dc05d8b67160a01b450c83510a4e10ec1b1882e817702dc101841922ba02740008b3300da23e205bc2030832457404e80010b5a0194031955f016e286458283510fcd02deaaf82030832457404e8001016e251457a83510e22276c48140b7a8a202763c9809d00ca080c20c955f01164574435806d172a1b245d9409d8f26080c03280630832457404e80b716aa29845dd8caf03ba149c1f29242816f018c05b8b2f141a2d34388961b0a4e2334464884b10a62d2c2d18be0816f457405b81310bd616b48c2977d2ed25dc4b8c816501762964bb988c4817702ec9128c9e816f02dc52c8a3f0aee586a05bc599016e2e5447d817f03ed02debe78d6718a1027619982030832457404e80b715f10276101841900ca17b48ae85ad00c629c43058509013a288452d88c508ce168c33c84831086216c608409d8b5a29c48ae839f0bda16b4031915d14e2182c2848395230a151c28d85e903ba0274627899b19421c4407b846b03e60594a6786130c3618841c49135249502762f685ad00c64574538860b0a120e5433c809d18a61c4408e89e91c6a506c717409d8cf2168c0ee85fb0bd203dc9689133108621142bc8581034a069c73187c9225e40f48fb89cb087e027424686d3017e25b464243958262) (ReplayFast.packedGroup 6 0x2d942078b4708262ca4499892f16a60dec1a486af05aa2c0c0f0842323665854af881a5034e20a44158823101e482415280fb0ea20b5c1f0836701924af20ffc2f300a207e40608b5308262ca41a485f5081e2d1c152875503fe0d6c7628d072d2507fe17980c100a207e45a984131652103c5a382a506920cd44f18b0303c257e45b58b5d0cf207fa19ac0c100a20bcc0fc8a8716a6104c594840f168e0d2416a92a116050b56179840f082601440fc80c116a62ca45a382a508420b5215bc5f521d621e415b42d5885e0f22114c4910a6652d492b81e503c63eb400f40c183f200041798051066a484c65b85e3081e320420981bd0452297c0608ddb0fc6204452f81bd069632041ad82a505aa088c1d7422980a20bcc0fc8001066a329433c840f1902104c0de82a5066e0e4c6568229177202ec0ff8cb28177041c05d41ff85e61d5c02881f915c6106c209840f092214cc2bb94b52b3a32340ff81852be508a60d5910d04510cd600081f900a20cd456a42b7856e0ad4ace80af09b61844002928d08c10cd602881f905e6000420981bd081e32041528337072632b41b18001037a32041528a5f06b60cd4ace87f4872753a440a88110fc50d8e00082f300a207e46528413037a103c64082a503be2b8c20d83631772109caca8a5d0342218c3f585b313be32dc8b6882503ea32cc39483e1016a51642bb436385e6000402881f9082606f42078c81054a10fc114c7831e7907fe1ab86871f5507e617981ff242607e40008413081e08a458e8b450692565a114c22903fe0bcc90981f9233207e400082f3082620a4418882323a64234593859f072e180a114c42103f107fe179841303f20d04000840f0f0a07fc1148a7b065727e459f42298b3e0d04000930d105220c441191d30c060e5c9e88b2083ff08a4986958d03fd08a60009597168907fe2cf8001261a20c48e9908d0c060e5c59341f985e607e4114921316a2175c2ca81ff141a103c59e852f0c0221fc8718393039a2be2114c2f303f229f40ff8a0d081e2cf4297839306c655a20ffc2f303f210349098b510bae1654207841306f6180c43f888121c6204c41184eb15f206bc1e98b3d03c2246448e81bd13ca109c19b94270f5a0f841f381ff01f604041b08751034a0f2c1b3824b1032206c19587a10daa22445a586a90e2619d422582290c8513ae4f1840d83f20e4c206439f93f22d2a1c9c2f303f2104c207805115d254143c18b3d2f7206f21c4c3131e3507e60fc85dd05e6104c0de840f07120e4c5d1895105530774154439383be07e417983890bba104c0de8767187225141c991c3211a21fc440888321c645b497f81f3084e48342758a5687270bcc1c481f9128a104c0de87ab09190e261c481f905e6103c438438985e6104c0de81f903be0e7c909838907261774098908d10fe220444190e322da4bfca7481f32276327c21384ea87272ecc4ec85231b890e261798413037a0e7c909849f11ea423443f90e303be1774440916d03ea07cc1c485f5081e07e43aa8dd1016a2214451888325fe1d5c0d783d32c0215dc4ea857909d6107c938879107261b3ca8292851816480a275c6790b2a177427545799e4e32822bbc5f5149a1fdc236909687130e7c2ee82f32426127c47a81f9082606f420782a5071113ae58f95490b02102e23e855322d10e7e0fc82f3082606f41cf840b29d245b4440884909510e7e17985f5093e07e42548849110245b41b2808113f22ec20fcc4eb03f21774179840f0356104c0de8c790cf20e7ca2a41f98aee077c27582f32426177492f908d110245b40fa80b500a20bcc5768413037a0d6c1798413081e01441e981f915d115de4f184ea8ae314a463c44eb85e6103c2758abf109222144518413037a014419b8c790a2f4a143678ae889d70bcc20981bd081e13ac1ad82a5066e10fc76244eb89d60bcc20984b1109222048b681bd29d20d942f989f889d7077c2ee82f3082612c4424888122da07cc0b281bd29d20d942f9872923c2161c7a58441110a228c4cd8c9f08b21f3c4ea8ca10dae0d145fc8589085e0f4487e967906d60db2258c1df0bba06f419b887b110222148b688a329d207d456780b50bea2b34235917915a21a8c526448d987227d21c4c1bd066e2ec433c852922f20e2435186af176a2ecc29984910bea254c99784d31db23f2a235c3370dae4a1221fc75521d6443415a80af0f0a49da20dc935000226ea206c08115f1102e0408bb2852f2afc52591b5052e31e21f2c0dd06010f2692a8ecc875f0afc76288791bd10e7e15f839e87572ee40008b0287431714929439fa21a0c4a1cbc5b50b6648221cac221043e2aec4c2436390fe438c1b143898a321b5c9cc436da2b6007a1b2c33311e90d8e9928af88667077c4e342fb867e285a179c0510f290aa6060945e852f01c429593da85070784513932484ff179414b423182221f3c2c7820e840714b4038885325fe47c49ed8a2483f331cc9ef41f78c1e52120f4c71716a1075eb1d8b50837f0774275406f80de28540398a7e80df06ec0378a14833f153c0008175153d05ae2d48cb882d3078459e412b96da000465a40bf9776000458240bb98224f34a1340b7929a4872049c0710b4a024a04ec47f108603e436b8958812714b490e89690cf25f94416408da7ae4ee202ac0552185))) (q (ReplayFast.packedGroup 6 0x3041ed81ab037617f42178ae90eae4f7c78a86cf06161c143be877b0e4e0e6ca1c909902fa05b421e844706521be494289af14ae2664b968c2300fa1a6429f84d3193d0ca621783310af61f4c0de83291ee50c2e098804907ae0304000874d077606f41ad8897066e39d2152c5dd0b3e000414b920d0c022214451888310a603042fe86872e7e1e543aa9721054a150482e42a58bea44843c495a312bd0a5e0608049000257ccb9f8bde841314244ea913b02221244281819f8f1e08c20cdc5dd03e6066c92f41598bfe14a433e97408233000c00784ea81ff1b7c80540f38442185c10d86290e5a0ed2024c04904ea03cc07f8001036e10bc976919f2462083c08c817310922e4c441885325fe47c4a3993c7052e04c208cc1db0bfa00042ee89f5157e21ec2469493110225ec0de8ad722da2b3c0fa86c1016a511c54e40f38092000407f919f188206dc217820f246a09d49768ab51092220c51f80f30406313a079c001147e14bc55a85fd032e3154079819f0a7a3982082c547232503fe07f804904ea000497686cf020a079c99a80ef02220464424887f10b60564ba5928d0be6121c4ea8b9f13f232820acc04904ea03fc97686cf020a079c99a80ef022204644248881216205cc889813082330004568887b05ae21fc4408acf10b642c494b8ad30a8e17c42e984872ab9041607f8001020a21245c98881216259a46af8c8318fe17cc4fc8c78820b012413a92ed0d9e10bc0db85dd00022afc0ef810506662204442916d1146046456881110db6084456681e50a5219e4901928503ea12c485186a3066202d418590d90601046600080ff0b3e1774199888121624a5c56985f3110a228c44192ff22da21fc42d804904ea4bb4367851903ea02d408c8acf13822b3208ccacd08ce19e44684105800203fca498ad681ff467c0008049156a212444288a312de25cc13a85dd036e10bc97686cf01fe314c088909b042207948518c4f0a521f54901928517d61a8c19883372d7a06f411a83e481ff012413a92ed0d9e10bc0db8001156a212443f885b0a32313c23397bd09d103ce24f8849110245b41b240f18bea1f3c2c5925680930124a11974a80fb0d0c9c7852501e603c48db807c80930124000974b085e1d543c88abf01fe212444288a3130a261c3ab81b7054a03040828c7f02ea34545fa83d104663c543eb8119212a00f400296e281ff000438287291b0231fa024c42f036e5db4ba587550f22077c3ab82a5018217f407f88490cbe2204442912122da228c0828131009205d491a92310f12172c0ac90950cce16bc2c841598002269c92c88e0820b0304ba582a50eaa448421787910d9e06dcbb687570002151c2f986c913ae1a8c35e810524fe308c4ea866915de30541e7838d09360bf419886f6820b000489d9203133d012607f8849110242c48b6974b0cbe10bc0db976d0eaa1e440ef8757054a03042ee85fd026205d40f88557016a111c5eb8049212a4c041054049885e06dcbb686690cce2bbc60a83cf071a0dac8f98063009227241b640ff885e5d2c3aa87910d9e06dc15280c10bba00041998885114603fc4fa820f041214bc965834301de2a8c37b97a504661a8cb6940ff80021774ba5833310fe216c479842f036e5db43aa87910eae0a940ac87050e4e1dec3be8c2315a203fc3948ad281ff00042cf85dd0666220c4298881216221fc42d88f111da1e4436781df054a150c2ac855502fa05b422383af159e113ca1e8e2128064eac07f81050e7a1d443a9865a875f038426d83458b9e082a0acc8f3085e1d543c886cf036e5db43ab80c122422b3c291834504224c04351909529ba19a419e815915dd0d16077811129422b42094d0f302510cce2ff8acc86531f2ca8292ec854b0a94060842d04190a96ba587e30cbe212444288a3110245b43aa8329000206f42fe81b707a22ba457796010d9e54141288337054a261c06083af068a148c63d42a5818217740ef8333054a07cc0988fa702ca1ca4138873a8fc75d2c00081bd157e12c42464329ae96508c1944345ac121bdc93c8c7a865310bc060835706525d2c00081bd0bfa212444288a315d21b3ca8287e317ea15c41a247e381822124440916d0bba077ca74836503ea07cc39480b502ca521c8768f4a865300040de8abf066e0a947d383292a0a3fc211cc23907751496292951286530ca4aee8fa686533f9c1948e428fa718ac8f487910d361a3c17f47cd8e0a05941dd420da3ce0834bcc47ad8b2e5c7a0c1c38103051eae0288f108f43014477c479782462a5a3b2c1b92f151d36060973a8e9701445764741ac1a2b120fcc42f03f11cee060924c8e27030495c46d3a4263eba364c0c124711aa606091be8ceb0304613464381825012312c0c121ed0ee606083b8876f03041db43bb81820eea1dac0c107690ece06083b2883b030420e44158182105220cc0c1083117de2678a1c8b6b030498e45b3818245ba2bcc0c123c915de060910a82e30d0c0b844eb9182064a225c61123d910fe221936e882717acbb4440f802a44b2206c0012c250f9e3e6850287c300042fb43c98bc2213a1d7c0c128690e4e0608c9886cf153455341d98eca07621b1ccdf29fd0cd6a9e862485af17648d542d580a23b7a0ffc42b129507e60db9658819317acae240c181820bcc02881f903fe) (q (ReplayFast.packedGroup 6 0x145c30f861d025216ac2a387e30ac648acbbe87790ef64aa423882570ad2540c00f816306ae1a7c182477982864a9a2b1c1870bee484c2f985170c1e1f8c0d785ab0a8e1e5c3e987f501c216443bc86670ac6505c3f347f58fc6183c3e985f7242617cc28b861f0c3a06bc2d5854708be39fc3b987f50b220c1423896028fa717cc3bd86c108be39fa3cbc35702511de63aa87888bef484c2f985170252183c3f185ab0a8e1dfc9158e7f030e476c2fb841106ad17de3c181af07d2187c30e861b2d323364be986870cd616442af842f08e2007c2b485090bee01b4b9f952b16f517de000806d1af22bdcb1f8afe8ad3036424a950285cf186c1e683cb07d65a6215dcb7b00022bc212bc149254504a62d58547035e187c30e860f0fc6484c2f9812904ae0f5428b859108e20aec9158e7f030e476c00f84950c3e18742f985470eee1e0c84485d3223202bc180841485771dfc094429b85ce510212bc1af0b56151c3358129035e0f3430d921307960facb4c87d28253186c30c87e3035e16ac909854702521b4c12b866b079a0f2ca3e8591053611c415d83f726750aee30f861d0b5617cc2a394871ee617dc73f85670ef2061c9054257835e16ac2a3866b07aa04a436987e3035e16ac2f9854728fa164423284710f2e1c1440982571bbe1fa42b4825d00c6072c2b38447164231c4865848084af1f8c09483d50a8e16ac0d7947d0b2211c43cb877310261f8c09483d50a8e16ac0d7947d0b2211c436983e90c3e187430c85f30ece422470e801f02c6061c15d85671ee613143f4856906be2c9412b85191651204e3f1812907aa151c2d581af28fa1644238877b0f2f1b4c30785f30a8e48ac73f81870396476c12e85690f2e133c56d97528f2f187c30e8ddf191a1e5a094c61f0c3a186c30781af0b56484c2f985470252204c852922b1cfe1e240c396991e3219ac23891db079653dc1ea96a5060d204e3f185470b5606bc2c884710252187c30e861910260c1c17f80a5003e058c81f48138a8e16ac0d7859108e219aca3e861f0c3a186c90985f30a2e0f541e582a10116204c40a81872d3253dc3ad8416902b06bc2a385ab0b2211c430f861d0fc617cc2b3977d097a53dc0b094f4902716ac0d785470cd60f541e58f150252186c30c921306060fdc41a82bc81ff03fc803900d0dc2403a07fc0ff0dd61b9480940ff81fe4022408cf3f0dd21bbc841480f8dce1bc484041298d821f8c2f9812905d21decb7d8e7e82531dec36085f3245604a473f47f58b56151c0d783e92876187c30e85910ba65df423880af24a11f9e30c83052e660af2126c24d1add1f8e2f981af2c891f5e3bd854722720d5c46e47d38efe48aa155d79b0eb6151cb0582ab0b220f34946805f003e126423947cd84a25a323e3c37f1d411ea62948b208f3314a43d742699dba09a46b547979bbe453c7b9477d866a1b723b7d52d2b3a54ba3aecd632b7d1d4632590e08e7716842ce8a7e8e4717c473f47198b42536235cc52316811a6619e87988cb707748c794968ba301d42414571800e00740af8a488adf1ae418345578eba1c8a29ec4911de514962949202894b1e5c25289f114c903e607a80f915fd145e2d5910729da599473f40e781ce5a72281d43f2a122252275d73d0f9a4fd2235c1730b4e11aa274c9910579134e3758fec86ef5f2c1b28400823742e488c801f080a0ddc08d44b181065f8a044c547239a16ac00f92a9011206343db43bb8776057c1da449b95de5cccab3933485f3173c2e284d505f2134a094c045025112363608a9b23f911ae95b909f2735113e2618c0c806f00dc46d436d80320034002801506d9102e28c852f14250f9633d833d20210ebeab2957c84c719ec13143958cf64ac21b6d45d24d9071e0d081c686cb134ca3584d48667080c44143298b4206843d4430b85a23faa099d72f02650a9633c840a83e3220c8f8888122da21fc87181dd02ea06849cd906f03e10a5e2fa966a80fb1c649d740498092457403e4239831608e203ec07d000231e403e8001052e292c1a1974b0eaa4a4444288a325de4a1214bc07d0002261c1ca8049052e10bc99642978bba01f4000859f0ae2180444090b1009231fc94b89e318810826082846f2549066e039965280fb066c2ee859f000208249068601110242c48b6807d009206ac1ea8297252e04c4bc08b74852f28fc6278885114617f41a18516833717f403e80010f2a17742cf8209241a18044418049033604c42d585f32ea217f400087950bba167c104920d0c02220c429888122da077c0248bf92e3a1dbc0f9419b800217742cf920d03361802104c5fd009201f43ca85dd00020824afa93fd0b0e16ac0b28131052e44ec9c48c4f27ea314214bc59f07b61f3c4ea8601271222146278c53114611ac9ab81bc841301242fe807d0f2a06ac1048165052e04c42d5842f2b7a5db499642978bba00040cd85ff189e1f645fc420980025cfc024859f0356177410481310a8e16acaa2922b0be65734382977d0ace1cfc22088bb23a618042ff89d5133615bc2e88228841300040cd82092865066e2fe80011102221485888a3252e2fac627833d0a2d01f6024807d031e059414b81df03350a5e4f1804880fb0124ba5921302620a941eb857904aa17742cf8001052e483430088851146222c3e388812162) (ReplayFast.packedGroup 6 0xd5c0de43c58b0245aa1abd1ad2ad10aae0de8a0705562ca4590940b110a228c2958baf250a1b3cbd8973315e6080458e42ab85562ddc0de42ab80a2281c48681bd068643a42178b1d08422aca112c22506ae16a40da82ab100247ec0de8001164a142c59142ab855606f40008a0686af2df40de42ab85560d5c579835b800206f21abc357024616a42f580510a8e06ac0da81bd0cf20d441ad944b1fd90d5e0da81bd000229dc04981bc863b17ac10142ab837a51441af4225837a000459341638662203c40840ad815a02a402d81168253017c0d7822104365804bb683d308565adc246841928d9017e0d7805f2c025db41ea841f085610bc30f812902c6246c48a96d51209058e02887550036005c0f6928d090e187c909848d043608741108001130a24f44dc81df0bf617740b196ab044a3adc67f8e9907be16f418e87f3284d089675b85dd0bf6077c1be83df0a8a313477e41638c3e087c10d821d1d36058cb558ed282c7096c759412980be06bcb00976d08560f5430f9213091a087c10d812902c600043f482251309058e0d7805f2c02087c09483d50c3e5db4215821b121a19ecb5583570edd02ce656800116c902260008b6080bf16ac8e680830f261d543f192130be6151c95481af278a017c237976f02c602cc3c784f109ee174c1b382ab02c20222155c5470eaa17cc2e99213030e5c34b0280af21de5a6473f86130556476a1b3c1af0b56151ca5242ab8be6136422b87830fa61b4c155800106ce0f142948b3f12122c842118aca878b00045818b29084a2b2a1b3d52520ba19e459042ab837a549456581130a5231e42138bb0822732042138bb88167017c0d791cd0a8e16ac95487e301061e4c237816306ce1d542f98113030e007c27f96050932174c05780b31cfe374c2f991cd0106017c0d785470b564aa43f1879308de058c1b38113030e007cb0287550932174c05780b31cfe111c0ed84ff0a1205943c8841f278a11942068703077a0f1479893530662018c15584330cf210de7178ebf063a3b4a219cca51696333c5d842ab800210dc416883125fe474c15591b30ae6181c23f8b5c881b1f8c2a385ab2552017c237976f239a020c0d7879302c60d9c0898187003e58143aa85f30932174c05780b30f1210542258e7f09fe1424232862b08ae195c2a0830106620d4c206973f00da2ee44848bb32402220cb03440d8fc617cc8e687930eaa1e4420f8001081a10ca059c7250e3e1dec059862a8227017c0d791cd0a8e16ac95487e301061e4c237816306ce17cc9e292132456159c089977d0efe1dec28b917b0a661314048835d060e1f5a1b3c7e30a8e16ac954846f2ede1d5404185f3239a13f427984f929f2554405495e524565734bbe871f0ef65de431582b50d41058e574842f220642da02fc0830a8e16ac95481af08e6016c4f3805e811343bc915405f8b56151c954808308e645140d78eff0be64f1490981632e6610ac04486dd217e4d8c2af83d500be1a3c1f9851706ae31120b1c5470b564aa40418473001a0d9c8e687550be607b4946869f26c6058c24e92c70a8e16ac954808308e600343aa836703da17cc9b18791228a1c7c38183bd26a50aae58193d11211058e3aa928d0b56151c954808308e645140d78eff06ce17cc9e291cd0fc6484c310849321fe0de422583cb0efe0f54aea85f71c3a1f5a044c1af2c02020c3f185f30b56151c0b1842b05560f349f59139049e0222206c82d0b561a5c4988b5d119e285c341840c8d2f20b42d589cf10d22484462806d0d0624222fbd2130be60f5428b87e3049a17dc3e982fe8bef0f541ae81290bee1f8c341c42f265117de0418129049a017c90985f307aa145c2d585471eae1a0c2fb90950c560c143bc80d7028e5c3434b906a8bef17cc12687e30e3e1f4c3c4424d8be65b12094d2130be60f5428b8083035e16ac2fb82ff060a08742f9976d0d061e3c1ae8143028e187c12681291ae917de3f186170fa512364b78001121d017e90985f307aa145c04181af0b56516c208805f0bee0bfc24686bd0d6e1a0cb05862b043a187cb8c825c8bef1044a2d875b010617cc10f91cd0bee425496f405f8822516c3ad80830be6017c10f82df05621e2439291cd0c55017e0d785ab2c1606bc2a385ab0eb6104412b85910f2e17cc04183d50d06516c90985170fc6425488c830500be016c23787e70fea43d440a800110262c3a40acbf9102719e47e58f9f063a39523fac50910291f9e3f1875b0822095c3cb9119035e151c2d5859108de017ca2d8083212a173c2f987890e4a18ac350921307aa145c18286830fce1fd4000881b049a20644098b5901c214b4509405f80be2dc240dc5ab0a8e451240cc4df102b204c070835c90271b344f947f587aa06bc2d585470fea137c3668591228a017c1ae824d01c227ca3fac6cd035e16ac2a38591228a1b6402f824d13aa32ca3f3d45b01061e5c84a84110be6484c1ea851721ea0c123cbc4110856517230fc9570002242a2fbc21f28d1095e20383bd2e0104a637286e11ef63e8412c8db48107020c12b835d0251020e0d792130c360f5412883cb0bee020c3f181132ede5a622fbc3d50ac716ac9a942e7a33e0de212bc1290c3a186c3f181af0b56484c12b835307aa094478a8d5705ce0f2cb4c933d14d9095e2fb92130be6)))) (q (q (ReplayFast.packedGroup 6 0x4afa3f9c2bf10e51fa615f930e8fcf0afcb2747cb857e1f2a3acc75903691f8e15f94288fb70afca4047d7914a06d23e9c2bf10f11ef615f95928f630afca8247ab857e4eca3d4c2bf21cd1e5e15f94fe8ef30afcaee4771857e520a3b7c2bf22a91cbe15f90ec8e3b20d40da44f989f206d2177c2ef036908d611a81b4847b08f40da4249857e0922175c2eb03690bde17b81b4882310440da42e385c606d2176c2ed03690bc617881b485d30ba40da40e381c606d2172c2e503690b8617081b485b30b640da42df85be06d216ec2dd03690ac615881b485b70b6c0da42b3856606d206dc0db036908ce11981b484870afc1214245857e0912120c2bf04810d6615f8358856b0afc15a40eb857e03aa183c30703690c0618081b48d7f1afc0da4237846e06d211fc23f03690bf617e81b48d8b0afc362441d857e107220ac2bf08290d4e1a981b481af035c0da40dd81ba06d2389d12103691b0636081b48e07215425644af895e36840da40e181c206d237bd2ed085e06ac8cf94ad041e04444e8837922c60f54bba46d3a5ca007a160cd051a520b0468f46cbab762ce21dac36907691af606f85448d6f28cc0248a04859f08cc1e883b282373c4475182cf1dbd002e005811a8413002c10446a1801653da14bc00b052d045600581148453002c114469780162a62341c00b0e3918ae0058a48855f002c157462980161fda313c00b24fd188e00593208c3b002c61d46178016323230ac00b298117de005972c8b87002c9c345bd80165a0a2bdc00b2cb915ae00590ac8acf002c9e5455f801655422a4c00b2231151600593288a37002c85a45178016308a285c00b2605062600581888a07002c8f444ff801642da27ec00b212d13e6005909489ef002c315401f8016007a279c2551af113c600587bc89572ecc0008afc893b263c000898a89332754652851519650c5672e83151d41123672e8ea107063c1a22bc3c704a246e2225d20d29ca297a222cd2d1a6633e2220c4411dde0e0478344439d1240741c09046888336fc1688e728867073c0d7959e83270e0c74441299a3a34846734017802e064c4b7812911de246c02494a7127904a600b896f0326246c85981291365106e2d0954087c3000448a43b1a492489a00bc3b1002e000417f890524de04a447343b1802e064c2cf8001043e088448a8abb120a0ec441891d3244e234c094808087630004110821f157648f448240178326167c000821f0036002400b822100220ec448a95fb1576175c8a18904876300040c983b10bae24aa1d8c1930b3e0d04649419383262b8a17fc21d04420bd621781b7079d064e02886290436006c00486170442123417a81931cd61e4c39742f5891a01443c996b71f1e04a47a6421985fe3dcc0da41f1a3fa06d20dec60f29c104662e194b88027004403f8013039d00763c9801998ae000459c40138016003408c400b8026002c00c8001127e01243c9841a8017006403680010016112c8e6800b002617cc94c8457133e06f420d40198016004c2f980192532115c49189f9083500668e6800a8027004c28d86230c3a185436180190d0207c44cf89bf134e148433c86ab003a41ea0f8c0010c2a187400c86810026188c361851b1272249c355892321ba007629a87948033002c00c91670f29006630a80130c461b0c005844100321e5402885a917163d042b59085073a0ec422b844b060a0af400e89bf134e463448f401d80025bf49c589068027002c28d82190f29002e00584ab093a000424c80510c4e18540f8872d0a36188c22186c30fb610cc3b883e105d20bd43c79799088a27fc7fd8421122d002e24e80011246126498c84f1093a0004005801d0032004c22295f72bf513c64d1849c895707c425589630c2a188c36587ab093112760f8849d137d12ae24c81f10c4618543629318893b3cb424c80510c4e18540f8872d0c4612743ed931908661b142bd82f51fe512764d389b72c76267a24cc1f10f2911160f8800b003a006400989390e1e57ea206c4491e4107c6005801d0032004c0f887932bf624d42068917211a222c41987df123d103624c81f10f2611142a495c7124e0074009800b003257ec49a908d110a228c28d85d7123e110431386150682148c5748be3266a1b3c399891101de13d408886f70e2e1034253907689331e4c0f88935003a004c00580192bf6247c846888b106648f448343e18a36189c22186150ee2140c86141f180021d544db8499134e17d43c9841b00923744846888103e242c41f04499800226dc2f185990f26106c29186011102220c85892ff03e20004024893f03ba148c2f1859907c2267c4c384490cf212aa0f8c0010836012449f859908ae02040f8844a88ff129c33b44739b3e11e4800445791e60004474444b91aa000447043039bda0c0c0da44338a36110422297a6881b103446a97a51269103648f835111a90f7e174934e86bf1dec398435b86263c4476587b11dbd0d5e000842515e90c16182950d03690cce924908a855746b44bc42258efe52c20dec333281506d61ad81b5037a08942128af2844b06f40da919f2ba506d61ab8b29044a0d7c38782ab081a557c53b81b50cf21cfc45990b1232e4f8455283df163506d61ab81b5165110361ab8b2906be08943878b232bee06d21abc7a906ad0f7e3898b1c86af) (q (ReplayFast.packedGroup 6 0x39426880a321121dd447040ed8fc60fec3f187cb01da0ad248fc357165d0d261a48eac877742a4bc9435780020d5c59d83bb28a22bd21abc9230002247c50483bb15ea03d41ab842b0f265ccc59c852f124f3c5c5ee8e2a9247000448f8a0907762bd407a833f2c2a12ca48fc001077601b457a491d913a229c42d91d30e0e16c42ff43bba33e12cc210842f00323c221bac3bb06e924662ce8d848acf18442b346f78eaa1bda12bc75b04ad01f62f0807c833714b40cd48e5a07e086211cc3d704711d666f0830085fb521c17e45798af2005a110c2210dfe13da38ac71500311cae472875888071454201443f8b1610fa207c54d081d0c1e6ef83068b7b1cac2de4917994200045ac42c59a0a34a41628d46922304c45a2490f81c6243a037c123038600040374055892217b402a45718ae2007a030c061003d03ce07980168387070c4f6490f846a0c1a1bad2c306ea3d7a486c36907b1216676f88591b99242e36084d6920f012458649058a92102246acd310ba5234e3bf841c90f333b46938d3a885b0a2c46a420d885a08323f4c36903690236046887889db297c0248a0c87eb13b4b2041d98fc61362047c3f503b102362f988d280ab0154046808e80ab013c02a42d7820e0b5a3e3c1dd0bba291400c47ab8032014400080fb160629cc8d089d881ab11d431980d485cf03041de94ad05cd05ee0bd8e571ccd1e7e57880fb16191e761a189f48ebb3c1c3e38eee8dfb3f8c7d2831f1f0d12de26384b68b873d8c7438383208113c65a780fb15fd10c62188cb30a3a297a218c52f0a32296a1bec499000220421a4ceaf0dc23aa2186cd0119ee0df4684429b81821fcc308829a85530bc420a8313143e5cca080cfb920860b2c70240fb81f6078415483db082a1064080805f2bbe00044a395f90bae2d8cb8442a9803203ec0288001084607848b881872e4e1c5c1ed84190102017c5b7418780a2285a07dc1010002061c02882a9162e0f5400c81af01f658d45b984110f061d72154c001030e014408080192c6a2dcc02f8b6f0e2e58ba0c3c0fb0202000402887950822017c63b883123a64234a57417d8b3e0ec207dc0fb0202000420c805f168a05b621291ae820301440808001150e48f40d08051000220b48f8806d22b2285c0388b5c82034dcc000859f01020ec44f540fb800201445a340c7830e007a00cc0c100a20064028879501820d243d584f101f628fc06385c30822177415440fb8dfa012403684f0818f1fa4060841906922cbc62081e112da25c4213877f2576333c43d8ab502ca21fc91590e3104604c4734816d02fa040407d80c70f3a0c8c21840c7869203046208427165e177420c841503c2167c4b6897101ea041c08080fb147e314c4348c510a4653cc47b887f110222140d2882322da228c0fa80c70f3a1e7cbcf830d2d86313a3f4c4f10f57012437ec5c306930d240608001167627f48684349818209d41a4859f00021e141d88a090dee1eac37e8b368f5729e44fc8b308693000406084f106922cb4211926f235e29e402f8b368693000406084f10b3e10441d88349141210ec040883100be474c8468b368dfb0d04acb45c381822cba278c0c1172a000457a44b3965a00046204429990200045a3434586822d3a086c10d00a21e542fa810d0f060d14070842909b6173c91844298f1e086c0238544868b467c20a41d983b212ca086c21b121e274437e85f50eaa1e3c3c985c3066e242c08681090fd21eac27884fd0cd206dc1a289052af205042148906921717d44e8821b121a2a3433486dd09fa1844485490d8d361ec45e4885492172a3433486dd0926291c12282711c863f9c1908fa68b871d542fa821b0d821c4c8ce84f1121a242c1078655043616242e1823d29da1cca486d0a30d3e003400281e50ba6163427f44f1aada13c237ec78f1222042437e87a9121a13c6086821b0d7a1514a5680470606050427846fd8436245c02380390f2a23d417786fc922f1e3c2a249118f1e1e6c3ca490f8a66044424887cf296a163c3c5878f042217140f28904921b194447d481190222dac28a8b5c902314a428c8b588e771beca99860682c71cec30340ff81fe058c37688108acf18642498566921703640f292dc920f3f9c70582c31f7d2416775821b003e185c02384d4859f460c84c42bf857e3f120dac2cf0369240e15f946e91fb0afcbed48fb857e446a47cc2bf2a15093612681b48adf15bc0da400b801606d247acc4703690be617c81b491e7434c0da46a18d4206d2227c44f03690db61b681b4841b0afc10642b7857e0ada478c2bf2915205e15f881691df0afc56d48ed857e5642474c2bf2e71239e15f8992855f0abc0da474d8e9a06d2313c6270369187630e81b491c30afc84948dd998606d20e4c2bf0391235e54d81b491ab0afcb4548d3857e5c92468c2bf2dbd233e15f8df48e830afc3a048c1857e5c4a452d3570369225615f958e91230afc80b4879857e57fa439c2bf222121c615f96b090db0afca2644b3857e12ca09bc2bf026d21a6bbc81b490af3d940da440f857e103a42ac2bf2bd1214615f91dc86c70afc1b1484f857e5052424c2bf1f15210e15f9314906b25f40da4825857e316a40dc2bf2409206615f914a902b0afc8a34813857e2ab21aac2bf06a9203e15f93468fef4a0c0da47f5857e) (ReplayFast.packedGroup 6 0x10fc65c80bd0a6232bcb1c8ca6887f2d5413a85470bd616a421880bf0d9a14d44bf8a61194e439456b44318a8e079c0828672817b2d548cf800118b209d405f806d000210c405f81dd02ae29849148cb90a8e02f455b8c290a9210fc0d690c48863000456b80bf0d6a1b3465c40bd8b5217ac0008051195e105c05e440b88160004218443d9c120e046fd442da02a39e41c08fd487e70a3440d42c380320b0c16883f287df0fbc00c4409803201445dc8af9216627621f9cfd1081239c441283f31f7510261bd880f1f920e047dd8fb1085a36541f9881b1f9a0efc3188f85106e19741308c5e87e70a14ada43ed80a22dbc5a8817d005d0e36469887106050d8e05790d681071c9438f808309ed0d562b583ce832730040008b16811b1d6c00c80c11a763d9c3bf8785208e064c1bf901d07e2057c1f98ddd06aa0234a7e8723224d023e1f683f1011d0cb631f864120f10b2e2ba800111cd0afe28e852d19410a9e0e1802f09da28343c98a61054e4574a24809e854f292c0e1802f141a29840ea8e7d013d070e27685a90f2629840db88b523f229640e18a4a84b7027c3ca8a5f141a13b4510825b110647c441e8175005e17cc4fc88c483ab292c530874f141a077c0ea8a5f24c642a492f9313147d07565068a610bd2292c15381c51442075451f8be50e22230c46490e310a6109c6888b1e83ab17ac2a385ad141a17a40c788e108d2075422391bd00c6295c46686790b464aa44258ccc854f28345308a4b005e1c3c2cc85430b5a1d3c2f481c323122e0c4438a5902ca230c46688c9147e17b40ea87e510de0f4c031855511fe111c5109463170e02d424384d50a124e7452b42178eae13e20e1ca0d2bc6233446491d30fca096c0e1809f1cfa00bc3668aa1042d096e506887b14bd070e1ed87672bc6232420c874f093e16b40e1802f0d9a085c0c78a5708265dc490a42178a125bfc5c58705088e551c46241c3941a1aac2cc8f8d110e059446c8a3e83071e4c0e18c53189e119c28a891f18b217a410b917518a2122435596ef2ee2168c8c384470305085e51f8c4f0386260462941c38b5229c43c98c5118b21aacb7784132ee23caa0c1c49f1716059436685a91e8217ac2a38c5929a21aac48f81c30306314a0e1c91f03862e54036832d147d070e48f849f0ce606cc25941838a6a060c51f96ef1c31031626e80c482df01bc0e1809f118a000403a8a14825f020c39941258eb61f9a062ca0d018a2d32080c2611e6d02e605c8f8304b2364a05cc26704b6360a04cc907180101e66fe8dc0809737740808df10172012c5c485b31bfe0b2c7d9404b8172085c6f88ddd004e11e40b7812f059611447bf88271f6609c43d980c1003220941218e6f0c1e226471c8125009602640b98078825f378c1388dff0182090c097824082df02e410b816f04290996091951a842f37c46ee821705963edc4ab8fb2842f37c46ee8e031bd6255c497416f8ffe20e43578eaa817337c46ee8fbb1c0e085c81580190b66255c5c4903908f218cc13290471d8e1dc412a82711d123e4c02682150ffe02e441c816f08a509968158957207218cc0608265104a090c1208e890c1e000c3188837221208541298f9284cb40ac00c843d042e09c47c9865d0e2e1c2c2298837054e183211dc23b04e9060e13a84168303239434d868f0431055e49b80011379032e4f4800113b903262d485eb299a1bfc89e80c8813f27d400089ea80d30a24ba4402180423432018c87105d9008601082850aee0bb401f9443102a351c01082ed050a00fc12286110aee23e41c68069057e34144249599289e151c44b8a311a9634d467d8d4519ea055c69f8183006206ec5488ce0806310f40188453013e20da034c5cb0b9218bc2044021850a008403480cb00320bac76385b311d2206c0c0836304ca0c6e00c854b0a9a162c2c68585127e19d41f583bf1a0a33c418d8ce886c7151c44b8d4f1272338c70f8d53077e11e46928261180d0996065828500420bac12080052046184416582b91a09060647480190a9615341bc8265127224fc1658d04819700842a3854d0302177c06541818a96151c4a440cb850a00842df80698f2e0bba010c2850a8e225c1bd80c1074a0e341d385bf05de2cac68280210002352c69f8a3119de34d467d83630c7a2ffc0658157194601d4b9540218ca209140108547112e085c69f8a3119de34d467d8363087a2d6c58a809b02ae01a403a81808b7f16fc2a388970b8e136c4a549578182203c175495386820d0c530494d80022d9a4a5cd470a8e252c5188676929733bc2538d3e9293195439945838262160c5a8494788221e5249fcce519e60e04675493999fa35541c08d3686b30a1c1ac42fb85f62d4a49acad300022a123c3c35715690c36186893528ee0304689430d9a02344c00c85b5082a10741868cf707e20e0c1898d1b0f0e346249acac306263462499cfc115ca3faa1dbc16102ba0eda498c38f2d3123860c791c68d8f24c487f88e10d8e1dd489549318f021344be246e59c8238fc3728e3c8a3752b408a851a925717c48bd892b26e124be81582cb1bfd1f2e23c8eab004e5f5a205c7cb081614745b5492b841202b21c4c3891d820c6c79e439987325a62491c9230a2a14a4637492398c2146462e47cb8816285a030c58d0b16153403040e5af82))) (q (ReplayFast.packedGroup 6 0x4492120c3f10829085606086d11cfe44a203cc78300f23c0c14296a0804f009c23c804d0ffa085203cc415018223e43c1801500f20fc41f5804b077e0e2203cc7830efe0064060882511f201e412186110482001415c82c32e9210b2124c01514fa01443ca877f0eee2a1c2cf83b1013e092453d841501822fb40c680fb085e29ca124c0fb14e6151c20881e70ba6092406094cd0fc62aea13bc1bb01f6169c13b83b113f22cfc07d8051082231dc41891d32fc255a4078c909118a2d5c40881e701e109de2a380c100a210a45818411011e2aeca6682498b1247e20b4c0510f2a10bc1ed84150f0a0054060805102d22d7433c818d88420d048198ff706a60f620b4c05113f2108498888110a4621a45ab412d87b610643c28051073e2d4a063ca7d00922b52046c08d03be0eb2046c16915f1008e0c680c6802b008c04680c104ea00541de8790802b005487040c9803205cc0bc83ec8047030400a808d025a0f6414096ed0192008c00c8681019a1984b998576825b1a1c1ea808c819301448a0408d8192023437f8624811b01443ca87830192008c046812d08220fc4a8d8f44825b0054a73812c83034224124412d804603240608180811b023409680230192030488f8181ad3210fa096c08d0f060324011841107e25d247a2408d8f060324011812d08220fc40468f4505523772096c7830192008c0608415025a0602124c363060104b620a8353004600540964181887e0d4c89496990e9259b4180412d81160a64332868081a70574a7e40c985e61dfc011818080870eac29184aa8047010c011824901825a9c003911f01920de2068cb4b16a258e45a6404384920b841758277051a0342011c2490182008c02196a704ee005449682eb05c2034676e8ec906123ae2011c023051a1a1a014c02d0c72129c06940238046092417582e1158e0f1c3c783410df9008e9ef8029083204b42cf801904921d2c3bf844305ee0e1c3c2802301a22d34b2494f3094e2d44440871721625cda068c029083209243bf87850d0e0bdc3a580c1002e09dc11a862b2d1a12548f1889709b5008e0608249005210643bf80230f0a00640ef83f52452441c0688130825b0144060802908321dfc3c28b5307560fd41f7910701a347843e6811e80530924064402385d60bdc3a582e1018242ac00c838708863d0c04d868d055a2024405880d100e20ec3dd87a7005235847458e73004604b431b80d107e63a12014c01905c23d0c17b838701361d2c22187b500320bdc1c3802905c23d0c04d82eb018242ac1c08da51fca40ec09680d107e7127c879438185d6030400c83811fa6406c8838277061239b2124c015003203041f987f5083a21cc12487f311a61e0c0028df1187e11042214387887a36fa00ac015070e114a1fac001082e02f61f78408802b0e1c05e86470c8a192c3098019002a1d7406085bf2d31005600a80510cde1e5402f846b026100562b680fb070e02f432486470c8a192c30980190182014433785df035e179c494862f0f2a137420b82750c1a1e1438b85992d1234e420a8379208e3f9481d88bb002a058437786e30aa2474c2e985c3209218041fa83ab114a0bea317c3870c8e0064745871709b9179e2ef81af0ada0e1c05e86470c8a192c30980c10c1a5a642f3460d80a2358c7a289468bcf00641a095d88bbf15b407d8387017a192432386450c96184c06080510f2a1e1422981971d4e16242ef93df12120eac4fc8a728bbf0304b4c91291ac61d622b6c0190ada29f40288b530f2a1e145a58529279227e45a8456d80a219bc3ca805f0b662d421c3c56d070e19bc1ea85b300320144b4488bb117a474c419908d24fa064a2d9c46b003201445a985992d12175ca0843878ada02f4323864b0c220064060866f07b20a044b0805100321c5cb4488b3117620748e985b30f1e42345a9854f00320304028908d0f561b2c0db9557070d15b600c80bd0c92191c322864b0c26184406080510f2a13743c283d9050215b43c783bd085615da2b6c0510ada2e140988b5b16de27f49e8456d818215b48ea92f3126216fe1f891290eb116ce060827500325ccc3c883bd0aef05ec74e8749057a0c3a26ec0c100a21e5402f813116a20fb407d86f713b111ae4b0801888a7192c323843f891a006220bc0511e961e520c0c75d003102f605e8181111206bc1e6827d0d0d06062158889017a06bc30980c10d0e0a5413e83cb2d32073a064c051128d02f6323864b00322224246875d00a2191432586130182057cb4c91290cea4f3c4a3407780ee28ba035c06b0d9a32e421f812b16aa31640bf96110e6201448318e91032e1474530955f0a1e32ba035c27516aa0144035843f0a6a14c465c8a61195e329cbb885eb0b52030c33c84171c2101ae13a8c59025601ac65c8b55252e219c8588509179e02fc0368a61263e217420f87d080d701ac0e280bd190604ac05f80bb194d02f603580bd08a604aa035cc5916aa2b5c0b985a709ba03240c080bf12ca01ac2f385310255060613a805127be06dc976842f07b2083c1e791eb04f209cc0c0406b8b4e05cc4b2846b0bce03dc03544dd98b202f40958b55233e02fc435846b01ee2982229c5a90bd6151c8ae80bf00da298407b8ca70cf24aa4b9991030cce4f14717443f8b32316438b8b55017a22fc64140bd98b2) (q (ReplayFast.packedGroup 6 0x4f7c577852f25da00a438b83350cd241047de86dd09ea0c8472440fb817a01e4047805108220064024805f0852414c65b40bd80f202f407d80010822014409484dd025a16541d88421141504b62108428825300f407d835d00f202f4047800105e20bac16d87830efe00a63b380190182017c21783d51c0240d476d8e831f6a026c346802902be0664022902e81f702f404780c10ded02f6047803d00f2104400a80c100a202f421480fb06a6064c33d842f031903ee0008051017a2a1c50b809316b902f601e80bd0662565a05ec079007a0bc43c1878500a2167c0008331087620c48e986030c0e176428480bd0cee4cbc28c8b68817b142429488110b722d5a047c079007a0bc419887830f0a0144047800101f62c0c05e8a730b4210ec41891d30c06181c2ec850909564cbc140851309e102f6047800100f2104407d8af700a22c0c01e80190b3e0ec44a2835309ba1e7c38b84211831023e04782b9011e01e4208801902d204b403c8411011e05a405e812910f605944419783159905a6028801907562b542d38178811f014404781690756017c1f74169811e01e4208877f017a48ac0b2919103dd023e03c805116a600f4175877f011d00f603c877f0032014401e82e102d205ec5a981e90571023e02f808f16a2070c84681651106214cb8e879f07aa10fa0bdc17b02d21e1407d82c300a22c0c00c8a7328e60c244ec417b80f200f42088777019105a603c803d08221e0c3c2877f002a05ec0b480510002012400c842903be48a465b80c1085e3cc4a56956d29961624107417b80f200f417084110f061ddc3c2877f003202f42a38181048210fc0bd83bd21461e42120c079007a0b843c287830eee02f42a3818108225c3434f928c83df00040288bb922be2e8a05ec001017903260db80c882d300f403c84110eee06ac064c42f25da55b4107403d819200f40b481ef059202d400c8051009254fc02f8cb683df00f403c805116a605a406482f70efe00640f4c05f16a207a40e1908d02ca220c429971d161a061e1ea848c82d300f406480b500f2104415c816900921774046945e82d302d400c805115aa05cc0f787e128e219e4652412d97260ab201ec0c9058601e401e80e101ba006407d800105ee1e143bf8015018201440969543032e48c41248313075504b600b848d02f60f641de83bf0a8a0a741d584ab028a148c4ed8f24807b006403c80fb05ee1dfc00a80c100a200f4246817b07b20efc14e803504860eac0be8944807b01e4028801901f6000417b87850efe030401e91292a86065c74e923104920bec1998944819304b400087830efe0054154878300f20c04064812d05ce05a4000829b048105a63bf87850eee1e0c03c8411025a0c0406482e704ee0064a398169030d0c4e000830993f20a020c3c01928e603ec00083ed030e276213bc019000229ec13b947312210b9e3c1877f002a006406082c305ce153c38b81971cf50b9e0008051150e05a45b742c380021e0c3bf8015055104b6064878300f20c041118019025a0b0c02f882102610b2602f80bc8587017c0e1c05116a62d440f4888c825b03243c1807908221dfc00a80c103862cf453e812d032e07a473d42b980f229f42088b3d00a22d4c00c812d28e62e120e1c079082201440e18429157e0124156c7c71745070e064878300f20c0411187770f0a1dfc060801900a204a45c98821196e0ab40e1842f29de151c0db92ed042a13ecaa1964883871e143bf94ef00a21e0c0608017002a070c798878f0a3652b41a1840b0a7e4ef473b42ad819204a402880191726169c03c8411075605e60899646825301440638a9323222b52064c78300f20c04208801900a204a4064875f02f205cc0638a93157e2b54566808110ee027a0bcc07908222cf40968a7c8193006406080510002032436581790537000407d8a7304461e0c3bf801500321c5c156904514ea09cc0db842f079e0d841c2908d23a6207a064c001048201e43c2841105361ddc0b4800100a203ec5b789d90192061e21782152e12108420d41698f0a01e4208829b00a203ec00082b916ba2c0c0498169030d0ae600085a70f0a0ec44fc88c502d20a0214dc00100a22d1c53d832b168909063c28249150904a6094877f02ca48ac3c180150032090414d82a989ba006402887170b3241141ea82ad03260ec415442ad8cf60d3480842a981821e7c37b8a0485371dfc91580510f0600545a88b5303d241141ea8b0d0cf65c7480888bb0dde5b620f4c1e9003104a63bf829b0f0601e41808f331e0604a4791855309b90a6e3c180790602030476a8ee91e060f6413983091d81090ebd882f50182005c173861b0c420ef428d86dc848305fc0984215821a1e42094c0c107aa441a047c01908120fbc0f44079882a090c10a80790f061e143bf808f0252008468041298b8e151c0608129101e136ca94887906360b44222847f1a59023e12087770f0a023a140c90901f62d2a121c4150f0a1ddc03c82150626090c680808e848701e414d831284830c4c03c421580f20b243c18415048201e416487831e7a085420a87770f0a1dfc111801902f616d4047424187e23cf210ac41500f20b4c11187830efe1c5203cc0790f061ddc3c2877f003203047998d191d5a0e0c1bf8e651dea09049e790890da208543b784150aba) (ReplayFast.packedGroup 6 0x12dc92b930680370054ba4824f07aa022c00b951d0c2e073c0ae912b115d004e007974907aa004404580170036036406f81cf002615c200dc015001e5d241ea96a908564f9c008808b053e19bc0d783cb211e0cc400b83050d46013c30d801b0cc651f4b4c81870c52164c491873b0039013e00a974907aa0c1404596d7053d0046a8d800f802a1d5438987930022003c07e86c1060a038410c804f0e5201641b581b506b9016607180db01c2016410e86a1049e0d7202cc0590af2016e2b583cc80b30054382839107ba10a49388355122223ac6c08914809f00543aa87130f26004400780fd009e52b402d830c809f0054360830501c20864027801525ce0d72027c0150eaa1c4c3c98011001e03f4360830501b6038410c85f5009e016477c822504f254f46fc8aaf24ae0924205817880b30d5c51f84b318ae599c5ca404f87b2063a012cbf500022c2a00dc60f0c3604ba00cc68b07f9004621780150bea1b04007805d060a036c07080190eaa1e3c12187130e4e006cb4e804f00b2092400895a71a023464681802519b9006e2fa93f918c611b40f6801b0bed006600a86c1001e017410c830501c20064046841f0662038405a86c10f261d5422586c9019603dc52f8a0d13d2362a07bc41f13d22b72065c331128a2be41d589d90bc627a4bd24019802a08643c78305016a0004065894501ee047407c801881ef00540008219128a1e3c08e80f9281e2502065c001083e0cc407b80cb142602ec46240cb8662032c0f08add0f26102a07bc9511686147407b8ba12de9017600a80fd0d820c1421780e10f26005420f87550e261c1402e8ef9077a52c202ec91f06ae2e5462b844b0b3e23dc2ee8c4f0b0245a202dd0ef0449003e00a800f0d820c140708219031e016c1eb835c80b7005400781f1031e0e4420087930f1e1ca42d7801503e2003c394879328fe1b0418280e104320d7400a86c10eb6504c00781f1031e0e44b8081e7060a1e4c200841f0e0a086419880e30526016c571831329be220c445885310664d0421c899a80b70054b8085cb0eb624142fb84710b220174336400f802a1d6c360830501c6005c02d800f06e224120c7c0151df1016e00a801703e203f4360830501c21a840c7819505920c8477c80150e0a0c441ec81b904ae52c412785cb077a164402d8a8c86430054360830501c207c40c782c9032a005c350870501fa08642c3831129623be437f83d90e660a443298765023a095c51d85310b5d0c4648f878706ae28fc09891a317290b2600a86c1060a03f4070821908560d741ea8432832b0054360830503e21c7c39280fd0329066600a9026832b005c0708195171613143664195ae66145c164418f802a1d6c0f3979681fb00540c786c1060a03f4071819900be449a0c7c18f066a0ea41ce93de831f005419580150d820c1407e818f01c2038c10c8195062206641ae80db07aa00f2188c0150d820c1407180fd032a063c35080db07520e74188857b09610c6e7828ec9002a0c7c75d418f802a1b04182879301fa0c6c2848ae3002e00440b280e301b60ccc0c783350e0a4d9c1904335802a0caa199c01501c60654195c7550e250c8609895fa86371b043c98313802a004418280e101b6045c57183130a5214bc4624313843a35947684311802a1b0418280e106ba08620adc2610f9503f600a815d02be056c2a6801b001e1b0418280e301b6038410c85f5093e1d542b3871318662abc2e984bd01fa55bc1ae82550622288c13c83a906aa0f543c781970692153c22a8f231e421bac78f431187960d7412886dd1e0a3b241918e2681fb003c07e430d923e0d5c0248c56832b4a3c0ca4309802a0c42180d08725d6164217bc00116b9081e055820707f613a2179c64704410bc608894e285d700045ab42e1802a3c4213bc06d176503162d680230bd6327203cc015018a09dc03c8ac3115d09de06297c1061a1d84268908904ed0316062801505c2546c05e42e1802a0b8488b951b10b10b8600a951b011d03163b080c5061a224413bc86d00f3546c03c8276818b005400082e1018a3732170c5f5002a344c17042e780be00ba170c0152a3602f4477808e85970b2cbe097c51ba90b6e04f8a0d142e467c9b989448593005429f840b1e190b0e00a950e8573005467a8d49064e348a156c0151e1d0aa600a8d6c85372ee46528cb301763202140c015115d09de00a96e484cf00543f8411b802a046a124d4f1023a07b492b42438db2125a120d5350482361c6bd424184ce3cea0f7c28b15cd07a65a6848b16a1070e28b9336831b01a417741818a6a23120bdcfeb198a3fc20bccf171d7a0c9471641698d2a1b12094c493148d03ee38f872509ed039607286ef09a5039682e86ed1fd50196b46806481833844b748fec807f00fc32880e480f3005403c40bd9b9a5f1c76f408f9e223b7c1688dcc80f351ac08d4051814a4e8a01ec0230b5612c2014c2bd2146519a00cce2f1c661b7c718401585e602f40478079007a0b6c3bb80150182014400c81b70052012421792ed01f60d4c1078ca50896548c9bd40fba5da10bc0db809907b225ac33d8e471f720c848194029803202f415c4019817a03ec00c8b0d09ba19ec2d94019817a01e402880fb16a6023c01e82f105d60b6c20887830eee1e143bf801901820d4c1ea84ed09ba))))) (q (q (q (ReplayFast.packedGroup 6 0x64c091852f04020d74585842b1dc101de030800100ee29d48ae8061004a108403781930b3e0d04000935f1632017c58a85d711c501de037819300c200042cf83410376126c0128421055610e44e78b19105220c435b882323a64c9c30197e10a320e5c58888691625018603b8aa300de064c58685dd01322dec30f887b10fe220444190e321624bfc0818025084e0734a138b1f145e03bc9a2857f0b0205bc601875500be2ffc94b8beb0eae2fe4b9f916912321c145fd82970a6601820b7c3bb10f5040e586806f032601dc551928b17d642cc5ff80e980be1e5203bc06f01322dec58681930376020457580f5145d01be0748001020601dc366810300de03a4000973f0d0e01dc3c98c030bd6151c5fd85350d4e2ff4245802503be106c13f407797f201dc5fd406f81d200045fc810317f601bc03bcbff2c7605ba037c10301d2000403b806f0f2617ac074800117f2040c5fd8c030d56122420982e089131aac29088e108d2111caa3870280df03a40008a2f0d0e5cfc03781db812a0c820b7c7931805040e34380e900025cfc5fc810306ba14dc195851517fa2004353410381d20004b9f86870f26300c5fc861f02de28bcaaf853715460cac18980e50a2a1ba40818bfd0762160c400878f0f16188c5bd8415084e00920b7c52d06862604803853117f903a63c980e916262c64586945115e220041ae860681d32c3458c80e90c1a514460d8af081d3076c5888b190c26122417086ad0b3217843878025154a23344378555088e23d4464854f0bf22c3c3438d7901d20c44195806302de1cc43049572891317e45868b190c2600943518489154a232c30bc8a3079117e628a8b0e8913076c5888b150d462c644a787050ed6232c4518b0d07930d0487d41db9632184c012874f093e179435595e30a1e0b8446183c9162a17ac2d4910103b65f621e4c613004a2c64af188c3091217942fc854307922e1c0ed923115e1184e30b861315e1185e58694511631184e8ae849b896e243424d460d8c262c541e98a750c2e2bc48cf80250c1a1b3230bcb0d034249bc58597630c85184e5868b1907b20714a2882ba8c1b14241e98b0f161a2c5453a8b190bd616a40499655140a14dc5884607961a298c0dc41b5852206d423b840085d72d3402480b2822704b4089415ba276148c29482ea809b01340ad45e78436087c00745df8db613e20bdc0ab0d61005600a817a8b87005454740e5802a039205ec0150179023e00a808e8183005406045bf802a2ae22dcc01515c116d600a89328b670054a8b4593802a2b622bdc015121d0b1600a82c4858f00541634375802a0dd22bcc01514d515de00a8a66858300541604571802a1fda2b7c0150e2515b600a8a688acf005455e424d802a09322aec0150add002e00a800a86ef00541bb4553802a23ca01bc015006d0a5e00a8296889f0054227436d802a0db2106c0150419154600a8a8c8a970054545451b802a2ac227ec0151ce913ee00a88da89ef005451844f1802a4c02276c0152f95137600a88d689a70054bc844af802a12ba268c01510a90c0e00a8302896f00549c543dd802a0f7224cc0152f99125e00a906c891b0054835448b802a5a0223fc0150e5511c600a90a4860f0054183446b802a517222ac0152a59114e00a9524888b00544724443802a52c217ec01505f9110600a8b06887f005486d443d802a3792219c0151c2110b600a8d44883b00547b8441b802a350a20cc0151f39105e00a9062882b00548274411802a382a207c0151f29102e00a905a881300547064407802a3932202c0152095100600a8fe887fb005478543f5802a415a1f9c0151f2d0fc600a8d3e87df00543c443ed802a393a1f5c01520b10f1e00a9060877b00547f843b9802a36ba1d8c01520cd0eb600a8e1487530054789439f802a3dd21c4c0151ed90c1600a83048433005410c4387802a397a1c2c01520410e0e00a8d40870300548264361802a3c221adc0151a250d5600a8ce0869300542034333802a1012195c01520b90c8600a8dac862700547f64311802a41a2185c0151fe50b4600a8db0859300547bb429f802a3d3a148c0151fd509e600a8f9884af00546e64249802a36aa121c0151d1d08c600a8e36844b00546c441b9802a3b7a0dac0151b2d067e00a8e50832b00546dd4187802a10020bcc0151d9504be00a8d9081ef005471440cb85a20b8200ec2e1002a0c2c70740138d5a0b82007c015001e004400986bb0ef61dd400e80f70f26032c265812f1e1a05e430b874106f903de2a680f70d8d05e6571806d0a522422097c4cb00ba0df40cf898c81fb32940248b4a81f300040248cb281ef057420783b881970054007951b2dc90186248936880bb00547864059802a0bf4265821880270054449800e80230044007801506b5004600a800f2e92063c13c80110eaa17d43c980132f3210bc97681b705ea52b4118961f0ef9004e00a800f2e92063c13c8291002600443aa80170bea007406c80df028e04e40308f0d112644acaa1805909321a0c8bd8df90d9e5f241aa4059802a0d5ca5883bd15190076007801b802a2b22009c015001e5d241ea81af0022022c3aa8017002609f4127825100360c1456c84fd009e00743bd8e8106ae5bba00ec01709fa152c37b87550bea017c80f96b90039013e2158372803b) (q (ReplayFast.packedGroup 6 0x1d5403783db004a1a1c19e807502e20a9c088821103ca40b401488a12d860bac10a800e82e3048c0ed40fd8f2604b4574842f036e018433c8171054e112c1a1898101f203f4343835d200e13d410740fd8d9e05c415383432c5a229c8e9889f2162260407c86db0db2017c21782ff036e0f5487e93d116a632dc94b830d045617dc11c80fc825b1e4c03783db00c200040c98679085e06dc5748191150e05c450b82fb0a5a04b44c08b6b041e13d48388ff5171a1a1a0c8c793032210bc57481b7037616bc04cc20f0132082a0c9c1bf083e064c03041bf80c21d54294867927a222143c888a30d9e5b1a0c9c341175506463c981630be61d5457486cf068210ec416882f10a6228c39f86f50e0a1a8c1f741638cf20182068c0612c7204c4068406fa33e064c000806f00c22d240b18951032206ce19f85fd0a56553444288a315d21b3cb164163832601bc0008b4902e2058a0cec67906822474633416383260184037800116921e4c21481631686044429483412ef6107c4bb4163832610a400080610a26058c43f885b036e10bc574936d041d064e037919f032503e607c8b4e8327320c59e804903231e4c214406f80c20644037919f12a210a40c981c5157e514c0864193a33e0644214806f12a2018400081c514f601c429689690b0215f4910929f107d0436038852d0cf20d0c37c88a711424544425885312aa28945c285eb27b501be8cf819100c210a4400806f130a31f423386790a2a06dc21797b12362083c36780ef2bde303c63d8331066e043435e855c80df5ec440080011686145433c89150d9e57bc5a091750a6e04343c789112bda1af4387956d00de4b320c8c5fd2f4505d6012868709e60caa0b8c9e30ded05be36b85130d32056444e85b110b61c1a07ec11509fd03c619e802480ef1aac170406f8d460c12030c06f121201840c98077118a03f4000919f175a273a037c06100ee23140c9852f01fa48fcab4406180c203f400080f102e1018607e8001121205bc59f87930ec245745af8a7f00c201bc5ad85eb086105be07e800102de05c63c98b5e82df03f4210800100c21d3c3ef826b10562d5c8cb8531154a1b345ad407780ee05d2078d45101f901de03b879301fa03c4088816e81e303f403b81710f26064c00086f7266a29fc59f842101e24c4203bc1fb01fa00045af807710021e52078c19301fa00043aa81fb02460df40ad852310d2263407882b7021a003a0b8c793032603f40008755124205c41be815b0bea1f3c2c5822882e31e4c0c980fd00021d540b886a30d922d6ca19888b106603f40008341087210845f18b3e82e31e4c0c980fd0682514ca6e40fd82e2231407e8acd03c205d6036890881fb05c446280fd169609fc6538191193e06745d88801122e05d465185470bd606cc3398c7882eb2d2c0ba827f245e329a0cecb4b0322327c13f8ca702e2231407e899b0f4a245c0ce8ca3173631e49038c4f0ec60da4321842b2e6613b40f585172dc216f20cecb4b034209fc9118ca683232d2c13f8ca70bd205c446280fd0bda14dc0ce890903ba0644651859b02ea07cc8ff8447189e06fc26a8365016a038432d8283083e1aa463c41bf82ea17a42488917020e06fa0c8c19d12122d2c07e827f194e16a45cd8c7903ea06449038c4e83eb06744848b4b04fe329c07e9207189e05c446285a90a8e17b44cd8761256a188c1b4856b08560d3a0f9c19d121206845e08b4a833b05c446280fd04fe329c5a591751946139c73e8c7882e303f40b88793194d05c60ce8bb11696078456681712892328a0b8cb4b033a2ec40f08acd044e313c0b88be318f105c607e85a90bd6151c5a5819d176207845668227189e266c9dd9631193e216c0c893dd03e65bfc3829355119a232c3e288a3036e2f3c0b890c5122e0fa4281820883e703f45a5819d176207845668227189e4eec64f93dd0b5206442a38123133606dc5e78557182a19ac77f85030a2e24aa0f0c1c501f9067613f820103c2328c2a380f5169607740fd812303e607340fe8c79033a5ccc18080f683e709fc5a58ca70bd2078465180f503ba03f43f587ef22da465c43081f5248607cc05a8c9f02ca5bfc382876d0ed616dc3518bf1122e0afca18427f8f2603f2100cb4b01ea2b349cd87ef0f86078465180fd03f6048c36685090b524e340618c9f14e2047407b41e181ea2d2c0f08acd0b364e6c0ba87ed23e24ada0f0c0fd0f2616645a581dd194e47fc3878c4f03be4a2c63c41dfa6a2073207ec19316961e540ef80fd00be4a2c65190b3189d03f607e890903262d2c566808115d603d452b41df9696064c07e890910f621fc63c90e3039a01b4462419385ee32920b7c9fd00022d741be956880ef5e8c030c00100c2242403b81c514fd02662e5975e80ef00045ad806f800201bc4ba8b3e80df2f8cae7891e80c301840008a7f038a2422030c001122e24240308b5700de232c355850f0c2d01be0008b570bd6151c24595e3167d01868ba88c5243e45d44628767037616a42f5854710a647c44f08025036e10bc77f83cd079e0f4413a94cd21f206f4976402580c20d040378001032601dc15d842501322814040816f004a07842888b1900be5d6458a416f80de064c03080010b3e4a2c3ca8b0900be2c54081c3c5116d026603b80610576109403780010682) (ReplayFast.packedGroup 6 0x3343d8806d041a12aa105c0470cae3ce410542158f2a006c17086ad0d5e08542f6853709b21f8c06283048097006c133801b05c21ab4357823b042a08a4407872f05120e6c025824504b61232122c7a9015e1ec4122825b8a6e1e52122c8ad0f1e0cca025c72f04520a2400d804a847708ec40780470e524fea11dc01b04cd03361d682d3073d006e11d825b0036193c06682291026096c3978271050a0c6a066c25d04b60334327822908b2003c122828904d703e4030425d819a5f14272824284b7033432781690f02151c47740cd8476193c44b846108b6001426184cd097607240308453001e0b1c23d884f019a164a124c70f0261090ea8d822884770104267864f08c6233c07580a3014e5f1444a850b251908e6659800116d5031e0638a9284530cdc0dc421d8bea0fba10ac94d0ae9084e33d802484230d541f88479085904962fa812507dd082e3aa83ee84130aa4156847907f9012e1828285009503b607684d0840b0c1c32680788297145c28341278296049c017417981ee0c8c0bc420380da2762100c18507a623641b5968c83eb090c4e283f483e70b043ba908883cb0a441898475080107562e18060831306c4369405586ba5d24012833101c2018402a81890cfa2d4c36786d70a5216745a788690a7a2d5423285db2a9e4ddc44186a325fe1a220c4c06100aa2d4c0b78159169e176c4348b548303018414a80f98cf20ab2062c6cd112d027e1918dbc80f30c1cb3f82fc80cf48b4993404f8ef200a41599684805f019c0f98a61054e2884506802f147e481c04f81d52e661c440278a2f06ba19ec19e83132a960c2a027c067005e09d450680f903e629841538a21147e481c04f81d500f210ac1b681af11be0f5487e804f018a0c5a017c06703e6298407c8a0d054e237c0f280790ec20da4321973308560db40c385c5056207d496a83d10fd25bcc2c4858f08ae062408b860b0dba00bc86181812c7629620fac067145e0d7433d833d255d079607c806703ca027c1538a21141a07cc5308a4b1cfa2e6c01741e583e6019c94581d480cf019c0f2809e80cf03e43c98067038a25120f9c79301f303e44a281f3013e07d400082db24de25420fac25b03e707cc5068a5f01f2251443d887f1106438c0fa8a4b084e2c7c2c094d300c107d60f98a0d14be4a2c51f879521660b9a0f9c001142e03e44a2806127a2222c419888325fe214c44090b110fe438c00080670cf21d5402f802f0bae5a241ab928b07a6254421a8423232a2844af885812f8615ba0f2c1e512a200040dd82db01320004bd08a0283cb49bc4a2842f08420d820f0cbb500022bfa0edc1af085611ac1ea83731e2a458c87e8371055d075e42d850d020e527c9b58e6309c107060dd8080837f1aa4b998763037e070c8e48024837f190c3ca85c50b521594030419195020004567417b84ba0a74012417586de061a0b8c21d0ad644e20b3c547112d03265a1800118f902a60ee85dd040a07f42b9857f28ae180204bd62b210e1e2c34b80a918510156109806100aa17b42f581d71699015604a80c900aa29f42d6876700c2025c0b38b4d0d5658ec5a88a0d0a5a19e44ff86fb2ea222820b3c061141a14b433c809515f2246c07a89ff023f124429885ad02ea06bc04a816707aa05c478a811f2dae4c6a0b8c491035e35448038e5525520fa4180951b29e205ec056846f0a061afc350823b0609059e343835d200d025e04b8a0c80ab0184506852d15f206ec038848f169e01543b380610cf22d34355963b16a207046b8967d1ae503260b3809580c2032407c8099012a2d5433c8171169e14544c086d7054e57bc5a697b122ea2f3ca7189d1037a2684396907e82e3026404a816b14fa03e40308801054e14b4038817100aa2d320bac78f0f1a0f9a0b8c099012a0184153852d13fe05ac53e80c916aa03e433c86ab2c761bec5a8831d114105ae0e280f8812b03e4064809902ea02540e28ad6812b03e4064809902ea01bc0308095195e14840b582a7113601c465c85eb04061f044a9951282d7032404c817501f20184400812b02e24d740b54095836e03e4064817500c202544008537025610bcbd8879b05e2064a04ac1bb01f2032404c80610cf201ac15380710a5a10bc5e78d6f012a254c8c5417582ea04c4037874f071601820bac8ab01f105c621781b702e1015629880550491026607c81c50002026421780f900c219e40c8809f0a5a0d445e7829106562e340ba4191836e0004400820f1506566c07784670a2a0d04607409980de01849438099085e06dc037819101f21d3c00080610cf2024c1978a13005e1084b0e85a90bd64f1420a4099885e06dc03781910e9e000407c806110025ec4a7180990b52182433c8193065e2da20c9c6790a2a0caa0c8c00101f203240378061036e10bc0e28a890322286440097b1041e294409541918842270a0b8c0992f6104b611982a281fb3ca476740f98f2a03263c98ae90d9e04b403086790eaa01bc07e80c702e20df407c846713020a9c0648025067a100a064c6cf07b610bc17f81b7041e03242a280ef181e0cc419b80dd046a0bf20b8c793025a2ba421780610cf201bc1ed86d90db605c40c88193089625dc27a8f24832710bc0db8111041d06465c687512dae11120b8c12d0f2603f40638ae90d9e10bc0db80610cf2))) (q (ReplayFast.packedGroup 6 0xbc04a800114022e54b9986cf0db6039c25585ed0a620184aed852d0cf227649e2832a81cf586cbb39382818700bc03580950002030c5d1928b15265ccc367810d00c1030e073928b01ce00bc07a80bf00d617a400089850686047463d80c30a4e1aac9c687bf27c604ac480411d805e17b40b180610a5a047a073c0bf005e00040738107157d039e04a802f01ea07741b480d9023a030c07382cb07a21fa40b292590fba438c3a140e7805e00941ae833b1c4a039c6e3411d8322041e872806081b329c42c3858903fe430a065c1dd1ace475c2b99392817f025408e800113d203da052c3cd079e0f4c1bc404982b602fc02480a501b212ac065806081b3137c08389d1037a02fc05281570f2a0124000801d0eaa1b04070821d0e0a064c549805f02621ccc16787d7088e009406c890a83271c142ee80490002197c8398b94820f1b5c1d440bf812a055c05f84df00020a6a05fc19300d6007436b815709be0004b9981bd13a2467c5dc81dd020e0204945805f18ae04c439985e3252e07c44338cad017e398ca06419382ae5e8a0c1c00105d612aa0abc18300d6055c0c6d75d00c1060e0ab850f0dae17bc030846727ee19e442f92ff0f5a04c42d4975082af055c36b84df00c214544c0802f0a6e064ca7183c683034a2c63d415782ae056e017898100c1055e04a806d0955022e045802e829f58ec09241378dae57bc092412b8bd600042348711030504963c9806a823358ec03040eb8e0a1c3c03580e5803a0cd206fc2dd05da003a06cc33d0a6607840b7806081971b5c4e040a58a321b5c05240bda8f62214451802f06864a1403040a9a42604c42f187930eaa000421480491746423443f90e301521e4420f8b1f0b02273403040a98eae1e4c21480a9242604c4846887f1102000400e87550ade31ec8588049011a2e8c4c285e303ae03241e98517047e02ee275806081531b3c00080491746261439387210a2e032428c80a5820e02a2051c01d0a1613e41f740a181ca0b82047c14f005d00fe7808f030dbe3c1201ac02507b25a6a00ec0cb007e023c00e80a5003600d440b401d807e032c162801b006a00743aa9089102d00fe10580cb017a51ac00d8035005e032c00e80a30bce003c26584cf097e00fc3de858b0142140403080bb068e0afc1c140bb8b9617246968d2f08ea2352051c0352f81012e03080a30176012c6cd40bb88ea11ec6cc40a381460182053c40907120b3420040a3a00e367423b8ffe806b00d4140803502ae028c06580ba814700d40ab80cb01b2028c08d80a7024a0e9c0c740a7806a0a02051c1570196037c01a80d9014e028c09240a782ae00d4065801d04320e3440783ef0232051400d40a38fb6046a01ac157006a03640e4803502ae1aec06c801b02b6003ca219477032a18542a6877b076e1b1a01ac157003600d407583df03021944a2180cb0f7a0654ab0812b0146029c46088d1026e056c00e87750ef64224946858d2c66062427b82028303032c00e81f282b7179c46741578196023c065801d031a02f2095c08b11d9032e00d81812e9102260448ca8817f14642878cac81330c4c0658432803b17d400e85ef00c2056c29080b2803b026405a878104ce007405f801b02920d6205fc099016a02fa00ec781013202d400e856d00360a1cba440bbaa76046a04cc5f501325f0405d80bf8f02023a05dd51b0133095c04c814700b9026612b8781023617d4a9d828080d71e5404a8099000201ac435802e80d7025405f8099000203d4091806b02ae01844a990e50a5a19e456b928b190621f405d8caf025617b408f409996aa08a404c812b16aa085401783510a3a10945aa931f250108560368095017d026610a802f046202645aa423180da02fa10ad74b16e62d5410a8229813202fa10acb5506a2048c0fd96fd084a03d454485ad14e22d9c29382152c2a2d2210ad7330856249a108c063170108362d48a552d5d06561459442801711ac00541798546098c01240c7818e04e60008a72808701b402140cf97161e52066c3ed078e0c9c13c407b8bae4e42034c4732019012e7fe8479200d006e00d8229009601a4a27807a80d308a402580cf143e01a414086450199033e114951b019e08a4025946b07520b840a386e100b9033e1d482292a36012c114813902f101ee47e81d4809708a4ba4804b00f6006c06781d5032a5f14105c781031b0d6c47740cf809601ec114824303921f4c34a818d0036214440c827d0f02240c66a80cf05724ad20cac6950036131c030821101d9063603d8229226e012e12b804b09310336409800f11f501ee133804b809601a6030801b0411012e025818d0451012e154804b003601a411482e103aa082403d83f307ea546c0a086df080e0c941f5878f080901eea8d81230282033422888270f6606540cf823104c201ea0cac451104e1eccb4782552e9103360ca8433087a1b7c19283ad0f1e1042034c0690451012e11482712e91006e121801b0452012c0208147019a1b34062820b0c9257f425e8a1a819b08a4025814700360334a27848d143e0a02066c0cd0f29082e170848d143e15dc3758578819b08a4025814700361d54066820b0ad2003c3d497330569082e0209374819b010410e83ef0be61172025c01b05c21abc025821504160c143aa821d07de17cc8e084d30dbe) (q (ReplayFast.packedGroup 6 0x30e00e80e10185054e088818882a30424259808b004a0184042808102a210a45f786cd0bde1174035815318fe1c6c22487310815054e0008b450e36597a0a8c0610102147c02e41098212048e0068b3c821300b408481232f4201b2091c00101160094030807f010a018c016842907a6048c00f836b030a0ecc111931304022d14125908d0cfe220c401826c8247022c012833900c2022c0128429024600049898b45211a220c97f85d70b3a018c982811f0a5219f40ac84831d9e1b3c23285050191048e086812b0216032419c8ee4821306bc03f808504560624084801e8123048c048414d824614ea0a5c1230a810526091853e828f048c1ae402f82aa00ba0a2c14d005d050e0a8802e8283054c01740e181c200ba09fc537005d04f6299802e827714d40174139827600ba099c141005d04c60a3802e825704fc017411f829200ba08ec143005d045e0a2802e82270d4c017410f821e00ba088c111005d0426084802e81af035c01740dd81ba00ba03fc07f005d0216042802e8217042c017410d827a00ba083c5e527c5010e02184a481ef0cf40b7406587aa019207ac01d042d03ae10f81c2804f098401340e7803a05a206cc6350659034600e890a819700742b840c7803a23ea061c0972a0502fe00e8850817b007436240bb803a5f12056c01d049902a600e88f0812f0074360408d82722a4a040cc7b00022d0203dcabf000229ea036c9b5174501265688001150500de4c18001122500b61f08984804311041bb400d810200040168095001a2e54024803700422ee45d18b9300be2a4a024c021003a00040168095127a01240f0875b28b601b2010c02d012a2764000802d012a00345ca817f006e56e45dc400d800200dc04a802d177200340638021011a01ec5bc89d880f700dc01680810be6151c000809500421d5c00e800d018e2ee42ee804903c224f403087d5004a1d5412686270d92145c12886a313ae0c3c8bc406d849a145cb99402181021d5c00e8037000202540168bb9001a031c49e804903c2190cb99865f0bbe13c2006c09500024a2c0168ba3006e2ee498989d9001a42a4035400d806e00b404a931313b200045dc908d110242c42ca83d3035e177400e800d004201b4072839d11b101b60068095005a000401b8bb90bba06bc1e9931313b21654846888121620074010806d0176060a036c75725160e6446c402187260f2c1198ac7004a336419e867b004234c2006c757003a00b404a931313b20f4c000893d006e2ee402481e10b0e0184006958506d6173c1db88dd02961c14a78894300da060a006c0610b0a1d5400e8037005a025498989d900022ee4846888121624a2c1e9804903c20034002823d03da13ac6198182801b16140168001012a01240f08755006e4c4c4ec8bb925160f4c00681ed186601ec0c1400d805a000404a804903c2007498989d907a624f401b8bb9001a01ec0c180e500da1a849fd885680f70184846888325fe2204858843480db0074434402d80f600dc0748037000200b40ee8cb700da48a462b406d806e0254036802f000200b465b85e3012e01ec1e9928b0852044c0e687eb0fde42c43e18c21195a03ac2ac844b02ca04ca04bc5a300c100b60168081806e1e52016c01d005a0204017886900f6017c098887b02c642cc43f90e3012e109c58f858114dd025e43d88851146007400080970a4602a425997330d9e1be4198833d03b60092054d28b0151025e0c08c50810300dc09180f50b3e21ec43f90e31cd2107c56086cf017901ee0008081005e01ec43d832910fe221487188a3039a2afcb99879d0d9e58b4030407b806e02040178001020e2b52016c0370f2a00dc02482390002025c568805f1962423443f90e3110242c405680c9084e2c7c0d381dd22da06942c0857f110a228c44192ff0b2a150c2ee89a9135a17ec05f956b00f62234016863d01d61c244f98ca90942129c3e487532eb619c436a86f2817f1654030837d054902b6024800100be32c4945929718a5025e0248037047202540008aeb038227a201bc037012a0124000879300d602b40f080bf15a2025c03680c2817f00dc04a804903c2109c0008863173632c2056c26b0cde02b43c9806b006e02fc09888c7019502fe04a8001017d032e2f585a9288a29c4adb40bf9cfa1c3c05f40c383be00ba05fca9303be12a401740ad8f2601ac01b816320a2025e0958248806f1e4c04a8001006e025c05f80ad174614d4035809500021b3406c82770232276205fc097006e012400080c9017e2b442d6955f07a6423c65487a3004a0184658867d0e6902fe0248001135601ac2159733037a06fca248cb0812f025c056c06d006d025e01b8095009200040f08b95012e557cb6d80d10955025e0008b9500d6089c549403780d60254000802f017e030c056809717462e545498173070e09d421581970e9248cc01b84fb0bd616a408b94c30a35025e00b802f0196025cb9980e68197041c3c34097805e03d404a80cb240e5f3c1ad80f7026206442d4809681cf00042599207157d02b606180bf005e01ac04a8001035e16b40738ba3096603d40658c7f04ea17acb0e90c5278a01840568679033d039e06180bf00d6039c035802f068603d4b9986cf00c207742d186792c5a227445090e310a607f42c0899d0e7a04ac09840e78b5a) (ReplayFast.packedGroup 6 0x948838055002200a40fb855b08b21a1c0b8824101060f62014c0250e0a5c7445e88330d3e0884ba184ec801f003c072802900622aacb4b803700c1003e014800f003a0394382803105c617d404b9665148e12442e7812915560b6402d850900c203fc09381af267e5a12018c029012e00c401e8147060d00f6014800f003a0b74048403180620394007805b0bea025c00e80e107c6136c34f842b09d900c602d800d0886247a014c0e500520074007803d05ba044c3c98030807b00f4014c00d0052247c02d8442807b17d402d80e50052025c183801d0af6036c25c803d0ee65a8c2e983d52a8500f60068773123e005c18a96a30ba6034c01e9542806317d404b814907c650b2014c00f003a0b8c07d85f501ca1dcc1b182d9007e016c0938031096e1a7c103802880630394007801d05c600c4030803f0a121c1416c813f027a03fc09380fb0bea1dcc1b1805b21e2048402b85ab2d96019207fc6790b4617d404b873f116222e445d885b2192474c0ab846708fa111c26d848702a900fe03080e5215630f49124031801e007416c80fe801f039401f8061001e17d404b801d00625a5cb598aab220e137426d8491006e052409980250cfa1954123800303ee1a1c1298436806f009433e8609254e429a018c793001e195401f801d046a1184082803100b6025c01b818f2a7204e2082c1050bea025c26d8491029100fe007803f0d0e0a340c7403f81ca1c7c030800f00b600fc51a967b004904e63c78f30820b025c00e80e102260c0a01fc00f012e00dc3c78f31050a00fa07dc5f5012e171c0b384da80b7018407287930bea025c00e801701f604142e585cf02c243bc0f583ff07f2004452396650a9215ac127805b0b220a142378139060504163aa80e50f2614240a08105251a017c0ac414181ca1bfc3c9801d296607dc86f867905e6004438e842d028103ee07286ff0f2614242fa85850ee6054439985ab01f605847f78c3302b3121c38286790e7e22c445d885b23a605540abc239264e01220aac4672591054e00686cf02a503ee00680e50dfe0544399855b0ee6161438285090bea43bc07d8aaf186619e4b99873f0d9e22c445c885b1146054e37c8a3d068903ee07290ef0f261bfc0a887330ab61dcc2c385f5012e007400b85cf07fe0fe426d801101c2038c3509665049e43f414595390eca054cb85941301f5054e27a814882a303943c987730b0a1bfc00e860f0c221954008871d028205841ff90ee828317d461984e90dba0fdc56041398292038209bc43f062104b600e82c3222e16d2095c491265e1afcaa984d482470094040c1470101044602e81098a5a0182081c5c10b9a0fba073c65101ce0b9207fc343037103f60068b5281e31a14331866126e103a634386810152044a068c00d16990326006891e81230094040c1b904aa03c203fd733000101b60c281a903a5014e0af81cb071e5ad201ccedd04aa3c0412f82691d72014c01c957d01fe3c1409583191c4d00e6ad782551e0209a401c825f1d72014c048403787ba061c000c001012a01b2000c123068200dc00084290b42068421288b680fb007407080d080f704fc07e404b81760b8201bc03700961b343c98061027e04ec03580812eba032201bc09500022444036879300d61784387800d167a06842d38037230205dc2128341247a49ccb8d882b105a16ec39c87372162465c429807d0ed21cfc35586a50cf20e8a025c00d167a0004049806080030004214804b00da1e4c03594510245012e03d8001038a10a2016c03b008a0742000c07b0002003459e802d0002003459e974b00be2444846888b10665d1c036402d83660182000c04b07a6000400d802d00fe044c096407f805a012c1e9969b004900b6343804b00fe062c0c28001003600b408988350466093c084813680ff000402583d3039d012e03f84290966012c0068b3d07aa009419c80e9168a040c052806c8207167c0068b3d084a040a052c1af246210bc0fc81e3079e029410781110e0103a603f80e8809712cc00680010096009409c807f085200040e781650fb1012e259807f001a000400d84290226012c0a08b4502a20204b2d806082a301fc0068b3d0852054409e8061033a03220a8c001005d0506000856280970004006804b0273158c5a2404b8002006c070807f085200342598141046a1ae411b854f2866443c441888b10a620cc025866f2d11012e0068b3d0682000400d80d7022600b4150804b049e04e400f81b1247a01b20a0c0010036044c259802d053205e41278251026e037406b801f06ea191c000868102f104de000801b0aa6049a084c0d7003d03f6070802e80ff0214040807f00c204ec09b80c880ff2fbc2f7806b00fe009404280810002048c00d9451022601b40a0811101de4304064407f810a0204000879300fd021609f87b880ff16b403f9573096501fe43a806a8003018c030810909660004284807f0102021409d80c908ce20fc4228793232e586c035408580fe0204000850901160094030806308521674b03888310a64bfc617407f8002022c012806100c604fc09e842901924f4433e80fc800305443dc81230002054408484b301160094030807f010a018c21481af031e072c33f81530192144c76787af21922d1445c92410e0a31c20a9c02d0922054c036945100d6)))) (q (q (ReplayFast.packedGroup 6 0x182c521913702161b6c3c5802f0f1e031c7f78009000e187408981ed02ea0094abe83d90481008601d802f0c15002e04a80a300c2014401b8045011e002c0278000801700c435f87611856002c010807305f20b941a44073a1c205ec1df817880171d841b680310d7e30ac01182fd21c205ec0bc93370cd22a5407592fd0016256c22c835e809f0f6c0278553004606d40ea834106122b1c01e8427081d0116051803700621afc0288061008a0bf401182f92f7e0d243c8800100e601ec01e842703ca104420a838101aa101203dc02306820792022c0a3015e00dc3ca81430bda028c05586cd025655da01bc0a300c2006c01b84d7060e01ec9e186570be2118201bc03705fa1ef433c80c0806f1a5407380bf006e0112028c0a3015e1e3c02840af803a025c01840518f1a018433c80a30f2a17b403d805109224dc426a858b08da193c057868105fa0304011407b8606076401840518f2a021403080a300a20cdc096851500fa07840248211003501463ca85ed0146014417e802309aa125403d40518d7e1e542f6878d014602c4028807b80f655dc0a140b1814612ec057854708c200ecad4808e815f0fec4eb40ad8cc25482053c4910185028e070801d00d61ab405182e10c8a02a434040a381c2028c08e801a8147038419b801d00d61ab403080a3099e19e480640a381c20cdc0f28060806300c426b40738cc20a3c34240458586029c23a845480830e940f7403588de043c280403180460c1a016c6d700f9001605c8d7702023d22001c061015e001401680030062117c22e8611057a1e543ad80ac8063000c0168072800719e401685090046111c001844f02421c14a0388830f2a003caa68031004a044c6db81a300ad00c633c85a30a125c7445c90c9033611f409e84670471000e01d8041000619e4022802d0a12008c0a580b1060e044c0128687006204dc3ca80c90eaa1b2405140318d0e010418383310cf2168c22387050ca600c4a03845b110600d403594d9093900d62ad803b0e524a9c01a40b1805a14e401d8041015e008c32782df0d2a116c02381270a8e17cc27a84ef158102be2d180050a12008c22380af00820c1417e86a3066219e437d88a71142212c42992f4815f374c10c830502621314aba40a388b6183c129952a800b00b401180051ba6028c06b8305016202bc3ca80730eaa4a3422e40a3800a00b40a580738f2a01cc0724045808a00b41f18120808b02dc05180451ba600b4011845d0a8e052c06b83052bce0d8a05bc0450982158422e40a387c601146e980a308e200b43ca40a3804601146e9802d0146052c2628305043e0af485186110d3a11842a3814924ae0574b86801f022a4d32051c0451ba6008c05184c50262117cac08218814701146e983e3005a008c182821f057a184430c862101461e52039c65327f6117c394800e805b1e4c0164071826a01f2018c6792a8e2e92016c06b004600c4016844f01a21aac170864f008f117c0208078805b011c018806b016e14c406886ab05c2193c36195591d2a0b7c22f803b00e619e4022803b000a000c07c8071007e00b451497150a960a4c3db40f9825e0ee4190831f04fa0892039c0250d0a19f403940b7808e00c404ec98100f9011e018806b088e04fc09d80d100fa119c36b8d7e806301ac2848023088e00c409f813b008e117c22d8041007601142f585a9095e0cc408980250cfa02743558ba72e05027633e80892e0e1b5c255840303a20642023c0230c9e192417086ab0112011c0898025037a19f46324047860e08647988117266e05ea018c50900d6011c223809d00764e8422f85eb0b52193c32982e123c21aac05b8031032102de0e5818e813b01ac023814d06a2159c04e82e10d5624940c88bc7035600b4226845d2aea4ccc08a851a813b159c035864f0d261b0c22f845b0d22000c0028041008a151c2f585d30a365bfca47870503a2079c0c880010bca472a023c023089e051c011844f0f420a4c07c403180e202da011c4470cae011c0949107004604e4018850900c2117c09f8531013a0d4416a8287050a35ac03889810091027601f807d0b4a01c4233809c8063031409c40158062005437886e90761008e09c90f3025204cc32b8047220e059c03084610cf21ee426184c5096a0504920806b01921c4404285ed04ea174c01181ad041a3cba011c21b0046157c1b1851b050e0c0a0a0c6790cae04cca0c8681055904e609487950267003c879407380e60c82094c233004a19ec34382ac824303943ca40c381861e52082c42b000100ae09f8794801b00340154103801a562a02ac00d00a903fe00681e881f70034ad040d5801a035206fc00d0689034e0068a52817b00344d04091801a566a041c00d123501f60068b4e80cb00345b4405b801a2dba02bc00d150d00fe0068a7c807b003457c40378c9e02f2018c01506561b9c1e3402f8b521182014c01300d5003e00780290022018433c852d065500a6008800f0d0e00a414980610a5a0662014c0110686003c030852d0521005e00e80de8023003c03e80970186040c38284470bea0074070932f0f26004403180170226009433d971d1172432403084810b46119c24285290471005e1838c3d21563f72008c00f003a0384017800d002e003c03e80970186040c3298493092a171c00e83310226) (q (ReplayFast.packedGroup 6 0xd048034095802602141954093801e01ac0248037009e002c03682e900f218b43278093010e0202022c8a723a60112049c5090e2201b417486a302c61bcc45391d301260d0400985e50089024e6fb900f1eaa19640818e4480a710fc0ea841d00a60dfc1c2400b801601a60358711006d002e17e80c900d2002c049806100ba021c08b804f0411024e005806d019201a4001864f00420d04805400b85fa01b40648069010e037401b806b001e002c048c0610a4214a402c8f410e1e006a042c52100c1020605e807b9e821e52034c2fd016a1a8c007806900c2004c293807b1082227c901407b8026149cae084ad170a111c7a0808080d3004c17e80b5006e01b4351806b001e0374030800b0a4201a442095c1170a30c47a0803f01fa1c6444288a30a4901a600985210bca2204022404f806e01ac02780638e220f440644045817a18147a080fc806f00dc022802500c61914146829300f1018e0b1800f0621011612a804f001e24ea01bc795006e00ac036800f008a023c06e800b00c60c2c164831108161bc45158417022e0b42022c045113e012400780610a4201ecb6b806880f702d43518521146e01b40018f41170a021c09d83c900c901a6007867920fd018e02288b318d901168cb86a30ed601aa01dc341202100ce1a083e51eb200cc802400f8e0a003c337806b0e7e22cc8cb803b008a0a3403d80b500d2018c351876a80d3023c29386ab020d018e01d800f008a0a3408d807b0c8e03743408085276a506490b8794808b1a1c007403b9112003e022800f00760f44007403b80765064b3b8029022602843ca8f3102761b72028c06b00ee004a022c00f0e0a0114035808f0d560f4401d802900a201ec61e8023068601a40304051811e1aac293833102c64b3c39f4045816a1c14035808f0a4e1aac08388b302c61cfa007c00f004a011402885be80ab000c3664051874e5a5c88380cf0e61003e1e0800f07a60efc1b38730801f1c1403580250cf61cfc4599197008a0f641d3879500a216a402a85bf078246f403f8009001e18241d7933680a3011401283d9074e16fc012867b078610b489c404580a20f641c880630e0a01ac012867b0e7e22cc45c88bb232e20148a880910d5617943b482e10e9e19340828044812319ec0098019069a169c137824b05ea071c038405183960f4c39880510f29023e04380128113053c030408782c6021a01ac03500e1021e04383510112009416a87a105260ab2044c2550245007600e801100d5021e084808181020172023c06b02fa1e4c02c4007800e011a042c00708bd0206003814a8097001c025407b800e081203cc00700f1010e003804280e7001c07f4071800e12aa036c0070175016600380b280ab001c0434051800e51d2027c007229901260038e94808b001cb2b403b800e534201bc0072ce500ae00396708043001caac401f800e1b0a00dc0070ced00660038190802f001c0444013800e0342008c0070176004a007c02b006d00061e980008017304c003c00700c214b402e800b004a0204003400b800e005c298806100160d0c007962d00222272007c02d01260242005c00b01920184007806b0cf21c4439f8017000e018429888b10023216c008807080170f5c00d84c90076238400b85ad001e002c07180db00da12c4079801e802f1e54007c00f0686001a007c7930036002c00784cb01b608cc264801708fe0084390837b0bce1d9c12a803b000e127c0a4851700320a7c320822f0ff61e9c17086b30d160ef200cd0011ea2400c116863b003100ee005800280730f6c0524001876a000201bc4ed000100d65f18000806325fc000402fa3760002015c36900010086393800e8037006c3ca800b0006025c69e8aa9074230cc00d8149000d006e03080070a620274008c0070f2601aca288981012a0782005c00704ca006c00887bd0015004602c8843060e16e4263869501d9002e00e806b000e01841a586ad0cf20084265900c800f002c003813f027a0184284802b003a004404b85f501c2000c06587050cf200c41988113004a00bcb8e88b1117222f442d88a31066054cba18ac080630c1c11983a700720092017c07d01ee03f2015c02b000d008606080e70131002e003813d00161a8c337813f0a12018404b806b015a00bc01080312a9e221445186f30dae037a018c34101f9008603586fb114e474caa782390dae0ef2005c00b0042044c3434021801603841838021000e04fc0088794804308cc343400b8cde001c09e8061027e142400e806b066e1ab437d889d114e216c8e9954f0472119c36b84e30b6247ba003c00b0042001c017c64501d1001e010800700160184017802d00fa015428a8113015254841e3402f8042025c035800700160cc4030802f0a52145411c8085012a01240f085a5084a06845de8113004a01d460e402f8042001c0058061005e044c054801b2a42043413d80cc805f009433e832a804301840058007004200bc02a80250cfa0cc419585290a2a08e40428095009207842d2807516fd00be089801d00510086005868702260a5400d40078016028c0038021052a03c4322864909ad0086003800b014600bc26b8649004100be003800b0c8a0086078801b0225001e00380a680131aa40004007801617b4051849109aa2fc43278021012a021401a8145018a) (ReplayFast.packedGroup 5 0x17648bf40138a420172008c009001f063403e400b8cfe1742004c0130012011c005800f003201bc01c83d5031d003e005800d00b20d040038067084201ba003c00700c1002e0058059001b0024092400b801601c42fe8043247e4c9a005c0710032002c0b6801a8017002402f806a80131d9c000c001031d0016302934b110500060008889000900063ca801d001e000402a8f4080030024035800f00021aac00d870f2e9d000600082e0801300040284005800200a40b18009000a000c19580170002001400180a080130014000800900165d2408d400b8002001400182e100160004035800f0d561bac0098311091a1e3c20a87110842109401a80c88017084c19540098e5e008a003c5210a520162002c00f000a001c035800500261aac000800f0a9e02f4799400780f62e12002c001001e00140038009010e01ac00881130e1e002c0068679006500360438011022600ea005c07700d50026003800f00d60094387893a800b0004007800500d60004008800b047e032417086ab046e003c2a780090e36549c0cb96cb092e102c1688311037655f402684188017021c035800f000e00241d280412d4a0324139871b0832102c168802706210026000800f0012009433d81f480130a1417084fd0dda07d2003c001001e001603582e10d5601ec00d4001800a000403682ef009e00dc0358711019208cc012867b069a0c4a002c03700d602f4000806d0046003c03d4001809e00dc024806d00d60024367800b0002000c327801f0d2a001c20e801500561c440a380250d9e18fc0028def013e043444c8d5d04b2379a002c103001a026c372810d11320012003c0010c9e01b400180070222044a00bc10902250006000806b00c600da000c0250f2a00dc0358711006e003c7a0806b00021c3c042801a800300dc027800b0042003c7a080d3069a1a8c035804500c204ec00b870f01920d3400d89352a3e000200bc6fb114e212c00b874700c9005e2cb8847081a005a022c0210016013c01b806d001e401c16f802b00a500860358087006e003c040400b80d2032433d83d10049002601b806b0e2200243278021001600ac03682df009e00dc035870d008a042408980250cf63f3c7be80791c350116036864f0042000c0b1907c8013002c198803700d6003c004808f010e149c9c185e50089014e0298f7901b20242004c00b009e0024036811305be01240ea810d2b0615443c78ec28013002c0368113004a0b7c027803700d6047c04985bf07820efc004867b0b65024e38880c881233f2c70b8f7900f3026c006400b809e00dc036806b001e002c17480790c9e024c0b180950122))) (q (q (ReplayFast.packedGroup 4 0xcebbd8004806349ec002402fadaa0012016d23d000900ae85d80088053250c0044027a87a0022011d3f5001100862248008803f1764004401b884a001200cc5f30b561fe400440138012004c03040178086017200ac341000900460438004801f5f8400440058012003c07e8011007a001403e802d05ad00160048011007a003c07e85230bb2001403f888f007e5e8c00a860500d60324440888300be0f4c85892ff00c210d45c2400580121b6c36c800f01fa148c2ec97a30c0a01ac440888321624bfc002805f170a005406483d3086a018200ac009001e5e8c035805f01fa148c2ec8605110242c40398060800b002400797a300d603f42918011007a1764302888323e221fc8718083007e4c94082801501924f2497c8b8502ca17cc0028060802b17dc07a84f1005d0046004800f01fa10bcbd881b7041e005436780ef2942005c03e400f8f2601ac0088061001200643c9806b0d5601bc01e800f0d9e1484b1d9203170a229c2a385a90d9a1f14018813b136200fa00cc1250012006408c8b848033002400786cf0f2601ac00c807d2bde0182007c0090f2601ac007807f0f2601ac00c800901122e1200cc0090d56012c2f286cd0a12018409d80030cf20d0c7a086fb0e0a227c8cb91bc802f002429184f500b9005600480fd0a46) (ReplayFast.packedGroup 3 0x3ec11c8027005a2192007c037001d000e006803900260184015802f004a00742d580030a12005400d80210066016a010c01d0022044c0108ee2805f004c284802f00620e54367807e806300b4454402b803a004c00185090022018400a801b0056229c45491d3109620ccaa68031004a06bc01a81131a56128a015c00100360054008803b108a21348588833006600c4012805f01165cc402d8165005500ee33c801500361be43678033006b000400e86790022017c0d7807f00b600bc0108035004a119408990bc807301840068057003e17fc01bc88b005b20cc01640099232002201ac7ad0011001600285d50011)) (q (ReplayFast.packedGroup 2 0x2c0304005803a000c08980250cf6005c08f8d7100ea0182001c0610012003402b93d1110a228c001808d0cf22ba436780048013000c006816b000201841d593d11106002400c89d880134f4444192ff003e003c012867f001215f44e6400f803a00a4382802302ca1d343cc80c88007000c00681fb001e) (ReplayFast.packedGroup 1 0x1a004400080150371000600e81130d0e0014000801d0006044c012867b0662169c3aa92ed000e1b3c37c88a71142212c42987450afa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41078 : (runProg 6 (evenMask 217) (s41078,get4 s41078 0) p41078).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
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
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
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
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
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
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6255 := (m.poolC false [15, 27] [46] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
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
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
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
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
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
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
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
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h28 h30 h56 h60 h64 h78 h80 h87 h91 h96 h100 h120 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u127 (R u107 (R u91 Z3044 91) 107) 127)
  have good : Claims4 f s41078 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3505,Z7669,(R u1 Z18 1)⟩,⟨(R Z748 u16 16),Z4749,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1513,(R Z5377 u96 96),Z1513,Z1513⟩,⟨(R Z2457 u16 16),(R Z6993 u28 28),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z173,Z3759,Z7837,Z173⟩,⟨Z1024,(R Z4913 u78 78),Z1024,Z1024⟩,⟨Z1861,(R Z5712 u96 96),Z1861,Z1861⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R Z7248 u28 28) u30 30),(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u23 Z317 23),Z4115,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1144,(R Z5067 u78 78),Z1144,Z1144⟩,⟨(R Z2044 u111 111),(R (R Z6234 u16 16) u80 80),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u113 Z2937 113),(R (R (R Z7357 u16 16) u28 28) u80 80),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z481,Z4463,Z481,Z481⟩,⟨Z1317,Z5202,Z1317,Z1317⟩,⟨(R u43 Z2224 43),Z6790,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u128 Z3198 128),(R Z7492 u30 30),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨Z35,Z3570,(R Z7700 u30 30),Z35⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4774 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u23 Z1574 23),Z5462,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u113 Z2515 113),(R (R Z7054 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3828,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1040,Z4937,Z1040,Z1040⟩,⟨Z1950,(R (R Z5754 u96 96) u100 100),Z1950,Z1950⟩,⟨Z2731,(R (R (R Z7297 u16 16) u28 28) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4154 u78 78) u100 100),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1162 23),(R (R Z5093 u78 78) u100 100),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u56 Z2061 56),Z6334,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2979,(R (R Z7378 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨(R u43 Z519 43),(R Z4557 u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1345,Z5245,Z1345,Z1345⟩,⟨(R u43 Z2249 43),(R Z6843 u28 28),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3325,Z7557,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,(R Z7757 u28 28),(R u65 Z68 65)⟩,⟨Z930,Z4830,Z930,Z930⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5598 u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2532 49),Z7104,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z261,Z3868,Z261,Z261⟩,⟨Z1096,(R Z5003 u100 100),Z1096,Z1096⟩,⟨Z1980,(R Z5791 u100 100),Z1980,Z1980⟩,⟨Z2780,(R (R Z7316 u16 16) u80 80),Z2780,Z2780⟩⟩,⟨⟨Z389,(R Z4220 u100 100),Z389,Z389⟩,⟨(R u56 (R u23 Z1210 23) 56),(R Z5140 u78 78),(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨(R (R Z2101 u100 100) u120 120),(R Z6578 u30 30),(R (R Z2101 u100 100) u120 120),(R (R Z2101 u100 100) u120 120)⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),Z7408,(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4592 u100 100),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u91 Z1391 91),(R Z5279 u100 100),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u109 Z2315 109),Z6913,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3394,(R Z7599 u30 30),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z139,Z3684,(R Z7784 u30 30),Z139⟩,⟨Z999,(R Z4866 u96 96),Z999,Z999⟩,⟨(R Z1781 u100 100),(R Z5620 u100 100),(R Z1781 u100 100),(R Z1781 u100 100)⟩,⟨(R u113 Z2602 113),(R (R Z7182 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z289,(R Z4012 u96 96),Z289,Z289⟩,⟨Z1126,(R Z5027 u100 100),Z1126,Z1126⟩,⟨Z2008,(R Z5994 u30 30),Z2008,Z2008⟩,⟨(R u56 Z2843 56),(R (R Z7335 u16 16) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4332 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1254,(R Z5165 u78 78),Z1254,Z1254⟩,⟨Z2199,(R Z6754 u28 28),Z2199,Z2199⟩,⟨(R u127 (R u109 Z3147 109) 127),(R Z7445 u28 28),(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩,⟨⟨(R u45 Z634 45),Z4673,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1487 u30 30),(R Z5318 u100 100),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u45 Z2335 45),Z6942,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3454,(R Z7648 u28 28),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3521,Z7674,(R u65 Z22 65)⟩,⟨(R (R Z772 u80 80) u111 111),(R Z4755 u78 78),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1517,(R Z5385 u100 100),Z1517,Z1517⟩,⟨(R u128 Z2478 128),(R Z6999 u28 28),(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨Z181,Z3763,Z181,Z181⟩,⟨Z1028,(R Z4919 u78 78),Z1028,Z1028⟩,⟨(R u45 Z1892 45),(R Z5720 u100 100),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),(R Z7253 u28 28),(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z328,(R Z4125 u78 78),Z328,Z328⟩,⟨(R u23 Z1149 23),(R Z5075 u78 78),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2049,(R (R Z6250 u16 16) u80 80),Z2049,Z2049⟩,⟨(R u60 Z2949 60),(R (R (R Z7362 u16 16) u30 30) u80 80),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z495,Z4528,Z495,Z495⟩,⟨(R (R Z1333 u28 28) u30 30),(R Z5213 u100 100),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u107 Z2230 107),(R Z6797 u30 30),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3209,(R Z7503 u30 30),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3614,(R (R Z7736 u28 28) u30 30),(R u1 Z40 1)⟩,⟨Z902,Z4779,Z902,Z902⟩,⟨(R u91 Z1610 91),(R Z5467 u96 96),(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u113 Z2519 113),(R (R (R Z7059 u16 16) u30 30) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3832,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1056 23),Z4947,(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨Z1964,(R Z5761 u96 96),Z1964,Z1964⟩,⟨(R u56 Z2747 56),(R (R Z7301 u16 16) u80 80),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z357,(R Z4164 u78 78),Z357,Z357⟩,⟨(R u23 Z1168 23),(R Z5097 u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u56 Z2066 56),(R Z6458 u30 30),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z2991,(R (R Z7386 u16 16) u80 80),Z2991,Z2991⟩⟩,⟨⟨(R u107 Z542 107),(R Z4561 u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1349,Z5261,Z1349,Z1349⟩,⟨(R u107 Z2269 107),(R Z6849 u30 30),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3337,Z7570,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z87,Z3656,(R Z7766 u28 28),Z87⟩,⟨Z934,Z4836,Z934,Z934⟩,⟨Z1742,Z5602,Z1742,Z1742⟩,⟨(R u113 Z2551 113),(R Z7135 u28 28),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z266,Z3876,Z266,Z266⟩,⟨Z1102,Z5007,Z1102,Z1102⟩,⟨Z1984,(R Z5800 u100 100),Z1984,Z1984⟩,⟨(R Z2784 u120 120),(R (R (R Z7322 u16 16) u28 28) u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z398,Z4231,Z398,Z398⟩,⟨(R u56 Z1216 56),(R Z5146 u78 78),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6590 u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3105,Z7418,Z3105,Z3105⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4616 u100 100),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R (R u91 Z1409 91) u123 123),Z5286,(R (R u91 Z1409 91) u123 123),(R (R u91 Z1409 91) u123 123)⟩,⟨(R u109 Z2323 109),(R (R Z6921 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3401,Z7614,Z3401,Z3401⟩⟩⟩,⟨⟨⟨Z151,Z3708,(R Z7789 u30 30),Z151⟩,⟨Z1008,Z4877,Z1008,Z1008⟩,⟨(R u43 Z1793 43),Z5627,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2614 113),(R Z7192 u28 28),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4052 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1131,Z5036,Z1131,Z1131⟩,⟨Z2021,Z6046,Z2021,Z2021⟩,⟨(R u56 Z2850 56),(R (R Z7339 u16 16) u80 80),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z463,Z4362,Z463,Z463⟩,⟨(R u91 Z1281 91),(R Z5172 u78 78),(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨Z2204,(R (R Z6767 u16 16) u80 80),Z2204,Z2204⟩,⟨(R Z3179 u64 64),(R Z7451 u28 28),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u109 Z663 109),Z4688,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1492,Z5325,Z1492,Z1492⟩,⟨(R u45 Z2339 45),Z6959,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3460,(R Z7653 u30 30),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3531,Z7680,(R u65 Z26 65)⟩,⟨(R Z776 u111 111),(R Z4760 u78 78),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1554,Z5406,Z1554,Z1554⟩,⟨(R u113 Z2507 113),(R Z7004 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3774,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1032,Z4926,Z1032,Z1032⟩,⟨(R u109 Z1918 109),Z5730,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2712 113),(R Z7263 u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z335,(R Z4140 u78 78),Z335,Z335⟩,⟨(R u23 Z1153 23),(R Z5080 u78 78),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2053,(R (R (R Z6257 u16 16) u30 30) u80 80),Z2053,Z2053⟩,⟨(R u60 Z2959 60),(R (R (R Z7366 u16 16) u30 30) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z505,Z4533,Z505,Z505⟩,⟨Z1337,Z5220,Z1337,Z1337⟩,⟨(R (R (R u107 Z2241 107) u111 111) u123 123),(R Z6809 u30 30),(R (R (R u107 Z2241 107) u111 111) u123 123),(R (R (R u107 Z2241 107) u111 111) u123 123)⟩,⟨(R u127 (R (R Z3263 u111 111) u123 123) 127),(R Z7526 u28 28),(R u127 (R (R Z3263 u111 111) u123 123) 127),(R u127 (R (R Z3263 u111 111) u123 123) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3618,(R Z7742 u28 28),(R u1 Z44 1)⟩,⟨Z908,Z4793,Z908,Z908⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R Z5474 u100 100),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u49 Z2524 49),(R (R Z7064 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3858,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1077,Z4961,Z1077,Z1077⟩,⟨Z1968,(R Z5768 u96 96),Z1968,Z1968⟩,⟨Z2754,(R (R Z7305 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨(R Z377 u16 16),(R Z4170 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1201,(R (R Z5118 u78 78) u100 100),Z1201,Z1201⟩,⟨Z2077,Z6474,Z2077,Z2077⟩,⟨(R Z2995 u124 124),(R (R Z7392 u16 16) u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4565 u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1353,(R (R Z5268 u96 96) u100 100),Z1353,Z1353⟩,⟨(R u45 Z2299 45),(R Z6854 u30 30),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3357,Z7584,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3671,(R Z7773 u30 30),(R u65 Z116 65)⟩,⟨(R u91 Z971 91),Z4853,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1754,(R Z5609 u96 96),Z1754,Z1754⟩,⟨(R u113 Z2555 113),(R Z7140 u30 30),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z270,Z3881,Z270,Z270⟩,⟨Z1111,(R Z5014 u96 96),Z1111,Z1111⟩,⟨Z1989,Z5818,Z1989,Z1989⟩,⟨(R u56 (R u23 Z2791 23) 56),(R (R Z7326 u16 16) u80 80),(R u56 (R u23 Z2791 23) 56),(R u56 (R u23 Z2791 23) 56)⟩⟩,⟨⟨(R Z403 u80 80),Z4235,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u56 Z1221 56),(R (R Z5151 u78 78) u96 96),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2173,Z6654,Z2173,Z2173⟩,⟨(R u45 Z3124 45),Z7427,(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨(R Z613 u80 80),Z4627,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u91 Z1441 91),Z5293,(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R u109 Z2327 109),(R (R Z6925 u16 16) u80 80),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3432,Z7628,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z159,Z3715,Z7803,Z159⟩,⟨Z1016,Z4892,Z1016,Z1016⟩,⟨(R u107 Z1830 107),Z5636,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u60 (R u56 Z2633 56) 60),Z7223,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R u23 Z303 23),(R Z4083 u96 96),(R u23 Z303 23),(R u23 Z303 23)⟩,⟨Z1135,(R Z5057 u78 78),Z1135,Z1135⟩,⟨Z2028,Z6070,Z2028,Z2028⟩,⟨(R u56 Z2859 56),(R (R (R Z7344 u16 16) u30 30) u80 80),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z470,(R Z4431 u96 96),Z470,Z470⟩,⟨(R u91 Z1292 91),(R Z5181 u78 78),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R u43 Z2213 43),(R (R Z6774 u16 16) u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7456 u30 30),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R Z693 u16 16),Z4738,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1497,Z5346,Z1497,Z1497⟩,⟨(R u109 Z2360 109),Z6967,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3465,(R Z7657 u30 30),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3560,(R Z7689 u28 28),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4766 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1568 u78 78) u96 96),Z5441,(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u113 Z2511 113),Z7027,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3817,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1036,Z4930,Z1036,Z1036⟩,⟨(R u109 Z1931 109),Z5738,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2719 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z348,(R (R Z4149 u78 78) u96 96),Z348,Z348⟩,⟨(R u23 Z1158 23),(R Z5086 u78 78),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u56 Z2057 56),(R (R Z6278 u16 16) u80 80),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨Z2963,(R (R Z7372 u16 16) u80 80),Z2963,Z2963⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4553 u96 96) u100 100),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1341,Z5239,Z1341,Z1341⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6822,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨Z3319,(R Z7533 u30 30),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3633,(R Z7750 u28 28),(R u65 Z64 65)⟩,⟨Z923,(R Z4804 u100 100),Z923,Z923⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5492,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2528 49),(R Z7097 u28 28),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z251,Z3862,Z251,Z251⟩,⟨(R Z1091 u87 87),Z4983,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1973,(R Z5777 u96 96),Z1973,Z1973⟩,⟨Z2770,(R (R (R Z7310 u16 16) u28 28) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z382,(R Z4184 u78 78),Z382,Z382⟩,⟨(R u23 Z1206 23),(R Z5122 u78 78),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R (R Z2096 u100 100) u120 120),(R Z6542 u28 28),(R (R Z2096 u100 100) u120 120),(R (R Z2096 u100 100) u120 120)⟩,⟨(R u60 (R u43 Z3007 43) 60),Z7399,(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R Z4570 u96 96),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1358,(R Z5272 u96 96),Z1358,Z1358⟩,⟨(R u45 Z2310 45),(R (R Z6885 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3375,(R Z7592 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3677,(R Z7779 u30 30),(R u65 Z126 65)⟩,⟨Z992,(R Z4860 u96 96),Z992,Z992⟩,⟨Z1775,(R Z5615 u96 96),Z1775,Z1775⟩,⟨Z2575,(R (R Z7175 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z277,Z4005,Z277,Z277⟩,⟨Z1122,(R Z5021 u100 100),Z1122,Z1122⟩,⟨Z1993,Z5841,Z1993,Z1993⟩,⟨(R u127 Z2827 127),(R (R Z7330 u16 16) u80 80),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨Z429,Z4288,Z429,Z429⟩,⟨(R (R Z1250 u87 87) u120 120),(R (R Z5158 u78 78) u100 100),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2178,(R Z6721 u28 28),Z2178,Z2178⟩,⟨(R u109 Z3139 109),Z7432,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z617 u80 80),Z4651,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1465 u96 96) u124 124),Z5305,(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,⟨(R u45 Z2331 45),Z6933,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3437,(R Z7644 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z163,Z3739,Z7825,Z163⟩,⟨Z1020,(R Z4908 u78 78),Z1020,Z1020⟩,⟨Z1853,(R (R Z5708 u96 96) u100 100),Z1853,Z1853⟩,⟨(R u60 (R u56 Z2645 56) 60),Z7234,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R u23 Z310 23),Z4100,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1140,(R (R Z5063 u78 78) u96 96),Z1140,Z1140⟩,⟨Z2035,Z6186,Z2035,Z2035⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R (R (R Z7353 u16 16) u28 28) u30 30) u80 80),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z475,Z4445,Z475,Z475⟩,⟨Z1305,Z5197,Z1305,Z1305⟩,⟨(R u43 Z2218 43),Z6781,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3189,Z7474,Z3189,Z3189⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4743,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1504,(R (R Z5373 u96 96) u100 100),Z1504,Z1504⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6978,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3495,Z7663,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3510,Z7670,(R u65 Z19 65)⟩,⟨(R Z749 u16 16),(R Z4751 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1514,(R Z5380 u96 96),Z1514,Z1514⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6994 u28 28),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z175,Z3760,Z7843,Z175⟩,⟨Z1025,(R Z4914 u78 78),Z1025,Z1025⟩,⟨Z1862,(R Z5715 u96 96),Z1862,Z1862⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z7249 u28 28),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z318,Z4116,Z318,Z318⟩,⟨Z1145,(R Z5068 u78 78),Z1145,Z1145⟩,⟨(R Z2046 u111 111),(R (R Z6238 u16 16) u80 80),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R Z2942 u123 123),(R (R (R Z7358 u16 16) u28 28) u80 80),(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩,⟨⟨Z483,(R Z4513 u96 96),Z483,Z483⟩,⟨Z1327,Z5203,Z1327,Z1327⟩,⟨(R u43 Z2225 43),Z6793,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u128 Z3199 128),Z7496,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3589,(R Z7703 u30 30),(R u1 Z36 1)⟩,⟨Z883,(R Z4775 u100 100),Z883,Z883⟩,⟨Z1575,(R (R Z5464 u96 96) u100 100),Z1575,Z1575⟩,⟨(R u113 Z2516 113),(R (R Z7055 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3829,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1041,(R Z4942 u96 96),Z1041,Z1041⟩,⟨Z1953,(R (R Z5755 u96 96) u100 100),Z1953,Z1953⟩,⟨Z2734,(R (R (R Z7298 u16 16) u30 30) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z353,(R (R Z4156 u78 78) u100 100),Z353,Z353⟩,⟨(R u23 Z1164 23),(R Z5094 u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u56 Z2063 56),(R Z6366 u30 30),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z2982,(R (R Z7379 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨(R u43 Z521 43),(R Z4558 u96 96),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1346,(R Z5258 u96 96),Z1346,Z1346⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z6844 u28 28),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3326,Z7558,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3652,(R Z7759 u28 28),(R u65 Z69 65)⟩,⟨Z931,Z4831,Z931,Z931⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5599 u100 100),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2548,(R Z7109 u30 30),Z2548,Z2548⟩⟩,⟨⟨Z262,Z3873,Z262,Z262⟩,⟨Z1098,Z5004,Z1098,Z1098⟩,⟨Z1981,(R Z5794 u100 100),Z1981,Z1981⟩,⟨(R Z2781 u120 120),(R (R Z7317 u16 16) u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z391,Z4228,Z391,Z391⟩,⟨(R u56 (R u23 Z1211 23) 56),(R Z5141 u78 78),(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6581 u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u60 (R Z3076 u28 28) 60),Z7411,(R u60 (R Z3076 u28 28) 60),(R u60 (R Z3076 u28 28) 60)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4596 u100 100),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u91 Z1394 91),(R Z5280 u100 100),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u109 Z2316 109),(R (R Z6917 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3395,(R Z7600 u30 30),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z141,Z3686,(R Z7785 u30 30),Z141⟩,⟨Z1001,(R Z4868 u100 100),Z1001,Z1001⟩,⟨Z1782,(R Z5623 u100 100),Z1782,Z1782⟩,⟨(R u113 Z2604 113),(R (R Z7183 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z292,Z4025,Z292,Z292⟩,⟨Z1127,Z5029,Z1127,Z1127⟩,⟨Z2017,Z6014,Z2017,Z2017⟩,⟨(R u56 Z2844 56),(R (R Z7336 u16 16) u80 80),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z455,Z4340,Z455,Z455⟩,⟨Z1260,(R Z5166 u78 78),Z1260,Z1260⟩,⟨Z2201,(R (R Z6764 u16 16) u80 80),Z2201,Z2201⟩,⟨(R u109 Z3150 109),(R Z7447 u28 28),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u109 Z657 109),Z4674,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1488 u30 30),Z5319,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u45 Z2336 45),(R Z6949 u28 28),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3455,(R Z7649 u28 28),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3524,Z7675,(R u65 Z23 65)⟩,⟨(R (R Z773 u80 80) u111 111),(R Z4757 u78 78),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1518,(R Z5388 u100 100),Z1518,Z1518⟩,⟨(R (R Z2483 u80 80) u111 111),(R Z7001 u30 30),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨Z184,Z3764,Z184,Z184⟩,⟨Z1029,Z4921,Z1029,Z1029⟩,⟨(R u45 Z1899 45),(R Z5723 u100 100),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2682 49),(R Z7255 u28 28),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z330,(R Z4126 u78 78),Z330,Z330⟩,⟨(R u23 Z1150 23),(R Z5077 u78 78),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2050,(R (R (R Z6253 u16 16) u28 28) u80 80),Z2050,Z2050⟩,⟨(R u60 Z2950 60),(R (R (R Z7363 u16 16) u30 30) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z499,Z4529,Z499,Z499⟩,⟨Z1334,Z5214,Z1334,Z1334⟩,⟨(R u107 Z2232 107),Z6801,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u128 (R u127 Z3239 127) 128),Z7506,(R u128 (R u127 Z3239 127) 128),(R u128 (R u127 Z3239 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3615,(R (R Z7737 u28 28) u30 30),(R u1 Z41 1)⟩,⟨Z904,Z4782,Z904,Z904⟩,⟨(R u127 (R u91 Z1611 91) 127),(R Z5468 u96 96),(R u127 (R u91 Z1611 91) 127),(R u127 (R u91 Z1611 91) 127)⟩,⟨(R u113 Z2521 113),(R (R Z7060 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3847,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1057 23),Z4950,(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1965,(R Z5762 u96 96),Z1965,Z1965⟩,⟨(R u56 Z2748 56),(R (R Z7302 u16 16) u80 80),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z359,(R Z4166 u78 78),Z359,Z359⟩,⟨(R u23 Z1170 23),(R Z5100 u78 78),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨Z2067,Z6462,Z2067,Z2067⟩,⟨Z2992,(R (R Z7388 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨(R u107 Z545 107),(R Z4562 u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1350,Z5262,Z1350,Z1350⟩,⟨(R u107 Z2272 107),(R Z6850 u30 30),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3339,Z7573,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3658,(R Z7769 u30 30),(R u1 Z89 1)⟩,⟨Z936,(R Z4849 u96 96),Z936,Z936⟩,⟨Z1745,Z5603,Z1745,Z1745⟩,⟨(R u113 Z2552 113),(R Z7137 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z267,Z3877,Z267,Z267⟩,⟨Z1105,Z5010,Z1105,Z1105⟩,⟨Z1985,(R Z5802 u100 100),Z1985,Z1985⟩,⟨Z2785,(R (R (R Z7323 u16 16) u30 30) u80 80),Z2785,Z2785⟩⟩,⟨⟨(R Z400 u80 80),Z4232,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u56 Z1217 56),(R (R (R Z5148 u78 78) u96 96) u100 100),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6594 u30 30),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u45 Z3111 45),Z7419,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z605,Z4624,Z605,Z605⟩,⟨(R (R u91 Z1410 91) u123 123),Z5287,(R (R u91 Z1410 91) u123 123),(R (R u91 Z1410 91) u123 123)⟩,⟨(R u109 Z2324 109),(R (R (R Z6922 u16 16) u28 28) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3412,Z7618,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z152,Z3710,(R Z7791 u30 30),Z152⟩,⟨(R Z1011 u28 28),Z4878,(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨(R u43 Z1801 43),Z5630,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2617 113),(R Z7193 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z298 u78 78),Z4078,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1132,Z5040,Z1132,Z1132⟩,⟨Z2022,Z6058,Z2022,Z2022⟩,⟨(R u56 Z2852 56),(R (R Z7340 u16 16) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z465,Z4364,Z465,Z465⟩,⟨(R u91 Z1283 91),(R Z5173 u78 78),(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨Z2205,(R (R (R Z6769 u16 16) u28 28) u80 80),Z2205,Z2205⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7453 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4733 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1493,(R Z5342 u96 96),Z1493,Z1493⟩,⟨(R u109 Z2356 109),(R Z6961 u28 28),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3462,(R Z7654 u30 30),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3536,Z7682,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4761 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1563,(R Z5433 u96 96),Z1563,Z1563⟩,⟨(R u113 Z2508 113),(R Z7005 u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z191 u100 100),Z3776,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1033,(R Z4927 u96 96),Z1033,Z1033⟩,⟨(R u109 Z1924 109),Z5732,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2713 113),Z7281,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z341,(R Z4145 u78 78),Z341,Z341⟩,⟨(R u23 Z1154 23),(R Z5081 u78 78),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2054,(R (R (R Z6258 u16 16) u30 30) u80 80),Z2054,Z2054⟩,⟨(R u60 Z2960 60),(R (R (R Z7367 u16 16) u30 30) u80 80),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R Z506 u78 78),Z4535,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1338,Z5236,Z1338,Z1338⟩,⟨Z2242,Z6813,Z2242,Z2242⟩,⟨(R u128 (R u127 Z3293 127) 128),(R Z7527 u28 28),(R u128 (R u127 Z3293 127) 128),(R u128 (R u127 Z3293 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3619,(R Z7743 u28 28),(R u1 Z45 1)⟩,⟨Z920,Z4794,Z920,Z920⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R Z5475 u100 100),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u49 Z2525 49),(R (R Z7065 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z244,Z3859,Z244,Z244⟩,⟨Z1078,Z4964,Z1078,Z1078⟩,⟨Z1969,(R Z5769 u96 96),Z1969,Z1969⟩,⟨Z2759,(R (R Z7307 u16 16) u80 80),Z2759,Z2759⟩⟩,⟨⟨(R Z378 u16 16),(R Z4171 u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u23 Z1203 23),(R Z5119 u78 78),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2079,Z6486,Z2079,Z2079⟩,⟨(R Z2996 u124 124),(R (R Z7393 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R Z4566 u96 96),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1354,(R Z5269 u96 96),Z1354,Z1354⟩,⟨(R u45 Z2300 45),Z6869,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3359,(R (R Z7588 u28 28) u30 30),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3672,(R Z7774 u30 30),(R u65 Z117 65)⟩,⟨(R Z985 u87 87),Z4854,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1755,(R Z5610 u96 96),Z1755,Z1755⟩,⟨(R u113 Z2556 113),Z7147,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z272,(R Z3978 u78 78),Z272,Z272⟩,⟨Z1114,(R Z5015 u96 96),Z1114,Z1114⟩,⟨Z1990,Z5823,Z1990,Z1990⟩,⟨(R u56 Z2793 56),(R (R Z7327 u16 16) u80 80),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R Z404 u80 80),Z4236,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1239,(R (R Z5152 u78 78) u96 96),Z1239,Z1239⟩,⟨Z2175,Z6674,Z2175,Z2175⟩,⟨(R u45 Z3125 45),Z7428,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R Z614 u80 80),Z4628,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u91 Z1442 91),Z5296,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R (R u109 Z2328 109) u111 111),(R (R Z6927 u16 16) u80 80),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨Z3433,(R Z7633 u28 28),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z160,Z3722,Z7805,Z160⟩,⟨Z1017,(R Z4904 u78 78),Z1017,Z1017⟩,⟨(R Z1833 u100 100),Z5638,(R Z1833 u100 100),(R Z1833 u100 100)⟩,⟨(R u60 Z2637 60),(R Z7228 u28 28),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R u23 Z306 23),(R Z4084 u96 96),(R u23 Z306 23),(R u23 Z306 23)⟩,⟨Z1136,(R Z5058 u78 78),Z1136,Z1136⟩,⟨Z2029,Z6094,Z2029,Z2029⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7348 u16 16) u80 80),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z471,(R Z4432 u96 96),Z471,Z471⟩,⟨(R u91 Z1293 91),(R Z5185 u78 78),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u43 Z2214 43),(R (R Z6775 u16 16) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u128 Z3185 128),(R Z7457 u30 30),(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4740,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1498,Z5347,Z1498,Z1498⟩,⟨(R u109 Z2361 109),(R Z6972 u28 28),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3467,(R Z7658 u30 30),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3561,(R Z7690 u28 28),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4768,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1569 u78 78) u96 96),(R Z5454 u96 96),(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R u113 Z2512 113),Z7028,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3823,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1037,Z4931,Z1037,Z1037⟩,⟨(R u109 Z1936 109),Z5741,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2720 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4150 u78 78) u96 96),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1159 23),(R Z5089 u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2058,(R (R Z6286 u16 16) u80 80),Z2058,Z2058⟩,⟨Z2965,(R (R Z7373 u16 16) u80 80),Z2965,Z2965⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4554 u96 96) u100 100),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1342,Z5240,Z1342,Z1342⟩,⟨(R u43 Z2246 43),Z6823,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3321,(R Z7534 u30 30),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3635,(R Z7752 u28 28),(R u65 Z65 65)⟩,⟨Z924,Z4811,Z924,Z924⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),Z5494,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u49 Z2529 49),(R Z7098 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z255,Z3863,Z255,Z255⟩,⟨Z1093,Z4985,Z1093,Z1093⟩,⟨Z1975,(R Z5781 u96 96),Z1975,Z1975⟩,⟨Z2777,(R (R (R Z7311 u16 16) u30 30) u80 80),Z2777,Z2777⟩⟩,⟨⟨Z383,Z4212,Z383,Z383⟩,⟨(R u23 Z1207 23),(R Z5125 u78 78),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R (R Z2098 u100 100) u120 120),(R Z6554 u28 28),(R (R Z2098 u100 100) u120 120),(R (R Z2098 u100 100) u120 120)⟩,⟨(R u60 Z3066 60),(R Z7401 u28 28),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z565,(R Z4572 u96 96),Z565,Z565⟩,⟨Z1359,(R Z5275 u96 96),Z1359,Z1359⟩,⟨(R u45 Z2311 45),(R Z6892 u30 30),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3378,(R Z7593 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3680,(R Z7780 u30 30),(R u65 Z127 65)⟩,⟨Z993,(R Z4861 u96 96),Z993,Z993⟩,⟨(R Z1778 u100 100),(R Z5617 u100 100),(R Z1778 u100 100),(R Z1778 u100 100)⟩,⟨(R u49 Z2578 49),(R (R Z7177 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z283,Z4007,Z283,Z283⟩,⟨Z1123,(R Z5022 u100 100),Z1123,Z1123⟩,⟨Z1994,Z5855,Z1994,Z1994⟩,⟨(R u127 Z2830 127),(R (R Z7332 u16 16) u80 80),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4329 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R Z5159 u78 78) u100 100),(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R (R Z1251 u87 87) u96 96) u120 120)⟩,⟨Z2195,(R Z6722 u30 30),Z2195,Z2195⟩,⟨(R u109 Z3141 109),(R Z7434 u28 28),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z618,Z4652,Z618,Z618⟩,⟨Z1466,Z5314,Z1466,Z1466⟩,⟨(R u45 Z2332 45),Z6934,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3439,(R Z7645 u28 28),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z164,Z3741,Z7833,Z164⟩,⟨Z1021,(R Z4910 u78 78),Z1021,Z1021⟩,⟨Z1856,(R Z5709 u96 96),Z1856,Z1856⟩,⟨(R u60 (R u56 Z2646 56) 60),Z7236,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R u23 Z314 23),Z4102,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1141,(R (R Z5064 u78 78) u100 100),Z1141,Z1141⟩,⟨Z2038,(R Z6198 u30 30),Z2038,Z2038⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R (R Z7354 u16 16) u28 28) u80 80),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z476,Z4447,Z476,Z476⟩,⟨Z1307,(R Z5198 u96 96),Z1307,Z1307⟩,⟨(R u43 Z2219 43),(R Z6783 u28 28),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u128 Z3195 128),Z7479,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z724,Z4744,Z724,Z724⟩,⟨Z1506,(R Z5374 u96 96),Z1506,Z1506⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6982 u28 28),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3496,Z7665,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3512,Z7671,(R u65 Z20 65)⟩,⟨Z750,(R Z4752 u78 78),Z750,Z750⟩,⟨Z1515,(R Z5382 u100 100),Z1515,Z1515⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6996 u28 28),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z178,Z3761,Z178,Z178⟩,⟨Z1026,(R Z4915 u78 78),Z1026,Z1026⟩,⟨Z1863,(R Z5718 u100 100),Z1863,Z1863⟩,⟨(R (R Z2677 u100 100) u120 120),(R Z7250 u28 28),(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩⟩,⟨⟨(R u23 Z319 23),(R Z4122 u78 78),(R u23 Z319 23),(R u23 Z319 23)⟩,⟨Z1146,(R Z5071 u78 78),Z1146,Z1146⟩,⟨(R Z2047 u111 111),(R (R Z6242 u16 16) u80 80),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2946,(R (R (R Z7359 u16 16) u28 28) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z488,(R Z4514 u96 96),Z488,Z488⟩,⟨(R (R Z1329 u28 28) u30 30),Z5206,(R (R Z1329 u28 28) u30 30),(R (R Z1329 u28 28) u30 30)⟩,⟨(R u107 Z2226 107),Z6794,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u128 Z3200 128),Z7497,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3591,(R (R Z7733 u28 28) u30 30),(R u1 Z38 1)⟩,⟨Z894,Z4776,Z894,Z894⟩,⟨(R u23 Z1580 23),(R Z5465 u96 96),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u113 Z2517 113),(R (R Z7056 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3830,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1044 23),(R Z4943 u100 100),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1956,(R (R Z5756 u96 96) u100 100),Z1956,Z1956⟩,⟨(R u56 Z2736 56),(R (R Z7299 u16 16) u80 80),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z354,(R Z4158 u78 78),Z354,Z354⟩,⟨(R u23 Z1165 23),(R Z5095 u78 78),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2064,Z6386,Z2064,Z2064⟩,⟨Z2989,(R (R Z7383 u16 16) u80 80),Z2989,Z2989⟩⟩,⟨⟨(R u43 Z525 43),(R Z4559 u96 96),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1347,(R Z5259 u100 100),Z1347,Z1347⟩,⟨(R u43 Z2251 43),(R Z6846 u28 28),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3327,(R Z7568 u28 28),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3653,(R Z7761 u28 28),(R u65 Z70 65)⟩,⟨Z932,Z4832,Z932,Z932⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5600,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2549 113),Z7113,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z263,Z3874,Z263,Z263⟩,⟨Z1099,Z5005,Z1099,Z1099⟩,⟨Z1982,(R Z5796 u100 100),Z1982,Z1982⟩,⟨(R Z2782 u120 120),(R (R Z7320 u16 16) u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z392,Z4229,Z392,Z392⟩,⟨(R u56 Z1214 56),(R Z5142 u78 78),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6582 u30 30),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),(R Z7413 u28 28),(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩,⟨⟨(R Z589 u28 28),(R Z4600 u100 100),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u91 Z1397 91),(R Z5283 u100 100),(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u109 Z2317 109),(R (R Z6919 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3397,(R Z7601 u30 30),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z146,Z3688,(R Z7787 u30 30),Z146⟩,⟨Z1002,(R Z4871 u100 100),Z1002,Z1002⟩,⟨Z1784,Z5625,Z1784,Z1784⟩,⟨(R u113 Z2605 113),(R (R Z7184 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z294 u78 78),Z4027,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1128,Z5030,Z1128,Z1128⟩,⟨Z2018,Z6034,Z2018,Z2018⟩,⟨(R u56 Z2846 56),(R (R Z7337 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z459,Z4344,Z459,Z459⟩,⟨Z1273,(R Z5167 u78 78),Z1273,Z1273⟩,⟨Z2202,(R (R Z6765 u16 16) u80 80),Z2202,Z2202⟩,⟨(R u109 Z3151 109),(R Z7448 u28 28),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u109 Z659 109),Z4675,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1489 u30 30),Z5321,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2337 45),(R Z6950 u30 30),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3456,(R Z7650 u28 28),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3525,Z7678,(R u65 Z24 65)⟩,⟨(R (R Z774 u80 80) u111 111),(R (R Z4758 u78 78) u96 96),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1550,Z5391,Z1550,Z1550⟩,⟨(R u49 Z2505 49),(R Z7002 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z188,Z3765,Z188,Z188⟩,⟨Z1030,Z4922,Z1030,Z1030⟩,⟨(R u45 Z1904 45),Z5726,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2688 49),(R Z7259 u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z331,(R Z4130 u78 78),Z331,Z331⟩,⟨(R u23 Z1151 23),(R (R Z5078 u78 78) u96 96),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2051,(R (R (R Z6254 u16 16) u28 28) u80 80),Z2051,Z2051⟩,⟨(R u60 Z2957 60),(R (R (R Z7364 u16 16) u30 30) u80 80),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z500,Z4530,Z500,Z500⟩,⟨Z1335,Z5216,Z1335,Z1335⟩,⟨(R u107 Z2234 107),Z6803,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u128 (R u127 Z3241 127) 128),Z7507,(R u128 (R u127 Z3241 127) 128),(R u128 (R u127 Z3241 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3616,(R (R Z7739 u28 28) u30 30),(R u1 Z42 1)⟩,⟨Z905,Z4784,Z905,Z905⟩,⟨(R u127 Z1614 127),(R Z5471 u96 96),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨Z2522,(R (R Z7062 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z233 65),Z3848,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1067,(R Z4956 u96 96),Z1067,Z1067⟩,⟨Z1966,(R Z5763 u96 96),Z1966,Z1966⟩,⟨(R u56 Z2749 56),(R (R Z7303 u16 16) u80 80),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z365,(R Z4168 u78 78),Z365,Z365⟩,⟨(R u23 Z1172 23),(R Z5116 u78 78),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨(R u56 Z2068 56),Z6466,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R Z2993 u124 124),(R (R Z7389 u16 16) u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4563 u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1351,Z5263,Z1351,Z1351⟩,⟨(R u107 Z2275 107),(R Z6851 u30 30),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3351,Z7574,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3660,(R Z7770 u30 30),(R u1 Z91 1)⟩,⟨(R Z960 u27 27),(R Z4850 u100 100),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1746,Z5606,Z1746,Z1746⟩,⟨(R u113 Z2553 113),(R Z7138 u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z268,Z3878,Z268,Z268⟩,⟨Z1107,(R (R Z5012 u96 96) u100 100),Z1107,Z1107⟩,⟨Z1986,(R Z5805 u100 100),Z1986,Z1986⟩,⟨(R Z2786 u120 120),(R (R Z7324 u16 16) u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z401 u80 80),Z4233,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u56 Z1219 56),(R (R Z5149 u78 78) u96 96),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6605,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u45 Z3113 45),(R Z7424 u28 28),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z606,Z4625,Z606,Z606⟩,⟨(R (R u91 Z1411 91) u123 123),Z5290,(R (R u91 Z1411 91) u123 123),(R (R u91 Z1411 91) u123 123)⟩,⟨(R u109 Z2325 109),(R (R (R Z6923 u16 16) u30 30) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3417,Z7623,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z157,Z3712,(R Z7792 u30 30),Z157⟩,⟨(R Z1013 u28 28),Z4887,(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨(R u107 Z1827 107),Z5632,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2626 u123 123),(R Z7205 u28 28),(R Z2626 u123 123),(R Z2626 u123 123)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4081 u96 96),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1133,Z5042,Z1133,Z1133⟩,⟨Z2025,(R Z6062 u28 28),Z2025,Z2025⟩,⟨(R u56 Z2853 56),(R (R Z7341 u16 16) u80 80),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z466,(R Z4429 u96 96),Z466,Z466⟩,⟨(R u91 Z1284 91),(R Z5176 u78 78),(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨Z2206,(R (R (R Z6770 u16 16) u30 30) u80 80),Z2206,Z2206⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7454 u30 30),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R Z665 u78 78),Z4734,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1494,(R Z5343 u100 100),Z1494,Z1494⟩,⟨(R u109 Z2357 109),(R Z6962 u30 30),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3463,(R Z7655 u30 30),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3553,Z7683,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4762 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1566 u78 78) u96 96),(R Z5434 u100 100),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u113 Z2509 113),(R Z7006 u30 30),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z192 u100 100),Z3813,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1034,(R Z4928 u100 100),Z1034,Z1034⟩,⟨(R u109 Z1925 109),Z5733,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2714 113),Z7285,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z344,(R Z4146 u78 78),Z344,Z344⟩,⟨(R u23 Z1155 23),(R Z5082 u78 78),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u56 Z2055 56),(R (R Z6262 u16 16) u80 80),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u60 Z2961 60),(R (R (R Z7368 u16 16) u30 30) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R Z507 u78 78),Z4536,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1339,(R Z5237 u96 96),Z1339,Z1339⟩,⟨(R u43 Z2243 43),Z6814,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u128 (R (R (R Z3316 u96 96) u120 120) u124 124) 128),(R Z7531 u30 30),(R u128 (R (R (R Z3316 u96 96) u120 120) u124 124) 128),(R u128 (R (R (R Z3316 u96 96) u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,(R Z7744 u28 28),(R u65 Z62 65)⟩,⟨Z921,Z4797,Z921,Z921⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R Z5479 u100 100),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u49 Z2526 49),(R (R Z7066 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z247,Z3860,Z247,Z247⟩,⟨(R Z1089 u87 87),(R Z4981 u96 96),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1970,(R Z5772 u96 96),Z1970,Z1970⟩,⟨Z2768,(R (R Z7308 u16 16) u80 80),Z2768,Z2768⟩⟩,⟨⟨(R Z379 u16 16),(R Z4172 u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u23 Z1204 23),(R Z5120 u78 78),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2084,(R Z6498 u30 30),Z2084,Z2084⟩,⟨(R Z2998 u124 124),(R (R Z7395 u16 16) u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4567 u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1355,(R Z5270 u96 96),Z1355,Z1355⟩,⟨(R u45 Z2301 45),Z6874,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3372,(R Z7589 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3674,(R Z7776 u30 30),(R u65 Z118 65)⟩,⟨Z989,Z4857,Z989,Z989⟩,⟨Z1756,(R Z5611 u96 96),Z1756,Z1756⟩,⟨(R u113 Z2557 113),Z7158,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z273,(R Z3980 u78 78),Z273,Z273⟩,⟨(R Z1116 u30 30),(R Z5016 u96 96),(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨Z1991,Z5826,Z1991,Z1991⟩,⟨(R u56 (R u23 Z2794 23) 56),(R (R Z7328 u16 16) u80 80),(R u56 (R u23 Z2794 23) 56),(R u56 (R u23 Z2794 23) 56)⟩⟩,⟨⟨(R Z405 u80 80),Z4245,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R (R Z1248 u87 87) u96 96),(R (R Z5155 u78 78) u96 96),(R (R Z1248 u87 87) u96 96),(R (R Z1248 u87 87) u96 96)⟩,⟨Z2176,Z6694,Z2176,Z2176⟩,⟨(R u127 (R u109 Z3134 109) 127),Z7429,(R u127 (R u109 Z3134 109) 127),(R u127 (R u109 Z3134 109) 127)⟩⟩,⟨⟨Z615,Z4644,Z615,Z615⟩,⟨(R u91 Z1447 91),Z5298,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨Z2329,(R (R Z6928 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3434,Z7639,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z161,Z3733,Z7818,Z161⟩,⟨Z1018,(R Z4905 u78 78),Z1018,Z1018⟩,⟨Z1849,Z5641,Z1849,Z1849⟩,⟨(R u60 (R u56 Z2639 56) 60),(R Z7229 u30 30),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨(R u23 Z308 23),(R Z4088 u100 100),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1137,(R Z5060 u78 78),Z1137,Z1137⟩,⟨Z2032,(R Z6134 u30 30),Z2032,Z2032⟩,⟨(R (R u56 Z2862 56) u64 64),(R (R Z7349 u16 16) u80 80),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z472,(R Z4436 u100 100),Z472,Z472⟩,⟨(R u91 Z1296 91),Z5193,(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨(R u43 Z2216 43),Z6779,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u128 Z3186 128),(R Z7458 u30 30),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4741 u96 96),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1500,(R Z5363 u96 96),Z1500,Z1500⟩,⟨(R u109 Z2363 109),(R Z6973 u30 30),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3488,Z7661,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3564,(R Z7693 u28 28),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4771,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1571 u78 78) u96 96),(R Z5455 u100 100),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u113 Z2513 113),Z7032,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3826,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1038,Z4932,Z1038,Z1038⟩,⟨Z1939,Z5745,Z1939,Z1939⟩,⟨(R u113 Z2725 113),(R (R Z7295 u16 16) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4151 u78 78) u96 96),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1160 23),(R Z5091 u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u56 Z2059 56),Z6302,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z2971,(R (R Z7375 u16 16) u80 80),Z2971,Z2971⟩⟩,⟨⟨Z512,(R (R Z4555 u96 96) u100 100),Z512,Z512⟩,⟨Z1343,Z5241,Z1343,Z1343⟩,⟨(R u43 Z2247 43),Z6824,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3323,(R Z7537 u30 30),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3637,(R Z7754 u28 28),(R u65 Z66 65)⟩,⟨Z926,Z4827,Z926,Z926⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5497,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2530 49),Z7101,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z256,Z3864,Z256,Z256⟩,⟨(R Z1094 u87 87),Z4989,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1976,(R Z5789 u100 100),Z1976,Z1976⟩,⟨Z2778,(R (R Z7314 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨Z385,(R Z4214 u96 96),Z385,Z385⟩,⟨(R u56 (R u23 Z1208 23) 56),(R (R Z5138 u78 78) u96 96),(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨(R Z2099 u120 120),(R Z6562 u28 28),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7405,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z567,(R Z4582 u96 96),Z567,Z567⟩,⟨(R u91 Z1387 91),(R Z5277 u100 100),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u45 Z2312 45),Z6896,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3392,(R Z7595 u28 28),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3682,(R Z7782 u30 30),(R u65 Z128 65)⟩,⟨Z995,(R Z4862 u96 96),Z995,Z995⟩,⟨(R Z1779 u100 100),(R Z5618 u100 100),(R Z1779 u100 100),(R Z1779 u100 100)⟩,⟨(R u49 Z2579 49),(R (R (R Z7178 u16 16) u28 28) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z285,Z4008,Z285,Z285⟩,⟨Z1124,(R Z5023 u100 100),Z1124,Z1124⟩,⟨Z1995,(R (R Z5966 u16 16) u80 80),Z1995,Z1995⟩,⟨(R (R Z2836 u87 87) u120 120),(R (R (R Z7333 u16 16) u28 28) u80 80),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4330 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R Z1252 u87 87) u96 96) u120 120),(R (R Z5160 u78 78) u100 100),(R (R (R Z1252 u87 87) u96 96) u120 120),(R (R (R Z1252 u87 87) u96 96) u120 120)⟩,⟨Z2196,Z6726,Z2196,Z2196⟩,⟨(R u127 (R u109 Z3143 109) 127),(R Z7435 u30 30),(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨(R u45 Z622 45),Z4656,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1477,Z5316,Z1477,Z1477⟩,⟨(R u45 Z2333 45),(R Z6936 u28 28),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3451,(R Z7646 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z165,Z3756,Z7834,Z165⟩,⟨Z1022,(R (R Z4911 u78 78) u96 96),Z1022,Z1022⟩,⟨Z1858,(R Z5710 u96 96),Z1858,Z1858⟩,⟨(R u56 Z2647 56),(R Z7238 u28 28),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z315,Z4104,Z315,Z315⟩,⟨Z1142,(R Z5065 u78 78),Z1142,Z1142⟩,⟨Z2041,Z6218,Z2041,Z2041⟩,⟨(R u49 Z2902 49),(R (R (R Z7355 u16 16) u28 28) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z477,Z4452,Z477,Z477⟩,⟨Z1315,(R Z5199 u100 100),Z1315,Z1315⟩,⟨(R u43 Z2222 43),(R Z6784 u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u128 Z3196 128),Z7480,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R Z746 u16 16),Z4745,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1507,(R Z5375 u96 96),Z1507,Z1507⟩,⟨Z2435,Z6988,Z2435,Z2435⟩,⟨Z3498,Z7667,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3517,Z7673,(R u65 Z21 65)⟩,⟨Z764,(R Z4753 u78 78),Z764,Z764⟩,⟨Z1516,(R Z5384 u100 100),Z1516,Z1516⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6997 u28 28),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z179,Z3762,Z179,Z179⟩,⟨Z1027,(R Z4916 u78 78),Z1027,Z1027⟩,⟨Z1890,(R Z5719 u100 100),Z1890,Z1890⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),(R Z7251 u28 28),(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u23 Z320 23),(R Z4124 u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1147,(R Z5073 u78 78),Z1147,Z1147⟩,⟨(R Z2048 u111 111),(R (R Z6246 u16 16) u80 80),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u60 Z2947 60),(R (R (R Z7360 u16 16) u28 28) u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z489,(R Z4516 u96 96),Z489,Z489⟩,⟨(R (R Z1330 u28 28) u30 30),(R Z5212 u96 96),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u107 Z2228 107),(R Z6796 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3202,(R Z7502 u28 28),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,(R (R Z7735 u28 28) u30 30),(R u1 Z39 1)⟩,⟨Z898,Z4778,Z898,Z898⟩,⟨(R u23 Z1586 23),(R Z5466 u96 96),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u113 Z2518 113),(R (R (R Z7058 u16 16) u28 28) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3831,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1046 23),Z4946,(R u23 Z1046 23),(R u23 Z1046 23)⟩,⟨Z1962,(R (R Z5759 u96 96) u100 100),Z1962,Z1962⟩,⟨(R u56 Z2745 56),(R (R Z7300 u16 16) u80 80),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z356,(R Z4160 u78 78),Z356,Z356⟩,⟨(R u23 Z1167 23),(R Z5096 u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u56 Z2065 56),(R Z6454 u28 28),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z2990,(R (R Z7384 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨(R u43 Z530 43),(R Z4560 u96 96),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1348,Z5260,Z1348,Z1348⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z6848 u30 30),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3328,(R Z7569 u30 30),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3654,(R Z7764 u28 28),(R u65 Z71 65)⟩,⟨Z933,Z4833,Z933,Z933⟩,⟨Z1731,Z5601,Z1731,Z1731⟩,⟨(R u113 Z2550 113),(R Z7132 u28 28),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z265,Z3875,Z265,Z265⟩,⟨Z1101,Z5006,Z1101,Z1101⟩,⟨Z1983,(R Z5797 u100 100),Z1983,Z1983⟩,⟨(R Z2783 u120 120),(R (R Z7321 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z395,Z4230,Z395,Z395⟩,⟨Z1215,(R Z5143 u78 78),Z1215,Z1215⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6586 u30 30),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),(R Z7414 u30 30),(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4604 u100 100),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R (R u91 Z1408 91) u123 123),Z5285,(R (R u91 Z1408 91) u123 123),(R (R u91 Z1408 91) u123 123)⟩,⟨(R u109 Z2322 109),(R (R Z6920 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3399,Z7607,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z150,Z3707,(R Z7788 u30 30),Z150⟩,⟨Z1005,(R Z4874 u100 100),Z1005,Z1005⟩,⟨(R u43 Z1789 43),Z5626,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2613 113),(R (R Z7186 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4050 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1129,Z5034,Z1129,Z1129⟩,⟨Z2020,Z6042,Z2020,Z2020⟩,⟨(R u56 Z2847 56),(R (R Z7338 u16 16) u80 80),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z460,Z4351,Z460,Z460⟩,⟨(R Z1278 u27 27),(R Z5170 u78 78),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2203,(R (R Z6766 u16 16) u80 80),Z2203,Z2203⟩,⟨Z3158,(R Z7449 u28 28),Z3158,Z3158⟩⟩,⟨⟨(R u109 Z660 109),Z4676,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1490 u30 30),Z5322,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2338 45),Z6954,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3458,(R Z7652 u30 30),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3528,Z7679,(R u65 Z25 65)⟩,⟨(R (R Z775 u80 80) u111 111),(R (R Z4759 u78 78) u100 100),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1552,Z5395,Z1552,Z1552⟩,⟨(R u113 Z2506 113),(R Z7003 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z189 u100 100),Z3773,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1031,Z4924,Z1031,Z1031⟩,⟨Z1913,Z5727,Z1913,Z1913⟩,⟨(R u113 Z2708 113),(R Z7260 u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z333,(R Z4138 u78 78),Z333,Z333⟩,⟨(R u23 Z1152 23),(R (R Z5079 u78 78) u100 100),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u56 Z2052 56),(R (R (R Z6255 u16 16) u28 28) u80 80),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u60 Z2958 60),(R (R (R Z7365 u16 16) u30 30) u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z501,Z4531,Z501,Z501⟩,⟨Z1336,Z5217,Z1336,Z1336⟩,⟨(R u107 Z2239 107),(R Z6808 u28 28),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u128 (R u127 Z3246 127) 128),(R Z7512 u28 28),(R u128 (R u127 Z3246 127) 128),(R u128 (R u127 Z3246 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3617,(R Z7741 u28 28),(R u1 Z43 1)⟩,⟨Z906,(R Z4789 u96 96),Z906,Z906⟩,⟨(R u127 (R u91 Z1617 91) 127),(R Z5473 u100 100),(R u127 (R u91 Z1617 91) 127),(R u127 (R u91 Z1617 91) 127)⟩,⟨(R u49 Z2523 49),(R (R Z7063 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3854,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1076,(R Z4957 u100 100),Z1076,Z1076⟩,⟨Z1967,(R Z5766 u96 96),Z1967,Z1967⟩,⟨(R u56 Z2750 56),(R (R Z7304 u16 16) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z369,(R Z4169 u78 78),Z369,Z369⟩,⟨(R u23 Z1173 23),(R (R Z5117 u78 78) u96 96),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u56 Z2069 56),Z6470,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R Z2994 u124 124),(R (R Z7390 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R Z4564 u96 96),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨Z1352,Z5266,Z1352,Z1352⟩,⟨(R (R Z2294 u100 100) u124 124),(R Z6853 u30 30),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3352,(R Z7578 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3661,(R Z7771 u30 30),(R u65 Z115 65)⟩,⟨(R u91 Z970 91),Z4852,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1748,(R (R Z5608 u96 96) u100 100),Z1748,Z1748⟩,⟨(R u113 Z2554 113),(R Z7139 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z269,Z3879,Z269,Z269⟩,⟨Z1108,(R Z5013 u96 96),Z1108,Z1108⟩,⟨Z1988,Z5817,Z1988,Z1988⟩,⟨Z2787,(R (R Z7325 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z402,Z4234,Z402,Z402⟩,⟨(R u56 Z1220 56),(R (R Z5150 u78 78) u96 96),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2155,Z6638,Z2155,Z2155⟩,⟨(R u45 Z3115 45),(R Z7425 u30 30),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z612 u80 80),Z4626,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R u91 Z1412 91) u123 123),Z5292,(R (R u91 Z1412 91) u123 123),(R (R u91 Z1412 91) u123 123)⟩,⟨(R u109 Z2326 109),(R (R Z6924 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3418,Z7624,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z158,Z3713,(R Z7794 u30 30),Z158⟩,⟨(R Z1014 u28 28),Z4889,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R u107 Z1828 107),Z5633,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2628,(R Z7217 u28 28),Z2628,Z2628⟩⟩,⟨⟨Z300,(R Z4082 u96 96),Z300,Z300⟩,⟨Z1134,Z5045,Z1134,Z1134⟩,⟨Z2026,(R Z6066 u30 30),Z2026,Z2026⟩,⟨(R u56 Z2856 56),(R (R (R Z7343 u16 16) u28 28) u80 80),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z469,(R Z4430 u96 96),Z469,Z469⟩,⟨Z1287,(R Z5178 u78 78),Z1287,Z1287⟩,⟨(R u43 Z2212 43),(R (R Z6773 u16 16) u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7455 u30 30),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4736,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1495,Z5344,Z1495,Z1495⟩,⟨(R u109 Z2358 109),Z6966,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3464,(R Z7656 u30 30),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3559,(R (R Z7688 u28 28) u30 30),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4763 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1567 u96 96),Z5438,(R Z1567 u96 96),(R Z1567 u96 96)⟩,⟨(R u113 Z2510 113),Z7022,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z193 u100 100),Z3816,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1035,Z4929,Z1035,Z1035⟩,⟨(R u109 Z1930 109),Z5736,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2718 113),Z7288,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4148 u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1156 23),(R Z5083 u78 78),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2056,(R (R Z6274 u16 16) u80 80),Z2056,Z2056⟩,⟨(R u60 Z2962 60),(R (R Z7371 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z508 u78 78),Z4545,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1340,(R Z5238 u100 100),Z1340,Z1340⟩,⟨(R u43 Z2244 43),(R Z6820 u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3317,(R Z7532 u30 30),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3632,(R Z7746 u28 28),(R u65 Z63 65)⟩,⟨Z922,(R Z4803 u96 96),Z922,Z922⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5486,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2527 49),(R Z7086 u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z249,Z3861,Z249,Z249⟩,⟨(R Z1090 u87 87),(R Z4982 u100 100),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1972,(R Z5774 u96 96),Z1972,Z1972⟩,⟨Z2769,(R (R Z7309 u16 16) u80 80),Z2769,Z2769⟩⟩,⟨⟨Z380,(R Z4182 u78 78),Z380,Z380⟩,⟨(R u56 (R u23 Z1205 23) 56),(R Z5121 u78 78),(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨Z2090,Z6518,Z2090,Z2090⟩,⟨(R u60 (R u43 Z3002 43) 60),Z7398,(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R Z4568 u96 96),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1356,(R Z5271 u96 96),Z1356,Z1356⟩,⟨(R u45 Z2309 45),Z6875,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3373,(R Z7590 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3675,(R Z7777 u30 30),(R u65 Z125 65)⟩,⟨Z990,(R (R Z4859 u96 96) u100 100),Z990,Z990⟩,⟨Z1774,(R Z5612 u96 96),Z1774,Z1774⟩,⟨(R u113 Z2558 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z276,Z3982,Z276,Z276⟩,⟨(R Z1119 u30 30),(R Z5019 u96 96),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z1992,Z5838,Z1992,Z1992⟩,⟨(R u56 (R u23 Z2797 23) 56),(R (R Z7329 u16 16) u80 80),(R u56 (R u23 Z2797 23) 56),(R u56 (R u23 Z2797 23) 56)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4274 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R Z1249 u87 87) u96 96) u120 120),(R (R Z5157 u78 78) u100 100),(R (R (R Z1249 u87 87) u96 96) u120 120),(R (R (R Z1249 u87 87) u96 96) u120 120)⟩,⟨Z2177,(R (R Z6715 u16 16) u80 80),Z2177,Z2177⟩,⟨(R u109 Z3137 109),Z7430,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z616 u80 80),Z4649,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1453,Z5301,Z1453,Z1453⟩,⟨(R u45 Z2330 45),(R (R Z6930 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3436,(R (R Z7643 u28 28) u30 30),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z162,Z3735,Z7821,Z162⟩,⟨Z1019,(R Z4906 u78 78),Z1019,Z1019⟩,⟨Z1850,Z5645,Z1850,Z1850⟩,⟨(R u56 Z2640 56),Z7232,(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z309,Z4096,Z309,Z309⟩,⟨Z1138,(R Z5062 u78 78),Z1138,Z1138⟩,⟨Z2034,(R (R Z6170 u16 16) u80 80),Z2034,Z2034⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z7351 u16 16) u80 80),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z474,Z4444,Z474,Z474⟩,⟨Z1299,Z5195,Z1299,Z1299⟩,⟨(R u43 Z2217 43),Z6780,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u128 Z3188 128),(R Z7459 u30 30),(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩,⟨⟨(R Z696 u30 30),(R Z4742 u100 100),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1503,Z5368,Z1503,Z1503⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6977,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3491,Z7662,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3569,(R Z7695 u28 28),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4773,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1572,Z5459,Z1572,Z1572⟩,⟨(R u113 Z2514 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3827,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1039,Z4935,Z1039,Z1039⟩,⟨Z1943,(R (R Z5753 u96 96) u100 100),Z1943,Z1943⟩,⟨(R u113 Z2726 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4152 u78 78) u96 96),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1161 23),(R (R Z5092 u78 78) u96 96),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2060,(R Z6314 u30 30),Z2060,Z2060⟩,⟨Z2978,(R (R Z7377 u16 16) u80 80),Z2978,Z2978⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4556 u96 96) u100 100),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1344,Z5242,Z1344,Z1344⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6825,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨Z3324,Z7552,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3639,(R Z7755 u28 28),(R u65 Z67 65)⟩,⟨Z927,(R Z4828 u96 96),Z927,Z927⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5501,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2531 49),Z7102,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z258,Z3866,Z258,Z258⟩,⟨Z1095,(R Z5002 u96 96),Z1095,Z1095⟩,⟨Z1979,(R Z5790 u100 100),Z1979,Z1979⟩,⟨Z2779,(R (R Z7315 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z386,(R Z4216 u96 96),Z386,Z386⟩,⟨(R u23 Z1209 23),(R (R Z5139 u78 78) u100 100),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R (R Z2100 u100 100) u120 120),(R Z6574 u30 30),(R (R Z2100 u100 100) u120 120),(R (R Z2100 u100 100) u120 120)⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),Z7406,(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4584 u96 96),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u91 Z1388 91),(R Z5278 u100 100),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u109 Z2314 109),(R Z6907 u28 28),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3393,(R Z7597 u30 30),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3683,(R Z7783 u30 30),(R u65 Z130 65)⟩,⟨Z996,(R Z4863 u96 96),Z996,Z996⟩,⟨(R Z1780 u100 100),(R Z5619 u100 100),(R Z1780 u100 100),(R Z1780 u100 100)⟩,⟨(R u49 Z2587 49),(R (R (R Z7179 u16 16) u30 30) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z286,(R Z4010 u96 96),Z286,Z286⟩,⟨Z1125,(R Z5024 u100 100),Z1125,Z1125⟩,⟨Z1996,(R Z5990 u28 28),Z1996,Z1996⟩,⟨(R u56 Z2841 56),(R (R (R Z7334 u16 16) u30 30) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4331 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1253 u96 96) u120 120),(R (R Z5163 u78 78) u100 100),(R (R Z1253 u96 96) u120 120),(R (R Z1253 u96 96) u120 120)⟩,⟨Z2197,(R (R Z6732 u16 16) u80 80),Z2197,Z2197⟩,⟨(R u127 (R u109 Z3145 109) 127),(R (R Z7444 u28 28) u30 30),(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨(R u45 Z628 45),Z4668,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1484,(R Z5317 u96 96),Z1484,Z1484⟩,⟨(R u45 Z2334 45),(R Z6937 u30 30),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3452,(R Z7647 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z172,Z3758,Z7835,Z172⟩,⟨Z1023,(R (R Z4912 u78 78) u100 100),Z1023,Z1023⟩,⟨Z1859,(R Z5711 u96 96),Z1859,Z1859⟩,⟨(R u60 Z2648 60),(R Z7239 u30 30),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u23 Z316 23),Z4113,(R u23 Z316 23),(R u23 Z316 23)⟩,⟨Z1143,(R Z5066 u78 78),Z1143,Z1143⟩,⟨(R Z2043 u111 111),(R (R Z6233 u16 16) u80 80),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u113 Z2928 113),(R (R (R Z7356 u16 16) u28 28) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z478,Z4461,Z478,Z478⟩,⟨Z1316,Z5200,Z1316,Z1316⟩,⟨(R u43 Z2223 43),Z6788,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u128 Z3197 128),(R Z7491 u28 28),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R Z747 u16 16),Z4746,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1509,(R Z5376 u96 96),Z1509,Z1509⟩,⟨(R Z2456 u64 64),(R (R Z6992 u28 28) u30 30),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3500,Z7668,Z3500,Z3500⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41078 ok41078)
