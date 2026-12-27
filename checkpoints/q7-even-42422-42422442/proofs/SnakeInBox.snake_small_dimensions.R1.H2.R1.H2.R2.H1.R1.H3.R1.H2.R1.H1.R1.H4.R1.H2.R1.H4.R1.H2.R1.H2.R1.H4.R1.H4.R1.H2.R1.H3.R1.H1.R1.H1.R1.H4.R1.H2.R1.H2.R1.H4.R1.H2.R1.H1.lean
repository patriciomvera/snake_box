import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s22671 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277173) (lf 57349) (lf 57349)) (node (lf 1035927981061849222) (lf 123158724870216) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1663171) (lf 15638241445)) (node (node (lf 92919001325701) (lf 1008913531800387648) (lf 92919001325701) (lf 92919001325701)) (node (lf 130304812884109) (lf 122607493316658) (lf 130304812884109) (lf 130304812884109)) (lf 112713566560397) (lf 1040495)) (node (node (lf 12013707411) (lf 954863182198259740) (lf 12013707411) (lf 12013707411)) (node (lf 846776247694688404) (lf 7674692288364302270476) (lf 846776247694688404) (lf 846776247694688404)) (lf 102762089264516544363790356) (lf 2089087)) (node (node (lf 837756402512576650) (lf 9371954888128416448552) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 33539064504349) (lf 1071953479746830378) (lf 33539064504349) (lf 33539064504349)) (lf 1728667) (lf 3162419))) (node (node (node (lf 1335435) (lf 878307490654584856) (lf 1335435) (lf 1335435)) (node (lf 128104984289445) (lf 936823495659749384) (lf 128104984289445) (lf 128104984289445)) (lf 8412634141899923931268) (lf 16040911047)) (node (node (lf 10403045515) (lf 810731499300290584) (lf 10403045515) (lf 10403045515)) (node (lf 7449600015) (lf 1071979319612260414) (lf 7449600015) (lf 7449600015)) (lf 100949364644900102929465414) (lf 202317522370640)) (node (node (lf 99516071190661) (lf 6715371534432717832222) (lf 99516071190661) (lf 99516071190661)) (node (lf 855784546461073558) (lf 7674701296663068655630) (lf 855784546461073558) (lf 855784546461073558)) (lf 103367511432038938879508502) (lf 17047486656)) (node (node (lf 105014031999119) (lf 139649520484396) (lf 105014031999119) (lf 105014031999119)) (node (lf 103916332548268) (lf 1071960077219250236) (lf 103916332548268) (lf 103916332548268)) (lf 778319) (lf 3408193))) (node (node (node (lf 10000343173) (lf 10603487262) (lf 10000343173) (lf 10000343173)) (node (lf 1053944578930204834) (lf 122607358820366) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 99135754527527676485861384) (lf 7449976939)) (node (node (lf 94567463469188) (lf 7084369463003828371480) (lf 94567463469188) (lf 94567463469188)) (node (lf 102816485367955) (lf 936845488643768328) (lf 102816485367955) (lf 102816485367955)) (lf 1712209) (lf 7852433461)) (node (node (lf 10268893331) (lf 7822257243650597011486) (lf 10268893331) (lf 10268893331)) (node (lf 532505) (lf 9002857866071852417044) (lf 532505) (lf 532505)) (lf 6510288981) (lf 3293453)) (node (node (lf 1368227) (lf 8264979114614571089974) (lf 1368227) (lf 1368227)) (node (lf 8523341879) (lf 7010609522600271380530) (lf 8523341879) (lf 8523341879)) (lf 942181) (lf 3490127))) (node (node (node (lf 10134560903) (lf 13087703092) (lf 10134560903) (lf 10134560903)) (node (lf 103915728511147) (lf 1071979318001647654) (lf 103915728511147) (lf 103915728511147)) (lf 1663051) (lf 1941613)) (node (node (lf 113259295359110) (lf 1144001175226662940) (lf 113259295359110) (lf 113259295359110)) (node (lf 4094074901) (lf 6936714439023520940044) (lf 4094074901) (lf 4094074901)) (lf 114912858317001) (lf 17114783927)) (node (node (lf 10268893333) (lf 94569274638376) (lf 10268893333) (lf 10268893333)) (node (lf 103916399648923) (lf 7010609514903689986084) (lf 103916399648923) (lf 103916399648923)) (lf 1007709) (lf 3440927)) (node (node (lf 125906229502117) (lf 7822320309438543102010) (lf 125906229502117) (lf 125906229502117)) (lf 1144019871287656606) (lf 1925283) (lf 3473761)))) (node (node (node (node (lf 155659) (lf 3449251) (lf 155659) (lf 155659)) (node (lf 2751782921) (lf 116561923440716) (lf 2751782921) (lf 2751782921)) (lf 97926681115941660810297348) (lf 16443547845)) (node (node (lf 756688309476966532) (lf 13087801408) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8707709976289488486540) (lf 122608298623038) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 114912724033677) (lf 140203773452495)) (node (node (lf 46731190509587) (lf 1144016568389681180) (lf 46731190509587) (lf 46731190509587)) (node (lf 9002857884217955877012) (lf 8707800028486463782924) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 134704470204565) (lf 14093884494345342271550)) (node (node (lf 10478164980977407000588) (lf 7527091331768779194412) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 35738221912093) (lf 7674692304856976687146) (lf 35738221912093) (lf 35738221912093)) (lf 9224371956932425629850) (lf 3178809))) (node (node (node (lf 7158066364012550996100) (lf 10201096216) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1044931881915957412) (lf 950352989259120652) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 5302198343) (lf 1908841)) (node (node (lf 13624500363) (lf 86871619387416) (lf 13624500363) (lf 13624500363)) (node (lf 11879678120) (lf 7674476113383164837896) (lf 11879678120) (lf 11879678120)) (lf 100949364644899552838074382) (lf 7852679219)) (node (node (lf 810731505810817156) (lf 9371702681051725103134) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1107989974220062870) (lf 792723704303091732) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 2023641) (lf 3195139)) (node (node (lf 15101075615) (lf 102266661453876) (lf 15101075615) (lf 15101075615)) (node (lf 35738356244511) (lf 1098982774495150142) (lf 35738356244511) (lf 35738356244511)) (lf 1827023) (lf 3522881))) (node (node (node (lf 11074117765) (lf 13087604776) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 116010289102868) (lf 1417261) (lf 1417261)) (lf 128106595147913) (lf 7449960523)) (node (node (lf 918828891447050372) (lf 105563317338136) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 133603213598867) (lf 7674692286165279014920) (lf 133603213598867) (lf 133603213598867)) (lf 5436465225) (lf 134706416615636)) (node (node (lf 10671546515) (lf 105563719991326) (lf 10671546515) (lf 10671546515)) (node (lf 34638710399027) (lf 792727003911766052) (lf 34638710399027) (lf 34638710399027)) (lf 794713) (lf 3522833)) (node (node (lf 88253503491431971867082756) (lf 9371810780636921724982) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115691405471) (lf 7674701321951836094524) (lf 106115691405471) (lf 106115691405471)) (lf 942147) (lf 3424597))) (node (node (node (lf 11208351879) (lf 12214255651) (lf 11208351879) (lf 11208351879)) (node (lf 130303739125925) (lf 950362886877184042) (lf 130303739125925) (lf 130303739125925)) (lf 13758980235) (lf 130307497500845)) (node (node (lf 1006739465) (lf 810742494416699420) (lf 1006739465) (lf 1006739465)) (node (lf 7852171285) (lf 6936741460621285212172) (lf 7852171285) (lf 7852171285)) (lf 123159329751244) (lf 1693418338862825560)) (node (node (lf 14563877001) (lf 9371765736944066543656) (lf 14563877001) (lf 14563877001)) (node (lf 102816351084699) (lf 9002947946860493013028) (lf 102816351084699) (lf 102816351084699)) (lf 1007691) (lf 3178789)) (node (node (lf 8412490009117514285188) (lf 8265096210403906191418) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691421873) (lf 1876069) (lf 3162467)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 7046766601) (lf 139652204838996) (lf 7046766601) (lf 7046766601)) (lf 112713432342661) (lf 7047274535)) (node (node (lf 1138699) (lf 13826023502) (lf 1138699) (lf 1138699)) (node (lf 2886000655) (lf 127558315540584) (lf 2886000655) (lf 2886000655)) (lf 130305886822541) (lf 139654017663182)) (node (node (lf 46732801187861) (lf 13690830876) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691405351) (lf 8781415869095107444750) (lf 3691405351) (lf 3691405351)) (lf 9002984002601856041108) (lf 17114816703)) (node (node (lf 1302559) (lf 109962706092076) (lf 1302559) (lf 1302559)) (node (lf 11658617006051033448476) (lf 846774598292176946) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 6241820749) (lf 3391803))) (node (node (node (lf 2483101701) (lf 100060054863900) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 1004406080392364044) (lf 1400875) (lf 1400875)) (lf 15503843527) (lf 860201)) (node (node (lf 1946263557) (lf 9371702677753190219800) (lf 1946263557) (lf 1946263557)) (node (lf 1466419) (lf 792714907404632072) (lf 1466419) (lf 1466419)) (lf 113813078204559) (lf 16846332147)) (node (node (lf 954862087049461892) (lf 98966650126366) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362526745) (lf 792727002838024212) (lf 4362526745) (lf 4362526745)) (lf 1728663) (lf 3293443)) (node (node (lf 123158188507288) (lf 113261777895476) (lf 123158188507288) (lf 123158188507288)) (node (lf 69823350956063) (lf 1062963873080770640) (lf 69823350956063) (lf 69823350956063)) (lf 12986944728738600517712) (lf 3293509))) (node (node (node (lf 13221798021) (lf 11543273516) (lf 13221798021) (lf 13221798021)) (node (lf 33538124898317) (lf 116010289233956) (lf 33538124898317) (lf 33538124898317)) (lf 128106595131529) (lf 15906726091)) (node (node (lf 253967) (lf 8265096191712208519192) (lf 253967) (lf 253967)) (node (lf 8929061900174174208146) (lf 8707800026287440527368) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 5436448841) (lf 1103514964915290292)) (node (node (lf 12282159239) (lf 113260301500446) (lf 12282159239) (lf 12282159239)) (node (lf 33539064422427) (lf 855780697230000164) (lf 33539064422427) (lf 33539064422427)) (lf 729113) (lf 3424537)) (node (node (lf 88255274414894044026257412) (lf 9371873831031705026614) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140200686117023) (lf 8781587031169715273788) (lf 140200686117023) (lf 140200686117023)) (lf 1990885) (lf 3473751))) (node (node (node (lf 1677795333) (lf 954865386523361338) (lf 1677795333) (lf 1677795333)) (node (lf 103915728511141) (lf 950373881993625642) (lf 103915728511141) (lf 103915728511141)) (lf 1679437) (lf 130307833036972)) (node (node (lf 149538950201356) (lf 900818886352863260) (lf 149538950201356) (lf 149538950201356)) (node (lf 134702859460787) (lf 855780695619387404) (lf 134702859460787) (lf 134702859460787)) (lf 696403) (lf 8523833403)) (node (node (lf 3959660571) (lf 9371783751342576058408) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150620029082) (lf 6936777503711955402790) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1810643) (lf 3309861)) (node (node (lf 88859811120682653817520134) (lf 9371954898024021098554) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1581247) (lf 7315693637) (lf 3244397)))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (node (lf 97318121824393) (lf 122607358771208) (lf 97318121824393) (lf 97318121824393)) (lf 117111747289221) (lf 16040927463)) (node (node (lf 9597722763) (lf 15033983072) (lf 9597722763) (lf 9597722763)) (node (lf 7449436175) (lf 134154580000884) (lf 7449436175) (lf 7449436175)) (lf 8707800064226900869260) (lf 7449976913)) (node (node (lf 83418980840616371656237060) (lf 14227767324) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 105015642841239) (lf 1062946278613024782) (lf 105015642841239) (lf 105015642841239)) (lf 729111) (lf 9408965512754617893054)) (node (node (lf 10551960982613777367054) (lf 113261241024556) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 103916399665325) (lf 882808892869345340) (lf 103916399665325) (lf 103916399665325)) (lf 15101305037) (lf 3277117))) (node (node (node (lf 2483200005) (lf 123156241842204) (lf 2483200005) (lf 2483200005)) (node (lf 129205167038635) (lf 1004393985898496014) (lf 129205167038635) (lf 129205167038635)) (lf 57729259970569) (lf 128108541542568)) (node (node (lf 42334217805837) (lf 6715425574329711493144) (lf 42334217805837) (lf 42334217805837)) (node (lf 92487031301390908245950482) (lf 7674593206973476683784) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 8191291231262545068174) (lf 9224480056519836713138)) (node (node (lf 3691192343) (lf 8264961087021922041886) (lf 3691192343) (lf 3691192343)) (node (lf 532533) (lf 1062946279015677972) (lf 532533) (lf 532533)) (lf 2023623) (lf 3178761)) (node (node (lf 319523) (lf 123157382692916) (lf 319523) (lf 319523)) (node (lf 4228341791) (lf 1099005864239333480) (lf 4228341791) (lf 4228341791)) (lf 1843421) (lf 3375437))) (node (node (node (lf 2617319431) (lf 954870335466537012) (lf 2617319431) (lf 2617319431)) (node (lf 59927477723173) (lf 950352991003951142) (lf 59927477723173) (lf 59927477723173)) (lf 8560226109437932765320) (lf 16040943787)) (node (node (lf 113810124955787) (lf 756691601501437980) (lf 113810124955787) (lf 113810124955787)) (node (lf 3557187621) (lf 6936615359831718608908) (lf 3557187621) (lf 3557187621)) (lf 6510223433) (lf 8523800631)) (node (node (lf 1677910025) (lf 9371954882630858309662) (lf 1677910025) (lf 1677910025)) (node (lf 94905178115550791936065562) (lf 1071953479344177188) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 15101272265) (lf 3473693)) (node (node (lf 99517145063557) (lf 123157516910646) (lf 99517145063557) (lf 99517145063557)) (lf 140200551833759) (lf 1990887) (lf 3318163))) (node (node (node (lf 79791760605869319544422404) (lf 12483584058) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 130304812916909) (lf 1062972119015325738) (lf 130304812916909) (lf 130304812916909)) (lf 59929625468941) (lf 909419)) (node (node (lf 3422724115) (lf 12080021532) (lf 3422724115) (lf 3422724115)) (node (lf 103915996881045) (lf 1062946278478807052) (lf 103915996881045) (lf 103915996881045)) (lf 1728659) (lf 17114816699)) (node (node (lf 10671579275) (lf 113260972589096) (lf 10671579275) (lf 10671579275)) (node (lf 1548349) (lf 882802295396925482) (lf 1548349) (lf 1548349)) (lf 2056415) (lf 3162411)) (node (node (lf 127005875298439) (lf 113262583201856) (lf 127005875298439) (lf 127005875298439)) (lf 1581233) (lf 6778560549) (lf 3408241))))) (node (node (node (node (node (lf 90117) (lf 3252619) (lf 90117) (lf 90117)) (node (lf 1384489) (lf 139651399532616) (lf 1384489) (lf 1384489)) (lf 1613893) (lf 16443613413)) (node (node (lf 110511187370117) (lf 12885426211) (lf 110511187370117) (lf 110511187370117)) (node (lf 6936768500368374268044) (lf 116011094638652) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 130305886871693) (lf 909391)) (node (node (lf 12013756563) (lf 12214255644) (lf 12013756563) (lf 12013756563)) (node (lf 1098981675319574692) (lf 8707709956493916209164) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 102762974726248130400632852) (lf 14093884496544902529118)) (node (node (lf 33537050976269) (lf 139649252048936) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064438813) (lf 1098975077511102506) (lf 33539064438813) (lf 33539064438813)) (lf 2056395) (lf 3195187))) (node (node (node (lf 1597579) (lf 1008913529116033048) (lf 1597579) (lf 1597579)) (node (lf 128104447385737) (lf 1004417075240370184) (lf 128104447385737) (lf 128104447385737)) (lf 8412670170696942895236) (lf 16040911015)) (node (node (lf 11476787339) (lf 918817891967795224) (lf 11476787339) (lf 11476787339)) (node (lf 1360147563424301070) (lf 1044951125986181200) (lf 1360147563424301070) (lf 1360147563424301070)) (lf 100948774286038799349235726) (lf 202317522337872)) (node (node (lf 117108257235077) (lf 6862945487022662680606) (lf 117108257235077) (lf 117108257235077)) (node (lf 1107989974220161190) (lf 8560226076996030562318) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1777875) (lf 1835200)) (node (node (lf 8191210140077751713934) (lf 7084369478396991160372) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 105565801316524) (lf 1098981674983522364) (lf 105565801316524) (lf 105565801316524)) (lf 1040479) (lf 3440961))) (node (node (node (lf 11074084997) (lf 10603749406) (lf 11074084997) (lf 11074084997)) (node (lf 1053936882281627786) (lf 1004407180038225934) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 128106595147973) (lf 8255283307)) (node (node (lf 112159649513604) (lf 100065759117336) (lf 112159649513604) (lf 112159649513604)) (node (lf 133603213615283) (lf 1044931879700856840) (lf 133603213615283) (lf 133603213615283)) (lf 5436465229) (lf 13724904574675183108148)) (node (node (lf 10671562903) (lf 8264979101420431556638) (lf 10671562903) (lf 10671562903)) (node (lf 335897) (lf 8781587009179482718228) (lf 335897) (lf 335897)) (lf 729173) (lf 3375377)) (node (node (lf 1400995) (lf 102266795671606) (lf 1400995) (lf 1400995)) (node (lf 69823216672799) (lf 8707709977384637136946) (lf 69823216672799) (lf 69823216672799)) (lf 876647) (lf 3539279))) (node (node (node (lf 11208302727) (lf 837769597188259894) (lf 11208302727) (lf 11208302727)) (node (lf 97318390292621) (lf 116010289283114) (lf 97318390292621) (lf 97318390292621)) (lf 5302231115) (lf 7315497005)) (node (node (lf 113260302033034) (lf 819747494782369820) (lf 113260302033034) (lf 113260302033034)) (node (lf 7852236853) (lf 8707601870102859120652) (lf 7852236853) (lf 7852236853)) (lf 123709085573325) (lf 16577781943)) (node (node (lf 10268893321) (lf 7379508369780556333096) (lf 10268893321) (lf 10268893321)) (node (lf 105015911276715) (lf 7674692301558441803812) (lf 105015911276715) (lf 105015911276715)) (lf 761883) (lf 3473695)) (node (node (lf 125906229436549) (lf 109963645616186) (lf 125906229436549) (lf 125906229436549)) (lf 1581121) (lf 1990851) (lf 3490145)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506553) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766631) (lf 123158993305676) (lf 7046766631) (lf 7046766631)) (lf 97926681115943859833552900) (lf 16443547813)) (node (node (lf 900803497552822404) (lf 13423370312) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8707709974640019669132) (lf 116011631509572) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 130306960662733) (lf 1144045712696983758)) (node (node (lf 29139004497941) (lf 12885426204) (lf 29139004497941) (lf 29139004497941)) (node (lf 1098981675319459988) (lf 8781388847497343172622) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 9003002018649834406084) (lf 115457101795695841518534718)) (node (node (lf 10478164998020038606868) (lf 100067101294636) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 33538661785629) (lf 8707709972986590625834) (lf 33538661785629) (lf 33538661785629)) (lf 6510321749) (lf 3211577))) (node (node (node (lf 1089541) (lf 13087473688) (lf 1089541) (lf 1089541)) (node (lf 1044928033423917192) (lf 1004396184787566604) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 13893181639) (lf 860263)) (node (node (lf 7453250302387237781643) (lf 6641584554839210524696) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12886352044) (lf 792711608869699592) (lf 12886352044) (lf 12886352044)) (lf 131405666967751) (lf 7986896947)) (node (node (lf 954846693886673028) (lf 7527046288075924013086) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9076653868811560468630) (lf 6567779561946705330196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1777815) (lf 3219847)) (node (node (lf 15101075609) (lf 105565196386356) (lf 15101075609) (lf 15101075609)) (node (lf 4362592311) (lf 1044942877501489220) (lf 4362592311) (lf 4362592311)) (lf 2089183) (lf 3547567))) (node (node (node (lf 13221601413) (lf 918828892922937388) (lf 13221601413) (lf 13221601413)) (node (lf 33538124898341) (lf 1004407180440879124) (lf 33538124898341) (lf 33538124898341)) (lf 128107132035269) (lf 7449960491)) (node (node (lf 112161729912964) (lf 109961363914776) (lf 112161729912964) (lf 112161729912964)) (node (lf 6863008549520194945170) (lf 7674701293364533772296) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 6510223439) (lf 134706416615604)) (node (node (lf 12282159251) (lf 9371810767442782191646) (lf 12282159251) (lf 12282159251)) (node (lf 34638710399019) (lf 6936741473815424745508) (lf 34638710399019) (lf 34638710399019)) (lf 6510288921) (lf 3178773)) (node (node (lf 88255274414894044227608610) (lf 109963377180726) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 140200686117051) (lf 8707718990081450033212) (lf 140200686117051) (lf 140200686117051)) (lf 106994141370981130044981282) (lf 3473749))) (node (node (node (lf 13355835527) (lf 12214362166) (lf 13355835527) (lf 13355835527)) (node (lf 103915460059277) (lf 950363986388828202) (lf 103915460059277) (lf 103915460059277)) (lf 15772278987) (lf 130307833233612)) (node (node (lf 5435940877) (lf 918828887084204060) (lf 5435940877) (lf 5435940877)) (node (lf 64325524299813) (lf 8707628891700623392780) (lf 64325524299813) (lf 64325524299813)) (lf 123159329751240) (lf 2056315)) (node (node (lf 972861642219094152) (lf 7600896320263237877800) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 138001260109995) (lf 855780697364217894) (lf 138001260109995) (lf 138001260109995)) (lf 614427) (lf 3195173)) (node (node (lf 8412526037914533249156) (lf 116560715481146) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 12953575613) (lf 7315726437) (lf 3309923)))) (node (node (node (node (lf 1335429) (lf 3359103) (lf 1335429) (lf 1335429)) (node (lf 97318121824421) (lf 139653010145376) (lf 97318121824421) (lf 97318121824421)) (lf 125908377215173) (lf 7449927719)) (node (node (lf 1006739467) (lf 1144027568137027662) (lf 1006739467) (lf 1006739467)) (node (lf 7449436199) (lf 129756533489772) (lf 7449436199) (lf 7449436199)) (lf 130306960629901) (lf 139654017630414)) (node (node (lf 83417800140907063963435012) (lf 1008919572671741980) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228309031) (lf 846773496498847758) (lf 4228309031) (lf 4228309031)) (lf 9003002017000365523092) (lf 17114783983)) (node (node (lf 10551960965571011592206) (lf 7600977387255553949740) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11658630518499183001628) (lf 855781797546934322) (lf 11658630518499183001628) (lf 11658630518499183001628)) (lf 6241820701) (lf 3178813))) (node (node (node (lf 1409392645) (lf 105564055535644) (lf 1409392645) (lf 1409392645)) (node (lf 3959791659) (lf 950363984375562252) (lf 3959791659) (lf 3959791659)) (lf 13893165191) (lf 128108608430249)) (node (node (lf 3020136461) (lf 7822194189957278826520) (lf 3020136461) (lf 3020136461)) (node (lf 32439284441139) (lf 7674512142180183867400) (lf 32439284441139) (lf 32439284441139)) (lf 131405532717199) (lf 16443662515)) (node (node (lf 954862087250813060) (lf 7084369466302363254814) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 532535) (lf 801737500627714068) (lf 532535) (lf 532535)) (lf 1827015) (lf 3350935)) (node (node (lf 15033958558) (lf 8265096207105371308084) (lf 15033958558) (lf 15033958558)) (node (lf 4228341815) (lf 1071971072335528016) (lf 4228341815) (lf 4228341815)) (lf 1585320401457348696) (lf 3342661))) (node (node (node (lf 7231862348606289805445) (lf 13087637548) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59927477723179) (lf 122607359000612) (lf 59927477723179) (lf 59927477723179)) (lf 128107668971721) (lf 15906726059)) (node (node (lf 5301854223) (lf 116558433779736) (lf 5301854223) (lf 5301854223)) (node (lf 8929061901273685835922) (lf 8781587002582412951560) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 6510223437) (lf 134705476960436)) (node (node (lf 6715326495144419672198) (lf 116558836432926) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 67624059232299) (lf 936845490522816548) (lf 67624059232299) (lf 67624059232299)) (lf 15101272277) (lf 3375389)) (node (node (lf 99517413531813) (lf 8265096208204882935862) (lf 99517413531813) (lf 99517413531813)) (node (lf 105015911309471) (lf 9002947960054632546364) (lf 105015911309471) (lf 105015911309471)) (lf 1876163) (lf 3539287))) (node (node (node (lf 2751668233) (lf 954870335869190202) (lf 2751668233) (lf 2751668233)) (node (lf 97318390243469) (lf 1044951123436044330) (lf 97318390243469) (lf 97318390243469)) (lf 59928551710733) (lf 1067481769849749676)) (node (node (lf 149538950201352) (lf 918833285130780700) (lf 149538950201352) (lf 149538950201352)) (node (lf 99517816152213) (lf 882802293383659532) (lf 99517816152213) (lf 99517816152213)) (lf 1745107) (lf 8255266875)) (node (node (lf 2080595987) (lf 105564391079976) (lf 2080595987) (lf 2080595987)) (node (lf 9224227824150619963546) (lf 801737502104109098) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1810635) (lf 3326245)) (node (node (lf 100616656707719) (lf 139650460008506) (lf 100616656707719) (lf 100616656707719)) (lf 12953559217) (lf 7315693605) (lf 3309933)))) (node (node (node (node (lf 1335431) (lf 3539327) (lf 1335431) (lf 1335431)) (node (lf 128104984289447) (lf 1004407179635572744) (lf 128104984289447) (lf 128104984289447)) (lf 125908377182341) (lf 16577798375)) (node (node (lf 10403029131) (lf 17047249022) (lf 10403029131) (lf 10403029131)) (node (lf 4228177935) (lf 1004407183125233724) (lf 4228177935) (lf 4228177935)) (lf 8707854109071898132620) (lf 7449944145)) (node (node (lf 99516071190675) (lf 1144030862041055260) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802505322675) (lf 1098975075632054286) (lf 135802505322675) (lf 135802505322675)) (lf 974919) (lf 17114603713)) (node (node (lf 10671579279) (lf 8265096202707324796972) (lf 10671579279) (lf 10671579279)) (node (lf 106115557138605) (lf 936852088397889596) (lf 106115557138605) (lf 106115557138605)) (lf 14832804045) (lf 3326269))) (node (node (node (lf 4630683653) (lf 1335324) (lf 4630683653) (lf 4630683653)) (node (lf 129204227498123) (lf 950352989393338382) (lf 129204227498123) (lf 129204227498123)) (lf 99135754527527676485877828) (lf 128108541313192)) (node (node (lf 81000834017453136196747268) (lf 7379508360984463310872) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 102816619602099) (lf 7674611221371986198536) (lf 102816619602099) (lf 102816619602099)) (lf 8781650092566125297806) (lf 2007157)) (node (node (lf 2080563219) (lf 100066161770526) (lf 2080563219) (lf 2080563219)) (node (lf 434217) (lf 1098975076034707476) (lf 434217) (lf 434217)) (lf 1630359) (lf 3293449)) (node (node (lf 352291) (lf 139650057355316) (lf 352291) (lf 352291)) (node (lf 8523341883) (lf 1071986465498316908) (lf 8523341883) (lf 8523341883)) (lf 1843417) (lf 3359055))) (node (node (node (lf 2617368583) (lf 12080021539) (lf 2617368583) (lf 2617368583)) (node (lf 59926403915789) (lf 1004396186532397094) (lf 59926403915789) (lf 59926403915789)) (lf 8560262138234951729288) (lf 16846250155)) (node (node (lf 113810124955783) (lf 819741997224149020) (lf 113810124955783) (lf 113810124955783)) (node (lf 3557187605) (lf 792714907673067532) (lf 3557187605) (lf 3557187605)) (lf 6510223433) (lf 17114783987)) (node (node (lf 1677893641) (lf 139648580960286) (lf 1677893641) (lf 1677893641)) (node (lf 105016045559987) (lf 1098975077108449316) (lf 105016045559987) (lf 105016045559987)) (lf 15101272217) (lf 3522845)) (node (node (lf 125906229469349) (lf 139650191573046) (lf 125906229469349) (lf 125906229469349)) (lf 864796144299327646) (lf 1892547) (lf 3375457))) (node (node (node (lf 92919001325703) (lf 12482797626) (lf 92919001325703) (lf 92919001325703)) (node (lf 130304007577741) (lf 1071972721200316458) (lf 130304007577741) (lf 130304007577741)) (lf 100344237589254090412032012) (lf 8523735143)) (node (node (lf 3422740499) (lf 837769590141796380) (lf 3422740499) (lf 3422740499)) (node (lf 134702859460773) (lf 1071953477733564428) (lf 134702859460773) (lf 134702859460773)) (lf 1744981) (lf 16846315707)) (node (node (lf 12550660251) (lf 9371873823335123632168) (lf 12550660251) (lf 12550660251)) (node (lf 35738222026797) (lf 936845490925469738) (lf 35738222026797) (lf 35738222026797)) (lf 1826971) (lf 3244331)) (node (node (lf 819747502366670982) (lf 116561118134336) (lf 819747502366670982) (lf 819747502366670982)) (lf 565315) (lf 15906709733) (lf 3457393))))) (node (node (node (node (node (lf 90119) (lf 3408249) (lf 90119) (lf 90119)) (node (lf 2751782949) (lf 8265069198701746569292) (lf 2751782949) (lf 2751782949)) (lf 46734412161093) (lf 15906676933)) (node (node (lf 110512261111941) (lf 12886237248) (lf 110512261111941) (lf 110512261111941)) (node (lf 8707709976289488486564) (lf 122608164405308) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 121510062301381) (lf 8523735119)) (node (node (lf 7748434236364146507923) (lf 1144014369366392860) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098981675319574676) (lf 8707745985290935238668) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 134704738771141) (lf 14093884496544902398014)) (node (node (lf 51131384569869) (lf 7527082324569524437036) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738221977645) (lf 6936777505910978658346) (lf 35738221977645) (lf 35738221977645)) (lf 1663131) (lf 3227955))) (node (node (node (lf 1335443) (lf 10200834072) (lf 1335443) (lf 1335443)) (node (lf 128104984289417) (lf 1004380791624548364) (lf 128104984289417) (lf 128104984289417)) (lf 8412670172895966150788) (lf 16577781927)) (node (node (lf 13624270987) (lf 954846689523630104) (lf 13624270987) (lf 13624270987)) (node (lf 1360147564766478350) (lf 792710509358055432) (lf 1360147564766478350) (lf 1360147564766478350)) (lf 100949364644900102929465358) (lf 202317388120144)) (node (node (lf 117110136316053) (lf 7084306415907579953182) (lf 117110136316053) (lf 117110136316053)) (node (lf 1107989974220161174) (lf 8781587005880947834894) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1827033) (lf 3162371)) (node (node (lf 12953313433) (lf 100067638165556) (lf 12953313433) (lf 12953313433)) (node (lf 1564735) (lf 1044939578966605886) (lf 1564735) (lf 1564735)) (lf 778271) (lf 3473729))) (node (node (node (lf 13221568645) (lf 13087522846) (lf 13221568645) (lf 13221568645)) (node (lf 8633913990596238000266) (lf 1071979316391034894) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 110514274869385) (lf 7315742795)) (node (node (lf 918828891447050372) (lf 9371765728147973521432) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 102816619585683) (lf 1098975075229401096) (lf 102816619585683) (lf 102816619585683)) (lf 53331750412361) (lf 134706483601589)) (node (node (lf 10268893319) (lf 102265185058846) (lf 10268893319) (lf 10268893319)) (node (lf 11511056562061215858712) (lf 9002947938064399990804) (lf 11511056562061215858712) (lf 11511056562061215858712)) (lf 5973385241) (lf 3440913)) (node (node (lf 1466531) (lf 7822284278442500816950) (lf 1466531) (lf 1466531)) (node (lf 8523341855) (lf 9002857882564526833714) (lf 8523341855) (lf 8523341855)) (lf 942183) (lf 3375445))) (node (node (node (lf 13355786375) (lf 878307492667850806) (lf 13355786375) (lf 13355786375)) (node (lf 130304007577771) (lf 122607359049770) (lf 130304007577771) (lf 130304007577771)) (lf 13893214411) (lf 13429720636300764741676)) (node (node (lf 113260302033030) (lf 1008898681950502940) (lf 113260302033030) (lf 113260302033030)) (node (lf 3557072917) (lf 792724803277864972) (lf 3557072917) (lf 3557072917)) (lf 123709085573321) (lf 1144050111280365750)) (node (node (lf 10268876937) (lf 98967321215016) (lf 10268876937) (lf 10268876937)) (node (lf 105015911276699) (lf 8707709969688055742500) (lf 105015911276699) (lf 105015911276699)) (lf 680011) (lf 3490079)) (node (node (lf 6641602578041397330052) (lf 112162668904506) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4362592317) (lf 1990819) (lf 3514795)))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (node (lf 2751766537) (lf 139651802185806) (lf 2751766537) (lf 2751766537)) (lf 117111747322053) (lf 15369543845)) (node (node (lf 900812294652502150) (lf 1144024269602144328) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 8707709976289488437388) (lf 116012436815952) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 130306155323533) (lf 139654017663206)) (node (node (lf 46731190542357) (lf 13422362652) (lf 46731190542357) (lf 46731190542357)) (node (lf 1499191) (lf 792727002435371022) (lf 1499191) (lf 1499191)) (lf 8117540287063797563540) (lf 17114816759)) (node (node (lf 10478164998020038606860) (lf 102266124582956) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 95507501207548606221221916) (lf 8707718980185845383210) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 6510321741) (lf 3277113))) (node (node (node (lf 872488965) (lf 1144021517937393688) (lf 872488965) (lf 872488965)) (node (lf 1044931881915957384) (lf 116010289037324) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 15503794375) (lf 860261)) (node (node (lf 1155085) (lf 7822176175558769311768) (lf 1155085) (lf 1155085)) (node (lf 12886352040) (lf 7674485120582419595272) (lf 12886352040) (lf 12886352040)) (lf 131405666967695) (lf 8255332403)) (node (node (lf 954862087250813074) (lf 94568603549726) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4362526773) (lf 6936714443421567451156) (lf 4362526773) (lf 4362526773)) (lf 1728711) (lf 3227907)) (node (node (lf 12886196376) (lf 109963242962996) (lf 12886196376) (lf 12886196376)) (node (lf 4362592287) (lf 1062957276011003972) (lf 4362592287) (lf 4362592287)) (lf 1826975) (lf 3178821))) (node (node (node (lf 11074183301) (lf 11543085091) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 950352990869733412) (lf 24741897609229) (lf 24741897609229)) (lf 114912455598217) (lf 16040960235)) (node (node (lf 1171471) (lf 112160387203096) (lf 1171471) (lf 1171471)) (node (lf 8929061901273753084066) (lf 7674728314962298044424) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 6510223439) (lf 134706416484532)) (node (node (lf 10671546503) (lf 109961766567966) (lf 10671546503) (lf 10671546503)) (node (lf 67624193466427) (lf 8707628904894762926116) (lf 67624193466427) (lf 67624193466427)) (lf 729161) (lf 3277077)) (node (node (lf 88255274378863047984037892) (lf 112162400469046) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115691372703) (lf 9002866895261339729980) (lf 106115691372703) (lf 106115691372703)) (lf 1892581) (lf 3539285))) (node (node (node (lf 13356032135) (lf 13087719478) (lf 13356032135) (lf 13356032135)) (node (lf 130304812884139) (lf 1004407181917274154) (lf 130304812884139) (lf 130304812884139)) (lf 13893197963) (lf 130307833233580)) (node (node (lf 5435940873) (lf 11543085084) (lf 5435940873) (lf 5435940873)) (node (lf 103915996995749) (lf 801737500090843148) (lf 103915996995749) (lf 103915996995749)) (lf 123159329734856) (lf 8523833459)) (node (node (lf 1269787) (lf 7822257249148155150376) (lf 1269787) (lf 1269787)) (node (lf 7010609527555859234970) (lf 936845490657034278) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1007643) (lf 3227941)) (node (node (lf 8412526040113556504708) (lf 9371900854828492554298) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12953575601) (lf 7047258149) (lf 3342691)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (node (lf 92919941079177) (lf 116009886015530) (lf 92919941079177) (lf 92919941079177)) (lf 117111478853765) (lf 7986798631)) (node (node (lf 2885787659) (lf 14228676692) (lf 2885787659) (lf 2885787659)) (node (lf 4228210703) (lf 129757338796140) (lf 4228210703) (lf 4228210703)) (lf 8707854109071898132676) (lf 1144045712696983758)) (node (node (lf 83418980840614172431630340) (lf 13825064988) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93696104730988573316399126) (lf 855780695753605134) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 729159) (lf 17114783935)) (node (node (lf 10551960982613777399830) (lf 112161729380396) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115557187765) (lf 1098976177425383474) (lf 106115557187765) (lf 106115557187765)) (lf 6241755165) (lf 3195197))) (node (node (node (lf 2483134469) (lf 116559171977244) (lf 2483134469) (lf 2483134469)) (node (lf 90068884532266470469812234) (lf 1004407179904008204) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 8486430125394151096454) (lf 128108474212521)) (node (node (lf 5167620109) (lf 8264916047727113371672) (lf 5167620109) (lf 5167620109)) (node (lf 92484965266054652776169490) (lf 7674584199774221926408) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 131405532684431) (lf 16577880243)) (node (node (lf 1237015) (lf 7600878300367170224158) (lf 1237015) (lf 1237015)) (node (lf 450601) (lf 846773496901500948) (lf 450601) (lf 450601)) (lf 2023647) (lf 3514795)) (node (node (lf 15033958552) (lf 116560312827956) (lf 15033958552) (lf 15033958552)) (node (lf 34638576148511) (lf 1062977067220303976) (lf 34638576148511) (lf 34638576148511)) (lf 1585320401457348688) (lf 3424585))) (node (node (node (lf 1105927) (lf 819754099167117364) (lf 1105927) (lf 1105927)) (node (lf 59926403964941) (lf 1004407181514620964) (lf 59926403964941) (lf 59926403964941)) (lf 8560262142083443769540) (lf 16846282987)) (node (node (lf 647183) (lf 123155503644696) (lf 647183) (lf 647183)) (node (lf 1482805) (lf 9002947931467330224136) (lf 1482805) (lf 1482805)) (lf 6510223437) (lf 1040503)) (node (node (lf 1253401) (lf 9371900839435329765406) (lf 1253401) (lf 1253401)) (node (lf 34638576115755) (lf 1044931881579905060) (lf 34638576115755) (lf 34638576115755)) (lf 14564368585) (lf 3391773)) (node (node (lf 95119098552453) (lf 116560447045686) (lf 95119098552453) (lf 95119098552453)) (node (lf 140200551866551) (lf 8781587032269226901566) (lf 140200551866551) (lf 140200551866551)) (lf 1876131) (lf 3359067))) (node (node (node (lf 4899151881) (lf 1008913531397734458) (lf 4899151881) (lf 4899151881)) (node (lf 130304007577765) (lf 1044957720505810986) (lf 130304007577765) (lf 130304007577765)) (lf 44535388872717) (lf 130307430383788)) (node (node (lf 149538950184968) (lf 954862082686615580) (lf 149538950184968) (lf 149538950184968)) (node (lf 134702322573477) (lf 936845488912203788) (lf 134702322573477) (lf 134702322573477)) (lf 1728707) (lf 17114816755)) (node (node (lf 3959676955) (lf 109962437656616) (lf 3959676955) (lf 3959676955)) (node (lf 9224218816401005428890) (lf 846773498377895978) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 2056413) (lf 3162407)) (node (node (lf 127005875314855) (lf 109964048269376) (lf 127005875314855) (lf 127005875314855)) (lf 12953559217) (lf 7852564549) (lf 3285391)))) (node (node (node (node (lf 1597575) (lf 878301993096364056) (lf 1597575) (lf 1597575)) (node (lf 128104447402121) (lf 936823494854443016) (lf 128104447402121) (lf 128104447402121)) (lf 8412670172896167502018) (lf 15638257863)) (node (node (lf 11476770955) (lf 756688302966538264) (lf 11476770955) (lf 11476770955)) (node (lf 7449600039) (lf 950373883201585212) (lf 7449600039) (lf 7449600039)) (lf 8707854107422429315212) (lf 7315726417)) (node (node (lf 117108257235091) (lf 15033171996) (lf 117108257235091) (lf 117108257235091)) (node (lf 100617327796375) (lf 7674692289463813898254) (lf 100617327796375) (lf 100617327796375)) (lf 581655) (lf 2080992)) (node (node (lf 12819095695) (lf 116559775957036) (lf 12819095695) (lf 12819095695)) (node (lf 105565801365684) (lf 1044938479454978108) (lf 105565801365684) (lf 105565801365684)) (lf 123160135106764) (lf 3350935))) (node (node (node (lf 4630814725) (lf 1597468) (lf 4630814725) (lf 4630814725)) (node (lf 129205167022219) (lf 1004396184921784334) (lf 129205167022219) (lf 129205167022219)) (lf 99135754527523827993837576) (lf 128108407095464)) (node (node (lf 112711552835723) (lf 8264952076524132401176) (lf 112711552835723) (lf 112711552835723)) (node (lf 100617462112403) (lf 846773496096194568) (lf 100617462112403) (lf 100617462112403)) (lf 8781650092566125265038) (lf 7852679253)) (node (node (lf 2080563207) (lf 9371765731446508404766) (lf 2080563207) (lf 2080563207)) (node (lf 434201) (lf 6936777493816350752788) (lf 434201) (lf 434201)) (lf 2023575) (lf 3178765)) (node (node (lf 417827) (lf 7084387493895012302902) (lf 417827) (lf 417827)) (node (lf 69823216705567) (lf 1099008063262589036) (lf 69823216705567) (lf 69823216705567)) (lf 1843409) (lf 3440975))) (node (node (node (lf 4765048839) (lf 12080930868) (lf 4765048839) (lf 4765048839)) (node (lf 59927477723149) (lf 122607359016998) (lf 59927477723149) (lf 59927477723149)) (lf 8560262142083443769480) (lf 15772246187)) (node (node (lf 86871016292486) (lf 954849988058529820) (lf 86871016292486) (lf 86871016292486)) (node (lf 7852171315) (lf 6272631652368769122316) (lf 7852171315) (lf 7852171315)) (lf 663625) (lf 16577880247)) (node (node (lf 5972893717) (lf 7084324435803647606824) (lf 5972893717) (lf 5972893717)) (node (lf 105016045559979) (lf 6936777502612443775012) (lf 105016045559979) (lf 105016045559979)) (lf 14564270233) (lf 3359007)) (node (node (lf 125905424130181) (lf 105565599039546) (lf 125905424130181) (lf 125905424130181)) (lf 1144019871287689398) (lf 1990891) (lf 3408225))) (node (node (node (lf 110511187370119) (lf 13087752250) (lf 110511187370119) (lf 110511187370119)) (node (lf 130304812884133) (lf 1071979318270083114) (lf 130304812884133) (lf 130304812884133)) (lf 130306155323595) (lf 909415)) (node (node (lf 10134659219) (lf 864791188308672540) (lf 10134659219) (lf 10134659219)) (node (lf 134702859460757) (lf 1098975075497836556) (lf 134702859460757) (lf 134702859460757)) (lf 64327135043605) (lf 16846250171)) (node (node (lf 12550627475) (lf 116559507521576) (lf 12550627475) (lf 12550627475)) (node (lf 35738222026781) (lf 1044931881982558250) (lf 35738222026781) (lf 35738222026781)) (lf 1728715) (lf 3359023)) (node (node (lf 1035927981128999074) (lf 123158187999296) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 1614019) (lf 16443580645) (lf 3482023))))) (node (node (node (node (node (lf 155655) (lf 3424633) (lf 155655) (lf 155655)) (node (lf 22542605918217) (lf 113263388508236) (lf 22542605918217) (lf 22542605918217)) (lf 97926681079912863791333380) (lf 15906676901)) (node (node (lf 110512261243017) (lf 12885450816) (lf 110512261243017) (lf 110512261243017)) (node (lf 8707655931444491223180) (lf 116011228856382) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 130306155323589) (lf 140203773485263)) (node (node (lf 1220629) (lf 12482723868) (lf 1220629) (lf 1220629)) (node (lf 1098977826827436180) (lf 8560226075896518934540) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 119311307415701) (lf 14093884496544365527102)) (node (node (lf 10478020865789331144716) (lf 98967589650476) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 35738221977629) (lf 8707664936990316838954) (lf 35738221977629) (lf 35738221977629)) (lf 2056347) (lf 3424567))) (node (node (node (lf 1597587) (lf 10939990040) (lf 1597587) (lf 1597587)) (node (lf 792726454291169416) (lf 1004392886252634124) (lf 792726454291169416) (lf 792726454291169416)) (lf 1630279) (lf 15503777959)) (node (node (lf 11476885643) (lf 10200776728) (lf 11476885643) (lf 11476885643)) (node (lf 106114751766697) (lf 6936606350433440595976) (lf 106114751766697) (lf 106114751766697)) (lf 100949364644900102929432590) (lf 1990771)) (node (node (lf 117110136283269) (lf 92369580261406) (lf 117110136283269) (lf 117110136283269)) (node (lf 1107986125593821334) (lf 9002947934765865107470) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1777863) (lf 3187075)) (node (node (lf 15100797081) (lf 7822257255745224917044) (lf 15100797081) (lf 15100797081)) (node (lf 4362592315) (lf 1062953977476120638) (lf 4362592315) (lf 4362592315)) (lf 1843423) (lf 3506497))) (node (node (node (lf 10000375941) (lf 11274616867) (lf 10000375941) (lf 10000375941)) (node (lf 1053944578863022218) (lf 950352989795991572) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 128107132035271) (lf 7315742763)) (node (node (lf 112161729912970) (lf 102264782405656) (lf 112161729912970) (lf 112161729912970)) (node (lf 133603213631667) (lf 7674647250169005228040) (lf 133603213631667) (lf 133603213631667)) (lf 5436465225) (lf 134705544077493)) (node (node (lf 12282175639) (lf 9371783745845017919518) (lf 12282175639) (lf 12282175639)) (node (lf 1531963) (lf 792724804888477732) (lf 1531963) (lf 1531963)) (lf 6510288969) (lf 3457297)) (node (node (lf 1351717) (lf 105565330604086) (lf 1351717) (lf 1351717)) (node (lf 106115691405495) (lf 8707718984583891894322) (lf 106115691405495) (lf 106115691405495)) (lf 942187) (lf 3391829))) (node (node (node (lf 10134610055) (lf 1008913531129298998) (lf 10134610055) (lf 10134610055)) (node (lf 95119232770189) (lf 950357389318963242) (lf 95119232770189) (lf 95119232770189)) (lf 15772262603) (lf 130307900154029)) (node (node (lf 927828394254614662) (lf 11274616860) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7852171301) (lf 792727002301153292) (lf 7852171301) (lf 7852171301)) (lf 123709085556937) (lf 958569)) (node (node (lf 14563877013) (lf 100066832859176) (lf 14563877013) (lf 14563877013)) (node (lf 105015911211163) (lf 9002857874867945439268) (lf 105015911211163) (lf 105015911211163)) (lf 679963) (lf 3522847)) (node (node (lf 8412526040113757855906) (lf 113262180548666) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 175926223028284) (lf 8929278100447367282850) (lf 3539297)))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 1138821) (lf 1138821)) (node (lf 7046766629) (lf 123159530176596) (lf 7046766629) (lf 7046766629)) (lf 125907840344261) (lf 1892455)) (node (node (lf 900812294652502148) (lf 13691805772) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 4228210727) (lf 122609506582608) (lf 4228210727) (lf 4228210727)) (lf 130306960629957) (lf 131407344877774)) (node (node (lf 46731190509573) (lf 1008918473160097820) (lf 46731190509573) (lf 46731190509573)) (node (lf 4228309043) (lf 7674611224670521081870) (lf 4228309043) (lf 4228309043)) (lf 9003002018649834406036) (lf 17114816751)) (node (node (lf 10478164998020038557708) (lf 105564659515436) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 11658630518499585720364) (lf 8781587021274110623786) (lf 11658630518499585720364) (lf 11658630518499585720364)) (lf 6510321693) (lf 3359035))) (node (node (node (lf 1409359877) (lf 98966985670684) (lf 1409359877) (lf 1409359877)) (node (lf 1044931881915941000) (lf 122607358803980) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 13490512007) (lf 860233)) (node (node (lf 1946263563) (lf 92369177608216) (lf 1946263563) (lf 1946263563)) (node (lf 105564995944616) (lf 8781289765007005958152) (lf 105564995944616) (lf 105564995944616)) (lf 131405532717255) (lf 16577896691)) (node (node (lf 7822230218758660702340) (lf 7822230222052832739358) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 450613) (lf 9002749779680795328532) (lf 450613) (lf 450613)) (lf 2023635) (lf 3252619)) (node (node (lf 15033680024) (lf 112162266251316) (lf 15033680024) (lf 15033680024)) (node (lf 8523358271) (lf 1044949474571255888) (lf 8523358271) (lf 8523358271)) (lf 1843297) (lf 3227973))) (node (node (node (lf 13221666949) (lf 11544059948) (lf 13221666949) (lf 13221666949)) (node (lf 59926403964965) (lf 1004396186398179364) (lf 59926403964965) (lf 59926403964965)) (lf 128107668906181) (lf 16846266603)) (node (node (lf 122891) (lf 113259898847256) (lf 122891) (lf 122891)) (node (lf 8929043885775664726162) (lf 8560226073697495678984) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 663631) (lf 1103514964915290292)) (node (node (lf 12282224791) (lf 112160789856286) (lf 12282224791) (lf 12282224791)) (node (lf 33539064487979) (lf 846773497975242788) (lf 33539064487979) (lf 33539064487979)) (lf 5973286937) (lf 3408153)) (node (node (lf 88255274414891845003001860) (lf 113261912113206) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140200686117047) (lf 8560226102284798001212) (lf 140200686117047) (lf 140200686117047)) (lf 1925349) (lf 3424599))) (node (node (node (lf 1122313) (lf 878307492936286266) (lf 1122313) (lf 1122313)) (node (lf 130303739125901) (lf 950367284923760682) (lf 130303739125901) (lf 130303739125901)) (lf 8634004080183119200394) (lf 1067481769849749676)) (node (node (lf 5435924489) (lf 819754091852234780) (lf 5435924489) (lf 5435924489)) (node (lf 103915996995733) (lf 846773496364630028) (lf 103915996995733) (lf 103915996995733)) (lf 1728595) (lf 8523833451)) (node (node (lf 2080612379) (lf 102265856147496) (lf 2080612379) (lf 2080612379)) (node (lf 9224227824150620029098) (lf 1044931881714122790) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 104576584825608356753915930) (lf 3260709)) (node (node (lf 1368103) (lf 123157785346106) (lf 1368103) (lf 1368103)) (lf 12953575601) (lf 7852630117) (lf 3178861)))) (node (node (node (node (lf 1138823) (lf 3473791) (lf 1138823) (lf 1138823)) (node (lf 128104447402149) (lf 950352988990685192) (lf 128104447402149) (lf 128104447402149)) (lf 125908377247941) (lf 6912794663)) (node (node (lf 2885804043) (lf 15033720928) (lf 2885804043) (lf 2885804043)) (node (lf 7449600043) (lf 130856850423918) (lf 7449600043) (lf 7449600043)) (lf 8117504253868195217548) (lf 7449976937)) (node (node (lf 83418980840616371454885892) (lf 1008922871206674460) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 105015642841255) (lf 936845489046421518) (lf 105015642841255) (lf 105015642841255)) (lf 974937) (lf 17114718399)) (node (node (lf 10551960982613777399822) (lf 9371864818334892130348) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115557187757) (lf 855787295105073212) (lf 106115557187757) (lf 106115557187757)) (lf 15101305045) (lf 3244349))) (node (node (node (lf 4630618117) (lf 116561319460892) (lf 4630618117) (lf 4630618117)) (node (lf 102815948431499) (lf 1004392886386851854) (lf 102815948431499) (lf 102815948431499)) (lf 1646665) (lf 128108541542600)) (node (node (lf 5167751181) (lf 94568200896536) (lf 5167751181) (lf 5167751181)) (node (lf 92487031319406406334308386) (lf 792724803009429512) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 8781650092566125297862) (lf 16846315699)) (node (node (lf 2080579607) (lf 7822239229252087496734) (lf 2080579607) (lf 2080579607)) (node (lf 450585) (lf 1044931880506163220) (lf 450585) (lf 450585)) (lf 1826967) (lf 3383707)) (node (node (lf 303139) (lf 9371900851529957670964) (lf 303139) (lf 303139)) (node (lf 69823216705591) (lf 1071984266475061352) (lf 69823216705591) (lf 69823216705591)) (lf 1585320401457315920) (lf 3457353))) (node (node (node (lf 1006706695) (lf 864790095440904244) (lf 1006706695) (lf 1006706695)) (node (lf 33538124849165) (lf 1071979317867429924) (lf 33538124849165) (lf 33538124849165)) (lf 7969930299079227113608) (lf 16040943819)) (node (node (lf 5301854223) (lf 139648178307096) (lf 5301854223) (lf 5301854223)) (node (lf 4094074931) (lf 792711609138135052) (lf 4094074931) (lf 4094074931)) (lf 663629) (lf 974903)) (node (node (lf 1677910037) (lf 123155906297886) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124558541550665754) (lf 1062946280089419812) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 14564368537) (lf 3440925)) (node (node (lf 125905692598437) (lf 9371900852629469298742) (lf 125905692598437) (lf 125905692598437)) (lf 140200551866527) (lf 1925351) (lf 3391835))) (node (node (node (lf 4899282953) (lf 12482723875) (lf 4899282953) (lf 4899282953)) (node (lf 103915728511117) (lf 1062965521945559082) (lf 103915728511117) (lf 103915728511117)) (lf 59928551661581) (lf 1957999)) (node (node (lf 1204243) (lf 1008905279020367900) (lf 1204243) (lf 1204243)) (node (lf 134702322573461) (lf 1044931879969292300) (lf 134702322573461) (lf 134702322573461)) (lf 1990867) (lf 17114816747)) (node (node (lf 10671579283) (lf 7822338313941447966760) (lf 10671579283) (lf 10671579283)) (node (lf 9224227823600260169882) (lf 855780697632653354) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1810587) (lf 3211559)) (node (node (lf 127004935774343) (lf 112163071557696) (lf 127004935774343) (lf 127004935774343)) (lf 1581245) (lf 7852564517) (lf 3375473)))) (node (node (node (node (lf 1204363) (lf 878304192119652376) (lf 1204363) (lf 1204363)) (node (lf 97318121808009) (lf 950373879711924232) (lf 97318121808009) (lf 97318121808009)) (lf 7822338331541218279556) (lf 15638257831)) (node (node (lf 13624254603) (lf 774702701744455704) (lf 13624254603) (lf 13624254603)) (node (lf 7449403407) (lf 950373883335802942) (lf 7449403407) (lf 7449403407)) (lf 8707854109071898083468) (lf 1657385143260479568)) (node (node (lf 117110136283283) (lf 17046683676) (lf 117110136283283) (lf 117110136283283)) (node (lf 135801968418983) (lf 8781496933888400261134) (lf 135801968418983) (lf 135801968418983)) (lf 974871) (lf 2080960)) (node (node (lf 105014032031887) (lf 123156845821996) (lf 105014032031887) (lf 105014032031887)) (node (lf 105565801365676) (lf 1062952877964492860) (lf 105565801365676) (lf 105565801365676)) (lf 794719) (lf 3375425))) (node (node (node (lf 9463472261) (lf 878307491057238046) (lf 9463472261) (lf 9463472261)) (node (lf 837764100167843978) (lf 116010289053710) (lf 837764100167843978) (lf 837764100167843978)) (lf 99135754527527676485877768) (lf 1925227)) (node (node (lf 112711552835717) (lf 98966247473176) (lf 112711552835717) (lf 112711552835717)) (node (lf 133602945179827) (lf 855780695350951944) (lf 133602945179827) (lf 133602945179827)) (lf 8781650092016033906830) (lf 7852564565)) (node (node (lf 3691241495) (lf 7084387480700872769566) (lf 3691241495) (lf 3691241495)) (node (lf 532521) (lf 7010609506107596963860) (lf 532521) (lf 532521)) (lf 9076798002143725928598) (lf 3244301)) (node (node (lf 1351843) (lf 7822257256844736544822) (lf 1351843) (lf 1351843)) (node (lf 4228309023) (lf 1099009162774216814) (lf 4228309023) (lf 4228309023)) (lf 843877) (lf 3457359))) (node (node (node (lf 9597689991) (lf 12080144436) (lf 9597689991) (lf 9597689991)) (node (lf 97318390292645) (lf 1004407181648838694) (lf 97318390292645) (lf 97318390292645)) (lf 8560262142083443753096) (lf 9224444023324234301610)) (node (node (lf 927828394254614662) (lf 10603446300) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 4094074917) (lf 792723703766220812) (lf 4094074917) (lf 4094074917)) (lf 794705) (lf 17114783975)) (node (node (lf 10330573011789929414664) (lf 7527046293573482151976) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105016045559963) (lf 9002812838871671652388) (lf 105016045559963) (lf 105016045559963)) (lf 761931) (lf 3408159)) (node (node (lf 99517413499013) (lf 9371810782835944980538) (lf 99517413499013) (lf 99517413499013)) (lf 1144019871287689374) (lf 1925315) (lf 3440993))) (node (node (node (lf 110512261111943) (lf 1008911880586788928) (lf 110512261111943) (lf 110512261111943)) (node (lf 130303739076749) (lf 1098994318964588586) (lf 130303739076749) (lf 130303739076749)) (lf 130305886871749) (lf 8523735119)) (node (node (lf 10403094675) (lf 918834384642424860) (lf 10403094675) (lf 10403094675)) (node (lf 134702322458773) (lf 6936777489418304241676) (lf 134702322458773) (lf 134702322458773)) (lf 102762974726248130400632900) (lf 1144052310303654074)) (node (node (lf 12550627467) (lf 123156577386536) (lf 12550627467) (lf 12550627467)) (node (lf 33539064504365) (lf 1062946280492073002) (lf 33539064504365) (lf 33539064504365)) (lf 2056403) (lf 3457327)) (node (node (lf 1035920284480454790) (lf 8265060189303468556360) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 1630403) (lf 15638241477) (lf 3506545))))))
set_option maxRecDepth 524288 in
private def p22671 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd440df884b03d207b4101822105ea2b3c56380f90622068404880a3013a2ab4554805b0066117c3bb872b0e521e0c00585c9057106865598ac701f206e450f8a23048608fc2ef865d0cb20d1c1b38ad3056a1e0c395877708be0a7c02a8aad0052041429d81a1096e039a425cad1037e003c024805104862aa456683530cb211dc12e884b15a50d76568860b06a206fc17d81ed001e01240288aa9159a0d4c23b898504aa2aec1ae823e8e6f2ae43378ad50c160d4439b4c3187fa0144306842092bf0ff4028860d084519be55c8c3113260be41a8898912be2b1c0df860103d2079c02482ed159219bc475caa91566060c4758acc8cdf0d444c48acd0c02257c56381bf03ce0bb40f4804915522b242fa8c3515760254128803708e219bc326829315a530d6329866c97b7194c33748eb95a20d4c23b825d11d5257e0dc82f915660d4407c86a906220ae43c087270f5a30c44c48acd07f617d401d84fd08121b9c21b863b159d0be61a881bf009a0be4568860703d207b417f8c3115a91cde336864d0ca62b4c1498aba85f301341a881bf05f20bfc56a8c31093f07a4300899285f30be4554804d06a206fc0f282131572127c55d80c1013230ba24fc351037e2f6c17c8aa9013a090a17cc04d06a206fc24f8737157601341a882f905fe2b2456a825d12be30c44c4495f95aa02b43308351037e2b341a9847712be07a4618c22113271b9c567495f86a206fc2e685cf0c02076c567895f04162ae4479c1ff0f5f005c1214737812a095439b88f305f22b2239bc04d06a206fc24fc1ed093318043058997159d0d4e24f857309310d460df824904ea09c4139825f15a22b245548abb0c8e02544c987af159a18341a881eb042608841538ab9159e0d4c5598737026214244cbc6e715a91cde0dd80f702022b1c1a78311046a1dec40182d70f0a0ad21a9cacf0bd60ff45548ac90492041c0c1803306a611c421084250aaa117429d8c0305220a3c5568acb0bdf06740d64353812a191c61a43518f5e2b34306827515a209c456482731552097c55d8993012a191c12482d511e62acc4cb8ac705ea2b542f78ab30066060c04a8647037609245108a1d143e30c43938779046a0d4c1a88737186b199405d87f30e831f643a0473783060ff4238847908e61084212856f0aaa1f5428787370b2e1f6c2da891c986300cc0c183fd0e7a1d2c3c980bb072611c421284fb068204624cbc03303060ff404a81bb069e03e411a87790e4e1cf43a580bb022e11c427d842491e70b5432381bb05e60bfc5638ad5069e1aa411a87790ef61c9c39787930f0a0e3c19982b68f5f09cc554825f1576025413a8ad10c8e06ec1388ac9049217c423b88f3006e2b1c1a782350ef21c9c3f78664806f00dc1fd82f305ea2acc56a818309fa02ec205873f10061eba479c273155200dc13a8ad108ee17c41fd82711592097c55d8993012a191c0dd8249037e23cc0f585d10c162b5433287ef0fe21c9c39787790f5e08d42058347069e13f45638c31156523ce1398aa9006e09d456884770be20fec138825f157609240df821304422ae4567861111e61c9c3d6862f080d23ce5688aa908ee17c420183fb012a191c0dd8ac90ef21fa414882350b962ab41498347069e1a9c5698ac705a2006400f810101c22acc259818305c212644794993812a191c0dd8249037e0044015805103be01345668ab307f617c423b818301761cf439f87270e5e1de43d7823508160d1c1a784fd158e2b541d0c6b305a1078e0268ab300922aa4015800f07f606fc2e785e90c0e182c0f18ad115aa11dc27e840b0f5a1ebc393872f0ef21cfc1218abb0376191c04a8255046a02ec1a3818307422b224c4c1bf00a218340f4492b851e2b2c04a8aa904e60fb4155484b90960a4c14f8abb155a24ac051823e92571964569865d144608f44958c3715720a745658363158e0c444c483d5186a265c0358685096e264a61bc6590cba24ac569865315a2175c425806903fe2b0410d8697159d30d61e980dc92572b4c5118aad09760a844c98acb0d0a035c4cb83d7125530ce32e80a9048930c608082d0985f0a445564c2d955a2b4c615c0a30ceb196412146718ce2173c33a4c298e86309e40a875c984b18645f340e58bfe18da071c0e3002e0392611c6b305ea1b3a610c22d044e180431b4c1f8152162260ec6b3183717f436447b78146194c123463d8ffa1eda31dc63d0b9a18ea60cc5a709e6154c29f4c178b4e138c23284b8982b030c2cc81b29827113c221853e982319643474a33946628d429f4c0f86c60b4c2ee8246981b196c1214c0b8cae1a2a604c6fd0df6179a603cbeb034630160bc802888bf18440f8445988be149c22c46578cae19542c44c038aba05aa600c7dd17ff20443e34bfd8b1e06242d88bfb8eaa20443ee47c188da12fa39ac7350f812fe6092816a97ef16a4215846509c212e25fac42b0b4e139425c4bf38df21adc1684ab7956e082c56146938cb2091a348c6930bae1a425f8c5a502ea1bc40cb8bef8e0a1d943f2881897db05c41c0835686df19742c4436d86de161c1b64beb829205dc0d14be98d0e03825f3c5fd0c6d2f9626b80b501e12f8e2cf85410b1616ca5f0c13f03292f7e2cf84df0a9616da5eec09b013e16225edc5e10b9e01340f64bd982020b3a5ebc0470185) (ReplayFast.packedGroup 6 0x2b2c14a828f155a2ae4394821b1325170e18b8ab9052217bc5564507806e2ad42f98095006a18fc0db810115660b940e8876907e620343bc8235068e0e7415e8c3715720a3c61d4505833a0f6a216c5970a1d04be12481c5006e2ad40db826104ca098c5648ad115520b7c2f9803503a21dbc3fa874d189604bc5598183085a109416982cd003e03dc1858247022e173c27d86c8888711c423b8732885b060c01b8ab5036e17cc01a82df03a21dbc3fa88010eda200c39f81c50ba217742f186a70d66091c56a800f01221b0c39b80ba884b098c554826115922acc0c18037156a06dc124826515a217cc01a82df03a21db4401873f038a287c5118443001e008c048823b03c602ec185847108ee2b3430484250842179c28286e3085a117429f861f0c320c6455c8ad3053a2b2a221c263155209845648037156a06dc124826515a217cc01a82df03a21da44068775038a288c12386930cb62b4c2218acb0a0e2ae418f871907f21c7a283c1c5187d110e1868037156a06dc18b8ab9040a184c0f8829f00aa3114556440b982618da097c037156a06dc124826515a217cc1318aa9006a098456482df03a21da4406877518961dbc3fa88010eda200c3f881c5020204bc17b8ad5189a102c565844315720814283830d057e170c12386930bbe2b4c014861300aa07c22e1c037156a08140db824904ca2b442f98263155200d41308ac905be07443b688030fe21da44068775038a008c11d8c3d0c1e170c30885e70cca2b3c23b85ff1599141e0808037156a0b7c0e282d30d4e1b0c27d812a8887071418b82d3181e176400b82008817040401b8ab5036e17cc01a82df03a21dc43ec87b10ede1fd4400876d10061e5c3f881c51442287c50e8a2307ca0e3c1c9834d02e2061409584fb08161b0c56686e70d4e171c1fe8507159e0b4c33285ff08e211cc210856f08861f5c40887f90d460a7455c831d063e14fa626c037156a17cc007804f159a11dc332863f048d04be080824904c22b241328ad104c62aa46258037156a06dc2f9803505be07443b787f51002071416883a10bba1a9c56a86c309f604bc0078246989700dc55a81b70be600d416f81d10eda200c3cb834706c62b2c1f2838e9893028c121439184c62aa40c18390988f0a3c565440b87f611dc2054c45833a0372240c58917ba12040644c438fb21ec2620c101008e04a261fc28f053a2aec3498ad2987b071401b8ab5036e091c00f80a305a62ab4186805b03e130ee56583dd05261c5c5694c39885e00a2204c3fb09fa102261bc1c50bae1774100801905a51eb65698297159514263018037156a00ac01e8039006a2b345598aa907fa14243d642eb836e17dc17581ca985b155429f4997809e142409845e98c3e00dc55a81b703a207242f482030c712576326866c925705fc0be802891e701a410047258e4a002a01bc037158123ae0be83709097186422f47ef83720c4415b47ed8c0e19b23f4c3fd0f5b1244212478587f617d427e840a8f07123c23f85888f0320343c0474b8e2e0f7239bc4710e6d1cf62e587ef101a1fa239bc4fb09fa1cce2128acc8e5f0ff4212472b80da14fa394c06903fd1c9e30f8ace8cdf20343ba4651837e014430681ea893f186431c44998b961ccc3f6445f8e2e1a321a8c66b05f3193c328858883f3179c01481f90bce00a4371829b82a20ca20f1c01f046e0b420ddc1bf0c161acc0f68011059d045635986ca806f06fc1a882f9156600dc16a82db05c20ba40f18ac715922b54109860b157207b400883a106b60a6a01bc351037e00dc10981e30be22aec22f8acb093207a400681ff03f6187c18b8acf158e04541a78ac905f6265a08ac351006e17c455d821308be2b2c0df849903d200340ff862315a6192c0fd8317158e01245548095061a06ec0f18989159a0be4559811506ba0bec3c28ac90e5e09443bd823488bf00dc0dd821303c6127c22f45f1842606fc2f881e90b9a173c47941bb8426078c1a881bf037606f455d8ac70be207a42e685cf03fa0aec12045f1801a003c0ff85d70485127e10981e306a206fc1a3849f1576090411f85cf001e07a224fc34b06aa127a0f1c35113122b340df81e703c6079224fcac705da2b2222fc351006e084c22f8ad5037e17c4024849e8be30be41a88037042626240df85f1061a0c3c56382ed159223ac30381e9001a07ea2f8caa905f20d4401b821313122b3422f8ad5022a0bb456488eb0c0e1b9c56785c98c3e18e208acab315aa13f42fa803b07f62b1c18280f906ba1e04393874b0f5a045c08a840b01720d0c1a083f312b9117e01b821305f22acc1a881bf0c1607a40f3800f00920bd417d8aa9158e2b240c180f906920c3c1f282b50f021c9c3c9838d04ba09445688abb06cf194c121429b85362b2a1aec0f905690a6e147829b157500de1a88ab9006e0d7455d81bf15960a6e14e829b18590d7601b81a195960a3c55c40378cde2b5455c81b905f22acc1a8873715a20d7456481a11576094c1b3802b009201445548acd06a6060c04a85f108ee261401b80bb158e1cf407c8311069e1c9c3c082b486cf19bc56a873706ba2b2456881a11576094c323860b157206e417c8ab306a206fc0f682f5158e03e4188834f056a1e14397877b125608d20d0c66f15aa1cdc1ae8ac90c162ae40dc82f91566)) (q (ReplayFast.packedGroup 6 0x1d521c9c06f01e50e463f187e510150d960a3834d8dc20c9218fc18b0eba20543a941cd807a073218ec59b081a143218dc09d0ce90c6631386250a7d0c5e32c868c846b17742f0810305a1078e04e80c083a317ec31c41a18bfa18e2097c653013a09bc122400380062b02065c61f11e5031e0538588812f031c00780ca80070fe400182aa812b188c32c87af040102463298240800700dc55a81b70492000c0aa809104c209e413b8abb15a22aa42f98647006a025404b8acf041e07343b4876b101a203c3bc878b046a0d1c0978acb07660e9c1a282e505ce2acc0c28ad4825f02441308abb04ee2aa404a8249006e2ad40db827915a2191c01a85f3012e2b3c10781cd0ed220343bc8235068e0fa434b8ad30e2e0f7418b8506812f025c0488261157609dc5548037156a00d413c8ad10be6000c12481b7143e288c097835b07d2068455c8205039a1dc43ec82930f622b4c30c831903a22b3423b839d05e20bbc56a8785156507462ff840a8343071418b861f043607f2097c09104c22aec0e28acb188e2ae414a812e812f02441308abb00060714294853d0d6a05ac08082ef05a22f641ad831f034102460018249038a00dc55a81b7143e288c56482df01222aec132826315a22aa42f9803503a21db440187f10f2e025c56986410d2e1994567847108ee2b341fe85ff063a0d1c18d839303062acc080804f02c2110c1a6812503c50c6e50f8a2307c60f94565831b069a0c660a1831907b50d362ff83fd182610742108557009e05aa18dc61b0d6a0c6c38a86e4863b00dc55a80911576099456885f3012e2b4c0db824915920b7c1318aa9006a07443b688030fe21a5c56786410cca11dc56685ff07fa11c43cb8003038a287c5118391071e2acc1f28101009e2b2c221842106c605840928c1303c71ad41684185838a17a2097c77b1559025e0488abb006e2ad40db824915920b7c1328ad10be6098c554803503a21db440187970cb206140978ad503c60d8c56583e5012d0bae30486ca825f00dc55a81b715920b7c2f9803503a21db440187970fe2199423c84730cee00dc55a82df14422874511812f15960f941c9838f02e20d3417541fb8dce1a8a0c2c0911576196433b8037156a06dc1248ac905be099456885f304c62aa401a81d10eda200c3cb8a21143a288c3218645025e2b2c1f281fb15aa0e4c1c78171030a0bae373856f0fae20443fc86a283f709245648091157609945688263155200dc55a81b705be17cc01a81d10eda200c3cb809683c71acc0488abb038a091c00f81e305a60bdc212412f8cb207141b18717048e1a3434880a30152188425c40978d6600dc55a82df049207141c9838f03060d1c559824705ee078a048c09115720a4c5698097054e00dc0488ab9188e0a445568231143e288c38b87330c9a0a2c04c819d07be03741b2800d182a195a04bc0910b862ae2048c037156a2b240e28091012e083c567861f0ef6171c55682951595025e01b8ab505be000c0aa824905d61dac407878b025e07140fd81fd00d2188c18e40919592092404b862301220c7656982991559025e00181551592080c1248037156a0b7c175876b101e1e2c0978769101a1de415381c5036e08040348aad012e0a54565829915a61d2c1a382350c7e117a097c037156a0b7c1868317068a0f945654003838a142455c85ef00d2000c0978abb0492287c5118737159207ec153809104020c5c18e831f15960a5c3ba8ad2812301a40fd8727006e2ad416f82eb0ed220343bc85d903ea188c569864b052e2b2c048801f188902460e28037156a06dc1698347046a024462241fb838a07fc0fd8623062e1eb23bdc61f04361ca2393c1c5006e2ad4101820f0e4e07fa39bc12f1576142455c85ef00d2000c0e28a1f14461cdc565829715a6188c1008729063a0c7c15387758d1e12d429f85bb0e451cde13c8ad10a122ae42f78069038a0c5c0fd82010436188c567869715a517be2848ab9000604bc55d8aad052a0a645658ad30c46117a175c037156a06dc1754509825e2aec62385ef185d0bae0e582eb039217cc56a850915a117be1f685ee8e67212c283c22b0a0d1b0e05284b10d4f0374033853e8c271fd43cc45e982020bdc1d04003825e2aec0018ab9051e2b2c1498ad30c260a4455683ed0bd20f4c0d645e9833a17a41ef4613825e2aec0018ab905262b4c1478acb0b860a9c1488aad033a0f842f4c68701c5170e1478acb0a0f0fbc1564003806e2ad42838aa904ee2b2416f827b15a217cc31f85d7025e2aec12481b70b8607440e580030406171c56583e5069608d43bc880d0f260e3a2e3c1c5062e07f22e1c277159218fc1248037156a06dc3b4880d0ef2171c11a83470b85171e2eb81c50122025c556806903fe0804153831715960a5c5698be90e3d170e31f8037156a06dc11a834b0b8e2b2a283c63f025e2aec1248037156a06dc01a80950a0e2b4413c864d15922b4c16f85c30ed220343bc8235052e0d1c1498acb1572171e18b8c368b87092401b8ab5036e07440e485ed040a2b3c2f48ab88a0f04bc55d8095006e2ad401a80ad0c7e175c12481c5036e19842f9828b0a0e0d1c1ad823515961dec401876d039a0a541478203155a1ca455c4507849204bc55d8037015a198414585070bba175c0e282d105a60bc41cd8ad50b86) (q (ReplayFast.packedGroup 6 0x31d623284b68da71a0c25346cd8da617443664c558de20ed44794c078ad6128a5fec7310b95102e626840b10322fe6340870897e317fc210447388e6057a14dc1f30535205640a86e89447014430681ec902b146c21d480f85760c82406c04f0841202634083c10e1111f623e8588900f10ac22a48038082011428647fd82a21fd6032853e8fd7052c01445a18b4231d2212c59308491db62c9876c8fb316b460347d58b3e2ff23e9c17518a9141e2c585068fa30ef45f841cd8bf207321aec59f144502460e18090812b070c04a41bd837a0d72383c55717f1065e2d281968b6f167c2db42b9837a0ae215bc1bd056d0ad60de82b4880f0fec20341cb836e072a251c5a10945140e278850289ff13c427f45b58b3e16d20c9c5a5032506662d281988b47168c38347038b461c0a385c5a30e1512a62d084a8894f168425344a18b421282252c5a10949073e0db81ce839306dc0e4400b9006002a3cac80f0f291dae407876a8e8f1ff43a3472d90121cb23d9c809100d15be40a856e8f1f20543c7477d902a1df23cec79d0f651cee3ec873a8f1b1fd43c6474d8fea1d32392c80d0e49172e3f585ca8adf1f542b745218fa214823e7c7d30a411cb63e7852080171cb40054ac18de205d45604c7d8c2207c60dc81f09327167c4c94c7b8bfa1b2a63cc13f032b16940ca45b18b3e16c2285c5550b36142a384c5a30e111e1601d8784819707040654c4983863122394c1c10e510c6e0e1831a8f6f070c3db4c238c16308a1d0c1c5074106ee17a81ba981b070c60647c18b521f025f9c1c517e51a4e0e1869283db06fc0f641eb837e07aa211c3fd08451ae627b86b8820b13e408241e7837e079a0f4c1bf03d107960df81e484030704100423f838608fa0ffc1c103fd07f60e081fc8a2713cc289450d89e61432288c4f30a2111be200846e883f0ff420f4c7781362f5a210c3fd084112e62d484b8886b0ffc21a42478386091a120c1c3048109160e182448487070c12144bb8b5212ea25bc5a9096d12f62d484bc897f16a425f47198b561c62563c003158d0b460e282d085a7071416942cf838a0b3a165c1c505950b360e282cc97b307145ec4ad187a62b42097c1c3025d1dee0e0877a9867070c61945f184be17c25f5c5ad17d5068e2d681a298eb064c2b584a298e7119424d4c71807e0222637c5a9085614fa636c3d3029e0c92230c461015a126a54cc4fd153131ae03780f48c83167c3204c6986862582554c55b0e451d7640a875d155116ce2cf85b298cf05bc5544c6588ca318e2cc84e3092931864c48300989b169409b8194898b13146264c5f89b21a8a62ec3a707cd316e3d187b590121ed23d5c7e70e9e1d6e3d5875a90271f6c40a881318b31bc41dd85ef8b4617ba221c58f0de205c41de84430a32145c4794c0582ee301262bc5af036531562a486f1077a110a382c6f10b461c12280c4f10a01314e05a818c98a30f6c3d04c4f966e2bdc0c18b9c989b10a421f4c4b8f761d0a566c5951599311e0df8302884b04442124c458222062a617c303185e0c12398c00b0fb21cc261fc58f02de202e2d2880a987b05fc33ac1c30ce930ee15d830297c316941e18be0986f13c40838502985f01340f44aa98b4a2aa23a4c7ab0e911eee40a87ba985718643454c15807e03021b3c1c306cd304e2b685610315303e266858f0b3e118c5a887430e8e20543fe87bb0fc2128c28a85b097df13c42a181110d82164c281450b89e6142a5a8c0b5098603c218ec4f306392afe02580c08ff71ff43fd4a218dc228843eb4207957e2dac1038b50956f2dbc1088ab68eff1ff43bf4ad5821a062a287c4f30a1d1ebe2d280d10f5e0f9a510c6f907aa05ec5108ad095a71bc4560c3bd11e7168c56047e586fa0f9a3b2c5a301a2065c3b287e5103223ca08fc127023e00a2568c5ad029e05ec0d1470587761c12085c1710702042c0c54acf8a7614e41924acd816a06223f1c4650b111cce1d387330fc50c8e08885930d821092190c3210a7a0c8a560cbef03292aee2ba857706e12ae615d83d506c920461ea864a8f2320443c84ab58db61b7c2f346438ada190a3d4c7ab0f512ace40b87bf8ffa1efa556c16f0b4a15242c785b30fb620543ae8aa9877e2f82511c5490b1e16ca510cc2b06e5287e1598bec8a1f04942874a1d80ea057a4c9c54709b616c2479c6810e1119062c7864090971a04351442d89e610b2405c641026e1f9c0ca87678f561d9a3c3c8090f0d1d4640487508e6f1cdc3ae48018dee1bd42f347f98eca1cce39983e68fe30a645d047d78b561be41eb87188f9313cc2cd850e8f8f13cc287450b881a142a3d8c465092d1ebe3d3840b032d1eb62fd866c8f3313cc28547978fca1f8a3a7c17106fa062a047c3db0e9d0236046800d011d1de62d280d103311dd633b86a28edb0434212c4f108491d5615d836c8e970aec1b844438b46110a39bc8150fb5110e2d987db102a1d7440984428e671f943d34727902a204a325c2bb0649191e07481888c87168c36c83c30e0919062a585b28bdf1a0438345e98b4a04fc15983b506ae1e44408875f0329171e215845c8b871f745f1450990121f22283c4f10a82140c6008be288e71f1c408874e8887065428f8704884b140c3e488090eae062a20ec2bb0745102e3f2876487bb2fec0c543db9022) (ReplayFast.packedGroup 6 0x35662d485ad014601a40734d5785c20b945b34d559522083c5294ba997522e0c14b8bbe9aa701b403484b89aa31acc1674d25807e3492659c64d0cd5114622885ff008a108a40bc5470b6d1c0e03487c48a2f15343178cc68943132c33f88170e06145c28d85b11966128240bc81710321efc3cb84a10a2a16c26a7caef169e096c5cf4d3f8482091c04e828c96e315245b885b69a3b1fec3f04b719a3a1f824b1c62f12c52d6e5ad825715f92d965ce8b5504962df25a6cb9d15ee095c5aa4aeb970a2f041478b7095d30c2c570c10105a509361268aeb15d2093c5704aeb84aa34fa126cb0316ca09345c54ae395c6094412b8b4c95c72bac1258ae29a9b003c00f812a9a97003400c812a9a93066c05080dc8193008c00a80c89a8f0594044401b8036007455a4d458c0e07a26a1c7490fcd10961c084249a8302d407a41e78c16079a69fc25b169534f602481e4997732ec0c94d3b97ba2f8269ccbfb031934de32c82409a6b01ec0144d059a0a042a699c01f026134c65ee8d0d018134be2a183229a5b181c0f3418f808e04c20c3c1870ac6063a695c4a50abe16c2694c58d09a616c2693c0db01b200a2692c0990185348e04e80c29a4301342894d1f809a01442864d038baa004c2f281290d961f1a3e2c2010dbe188c38c43c3827e1b5c2a483c30f8a340c2d94d1d8ff61a822b2c7630f7e1d842d280d308521cb42b284a29a37154c2cb8d150d662f6468b4d198c061b2a689c7991a261f1a68bc6cb0c12143268ac7c70f320404689c04f025134462ba857706e5343e5f58d0f03461f642c284330971343e29d814d097211b4014431d8aaa0c72686c04700961432685c761195d34266138c669a0f14ac29d845a99bf182422d47ff8b161ffa3cec79d080d334601f80c2994703440784c0d82fa0b3a600c6b7059d05260a681488aa310a42a84ad38dee1c624b0c2830f6e0a32468c8d112c22dd412b8ae692c3092c1268aee91a32d3c56f8251169122ce125824f173d21465d18afd04a22e0a426c04d0fe7182c0f644538a92114a2a8c0751945114e2a1855111a1111e22984470a7d187630e861b0a7d1f461b88c0d06d91f3613783668f8b158c2b088f28ef30a9c146475b8472179a34fc6c111a519ee26f85b48ccb15243ea46498b1e15246684647878e0e5415d8aba8c8b04fc3bc45c398022fba099c3db0b8504b60998011025917c626a80b50fa911ce30f820080e701cc4ce440b8daa0f14205444181a21f42039c8b7131e23b422081a90c8a24b468385a702de04dc36a884f10a60cf45698473130e263435d82bb072a0f1c325832106da0c0c182804d0be204ac00c84f901fe052c18c83711812076c3008961011218c40398ac288e704dc0b78545021a164c23985030f8a1f34613875b0c8e064a322c98f0e3626822e5c0490181167e05180288adf01fc0144441916623b466f899d1a0e267c2c984f1131e167c5f187db0fba1f7c3f0872717fe1ecc3da87510ff622dc4268851125a04345f783cd0a0614044c386bd0d7e137c22086fd131a05c43ea80b1016a101c621864513421b5437887030ade192433d85ca8c8b1fcc37086450dd61bcc38c85cb0cca19dc315869e8c8b1fcc2b78d090d4219143324d098c9219f42e546fd879a0e5437e4d079a0e22da3aec75d0fb530f615d86f919c61b841b68c3d0e311fb632987ec9a0f0cdc4c54d0597f61902681c6430fb53406200858899ff182c3644cfd81aa129a67dc58b0b6133e606880f299ef14f40d1444189be11023bcc3bf0ef133d61da81750fb6309c63c4cf38cba02a4121464b8a5614a41e3864a99e305d4677c3b9032d33b602481ec99d701fc042802899d318cc31a85e699cf172c621840699cb18d4207845499c70aec670c6f906e132a60698ca90949337e0c881ae99bb034c0c9499b82ea0ee462648b583d200340ff48b3916a22cc2a5899a916b15142a088b48f3b1e743b94cdb8d121a1c2f34cd9886a14fa62ac13f18a932c6658819299af03440cb4cd58bfa2f9c669c5d90d9533465fd85b2999f1ac43654ccd81320302665c6f90e31332621584b6998f1ecc3da8814998b05bc0c54cc38f2e16d2660c60908451ffe3ff8502997f108c302849a997b19843524cbb8e6e16c239ec73d0cc932e634186a28d730b1c35c4cb78a4e14ec0b54775819a1dd425f46d381a210a43694cb58c1a1cba60ec301183a0c2a659c7bf0fc132c628e84a2995f0ed40ba8c78995b19fc655c4a7094a1474654c56b0325329e21584e8994b018c114444180ea110223dc40308f510860258420994704dc069815f0ea21682239c4730a0532863da843e993f053c37083d90649327637083d90e3131560ba8c5499331b5464c4c9b8f7e1d8a61bc6bb186d326633f8702957f125404c8abe97c3011c06045698ad21c0a321cc270e4e190c5f046fd82f60aec568837106da1bf46244c978daa1c0a64ac17b0345324e020808a9923007c0944c8f8bb21b2263fc14b18fd1ef605186748b431d843de85a08883152c3178441087e147428d815f09fa1ba2646c6610d4112ce32b84b308dd322e2348496991314ac0d14c878c0619b23f5c1510fd5321609b816f0325320e61387db0b6532062c785b302de1f6c61381928fff2ffc3ee85b28e6b1cd43ff4149829200a263fc2bd0209)))) (q (q (ReplayFast.packedGroup 6 0x14fa520c2c1020928f657e84fd15b504160a08104947307140e08326946f14bc27b82d1064d28ce5cc8ba309fa2cd2515c30b06021acc1694265838209922f4c1750bd1289e2ca8c528f5f0eb43d748098082351a36cc6d9101128961748d5694370f546714a198b1e33124efc0a3047d07360db81cc8d6b1ad42ee85d90d1e1adc38c480b8aa6202a426c2ff10991fe63fc819689b3264c26c87e10ff61a92458c2bb03b6076445849d189e630b2257c4af0d1d12ce2c480a50965204637088109393051c04387069303019422284348fd31fa4185497b80ea03ca4b8c8530cc6223a4b5c8610d8222524b4c0d3164d252e1fe840118c5251e2a985970f3124fe1fe85e30ba6155c2868799024a1b2a49ec6ff0b1124d634684be9267087c0f441958a3e0652494c1c7049a096457149259a7e0a12490c6e11241248e2ae84568b17162c69c8cfa9243051c29f48e5870205c40c548d9829e0ca245ac1d3054e08ba458c32103e607d44958c0906e1224e1cc81d30605202e2cb850c8edb15143b645618ac215b4405483f8616180c3f4c3010d661b223e6ca8514a6092c5324795950a294c12c8a948f17012c30287e88e97187c109860111691ab606880d512a11aae04e87cc8cbf197c2f3469580c60222342c0491a8914de04e823e8a6b01240f443df945e294c12b8a8487871804111804303d10a8639d87708527237c48e891f0786240a12fc61f03a1039e0738d7282e7188c0fe40e782e6039c1fc8a4107be357c54b825f15220a6453282690d2e2a5212fc3f91abe2a5c07383df02e6290412f82030c3e07fc0318a19053203a46b14291823631fa12fc17301ce16a42d585350d22097c1498a4514c20a4453e429385420a7c1498a3c854328e414c8a5a84bf097c29b868514720a841f78a5e8d0b0a7c1028a368a6f29841028a568a6b05cc0738a4114ba082c548829f05222a5c6158a6487c315ec2bc874a87bf294c102820d0406355452e829d14310eae03181fe853b018c137c61f03fd039e07383f11ae5039e6b98d7101ce02b414e81d3054e0a0c6af826e853b35c4073857b0af216ac2d385ad053a0dc415d83ab1536239c1ef83e1130224a461f88b087bf169c2d681af0492039c6b983e3053a0d1c6b885790af60dc415d83ab15360f7c3c582d50b4e16b40aa834507c223941e188d887c316a42d68183149605940718a1b01d2290a1efc2d50ed61e546ad838d14aa060c1798a4a875716b41d585ab0b5a24a41df896887570f141e08920853b0eac0b9829d14850eae2d583ab078a0ee44b843ab8b5616b449483bb12450a762d485ad1add0a560c188e6851f1b6462a426f952e0a74544426583fe00742f342618432018c07dc62303fd039e0738399073614cc29a85ab0a6e16b429280fb04ca03ec0738a2f04c228ac14a8173144903ee0738399073616a42d6827704d629941378a89052a0a3c52080fb14b909be2d585ad07bd09961ef8a3284c701640f841738b5216b407140fb80d2358207bc5ab0b4e1c72073c5330a6a16ac2d385370a4a099407380f704c628cc1f7872081ef039c13285a90b5a03dc5368d5f15420a640718a4281ef0fbc2d585ad1ace0f82073c5a90b5a28bc07b8a651abe2a5c14c8a410132039c034829314b903de1328a2f144e25ac124826f05aa2a542f981cb0ed21e0454485ab0b5a03dc07d869507e216ac2d6893f124a20fc1d583e081f7169c2d683e3036503de16a8a950be6072c3b487810cde2a242d485ab0b5a1a141f183e107be0c341a3836315020adc15a85c50d561ab400380fb02e607c452e8d59148223cc06b897b112603da342c2d5152a17cc0e5876f0c262a242d585ad0d0a1a561a38d6c8d0b2a1416a838e87570c3407bc09d03860b5429a8537068e0d8c540832706020ad40f9804701ee00a2132c96b0af615e41d2894706e60dc415d826507560c4c52e8d590d2a29041508a96875716a42d585ad0756248449a893d0d0a2a5c615869504510eae2d485ab0b5a0f144e880d71ad509962d5826504c60eac49983c5075a25a43bc89c892670eac2d585ad124224f43bc83af12650eae2d585ad07820efc1d5894b1251251e4b58a4f14ea099413185ab14f2251c6bb8971075a1de44ef4d77878a251e53c85ab0b5a251c49183af0ef224fa53cc3bb0b560ee42d68929074e252e3bc894a94eb293c517809d0d262a5c14ec29d14ba35641508a40949f16a42d58a4f14ca0a5c3488a96949f293c53c82971aee1a5c53a4d77853a0a8452d877b147929e614b8a2b04f629e2527c5a90b561a442d485ad14fa0a540718a44944f25ac5138a4f0b5216ac2d680e30d2228dc14c8a569acf359c1ef4d758cce179a6b0c09901bd289e4b58a2704c6294a34ac5a90b56196434a4c2b8b5216ac32c8c2a92d735844b54d6d87e20f7a51ac0a30d2528c60b7858f031125ae0e98d6d1ae235cc5178a31145616a42bd85790b5a0fb40718a3506e628941a5896a9ae7169c2d681b29ae3169c2d6839b036535b60e985a90b5a35b46b7c92701a625e26b6c2730b5216b46b5c0e31481359e2bd85791acd35a62a485b699f7150467d4d6785760dd24b5c5a90b5a248c069896a8d2b188c34a4d6580be037a6b1cd6114ca09cc5154d6184be099c5174d5f8b5216ac3484d5d8c461ca26adc0350391) (q (ReplayFast.packedGroup 6 0x155c2cd8d170f91312e329864f06e52fe625b84bb0866037233ac675002e07fa5a8cb5115f2095c6a74b5184b2096c5774adf96ae2b7c12e8d4e95670c6466c497b8cb60902403c4e1100d1c2e2c684d50b69118e23184c301aa12946258b508b8f03fc094456d89e6377a2b4c3af17f1158e26e897a8a37021c2e344db89b625ea254c6e10e31129e25384a50a3615a20c9c4cd0abe1f6c2b18192880f06640cb851d0a3e15ac2b684a915661c2a016c02d0bd611dc21c8406903309a45c346d990321b62212c171084934ae3298c4899ff33fc1824cab8b1e16ca53ac151064916de09a853b14e9157e3dd8c27195514563b18d2b0f7e145425341938b6a16dc2af8192820b05f408246b98dba1ae2686c65d1a8d1dd60768774916306fc4584d0389e634c2663c0251a0515962648564995315346634195878a1a040ca43178c460c5a5fec0a31a19064e28c81928ac7158c2da419381a6064c25245a381a613342d185b5074a1f6c38c8c270f7619dc654481784360ab2384c4db102d168e26685b517fa1f6a0cac7db184e1c9c2d187090ada0652368c60b0da132961448ca5050537be32287370b6937b602681ec9b571fcc6d581ec880310041fe849c998713e427b82ce980f10c425c4a9b88ca2a6a09bc3c5026d2066661881897fb1eec61380d30332065c28e8c0691e707bc19446f3810e341a2f7c6f317f915866138cee826f158409b85490daa17bc4794d078aba341c0b54deb83a60c026f4cc1d045d320e6418cee9a0313d46804de7907e0a2a6f2c165045933fe67f83009bc7137c2db4c6b815a31aa6f0c6210d1d377e27b86ce820b0b140824a5b838a296a6eec07d1805376e23284ba9bb30cdc4e347e38b521f8a6ebc4190a19374e1fc822e9953374c2668ca89957034c6554dd580de22d26e9c51d094d3746068897a99df05d46774dcf88ca13846644ac195821f6a658c46301a632c2695c763184e1efc3ed8d2a99df03446774417882e0d4a3aec75d0b61136631784d889a31b042684dcd886214fa2e1c5c317c5372e3178dc98dd20b8c174818a8a07043428140b9870602e26e3c7c70a2615546184dc5806217cc0e74dc3820201340984dc18be6072a62fc62f18bd290655c87208237046c52047d5820e1f52029c55d0246014a6dfc1c503820caa6dec1df050536ee31886a29b73336c38c4db7838a070c1b64db58c0a180c3cc47c3808e04aa0c9c7c30ece064a23dc46308f536ce2eb866c9b632ad429f4daf80be00a2628c3e718a20632520c17d148132fe65f84968173165405c818c9b07360c0cb4dad8d8e36ae20b85129b531c0438f489f913e074c44e4da78e02367a39ac6830e69368e059818c9a1b01a406e44159a1a030a029c4151006343468f805291e71f6c6d188f29b4b105c4a34da38ac616ca6d0c6cd0b0615d466784170c06125239ac6a30e6a129a255c5ab0dc2051c66584ab0a7d0bae28682eb0f8d367e1f1871e9b3b05bc3d7459187c61c8a268c4d10b2122e61998339068222e26cdc5af0e451f2e1998341118516462c884050c5e1f2a6ccc145085d205640a89b8875303441e283a899bf157404381d3196e1fa41858c1d19bd365e401816a9b2b1b841ea8cca888b16ac0a386e113a2111460147cb8a9a1f2a6c9c14702d536460a38d8f810e300a40ac6c1141d201605682828f9713fc3e58bff0c7a201440a4d8d86e611be32e846e9b170aec449442d8aa610b26c4c5590856139422b4c3987fe30e26c3c5bd1611361630285fb08a908ae314822a9b0730a40784d818bf618da6bfc6df0e3117be61387270bdd35f631784d10d4535ee2ea85e50d95334e2e68cd29af3174c2f186ca9aef08042188623097d318e2e68c62927b178c2ef8401127935ce2e985db0c6d35c630e86368197089c065822e926b176c1ff85df080224d258dc0d1163532d60288cb49adf0cf46b6c337134935ae02681ea9acf01345c34d6383a60c2a574cae90605358604c80dc9abf04041684d59950201fc1174d57886614fa6aac663016e2be26a3c0a9048d10be21789d09a8b194c1224d3f8daa1102671c22f044e187c5f34cc583a61de2659c0d11629258e318896297e3112c5f84ca782020dc2652c60703d531fe329866a98c7175c3354c558ca6091a629c5290a560c92626c6b10dfd30b62e785dd0d9530ae2e785dd0d9114d630582730a69307e190832902960b4252ec22914ba08ba397c60900961cba5e5cb8d15412f1e09b8cdc97871acc5364b998c0618142894b8d8ba217743354b8b885e1172548c23715212e1e30381ec95fb08dc1b94adb8c1607aa4f8c3c5077227c2560cc270c892a8630186c8953710cc25f4a978daa295254ac5a908562742548c1f300512a06540822e951322d40e98a81994a022a53ec1d3045129e622d8ca708b129d60c980cd097d29b630586ca94c3180c6598ad30cd5297e2d586f9183e0dca52ec06304011c16393870494b706fc1804a578c5208b252ac1371581294e006800f01b9171e2ac84e50b8d1fe62de8bb08adf33a42ac84e50856115422e80450add17be2f7856d18990ea66138727032e15b42f7437b82ea0ea41bd87f8949f2d5c4598b7e949726ac36089fa948b074c113434f948a2e345e3834f179529165228b8b06922e1a522c35506962f0a521c3ff09ea) (ReplayFast.packedGroup 6 0xabc19b88b6855f0abc6e545618dba0b1c19242af855e1cb44cf8be30fb6309c68f8561131623b4157872d133e2f8c3ed83a913422ae42e189868ac30abc396899f09472b045f142af8e5a267c157892d0946265426a870b0fb615844cc8e0711d915862b0898d0e5a267c157892d0946265438587dd07b61f6c4ce8853109e15ac4d08643131616344768a27159a06cc63082e1130d1636157892d02de23b22b5c2af125a1cb44cf84a3132a1c2c3ed8c27133a155c3848991085613cc4908e5e8ac31cb44cf82af125a128c4ca870b0fb61eec61384d50b1a267438489910aae13cc0ba87d3195e32c44d0898b133210ac49044a3855e24b44ce870913220c744768107024a261c2b084a313191586157892d133a1c244c888ed02de1cb44cf858f063a047409181070b361034429884f0ac216d451887db015a309c3dd8e6109c226640c980d319ba32b433b813f134236544c545618e5a137c4cf44a38e5a267c1c08a19065b15843a942af834a1cb44cf899d11da263c157898d15ba05c419689950943380c385432d8e5a267c2c7870913220c7408387ab1a850abe4c7872d133e2674476858f02861c244c8855709e6214c427817b18d2261c1c382af020e048c08e8bfb132a10342cd8d430fb61f743f387bb07b61ea40c3818b182602b471e856b1cc2130427089990942128c19689a1084e24844c54e61991601f26a1c72d06ba267a5fdc0b50e162fec0c342af933a23b44c78c69130e0e1c1d181430e12264418e8c03132a025c04380b5055e2bba634c72d133e23b40a187091322049418e8c03132a01bc26a870b1a863502384c72d133e1c246348dcb925a1cb40d287229b5304942884c698e5a23b40c881b30fb6309c6348d1f99de2632634cc6902de1cb44cf858f0fbe1ecc3ee83db0a8e214c4278c61130e372c396899f0a3e347a630c557072a0aec3238125178a31842864c698fb6309c72f472d91da06ac0d38da9134224b40b7898f06661ebc4c58add070e345c4c341b1916e24b44cf8c6913421cb44c388ed036230fc61e83bf131530f61ca83cb187931a609b88b68e7b38e44c78395116e214c427873d066e262c5e28c689cbf19144c54e39868222da68fc0d119011cf645b834100e51cb619e88b68763133c1d846ef816a38ea376c6a10dda1bbc39e45678e36263a253c3e30359107651087bd083a0dda203c0b519450ec61d8867f094e034c203440b82de102a2b2c5650e5a159c66e4a1d82de38e4566454f8a9e287256acd1f0fe52ace2c98ad48e571cac5594e5d82de034472e4e0397f6289a1b7c36f06ed2db63598e0283cf0bec0f3415f96a608145b6408f811e057a3aec58f02de1d7272ec0b51b05396e1e7832883cb079c69081e48d530b74354419f833e02845fccbf901c52fc62448bf09cb3122404b448180961202204c5570f3100ee01d840884c703e41314e578b36348272ac017018124ce0218932914702dc05988a29ca709243384e518492025a69cc9890a21206e2c78171070602cc69c85b4894f1d9c40d87630f7e034c33f84a69c9f01a40704d2180a234823a2c1b50366050c64a4519829214fa0ccc4dd19f203443a18745184e1ed428c81989c9b1b841944e4b8b1e39260598e3e9c8f043428047058cf61c143ed4e4582f61622281c5930a05390e2c9810d03113906040816a9c7f37c42da4e3d819a068c1d283e69c77335c6148ca29c73381c3a94e1983a6386271bc0b301e9335e1d68cd69c6b198414241158c160db417a81149ad7182c6b54e33838a07041904e3182f61be41eb8372800b00240028311057235fe2e281f082e707f40b98d7e9c5f17ec3354c3b916230ea716cc330ca6031c1224e2b89d2142c2754e298136030a713c1c503860dda712c4f705a11cd606a8734814b02940704e238bba0b4a6dcc8011b7124862d589209c4305143fa4e1f8e2a14fa6d9c5cd1b6538766158c869bc314fc32b8de091672d3c4598b749c370b741738b5c9c330a9c45a82290f8b018c3e24e17805224ac57e4c458b26311225ac4b501c538560ce80e29bd3020409081d91bd10f7608383dc8ad31b542b44e1389c6376a708c06d03fd383e6378dcf09ee336a67bccf70e3102f605e80bf0051339e6db86f90dc20dcc14d892a97330fec67344219732144c3e384910aaa108232fc4f509ee15f42bf865e9c1b17fc21145c98c021722571c279055d2b761be898c849b0934571825d04a62b72354c6a9057117b62f681ce84c70c441314e0b840a073a5eac5bd17a938260a784a90b0e068a03ec55d187200a403e84568c4b0aec40783250c4a1ca23f2c3a70fc9381e3dd8c2702de32c2702ca7909d9380e17b8bd89c0311ac25f4dff8032007c0704dfd8df21c726fdc0ff030137e649d8335124d28c62c78a311bef0f6c3ee85b4997705bc2a4858f197537d62a48c809be71c2c6f8cd4301e1098e337878104c6171415c43918a9218bc4c983910dd1377e27c84f3026135ae17f8d6a9a9f028c1234d47823e10b25a8c05f0116003c0704adf96a22b7a28cc5190a3a10fa698c7c50e0605340d141598a9e14740ac843e8a1f155c2874bc5878e22c415d836d06420c0418181f503e6047c36386c5047a179a458c3c711612d9e32d824496bf2d9c5af82df17892d9e16b82d916cd345e55c81ac99b3))) (q (ReplayFast.packedGroup 6 0xa7c63e8a7b062629ac49ec7170d2224d625c892d8b7a1c82476c4f309f222de0b2812a90ab14bc29881c50382296c51c8a6714b20c4442a489b84b2092c53b471589e613e43e1426384c61ce212ac71504aa2b9c1298aee84ab097412a8b748e2b2be45bf8251173d1b0e12482aa80cf0fb438f83ed033a06cc2de85b9035a156c70a871500ce16a42be86c2833f12dc0cf84b080cf1c5c0cf80669123180c2b640679c2a1c442588717033a16f425b857d00cd007600e802301b9223639b8cee9103135c26f89fe896316a429684b10b1121d643a8a25165a0b9c5a0486f8032007c06e406780ce11b406e406780ce01ac2dd886e8d9f17f43674875944a0b7c1718b2e90df16a470f42a1806207241508078839b11dc0e6486d820204aa433ca3d15e5219613c82aa90c305ec67044ad813212b472741cd807a07323ffc5410ffd214e0a38e4c8fdb151472347a789f21e9a134c2690fd917d632687ac8a071514281403b8bea00ea416c6af18f51a1649a810a84ff09fc342446f815211ba411c94b0215207e1538a8883f338cc0fc44ab87aa12aa40ec00d1ab11f4e2cd8daa888b049422247d182fe297a3d3c531146d1e763518d1d19f51e5e26a8df28df7135c37746b98df61ae2378c15b00f107362fc879d03991a2e2cd8dd68b472adc105820915851306260820504162d52260cb47041e2dba1d8c1df0051043e3d387970cf502c62c980b1021e0622085c4c11b36042c26083b1032206b21d8c8991122042c26088890ab613d41ff83b11332226a260c5a309821c722edc3950bbe178c01185db0ba60f1c4078647057624fc1b686c904ca19fe15d88930485168e41e867f0de21be4085889106ba1f6c613858f02de168c66e86e1027e21b233fc4c1113115460e98c1c8983178c2e987d107fa1b2440581070e7a042c0c888910bbe008c2ed801d01be1c6c34584c101a6133c49644c18bbe176c345810b003a064401180df1122005426084e70116034c2a8867f11da2aba2a8c88d105a15342a844c1898220f40858891143a223a3e8c3fd128e1c6c0d5881c8aa313242a845b1816603c2085c10b10a616c443a8861103e21141a081a910dd16c642988610b621f44433833710451f463e988448b632114011801d0fa216c240ec015004e04ac448882b107a2254267810d146116c64228861103a06a42d8481d86820ccc40e4861908a069c429884510c206944408023003a0ccc3e8886690c32114429810b034e21d2429c8451b36069442942ff8f320bfc286485985e60bd428948538de220ac3e9833710d920861fe8015004e04a46bc85108fff04343ff46f1821621f22d8c821066e0d044324547816e2c22262c3f915f5042e41e899f127a163c4488549099616c43ee8bff07b60054013810b0256178c2e986c90b1e05c42a4882b112a2164086818b06f2214c18581d306862122085c891127a26744cf86f1098a163c2a484cb0b621f741ed81711056223c513858f0a92132c2d887dd07b6042c43085d30bbe19ac00a802306f2214c1a1884901863312262c58f0a92132c2d887dd07b61f6c61381711056042c430896b0316214c2628555066e21b437088b70a8e2112262c549099616c43ef87b51ae6222c3178343098a3754424496b8b1e152426585b10fbe1ed44b5888b0c5e056c26246f18b1e152426585b10fb61c9c378889a933f224449e858f0a92132c2d887db0e4e1bc444d893d0b1e22444ce8549099616c43ed8c2709ea0ffc4cf855d124221b465781a51089267e448893d099616bc6b984eb133e18bc445499f933a2244011801d034a037c4cf8844927b22644e88895148626742d3834709ea009c0118597127a06a40c04a438e3626724e8c01509f6009c4e8812b133a20f4415810d1122133c38d8a319122177c2ed868b113619fc2de8b4293a306ac4ce496b820e043418e889490a70e0c429485992d6140c085885893431574490499f81a62c8a399c37d0e660d724cec72311121c7c4ce8341105526761ff84f50ab62666490833310d926562cd893e932313d41ff85571241263606b8cf08de31bc464c498b901621344a3498787b23822496c683164924a62d781b491db20ac03a888a916f05d45e3424d92520932427cb5f05c6386a3e9c023003a1f460708ad08f57155c28647a98b5a05ec680473d8b2e24fa382c6d50e091cd61cd8cc48e5b155c6d445478b5a053c52144c58a8e1312385cdf10b611c261c18da28c870be43d645b5971a24922c6c4df103515ae6238c2e8acf1f4412185dd059d11ce1138473045d08061008c2089b710a439a445d89ae3972208c45d08b2104461c42af8ffa200c04441b1855e22dc0d8899f09b6268436a8567131e15ac4c68a55035224b22b5c2af116e16d4157873c8acf0abc71c441d95a205ec6ca86f90839136e15788b7068206c42b3899e83630abc45b88ed09b624b461f81b1077226320d8c2af09b616bc0d844db855e22dc2c6856b1316136c4c682af116e1bf42dac33d130d136e47682af116e19043ed872709b631644d044db855e22dc26d858d8682263a26dc2af07c601cc2b5898b07b21b840a782af116e23b432087e70e92137c2c686770d0638244cc80cd152a136c4c8458d8ad6262c0a785ad0fc21fec3ed87bb0d4618bc4c88a9513a226642138cfc8ad7) (q (ReplayFast.packedGroup 6 0xec25f8034807715fc29780670b7a1c6439040358a5a148c2de84e909d6121c22d400994d60f94297853114ce0c941a4830f1379001e531800704ee0fcc155400794c6001c0008a590a62148c5148035142e00ec5398009148e05ac0ad80e914760fcc033803d05e2170201eca6b0afe14bc2988a67064a0c3c38188c5075e2302004c00914e500ee01a8a171452298c0008a5900731dec0748a3a806b298c0008a5900c6086401a820f04de29ca01aca630002296410c8261145207042be84f30ae20fcc2448a47007229cc30f845115c6197c537849d14ee17f423b803512ed00e60008a5914c6098453d82190d2e2b8c53b403589fa29fa004c2fd0b81001e5318007142e000452c84f300121b34016400984320a72003c007148e00140008a590a62148c037820d02b605ac4558009005a086c531402d94fe00ae3738a728013001429180070a6201bc0b58a4702b608344558039000229640e3889114ee37143b8873b001228a40158a3b00ae01e40768a7114c609dc10d8e5914e610e4537402b80de070427a84f90a5a148c03480990052012c537802b0ef629cc22d8439117500ae27b84f30d9e08ba004c891015a03a451d802b0c1215b2003c4f309f2002451481310082013c50b80e91476001c015ca6f0bf200145148035041a073c3b88c43000229640e3857d0ae229dc24e825b08ee00b44c28a730ef60a1a003c3f7074609e4531400585aa0b9417382d9148e29fc533800514e6083c0048a2909f2265c01d8a6f000e285a004c0471bbd001e4488a77000a29cc21c825b0399001627b8c7a800307bc000800505aa0b7c16c82b70f4e29a41ad8a66800b00042f98a6300560004003831114ce13dc18684f905a60d6c534800514520fb4155824904f629dc0e5800914e500ae51d829f14f6000450b80ed14e2298c1f687171259001e0028a290002001c5348a6307d209dc155400786f20014514802b0ede1e343b4866f00020814003834502aa1c54523885502b6285c4b58a3b00b631f45398a6300130fb408b4007800215f429683e314c6019c51d829f127a29ea002c02b008a29bc01e87710ede1e343a687690f0219bc0008205038e06dc05682b5000a0de412b800914fe001c186815d06f213cc1a286e702aa29cc03983f10506045e11282ac822701044364007856a06dc102800100561dc43b4866f0f021dbc3a6804514de00f40028379038e002427c84f7000e299c167830b008213cc45b4009838e0814000802b0ed219bc3c087710e820114537803d056a06dc3b7874d000a095c0038a670c2613dc27c803b022e291c186818305a60d1c1c683310226298c0048067017628ec2388477053e29dc53d8c6302ad045e0e38205000200ac3b4866f0f021dc40228a6f007a0ad40db876f0e9a1e340028257000e299c1bc80ad09e600ec5238183022e04640aec3e314c6019c51d805b053e0aac0f88a7b0516183c0abc64d08bd04661bc81c7068a05546f38072822f0de427b88e91a320a2a01dc4f309f2010417b8130800f0de40f785810afe13cc27c852f0a620ac4188832706ea001c20f8a46800f0de427c8107030628ac477400594d201bc1fd8c43142a13dc27784f907d61224523800506b616fc1698a7f061a1e1427e80b508ea046408b815702ba001c0f88c7d0c2e1854290863d087e00ea002c1ef0a5e14c41938a670622001407c81bd0e620d1c02d8505147516fe27b84f906b60bc4168448989e613e420fc041116d0ad63548000808b00040e384891452011415a8a6904ae1aa427b84f308a229cc20f8a710d3a1b9c53b8aa114fd107e279844d083e121c14581b0856b1224514804509e616fc3978a1708a2113415a8a728e5f17dc000404580020114354ca170bef03a451d85f380ce298a2dfc48914e228a42df8a730d3a1a6c3738a6314ee29ec53f860304f225722dfc4f308a203bc50b44898ee21cec10284f30096122453885bf14e611447068a17086e00c402c80790bdb1bc40aa85c58e2a291a244c04b09e62fc42448a730e5e17063738a7e8b7f13cc3c5869d14ed0ad63738cc114fd00ae015820509e616fa000c20503de13cc297853106520adc00087770ed60ad42dfc5f90be617dc5378a7714fe1e2c5148d5b07eb092470e42b580021ddc3b5852f0a6207bc19482b70057382c01580310072285c4768a46800314bc29881ef06520adc5358313040a13cc15a87810ed2000463e81f114e616fc705803d006229bc2288a1680030814279800100b2382c2f68a170bf20ae6539845114dd0ade16a82d91986299a15ac2b7056a298a15bc2b714d229ac189852f0a6207bc19485c50572299c3f783a714c60fd44e342b98a5e14c40f7832909ee13e416982cf072a0e641558a62856b0adc53483f314d60c4c297853103de0ca410284f709f207c40008007056a299c16982cf07320aaa15aca6b062614bc29881ef0652081427986a905720ad453f85c1074e382c4d189c50ede0bf43c68a47068a043447e42b794d60c4c297853103de0ca410285810afe13dc27c837905be0dcc1698a6706920ad415b80071afd072e1fc81ef06f216042bf84f709f214bc29881cb00ce0dcc1948a6b05a60f941898a67069226f20e5c2df0be608144a581ca92d700fc27a84f9013236ba4a5c7690cde15f42968a3b00b6) (ReplayFast.packedGroup 6 0x16220dbc947101a10b20c3c3d710c1057618983111725055e2cd87e28233166c63941178b1e37dc0c3410f8d8e1f1a05dc107017503862a98d12817705c418f8cee815707d41944089801e3242039c319065501660a783cf069900f602c8073007a011619e88a6807b1c44039804512161be402c86f50aea1c3438d891d0112024c01e8039005a2462049c32f1205022603980451216069446f86f9120e016437a86eb0aea17a448183651abe00e436689190d820fe41fb8ba280e7024c04481a50126022402c80450dea1be42ba81a713fa163c4ee8171070201cc1ee835c8113024c05d804500b2038405586f913ba0e041ce86f50aea1c4404480731abe0d92039c9dd070201ca055c16f0dea1be437585750e1a1c4438d80ab13de051c1c083251abe00e46978a0e81c3252438d895681771c4402c80bb01260384197893a81f317fc2fe879881c3152437c894502e20e0437a85750dc2051c1928d5f00720c8c4a940bb8126016437a86f90aea1c4407086e1028e0c941588d5f0072152465587dd17fe02ec5f789ea8177152465587db0f1e1bac05d40e18c921bd437c86eb0aea03841c089c3077e1be42ba86eb0dea05bc07083811386152463c8c270fb632aa070c16f14323114083803913d617a44ea409381260cf402c409380b20114464871b11aa163c04988c301c21f7438d867b11a9038637c88c70dd61e441d98a1e8127011446480590e1e024c454871b11aa163c1e886f9118e05c41c0882710561bd437586e1029e0fdc1fc8c1f064a0d741588bf30fb61f7426f801f00221e3c1ed881b06b206340d88231015a329401881f51001024e37c88c702e20e0437a85830dd615d438d88d50b1e0384467809311861b842e1854906ba234c3ed87dd0fbe309c1ed87b30b6e286454a810711960bac31785271b9212fc28f80cd1be9038637c88c702e21a0c06b83b9032e132c28a40bb87722fb2055c9ef12ae2764049c3810bd101ce01c89fb022201ca044c9dd059a271c15983b5178101ce366839d14962d0202fc58f1a09016647c804513561c4402f89310e1e161c039814f0346033437081a5117e1c6c4dc86f90dea190460f83250fba1f9c5f98d5f07b61d2400f80590ac626b202cc6f9135205c437a8575011226bc05a8e4300b102260348dcf01c101ce0d28d6f117d019e1dc845c80bf01144d5871b11f21be44d489b900b722341ae4059936a15541754045867223e437c89a906fa0e9c02289b902e21ebc49881a700ab0d0445f40458b1e043c1f3403d828e357c19240398aae0baa01ac3ad074e2512019c28311a206c2018c1d705060a1433480c2805f13e4712402d85c60b84283402b8a5e14c4192400b89ee13cc36440098c9a321a003c2150755001627b84f3183500065318001149a13dc27c8005142e001c1398271145229a400582a703a600ac16885f7001100ae0028a17000229340038273145209c42c0857f0bee0dca005c001149a001c1388a6904e628a40028a170b0215fc0158a7f05c6002c4b2802d05e6299c1ba896f069217dc535402d80160004526800704e229a41398a29052a291a005c001149a001c0028a1704e6002c514402b800a285c0008a4d000e09cc514827114d2092429885231ad6291c0b582e10306056c450889f001708241088a59007229ca003c005142e000452685310a46002c4268a470056079c29a8a691452060c0b5815b000e2272015c005142e0004526800b109a291c01782030426088452c8a7300b218440158a6f08721bc439c866f03e20c3418881bb14cd00ae02c8001149a2134523802f09e6257c511843705aa0bd4378826314cd002e0008a4d14fe002c0168001149a013453f81e90c0200aa005c005148e000452685310a4605ac005802d844200aa005c005142e056c0008a4d09e6262453784fd115a001e104821114b21d2c539400580022934003800500be00045268043043e0224005806714d609c453483e5148e06fc4b58a29030616042bf8373120e242c0d283b911bd002e0008a4d000a017c10f8808800b0004526821f001635ac53f8005078600aa002c001149a087c0058d6b14fe010c0df85810afa13d427984f90ae209cc1388275015629a401482e300c6001452c8a7714520004526857d0a5e14c42b88a6f093a11dc4d782f3064e299c18889cc801728ec0008a4d0086087c0df85810afa13d427984f90a5e14c4523802d049209cc1388275145202ac5348a77012600cc0c1802900aa018c52c81b900622b6c17a832714ce0c4407c88e31062002c105873f14e602ec228847714dd00c62798a7f11ce246410584fd057100b60008a4d000f24cc1e1860b0059001665a895f089a126a000ca6307f200f401a8a7b000e29a42be852d00020f9453580670e2e24d2000c00114b200d453d8623038213dc27a80050c9a179c2fd8603005900160008a59006a29ec1308a17041a00c40038a69000a071c44d8a770392263c3b8828b0e76205c539869d14e212b451d80570c5e17b4150403d8002296401a8a7b04c2285c10680310c46001c5348005038e16042bf84f709f21a4434787170c9a29ac1b9889b07ca07243b7878d07f200244c782d305160c341a2815502b6171201ac03500770fe4156403587f219dc0008a590afa14b410c821b14e61a6c34b8a7114ee))))) (q (q (q (ReplayFast.packedGroup 6 0x17b63638da48bd303e431b45c5824e1a2a082c11d0209170615a8433125516fe05a8595074e31422dbc10f0bcd16a62d486e31b99162e27980a5021e36c22b8cab50fad15b60a3832486df30241b785e686b312841ac456982461a2a2b1c36d181a0dca157c4f3055d153e6ff8bea8a6b08d432b453181aa303a1a8c4f31b6a0d42209c4130a2114be17c866c8a47148c18145158242077c18042918b0a0a421f3c37d13e50e961cc852e84ef0f8c13b80030a7e0e94213851507cd10de1c48437036110c627184651aa607fc218862318e914be0e988930a4730dc18045218a7e0c64708451599421e8a282c6691ae90e261c481b089eb02b471d44d589aa02d42c544ef82423902263c4c70da513ae33b83ec89a71664258c4e318e512b60a7881088c31b841ec88d887db0fb43eb444d873238c21fdcb130fe22dd21f6c3d70a7a32521f0c3d702f60dda1c3c31b15bd08ae1be894481e7035426782a501e61a8c0f7806f04550a761f18387053905662a784dd02b10dd61be88c68287114c0a1833313a9050e1ba814308a600ac1f081a712a50f8638f83ed15720f846ce43ed9b3a0df44f5414388a600ac0a183ed089a134c1ae87db0fce1c9c3a483fb0ad20ccc4eb80b517ca328c0668461126d0fee19983fa87db050c229833313a5050e22983750962283c226835d016a1f6c3cb8727019a050c56883ec82870d7419c858f016a1f741ed84ad0f2e03343f087fb0fb61c9c2698941134e15a44f68987028619dc6dd896c828721cc4388987028619dc2ae8d7d13c10fb61f68ab90ad22552258c45306ea00ac0b784b1089a134c37744b19b3a0df41c389e9148226ca256c17106fa0632252c3c50ec9127e31d8bae88c30f5c3a240f18d06133c06a86a1094a03c4330846087f726fc1fd89d28913373c2158ce519b511c6052853e88b70e646f54453805627ea1bac02b13f60d0446942778afa2a3454e886504ee126a001c3250652000c10e8219175d00ae015891882b71b74192402b82b60dd401543af810e11ca198cd2305090c8e33181b082b700ac0d58a0e8057246401581a902b50c461e2845c82b7234c22d8a09016a254c26b80d10622328a09bc3bf08b900ae22988a50662056c015845308b6229419183ae8057114c452833108a6229446e891708b616740ad802b026e246a015c835106e116c01583ae88a7234c238845b02b6114c5078ad1019a282423ac0b50f2d0c8e0a78ad107920e5437e82bb0c4a36dc636889303a61b7436483010ba60c8a229c35b141d073e2c1858506e100ae1e382bb00560e543aa86e11b2a30f440887d10cb2073c3f5867f1162298418080470ef1056e4f5891911a6283c22d8a0908a605c42f884d30c821f9c3a4815b1a8102e60b880b888e30cdc4ea445b9232116c38d81a903562844469840b12a5118e34d8b9c883f0fc420f445f8c5e136a22dc471141e11361ac8918887f33d46f1443989be37ba1acc3591b3510de0598c5086b30d641bac1a506ea0d743ed8c2719de254a1cdc1710e110d66494835906ea28241e188d30c821f6c613899b12a610dc37083cf029e0c9415f8e5b1b7e19043f3874902e222542c684df03620e6c1a1897d03a60a9c0fa8439015a1cd401986530cd2179a21cc39b0cca03d4083806f0aa222d221bc8d300be26d20fdc4df03f5107e1fc8b9687f71ccc4e2437592320dd44f5414387b21b8414d814303461f642c08081024232dc490437586ea366a1f9c081044d0fb619c892e87c30e1c4da437586ea06941f0895287d301a46a443e187c20fdc1f443eb81a2137c72443e9878e16bc38e8d9510a619dc1fc81ef06ba1f6c3f3877d0e92034426f8ca316e20a8c2d880ad0cc208c41f2c28903610f861f081a512a50f8655689d487bb02fc6de437586ea24621d7c33d11e90dd649489eb11a60d642d7835b06ea2b44066814f07ba0ebc3708d950cee0fdc7188e5b046219043ed877d03de0a8a1eec701078716bc38e43af867a26da1c6c3f916690dd615d80590e390d6e2d781ae86b3275419b88d2869b137c36c4331866e2402196c81317bd0c8e37e83c70eaa08dc5eb83c7057600ac1f0864b101e05ec0a78ad106e20c643948c091876180c39a417582ea1eba18fc16f070e1eba189c4dd01a23744188cc2919090b3614682831b6a31fa165c53715bd0ae61cd8924856f1a043418a0c856b16643f140a580d614b42c484b101490ace43c883b06fa221214ec29d13550a862d682cf0596330c35b8e44853b23e41be89a8852b2d6c5d1428796f62d4c1258b9a84f71abc3724275916609d45ab8253169109d64598259149d09ce16088ea826f04dc452426384c627c41dd895884e32a14517825114c9006600c800d0261098e4f8894284c32ccc16e8b3a84b72b543cc4225803e00440604221865a063210fc00f1a65086e0b280410251084e3058cec841f1734647420d879618e424f86df1995082e1e788528413137c0cbc3b9032d081626f8df117bd080e11882a2839f0c8431181ce83fb137c35241f18d06118a0f5c62f12e906560ca835c83cf0db46008372839f07f40ff86e114e907362e881ea83972d840e582e705ca2f340c28b3e832f03440ba81970e6e35a20e5cb6105b22f020e4c1451bb9071e55c871c837b04b443683028373090c679824102fe) (ReplayFast.packedGroup 6 0x90a253c40d01c9099e04e82670b9511ee03087f488df0924060446d8caa1a32218c4310d4d0b9e1738bd288d71374440445f88ca354a22ec2e516ba0b6c59642e585b20b9459e444582d2058c29f44378b3603e2120c249048110c62d68518829305240d142a5854a08ba216c0430d29109e68684bf086635da1c6c6531a1a031c12343238646282a175c5d10bba19b2157c1290b8e329a152c03f150101ce03982af07461c7438f8155054a04b4015810d07190a9638f81550492165c2a9847105d602245f0842707f20a92213c24902aa1c7c175808917c2092423885530b4e0fe42de842715be23446d28c3485d7092423885530b2e13cc2d3842d05d630b43588c871a0606e412643a380e609241fb83a2854b092415242af855e1c721bac55714462b5420442af80e61c7c15781ab117e0dd41248097114619c420f83f716050dd60b783750aa6092423885990b4e0fdc1fc85bd084e34544274427849230b46d08c8704562b7a157c1ab055d107e33188cc87cf198c4fb42a595be23446da8bda80e70a94039840b13760cf4039c0730e390e26495802918122bf2135c4f304d50c4604d8dfa80e70a9438f83e7035622fc38f81b10daa01cc22088c680e705bc697802b083a01cc18888cc80e70f1c1cb85970aa6331c410807319a630b434686810711107619788c287cf1c7c0d588d6874f1d643a38cf886c311144fa435f86be0d84192438987f22e821becc0907cd0a96152871f0e3a06a419e893086eb34bc01542b389ae02d458040398aae051c01c87c70dba1acc19242a58e3a0a940d5801b034e2522152c2a5055f06a445442a580362322055c6e301550a76025849484ef05e40d1422b812e166c68141998dee15d44c88557024a16da01ac7c91861006e2c88da7006a10740cc827702de164c2a1801b07c608ac14e82a51b3a0de41be8389056621f40e983ad19ae11743af8763068227945ff87470efe1fec1ba85990a4603cc2ad8147057e279c27784e308ca12244f18cbf09ba13d2152cd9d06fa0cfc4b7429d82de0a743d7427783320abc01a4199806a10740cc816f03220f8c11586e107aa365433b8d17075a335c06887630bee1dfc0a388f3054908ae199816f0b26150c19c801b134a0eb46ce8cd701a210dc3af876307b62ffc3a3877f0ff60cfc1a089671186074c22e89cd0b3208ac0c48501015a100c079841f139d03ce34180f284570de40b781070306337c6c184dd1395066601a833313b60ce44dd82bb02de10742c985431b3a335c1c4875f17fe0cfc1d2898280ab11a465f4035883a367c02a8199128a05c411585930a86169c01a87e5068210dc62887a1115202d41ed855b129e1d3c2cc8107066624ec0a386e11b2601bc1d38d91129a18bc26e84db04ee138c4a843a7867e249a0ccc1a703320d041ba41998f96164c1a083d9029e1b846df8339105622fc46387e5074e05c43cf87a518a210dc3dd87470ff602b405a88cd0b3216f407888cf18e60664230832503ea0afc28241998862118202ac33900aa24c42138ab90331109e2538055834e0ce421384ad00a91116267845e887b33a42738ceb0821109e0d387ca883f138c3d8441d8036050a20bc47b10150f9e3ad837287c3130c50e43d787ee107a1e9c4c31c0d0e561e783648017180c005437785ea2f0a1b7c5930fd90ca62ab8568863f0f4c20e42fd87aa339a176c395116107ae31881ea858f165c2a9828d050a027420a42af87ce3672135cbdd0829047e18e82fd0a1503860fa832080e7165c2a985a709e6345407086b91b4a05f40a5836f0dc601ca00dc3e30e3e006c0d3811f04d604940cc816f06660abc18e86fb13990abe092880b0806165c28786bb139618bc26e8ca90ec2335a135c26b06660c7c4d2426b834e0666199893a823f006c0d3855309e60f8c490811f084e0abc092880b196e100c222806f04d606641be8d9c8333278c3178035033109ae1158945129a09ac62d8c5c855f0f8c00d811f053a367400d81a7067224c2135c62f0a9a10f2103cbdd092d047e37c81a70e7a165c2a985a709e6345c6ca83d50dc224840a386211b7e15b416382eb02460ca4036892b021f162432b84ae80370f8c38f801b06820dd44638171021e16fc466410f80360f8c0d683410be6231c1ba810f0666230a087c5530b8a17b441588270b2e169c27983e30dc20f640a78c19021e0e9c15682af115e14841038b9705da0caa087c14f0dc2118414d81f50fb220046a480a480370f8c38f83e3035a05ec2cb85530b4e13cc37c83d70b121ea4713801b0b7a09ac235846d06ee047c00681271a8e043c3628ab519b61f5a08fc5a70b2e13cc2c4846d08d6154c687814901b6047c2c543778b2e169c279841684d713cc2d3859704da05ec37c858907ae11bc1bb8d1b07c1006e0d6801b04d511c6511898a80370f5c0bd86f90b2e13cc00d87e30a9d105e45c826d82f61be456884b31b2909ae0d683d70df205ec71385a70b2e13cc2c487a90fc6119c2388d1b030e0f842a783a304d609b40708cd30d1e1f5c2de8417156911c637c817b0b2e154c2d384f315a21b840a784708bef0d042f9c339117d0dde2cb84f30b4e1624237837706e60bc617782f10859006e2d3859709e605ec37c858908ce11a41eb8e270f52154c2e28149005232540358c190036)) (q (ReplayFast.packedGroup 6 0x22bc41586311b761a0c0fe8677119e1984254898701b21bdc03483b1057112c622682390272061c1618ce903a60c2c1af86c7184a15c224fc25f09d60882244c4df044219dc25489870dee03346a7880504090fb61e184df02720d743f387e10e921fec24484b1036202cc2d880f5019a01bc25d84c7099638c41f683f9093d132e19b89c2898f1f9c3a483d1036216c406687e10ff604e43708c3d029e38cc14d898710fa34dc3ec867707f20764350866104e912ee1a1896f0dfa09f619b827c89630d743f087fb0fce1d2426f83d10272231c0bd86fd0df238c41fc81b1016609dc2d880f5019a01bc67b849f8cee025452b86a2891316340d844518bce10ee40084a90cb21934142442d813615a2214c4fb0d3d104e09c8ae887ff04e451543e7827215aa172c2df05c90f8e09c851487bb04e46b143a782720f721d1c21508590e7e09c8754873b04e450d430982720c22182c13906090c2e09c830a860704e4181430182720c021ccc13914b50e4e1ff85c086f31384244419f833e12ea1afc1390aa10d4e09c8522869b04e467f4327827237a2178c13917890bbe09c883e855704e460e429182721fa2136c5ad04d90a060178534814b14cc052427d8686259a13cc13903be0c2c023828284ef230c19a88ae829b137c11040cb8792074c15384730196053212fc0cd0726032a110c6a30d4218a4330822f18d60a320a6c14d192906762c7819d118508662c780b309be1c2a0cec34d11ad035e23284e117ee2afc639406181ae0182041c55d0105063621d84fd072105d64ef8277047d058e59c8bad09fa2ef20afc1c30b3e1f620a1c4cb0d061e72069c12501a504e61fb80550e4504860d288de823f041c0928a19026600aa08cc3371275043e2aa841281a7166c6d640bb81ae02ea041c1470242020c0b540bb885215342d2813f0dae15942d0408f922a006c4fc40659292006c46f4061898e326c678405d811601840328c1880ab15b41fb890b00aa0fdc18380d3011e01541fb805d02e20aac4ee405d87ee1c7c05d805d02860bc419b8c9f138d01760378379021a1db402e86e7026a04e41a189c712e61b8423083d905de087410c8b3681a701541fb81ac811f01541fb88c880bb1514559810d011d015602a801b07c501561fb80bb00de0de40d38055121625244fb816f09ae0e9c513405580aa0fdc1ce871f034e00f42ad80bb0b4e0de42cc89ab121622244a4816f1a5e050c401816500ba13cc66c87e30bca1b6c710892a80bb05942d384f319b2202c2ec86db1302111202ac055003601740d388de80bb015400d83f70e3e0de402e839902ea241a02ec01b0b7e0e7a02ac3f712160fdc02a8399131e02cc02e83e7012e27dc33884d71b0d01761fb810f00aa069c4a48ab9138e0e644c780b30df2156c05d85a706f216642de8163031a050c279811f0bda340c4fa8d710c5e1374583405587ee043c4ee839f034e0fdc4a4805500ce27da02ac3f7129201740a1859300a9017605d816502c616641fb888905e2143c08f880b02321aec4fa8403138e137428b8d0a80ab02ec1fb894902c616f42cc88851112156c2d384fb00aa034c0ce8c2b041e02b4258835309362604304857d156a111202ac885111209f414082790cd2199c55a805509ba133c4fa8e0f13f1015602a808712e618c40af825f175d01564fa862f093e13ec4428889010201ec02e8cbf00aa00a414889c681a713ec05d83f7129216f42cc819d015a12c41a9849b13f2114423484cf01a6359459186e7164d06760b88379044104662cc850f0d8a13cc2de855b0b4e1b84490836514720c9c31387170e561414709819d02310d5e6b7841d117d05664e1893b152e276a05dc0bb0ada0fdc48540bb81760fdc2b68159034e0c1e4d582fb867a23220acc0bb07ee15b40d3815905570e6438f888511920c7c6ec41598176069c1fb856d06f2043c46489dd066e05c44e38c9f05e2050c2c9810d0eda062c37387570eb21ed43a885090ff605641b789f5080636244fc84cf1971043e1fb871e81770fdc2b6890b01760fdc2b685a706f20e8c01e839d13562524197833b067a05bc4e38973119234bc0a386e107aa36540a1835f015630642798597021d02ee2b683f712160fdc2b6894907ee06b42dc85bb0ada02ec1bc83990e3e263c68b80b3138e0cd44b9818d0286143c38382fb028a0aac239418d82de164c2db818c81770fdc2b6830713ba0fdc2b689c71b26049405d859302850c1e2b689dd02de0de4657875f07b6289c3b083350ada0e7c4b989f703a601740a1850f024a047c40586bb0bee27d202ec887110632bc3b087870f661d7c5ff879107b61d9c1da86d7027e05bc2d2837909e2164c2a180b10f9e02ec0c6818b015e042402e84ff0dd2100c314862f0de627d202ec6d70d761afc35e830705620c541ab805d0c2e17ba2fbc40309ba145a049c09311f117ce02288f881770de405d45c9891a19c22dbcd090ea50bbe17783248b17175c2ec86fe8adb006c2b683e387c61c7c2c585b70b7f2ae419989028b6f006c2c8c33911f1162e00d8379120e069c0ba88de8a8f135c33185468adb006c1a0c341114d03be0778ad6852f2f245e882971711146628c88388ad308940c04519803621fa27ac2170b910676034819d1ac1136e31186748967003472a44af8492) (q (ReplayFast.packedGroup 6 0x16cc3ee83db00e224c40b780b109be216c42f87e10ff61f9c3a487db0406055406883a9087233e46518c8113762694057813d0276365439286770e7236ec62f8078812f00ac2a080970b1e16cc3ed8c270c8a00ac04b816f0a82163c2d987dd07b602c43f387490fbe1ed402b820307862ae41a3801b10d621a426f8ca301a233e465d80b3015e01bc09a851d0a3e04f409d87250f260e3c08f80bf1806272c317818c812f015c10183c315721be41e5802b0a8201c42c7893b0b660cd43f389270e9203344a880cf129a03d41538097036103d603883c300ae0f2c37c8203157224ec2c78335124e03344a880cf129a10ac01585410b661f9c3a487dd17fe137c42281391b6e025c0d88e19074a074c31a86330586097c2f38cdb1c01033e01585410b1e16cc3f087fb00e2015c10183c3157224ec19a89270dae210c42083cb02720d1c00d862f0722317c26c86bf0d7a19dc33c867d0932332c3b9879b0a72033c0d88dc1071e074c1538b4e819f163c2d987e10ff61f9c3a484df00e238dc33182190eea11944a740cd8056057c0a181b10c52386204bc07109be09242d880cd17ee19c404b894f07f2355202cc4431405015e015854100e2163c2d987db184e015c4d48cef1261015e02c8057005615042c785b30fb6309c32289c304060ea44f986e104160344640813b027a147c09a887b10ee1f741ed816f01621f9c3a4801b09be33e42d88ca300de06c405787250f260e3c08f8c0307f2278c139839080b3015c01585410b1e320a02bc02b0a82163c2d987dd07b601c44a2839b03622ffc3f087fb00ae24ec19a892703a60d4c0e98059054e297431482ab03fa2b8433085dd0571015e101814700e200ac2a0858f0b661f6c3938945046a0f3c0ad86e104160e5418683f900e2137c2a0858f0b661f741ed8945073606c40b880b1108a21045ff81e102721f843fd80570a0e14042f881890d7a1afc4a780ad019e0bcc14686610a0a1364350860f0cf22e62067c6bb06161b9c27a8b3680af01c426f85410b1e16cc3ee83db128a0e6c0d881710162210c4208bff03c21f9c3a481550036041c0848281030603d471f806f00ae033c6018725129a1e2403b8344850301c44a28171108a04e426a894f04e62e8c615820f18461414492427382722a0c07386bb0dce0f74519830b173a1484227895e846b31644ad422193262532101c07106b507ee09c827283c307140df835280bf01c4454805f1261046608c88a8833b155c38384ef1a69062e0ab8433180905de19789c682db0e04250413386620a3205fc58f031604cc1ac40718062366a034c697176501662ec820f082500c60d2892903c201c40ce86411ada1f6c3be803107863654568867707ee03342308e3103de080a018c19d067a06740388d6d078601c401e819d193a19dc0fd829907f201641fb80bf006201a42bb81790b8e061463b86931a420a0a034c3f9006205dc1d0816c806300f41fc83d1029e1b846df8c9d034611846ae8069146a0a7c11082d1003e00440138be90062179a110c5dd171a1ad4144892501b20124061416d8aee05dc11a8dc70b6a0b4205fc071033a0f0c26f803d193a19dc0fd829907f2016432083f70fc21fec2cd816d030a04040948d21017e3234146416d80e206741e184df007a327433b81fb05320fdc038859b0b5a0f0c01e8c9d00b20a041fc83d1029e1b846df819d053e1a3c0ab816d02ee05e41d0869304410a7e2ec86890a9e0b42110c59b0a260ff420c80290536152c652865104420a1214cc6410fba0f6c0d8858f073626a20fdc6410fc21fec01581fb0ffd078619e819d833a01c41ab415789e6055a0cec1e1033a3654568867707ee03347188461046207bc1ae87db0efa0a8a0cec19d11ae07841ae87e10ff61f6c3938ad1019a1524414882509be11d410c829e83c30a6420e88c700e2078401e8c9d0cee0a64192858f02e20e0425088cd06ba1f743f083db0ff62394083831d18be232a192c02b022210a4283429f90961a04316862b0dda325a0f0c1e111ad0a6603888be83cf159c0f34277803625ca038c0711251088605687d5084108164bd8d371939056e15f815a83c3163c38288c682bf03542668e4a80e30f0c09c84df07da01c4256815f054e074c1ae87e70fc21d243fd849e80e30f0c1e8807107da0a9c0f0813903a60d743ed877d0fce1d243f087fb040a152c26f825f04422fac33b83ff020e1a0c19b89c3139e05c42f889cd17ee2a6c132cc9308e5081626f88c711860ecc0a6825f162a03cc33b829f0532233c5b5842716ed07861e8835d0fc21fec3f3874903a60a9c09c848907a2053c05586e1064a0afc71981d3054e04e44158451029a173c33b86830572261c46786030f6e036413c803080e301c40afc27d04ed01c61f684df07860f4409c86e1029e38cc2308325057a0afc1fc835d0fce1f843a487fb076212ec1bb81df03c20bcc03883a301ea2af40c18ab080e30d741a1884710921f843fd87dd17fe1184719814f0dc2137c2d6801b00ea01c44ba815f130e1f6433b862319b610bc35086a304ca25e422985eb0c5618fc298850306de1af45cc415f819a1ca46ae8069040a187c0af80ad189e1b9c5d444bb829e137c25d8987034619dc0bc86a10d2638d225dc0cd0e5208142eb80ad1a9e0a0a1d8c4df07a2) (ReplayFast.packedGroup 6 0x1564002859702760214273850b063a10341f88b6d00bd02162cb80550b4e0b1c06682cc800b00bc0e98055054e001445a808514ba173410781bd052100160e982a70e360d7c6a584730c66156402a85a7089202140de812b000a09ec07e853e80bf073c02f836c80ff01fc5c54087981224ac014837105920df2013c71d02720f246db81a502f600bc0e982a7089a05b437c8187073a38640658239058634c401380870b36055c3d484b119d2049c5a88148810f044c1af40819ae229f203cc3bf196500d655c86f9079613cc2ab8125006a386403c86c7016101b627989910aae00a44908081024632da013c229044e38bc668828c802300bc153803900ae01c41cb83cb02da06bc2ab8db709e600f42d5801103ae075404380b1004e15dc0be893f017e01ec0a2822d00da03e429f40878aae13cc0b480870c66009a0b4cdb70b5615dc0be893f017e366407cc6db156a08e42b1402786e2009c1b982391b6e16ac55a8ccb01f2188c3108445045903e61b983711b6e0df460882c9017e05146ab40b18b5635c431b853d0161021e1b88087004f009c2f182ce810f0dcc11c83711b6e16ac2f38ab50592366405f40118aae00f42d580110b36021c07c82290f8a08ba07cc55709e6335407c8d7102c21f1a043c0870a1608bc239882d1b3104f61858101060504566db81d703aa0e22020c3cf029e056c0e98139015638cc370829b054e016422882b90cd2180c2fd830b045e01043ec8d2512c103ee07d853b08661f6207dc7c1097e16140a4402f805e239c07d81ab035222bc493871b0816260a07dc02f11ce03ec4bf805700e206bc4938077032a260a07dc02f01f606ac13e88ae81f700bc4b388e712fe01c426f85490eba249a017c3f7005d00c638d88d6805f0d0c018871b035206ac01788d71152038e0b786d50949034e15d839f101e2b3c5fe83170979012e46b88c7051e22a2018c04b005e00c40d2834311a9012e1fc804a819f0ee44ab404b819e034c025818d13dd012e06980cf009606bc01786e1079e082c2d5814713de18c44ab806701a20ee45d28a0b162a2a1c31d844704de117c07140d3809606bc067871d04162ae46ca80770c461b3407d83ab0032072440a863b158a08445dc40cf805e012c02b80d3035d01de2ab84f3019d012e38e802f009601da05cc13d0172250a03bc03900ed02e609e83bf1381012e1fc83cb0df205cc0d7802f0096015c03bc33513b1012e2ab84f3079636dc37c85ab009600d409286c70172168c26081df022a0ddc11c8abb06e224fc4958ab51c41012e1e5816d0aae012c0088185098100be01781ab00c500be38e871b005e018e1a188a6805f062403183f9034a00bc02d8907123a137c0cb815e805f082c1ca81a5079e00f401784a9019e3574293816900ed018e10581a5157236541fc8d5d01f601b4031807780ee034446f4077955628fc19d8077134223c20ccc3b907ad06364ab8d3f1425062619a8902830b10dc10641718df224ac1b9416d872e0f2c37c801682bf255c02b88de82870cbc4ec413d87660ee449c413b83be003c02a85530b2e17140574135877a0edc46d413382120eec482411f9206046619b88a682130ecc1e0890881eb27bc1c089b8818727bc1d989d8802f008c00b404b8aae042407a4017802e003c00f80be802302bc008804a815f105416640118b362aec6888d51046e004406181330c0602ba084c6511ad62b6c28680111aa22aea025c5570b362aec025851102462f645c681328097042420d804b015d042606181330c0a02ba07ac5570ca210242888abb024607345ec401d803a1a12069c55709e61c74067c1470b561b84290820a819b38a41a84035823604942ab81390a1e1cb418583050aea0ff40ef8035039202fa04bc30b012e0c1205cc63b041a173405c40bf9b6e385a05cc20d0342043a058c619199502be141828d047219aa01ac2f3006a144204bc2f31a71017e24a86ab092d00e602f8171007201c404b894f016201c404b8549015e00e44a78d291bf202fc3ee83db12761b5c02f80570b1e049405c81b103a60f741ff86bb02820e446c7894c817f01c404b8119015f017c0b8803900e2025c4a780af016305b449840af80e2015c04b85490072253c69487db0e4e017c101805b0469025e104805f80e225141ae87e70e9200e44f284df080d016e09285571b26051c27985ab13221b841e7820b0ffa056c18c81ff000e272418586c7017d01662e785d7087500e602d80591352025c01e805f00ae163c1ae833d0fc2231c3fd80390872270a01cc59b0dc20f3c1ca87190072061433b850b18be278a04bc05b00be06544f9405b80b6017e038894500b201c449880570b36163c02f855706ba1f741ed88e5020e0c7428687c908061aec066405980ae166c10185570a1e049428686bb063a100c02c80b113c501662c7807100ae080c2cd850f0d76049418e85570a1a100c066839900b2025c1ae87db0fbe309c65784df0a2e272a02cc58f00e2033402c80af132503364a680af044102fe2d58399079e1b84490820b1b261ff43138db9086902c61ae80af89be18bc65487de812f082c2ab84f31242189c0a38395079e16ac4ca859b0272034c287815b03320ddc1fc8451045612a469b803280f3074c15381c9075d015e01585c3005615042c78057012e)))) (q (q (ReplayFast.packedGroup 6 0x1400d89fc81630ba413040a5807a1c72049ca8b15322922042c59b1a32144a031c6631399009600285368047133c26b84df1409004e00980850046018c0098c5700470094011405f8dc207040e283d9029e0caa012c01300be01540df81c500490216009833900bd00966bd884e8017002c22e402380261462010c28504ea06c2009c3f7000a06c442e81c3038a02941b680b10bc206fc2ea8013004602145ae824f0cda0d3a009c015038607141b685e50bc206fc01280130042175404981cb03f20c3c43140b186fe21e2052c85d000a06c42f281c3037e07141f782751a32213a049c1c3038a070457540858046217400281b106fe070c0e2836d037e0d540e5402390ba00140d8837f038606fc0e28b8505b22d2a00ac99d0126001400a8023018202942ef85d30b360212052c0b1014a042c1fe85df0ba6222444a8005036202fc339888f12e2032405b8547160a1394202888a817f02942ef85d30cda208a058c01b107902960528722812700140118015018a177c2e9866d07f2024a057c6e71779029641e80571131024e121808b827201e2042c66d080101e612a83e480ef02645f085cb061101ae145824d036101a605280a100d60372031c0711065017e42b801b105d016e02d8baf176a1a645db405b80b61a7434d8bba80b701a45d8404584a22cc427e8b78806b00d400281b1007204e4483805b00be01142308c9f040a137c11983f916f6018c10b837716fa1b9c5c140638362012c2e48032808b00d401c890700c601144534063834a017e01a808a80b700d401c88e700c600d401c81a511be016c0158907111a2f8a02ecbab166e13f45dc405b806a00e4473890700ba018c02d809280bb23e419d88e6806b0f0c02785af035e0fe41e18d95009e01dc00281b100ba082c0f783c7028e158471986770df230f401a8a2314da085402f88df107a03440c985491bc624543ed8cdb0efa0fdc0ee82a304620bf202fc005036216ac02b805f09e6155c1158511071624840598107096a0fdc03c40778cee198426f8b7080bb001461e807705520172040c25116ed01e608b8aa701da2b62018c5570061017e2c7807107d624c2027c3cd029e1b846df8005009d01761e386cd1b2a00f4002814706ca082c16284db0c460fdc1b9817f00ba34b42e5825480bb09d446881d1031e30545b288751806258a02ccadf03c609d2027c3f71441012e1658274806b00141fb80348083288c12d4035870e09d2018c1231b2d00be099810911f5009e09a8905076a238200ec59b0811004619b89d880170b9417082d71655001601a8031005e009c00281a900221c6c1f885b900820074005404187e2009c002802f0022074c153805d0276017a005ce3303a6039c09c82a7001500d60178027000a06a400881390e360f1c15d8d8b073e191c719880f0b7a007422d823703ea07cc042804e800b009c0d480050062009c38d80350096230a01ac33702b100160188005004d00c60d580278062009c01c889900b2010401a4027804e0166018802f002200d403c80391132225c4f7814703a604e4153871d034a0fc402c895702b602ac15c80670a0a282a03cc11b078e0aec1cf85db1c66203c1f18a90806b00c403c803913b200d419b88d480f3009c01ac035034a00c401c89d90dae27bc017801103a6039c1538957076a04fc657875f0ec22ffc3c3807909e6155c09283dd06020ffc36382b102820c546c781ef010101e636b81d3054e00ac2c9854306a60ac418a81ef14fa29140b2835e806b004408d81a5006200bc09c82a70e3a0fc437c816d006a36dc193805702be22644ec802900f629143818078808b0cb448f4031808a241c05781a911be06ac453871b006102be05880af008a20f4020c011005e1c7402081ae8163247402281a5011502be4818119008a240c48e8549120e01b621f8120808b004401782a700da1c6c0d4891f11be01141e3839f101e2ff41e28cb2808b01140368005800a0042036c045004f004401381ae808b06ac00881c7123a069446f8011005e240c1498035094600aa018ca97123d0046022801103521c6c01889bb01c624c2018c031002201140d581a901c60cf44544031802206ac19e8030808b004447c81ab00890046008806c8127247c36a81a50882237a008c011034a022c48e80f513de06644ab408b8072241c10488de80230044036c1af00da26e419e88d480db01c42f940118e3a00441e3802f028e02ac0d282a71c661b841b28d9502da0a6c162867700da0374366815f0116205458d408b80560e5c01782a700ae2f8c41e87e70fc204543a487fb0299004638e80930022050c4dc408791f2015c4dc405f8bda074c2cb855309e6169c15381ab0b7a017c0438a810bd235c40fa815101162912043c50b081a0bdc1908acf08ae087422a40859c660bc4069810a80bf13cc185831d19c62a0404581511ae1002e02f820f1856313415c82ef1796002c2828d4d071a056c1d387ea80bf074c153830b027a35340de87c304f2315439a404f810a1cd45e5860300be013c04340859b6e011c5eb80870c12017a02ec5970aa60154042800f015d001601781d3054e001405885530b2e04ec40f85e90c36187c02e8226816300bc0e982a7016222d440e82a519260bbc39a40b183a60d7c6a58264800b00bc0e98055054e) (q (ReplayFast.packedGroup 6 0x14c4e389f5028e18bc26e85a90bd22f3a018c71f0a8626ac360890b002e10944ee4017935605dc4d5803113f61b3401e828300aa169c1ea86e109521ae434380f9067625cc039804f002e052406280fb0ab210ac08484f9029614fa062c07300aa1374062407389c613944fb84d113e900c6485803d09e6165c2a9810500e6019401884e5095627d418988c8806300f408289ab0506013c01882fa80e713cc0bd815704d9013e4d5890b0192013c039410582ee26aa018c59709e6156c02a814707aa04144908017086600c40144073803626ac039803d00360a34032816f050634bc4fd84f304d60ca415a80fd03be048c0a2871318310a3600d82fa8517006c183426b8aa6165c00d80550b4e27dc13582b2816b130c05a42898a5204fa103c64f0dfd070e17182dd172105ae0df81c3004105966c68588823b14f4294822b042a05aa02cc15100b20a7472840ef81de2e6a029c59700a613cc00985a709ce0c74206850b023a059422c807d0bfa11a46678206816b165405a83e107a6041c3dc8416850b076c01e4137803601944e3813713ed095e5168a8304ae2942141c83b00362212130c13904c10a064e38337119109865168a8304ba2a4a128c001145a0944541409181220012058c0b104c20b6c5ca427d9ca6001205bc0b3016e243a09ec349027909d609e8afe84e70fdc1fc8239800a0a543738b4c845f00cc0028d2100a201340f7c045005507ae5468a8f05f104960de8238814b04943d5403f87f200141fb803304ea00fc729848d050e07043278231050200240a087cd04120fd418e8be716ca1a6c0f7403f87f200141fb814100661f3413a828103a208bc728848d092200fc12d846f0bf62f745b280a5061605946e9845903d500fe1fc8005006639442468491007e011c65b830b10ea09cc491863b1b02187c1f9427387f200145b28d071ba6258a117c1d1035d07be5c08283174107a6140820e83a3001413a83f907ee00cc14081410f9a1c6c729823103a22d946c081ef03d2026c6e7822901be09ca0e8c1d1000a0fe401982811ca612340d58491128e0a1c118871b02821f34314869b045e0a942ac880703fa1f0c115827d0136302c5c0828384962d620e8c00507f200cc729848d035612444a381d116ca08a40fe82790f8631c4185845912c50a062498e5284fb00cc210827b806600ac3c58a3284f30b544278c4110e909d61fc83f7004109ce15b86ad163e2c2c1258b108247166c6ed812318e909be26f84dd1401099626f84cf1225048e091806884bf137c4dc41d1800a08c40e8425b9ca211bc249809b041d0966303804d02d9031e0e681d3018e058a12ac6530491093e2468e50849b08742e88bd8841b083400788188177139c078405f899202ea027c05f009d07760ee8d1681930e2c06440ed838603b20eec1dd000909262578004822f156408b41df8a5a0e4a027c04f03bd054656f815081c708a4071424580022a0c1298a9281f7243400d89f481d70bcc0dd40e994a22a0c12c8a92806f03a401b80eb155503be07d8bb081d303a407740fb84b22d4a076c61901f503ae0758aa481d303b407440ef81de2c5a121c48b08f9057e17c860502bd03a658b80e915e9056632c8158847f181c0a14135972e04d45d342358c0e08d211dc01b00e227f211cc1e1092908de1c189ee81830924060413f849204fa11ac24912b901de124807683cb092469e4175849205d20d8c24903c90106124804080b3092402c40bd817a06c204bc249012d005e00b81b0800b00140d840d78492035a0f3c24903cd08c61248db28457092460a4229849212ca113c24908590896124832284430924175421d849237b210cc24906e908561248be0842709241154211849211c208ac1150361083e124852e841b09241b3420b874e06c2104c2491a750816124898a8407092410941ff8492172a0dcc249037107f6124822483f3092471641f584921eb2004c249001107ce1248d4483df092432141ed849234aa0f4c2490be9078e124848083c3092451141df84920c7a0eec2491879075e1248cec83ab09245b341d3849225ea0e6c24919e5072e12487d2838f09243f941c18492321a0dec249170d06ee1248d668123092404841a1849234da0cec2490f7906661248ccc832f09244ef4195849221320c9c24907cd063e1248c48812b092404a418d84920c6a0c5c249131106261248c32830b09240dd417d849207b20b9c23b036105c60e981b082db09240f4416984920aa20b1c249047d057e124867282b309241224151851a06c20a6c669036105260eb81b0828709243364133800a06c42888132818312cc06080fd013a0dca0a0c0011506092c528413f85fe010209ecaed04a22dca09dcaf704a22df209ac25316ed04ce0158127824e28ca022c851008a28ca093c16304ba219a022c04510cd03ee32c80dc802b005407d4123802a062a05ec0150179048600a8d26823700540ce4119802a10c208bc0150879045600a8504822700541bc410b802a0bb203ec01500f9042600a856e81fb005449540f9802a336a07ac0151001039e00a8c0881c700543ec40dd802a179a014c015005102be0578bb481a70c3c03140cd802a05c2065cbb5173a097457b404b800a012c0d840c9870a242a062c0c505ce2d8a062c2df05c62da205fc323123a) (ReplayFast.packedGroup 6 0x1524036401f803e001201ec0df023d00be0a78174804304e41fc800b0095005609c81c300e1002e002802107f2006400a8139001603ac42740218042005613e8015005e1244249871d000a08fc327823507e21c6414483f4805f04e400a8005047e193c303805d046208d400c83f107f209f4040809b0e3a1c641fa85290b3604fc24384a7008d005600c83f900ee005409c8607000a0174110827d060a078404281ee802b181c002805d00ee08fc3278235037e013400a802f0e3a04e40d2800507f20064303805d07e2020404d8b9b009a0944138823f0c9e08d413e87190a7231d401e819b05f2166c2a7812a805f04e400282350c0e017411f864f00ee06fc0268015005e00e41fc83f10102098c09c8039000a0fe41f88081095202e2017c139000a0fe400c83f10102026c5cd827d04ca31d429c8acf0e3200ba00ac13907f20014128827100320fc413e824301fe024c0d2819b02560054715409b800a037c09e8906812704e41fc800507e202046fd80a1012612a405c8039120e04f41fd409384c600e401a802680ef001411f860700ba08d400c83f904fa075c127849301260c1403b8ddb007a0c440f5403d82720fe41fd80df04c9008609c801907f209f4002803d00420a1c110809b0606097a04dc60301d60c04365403d803209f40028653007a166c0e08303010d00f609c800503e6029c1fc812f07be095c0c480190b12014c1108303007a081a049c1a50b5a006400281d7013613cc0494027804e241a07dcb1904a62c32019c465180d008609c8033091a008207bc713096a2aa429f40ef82720fe45cf407182722e8a008c07100222352075c139032a03ac029803281d704e40ca86ab1ca607043e681410926193c10440e982722c4a06fc005007208da062c12b0699007e0b18241003e388a05ac38b123901ce09c859d02c90076094801d0261011e5cd84631741004e00280470422165c00980558352001402a83f90b7a0fc40394047835604b401581a90026001402a83f90b7a16e41f886cd008e01ce01f8009013a016402ec6530285011e002817d03ae011c134822e8027001402a80130422181c30583f90b7a16e40d5802b025a011a009c0b50c0609f42fd86051b4a1664002801300aa0fe42dd85bd00120fc40d481ab109e00fc015812d00e6027424b81fd0456374c208805c816b001402a83f90b7a00242dc83f10042027402c405d92c60172057c6e7015e1a5c5df409d839e062204dc005009211bc6a6830481270124303825a808f0784093804903fe394404f81248033011c0818009003201240e2809b005208a4002404780320014004827d008e03ac24984210922181c1fc802b012603dc0f4408181022e5a00cc3f104fa02d424783f9000a04e4004826904e208fc12882f9008e214400c80c5046a027415e82bb0316121c38e81a90302028406f822307f61b9c09d40df87f200da062c005047e08d432784a8803304e4004809d07f2001405a805104fa121c23f848f05e6011c0e2823f046a088411882690c9e09c4128801902060b4c0bf80fd02f6031438d8ccb0a521f244af81c9035d03160048139000a0fe412882710e3a1b942dd847b17f200da040c08115e102d6004827d013a02d41798005008e0fe409c802b04d2011205ac59b10b1027613e8009000a011c0de8e57037607841fc813903de02461068004808f065435982f50da20784042400987f2001409c8047001200cc0a880538ca60702004c0051ca2011c35983f9000a04e400480210f2a03a404e809106d60da4257846700a502461fc81390012009401040538b9e16242cd86c88013011c35983f9000a04e4301849300a604bc3e6814103fa0b4c107812f007e06a4002800907e2161c044c4a90e39014e0028053016a05ec01f4053808e0fc4002813918960702023c05304fa0fe40028139011213cc2cd83f101be16b404880330922108402382090f3206642c38c888123037c1f8805304fa02242cd8005016a02443cc852b0189037e0448053007e037c048c005016a09f42cd84f307f204e4248847f07be16241b5809081bf00fc00280df0112014c13e859b0f321494002803f0ca613cc0dc408980a60fe400281390112194c35581f5047103160f681a2811300ac062808900a609f41fc8005027200fc0198493090609e40fe87c3061609ec150803511ee22f40868b2904962cc2062c05304fa0fe40028139018a124c0198653019307d413940c587f2001409c80c50066032406fc36b03a5032609c8053018a0fe40198653000a0f7c12b81b8818b014c35581a5007d02d62c3857b0b0215dc1b481f881130014029827d0b3206a42de81d10ca6050c302825500e70274645405382720fe4010805306c60da41b58151013a001410a813907f20014074879502a221d418580730ae6078c28980890b7a39440778c65099e26c2044c13910ea0c2c0434073861604e443a800507f203a43ca85890b7201cc09c83f90042054404e800503fa079a039c0351371014e1fc81390095013e044801d043d00c6123869315a500663c1815e802f26ac48585bd002e27ec3668a4b022200c404784cf168a04b410f8019034e019406f8968802f242c00b808f060e069c03280b513ee014c1b04017807a154c2cb84f31356242c02a801713ba0e04145826b065e))) (q (ReplayFast.packedGroup 6 0x8413483f907e21c74130806d00f201c40d780a5095e173c61581928043002c1f8802c803f002c0df80050092099c11483f101221c7200ec005000e05a2006c0050026079400640198492022a003c3f1000d00560518bf8800f00140038049002a002c2d380130e3606ac0d485bb0b72076c13381ff044e027c00c858b0039006600281fd07f2162410984f7016a0064062401d800a002c7288267009206640d4871b0b4e0fe42bf825b08da384c35680fb01d1005600e810b03b600540038049037e00140cc8267045207f47288093005a15fc2bc80e70032007c1fc81ab035216f42dd815300661874348805a803f005438e401d800e01241fc8005002607840eb82030ba2099c0ff81fd1ca200b402782cf039600d40158047010d00560038049037e001437c8092800f0fe40df8005000e16ac38d801100160034016806d010a01e437c81d904d206bc02081fb04c205fc07e8015028a1c1c00e801f093a257c0e4844b01ae065402e8c11015e00f200fc00d028a1c1c1fc8005004a015c6aa8910803b06fc24d8021196a01f4235400787f2001438e85a70b720074003826904c2031a003c01d0e3a004c0ed85b90b7a169c01183f9000a02e404580810032083c1188007003e02fc187802f027a270a003c321000e0fa401b401f800a02cc013401d87f2007404580190059007638e8013021616e42dd85bd03560fe40028269003e014424d80630039014600981bf000a160c32e809d015207ec16182f501361f1c4af81171969007600283f904d216e42de81ab0936007457c401f800a0fe438e85bd04d2007c009810b03b2076c2dc85bb035606fc0ca82f3010a126c0318073008207ec07e812b036e01fc10b805080e7021400283f90cb6039c6aa84cf00a2063c0fb8d77140d018e45183370166355447f401f803e1fe202ec1671bca058418c405195f22b940ae8062804b089405b8af8804706a438e401580f606ba008c00b07f20064045836b000a003413082f305760b0c0df871d0b56005432c80950e2606e4011859b004a062c30680dd01da18841168445035e004408f402387f200640458005002a1c7413085ab0cb2002c1b581b9001a0b0c0df859d0046014407c84e880a30bd4179810f09d9008e1fc8019011600140e6819d001a002c17a82f3058606fc010802301f212e40ed8527012d005600583f90032022c1b583690e3a16ac0028261039a16241f887190a72005425b84bf07f2006404580a30a7a14a400682f505e6002c16081bf000a026c0c58051090a04842ce811b035d005638e83f100160fe400c808b06d61c6436f8529001a0bd417982c3037e026c00a860d01b9005600c83f100160fe4045836b0e3a1c64294800d05e60bd42d5809b00a200140c5836904c207342c4853d05760b042e7823d002a03bc03984231b1e0172039c53d05e606fc08d805d823e2be40c18b38802b002c00682c107f20064045823d037e0fc41b5871d0e3214a417982f5013600140c5853d057600540608072802b005402e407380160fe400c808b047a14a438e85ab06d60da4002800d04c20fc417a82f3013601cc2428699004103063e4811b003b018c19b841e802b0014262825d177500361fc800d003a005204ec139013902fe09c8274817304e412840598272016205ac1390489011609c8044810304e404040b18272049a04dc1390265024e09c80c0812304e4066408982720a5a043c1391465021609c81ce80f304e40c3407782720542038c1390fa101b609c8aba80d704e458e405d82722e82025c13900d5010e09c8a9c808304e41b8403982722b22017c13915dd00b609c836c803b04e4015800503c2308c6e180450122049a00ac01d005a003400280b50d9a0052016c139003a0034015800503c2002c01a802f00820fc455d81cf005a127401c4041805e00140dd86cd016100be09c800503c2308c1268045041a049a00ec087001b00bc00281e10016003402080ef008600d416289b906ee08940258e570039010e0068005049a010a025c13900e20ba459a404182720034002802f07e201e40208047006a010a023c0b51371010e09c800b005e01e4006836b07e200140f08185026614a429585570e3a1c640ce8c95035d010609c800b06d600140f0804d043a065408082af0ba2180410d801d02ce2f6401a80bf14f238141378bb0801b04e400283f100162aec10c800d009a37f4157400d8082314c2aa81b103c2144c0e38cd3001a010c1004039800a03bc1eb80d3008d00be00281e104fa06ec1108084804b04e4002802b1846049a010cbb1003f04e45cd825d15e9002e00f8035123a0fc401c8005001600bc00f400b8016001401c800f02b2007c1f881d50111002e09c800b07e2037c010801f007200941eb800507f200d40b5804b00ba01c4373803d0c02085c0be8321057e03b4120865b0952098a02ec3770c16038413180f5034212a2025c00500160fe40108039004a037c0b686010c1601c4373803d8272032a01cc139003e00d4010800b07f205ac1f8800500f204d40248039019e27ba01cc0050332053c071401f809604e400283f90016007c1f88135007a00e4061403d827200141fc800b003e0fc409a83b3120d007e00f83f9007a0f5c023830f0097240c01c89d8808f04e45c8403d81be241c48e8903007a) (q (ReplayFast.packedGroup 5 0x52000c0090036002c0168005095a007c0a783d90006004401585bd0002261c5fb81a3006a05e426780d50d262c84587834b00d50006001800900360044015800b005a15642de8599006e0014256801f029e1b841ec85ab0062066c0008035099e1a0c01f8de101122f541a58b8e80031b8425683d9006215640128dcf01b2036c27c84f700021a1c08b8029046600ec10540118012006c002800b005a12b400f86e107b2000c2ac84d703e200d401284e50afa00fc0188bf48017069c186800900360042004c00d008200240098032801301144838027075a064402189030dc201040a3803700120344677855b0ebe1d8c5ff87470efe1fec2c8833f06f6003c0b880f3006a00f402389110b32138c232800b0536056c1b280ab022a0af405e84d2808f01040a384d719f2328c352806f08ee11e46c98707020e24642a18500808b009c021890300822ae42c840438666009a020c341004d00fe0008a9f0696010a018c197006205cc6a7403d8c5218bc28d8018802f263400f4005800a005a01cc005026d00de0028282806b00140474033800a0192017c005035900b600289c6805700144fb4027800a242a012c6e1029e31ba011ca530b4e12d4387811901420ad200ec42b17ee15642cc85a70d121a1c389870f003a02640508c73056a361427b80f8803b046403e84f7081e037200ac46509c6156c00581470006007400a80ab01ca36046324015800a11940a385ab15462ebc59189210b5203dc361886f002a01a421980f5029a02f4142804a803b001431d82ad175d002e38b8711033d000e0028007003a000c0d388c88007001400e8003029e3762001c00502aa001c00e80190c5e002c03a84dd066e271c1ec86e10b7a008c001808c804700e45658349158d007600d8023000d002e00e800b00362474011c1a70681002e00f8023034e002a011c011000a12b400b81b480430014464401f800a277200ec0051b35006600c801b1219006600289f48027069c0034011800a0a02007c00504ee239a006c0050e3d002e002823b1215002600281b2800f1c8c002c005000e00241fc83f10016004c2dc85bd00aa06a41818603007e027402c400b800a001c00483f100161c7401686f900f201040d780a7001a04740c68718801b001c004800b000a0fe41f8802d00ee194c02980c8800f0014003818b001a003c13f81ff1ca2027c2cc85bd0929003e0068005000e062c102802b001e00740c5808b04b20fd4022400f801a06ac0028007031608141348169005600140c5800f016201346a6816d0b9e0062007c0050c1630ac0b6800f00310036003800d000a062c005801f0022) (ReplayFast.packedGroup 3 0x680070012006c001802d000200cc0b78c67077e03443b187fb000a006402f8039006a13743178d83015a32f426940058002002400d8003005a0cd400780370ab2001401a84e5085600e463a8c1702261c4c27b8022800b002400d8003005a00040198c670ec61fec3a387bf0072166405d40038012006c0008033000a000c005801b03e2133c341802b0abe166427387430fee07740788c9b002d002e00180010066002400d8005006e00d4017842b09ca156400d80831572248400f84f90afa019c664801d0055000e00080330012006c0688005006e006418984dd0c5e008455c801f00ce018401580350b32))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22671 : (runProg 6 (evenMask 217) (s22671,get4 s22671 0) p22671).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  intro h8 h16 h23 h28 h56 h60 h62 h64 h72 h78 h80 h87 h120 h124 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u56 (R u23 (R u8 Z1211 8) 23) 56)
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s22671 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3847,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z988 u87 87),(R (R Z5809 u62 62) u126 126),(R Z988 u87 87),(R Z988 u87 87)⟩,(R u113 (R u65 Z1723 65) 113),(R u113 Z2552 113)⟩,⟨⟨Z181,Z4572,Z181,Z181⟩,⟨Z1141,(R Z6452 u24 24),Z1141,Z1141⟩,Z1976,(R u56 (R u23 Z2796 23) 56)⟩,⟨⟨(R u65 Z440 65),(R Z5132 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1354 u92 92),Z7003,(R Z1354 u92 92),(R Z1354 u92 92)⟩,Z2177,Z3211⟩,⟨⟨(R Z665 u78 78),Z5411,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1525,(R Z7575 u24 24),Z1525,Z1525⟩,(R u109 Z2324 109),Z3553⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4084,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1028,Z6007,Z1028,Z1028⟩,Z1780,(R u113 Z2613 113)⟩,⟨⟨(R u65 Z231 65),(R Z4908 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1168 23),Z6620,(R u23 Z1168 23),(R u23 Z1168 23)⟩,Z2017,(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩,⟨⟨Z499,Z5196,Z499,Z499⟩,⟨(R Z1407 u92 92),Z7146,(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u43 Z2225 43),(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩,⟨⟨Z767,(R (R Z5508 u62 62) u126 126),Z767,Z767⟩,⟨(R (R Z1570 u78 78) u126 126),(R Z7657 u24 24),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,(R u45 (R u43 Z2393 43) 45),Z3615⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4245 u62 62) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1090 u87 87),(R Z6124 u24 24),(R Z1090 u87 87),(R Z1090 u87 87)⟩,Z1863,(R u49 Z2682 49)⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4992,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1286,(R Z6823 u24 24),Z1286,Z1286⟩,Z2049,(R u60 Z2962 60)⟩,⟨⟨(R u107 Z542 107),Z5262,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u60 (R u28 Z1432 28) 60),Z7263,(R u60 (R u28 Z1432 28) 60),(R u60 (R u28 Z1432 28) 60)⟩,(R u43 Z2243 43),Z3378⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5658,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u23 Z1590 23),Z7697,(R u23 Z1590 23),(R u23 Z1590 23)⟩,(R u49 Z2492 49),Z3686⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4464 u62 62) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1123,Z6392,Z1123,Z1123⟩,Z1890,Z2734⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z5072 u78 78),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u28 Z1319 28),Z6937,(R u28 Z1319 28),(R u28 Z1319 28)⟩,Z2076,(R u107 Z3044 107)⟩,⟨⟨(R u80 Z592 80),(R (R Z5325 u62 62) u126 126),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1498,Z7453,Z1498,Z1498⟩,(R u45 Z2300 45),Z3463⟩,⟨⟨Z927,Z5719,Z927,Z927⟩,(R Z1623 u87 87),(R u113 Z2517 113),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3861,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u28 Z997 28),(R (R Z5826 u62 62) u126 126),(R u28 Z997 28),(R u28 Z997 28)⟩,Z1755,(R u113 Z2556 113)⟩,⟨⟨(R Z188 u72 72),(R (R Z4584 u62 62) u126 126),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1145,(R Z6464 u24 24),Z1145,Z1145⟩,Z1982,Z2830⟩,⟨⟨Z466,(R Z5147 u78 78),Z466,Z466⟩,⟨Z1358,Z7023,Z1358,Z1358⟩,Z2201,(R Z3236 u64 64)⟩,⟨⟨(R Z693 u16 16),Z5446,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1533,Z7599,Z1533,Z1533⟩,(R u109 Z2328 109),Z3581⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4115 u62 62) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1037 u92 92),Z6050,(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R u43 Z1789 43),Z2628⟩,⟨⟨(R u65 Z239 65),(R (R Z4935 u62 62) u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R (R Z1250 u72 72) u87 87) u120 120),Z6725,(R (R (R Z1250 u72 72) u87 87) u120 120),(R (R (R Z1250 u72 72) u87 87) u120 120)⟩,Z2022,(R u49 Z2902 49)⟩,⟨⟨(R Z506 u78 78),Z5207,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1411 u92 92),(R Z7190 u24 24),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u107 Z2229 107),Z3319⟩,⟨⟨(R u80 Z813 80),(R (R Z5606 u62 62) u126 126),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1575,(R Z7665 u24 24),Z1575,Z1575⟩,(R u109 (R u107 Z2419 107) 109),Z3619⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4308 u62 62) u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1095,(R Z6186 u24 24),Z1095,Z1095⟩,Z1873,(R u49 Z2693 49)⟩,⟨⟨(R Z298 u78 78),(R (R Z5019 u62 62) u126 126),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1299,Z6850,Z1299,Z1299⟩,(R u8 Z2056 8),(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R u107 Z551 107),(R (R Z5275 u62 62) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1467,(R Z7411 u24 24),Z1467,Z1467⟩,(R u60 (R u43 Z2248 43) 60),Z3399⟩,⟨⟨Z904,Z5671,Z904,Z904⟩,⟨Z1601,Z7770,Z1601,Z1601⟩,(R u49 Z2502 49),Z3710⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4505 u62 62) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1128,Z6414,Z1128,Z1128⟩,(R u109 Z1925 109),Z2779⟩,⟨⟨(R u8 Z354 8),(R Z5089 u78 78),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u28 Z1323 28),Z6962,(R u28 Z1323 28),(R u28 Z1323 28)⟩,(R (R Z2099 u72 72) u120 120),(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u80 Z609 80),Z5362,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1509,Z7477,Z1509,Z1509⟩,(R u45 Z2309 45),Z3488⟩,⟨⟨Z932,Z5738,Z932,Z932⟩,Z1653,Z2522,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z1009 28),(R (R Z5862 u62 62) u126 126),(R u28 Z1009 28),(R u28 Z1009 28)⟩,Z1770,(R u49 Z2579 49)⟩,⟨⟨Z194,(R (R Z4668 u62 62) u126 126),Z194,Z194⟩,⟨(R u23 Z1160 23),(R Z6476 u24 24),(R u23 Z1160 23),(R u23 Z1160 23)⟩,Z1988,(R (R Z2837 u87 87) u120 120)⟩,⟨⟨Z478,(R (R (R Z5170 u62 62) u78 78) u126 126),Z478,Z478⟩,⟨(R u28 Z1362 28),Z7104,(R u28 Z1362 28),(R u28 Z1362 28)⟩,Z2205,(R u128 Z3241 128)⟩,⟨⟨Z724,(R (R Z5479 u62 62) u126 126),Z724,Z724⟩,⟨(R Z1544 u62 62),(R Z7634 u24 24),(R Z1544 u62 62),(R Z1544 u62 62)⟩,(R u45 Z2334 45),Z3591⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4143 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1042,Z6068,Z1042,Z1042⟩,(R u107 Z1827 107),(R u60 (R u56 Z2646 56) 60)⟩,⟨⟨(R u8 Z258 8),Z4951,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1254,(R Z6752 u24 24),Z1254,Z1254⟩,Z2035,(R u113 Z2924 113)⟩,⟨⟨(R Z510 u78 78),(R (R Z5245 u62 62) u126 126),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u28 Z1419 28),(R Z7215 u24 24),(R u28 Z1419 28),(R u28 Z1419 28)⟩,(R u107 Z2234 107),Z3325⟩,⟨⟨(R u80 (R Z826 u78 78) 80),(R (R Z5636 u62 62) u126 126),(R u80 (R Z826 u78 78) 80),(R u80 (R Z826 u78 78) 80)⟩,⟨Z1582,(R Z7674 u24 24),Z1582,Z1582⟩,(R Z2457 u16 16),Z3639⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4363 u62 62) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1103,(R Z6302 u24 24),Z1103,Z1103⟩,Z1879,(R u113 Z2713 113)⟩,⟨⟨(R u23 (R u8 Z308 8) 23),Z5042,(R u23 (R u8 Z308 8) 23),(R u23 (R u8 Z308 8) 23)⟩,⟨Z1305,Z6870,Z1305,Z1305⟩,(R u56 Z2061 56),(R Z2997 u126 126)⟩,⟨⟨(R u107 Z558 107),(R (R Z5296 u62 62) u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1474,(R Z7426 u24 24),Z1474,Z1474⟩,(R u60 (R u43 Z2252 43) 60),Z3434⟩,⟨⟨Z908,Z5692,Z908,Z908⟩,⟨Z1608,Z7784,Z1608,Z1608⟩,(R u113 Z2508 113),Z3721⟩⟩,⟨⟨⟨(R u8 Z152 8),Z4530,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1132,Z6426,Z1132,Z1132⟩,Z1943,(R (R Z2784 u120 120) u126 126)⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),(R Z5118 u78 78),(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1340,(R Z6974 u24 24),Z1340,Z1340⟩,(R u45 (R u43 Z2103 43) 45),(R u45 Z3121 45)⟩,⟨⟨(R u45 Z628 45),Z5372,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1515,Z7513,Z1515,Z1515⟩,(R u109 Z2314 109),Z3495⟩,⟨⟨Z960,Z5746,Z960,Z960⟩,(R u128 (R u80 Z1661 80) 128),(R u49 Z2528 49),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1021,(R Z5984 u24 24),Z1021,Z1021⟩,Z1775,(R u113 Z2602 113)⟩,⟨⟨(R u65 Z221 65),(R (R Z4704 u62 62) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1164 23),(R Z6486 u24 24),(R u23 Z1164 23),(R u23 Z1164 23)⟩,Z1992,(R u56 Z2843 56)⟩,⟨⟨Z485,(R (R (R Z5181 u62 62) u78 78) u126 126),Z485,Z485⟩,⟨Z1398,(R Z7114 u24 24),Z1398,Z1398⟩,(R u43 Z2214 43),Z3263⟩,⟨⟨(R Z749 u16 16),(R (R Z5492 u62 62) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1550,(R Z7653 u24 24),Z1550,Z1550⟩,(R u109 Z2357 109),Z3602⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4170 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1077,Z6116,Z1077,Z1077⟩,Z1853,(R (R Z2676 u120 120) u124 124)⟩,⟨⟨Z267,Z4979,Z267,Z267⟩,⟨Z1278,Z6800,Z1278,Z1278⟩,Z2044,Z2942⟩,⟨⟨(R u43 Z522 43),Z5253,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u60 (R u28 Z1426 28) 60),(R Z7234 u24 24),(R u60 (R u28 Z1426 28) 60),(R u60 (R u28 Z1426 28) 60)⟩,(R u107 Z2238 107),Z3351⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5645 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u23 Z1586 23),(R Z7680 u24 24),(R u23 Z1586 23),(R u23 Z1586 23)⟩,(R u128 (R u80 Z2477 80) 128),Z3671⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4448,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1113,Z6350,Z1113,Z1113⟩,Z1886,(R u113 Z2720 113)⟩,⟨⟨Z341,(R Z5057 u78 78),Z341,Z341⟩,⟨(R u28 Z1309 28),Z6892,(R u28 Z1309 28),(R u28 Z1309 28)⟩,(R u56 Z2066 56),(R u43 Z3018 43)⟩,⟨⟨(R u28 Z573 28),Z5306,(R u28 Z573 28),(R u28 Z573 28)⟩,⟨Z1491,(R Z7431 u24 24),Z1491,Z1491⟩,(R u107 Z2273 107),Z3455⟩,⟨⟨Z923,(R (R Z5700 u62 62) u126 126),Z923,Z923⟩,Z1617,(R u113 Z2512 113),Z3756⟩⟩,⟨⟨⟨Z165,(R (R Z4546 u62 62) u126 126),Z165,Z165⟩,⟨Z1136,Z6436,Z1136,Z1136⟩,Z1963,(R u56 (R u23 Z2791 23) 56)⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5125 u62 62) u78 78) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1350,(R Z6978 u24 24),Z1350,Z1350⟩,(R u109 (R u107 Z2141 107) 109),(R u109 Z3147 109)⟩,⟨⟨(R u109 Z659 109),(R (R Z5401 u62 62) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1519,(R Z7571 u24 24),Z1519,Z1519⟩,(R u109 Z2320 109),Z3517⟩,⟨⟨Z982,(R (R Z5772 u62 62) u126 126),Z982,Z982⟩,(R u128 (R u80 Z1671 80) 128),(R u49 Z2532 49),Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z989,(R (R Z5816 u62 62) u126 126),Z989,Z989⟩,Z1731,(R u113 Z2553 113)⟩,⟨⟨Z182,(R (R Z4581 u62 62) u126 126),Z182,Z182⟩,⟨Z1142,(R Z6458 u24 24),Z1142,Z1142⟩,Z1979,(R u56 (R u23 Z2797 23) 56)⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5136 u62 62) u78 78) u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1355 u92 92),Z7005,(R Z1355 u92 92),(R Z1355 u92 92)⟩,Z2178,(R Z3232 u64 64)⟩,⟨⟨Z688,(R (R Z5417 u62 62) u126 126),Z688,Z688⟩,⟨Z1527,(R Z7576 u24 24),Z1527,Z1527⟩,(R u109 Z2325 109),Z3555⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4104,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1031,Z6008,Z1031,Z1031⟩,Z1781,(R u113 Z2614 113)⟩,⟨⟨(R u65 Z232 65),(R Z4913 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u23 Z1171 23) u24 24),Z6654,(R (R u23 Z1171 23) u24 24),(R (R u23 Z1171 23) u24 24)⟩,Z2018,(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩,⟨⟨Z500,Z5197,Z500,Z500⟩,⟨(R Z1408 u92 92),Z7158,(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u107 Z2226 107),(R u128 (R (R (R Z3316 u120 120) u124 124) u126 126) 128)⟩,⟨⟨Z776,Z5588,Z776,Z776⟩,⟨(R (R Z1571 u78 78) u126 126),(R Z7658 u24 24),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,(R u45 (R u43 Z2394 43) 45),Z3616⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4247 u62 62) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1091 u87 87),Z6140,(R Z1091 u87 87),(R Z1091 u87 87)⟩,Z1866,(R u49 Z2686 49)⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z5000 u62 62) u126 126),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1287,(R Z6824 u24 24),Z1287,Z1287⟩,(R u8 Z2053 8),(R Z2971 u62 62)⟩,⟨⟨(R u107 Z545 107),Z5263,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u60 (R u28 Z1433 28) 60),Z7280,(R u60 (R u28 Z1433 28) 60),(R u60 (R u28 Z1433 28) 60)⟩,(R u60 (R u43 Z2245 43) 60),Z3392⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5661 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1591,Z7701,Z1591,Z1591⟩,(R u49 Z2495 49),Z3688⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4470,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1124,(R Z6402 u24 24),Z1124,Z1124⟩,(R u45 Z1892 45),(R u56 Z2750 56)⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R Z5076 u78 78),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R u28 Z1320 28),Z6942,(R u28 Z1320 28),(R u28 Z1320 28)⟩,Z2077,(R u107 Z3045 107)⟩,⟨⟨(R u80 Z596 80),Z5343,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1503,Z7455,Z1503,Z1503⟩,(R u45 Z2301 45),Z3464⟩,⟨⟨Z929,(R (R Z5723 u62 62) u126 126),Z929,Z929⟩,Z1625,(R u113 Z2518 113),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3863,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u28 Z998 28),(R (R Z5830 u62 62) u126 126),(R u28 Z998 28),(R u28 Z998 28)⟩,Z1756,(R u113 Z2557 113)⟩,⟨⟨(R Z189 u72 72),(R (R Z4616 u62 62) u126 126),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1146,(R Z6466 u24 24),Z1146,Z1146⟩,Z1983,(R Z2834 u120 120)⟩,⟨⟨Z471,(R (R (R Z5155 u62 62) u78 78) u126 126),Z471,Z471⟩,⟨(R Z1359 u92 92),Z7079,(R Z1359 u92 92),(R Z1359 u92 92)⟩,Z2202,Z3237⟩,⟨⟨(R Z694 u16 16),(R (R Z5452 u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1536,Z7601,Z1536,Z1536⟩,(R u45 Z2330 45),Z3582⟩⟩,⟨⟨⟨Z35,(R (R Z4116 u62 62) u126 126),Z35,Z35⟩,⟨(R Z1039 u92 92),Z6052,(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u107 Z1815 107),(R u60 (R u56 Z2633 56) 60)⟩,⟨⟨Z244,Z4939,Z244,Z244⟩,⟨(R (R (R Z1251 u72 72) u87 87) u120 120),(R Z6736 u24 24),(R (R (R Z1251 u72 72) u87 87) u120 120),(R (R (R Z1251 u72 72) u87 87) u120 120)⟩,Z2028,(R u49 Z2908 49)⟩,⟨⟨(R Z507 u78 78),Z5214,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1412,Z7191,Z1412,Z1412⟩,(R u107 Z2230 107),Z3320⟩,⟨⟨(R u80 Z822 80),(R (R Z5615 u62 62) u126 126),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u23 Z1577 23),(R Z7668 u24 24),(R u23 Z1577 23),(R u23 Z1577 23)⟩,(R u109 (R u107 Z2420 107) 109),Z3620⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4338,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1100,Z6204,Z1100,Z1100⟩,Z1875,(R u49 Z2694 49)⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R (R Z5027 u62 62) u126 126),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1301,Z6857,Z1301,Z1301⟩,(R u56 Z2057 56),(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R u107 Z554 107),Z5276,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1468,Z7414,Z1468,Z1468⟩,(R u43 Z2249 43),Z3412⟩,⟨⟨Z905,(R (R Z5678 u62 62) u126 126),Z905,Z905⟩,⟨Z1602,Z7772,Z1602,Z1602⟩,(R u49 Z2505 49),Z3712⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4507 u62 62) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1129,Z6418,Z1129,Z1129⟩,(R u109 Z1930 109),(R (R Z2781 u120 120) u126 126)⟩,⟨⟨(R u8 Z357 8),(R Z5094 u78 78),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1325,Z6967,Z1325,Z1325⟩,(R (R Z2100 u72 72) u120 120),Z3105⟩,⟨⟨(R Z615 u92 92),Z5366,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1510,(R Z7504 u24 24),Z1510,Z1510⟩,(R u45 Z2310 45),Z3489⟩,⟨⟨Z933,(R (R Z5741 u62 62) u126 126),Z933,Z933⟩,(R u80 Z1654 80),(R u49 Z2523 49),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3880,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1016,(R (R Z5868 u62 62) u126 126),Z1016,Z1016⟩,Z1771,(R u49 Z2588 49)⟩,⟨⟨(R u1 Z195 1),Z4672,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1161 23),(R Z6478 u24 24),(R u23 Z1161 23),(R u23 Z1161 23)⟩,Z1989,(R (R Z2838 u87 87) u120 120)⟩,⟨⟨Z480,(R Z5173 u78 78),Z480,Z480⟩,⟨(R u28 Z1365 28),(R Z7109 u24 24),(R u28 Z1365 28),(R u28 Z1365 28)⟩,Z2206,(R u128 Z3242 128)⟩,⟨⟨(R Z746 u16 16),Z5481,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1545 u62 62),(R Z7635 u24 24),(R Z1545 u62 62),(R Z1545 u62 62)⟩,(R u45 Z2336 45),Z3598⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4150 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u23 Z1044 23),Z6070,(R u23 Z1044 23),(R u23 Z1044 23)⟩,(R u107 Z1828 107),Z2664⟩,⟨⟨(R u8 Z261 8),Z4960,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1255,Z6758,Z1255,Z1255⟩,Z2038,(R u113 Z2928 113)⟩,⟨⟨(R Z511 u78 78),Z5248,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u60 (R u28 Z1420 28) 60),(R Z7227 u24 24),(R u60 (R u28 Z1420 28) 60),(R u60 (R u28 Z1420 28) 60)⟩,(R u107 Z2235 107),Z3328⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z5638,(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u23 Z1583 23),(R Z7675 u24 24),(R u23 Z1583 23),(R u23 Z1583 23)⟩,(R (R Z2458 u16 16) u64 64),Z3641⟩⟩,⟨⟨⟨Z87,(R (R Z4364 u62 62) u126 126),Z87,Z87⟩,⟨Z1104,(R Z6304 u24 24),Z1104,Z1104⟩,Z1880,(R u113 Z2714 113)⟩,⟨⟨(R u8 Z309 8),(R (R Z5045 u62 62) u126 126),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1306,Z6871,Z1306,Z1306⟩,(R u56 Z2063 56),(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z559,(R (R Z5301 u62 62) u126 126),Z559,Z559⟩,⟨Z1475,(R Z7428 u24 24),Z1475,Z1475⟩,(R u107 Z2269 107),Z3451⟩,⟨⟨Z920,Z5693,Z920,Z920⟩,⟨Z1610,Z7785,Z1610,Z1610⟩,(R u113 Z2509 113),Z3724⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4532,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1133,Z6430,Z1133,Z1133⟩,Z1953,(R Z2785 u126 126)⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),(R Z5119 u78 78),(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1341,(R Z6975 u24 24),Z1341,Z1341⟩,(R u109 (R u107 Z2129 107) 109),(R u45 Z3125 45)⟩,⟨⟨(R u45 Z631 45),(R (R Z5380 u62 62) u126 126),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1516,(R Z7567 u24 24),Z1516,Z1516⟩,(R u109 Z2315 109),Z3496⟩,⟨⟨Z970,(R (R Z5752 u62 62) u126 126),Z970,Z970⟩,(R u80 Z1665 80),(R u49 Z2529 49),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3886,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1022,Z6000,Z1022,Z1022⟩,Z1777,(R u113 Z2603 113)⟩,⟨⟨(R u65 Z225 65),(R (R Z4732 u62 62) u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1165 23),Z6572,(R u23 Z1165 23),(R u23 Z1165 23)⟩,Z1993,(R u56 Z2846 56)⟩,⟨⟨Z488,(R Z5182 u78 78),Z488,Z488⟩,⟨Z1399,(R Z7116 u24 24),Z1399,Z1399⟩,(R u43 Z2222 43),(R u128 Z3300 128)⟩,⟨⟨(R u80 Z752 80),Z5494,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1556,(R Z7654 u24 24),Z1556,Z1556⟩,(R u109 Z2360 109),Z3604⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4182 u62 62) u78 78) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1078,Z6118,Z1078,Z1078⟩,Z1858,(R (R Z2679 u120 120) u124 124)⟩,⟨⟨Z272,Z4982,Z272,Z272⟩,⟨Z1281,Z6812,Z1281,Z1281⟩,Z2046,Z2946⟩,⟨⟨(R u43 Z525 43),(R (R Z5256 u62 62) u126 126),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u60 (R u28 Z1428 28) 60),(R Z7236 u24 24),(R u60 (R u28 Z1428 28) 60),(R u60 (R u28 Z1428 28) 60)⟩,(R u107 Z2239 107),Z3357⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5652 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u23 Z1587 23),(R Z7682 u24 24),(R u23 Z1587 23),(R u23 Z1587 23)⟩,(R u128 (R u80 Z2480 80) 128),Z3680⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4461 u62 62) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1114,Z6352,Z1114,Z1114⟩,Z1887,(R u113 Z2725 113)⟩,⟨⟨Z344,(R Z5061 u78 78),Z344,Z344⟩,⟨(R u28 Z1310 28),(R Z6905 u24 24),(R u28 Z1310 28),(R u28 Z1310 28)⟩,(R u8 Z2067 8),(R u107 Z3037 107)⟩,⟨⟨(R u28 Z579 28),(R (R Z5312 u62 62) u126 126),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1493,(R Z7432 u24 24),Z1493,Z1493⟩,(R u107 Z2275 107),Z3458⟩,⟨⟨Z924,(R (R Z5707 u62 62) u126 126),Z924,Z924⟩,(R Z1619 u87 87),(R u113 Z2513 113),Z3758⟩⟩,⟨⟨⟨Z175,(R (R Z4547 u62 62) u126 126),Z175,Z175⟩,⟨Z1137,Z6438,Z1137,Z1137⟩,Z1965,(R u56 Z2792 56)⟩,⟨⟨(R u1 Z420 1),(R Z5127 u78 78),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1351,(R Z6979 u24 24),Z1351,Z1351⟩,Z2155,(R u109 Z3150 109)⟩,⟨⟨(R u109 Z660 109),Z5402,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1521,(R Z7572 u24 24),Z1521,Z1521⟩,(R u109 Z2321 109),Z3521⟩,⟨⟨(R Z983 u87 87),(R (R Z5777 u62 62) u126 126),(R Z983 u87 87),(R Z983 u87 87)⟩,(R u49 (R u1 Z1688 1) 49),(R u113 Z2549 113),Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3859,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u28 Z991 28),Z5818,(R u28 Z991 28),(R u28 Z991 28)⟩,Z1742,(R u113 Z2554 113)⟩,⟨⟨Z183,(R (R Z4582 u62 62) u126 126),Z183,Z183⟩,⟨Z1143,(R Z6460 u24 24),Z1143,Z1143⟩,Z1980,(R u23 Z2807 23)⟩,⟨⟨Z455,(R Z5137 u78 78),Z455,Z455⟩,⟨(R Z1356 u92 92),Z7018,(R Z1356 u92 92),(R Z1356 u92 92)⟩,Z2195,(R Z3234 u64 64)⟩,⟨⟨Z691,Z5435,Z691,Z691⟩,⟨Z1530,Z7579,Z1530,Z1530⟩,(R u109 Z2326 109),Z3557⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4113 u62 62) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1034,Z6032,Z1034,Z1034⟩,Z1782,(R u113 Z2616 113)⟩,⟨⟨(R u65 Z233 65),(R Z4915 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u23 Z1173 23) u24 24),(R Z6719 u24 24),(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,Z2020,(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩,⟨⟨Z501,Z5198,Z501,Z501⟩,⟨(R Z1409 u92 92),Z7160,(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u107 Z2227 107),Z3317⟩,⟨⟨(R u80 Z809 80),(R (R Z5596 u62 62) u126 126),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1572,(R Z7662 u24 24),Z1572,Z1572⟩,(R u45 (R u43 Z2395 43) 45),Z3617⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4248 u62 62) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1093,Z6160,Z1093,Z1093⟩,Z1867,(R u49 Z2687 49)⟩,⟨⟨(R Z296 u72 72),Z5001,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1292,(R Z6827 u24 24),Z1292,Z1292⟩,Z2054,Z2982⟩,⟨⟨(R u107 Z547 107),(R (R Z5266 u62 62) u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u28 Z1434 28),Z7281,(R u28 Z1434 28),(R u28 Z1434 28)⟩,(R u43 Z2246 43),Z3394⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5666,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u23 Z1592 23),Z7703,(R u23 Z1592 23),(R u23 Z1592 23)⟩,(R u49 Z2496 49),Z3707⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4476,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1125,(R Z6404 u24 24),Z1125,Z1125⟩,(R u109 Z1918 109),(R Z2759 u62 62)⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R Z5083 u78 78),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R u28 Z1321 28),(R Z6947 u24 24),(R u28 Z1321 28),(R u28 Z1321 28)⟩,Z2080,(R Z3047 u124 124)⟩,⟨⟨(R u80 Z602 80),(R (R Z5350 u62 62) u126 126),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1504,Z7457,Z1504,Z1504⟩,(R u45 Z2306 45),Z3465⟩,⟨⟨Z930,(R (R Z5730 u62 62) u126 126),Z930,Z930⟩,(R u28 Z1626 28),(R u113 Z2519 113),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u28 Z1003 28),(R (R Z5852 u62 62) u126 126),(R u28 Z1003 28),(R u28 Z1003 28)⟩,Z1768,(R u113 Z2558 113)⟩,⟨⟨(R Z192 u72 72),Z4620,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1147,(R Z6470 u24 24),Z1147,Z1147⟩,Z1985,(R (R Z2835 u87 87) u120 120)⟩,⟨⟨Z472,(R (R (R Z5163 u62 62) u78 78) u126 126),Z472,Z472⟩,⟨Z1360,(R Z7095 u24 24),Z1360,Z1360⟩,Z2203,(R u128 Z3238 128)⟩,⟨⟨(R Z695 u16 16),(R (R Z5462 u62 62) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1540,Z7608,Z1540,Z1540⟩,(R u45 Z2331 45),Z3585⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4120,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1040 u92 92),(R Z6054 u24 24),(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R u107 Z1818 107),(R u60 (R u56 Z2639 56) 60)⟩,⟨⟨Z247,Z4946,Z247,Z247⟩,⟨(R (R (R Z1252 u72 72) u87 87) u120 120),Z6742,(R (R (R Z1252 u72 72) u87 87) u120 120),(R (R (R Z1252 u72 72) u87 87) u120 120)⟩,Z2032,(R u49 Z2911 49)⟩,⟨⟨(R Z508 u78 78),(R (R Z5220 u62 62) u126 126),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u28 Z1414 28),Z7193,(R u28 Z1414 28),(R u28 Z1414 28)⟩,(R u107 Z2232 107),Z3321⟩,⟨⟨(R u80 (R (R Z824 u72 72) u78 78) 80),(R (R Z5623 u62 62) u126 126),(R u80 (R (R Z824 u72 72) u78 78) 80),(R u80 (R (R Z824 u72 72) u78 78) 80)⟩,⟨(R u23 Z1580 23),(R Z7669 u24 24),(R u23 Z1580 23),(R u23 Z1580 23)⟩,(R u109 (R u107 Z2421 107) 109),Z3632⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4361 u62 62) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1101,Z6298,Z1101,Z1101⟩,Z1876,(R u113 Z2708 113)⟩,⟨⟨Z300,(R (R Z5034 u62 62) u126 126),Z300,Z300⟩,⟨Z1302,Z6863,Z1302,Z1302⟩,(R u8 Z2058 8),(R (R Z2995 u124 124) u126 126)⟩,⟨⟨(R u107 Z556 107),(R (R Z5283 u62 62) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1470,Z7419,Z1470,Z1470⟩,(R u60 (R u43 Z2250 43) 60),Z3417⟩,⟨⟨Z906,(R (R Z5685 u62 62) u126 126),Z906,Z906⟩,⟨Z1604,Z7774,Z1604,Z1604⟩,(R u113 Z2506 113),Z3715⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4508 u62 62) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1130,Z6420,Z1130,Z1130⟩,(R u109 Z1931 109),(R (R Z2782 u120 120) u126 126)⟩,⟨⟨(R u8 Z360 8),(R (R (R Z5100 u62 62) u78 78) u126 126),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1338,(R Z6971 u24 24),Z1338,Z1338⟩,(R (R Z2101 u72 72) u120 120),(R u45 Z3117 45)⟩,⟨⟨Z618,Z5367,Z618,Z618⟩,⟨Z1513,(R Z7506 u24 24),Z1513,Z1513⟩,(R u45 Z2311 45),Z3491⟩,⟨⟨Z934,Z5742,Z934,Z934⟩,(R u80 Z1659 80),(R u49 Z2526 49),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1018,Z5903,Z1018,Z1018⟩,Z1772,(R u49 Z2590 49)⟩,⟨⟨(R u1 Z200 1),(R (R Z4688 u62 62) u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u23 Z1162 23),(R Z6480 u24 24),(R u23 Z1162 23),(R u23 Z1162 23)⟩,Z1990,(R Z2839 u87 87)⟩,⟨⟨Z483,(R (R (R Z5176 u62 62) u78 78) u126 126),Z483,Z483⟩,⟨Z1386,(R Z7110 u24 24),Z1386,Z1386⟩,(R u43 Z2212 43),(R u128 Z3244 128)⟩,⟨⟨(R Z747 u16 16),(R (R Z5486 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1546,(R Z7641 u24 24),Z1546,Z1546⟩,(R u45 Z2338 45),Z3599⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4166 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1067,Z6072,Z1067,Z1067⟩,Z1833,Z2670⟩,⟨⟨(R u8 Z262 8),Z4961,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1275,Z6787,Z1275,Z1275⟩,Z2041,(R u113 Z2934 113)⟩,⟨⟨Z512,Z5251,Z512,Z512⟩,⟨(R u60 (R u28 Z1422 28) 60),(R Z7229 u24 24),(R u60 (R u28 Z1422 28) 60),(R u60 (R u28 Z1422 28) 60)⟩,(R u107 Z2236 107),Z3337⟩,⟨⟨(R u80 (R (R Z829 u72 72) u78 78) 80),(R (R Z5641 u62 62) u126 126),(R u80 (R (R Z829 u72 72) u78 78) 80),(R u80 (R (R Z829 u72 72) u78 78) 80)⟩,⟨Z1584,(R Z7678 u24 24),Z1584,Z1584⟩,(R (R Z2459 u16 16) u64 64),Z3654⟩⟩,⟨⟨⟨Z88,Z4422,Z88,Z88⟩,⟨Z1105,Z6320,Z1105,Z1105⟩,Z1884,(R u113 Z2718 113)⟩,⟨⟨(R u23 (R u8 Z310 8) 23),(R (R Z5049 u62 62) u126 126),(R u23 (R u8 Z310 8) 23),(R u23 (R u8 Z310 8) 23)⟩,⟨Z1307,Z6872,Z1307,Z1307⟩,(R u8 Z2064 8),(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨Z565,Z5302,Z565,Z565⟩,⟨Z1477,(R Z7429 u24 24),Z1477,Z1477⟩,(R u107 Z2270 107),Z3452⟩,⟨⟨Z921,(R (R Z5696 u62 62) u126 126),Z921,Z921⟩,⟨Z1611,Z7805,Z1611,Z1611⟩,(R u113 Z2510 113),Z3733⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4536,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1134,Z6432,Z1134,Z1134⟩,Z1956,(R (R Z2786 u120 120) u126 126)⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),(R Z5121 u78 78),(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1342,(R Z6976 u24 24),Z1342,Z1342⟩,(R u109 (R u107 Z2139 107) 109),(R u109 Z3143 109)⟩,⟨⟨(R u45 Z634 45),(R (R Z5388 u62 62) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1517,(R Z7569 u24 24),Z1517,Z1517⟩,(R u109 Z2316 109),Z3498⟩,⟨⟨Z971,(R (R Z5759 u62 62) u126 126),Z971,Z971⟩,(R u128 Z1666 128),(R u49 Z2530 49),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4076,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1025,Z6005,Z1025,Z1025⟩,Z1778,(R u113 Z2604 113)⟩,⟨⟨(R u65 Z226 65),(R Z4905 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1166 23),Z6578,(R u23 Z1166 23),(R u23 Z1166 23)⟩,Z1994,(R u56 Z2852 56)⟩,⟨⟨Z489,(R (R (R Z5185 u62 62) u78 78) u126 126),Z489,Z489⟩,⟨Z1400,Z7139,Z1400,Z1400⟩,(R u43 Z2223 43),(R u128 (R (R (R Z3311 u120 120) u124 124) u126 126) 128)⟩,⟨⟨(R u80 Z758 80),(R (R Z5497 u62 62) u126 126),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R (R Z1568 u78 78) u126 126),(R Z7655 u24 24),(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,(R (R Z2381 u78 78) u126 126),Z3613⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4184 u62 62) u78 78) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1088,Z6120,Z1088,Z1088⟩,Z1861,(R (R Z2680 u120 120) u124 124)⟩,⟨⟨Z283,Z4986,Z283,Z283⟩,⟨Z1283,(R Z6820 u24 24),Z1283,Z1283⟩,Z2047,(R u60 Z2949 60)⟩,⟨⟨(R u43 Z530 43),Z5257,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u60 (R u28 Z1429 28) 60),Z7239,(R u60 (R u28 Z1429 28) 60),(R u60 (R u28 Z1429 28) 60)⟩,(R u107 Z2240 107),Z3372⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5653,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1588,(R Z7683 u24 24),Z1588,Z1588⟩,(R u128 (R u80 Z2481 80) 128),Z3683⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4462 u62 62) u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1115,(R Z6356 u24 24),Z1115,Z1115⟩,Z1888,(R u113 Z2726 113)⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R Z5067 u78 78),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u28 Z1311 28),Z6933,(R u28 Z1311 28),(R u28 Z1311 28)⟩,(R u56 (R u8 Z2068 8) 56),(R u107 Z3041 107)⟩,⟨⟨(R u28 Z581 28),Z5317,(R u28 Z581 28),(R u28 Z581 28)⟩,⟨Z1494,Z7435,Z1494,Z1494⟩,(R u107 Z2277 107),Z3460⟩,⟨⟨Z925,(R (R Z5715 u62 62) u126 126),Z925,Z925⟩,(R Z1620 u87 87),(R u113 Z2515 113),Z3759⟩⟩,⟨⟨⟨Z176,(R (R Z4548 u62 62) u126 126),Z176,Z176⟩,⟨Z1139,Z6440,Z1139,Z1139⟩,Z1972,(R u56 (R u23 Z2794 23) 56)⟩,⟨⟨(R u65 Z434 65),(R Z5128 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1352,(R Z6980 u24 24),Z1352,Z1352⟩,Z2175,(R u109 Z3151 109)⟩,⟨⟨(R u109 Z663 109),(R (R Z5406 u62 62) u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1522,(R Z7573 u24 24),Z1522,Z1522⟩,(R u109 Z2322 109),Z3536⟩,⟨⟨(R Z984 u87 87),(R (R Z5781 u62 62) u126 126),(R Z984 u87 87),(R Z984 u87 87)⟩,(R u113 (R u65 Z1714 65) 113),(R u113 Z2550 113),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3860,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z992,(R (R Z5821 u62 62) u126 126),Z992,Z992⟩,Z1754,(R u113 Z2555 113)⟩,⟨⟨Z187,(R (R Z4583 u62 62) u126 126),Z187,Z187⟩,⟨Z1144,(R Z6462 u24 24),Z1144,Z1144⟩,Z1981,Z2827⟩,⟨⟨Z459,(R (R (R Z5146 u62 62) u78 78) u126 126),Z459,Z459⟩,⟨(R Z1357 u92 92),Z7022,(R Z1357 u92 92),(R Z1357 u92 92)⟩,Z2196,(R Z3235 u64 64)⟩,⟨⟨(R Z692 u16 16),(R (R Z5441 u62 62) u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1531,Z7584,Z1531,Z1531⟩,(R u109 Z2327 109),Z3575⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4114 u62 62) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1036 u92 92),Z6044,(R Z1036 u92 92),(R Z1036 u92 92)⟩,Z1784,(R u113 Z2617 113)⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4919 u62 62) u78 78) u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1238,Z6722,Z1238,Z1238⟩,Z2021,Z2893⟩,⟨⟨Z505,(R (R Z5206 u62 62) u126 126),Z505,Z505⟩,⟨(R Z1410 u92 92),Z7161,(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u107 Z2228 107),Z3318⟩,⟨⟨(R u80 Z810 80),Z5602,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u23 Z1574 23),(R Z7663 u24 24),(R u23 Z1574 23),(R u23 Z1574 23)⟩,(R u109 (R u107 Z2409 107) 109),Z3618⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4305 u62 62) u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1094 u87 87),Z6182,(R Z1094 u87 87),(R Z1094 u87 87)⟩,Z1869,(R u49 Z2688 49)⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R Z5010 u62 62) u126 126),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1293,Z6833,Z1293,Z1293⟩,(R u56 Z2055 56),Z2992⟩,⟨⟨(R u107 Z548 107),Z5267,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1466,(R Z7399 u24 24),Z1466,Z1466⟩,(R u43 Z2247 43),Z3395⟩,⟨⟨Z883,(R (R Z5670 u62 62) u126 126),Z883,Z883⟩,⟨Z1599,Z7708,Z1599,Z1599⟩,(R u49 Z2499 49),Z3708⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4496,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1127,Z6406,Z1127,Z1127⟩,(R u109 Z1924 109),Z2770⟩,⟨⟨(R Z352 u87 87),(R (R (R Z5086 u62 62) u78 78) u126 126),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u28 Z1322 28),(R Z6959 u24 24),(R u28 Z1322 28),(R u28 Z1322 28)⟩,Z2086,(R u60 (R u28 Z3067 28) 60)⟩,⟨⟨(R u80 Z604 80),(R (R Z5361 u62 62) u126 126),(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1506,Z7459,Z1506,Z1506⟩,(R u45 Z2308 45),Z3467⟩,⟨⟨Z931,(R (R Z5736 u62 62) u126 126),Z931,Z931⟩,(R (R (R Z1649 u16 16) u24 24) u64 64),(R u113 Z2521 113),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u28 Z1004 28),(R (R Z5855 u62 62) u126 126),(R u28 Z1004 28),(R u28 Z1004 28)⟩,Z1769,Z2575⟩,⟨⟨(R Z193 u72 72),(R (R Z4644 u62 62) u126 126),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u23 Z1159 23),(R Z6472 u24 24),(R u23 Z1159 23),(R u23 Z1159 23)⟩,Z1986,(R (R Z2836 u87 87) u120 120)⟩,⟨⟨Z477,(R Z5167 u78 78),Z477,Z477⟩,⟨(R u28 Z1361 28),Z7101,(R u28 Z1361 28),(R u28 Z1361 28)⟩,Z2204,(R u128 Z3239 128)⟩,⟨⟨(R Z697 u16 16),(R (R Z5471 u62 62) u126 126),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R Z1541 u62 62),Z7620,(R Z1541 u62 62),(R Z1541 u62 62)⟩,(R u45 Z2333 45),Z3589⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4138 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1041 u92 92),(R Z6056 u24 24),(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R u107 Z1819 107),(R u60 (R u56 Z2645 56) 60)⟩,⟨⟨(R u8 Z249 8),(R (R Z4950 u62 62) u126 126),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R (R Z1253 u72 72) u120 120),Z6745,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,Z2034,(R u113 Z2921 113)⟩,⟨⟨Z509,Z5241,Z509,Z509⟩,⟨(R u60 (R u28 Z1417 28) 60),Z7200,(R u60 (R u28 Z1417 28) 60),(R u60 (R u28 Z1417 28) 60)⟩,(R u107 Z2233 107),Z3322⟩,⟨⟨(R u80 (R (R Z825 u72 72) u78 78) 80),(R (R Z5630 u62 62) u126 126),(R u80 (R (R Z825 u72 72) u78 78) 80),(R u80 (R (R Z825 u72 72) u78 78) 80)⟩,⟨(R u23 Z1581 23),(R Z7673 u24 24),(R u23 Z1581 23),(R u23 Z1581 23)⟩,Z2435,Z3635⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4362 u62 62) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1102,Z6300,Z1102,Z1102⟩,Z1877,(R u113 Z2712 113)⟩,⟨⟨(R u23 (R u8 Z303 8) 23),(R (R Z5040 u62 62) u126 126),(R u23 (R u8 Z303 8) 23),(R u23 (R u8 Z303 8) 23)⟩,⟨Z1304,Z6869,Z1304,Z1304⟩,(R u56 (R u8 Z2059 8) 56),(R Z2996 u124 124)⟩,⟨⟨(R u107 Z557 107),(R (R Z5290 u62 62) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1471,(R Z7425 u24 24),Z1471,Z1471⟩,(R u43 Z2251 43),Z3433⟩,⟨⟨Z907,(R (R Z5691 u62 62) u126 126),Z907,Z907⟩,⟨Z1605,Z7782,Z1605,Z1605⟩,(R u113 Z2507 113),Z3719⟩⟩,⟨⟨⟨Z141,Z4516,Z141,Z141⟩,⟨Z1131,Z6422,Z1131,Z1131⟩,Z1939,(R Z2783 u120 120)⟩,⟨⟨(R u8 Z366 8),(R Z5115 u78 78),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1339,(R Z6973 u24 24),Z1339,Z1339⟩,Z2102,(R u45 Z3119 45)⟩,⟨⟨(R u45 Z622 45),(R (R Z5371 u62 62) u126 126),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1514,(R Z7507 u24 24),Z1514,Z1514⟩,(R u45 Z2312 45),Z3493⟩,⟨⟨Z936,(R (R Z5745 u62 62) u126 126),Z936,Z936⟩,(R u128 Z1660 128),(R u49 Z2527 49),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3884,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1019,Z5978,Z1019,Z1019⟩,Z1774,(R u49 Z2591 49)⟩,⟨⟨(R u1 Z206 1),(R (R Z4702 u62 62) u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u23 Z1163 23),(R Z6484 u24 24),(R u23 Z1163 23),(R u23 Z1163 23)⟩,Z1991,(R u56 Z2841 56)⟩,⟨⟨Z484,(R Z5178 u78 78),Z484,Z484⟩,⟨Z1397,(R Z7112 u24 24),Z1397,Z1397⟩,(R u43 Z2213 43),(R u128 Z3246 128)⟩,⟨⟨(R Z748 u16 16),Z5487,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1547,(R Z7652 u24 24),Z1547,Z1547⟩,(R u109 Z2356 109),Z3601⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4168 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1076,Z6112,Z1076,Z1076⟩,Z1837,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨(R u8 Z263 8),(R (R Z4964 u62 62) u126 126),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1276,(R Z6794 u24 24),Z1276,Z1276⟩,Z2043,(R u113 Z2937 113)⟩,⟨⟨(R u43 Z519 43),Z5252,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u60 (R u28 Z1423 28) 60),(R Z7233 u24 24),(R u60 (R u28 Z1423 28) 60),(R u60 (R u28 Z1423 28) 60)⟩,(R u107 Z2237 107),Z3341⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5642,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1585,(R Z7679 u24 24),Z1585,Z1585⟩,(R (R Z2460 u16 16) u64 64),Z3656⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4430,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1112,Z6340,Z1112,Z1112⟩,Z1885,(R u113 Z2719 113)⟩,⟨⟨(R u23 Z320 23),(R (R Z5056 u62 62) u126 126),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u28 Z1308 28),(R Z6889 u24 24),(R u28 Z1308 28),(R u28 Z1308 28)⟩,(R u56 (R u8 Z2065 8) 56),(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨(R u28 Z568 28),(R (R Z5305 u62 62) u126 126),(R u28 Z568 28),(R u28 Z568 28)⟩,⟨Z1489,(R Z7430 u24 24),Z1489,Z1489⟩,(R u107 Z2272 107),Z3454⟩,⟨⟨Z922,Z5697,Z922,Z922⟩,Z1614,(R u113 Z2511 113),Z3735⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z4545 u62 62) u126 126),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1135,Z6434,Z1135,Z1135⟩,Z1962,Z2787⟩,⟨⟨Z406,(R Z5122 u78 78),Z406,Z406⟩,⟨Z1343,(R Z6977 u24 24),Z1343,Z1343⟩,(R u109 (R u107 Z2140 107) 109),(R u109 Z3145 109)⟩,⟨⟨(R u109 Z657 109),Z5391,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1518,(R Z7570 u24 24),Z1518,Z1518⟩,(R u109 Z2317 109),Z3500⟩,⟨⟨Z972,(R (R Z5766 u62 62) u126 126),Z972,Z972⟩,(R u128 (R u80 Z1667 80) 128),(R u49 Z2531 49),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4080,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1027,Z6006,Z1027,Z1027⟩,Z1779,(R u113 Z2605 113)⟩,⟨⟨(R u65 Z227 65),(R Z4906 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1167 23),Z6606,(R u23 Z1167 23),(R u23 Z1167 23)⟩,Z1995,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨Z495,(R (R (R Z5192 u62 62) u78 78) u126 126),Z495,Z495⟩,⟨Z1401,Z7142,Z1401,Z1401⟩,(R u43 Z2224 43),(R u128 (R (R (R Z3312 u120 120) u124 124) u126 126) 128)⟩,⟨⟨Z764,(R (R Z5501 u62 62) u126 126),Z764,Z764⟩,⟨(R (R Z1569 u78 78) u126 126),(R Z7656 u24 24),(R (R Z1569 u78 78) u126 126),(R (R Z1569 u78 78) u126 126)⟩,(R u45 (R u43 Z2383 43) 45),Z3614⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4216,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1089 u87 87),(R Z6122 u24 24),(R Z1089 u87 87),(R Z1089 u87 87)⟩,Z1862,Z2681⟩,⟨⟨Z292,(R (R Z4989 u62 62) u126 126),Z292,Z292⟩,⟨Z1284,(R Z6821 u24 24),Z1284,Z1284⟩,Z2048,(R u60 Z2960 60)⟩,⟨⟨(R u43 Z531 43),Z5258,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u60 (R u28 Z1431 28) 60),Z7257,(R u60 (R u28 Z1431 28) 60),(R u60 (R u28 Z1431 28) 60)⟩,(R u107 Z2241 107),Z3375⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5657,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u23 Z1589 23),(R Z7685 u24 24),(R u23 Z1589 23),(R u23 Z1589 23)⟩,(R u49 Z2490 49),Z3684⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4463 u62 62) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1122,Z6372,Z1122,Z1122⟩,Z1889,Z2731⟩,⟨⟨(R Z348 u72 72),(R (R (R Z5071 u62 62) u78 78) u126 126),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u28 Z1318 28),(R Z6934 u24 24),(R u28 Z1318 28),(R u28 Z1318 28)⟩,(R u56 (R u8 Z2069 8) 56),(R u107 Z3042 107)⟩,⟨⟨(R Z587 u16 16),Z5319,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1495,Z7442,Z1495,Z1495⟩,(R u45 Z2299 45),Z3462⟩,⟨⟨Z926,Z5716,Z926,Z926⟩,(R Z1622 u87 87),(R u113 Z2516 113),Z3760⟩⟩,⟨⟨⟨Z177,Z4570,Z177,Z177⟩,⟨Z1140,Z6442,Z1140,Z1140⟩,Z1975,(R u56 Z2795 56)⟩,⟨⟨(R u65 Z437 65),(R Z5130 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1353,Z6983,Z1353,Z1353⟩,Z2176,(R Z3153 u126 126)⟩,⟨⟨(R u109 Z664 109),(R (R Z5410 u62 62) u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1524,(R Z7574 u24 24),Z1524,Z1524⟩,(R u109 Z2323 109),Z3540⟩,⟨⟨(R Z985 u87 87),Z5791,(R Z985 u87 87),(R Z985 u87 87)⟩,(R u113 (R u65 Z1720 65) 113),(R u113 Z2551 113),Z3831⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22671 ok22671)
