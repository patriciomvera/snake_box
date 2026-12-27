import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s42006 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2072701) (lf 57349) (lf 57349)) (node (lf 15637815433) (lf 1080966172667043898) (lf 15637815433) (lf 15637815433)) (node (lf 1597507) (lf 8855337977568157040698) (lf 1597507) (lf 1597507)) (node (lf 6778560549) (lf 1153055654555844622) (lf 6778560549) (lf 6778560549))) (node (node (lf 1677795333) (lf 3277077) (lf 1677795333) (lf 1677795333)) (node (lf 61027123585039) (lf 837764098891923480) (lf 61027123585039) (lf 61027123585039)) (node (lf 7969930299079227113608) (lf 114358336774152) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449960491) (lf 1153019372147982372) (lf 7449960491) (lf 7449960491))) (node (node (lf 1220629) (lf 3162479) (lf 1220629) (lf 1220629)) (node (lf 105015642841255) (lf 116559775957038) (lf 105015642841255) (lf 105015642841255)) (node (lf 131405532684431) (lf 17181573203) (lf 131405532684431) (lf 131405532684431)) (node (lf 131957436235982) (lf 1153049059767681072) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 120958896832660) (lf 116559776604244) (lf 120958896832660) (lf 120958896832660)) (node (lf 12953559227) (lf 1080969471201902638) (lf 12953559227) (lf 12953559227)) (node (lf 16711885013) (lf 6051198665889813790732) (lf 16711885013) (lf 16711885013)) (node (lf 139104933028069) (lf 1153055660864077932) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 1597575) (lf 141304224653533) (lf 1597575) (lf 1597575)) (node (lf 129204227498123) (lf 927848738507571264) (lf 129204227498123) (lf 129204227498123)) (node (lf 117111747322053) (lf 7527172407557188288576) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274535) (lf 1153052356423565332) (lf 7047274535) (lf 7047274535))) (node (node (lf 5033271307) (lf 3195179) (lf 5033271307) (lf 5033271307)) (node (lf 11289920815357025861650) (lf 1134990677302951960) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1679437) (lf 1062965520066510862) (lf 1679437) (lf 1679437)) (node (lf 68727060930661) (lf 6936768496512700645414) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1220741) (lf 94568200822808) (lf 1220741) (lf 1220741)) (node (lf 1405158271937331224) (lf 954865387127341114) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 696403) (lf 114359947821064) (lf 696403) (lf 696403)) (node (lf 132507192074449) (lf 1153025970560024632) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 319523) (lf 102265520603182) (lf 319523) (lf 319523)) (node (lf 1548461) (lf 1080980466318344238) (lf 1548461) (lf 1548461)) (node (lf 2056403) (lf 1153022669072302092) (lf 2056403) (lf 2056403)) (lf 974963))) (node (node (node (lf 4630814725) (lf 141304224751857) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577765) (lf 954873077803057187) (lf 130304007577765) (lf 130304007577765)) (node (lf 98531217785703672605851654) (lf 9150539929242110165056) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755017) (lf 855781796473192498) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11610988677) (lf 3178813) (lf 11610988677) (lf 11610988677)) (node (lf 16443220147) (lf 9297996766251510611992) (lf 16443220147) (lf 16443220147)) (node (lf 112713566560397) (lf 116012436733990) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057823917) (lf 1153018273038991402) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1499287) (lf 918823944382414872) (lf 1499287) (lf 1499287)) (node (lf 16711622809) (lf 954875282731991116) (lf 16711622809) (lf 16711622809)) (node (lf 9003002018649834406036) (lf 6789203534629336137736) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9445818464107210014896) (lf 9003074060844199149628) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1876133) (lf 138551552344110) (lf 1876133) (lf 1876133)) (node (lf 106115691405495) (lf 7600923349557583544374) (lf 106115691405495) (lf 106115691405495)) (node (lf 843877) (lf 114359947870222) (lf 843877) (lf 843877)) (lf 545000433883217976))) (node (node (node (lf 2617368583) (lf 3285391) (lf 2617368583) (lf 2617368583)) (node (lf 26941189349391) (lf 1135019269370642508) (lf 26941189349391) (lf 26941189349391)) (node (lf 468422744657657864) (lf 9150539935839179931724) (lf 468422744657657864) (lf 468422744657657864)) (node (lf 136905372803301) (lf 114362363936836) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 3288457225) (lf 3195235) (lf 3288457225) (lf 3288457225)) (node (lf 1098981675118133396) (lf 9150503878454858579992) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 8707854107422429315212) (lf 140751649767472) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584211047) (lf 936849889374437424) (lf 7584211047) (lf 7584211047))) (node (node (lf 7969714099905612644488) (lf 100067101294627) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 138001394393267) (lf 927841584031383598) (lf 138001394393267) (lf 138001394393267)) (node (lf 2023623) (lf 1153025967338799112) (lf 2023623) (lf 2023623)) (node (lf 68727597867123) (lf 1153049061109858372) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11208532105) (lf 1080971125167358006) (lf 11208532105) (lf 11208532105)) (node (lf 141300197744825) (lf 9298086854736732602422) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990891) (lf 1153018271159943182) (lf 1990891) (lf 1990891)) (lf 9445854497302006923448)))) (node (node (node (node (lf 548871) (lf 563017031416119388) (lf 548871) (lf 548871)) (node (lf 1044931881714614408) (lf 1116994970222878778) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1630403) (lf 7822338323837052616762) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 7231862348601457147924) (lf 15638241445) (lf 15638241445))) (node (node (lf 10268778631) (lf 3178789) (lf 10268778631) (lf 10268778631)) (node (lf 7583703087) (lf 1080958478770372632) (lf 7583703087) (lf 7583703087)) (node (lf 8560262142083443753096) (lf 1071972718918615048) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726091) (lf 1153024869706203172) (lf 15906726091) (lf 15906726091))) (node (node (lf 1243039678052057092) (lf 3178869) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 135801968418983) (lf 837769597792239670) (lf 135801968418983) (lf 135801968418983)) (node (lf 1071971074416623758) (lf 140753461993582) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 62129856946225) (lf 1153055656837546032) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12819112087) (lf 131954482970736) (lf 12819112087) (lf 12819112087)) (node (lf 12685107373) (lf 954873077803057198) (lf 12685107373) (lf 12685107373)) (node (lf 16711884953) (lf 140748226920460) (lf 16711884953) (lf 16711884953)) (lf 16712114405))) (node (node (node (lf 1597587) (lf 9445872513900345131196) (lf 1597587) (lf 1597587)) (node (lf 8633913990596238000266) (lf 1080969471201927232) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 125907571875973) (lf 9150485886046581620800) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040927463) (lf 846768000148668454) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476770955) (lf 3211569) (lf 11476770955) (lf 11476770955)) (node (lf 12550824083) (lf 7527091320773662916632) (lf 12550824083) (lf 12550824083)) (node (lf 59929625468997) (lf 140751649538068) (lf 59929625468997) (lf 59929625468997)) (node (lf 110016824881924623630630988) (lf 8707709970787567370278) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1237015) (lf 89620398587928) (lf 1237015) (lf 1237015)) (node (lf 1515703) (lf 900825490133680192) (lf 1515703) (lf 1515703)) (node (lf 1990867) (lf 936838891573641224) (lf 1990867) (lf 1990867)) (node (lf 132507191877809) (lf 1153051259327840312) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1368227) (lf 105557613084718) (lf 1368227) (lf 1368227)) (node (lf 1564735) (lf 1135039055815114798) (lf 1564735) (lf 1564735)) (node (lf 761941) (lf 936853185493450764) (lf 761941) (lf 761941)) (lf 16712130803))) (node (node (node (lf 13221568645) (lf 141304157634800) (lf 13221568645) (lf 13221568645)) (node (lf 103915460010125) (lf 1080973874818842696) (lf 103915460010125) (lf 103915460010125)) (node (lf 15503843527) (lf 9298276011418640646208) (lf 15503843527) (lf 15503843527)) (node (lf 66528037642313) (lf 114361558630456) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1171471) (lf 3326271) (lf 1171471) (lf 1171471)) (node (lf 12685090981) (lf 7822284261949826400280) (lf 12685090981) (lf 12685090981)) (node (lf 114912724033677) (lf 950360687853895722) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127590605) (lf 1153024870108856362) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 31337759301653) (lf 1080953530968047640) (lf 31337759301653) (lf 31337759301653)) (node (lf 34638710399003) (lf 1117005968829251662) (lf 34638710399003) (lf 34638710399003)) (node (lf 729111) (lf 7010591485112017682440) (lf 729111) (lf 729111)) (node (lf 9445818463007429755056) (lf 936856487383826494) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 30239724199943) (lf 878304194132918326) (lf 30239724199943) (lf 30239724199943)) (node (lf 105565935583414) (lf 9298023804341949300790) (lf 105565935583414) (lf 105565935583414)) (node (lf 942187) (lf 6272631653468280750094) (lf 942187) (lf 942187)) (lf 141303956300009))) (node (node (node (lf 9597689991) (lf 3350935) (lf 9597689991) (lf 9597689991)) (node (lf 61026184060967) (lf 1135020368882270286) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107132035271) (lf 9298276018015710412876) (lf 128107132035271) (lf 128107132035271)) (node (lf 16712016101) (lf 130855843659886) (lf 16712016101) (lf 16712016101))) (node (node (lf 3221340172) (lf 3342691) (lf 3221340172) (lf 3221340172)) (node (lf 31339772796967) (lf 9298086838244058185752) (lf 31339772796967) (lf 31339772796967)) (node (lf 60478441734214) (lf 140751649833016) (lf 60478441734214) (lf 60478441734214)) (node (lf 7449960527) (lf 936852088397725744) (lf 7449960527) (lf 7449960527))) (node (node (lf 7969822190145161560200) (lf 102266124582947) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 138001260109995) (lf 1135007169977434158) (lf 138001260109995) (lf 138001260109995)) (node (lf 1777753) (lf 1153029265873731592) (lf 1777753) (lf 1777753)) (node (lf 68727597867093) (lf 1062977069367787624) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 15637815463) (lf 864793393975787578) (lf 15637815463) (lf 15637815463)) (node (lf 106115557171377) (lf 9150666024534118629430) (lf 106115557171377) (lf 106115557171377)) (node (lf 1990819) (lf 936852086116024334) (lf 1990819) (lf 1990819)) (lf 8389615731)))) (node (node (node (node (lf 1106053) (lf 563013732344234044) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 900825483422728227) (lf 1400875) (lf 1400875)) (node (lf 55530505183301) (lf 9150512904345811009594) (lf 55530505183301) (lf 55530505183301)) (node (lf 16443547845) (lf 1153022669609173012) (lf 16443547845) (lf 16443547845))) (node (node (lf 110511187370117) (lf 3309861) (lf 110511187370117) (lf 110511187370117)) (node (lf 16174686381) (lf 837753097467314200) (lf 16174686381) (lf 16174686381)) (node (lf 5167996939) (lf 1044951121422778380) (lf 5167996939) (lf 5167996939)) (node (lf 16040943787) (lf 1062963872275464228) (lf 16040943787) (lf 16040943787))) (node (node (lf 117108257235091) (lf 3342709) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653869361651925142) (lf 927841590339813430) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 132505178595529) (lf 1152998479547695112) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129789829168) (lf 1153029268692303922) (lf 62129789829168) (lf 62129789829168))) (node (node (lf 12751995030) (lf 136352529481848) (lf 12751995030) (lf 12751995030)) (node (lf 139100906021037) (lf 927853678659469358) (lf 139100906021037) (lf 139100906021037)) (node (lf 680011) (lf 1153012773467504652) (lf 680011) (lf 680011)) (lf 16980549845))) (node (node (node (lf 1409359877) (lf 9445872510601273245884) (lf 1409359877) (lf 1409359877)) (node (lf 97318390292621) (lf 1116998268757762112) (lf 97318390292621) (lf 97318390292621)) (node (lf 8412634141899923931268) (lf 8855355995265201438784) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577847527) (lf 846770199171924010) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624500363) (lf 3162419) (lf 13624500363) (lf 13624500363)) (node (lf 133603213598867) (lf 9297978751853001097240) (lf 133603213598867) (lf 133603213598867)) (node (lf 414373501882368012) (lf 17181597856) (lf 414373501882368012) (lf 414373501882368012)) (node (lf 13429788193594314358860) (lf 1071971071664439334) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 3691175943) (lf 819738699561877528) (lf 3691175943) (lf 3691175943)) (node (lf 136901614297241) (lf 1080969475228827712) (lf 136901614297241) (lf 136901614297241)) (node (lf 4280059004650550607940) (lf 6789167505832317108232) (lf 4280059004650550607940) (lf 4280059004650550607940)) (node (lf 141303419347153) (lf 8707746011679214305340) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 160531180961796) (lf 112163272884270) (lf 160531180961796) (lf 160531180961796)) (node (lf 35738356211759) (lf 7527109351664846848054) (lf 35738356211759) (lf 35738356211759)) (node (lf 8389369941) (lf 1153029266142167052) (lf 8389369941) (lf 8389369941)) (lf 16577781943))) (node (node (node (lf 11074183301) (lf 141303889133760) (lf 11074183301) (lf 11074183301)) (node (lf 6936768500368374268044) (lf 1135017070347386952) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1646665) (lf 9150512912042392404040) (lf 1646665) (lf 1646665)) (node (lf 13282196226605860044872) (lf 114361827065916) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 5301723143) (lf 3227973) (lf 5301723143) (lf 5301723143)) (node (lf 16443187365) (lf 7600959361861928157208) (lf 16443187365) (lf 16443187365)) (node (lf 130306960629957) (lf 116012436766762) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007368016167116) (lf 1044949474168602666) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 252215324504653832) (lf 1116982327987077144) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 67624059232307) (lf 1135023665873649748) (lf 67624059232307) (lf 67624059232307)) (node (lf 531473140044840982) (lf 8707691939896383438856) (lf 531473140044840982) (lf 531473140044840982)) (node (lf 16577896691) (lf 140751448555582) (lf 16577896691) (lf 16577896691))) (node (node (lf 10847144912192639614982) (lf 918834390481076278) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 35738356228145) (lf 9150485880549023481910) (lf 35738356228145) (lf 35738356228145)) (node (lf 1925349) (lf 8707610878401625505806) (lf 1925349) (lf 1925349)) (lf 141303956283577))) (node (node (node (lf 10134610055) (lf 3244301) (lf 10134610055) (lf 10134610055)) (node (lf 34637770743847) (lf 1135023667417153620) (lf 34637770743847) (lf 34637770743847)) (node (lf 114912455598217) (lf 9298239990318203011150) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175145161) (lf 1071986464424575084) (lf 16175145161) (lf 16175145161))) (node (node (lf 1543675923) (lf 3260777) (lf 1543675923) (lf 1543675923)) (node (lf 34638307680295) (lf 9150666008041444212760) (lf 34638307680295) (lf 34638307680295)) (node (lf 495439394686681102) (lf 1071972722408276028) (lf 495439394686681102) (lf 495439394686681102)) (node (lf 7449731119) (lf 8707718983484380266544) (lf 7449731119) (lf 7449731119))) (node (node (lf 12684894357) (lf 105564659515427) (lf 12684894357) (lf 12684894357)) (node (lf 1126003273486450858) (lf 954865381221548078) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 5973385241) (lf 1098992667415445512) (lf 5973385241) (lf 5973385241)) (node (lf 13724918087124272316500) (lf 1099008065410072684) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12416589989) (lf 900827140340645946) (lf 12416589989) (lf 12416589989)) (node (lf 106115288670369) (lf 7527136375461634375738) (lf 106115288670369) (lf 106115288670369)) (node (lf 7852597349) (lf 1153025967741452302) (lf 7852597349) (lf 7852597349)) (lf 1007723)))) (node (node (node (node (lf 1597573) (lf 139105067245805) (lf 1597573) (lf 1597573)) (node (lf 10994736874783047434250) (lf 918839882200645667) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 55531042086981) (lf 9298113878533520130106) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 1153029266679037972) (lf 1892455) (lf 1892455))) (node (node (lf 1138699) (lf 3227943) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 927825091356901400) (lf 1466419) (lf 1466419)) (node (lf 13758980235) (lf 950352989393338382) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 1153051257985663012) (lf 1941613) (lf 1941613))) (node (node (lf 1253525) (lf 13086605347) (lf 1253525) (lf 1253525)) (node (lf 35737953558553) (lf 1135007173199233078) (lf 35737953558553) (lf 35737953558553)) (node (lf 131955422773452) (lf 936830095480487944) (lf 131955422773452) (lf 131955422773452)) (node (lf 141303419363565) (lf 8560136028093227171896) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1581217) (lf 138551552737404) (lf 1581217) (lf 1581217)) (node (lf 16980123837) (lf 1135019264605519918) (lf 16980123837) (lf 16980123837)) (node (lf 1810643) (lf 1153018271025725452) (lf 1810643) (lf 1810643)) (lf 8121147507))) (node (node (node (lf 2483134469) (lf 8188248126) (lf 2483134469) (lf 2483134469)) (node (lf 130303739125925) (lf 1135012667535679552) (lf 130303739125925) (lf 130303739125925)) (node (lf 5302198343) (lf 8855365002464456196160) (lf 5302198343) (lf 5302198343)) (node (lf 15503777959) (lf 828759099197292592) (lf 15503777959) (lf 15503777959))) (node (node (lf 5167489029) (lf 3178809) (lf 5167489029) (lf 5167489029)) (node (lf 12416606357) (lf 7600896311467144855576) (lf 12416606357) (lf 12416606357)) (node (lf 114912724082885) (lf 140748494888996) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127639725) (lf 1153051258119880742) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12282175639) (lf 837753098071392280) (lf 12282175639) (lf 12282175639)) (node (lf 1515673) (lf 1080973873275338824) (lf 1515673) (lf 1515673)) (node (lf 119311307415701) (lf 6789194527430081380360) (lf 119311307415701) (lf 119311307415701)) (node (lf 141303419314353) (lf 140751448539196) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1315106069256880132) (lf 131954482479150) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 4228341815) (lf 9150422830154240180278) (lf 4228341815) (lf 4228341815)) (node (lf 1810645) (lf 1153051256375050252) (lf 1810645) (lf 1810645)) (lf 66528440393785))) (node (node (node (lf 1105927) (lf 3195139) (lf 1105927) (lf 1105927)) (node (lf 8707709974640019669132) (lf 1080976073842098252) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729259970569) (lf 9150666034429723279432) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145191) (lf 1098981673909780540) (lf 16175145191) (lf 16175145191))) (node (node (lf 13892706439) (lf 3227975) (lf 13892706439) (lf 13892706439)) (node (lf 16443023509) (lf 9298059816646293913624) (lf 16443023509) (lf 16443023509)) (node (lf 8707854109071898132676) (lf 1098994318964588586) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298226494919463764140) (lf 1153052357899960362) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 396347555212066824) (lf 1135014318682636312) (lf 396347555212066824) (lf 396347555212066824)) (node (lf 67624193450027) (lf 837769590141796398) (lf 67624193450027) (lf 67624193450027)) (node (lf 1777815) (lf 936852085713371144) (lf 1777815) (lf 1777815)) (node (lf 16577880243) (lf 1153055657777070142) (lf 16577880243) (lf 16577880243))) (node (node (lf 15503515783) (lf 954870335600754742) (lf 15503515783) (lf 15503515783)) (node (lf 35738289111088) (lf 9150503894947532996662) (lf 35738289111088) (lf 35738289111088)) (node (lf 1925351) (lf 6936768483318561112078) (lf 1925351) (lf 1925351)) (lf 9445854497302812360920))) (node (node (node (lf 13356032135) (lf 3162383) (lf 13356032135) (lf 13356032135)) (node (lf 61026049810447) (lf 1135039060579942512) (lf 61026049810447) (lf 61026049810447)) (node (lf 128107668971721) (lf 9298276037806919712880) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449976939) (lf 6272640672762163413028) (lf 7449976939) (lf 7449976939))) (node (node (lf 10134659219) (lf 3195245) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 102266124582958) (lf 101717107957927) (lf 101717107957927)) (node (lf 131405666967751) (lf 140751649882174) (lf 131405666967751) (lf 131405666967751)) (node (lf 1080995317913796814) (lf 1044949474571255856) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12684796045) (lf 109964250415176) (lf 12684796045) (lf 12684796045)) (node (lf 1423205656265465914) (lf 900825483422728238) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 8120901705) (lf 1153052355618258952) (lf 8120901705) (lf 8120901705)) (node (lf 136905641320661) (lf 1153051262549065832) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 15637880997) (lf 927848738104918074) (lf 15637880997) (lf 15637880997)) (node (lf 9445602264933595545776) (lf 9150449853951027707962) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7315693637) (lf 1153049057485979662) (lf 7315693637) (lf 7315693637)) (lf 16980598971))))) (node (node (node (node (node (lf 90117) (lf 68727732084845) (lf 90117) (lf 90117)) (node (lf 15637880969) (lf 1080971125435793466) (lf 15637880969) (lf 15637880969)) (node (lf 565315) (lf 9150485882748046737466) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 846764700808478740) (lf 15906709733) (lf 15906709733))) (node (node (lf 40133852209157) (lf 3293461) (lf 40133852209157) (lf 40133852209157)) (node (lf 1450033) (lf 864785696656195608) (lf 1450033) (lf 1450033)) (node (lf 8560226109437932765320) (lf 116012436488200) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7181262891) (lf 1153022670682914852) (lf 7181262891) (lf 7181262891))) (node (node (lf 46730922074131) (lf 3211631) (lf 46730922074131) (lf 46730922074131)) (node (lf 105015642841239) (lf 131952938975278) (lf 105015642841239) (lf 105015642841239)) (node (lf 1071971074416656582) (lf 17181597904) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 131407344877774) (lf 8781713125362212110384) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 120958896832652) (lf 116561320181844) (lf 120958896832652) (lf 120958896832652)) (node (lf 106115557187757) (lf 1116998268757737518) (lf 106115557187757) (lf 106115557187757)) (node (lf 14564368537) (lf 7231790286609372577804) (lf 14564368537) (lf 14564368537)) (node (lf 139104933028053) (lf 1153055660998295662) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 1204363) (lf 141304224653501) (lf 1204363) (lf 1204363)) (node (lf 837764100167843978) (lf 954870336271843392) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 125907840344261) (lf 7600959383852160712768) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449927719) (lf 846766900637040676) (lf 7449927719) (lf 7449927719))) (node (node (lf 2885804043) (lf 3244331) (lf 2885804043) (lf 2885804043)) (node (lf 12550856883) (lf 6863008534118911098904) (lf 12550856883) (lf 12550856883)) (node (lf 59928551710789) (lf 1071972719321268238) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722662989) (lf 8707655927592038826022) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 14295408773) (lf 94568939978776) (lf 14295408773) (lf 14295408773)) (node (lf 1405189058732695606) (lf 1080966176693944378) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 942163) (lf 140748226887688) (lf 942163) (lf 942163)) (node (lf 132507192074417) (lf 1153029269094957112) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 352291) (lf 107214866432046) (lf 352291) (lf 352291)) (node (lf 16980091053) (lf 1117009263874179118) (lf 16980091053) (lf 16980091053)) (node (lf 2056395) (lf 936852085981806604) (lf 2056395) (lf 2056395)) (lf 974951))) (node (node (node (lf 9463472261) (lf 141304224751809) (lf 9463472261) (lf 9463472261)) (node (lf 103915728511117) (lf 954873083104755784) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893181639) (lf 9298113881832055013440) (lf 13893181639) (lf 13893181639)) (node (lf 66528037642341) (lf 114361155977266) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13758472325) (lf 3195197) (lf 13758472325) (lf 13758472325)) (node (lf 12013838485) (lf 7379562404179991855128) (lf 12013838485) (lf 12013838485)) (node (lf 130305886871693) (lf 140751649685542) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091597) (lf 1153019372550635562) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 12282159239) (lf 927848735823216664) (lf 12282159239) (lf 12282159239)) (node (lf 1531963) (lf 1080976072298594380) (lf 1531963) (lf 1531963)) (node (lf 9002984002601856041108) (lf 936846588155150344) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8892402629997261095088) (lf 1153051259596275772) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 11611185285) (lf 837769590141796387) (lf 11611185285) (lf 11611185285)) (node (lf 12953575611) (lf 7822284278442500816950) (lf 12953575611) (lf 12953575611)) (node (lf 876645) (lf 1071944681774759950) (lf 876645) (lf 876645)) (lf 545000433077911608))) (node (node (node (lf 4764852231) (lf 3293443) (lf 4764852231) (lf 4764852231)) (node (lf 61026184060971) (lf 954876383787122766) (lf 61026184060971) (lf 61026184060971)) (node (lf 114912455614661) (lf 9298113888429124780108) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789388489) (lf 140750643003460) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 3288440841) (lf 3228003) (lf 3288440841) (lf 3288440841)) (node (lf 1098981675520786580) (lf 9298077831044803428376) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 8707854109071898083468) (lf 116012436832306) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584211023) (lf 8560118009296671146032) (lf 7584211023) (lf 7584211023))) (node (node (lf 7969822190145161576596) (lf 100067102187574) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105015911276715) (lf 954863182198259758) (lf 105015911276715) (lf 105015911276715)) (node (lf 1630359) (lf 936856483759947784) (lf 1630359) (lf 1630359)) (node (lf 66528306159701) (lf 9003074065242245660740) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 15637733541) (lf 1116999922186387510) (lf 15637733541) (lf 15637733541)) (node (lf 106115691323553) (lf 8855392018564662329398) (lf 106115691323553) (lf 106115691323553)) (node (lf 1925315) (lf 1153019370671587342) (lf 1925315) (lf 1925315)) (lf 9445854496202495295672)))) (node (node (node (node (lf 155659) (lf 563017031416119356) (lf 155659) (lf 155659)) (node (lf 1044936279761125512) (lf 1116999922454822970) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1663171) (lf 8855355991966666555450) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 1153011674492731412) (lf 16443613413) (lf 16443613413))) (node (node (lf 110511187370119) (lf 3195173) (lf 110511187370119) (lf 110511187370119)) (node (lf 7583834161) (lf 1116987275789402136) (lf 7583834161) (lf 7583834161)) (node (lf 1663051) (lf 140751649439752) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 1153025969217847332) (lf 15906726059) (lf 15906726059))) (node (node (lf 1243039678253408260) (lf 3195253) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 135802505322663) (lf 864791195556511798) (lf 135802505322663) (lf 135802505322663)) (node (lf 1071970524325265550) (lf 6789032397843495747592) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 62129856913457) (lf 8707709977384637136946) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12819112079) (lf 136350985551907) (lf 12819112079) (lf 12819112079)) (node (lf 1548475) (lf 1080973869248479278) (lf 1548475) (lf 1548475)) (node (lf 1117012018828214424) (lf 7231862344203410636812) (lf 1117012018828214424) (lf 1117012018828214424)) (lf 16712114389))) (node (node (node (lf 7158066364012550996100) (lf 9445872513900345000124) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1053944578863022218) (lf 1080971125838446656) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 125908377247941) (lf 9298059838636526469184) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577798375) (lf 114360350670886) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624254603) (lf 3244337) (lf 13624254603) (lf 13624254603)) (node (lf 16308986035) (lf 7822239225953552613400) (lf 16308986035) (lf 16308986035)) (node (lf 51132458639373) (lf 116009886548010) (lf 51132458639373) (lf 51132458639373)) (node (lf 13429788193594314408036) (lf 1153024869840420902) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1677910035) (lf 107212584632344) (lf 1677910035) (lf 1677910035)) (node (lf 12416639129) (lf 918839888643194944) (lf 12416639129) (lf 12416639129)) (node (lf 1728659) (lf 1153011673687425032) (lf 1728659) (lf 1728659)) (node (lf 141303419347177) (lf 1153052358839484472) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1400995) (lf 107215269134382) (lf 1400995) (lf 1400995)) (node (lf 35738356244535) (lf 1135043453861691438) (lf 35738356244535) (lf 35738356244535)) (node (lf 761933) (lf 9002866868873060663308) (lf 761933) (lf 761933)) (lf 16712130791))) (node (node (node (lf 10000375941) (lf 1157563659344281792) (lf 10000375941) (lf 10000375941)) (node (lf 130304812884133) (lf 1117002669690388552) (lf 130304812884133) (lf 130304812884133)) (node (lf 13893165191) (lf 9298077857433082495048) (lf 13893165191) (lf 13893165191)) (node (lf 13282196226605860044900) (lf 140749837697080) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 3154239499) (lf 3350935) (lf 3154239499) (lf 3154239499)) (node (lf 12685090965) (lf 8855301930079440338968) (lf 12685090965) (lf 12685090965)) (node (lf 130306960662733) (lf 950362886877184042) (lf 130306960662733) (lf 130306960662733)) (node (lf 139104127590573) (lf 1153025969620500522) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 31337759301641) (lf 1080947480969371672) (lf 31337759301641) (lf 31337759301641)) (node (lf 67624193466427) (lf 1135020367338766414) (lf 67624193466427) (lf 67624193466427)) (node (lf 974919) (lf 7231952413996934955016) (lf 974919) (lf 974919)) (node (lf 1990771) (lf 1153029269497610302) (lf 1990771) (lf 1990771))) (node (node (lf 10846928735012479320070) (lf 864791194952532022) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1581121) (lf 7600959378354602573878) (lf 1581121) (lf 1581121)) (node (lf 942147) (lf 1153011674090078222) (lf 942147) (lf 942147)) (lf 141303956299961))) (node (node (node (lf 10134560903) (lf 3178761) (lf 10134560903) (lf 10134560903)) (node (lf 34637904994319) (lf 1080980469741125716) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912455614601) (lf 8855392031758801862734) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241481) (lf 134154378543220) (lf 15638241481) (lf 15638241481))) (node (node (lf 3221340168) (lf 3178857) (lf 3221340168) (lf 3221340168)) (node (lf 34638441930791) (lf 8855392002071987912728) (lf 34638441930791) (lf 34638441930791)) (node (lf 43435675926542) (lf 950367286131720252) (lf 43435675926542) (lf 43435675926542)) (node (lf 7449960495) (lf 8707709976285125509168) (lf 7449960495) (lf 7449960495))) (node (node (lf 3959644171) (lf 102266125443130) (lf 3959644171) (lf 3959644171)) (node (lf 855787295844221098) (lf 864793387331960878) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 729173) (lf 1044949471886901256) (lf 729173) (lf 729173)) (node (lf 66528306045013) (lf 1071984268622545000) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 12416508041) (lf 864793387533336634) (lf 12416508041) (lf 12416508041)) (node (lf 141300197728441) (lf 9298239977124063477814) (lf 141300197728441) (lf 141300197728441)) (node (lf 8929278100447367282850) (lf 8707709957593427836942) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 8389615723)))) (node (node (node (node (lf 1138821) (lf 141304224768245) (lf 1138821) (lf 1138821)) (node (lf 58827831894059) (lf 900825489529700416) (lf 58827831894059) (lf 58827831894059)) (node (lf 42336097181701) (lf 9298086856935755857978) (lf 42336097181701) (lf 42336097181701)) (node (lf 16443547813) (lf 8707709960891962720276) (lf 16443547813) (lf 16443547813))) (node (node (lf 13490004101) (lf 3326245) (lf 13490004101) (lf 13490004101)) (node (lf 132504104607917) (lf 864774695634190360) (lf 132504104607917) (lf 132504104607917)) (node (lf 7181295691) (lf 1062965519932293132) (lf 7181295691) (lf 7181295691)) (node (lf 16846250155) (lf 1071971071530221604) (lf 16846250155) (lf 16846250155))) (node (node (lf 1220755) (lf 3252619) (lf 1220755) (lf 1220755)) (node (lf 9076626847213796245654) (lf 954863188104085558) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 132505178579145) (lf 6789041405042750504968) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129789796400) (lf 140751448457266) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 12751995022) (lf 138550008840227) (lf 12751995022) (lf 12751995022)) (node (lf 16980091067) (lf 954875276826345518) (lf 16980091067) (lf 16980091067)) (node (lf 1007699) (lf 936842190377009164) (lf 1007699) (lf 1007699)) (lf 16443547861))) (node (node (node (lf 2483101701) (lf 8255299647) (lf 2483101701) (lf 2483101701)) (node (lf 130304007577771) (lf 1116999922857476160) (lf 130304007577771) (lf 130304007577771)) (node (lf 8412670170696942895236) (lf 9150503900445091135552) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911047) (lf 855777398426681386) (lf 16040911047) (lf 16040911047))) (node (node (lf 909820592747806859) (lf 3195187) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 8929061901273685835922) (lf 7084387477402337886232) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 486431095920295948) (lf 950352990869733412) (lf 486431095920295948) (lf 486431095920295948)) (node (lf 139104396091627) (lf 140751448358950) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10268893331) (lf 878301993096364056) (lf 10268893331) (lf 10268893331)) (node (lf 1581241) (lf 1116998272247857216) (lf 1581241) (lf 1581241)) (node (lf 3394597273064513765396) (lf 7231889363602151653384) (lf 3394597273064513765396) (lf 3394597273064513765396)) (node (lf 141303419347121) (lf 1153029269363392572) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 160535408844834) (lf 113262784528430) (lf 160535408844834) (lf 160535408844834)) (node (lf 4362592311) (lf 7600896327959819272246) (lf 4362592311) (lf 4362592311)) (node (lf 8389369933) (lf 1071971069919608844) (lf 8389369933) (lf 8389369933)) (lf 1117028513516142774))) (node (node (node (lf 13221666949) (lf 1157563659344281792) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488486564) (lf 927853686511222860) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729259987013) (lf 9298086864632337252424) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282196226605860028488) (lf 1044938478381236284) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 5301985295) (lf 3260741) (lf 5301985295) (lf 5301985295)) (node (lf 16443187349) (lf 7822320290746845429784) (lf 16443187349) (lf 16443187349)) (node (lf 121509793800333) (lf 1044951123436044330) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007368016167084) (lf 1071971071932874794) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 396330512580509704) (lf 1116976278525206552) (lf 396330512580509704) (lf 396330512580509704)) (node (lf 33539064422427) (lf 1117024660526923888) (lf 33539064422427) (lf 33539064422427)) (node (lf 1777875) (lf 8781478916191355863048) (lf 1777875) (lf 1777875)) (node (lf 16846332147) (lf 1153049060707205182) (lf 16846332147) (lf 16846332147))) (node (node (lf 88859811120685952352403462) (lf 918841538581725238) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 35738222010417) (lf 9298059833138968330294) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990885) (lf 1153012773601722382) (lf 1990885) (lf 1990885)) (lf 141303956185305))) (node (node (node (lf 11208351879) (lf 3260685) (lf 11208351879) (lf 11208351879)) (node (lf 25841409253391) (lf 1117024659922944112) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107668906181) (lf 9150666041026793046100) (lf 128107668906181) (lf 128107668906181)) (node (lf 16712016073) (lf 140753327358060) (lf 16712016073) (lf 16712016073))) (node (node (lf 1812111379) (lf 3309929) (lf 1812111379) (lf 1812111379)) (node (lf 4353710855362368126998) (lf 9298239960631389061144) (lf 4353710855362368126998) (lf 4353710855362368126998)) (node (lf 114912858300615) (lf 140750105501756) (lf 114912858300615) (lf 114912858300615)) (node (lf 110620845065368920025317422) (lf 1153025970023153712) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14832378005) (lf 105564660326464) (lf 14832378005) (lf 14832378005)) (node (lf 1548349) (lf 1080966172666970158) (lf 1548349) (lf 1548349)) (node (lf 729161) (lf 140751448113160) (lf 729161) (lf 729161)) (node (lf 13724936101522781798484) (lf 140753327751276) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 11879620745) (lf 918836583665713187) (lf 11879620745) (lf 11879620745)) (node (lf 141300197695665) (lf 7600923351756606799930) (lf 141300197695665) (lf 141300197695665)) (node (lf 7047258181) (lf 1153029266276384782) (lf 7047258181) (lf 7047258181)) (lf 1007675)))) (node (node (node (node (lf 1138823) (lf 139105067245757) (lf 1138823) (lf 1138823)) (node (lf 10994736881380117200906) (lf 918839888039215168) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 97926681079912863791333380) (lf 9150666026733141884986) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449944167) (lf 140751448211476) (lf 7449944167) (lf 7449944167))) (node (node (lf 1006739467) (lf 3309863) (lf 1006739467) (lf 1006739467)) (node (lf 11289668611578869858322) (lf 954846689523777560) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 15772278987) (lf 950362884998135822) (lf 15772278987) (lf 15772278987)) (node (lf 68727060930667) (lf 1153052357497307172) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 14295441557) (lf 107214597963811) (lf 14295441557) (lf 14295441557)) (node (lf 66524816023607) (lf 864793394579767354) (lf 66524816023607) (lf 66524816023607)) (node (lf 131955422773448) (lf 828750301493657608) (lf 131955422773448) (lf 131955422773448)) (node (lf 132507192107217) (lf 8707709980683172020280) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12953329817) (lf 100059182383139) (lf 12953329817) (lf 12953329817)) (node (lf 12953559213) (lf 954876376337989678) (lf 12953559213) (lf 12953559213)) (node (lf 1810635) (lf 7010564465713276665868) (lf 1810635) (lf 1810635)) (lf 991351))) (node (node (node (lf 4630618117) (lf 8188182590) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125901) (lf 1135014321366990912) (lf 130303739125901) (lf 130303739125901)) (node (lf 6912811079) (lf 9150512907644345892928) (lf 6912811079) (lf 6912811079)) (node (lf 9076870068535266164902) (lf 114361021759536) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1207006482449645572) (lf 3211577) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 16443187379) (lf 7822257240352062128152) (lf 16443187379) (lf 16443187379)) (node (lf 130306155323595) (lf 140751649669156) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307900154029) (lf 1153052357631524902) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1237139) (lf 878304192119652376) (lf 1237139) (lf 1237139)) (node (lf 2039993) (lf 1117002670294368328) (lf 2039993) (lf 2039993)) (node (lf 134704470204565) (lf 7231916385199915925512) (lf 134704470204565) (lf 134704470204565)) (node (lf 132506789224625) (lf 8707908141265799938108) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1417381) (lf 136350381572142) (lf 1417381) (lf 1417381)) (node (lf 4228341807) (lf 9297996782744185028662) (lf 4228341807) (lf 4228341807)) (node (lf 16980353229) (lf 1153052355886694412) (lf 16980353229) (lf 16980353229)) (lf 66528306077753))) (node (node (node (lf 1006706695) (lf 3219847) (lf 1006706695) (lf 1006706695)) (node (lf 8707709976289488437388) (lf 1117004868713644108) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 468422744657674308) (lf 9298239987019668127816) (lf 468422744657674308) (lf 468422744657674308)) (node (lf 136904835915977) (lf 140750106132540) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 113259295359110) (lf 3293511) (lf 113259295359110) (lf 113259295359110)) (node (lf 846777896962130068) (lf 7600977376260437671960) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 8117504253868195217548) (lf 140748897542186) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298240007367613317292) (lf 1153055656434892842) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 88520954912905) (lf 11543101475) (lf 88520954912905) (lf 88520954912905)) (node (lf 105016045559987) (lf 864791188308672558) (lf 105016045559987) (lf 105016045559987)) (node (lf 1728711) (lf 8707709954294892953608) (lf 1728711) (lf 1728711)) (node (lf 16846315699) (lf 1062963874422947908) (lf 16846315699) (lf 16846315699))) (node (node (lf 1035927981061849222) (lf 1080963973643681827) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 35738154893360) (lf 9298077847537477845046) (lf 35738154893360) (lf 35738154893360)) (node (lf 1990887) (lf 7231916388498450808846) (lf 1990887) (lf 1990887)) (lf 9445854497302812360888))) (node (node (node (lf 7305658333200028598407) (lf 3293455) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 34637770711055) (lf 1135043458626453624) (lf 34637770711055) (lf 34637770711055)) (node (lf 119311039013001) (lf 950352988990685192) (lf 119311039013001) (lf 119311039013001)) (node (lf 8255283307) (lf 1153012775078117412) (lf 8255283307) (lf 8255283307))) (node (node (lf 12013707411) (lf 3244397) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669491) (lf 105564659515438) (lf 135802102669491) (lf 135802102669491)) (node (lf 114912858267791) (lf 140751649931332) (lf 114912858267791) (lf 114912858267791)) (node (lf 131957436268774) (lf 1062963873080770608) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 14832279693) (lf 112161729380387) (lf 14832279693) (lf 14832279693)) (node (lf 1423205656265465914) (lf 918839882200645678) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 5973286937) (lf 1153055654153191432) (lf 5973286937) (lf 5973286937)) (node (lf 16712114419) (lf 1153052362060709992) (lf 16712114419) (lf 16712114419))) (node (node (lf 15637717129) (lf 954870335869190202) (lf 15637717129) (lf 15637717129)) (node (lf 9445602264933595545760) (lf 9298023806540972556346) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7315693605) (lf 8781713106670514438158) (lf 7315693605) (lf 7315693605)) (lf 16846315707))))) (node (node (node (node (node (lf 90119) (lf 68727329366077) (lf 90119) (lf 90119)) (node (lf 828759099600830600) (lf 1116994970222805027) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 581699) (lf 9298059835337991585850) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 114359947919380) (lf 16443580645) (lf 16443580645))) (node (node (lf 4899151881) (lf 3244315) (lf 4899151881) (lf 4899151881)) (node (lf 4362477615) (lf 900814493675225112) (lf 4362477615) (lf 4362477615)) (node (lf 8560262138234951729288) (lf 1044951121154342920) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040960235) (lf 936852087592419364) (lf 16040960235) (lf 16040960235))) (node (node (lf 46730922074117) (lf 3285391) (lf 46730922074117) (lf 46730922074117)) (node (lf 135802505322675) (lf 136350985551918) (lf 135802505322675) (lf 135802505322675)) (node (lf 936862535504150670) (lf 140753059340392) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1974385) (lf 1153051258790969392) (lf 1974385) (lf 1974385))) (node (node (lf 120958896734348) (lf 131952938975267) (lf 120958896734348) (lf 120958896734348)) (node (lf 12953559227) (lf 1135012667535654958) (lf 12953559227) (lf 12953559227)) (node (lf 16711885001) (lf 828750301762093068) (lf 16711885001) (lf 16711885001)) (lf 16980582645))) (node (node (node (lf 1335435) (lf 139104664527037) (lf 1335435) (lf 1335435)) (node (lf 1053944578930204834) (lf 1080969471201902627) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 125908377215173) (lf 7822320312737077985344) (lf 125908377215173) (lf 125908377215173)) (node (lf 7986798631) (lf 114360216453156) (lf 7986798631) (lf 7986798631))) (node (node (lf 5033517067) (lf 3326251) (lf 5033517067) (lf 5033517067)) (node (lf 12282388627) (lf 7084369463003828371480) (lf 12282388627) (lf 12282388627)) (node (lf 42336231399437) (lf 140751649488910) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930637) (lf 1153018272770555942) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1745045) (lf 94568201084952) (lf 1745045) (lf 1745045)) (node (lf 1405189058262908952) (lf 1116994973712973882) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1745107) (lf 6789140484234552836104) (lf 1745107) (lf 1745107)) (node (lf 141303419363537) (lf 140751448506424) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 417827) (lf 105557411610659) (lf 417827) (lf 417827)) (node (lf 2072765) (lf 1135023662652096558) (lf 2072765) (lf 2072765)) (node (lf 137453719142602) (lf 8707709956493916209164) (lf 137453719142602) (lf 137453719142602)) (lf 974903))) (node (node (node (lf 10000343173) (lf 141304224686273) (lf 10000343173) (lf 10000343173)) (node (lf 130304812916909) (lf 954873077803057219) (lf 130304812916909) (lf 130304812916909)) (node (lf 15503794375) (lf 9150666030031676768320) (lf 15503794375) (lf 15503794375)) (node (lf 62129454227529) (lf 140749435043890) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 13758734477) (lf 3244349) (lf 13758734477) (lf 13758734477)) (node (lf 16443138213) (lf 7527136356769936703512) (lf 16443138213) (lf 16443138213)) (node (lf 121510062301381) (lf 950356289807319082) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104396091565) (lf 1153022671085568042) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1253401) (lf 954852741401444376) (lf 1253401) (lf 1253401)) (node (lf 34638710399027) (lf 1135019267827138636) (lf 34638710399027) (lf 34638710399027)) (node (lf 9003002017000365523092) (lf 1153019370268934152) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445818464107209818288) (lf 1153052359107919932) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 15369347237) (lf 837769597188259894) (lf 15369347237) (lf 15369347237)) (node (lf 12953575607) (lf 8855301946572114755638) (lf 12953575607) (lf 12953575607)) (node (lf 876647) (lf 140748226936846) (lf 876647) (lf 876647)) (lf 544999333566283832))) (node (node (node (lf 2617434119) (lf 3318163) (lf 2617434119) (lf 2617434119)) (node (lf 34637904994343) (lf 1080977173353726030) (lf 34637904994343) (lf 34637904994343)) (node (lf 128106595147973) (lf 9150666036628746534988) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175145189) (lf 127557308776552) (lf 16175145189) (lf 16175145189))) (node (node (lf 939622408) (lf 3260771) (lf 939622408) (lf 939622408)) (node (lf 1499191) (lf 8855364980474223640600) (lf 1499191) (lf 1499191)) (node (lf 1695823) (lf 140751649783858) (lf 1695823) (lf 1695823)) (node (lf 7584210991) (lf 1153022671488221232) (lf 7584210991) (lf 7584210991))) (node (node (lf 7969822186296669536392) (lf 100067101401142) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 138001528610995) (lf 1080963973643681838) (lf 138001528610995) (lf 138001528610995)) (node (lf 2023575) (lf 8707745983091911983112) (lf 2023575) (lf 2023575)) (node (lf 68727329415253) (lf 1153052359644790852) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12416589991) (lf 1135014320695902262) (lf 12416589991) (lf 12416589991)) (node (lf 141300197744817) (lf 9150539923744552026166) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925283) (lf 936849887092736014) (lf 1925283) (lf 1925283)) (lf 2056315)))) (node (node (node (node (lf 548875) (lf 563017031415988284) (lf 548875) (lf 548875)) (node (lf 1044936280432230536) (lf 1135009371618508858) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1613893) (lf 9150503897146556252218) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 936845489448812564) (lf 15906676933) (lf 15906676933))) (node (node (lf 13490004103) (lf 3227941) (lf 13490004103) (lf 13490004103)) (node (lf 1369155863667154990) (lf 1135001674298916888) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 5302231115) (lf 950352989259120652) (lf 5302231115) (lf 5302231115)) (node (lf 16846282987) (lf 936856485638996004) (lf 16846282987) (lf 16846282987))) (node (node (lf 10268876947) (lf 3277173) (lf 10268876947) (lf 10268876947)) (node (lf 7010591510958326464662) (lf 900819992575541302) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 114912858317001) (lf 7231754255613330292744) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129722695729) (lf 1153024870645727282) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12819030159) (lf 136350985904248) (lf 12819030159) (lf 12819030159)) (node (lf 16980091067) (lf 1117002666804314158) (lf 16980091067) (lf 16980091067)) (node (lf 761931) (lf 1153011673955860492) (lf 761931) (lf 761931)) (lf 139104664461525))) (node (node (node (lf 1089541) (lf 9445872513899808129212) (lf 1089541) (lf 1089541)) (node (lf 97318390292645) (lf 1116998268757737507) (lf 97318390292645) (lf 97318390292645)) (node (lf 8412670172896167502018) (lf 7600977398250670227520) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257863) (lf 140748629737510) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476787339) (lf 3309873) (lf 11476787339) (lf 11476787339)) (node (lf 16308920467) (lf 8855256894083166552088) (lf 16308920467) (lf 16308920467)) (node (lf 59928551661581) (lf 116010826072120) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429734148749317144652) (lf 1153025969352065062) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1677910023) (lf 819738698689306648) (lf 1677910023) (lf 1677910023)) (node (lf 16711622839) (lf 927847087897952320) (lf 16711622839) (lf 16711622839)) (node (lf 1744981) (lf 6789149491433807593480) (lf 1744981) (lf 1744981)) (node (lf 132507057856721) (lf 8707718990081450033212) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1466531) (lf 109964249595950) (lf 1466531) (lf 1466531)) (node (lf 35738356244527) (lf 7084387493895012302902) (lf 35738356244527) (lf 35738356244527)) (node (lf 1024093) (lf 1153025967607234572) (lf 1024093) (lf 1024093)) (lf 16712130743))) (node (node (node (lf 11074117765) (lf 141304157634752) (lf 11074117765) (lf 11074117765)) (node (lf 130303739076749) (lf 1117002671837872200) (lf 130303739076749) (lf 130303739076749)) (node (lf 15503777927) (lf 7822347338732888768584) (lf 15503777927) (lf 15503777927)) (node (lf 13282160193960349040712) (lf 855787294031331388) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 5301723147) (lf 3178821) (lf 5301723147) (lf 5301723147)) (node (lf 16443220153) (lf 9150449835259330035736) (lf 16443220153) (lf 16443220153)) (node (lf 121510062301325) (lf 950363986388828202) (lf 121510062301325) (lf 121510062301325)) (node (lf 130307497500845) (lf 936856486041649194) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 31337759285257) (lf 1080971123154092056) (lf 31337759285257) (lf 31337759285257)) (node (lf 33539064487979) (lf 1080980470345105492) (lf 33539064487979) (lf 33539064487979)) (node (lf 581655) (lf 936849886690082824) (lf 581655) (lf 581655)) (node (lf 7852679219) (lf 1044949475510779966) (lf 7852679219) (lf 7852679219))) (node (node (lf 10847144912193109418018) (lf 878307492667850806) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 35738356260921) (lf 7822320307239519846454) (lf 35738356260921) (lf 35738356260921)) (node (lf 106994141370981130044981282) (lf 6936723447322287325198) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 141303956283625))) (node (node (node (lf 11208302727) (lf 3293449) (lf 11208302727) (lf 11208302727)) (node (lf 61027123601455) (lf 1080980471888609364) (lf 61027123601455) (lf 61027123601455)) (node (lf 119311039013061) (lf 9298113889528636407886) (lf 119311039013061) (lf 119311039013061)) (node (lf 136905372803273) (lf 17181573280) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 3221323784) (lf 3211625) (lf 3221323784) (lf 3221323784)) (node (lf 31339772698647) (lf 9150539907251877609496) (lf 31339772698647) (lf 31339772698647)) (node (lf 60478441734158) (lf 116012436914236) (lf 60478441734158) (lf 60478441734158)) (node (lf 7449927759) (lf 1153024870511509552) (lf 7449927759) (lf 7449927759))) (node (node (lf 1270046982567772170) (lf 102266124656698) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1126004373065261234) (lf 900822184887795758) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 5973385289) (lf 1062963870396416008) (lf 5973385289) (lf 5973385289)) (node (lf 68727329300565) (lf 140753059315816) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 15637880999) (lf 878307492936286266) (lf 15637880999) (lf 15637880999)) (node (lf 106115557105825) (lf 9298276005921082507318) (lf 106115557105825) (lf 106115557105825)) (node (lf 1876069) (lf 1153024868229808142) (lf 1876069) (lf 1876069)) (lf 8389615675)))) (node (node (node (node (lf 1204357) (lf 141304224768237) (lf 1204357) (lf 1204357)) (node (lf 10994520702000933650442) (lf 900825483422752832) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 55531042054213) (lf 8855392020763685584954) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369543845) (lf 1153024868632461332) (lf 15369543845) (lf 15369543845))) (node (node (lf 13490135177) (lf 3162407) (lf 13490135177) (lf 13490135177)) (node (lf 16174817457) (lf 900803493190025240) (lf 16174817457) (lf 16174817457)) (node (lf 13893214411) (lf 1071972719187050508) (lf 13893214411) (lf 13893214411)) (node (lf 15772246187) (lf 140751448342564) (lf 15772246187) (lf 15772246187))) (node (node (lf 14295408787) (lf 3187075) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651826838) (lf 1080963977670688822) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 114912791199944) (lf 936826796945555464) (lf 114912791199944) (lf 114912791199944)) (node (lf 62129655578672) (lf 1153051258925187122) (lf 62129655578672) (lf 62129655578672))) (node (node (lf 12751913102) (lf 138550009159804) (lf 12751913102) (lf 12751913102)) (node (lf 12953559213) (lf 1080976068271767598) (lf 12953559213) (lf 12953559213)) (node (lf 1007691) (lf 1153014972490792972) (lf 1007691) (lf 1007691)) (lf 9298276040563618513108))) (node (node (node (lf 4630585349) (lf 7986864191) (lf 4630585349) (lf 4630585349)) (node (lf 103915460059301) (lf 1135012667535654947) (lf 103915460059301) (lf 103915460059301)) (node (lf 8412670172895966150788) (lf 9298077853035035983936) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911015) (lf 114360619106346) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155085) (lf 3227955) (lf 1155085) (lf 1155085)) (node (lf 12685090995) (lf 7379535382582227583000) (lf 12685090995) (lf 12685090995)) (node (lf 486439342458880012) (lf 950362886474530852) (lf 486439342458880012) (lf 486439342458880012)) (node (lf 132507057873069) (lf 1153049059096592422) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1253527) (lf 837753097467224088) (lf 1253527) (lf 1253527)) (node (lf 12953526425) (lf 1135012670757371968) (lf 12953526425) (lf 12953526425)) (node (lf 4280059004650550607892) (lf 936842190108573704) (lf 4280059004650550607892) (lf 4280059004650550607892)) (node (lf 132507057660081) (lf 1062963873886076988) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1315106069256880132) (lf 116561319460910) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 4362592303) (lf 7822257256844736544822) (lf 4362592303) (lf 4362592303)) (node (lf 14832804045) (lf 140751448145932) (lf 14832804045) (lf 14832804045)) (lf 2039929))) (node (node (node (lf 13221798021) (lf 3162371) (lf 13221798021) (lf 13221798021)) (node (lf 8707655931444491223180) (lf 954875282128011340) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729259986953) (lf 8855392028460266979400) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803303) (lf 1062952876890751036) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9961593105863866925062) (lf 3293509) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12684927125) (lf 8855337958876459368472) (lf 12684927125) (lf 12684927125)) (node (lf 130305886822541) (lf 1062965521945559082) (lf 130305886822541) (lf 130305886822541)) (node (lf 8855504637150434525356) (lf 140751448391722) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 396347555212083220) (lf 1116999920173121560) (lf 396347555212083220) (lf 396347555212083220)) (node (lf 67624059232299) (lf 1135039059036438640) (lf 67624059232299) (lf 67624059232299)) (node (lf 1777863) (lf 9002839845076273135624) (lf 1777863) (lf 1777863)) (node (lf 16443662515) (lf 1153051259730493502) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282290311) (lf 927848737836482614) (lf 12282290311) (lf 12282290311)) (node (lf 35738289143864) (lf 7822338321638029361206) (lf 35738289143864) (lf 35738289143864)) (node (lf 1876163) (lf 6936741461720796839950) (lf 1876163) (lf 1876163)) (lf 141303956185273))) (node (node (node (lf 13355835527) (lf 3293453) (lf 13355835527) (lf 13355835527)) (node (lf 61026049810471) (lf 1117024662070427760) (lf 61026049810471) (lf 61026049810471)) (node (lf 119310502109321) (lf 9298239993616737894484) (lf 119310502109321) (lf 119310502109321)) (node (lf 9150666052579048063176) (lf 140753461575790) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 3422724115) (lf 3342697) (lf 3422724115) (lf 3422724115)) (node (lf 4353710855362368028694) (lf 9298275989428408090648) (lf 4353710855362368028694) (lf 4353710855362368028694)) (node (lf 131405666967755) (lf 140751649865788) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192090831) (lf 936856486444302384) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12684894349) (lf 105564659540032) (lf 12684894349) (lf 12684894349)) (node (lf 68723839311931) (lf 1116994970222805038) (lf 68723839311931) (lf 68723839311931)) (node (lf 991321) (lf 1153049057083326472) (lf 991321) (lf 991321)) (node (lf 13724936103172250566740) (lf 140753461969006) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 15637815461) (lf 918836589504331834) (lf 15637815461) (lf 15637815461)) (node (lf 141300197630113) (lf 7822284280641524072506) (lf 141300197630113) (lf 141300197630113)) (node (lf 7047258149) (lf 1071971070053826574) (lf 7047258149) (lf 7047258149)) (lf 16980599027)))) (node (node (node (node (lf 1204359) (lf 141304224719085) (lf 1204359) (lf 1204359)) (node (lf 102815948431499) (lf 918839882200670272) (lf 102815948431499) (lf 102815948431499)) (node (lf 97926681115941660810297348) (lf 9298239979323086733370) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986815079) (lf 1153049057888632852) (lf 7986815079) (lf 7986815079))) (node (node (lf 1812045835) (lf 3326247) (lf 1812045835) (lf 1812045835)) (node (lf 11289920815357227327522) (lf 1080947480969199640) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 13893197963) (lf 116012436537358) (lf 13893197963) (lf 13893197963)) (node (lf 62129722712141) (lf 1153055656032239652) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 10268876933) (lf 107215269134371) (lf 10268876933) (lf 10268876933)) (node (lf 66524279136281) (lf 900822191598796858) (lf 66524279136281) (lf 66524279136281)) (node (lf 131955422757064) (lf 846764700003172360) (lf 131955422757064) (lf 131955422757064)) (node (lf 132507192107185) (lf 1153024871048380472) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12953329817) (lf 100060054863918) (lf 12953329817) (lf 12953329817)) (node (lf 139101174472877) (lf 1117005965339246638) (lf 139101174472877) (lf 139101174472877)) (node (lf 2056413) (lf 1153019370537369612) (lf 2056413) (lf 2056413)) (lf 8121147495))) (node (node (node (lf 2483200005) (lf 7919747134) (lf 2483200005) (lf 2483200005)) (node (lf 103915728511141) (lf 918844288233209928) (lf 103915728511141) (lf 103915728511141)) (node (lf 4899528711) (lf 9298086860234290741312) (lf 4899528711) (lf 4899528711)) (node (lf 1908841) (lf 140749300826160) (lf 1908841) (lf 1908841))) (node (node (lf 11610988683) (lf 3277113) (lf 11610988683) (lf 11610988683)) (node (lf 12685041829) (lf 8855274908481676066840) (lf 12685041829) (lf 12685041829)) (node (lf 114912724082829) (lf 950352991003951142) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104396091621) (lf 6936768498711723900970) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12282159251) (lf 864780748853870616) (lf 12282159251) (lf 12282159251)) (node (lf 16711622809) (lf 1135017068803883080) (lf 16711622809) (lf 16711622809)) (node (lf 9003002018649834406084) (lf 936845488643506184) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419117745) (lf 1153049060572987452) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 15369347237) (lf 136352529055790) (lf 15369347237) (lf 15369347237)) (node (lf 4228309039) (lf 7379562420672666271798) (lf 4228309039) (lf 4228309039)) (node (lf 1810637) (lf 1153055654421626892) (lf 1810637) (lf 1810637)) (lf 545000433883349080))) (node (node (node (lf 2617319431) (lf 3227907) (lf 2617319431) (lf 2617319431)) (node (lf 26941189349415) (lf 1117004870861127756) (lf 26941189349415) (lf 26941189349415)) (node (lf 396356904081195016) (lf 9298276015816687157320) (lf 396356904081195016) (lf 396356904081195016)) (node (lf 16712016103) (lf 114361961283646) (lf 16712016103) (lf 16712016103))) (node (node (lf 1006739465) (lf 3318163) (lf 1006739465) (lf 1006739465)) (node (lf 1098981675520901284) (lf 7822338305145354944536) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 8707800064226900869260) (lf 140751649718314) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1957999) (lf 936846590839504944) (lf 1957999) (lf 1957999))) (node (node (lf 101715631349897) (lf 11543273518) (lf 101715631349897) (lf 101715631349897)) (node (lf 105016045559979) (lf 900819985864507438) (lf 105016045559979) (lf 105016045559979)) (node (lf 2023635) (lf 1153024867827154952) (lf 2023635) (lf 2023635)) (node (lf 9224480056519836713138) (lf 140751448604740) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11879637157) (lf 1080963977066709046) (lf 11879637157) (lf 11879637157)) (node (lf 106115691421873) (lf 8855364996966898057270) (lf 106115691421873) (lf 106115691421873)) (node (lf 1892547) (lf 936845489046159374) (lf 1892547) (lf 1892547)) (lf 9445854497302812229816))) (node (node (node (lf 1122313) (lf 3178773) (lf 1122313) (lf 1122313)) (node (lf 61027123585063) (lf 94568200912920) (lf 61027123585063) (lf 61027123585063)) (node (lf 128107132035209) (lf 950360685572194312) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315742763) (lf 1153014974101405732) (lf 7315742763) (lf 7315742763))) (node (node (lf 12013723795) (lf 3309933) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091751) (lf 109962706092078) (lf 105015777091751) (lf 105015777091751)) (node (lf 131405666967695) (lf 129756533751916) (lf 131405666967695) (lf 131405666967695)) (node (lf 1080995317913796814) (lf 1071971072335527984) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 103364831641740) (lf 112161730093132) (lf 103364831641740) (lf 103364831641740)) (node (lf 173731159187514) (lf 927847081589604398) (lf 173731159187514) (lf 173731159187514)) (node (lf 8120901657) (lf 936826797213990924) (lf 8120901657) (lf 8120901657)) (node (lf 16980549875) (lf 1153055660595642472) (lf 16980549875) (lf 16980549875))) (node (node (lf 12416589961) (lf 1080966172666970147) (lf 12416589961) (lf 12416589961)) (node (lf 9445602264933595480224) (lf 7600959380553625829434) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7852564549) (lf 1153051256509267982) (lf 7852564549) (lf 7852564549)) (lf 16846250171))))) (node (node (node (node (node (lf 155655) (lf 68727329235005) (lf 155655) (lf 155655)) (node (lf 1044936280432230564) (lf 1116994973108994106) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1614019) (lf 7600977394952135344186) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 140748226986004) (lf 15638241477) (lf 15638241477))) (node (node (lf 9740205143286557491204) (lf 3293467) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 62126769446959) (lf 954857689203769368) (lf 62126769446959) (lf 62126769446959)) (node (lf 8560262142083443769480) (lf 1062965519663857672) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846266603) (lf 8707709969688055742500) (lf 16846266603) (lf 16846266603))) (node (node (lf 1243006692703223812) (lf 3342703) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 100617327796375) (lf 138550008840238) (lf 100617327796375) (lf 100617327796375)) (node (lf 1071971074416656526) (lf 140753327775852) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 62129856946281) (lf 1153052358302613552) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10805764239) (lf 131952938975299) (lf 10805764239) (lf 10805764239)) (node (lf 139101174472891) (lf 927851479636181038) (lf 139101174472891) (lf 139101174472891)) (node (lf 14564270233) (lf 114359947853836) (lf 14564270233) (lf 14564270233)) (lf 136905641205973))) (node (node (node (lf 1597579) (lf 9445872513900345131228) (lf 1597579) (lf 1597579)) (node (lf 1053936882281627786) (lf 1080969474624847936) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 117111478853765) (lf 8855337980866691924032) (lf 117111478853765) (lf 117111478853765)) (node (lf 6912794663) (lf 140748495519780) (lf 6912794663) (lf 6912794663))) (node (node (lf 9597722763) (lf 3178801) (lf 9597722763) (lf 9597722763)) (node (lf 16308953267) (lf 7379517368183718068248) (lf 16308953267) (lf 16308953267)) (node (lf 59928551710733) (lf 950352989795991572) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792429645) (lf 1153019372282200102) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 14295408773) (lf 107213927677976) (lf 14295408773) (lf 14295408773)) (node (lf 1405189058732695576) (lf 1135009372222488634) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1728707) (lf 7231862342004387381256) (lf 1728707) (lf 1728707)) (node (lf 141303419363505) (lf 1153049060304551992) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1351843) (lf 105564055535662) (lf 1351843) (lf 1351843)) (node (lf 16980091053) (lf 1117024657037197358) (lf 16980091053) (lf 16980091053)) (node (lf 1810525) (lf 1153024868095590412) (lf 1810525) (lf 1810525)) (lf 7986798647))) (node (node (node (lf 11074084997) (lf 141303956250817) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577741) (lf 954873085252239432) (lf 130304007577741) (lf 130304007577741)) (node (lf 13490512007) (lf 9298239982621621616704) (lf 13490512007) (lf 13490512007)) (node (lf 66527500738633) (lf 882806692772347960) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 918828891447050372) (lf 3277117) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16443138197) (lf 7600923333064909127704) (lf 16443138197) (lf 16443138197)) (node (lf 130306155323589) (lf 950357389318963242) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057627309) (lf 8707709972986590625834) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 13745439023113) (lf 1080947480969109528) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638710399019) (lf 954876382243618894) (lf 34638710399019) (lf 34638710399019)) (node (lf 974937) (lf 6936804508817045258248) (lf 974937) (lf 974937)) (node (lf 9445818464106941382832) (lf 1153055657642852412) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1368103) (lf 837769590745808950) (lf 1368103) (lf 1368103)) (node (lf 12819325111) (lf 9150449851752004452406) (lf 12819325111) (lf 12819325111)) (node (lf 942183) (lf 6125057700878335901710) (lf 942183) (lf 942183)) (lf 141303956300021))) (node (node (node (lf 4765048839) (lf 3326211) (lf 4765048839) (lf 4765048839)) (node (lf 26941189316623) (lf 1117005970372755534) (lf 26941189316623) (lf 26941189316623)) (node (lf 110514274869385) (lf 9298239989218691383372) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835899593) (lf 129756332032108) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 26389218689032) (lf 3309923) (lf 26389218689032) (lf 26389218689032)) (node (lf 34638441930803) (lf 9150512885654113337368) (lf 34638441930803) (lf 34638441930803)) (node (lf 61028197523471) (lf 116012436881464) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856700463) (lf 7010609521500759752752) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7969822190145161576584) (lf 107214598930486) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 138001528610987) (lf 1116992771199516718) (lf 138001528610987) (lf 138001528610987)) (node (lf 1108004269683425430) (lf 8781532959386884407304) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 68727597867109) (lf 1153055658179723332) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 11879637129) (lf 864793387331960867) (lf 11879637129) (lf 11879637129)) (node (lf 141300197744801) (lf 9298113876334496874550) (lf 141300197744801) (lf 141300197744801)) (node (lf 1990851) (lf 1153022669206519822) (lf 1990851) (lf 1990851)) (lf 1024123)))) (node (node (node (node (lf 77978150488493595035746308) (lf 563017030879117372) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1044936280432214152) (lf 1135014320964337722) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 46734412161093) (lf 8855364999165921312826) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 1153018271562596372) (lf 15906676901) (lf 15906676901))) (node (node (lf 10268778629) (lf 3260709) (lf 10268778629) (lf 10268778629)) (node (lf 12953460909) (lf 819738698689396760) (lf 12953460909) (lf 12953460909)) (node (lf 7181279307) (lf 116012436520972) (lf 7181279307) (lf 7181279307)) (node (lf 16040943819) (lf 1153029267752779812) (lf 16040943819) (lf 16040943819))) (node (node (lf 10268876947) (lf 3309941) (lf 10268876947) (lf 10268876947)) (node (lf 9076653869361651925158) (lf 918834391085056054) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 132505178595533) (lf 936825697433911304) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129789829224) (lf 1153025970157371442) (lf 62129789829224) (lf 62129789829224))) (node (node (lf 10738647182) (lf 136350985551939) (lf 10738647182) (lf 10738647182)) (node (lf 12685107373) (lf 1135017065582231598) (lf 12685107373) (lf 12685107373)) (node (lf 1007709) (lf 936839991353720844) (lf 1007709) (lf 1007709)) (lf 16980549861))) (node (node (node (lf 872488965) (lf 9335178535360133824700) (lf 872488965) (lf 872488965)) (node (lf 103915728511147) (lf 1116998271643877440) (lf 103915728511147) (lf 103915728511147)) (node (lf 7822338331541218279556) (lf 7822338327135587500096) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257831) (lf 801734202898137130) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624270987) (lf 3326257) (lf 13624270987) (lf 13624270987)) (node (lf 102816619585683) (lf 9150404799263056248856) (lf 102816619585683) (lf 102816619585683)) (node (lf 486439342458880068) (lf 14161674400) (lf 486439342458880068) (lf 486439342458880068)) (node (lf 13429788191944845590604) (lf 1153029267886997542) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 3691192343) (lf 819744752580083736) (lf 3691192343) (lf 3691192343)) (node (lf 16711622839) (lf 954868685662224448) (lf 16711622839) (lf 16711622839)) (node (lf 64327135043605) (lf 936839991085285384) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057856689) (lf 1153025970828460092) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1351717) (lf 112161125400622) (lf 1351717) (lf 1351717)) (node (lf 4362592315) (lf 7379535399074901999670) (lf 4362592315) (lf 4362592315)) (node (lf 6241820749) (lf 8781532961585907662860) (lf 6241820749) (lf 6241820749)) (lf 16577880247))) (node (node (node (lf 13221601413) (lf 141304157569216) (lf 13221601413) (lf 13221601413)) (node (lf 130304812884109) (lf 1135017068199903304) (lf 130304812884109) (lf 130304812884109)) (node (lf 8486430125394151096454) (lf 8855365006862502707272) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196222757368004680) (lf 882808891795603516) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 3154239495) (lf 3195205) (lf 3154239495) (lf 3154239495)) (node (lf 12416491669) (lf 9298023787849274884120) (lf 12416491669) (lf 12416491669)) (node (lf 130306155323533) (lf 950367284923760682) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127393965) (lf 1153029268155433002) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 48932092846101) (lf 1116976278524944408) (lf 48932092846101) (lf 48932092846101)) (node (lf 33539064487963) (lf 1117009267364134996) (lf 33539064487963) (lf 33539064487963)) (node (lf 974871) (lf 8560117987306438590472) (lf 974871) (lf 974871)) (node (lf 4501537042520552914994) (lf 1062963874020294718) (lf 4501537042520552914994) (lf 4501537042520552914994))) (node (node (lf 10847144907794593103878) (lf 900827140072210486) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 35738356260913) (lf 8855337975369133785142) (lf 35738356260913) (lf 35738356260913)) (node (lf 1892581) (lf 936839991487938574) (lf 1892581) (lf 1892581)) (lf 141303956283609))) (node (node (node (lf 13355786375) (lf 3178765) (lf 13355786375) (lf 13355786375)) (node (lf 61026184060943) (lf 1117009268907638868) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107132035269) (lf 9150666037728258162766) (lf 128107132035269) (lf 128107132035269)) (node (lf 16712081641) (lf 140753058922600) (lf 16712081641) (lf 16712081641))) (node (node (lf 1204243) (lf 3228009) (lf 1204243) (lf 1204243)) (node (lf 65424767508519) (lf 9298113859841822457880) (lf 65424767508519) (lf 65424767508519)) (node (lf 60478441701390) (lf 1062965523153518652) (lf 60478441701390) (lf 60478441701390)) (node (lf 7449927727) (lf 936853187909369904) (lf 7449927727) (lf 7449927727))) (node (node (lf 10805747853) (lf 107214867365946) (lf 10805747853) (lf 10805747853)) (node (lf 1126004373065261226) (lf 918836583665713198) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 8120901717) (lf 1071971069651173384) (lf 8120901717) (lf 8120901717)) (node (lf 13724936103172250681444) (lf 1071986467645800556) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 15637733513) (lf 900822190994817082) (lf 15637733513) (lf 15637733513)) (node (lf 141300197728433) (lf 7379562422871689527354) (lf 141300197728433) (lf 141300197728433)) (node (lf 7315726437) (lf 936853185627668494) (lf 7315726437) (lf 7315726437)) (lf 1007731)))) (node (node (node (node (lf 1335429) (lf 141304224768189) (lf 1335429) (lf 1335429)) (node (lf 10994736881380318601250) (lf 900827140743299136) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 46734143692805) (lf 9150539925943575281722) (lf 46734143692805) (lf 46734143692805)) (node (lf 9003074085041038983332) (lf 1153025968144105492) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 900803497552822404) (lf 3211559) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 131954281685164) (lf 918817891967942680) (lf 131954281685164) (lf 131954281685164)) (node (lf 15772262603) (lf 140751649472524) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 1153049058962374692) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10268876933) (lf 3219847) (lf 10268876933) (lf 10268876933)) (node (lf 1515577) (lf 1116992774689718326) (lf 1515577) (lf 1515577)) (node (lf 1080978823360118984) (lf 1152999579059339272) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507192107241) (lf 1153052358436831282) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1319065) (lf 138550008840259) (lf 1319065) (lf 1319065)) (node (lf 1581245) (lf 1117004865827602478) (lf 1581245) (lf 1581245)) (node (lf 549489737577611290) (lf 936845488911941644) (lf 549489737577611290) (lf 549489737577611290)) (lf 2023543))) (node (node (node (lf 1409392645) (lf 8188248174) (lf 1409392645) (lf 1409392645)) (node (lf 95119232770189) (lf 1135012670153392192) (lf 95119232770189) (lf 95119232770189)) (node (lf 1630279) (lf 7822347334334842257472) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 140748898172970) (lf 16577781927) (lf 16577781927))) (node (node (lf 5167489035) (lf 3277107) (lf 5167489035) (lf 5167489035)) (node (lf 12416606373) (lf 7527109335172172431384) (lf 12416606373) (lf 12416606373)) (node (lf 486439342458830860) (lf 116012436717604) (lf 486439342458830860) (lf 486439342458830860)) (node (lf 139104127639757) (lf 8781713119864653971494) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10268893319) (lf 837759151089598488) (lf 10268893319) (lf 10268893319)) (node (lf 16711688377) (lf 927851485944463432) (lf 16711688377) (lf 16711688377)) (node (lf 134704738771141) (lf 1153014972222357512) (lf 134704738771141) (lf 134704738771141)) (node (lf 141303419314385) (lf 1071971073140834364) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1315106069256880132) (lf 131952334995502) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 34638576148527) (lf 8855274924974350483510) (lf 34638576148527) (lf 34638576148527)) (node (lf 16980353237) (lf 1153049057351761932) (lf 16980353237) (lf 16980353237)) (lf 66528440393833))) (node (node (node (lf 7231862348606289805445) (lf 3187075) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8707709976289488486540) (lf 954875284275494988) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57730333745221) (lf 9298113886230101524552) (lf 57730333745221) (lf 57730333745221)) (node (lf 132506789404873) (lf 1071960076145508412) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13892706443) (lf 3342661) (lf 13892706443) (lf 13892706443)) (node (lf 16443220133) (lf 9150485864056349065240) (lf 16443220133) (lf 16443220133)) (node (lf 130306960629901) (lf 1071972721200316458) (lf 130306960629901) (lf 130306960629901)) (node (lf 9298240007368015970476) (lf 1153049059365027882) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 396347555212083208) (lf 1134996726496591896) (lf 396347555212083208) (lf 396347555212083208)) (node (lf 34638576115755) (lf 1135043457082949752) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023641) (lf 1153022668803866632) (lf 2023641) (lf 2023641)) (node (lf 16846348531) (lf 1153052359242137662) (lf 16846348531) (lf 16846348531))) (node (node (lf 15503646887) (lf 954863187500105782) (lf 15503646887) (lf 15503646887)) (node (lf 35738289143856) (lf 8855355989767643299894) (lf 35738289143856) (lf 35738289143856)) (node (lf 1876131) (lf 936842190511226894) (lf 1876131) (lf 1876131)) (lf 141303956054201))) (node (node (node (lf 11208417415) (lf 3326221) (lf 11208417415) (lf 11208417415)) (node (lf 61027123585067) (lf 1135039058432458864) (lf 61027123585067) (lf 61027123585067)) (node (lf 128106595131529) (lf 9298276022413756923988) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925227) (lf 140753864228980) (lf 1925227) (lf 1925227))) (node (node (lf 1812127763) (lf 3178861) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091763) (lf 100067101294638) (lf 105015777091763) (lf 105015777091763)) (node (lf 114912858300559) (lf 116012436930622) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192058063) (lf 1153029268558086192) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14832377997) (lf 107215270019136) (lf 14832377997) (lf 14832377997)) (node (lf 173727132655674) (lf 1135009369000722478) (lf 173727132655674) (lf 173727132655674)) (node (lf 729113) (lf 1153051256106614792) (lf 729113) (lf 729113)) (node (lf 139104933028083) (lf 140753864622196) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12416491657) (lf 918841538850160698) (lf 12416491657) (lf 12416491657)) (node (lf 7121298999747529801888) (lf 8855301948771138011194) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7852630117) (lf 140751448162318) (lf 7852630117) (lf 7852630117)) (lf 16980599019)))) (node (node (node (node (lf 1335431) (lf 141304224719037) (lf 1335431) (lf 1335431)) (node (lf 129205167038635) (lf 918841539252813888) (lf 129205167038635) (lf 129205167038635)) (node (lf 97926681115943859833552900) (lf 9298276008120105762874) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274567) (lf 1153051256911921172) (lf 7047274567) (lf 7047274567))) (node (node (lf 2885787659) (lf 3162411) (lf 2885787659) (lf 2885787659)) (node (lf 11289920813158002606098) (lf 1116976278525034520) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8634004080183119200394) (lf 1044951121556996110) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68726792478797) (lf 6936741474914936373286) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 117108257235077) (lf 113262784528419) (lf 117108257235077) (lf 117108257235077)) (node (lf 66524816023577) (lf 927843789363068986) (lf 66524816023577) (lf 66524816023577)) (node (lf 1728595) (lf 882793497022201864) (lf 1728595) (lf 1728595)) (node (lf 141303419363561) (lf 8560145035292481929272) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 303139) (lf 107214597963822) (lf 303139) (lf 303139)) (node (lf 16980123837) (lf 1135020364117164078) (lf 16980123837) (lf 16980123837)) (node (lf 1728715) (lf 936849886958518284) (lf 1728715) (lf 1728715)) (lf 8121147447))) (node (node (node (lf 4630683653) (lf 67078129041470) (lf 4630683653) (lf 4630683653)) (node (lf 97318390243469) (lf 927851487487967304) (lf 97318390243469) (lf 97318390243469)) (node (lf 6912794631) (lf 8855392024062220468288) (lf 6912794631) (lf 6912794631)) (node (lf 66528037642343) (lf 846774597218435122) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13758472331) (lf 3326265) (lf 13758472331) (lf 13758472331)) (node (lf 12685041813) (lf 9150422813661565763608) (lf 12685041813) (lf 12685041813)) (node (lf 130305886871749) (lf 950362886608748582) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057823949) (lf 936845490925207594) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1237127) (lf 878307490654584856) (lf 1237127) (lf 1237127)) (node (lf 16711688377) (lf 927853684967718988) (lf 16711688377) (lf 16711688377)) (node (lf 8117540287063797563540) (lf 1153018270757289992) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9445818464107210014928) (lf 8781713131959281877052) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1351813) (lf 138549404860462) (lf 1351813) (lf 1351813)) (node (lf 11732417495893935570990) (lf 7527136373262611120182) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 2072797) (lf 846764700405825550) (lf 2072797) (lf 2072797)) (lf 545000433883349048))) (node (node (node (lf 4764803079) (lf 3252619) (lf 4764803079) (lf 4764803079)) (node (lf 34637904994347) (lf 1135019267223158860) (lf 34637904994347) (lf 34637904994347)) (node (lf 468422744657674248) (lf 8855392030659290234956) (lf 468422744657674248) (lf 468422744657674248)) (node (lf 15638257865) (lf 140750240350270) (lf 15638257865) (lf 15638257865))) (node (node (lf 3288457229) (lf 3162467) (lf 3288457229) (lf 3288457229)) (node (lf 1098981675520901268) (lf 8855355973274968883224) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 8707854109071898132620) (lf 116012436815920) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584211051) (lf 1153019372953288752) (lf 7584211051) (lf 7584211051))) (node (node (lf 6789122479188201341064) (lf 13087637550) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103916399648939) (lf 918834384642424878) (lf 103916399648939) (lf 103916399648939)) (node (lf 1728663) (lf 936853185225015304) (lf 1728663) (lf 1728663)) (node (lf 2007157) (lf 9003056050843736145988) (lf 2007157) (lf 2007157))) (node (node (lf 12416508069) (lf 1080963973643788342) (lf 12416508069) (lf 12416508069)) (node (lf 106115691389105) (lf 9150512902146787754038) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892515) (lf 8707655914397899292686) (lf 1892515) (lf 1892515)) (lf 9187586568371679461560))) (node (node (node (lf 1677795335) (lf 3195157) (lf 1677795335) (lf 1677795335)) (node (lf 61026049777679) (lf 819749700382408728) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560262142083443769540) (lf 950363984107126792) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8255299691) (lf 1153018272636338212) (lf 8255299691) (lf 8255299691))) (node (node (lf 945853788350218387) (lf 3342701) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 135802505339063) (lf 112161729380398) (lf 135802505339063) (lf 135802505339063)) (node (lf 131405532717199) (lf 130856045379694) (lf 131405532717199) (lf 131405532717199)) (node (lf 131957436268750) (lf 140751448440880) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 120957017686156) (lf 113262785298510) (lf 120957017686156) (lf 120957017686156)) (node (lf 173731159212093) (lf 954868679756480558) (lf 173731159212093) (lf 173731159212093)) (node (lf 14564368585) (lf 1152999579327774732) (lf 14564368585) (lf 14564368585)) (node (lf 16443662549) (lf 1153052362329145452) (lf 16443662549) (lf 16443662549))) (node (node (lf 15637881009) (lf 1080966176089964602) (lf 15637881009) (lf 15637881009)) (node (lf 9445602263833815416992) (lf 7822320309438543102010) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7852564517) (lf 1153052356020912142) (lf 7852564517) (lf 7852564517)) (lf 1135045111048913082))))))
set_option maxRecDepth 524288 in
private def p42006 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22d442d885f112e228c0e68b3f0435172e22b8d7110fe34bc0d08feb1a3208f40f88d4d034e25ec0fa82c51ad6350c07a82e92002026405680a91a2a343c03080370912225c42d88591166003c2e5829ea00334646a180f50c42068464182270446178c34883431ade0a6c459885b112e0734244827f00b23454015818d01fd25ee6b681a70026013402a82271a1e358c26e8691095a25ec6b74fff85ae35627fec7331ae53fe648a88b89fdf0a5457d487f9ae608f443f46a9858a350a22bcd2f0d52115c0fa8d6a91073fdc4374457847a3fbc6a181f11a9a0bac6af82bd1ab2115c4028d6d1ae621fe1f2887e88af07c46a687bb0be23fac68c86211106193c228890b0eea243443088d30c960bbc176875f1ff23fec22b8d629ff7101c02a86150861115e640845708a615427fccfeb1a3212847fc8d63080600fc20f4ff983e235341758d5f1fd6320c20380550c2a10cc2da85410b021c146b983e510a1242e296852f1ac623c620380550c2a10ca441c23d03e235343dd85f11fde350c7f58d1911da216c46188f912161dd43b7852d0a5e17246b1840700aa185421a84a1057a220c3578d6c919b0d8c38048839ab20dfc1e58d7310ff1ccc14b46a99a5e3fbc6a18feb1a3208f40f88d4d03ea35ac2f887bb0c4221fc296852f1ac6101c02a8615086a10cc2508451057a193c6ac88ed11e2216c43088f9117a35cc7fc87050e661c9c6b68d6f100a19e4354487f9a5e07d46b5862103e235343dd85f10ebe3fac68c8c831106358c20380550c2a21fc325864f0e0a114421984310b6a15042c088cd064622ec42d890b0eea20046b98d2107ea214a466c705079621446b9487f834223ac476885710b6225443f848900022332441c1f51ad618840f88d4d0f7617c40d08feb1a3200fc44187050c9623ac476885710b6225443f8489119b001c08448839fd6346401f81f51ad6188411e81f11a9a1eec2f881a11106215c44a81cd1ff222ec42d890b119a1dd27fccd4d06460f2c14b48cd847a3fbc6a18801119a35b44028fbb857a3562466c60f0da61a143458fba9107100c2f888cd11d6242420f864b0eea128435288010dae35b2432c86511053fde48a889e9fdf08f40f88d4d05d206843a68feb1a3203d414f88b110ae23ac45c81f51ad617c43dd86210646192c1e58705052d3fae11e81f11a9a3fbc6b6860f03ba07d416a82c305b234bc6b58d591a8635c40d0862105d217c43a68feb100235cc39986d30d0a1a2c6b78d3504ea0d340e6829d1fe3225c48b88b29fd71d340d281f11fd635327f7c1f11a9a0b5416182d91ab2350c6b88805034a1d342fb8feb83ba07d46978d6b05d21eec3b7890910ae2254458848909c7001c14f44dd89c6166c26e423d9fd6358c30a82411ada08f46ac823f1a1e08b469a81c3013e19f47f78d191fe2350c1628d710bee35c44028d19006e027c33e8c831fee1abc05d88fd10eb237443a4ff7880e128421884351feb15fc7f9c5b90a813fc601b8407013e068c1a680f50436227c42b886f10fa02ec08484a10a5a10d27f7c67d03460b3c16182d91a9a350c6b8834d0bee20143a6821b113e228c42b885f1182242445a83790ede0c6c14e4feb847e343c1168d35013e09046b6867d034608f46ac85f9095a00ec7f78d43069a086c7f5889e9fdf00ec20182c3058a34646b8852f0176107c7f6c87111a3244c4684feb90ae3f7a7f4c18b02f93f7604f80ba967f09d46b78b3f0e4e35ca59fc2711abe027c687823f12fb0a5c1f18d2092f72bfc4be827504fe34d468a897b015a088a4bdc6911ade1a2c6b6867715fe2cfc6978fdd04fa34f46af83631a8625ec1e38b0e92f725ec1748d4d03e207fc6948d6b0bf61c1c35681b31fcf23ec5a1c91311192cfe348869515fe2cfc6b7868b1ada17644be807303b60f1c6af826d1a7a07a46b5870716860a541da8b2a967f35bc28386f1167d3f962fd8fe3807a06e27f0c695016208a27efc86f0175238e42f88e30b993f76697897d05062bfc7de826704d23f6e68a8d6f015a3f6634882268db7186c325424f849e1b5e36b85d10db53f5e0d1806104e6073a7eac40f1ac53f4e7928f39079a3d427e5cfcb1ef93f467bd87bb1e553f3e02e8621039d3f362018041083e35c42978d189f973e043838f829f930e840e1812105c53f1e05885a49f8b1d5430287949f87154c05785a49f8302b4345822a9f7f0d3457c4fbd9a5e34f412e8d349f7734d413a8d6e9f730a2c1428a9c88e70a24598446588e611942b34fb78d221bf27dac363056617841154fb38bc208927d8c693044d3ebe34786f89f5b0dc47d5c7fd0ff617aa244c62103a1120e244855509053ea6203853b0c2210d2347c68f0d1a16927d1c49b0b4a1a34285465390a23e8c42746518ca617043284fa7891a12c27d2c49d0a153e8e2b385a50f561ea43fb85ea9f43069c0d4820a9f3f153c41c4f9d8886125428685049f37110c2844f998ff220ba7cbc49509b11c06348822a8dff1c042ec86fe82d30cc42c4816682bf05a42ac815e9f2b19f43554f938c361a0437946c98276065235bc6b70d9217aa7c8c6b90d9617aa7c7c57d063a1f027c6c33902c93e2e2d584b09f1335bc6b687091a793e1e05585a49f0b068c13b8347042d349e0cf81b49a1b349c01c80331a19349e6c5802f1a4d) (q (ReplayFast.packedGroup 6 0xf1457b4065847a34f46a683d3014a34bc312862700123ef469a81a31902227c450885710b622e444b83230642072c2be80650aa102960d3823d041a182469786231ade18642e385c50b8235340048fbd1a6a068c69e8c8305d2412c6a18d19057a0b146ac8d7107a621641aa835320b600a415685eb0d0a1a3c6b685a7100a029410c889f20bb215c460837e814b002469a8c81014a165a82dc009047a3ef46a6820d0c1217042e285c71a5e188c6b781a7209634641748d43057a35641628d7110b20d0c17282b30bc2413a42cc23d1a7a0f4c0048d350346216410b8d0f113e215c46088eb12120de48238685207e1b6c3b944e3801208f47de8d2f1a6a068c2e285c70c4208646b588a1114607e442d885f1a9a225c45a82e909c6072a82ac0091a6a068c7f58219069a19f46ac824b1ad9414645188991fad2cfe0dd8b3e9f7f178437d4b3f8132009c004823d1f7a34bc69a81a31a7a069c0e08b3f0686085444f88a310ae217c46088b51f7e171c30c86230c4235bc6b581f91a9a40c46a182bd058a0aac6ac8d710bd60f4c3428379208f20146b64fbf8132002469a81a3047a3ef459f8343042a228442d88971a5e07347eb8d15014e3efc6ac82c9057a411a825c2c3059e411e6a182e91a993efe68780091a6a068c11e8d3d10b20f3c1c34b3f847a00247de835d1a9a34bc69a81a3167e34540308fbf1ab20b5416b82bd1a3235c46a180f50e9a0ba47edc29f1fe2072a7dfc35d1a9a002469a8af90d52357c11e8d3d07a62bec7d9d0511a41215642a800e967f002469a8af90d520e1e4308d5e86bb002469a82c9056e35647df8d42801300246a6823d1a7a0e1c1e88d5f07a635641ae81bb034e416c1114387847a34f482d83871abe2cfc69781e3037608f469e81a720aa088c113868b0d2235bc3a18b3116060f04137904b1a292cfe1c38d5f037600246a681a7167e0ba46a1836304460e1c6af80091a9a2cfc1748d4306c60b940dd81a700463ecc1594b3f847a34f482d83871abe06ec11e8d3d034e088c11386911ade09a457d83c115ed0e1e0dd80091a9a08f469e81a7070e215c44a8b3f1a5e068413282eb039a072c31180611fb52cfe823905d037608f469e81a720aa2cfc581505583c635ac0dd823d1a7a069c38684571ad9412e03982270bb2076a823c23d1a7a416c1c38857112a411c0048d4d047a34f434586911ade1d0c13681e31a5e0684175862303990e1e0dd823d1a7a069c453905d070e1c141468b3f84da2cfa1c3d05d118207040dd8009047a34f40d38387166225dc82a8d6d1f121c343488d6b045218a42f582ab03c60ea46a68d2f05d6412c5855055838206ec0d3868b04521b4c1a18801071a415282ec23d1a7a416e05480ad20b10e1e46088a7047a34f41c390470d2235bc7c4826d0519411e0dd9046a0b3345482bc0df1a1d0e1e0e081bb034e1a2c11486d310020d0c1c3905586f23562829c74907ce3482828c3e71ae5413e6b9904d8c521c7c37d504b8f5e0c3a818c1a105d20a72004d0310d220022818c1df1a5e06840fc8d6b047a34f46b7870b03760b2416882b71ab235c46a185f10e9a00243458d6d0e8620144c3902c801300240dd8343034e0892004d031001208d245bc913118921860c58d20846b077c69781a105a20b3c6b88d190e9a03d4150400983be34bc11e8d3d034e002413382691a2a35bc05686910376089a004c00905a235c2004c1df1a5e22cc42d8897034207e46b58621039e018468a80ad001222dc43088e51162215c46081a70be21d342e68677044e08d411c8d591ada4126402837ca08f069c11350458c361c2c32546db90021b4c6b987050e321cac6b78d6b0f761b6a821c6930b4941060ba8d20a07f14b42978d63207b101c81dc4d5086940e620185fd0a5e107a81bc2d71ae1134626884bf0b4940d642b88b1053d40ce48a88b0a0630adc6a143e187c20f22817c5a309bd21963b9810910ca243a812c4a1204940b633c861b0d56173447b891511bd40ae1e48d5e905320a42ce8830a053343c6ac823d1a7a21641a38d5f01be409e690818b1a294096296852f204710d46b15021880e10d2469c8d3203f2414486501d922e22a280dcd6f1a2a02b4380501987a60dda47fc86911fd405e48a8894a02b3fdc10d50138e3235ca44cc85f113123a62e6886911d1404633e8216a01f1c1437d500d8da2402e34386890b4940264258d72a00f1a1437d50059a6a34f47de825f0602357a801c28d2003225448a88a69fff050c18a4feb9fd6085c687867d049a35b27f5c09f04293ec63428d6c92f7225c43fc917114108f60ee823c8d530d1c1ab8fbb1a85172e458885711820dda22bc68b044d08f622b8d71047a3ffa244c0f5053509ee138827b1a6908f62e58d5f08ae35c411e83450d5108f611e85cb12f634d422b8d711f6234bc0f88d4d0b96357c17584571ae206847f58d19015a34540fa82c500c235ac6a1848901ea21fa7d8c1a706e6088c7d882c506d909ee13e827b1fb52cfe11386911add25ee0f88d4d0b96357c69782eb08ae35c40d08feb1a3209c41a381f5058a35ac6a1862101ea073443fcff10535216604f8377042a3fdc46045cb88ae35c443f82d71ab235b42e58d350cfa34bc0d08feb1a3207c46a681f5058a35ac6a1862101ea0ba41a6829b1166) (ReplayFast.packedGroup 6 0x3f7469a4c819ade35b440288b0916b100c297841c9167228c3f1c913111a06e21f0cd3d07c222d41a182f9035a002469487e303b607b431a8d6b1ade17d438588b31a6a0d7c1b18d591abe09b47d848b3801234a40cf82630d02217e10b88a3122622340d947e38686002469480731a2a0ad46ac88b31112223448a8913113e231442f8d3504c2028c3f148b587c20be469e81ad001234a40cf88cd19023ecc1158d351f76176c3a5875503b635c402c807303da17fc68a8d6b014606cc4448915113e21e446f8219116a19f46b78d6d20261bf427280d49f7706b417c88cd05660ad400e8d5903b607b419986351ad635bc3858fb120553ece0d685d90bc2076c00e82b2916b1a0430d88b49f0b1a047c24fb191660f3c7d4c88b203a0a32640c2f9167f06b459f48cd835a233459fc01b0046076c2ed82b2919b06b446681db003a01cc1598d150bc2098436d48cd8bb218d41158d6f04c634d21f0cd3d035a34bc1f082671f7a09a41328d151ade357c05688cc87c30f8448a88891165244615a8d58921700f401c8d1902f2343a459c0091a52189415d8d709157182c0048d29005a010401e80391ac6346468784070a7640ea312c19f0bfe06ca1f0cd2f1a7a06b40048d29033e189415c82b5057634646ac8d71115622cc69a8869068e357c1f08d7291df358c027903e91670024694819f1ab200f40d8888d122623ec2ff88ef0d221a2c82388b291df34f44778d0f01be3454056822a91df02a411548b39ada35bc7c488b18cf21aaa455c0091a52067c69e8d19007a06c44468913118a34bc1a1886910be34d2312c89f112a06b40048d29033e0b9431282f7039618642e085c50c46357c000800500c235bc68a81b50432222c69a89170d2202b4454822b06be35641e7900f051921a644f8895042e08542e28005039d217e1a183631abe0f3c1bb4857911a244c46283768fc7067c10a46db845634d2354c7050da118960048d29033e0b9417c81cd1a5d138e004824b1a510f0644480091a520d7601c824b833e06c211ec0390427067c2fa81b880cb014c7d4400983760f042e2806503be35340048d35047a34f4271821304be092c6af82e5200a350c4598d5907a60d722e4c8691221138e03280091a6a0f043408d6f0c6a19f46b68677201e404c58143c180ca078c6b581df1a9a08f469e885f0c3635bc1e08d5907a6172431282c51abe1b6c18083430496138a1e0c85f0b8e170403281e31ad6077c6a680091a6a068c15e82d505ae350c68c8d7101ea1eec354824b05ca0f0414f88b110ae23ac48488ab0ca11aa603281df1a9a078c6b582d71ae21eec15e8d4310be186c30e86a910791f6e3ed85570fc51aa603281df1a9a002469a81a3047a34f41e886a905ce085c1918ff9113d217e42f8d59057a350c477824b05ca22ce0048d3503460b5416b8d191ae203d43a69035116523be42f8d59057a350c03281e31ad6002469a81a305aa0b5c68c8d710e9a17c44598857113e237c45ac219001a1732459c06503be35340f18d6b0f7617c447589090c9e22ae3b884511215217e03281e31ad6077c6a6823d1a7a0f4c2e482c51ae217c43dd86251abe0c0412584e306861b6c6b7870b051a192c455885b922623ba36dc0650602092c0ef8d4d03c635ac6b887bb034e18d457d8b0503b6007415985e10eb2403c3ed88471605092e03280091a6a08f469e81a7049518960048d35047a34f412f86a909c5172611e8d3d00ca077c6a683d306e6002469a8d43069a138c12f835d1abd138e0e0823d1a7a01940ef8d4d07a6078c6b580091a6a068c10b889f10ae229c460828d06f21c14385870d100235bc6b686850da50d760e0806503c6002469a823d1a7a069c13182611ade345431a807303b60d7458d83c11646404c82943c180ca002469a823d1a7a098c6b7863503c635ac3868fb1201d0d761e089771f59092e13182611ade08d668a863503f301cc0ed406580ca0adc6a181bb03f2228c42f88b500ca002411e8fbd06ba0d0c11a41f99a5e01940fc8d6b0c42002411e8fbd1a6a138c125834306b9092e0d18217042a1724002800b039e3fc41504065801208f47de8d2f1a6a068c6a680650496350c17481cd112e216c45088b30c4a35641a690310b92085a312c0091a6a068c16a8d1901ea0a7c3a6903689c7002469a81a31fd641541a6809f1ab20924687424b80ca3534004823d1f7a34bc69a81a309c6357c17581cd112e216c45086251fd60d1c6ac82490496343c6b6809f0cfa0862312c0091a6a068c697823d1f7a01946a684e31abe0bac0e6889710b6228444a885711d6230469e83d1041a182415e82c50d5235646b8821720220de42e186770db635b2271c23d1a9a34f42718065001208f47de8d2f1a6a0af46ac82c51ae218946b6867d100a417442c4625847a083431286290d0a1c5c37d46258376019411e820d0c12353459f80091f7a34bc69a81a31a7a320c6b786810c4a0af442c8857114e0a347d98f89037e0b0c1628d191ae240a481f80c7165e16f426a854490b3068c44a889f039e001410c4625847a34f4271c3d31f7502961e9828c80cb06ec0df85c7047a00247de8d2f1a6a068c05280651ab20af416a8d431a32138c07a80051fb50196052823d0b8a35340048fbd1a6a068c69e83d300ca085c3548d5f15f6))) (q (ReplayFast.packedGroup 6 0x8c4687822f1ab200346a680091a52067c1198d6d0bf600e40dc8889122a22544458917117606b411587010ba217642f186771ade11944008d731042357c1e6800d1a9a0c8c3da8d2107ea0a44425482185ca0024694819f060234bc31181cd04fe409a232c0091a52067c2fd8039001a35346ac81b9111e2414486888d1226231447d8c8306fe1abc35588b1079a35cc25084ad0e0a35ac6af8d6306060c14232842d0cea14b43da87cd0eea35c236dc0091a52067c1198d6d0bf608c46878039045e35640dc8889122a22541f0888f120a2434446891311f606b407d82c71ae2201441089111abe3f346978fe105ca0a9c36d822b0e02178c6b7802b0c4601640e846db801234a40cf82331ada17ec1188d0f007206e4446891311f6222448a8895035a009c11086db0c32171431085eb0d5e35ac25686071ac53f8607d81ad19060acc7da874b0eb602c43b785a50f6a35cc2df8c8107ca214a7e6c1ad06020acc7da85db0036076a488c805001234a40cf85fb007200346a681b9111a244c46283cd06fd23560cf827d039920860048d290bf6004c0298d63095a1abc33b822a87c30024694819f0bf600e40068d4d0372223448988c506860d8c6af83cd06ed0f7e056822686c3225444f81d2801b24440048d2907be343c01c83611ada0aec6b885ff001a0d0c0cf880520390f7e1b08d6d001234a415d8d710bfe00341a183e1033e0f7c1218d59100a4074004902b1a510f7e0048d2920560d846b680091a520aec6b885ff001a0d0c0cf81b9111a244c46283df1a6a0d7c8248d5887bf223448988fb1112245444f83611ada002469482bb1ae217fc006834307c2067c8088fe11abe0f7c1ad8d59052e20143828f948fc73fdc44443618fc600341a183e1035a0024694819f0d0e0d841b487f906ca356469a8d5f05720aec68c8d71007a17fc0dc88891122245446e889f11aa3e146b7871d1042091c6878fdb1fc20852410c0091a5235c42ff86d30dae18342508fcd1ac51f8e1f081ad001234a464188210942134426b8d631a1e18040208fdb0fc53fe646e88d48fc70024694819f01761f8c4384fdb8132027c69a823308ad2086006834307c20024694819f1042091411982471ab234d46878039013e3f6c7fc821b0cee1a046b78ffd1ad640a44468913118a0df480ac8010da2173c37d4ffd83fe0f827fcc0091a5200e40cf88a31226223415d8ff89fb708cc69a82471a1e027c0048d290072067c397871d1ad635bc8148681202a2222410c3e1035a320c7ed868b044e02c42d28ffd0dae20846b94feba02e22227edcfeb005a34d4006834307c20ad41b783df1fb60a5a7fccd710bfe06e27edc0091a52067c397871d1ad635bc81486811112245444f821704ea3f6a7f5c2b51ff2026469a800d06860f840048d29033e3fac36b872f0e3a35ac6b786810436228c489888d205240ae01e82b91a3140a600482131a513fae1f0800d1a6a3fe41a190291a1e3fac1f0800d06de0f7c14b5029990616fc7c34ff99a6a3fe40638d0e9ff30024694800d06860f840cf8039013e40a436b872f0e3a35ac6b785f51ff140a60048d2900720ad46ac800d06860f8464188011fd640a436a86890b7e1692814c00d06860024694819f0bda40760dc888d122623141be4feb813e00246948039033e1c7435e86b31ade3fac7fcc6811166086a26bc4c309ae16927f5c0091a52320c30085f51ac635ac268872f0da93f861388fdb83ca34ba477c67d013e0f047fb8218845313042d2400d801234a415d8d710bfe0ae468c803d056a35641f081ad033e06e44448915112a227c477800d04520acc17282f705f2357c69781d31a6a08c47d8c0a90445074e1388347042e08542e2800503a508a60048d29033e17fc01e81b9111e241444081ad01de0a940848029002a008c641852d0a5e358c1148fb11a6908a611882291fc21744349843509a616927d8c52f1ac60024694819f0bfe00f40dc888d1226231447d8fb10c1a35b4402837d06fe0d1c1e5902a9f6314bc6b1852d005200540048d290bfe10d481f84a11ada201433e86ae801b003468746db835a0024694819f0456008c05682b31a2a0b9403081d0801b0ae468c82b51ab223bc0048d29033e0aec6b885ff007a06e444789051102223448988711116245c4768889122a237c1f081ad03fe07941948d6b1a5e0acc3108015005203bc084852d0a5e358c36d85d10cee10d421984a108a202ec327800d0ec6173236dc52f1ac614b431080091a52067c2ff803d0372223448988711116245c47686db0176128421a842f0b9e18342288d6d0c9a20143828fda91df0024694819f057635c42ff82b91a3200f40dc888d122621c447d82b51ab20f842e985db0bc207fc6b58d7319023fac6b688ef10021b4436984a10466091c7d848ef835a0f8415c8d19056a356415d8d710ba6176c2f0874b03fe35ac6b98feb1ada0024694819f0bfe00f40dc888d122623ec6408333054e223c482890d118a21c43b988ef1a1e0df436d80bb09421b541198d35068e40aa36dc099013e1b6a477c52f11dd3fae0048d29033e17fc01e81b9111a244c47d8c81100a3f6a114c23104513f6e0048d29033e00f40dc888d122623ec45886fb1add22c638388b09903002469485ff0e0a1c9c3998c809f771c1c8164fb19a1e) (q (ReplayFast.packedGroup 6 0x6e40d680091a52067c1118225004602b42f0869105663f3468a8d6f05ca34bc13f806103950d860db83611ab222ac446891311f6222448a889f00f20024694819f07ca32043938d711ade0b1c0e98fe91a290f960db83e511650ede31a86fa86c30afc0db83dd001234a40cf8d191ae60d846b68fe51116245c47688b30e7235ac1db88c686c3002469480791a1e00e40dc81ad1fb61ccc41186db0dae2234250891310e202ea03cc1ad03720d847d88d3500f20e1e8208d5880f3138c6b688ab111224540db81ad00f221846b78681104234bc1808073070d21860db81b910bf1c744be44658c52082a03cc4e31ada0d844558889122a227c0db81b9035a0024694819f1a2a028c4508d2f060211940e98d6f0c6a1c740ed86fd003a01e415985050ba6130c36a44e39156222448a889f036e06b40048d29033e19f442f801b0132029c271821890bf06dc813885f0cfa22ac4448915113e06dc0dc81ad001234a40cf80a3114208646978279060235bc31a81db0022031a42fc67d001234a42fd88ab111a244c47d81b7037221821b0c1b7001234a40cf834306c634d44558889122a227c1b08d6d0cfa217c10d486189421ab4382897c86c306dc1b18d35001234a41a188ab1112245444f819f06c2085442fc0a3204d0d860db836306c234d2271cd1504f209cc6b78d2f0c6a0c040ed436190c2345413c83610d0a35ba1b0c27904e635bc69786350e3a1bea13dc8b7111906de27181b70686357c0dc81ad001234a40cf83611a6a217c697827b10d2245444488aa90bf07a40048d291ad617d41b08d35036e0a8c1a18d5f035a0024694819f10f2076c31a8d6f0d0209dc42f487980e601dc0ca4361836e357c0dc800d1a9a0d7c6ac83cd05460c1e58583bd15f506de6af81b9001a35340d6800906c2082c0db8d59079a138c58d83471a6a08941118fb3015a0c1c0ca41b79abe0d8443c800d1a9a35ac1608d710f76002469485f5036e222c48b88ed116635cc463c0091a5217d438287270c96186c6b748b383720a5a1f7c68b044906de0048d29033e242c0db436183d234bc1b08d591ae606e439c83ef052d0d860d681b904f600346a682eb001234a40cf88ab1112245444a8361039a34d43118d6f0d22089243cc3ef1ae51b6e0048d29033e0b0415f8d711a3217fc7f144e39a420fd46b943b7801a35343dd82c11ae10916342825883a71a0413c80a3043106e60d681b91a6a231c69781d300e609146ac828f076e0e1e1c381da848b09140dc8d35048622cc04f8d0e876f09144638d2f037234d40068d4d0602357c36d8d59079a0d1c1518b6a848b06b44638d2f03a601cc0dc8d35001a35341228d591156222c4468917122622ec462828f05220e1c27181da870f22ac4448915113e18d46b78f85070d09160dc8d350486343c04f80091a5200e41228d6d0cfa17ec4638d2f033e06d4444888b122a245c44f88bb043621e46af83b7075a07a46b5800d1a9a0b0419187bb1ae121e60dc8d35048a35b433e80091a52067c1218d0f013e227c10d8343118e34bc18083c187ba0f220e9c8c71a5e074c0dc8d351a2a0f0413c8d6f0c6a0a4437d43c1837234d405188c71a5e074c0d680091a52067c4598d5907820c044558889122a227c43c82190cfa1a046b68d6f0e3a18d437e81db09ca016406a48ab801234a40cf88aa87830024694819f1abe0d1c10a88a3113e244c48a888d078206cc68785fb048e35b2459c1b91a6a0024694819f048a090c6b68d0f0bf619f401c88b30431231e0dc8d35001a35340048d29118e218468a88a180c209cc0cf88a1039e17042e281b30fc62162450c19f112a225c48a8917111222840d985c310b1231e0048d29033e357c13882eb0db635641b08915111222ae0d98625036217ec6b888ab1ad91b6e0048d29033e09141218d6d11de343a038c0710acd0f8648288c683a706e469a800d1a9a0024694819f0cee0f846878247048635b46ac85fb0db634bc0d98889122a225444f81d31abe409c42cc0a304e60862410c2750c4621620e9c2eb03a51b6e0048d2907c2343c1238d6d0bf606e469a819f0366090c6ac8677001234a40cf8889122a227c36d821b0686119236dc88d122623144458917117600346a682431ab217640d680a31a2a01cc0ed828f0522138e17283011abe0f341a38379064620043da900888cb19dc0048d29033e086c1a384651abd0f8633b81b91a6a0024694819f0072027c1f08d6d048a1a146ac8d6f09c6222448a889f043608647c2834304ea357c697846586023eca21ac881120a223a1f0c009016a06e434c83a104b108be3d682218b0a19cc3ef41b9801a06b40048d29033e08bc11982311ab235b468785fb007206e4446888f1226241447d888107c21b6c68c843504420acc0118015005203bc171822b0e0204242e886771ade14b423286af0d5a200438387951ae61f346b54465894212b48114435801234a40cf85fb007206e44478905121a22344898871035a174c2f085e70e961d541158d71002602644028773204a02ea110c2e50462343c11780091a52067c1198d6d0bf600e400681b9111a244c4388889122a22540d68c8308ca004c0138099044202ec17184a1095a358c3088435086217ac29b86190f62111424385670c5e18a41818d2f1ade23546af446585ca) (ReplayFast.packedGroup 6 0x12b483f8b2a8cc316fc3c283a50cc21f6a865cb2f0a8316042a050aba15605522a0c5b90a4a04942a050c9881e1172863c6a51ee5431624684ae8a831e2c2a050c39616430609790bf8aee055a85ec49509bd42ee42085bf0f0a0e9483c882b0d7a427285cc769165e149485a50a38a2614448518b2aa16f0604854c373071642a440650b58b721d7c0928540a0c72cbc418c5b90a4a049483146bd8d7a1e3c41850b38886159a858c7e7109e203433690af8ebe1f7a856c3c702820c42855c12f161542a63f68b1aa14f1d7c3ed50a58ada117c23084370a9610e42078837165a2cac36e850f2059428e7d38b2ca1431fb4827509f82023ea284ec7f70fea17aa359c6bd0d6617aa41ac8350e25426e3f990998772425e3d28838a12b1b7428550938dce2bea848c79f0f85423e34c882c9ae3160c6b8508d816a12d2299c5210a65422e2cf85669fd316047f45089881e116a843c6e515f5218e00788dd10c535c63c88d709fb306ac7ec50858a42040429a50838ff20e343c2882a921718a437c44578ff20e3448541598356115a0a8c1590a920542840c7dd0fb615743d587a90c06169434485eaa0ff144c26e4fe98a4a3fa212fc52504bd41f621c845ea0f715642b287dca0f31eac32a87d8a0ef0ed41ec4fe98f063fa26b8c5250b6e35c283ac3b515ed41ce2888f9aa0e315f40aa506f8ebe20aa7edc1271fb541b60a08194a0d7032405a80e485f30b8c17c82e0a0d3030c0c250478a4a16e482350678fce20e2187c4d7018d0c361868565061d209e41387bca0cb14843b48534a0c71e442a0506186ea0f5282fc125207541763cd905b8fe620e282bc31f20ab1e6c3e050538f7a20dc3838808a09f16b44064ff58a4a3fd2825c521081e14c2434c5b910d141261c9836c9fe714947f950478236160c2a05041823240ea81fc28507b140ee2df83a5030140de3c885b7105540d619a815ea05b1254281502b8f3e1fcc1dc8838a05315e432487c2a04f02d407450258a521692811c08508bd198632a8661203b1fd441548278a96117a330c661104e17aa80dc54d02a540560428152a01310dc22f48278d661fdc41350058aca3ff61e181909fd316dc2a04fe38d4a3e027f0c7ab0f5217aa7edc11500553f362df87f9072620aa7dec2851c793ec61c581849f5314942a0453d8a4a14f27c4c5bf1ad935c608d85409adb0e944154d6b81920652697c31907b13456476864e9a1f021422e4c818ef61e242f5497d850e0f62488c2a306d524363f683751019242e151836c91df16240b148d58dca20ea466c3c510ad231e2c485c2916f161433687e091671eb40a0889f85460cb418848958f4a0ecc41c488d82320602434c11b030121861e3885690bf16b41bc4117822e0434015485782820642410c443090d1b6e290856b0a6918e609a81628b8704e40b144e38a4a1e1c34785ea89871d7c40643e58eee1e042f5438780fa03aa1bcc7e710190d8609a8190836b01040da43598afe16e429f425f8b6a108429f424f863e15f40ab42358fce20ea10bc0a91fb1085631c86370acd06c634886fa80f3180c36a400d801201e400681b1040906de025802a836306c44558889122a227c03c800d035a0024694819f036e357c1808fb3167e08541158d151a6a074c6b7904f041d06de006800900f234f40d6821705ca06dc68780df1a2a08560dc820e836f0e1c0db8d3500f234f40d8821705ca23344558889122a227c00681ad001234a40cf8347042a083c05181b91a29085e0068d4d00f234f41e880091a52067c0db8d3504be22ac444888b122a245c44f88bb11520c8c14687b50e0a085c11a8d6f1f121a047c281d30e1608646ac8d151ad635cc04f807301b618bc30188231a1e19d412784430986140a11ac00d1a9a002469480791a7a06dc69a825f07a222ac445891711760c8c4448915113e067c36e82351ada40441ac835f8f3620da11ac63500f234f40db8d3504be00346a683d11156222c48b88a9051a1c14803421780f234f40db8d3504be00340048d29036222ac4448915113e06b40cf802701322cfc10c86770cfa1a046b68d6f0c6a083c30182a70bd506de0068d4d00f234f41e881b7046a345410b80a920ad085e0d880791a7a06b4380822b0d16085a11ac1b100f234f40d680ad1f821c0410bcf891f5222aa0dbc1b100f234f40d6826d04d6406a0d8c00d1a9a01e469e83430362357c1e881b71a6a0d7c6ac8857115507e6175862311a906e631781f8836f00346a680791a7a06c46af83d106860024694819f04be06dc45588891116245448b889f10d222a410b8d2f051a19dc31a900e836f06c46af80791a7a097c0048d290686067c6b78681042e228c489888d115506c61a180091a5201e469e819f06c60d6c1b28d351156222448a889f036235bc1318681042d06c60068d4d0012356403c8d3d1a6a0f4c455888d122623141bc88011116245c4768889122a227c64181b70cee19f46b69013202a06c426b8250836f01e40048d291a6a06b40cf821b042e028c7de9005046906c60068d4d0cee170c2e2867d1ada1b4c2e7860b0c0635c46b587bb201e192a03cc0091a5201e46878039036e06e40cf836106860d8c69a81b1013e222448a889f043619f43408d6d10be35ba1b0c8ab1112245444a83e51a6a0d846b943e5836e)))) (q (q (ReplayFast.packedGroup 6 0x1a404b8045009206142a283730ebe0de28abc40f223145565418b35166634644b989770ce2455459785250b7215fc85c8f8f1616449c0ca80c9227a159c243847f0f5e1ec403e8425109a17ac075868f05061d1a8aac5ad150615dc3b49119081a449c241819500fa032407284ad22831f9c4044917966a436489b8917219524061d4914b2166159c59684371201435e03e90d7090e103421b8443165a12347d380dd09d5245e3da85ad150615dc595870512ea25c48a08b29010a103c299853108c2117408181050eda10f421d864b122e454e47580c910aa02dc072514196560cec296866f0b5a2a0c2bb8585227e01f4049808d2282454c0ca80c901d60a0c8aa847f227b10dc221913ca2ab19bc81085cf0c22185411781db040d454e2c285ad0aee0ea48a7875f0a62103423f9151886e110c5968901891a24028a7c7df22971e5c83351418b0a158c2b2847f0fbe184481051238ebe448a86cc5bd226e2cd42d68a8312e625dc0048b2f21b22ccc68c914b0192045459480851156039403480b5012e011402481850a8a13741b9875f228104562de8671084215fc08a8482a29b126426d514b96662cd48938194a1c704bc18e81569a3315640a090b921c522ae5978d431a5222ac092888f1a32220407a803d0211436689b80092195430e5418317065e430a857c5810b7a108486c811584be024c046816f0229002659a85ad150615dc2de800916661da4875910122322c2c080840d028242bc5948085224e065406480e5016a061426e837322831a6440851278752444a857ca830aee2cd40048b332232103488081010b5a1da42de8671090601f485780c901ca02d483f818506e62042857c84d224d002654185bd0cde0cec8a080c9215e2ca404280eb01ca0a0c05a800900d2025c02484db091612545969149887213aa004c009041d42be19d866f0b5a2a0c2bb85bd0b0a44fc03e87e701ca02d489a840d20fe11fc4048561215d44d6299853102021d7c0c2822f071644d28a0ca830aee45045948085122f1ed429087050fce429448b845d082a451c0ca8129028215443d28b0aa28f1f9c4ba89710752419c41d8afb0f461e8437591458c96450e44388eca2833e7459687e711f2241a89fc58521ae121c2068561215e14c289ed105165944ee024842ea2731da4413c649104d44de4279132a26b2c2c84d8b1aa2672bec14b84731dfd44c6064912d01d544be05a80ed225b0a2457d512b8a5a16f420684bf009214c40b7817508661d7c30a82e2a2532bec14b84731a79449e7ce8df7224b2cb40698afaa247103429848f5828623d2890c101223f0e940c2511d8b5215dc88c8b350d861d0c36e879b106e14c42dd87e50fe61d7c58d911b872620ba88cc5a90ed214c288bc1250f29445609d802aa2271e6c83351118d4a1c42887c5850ce6437c242510d8252063a885c63d0fbd0a9615280fea213237432551078c2210c2882c48d09d5440e1c98180a20316a483250ff827603fa87ec63503b543ee1d48194a1f315147fd82e286a30d442cb50f790c6236287ac00d00120b72879c4550aa143c630384309fff07547ff50ef8c921182873d0e721d21034876c75f0a8943ae3b48f8ea1d319243e250498ff24122873c64908b6152c3e150e5891a13a2871cf8f1615438631e820e861b0a8c18650df8ac21f7a855ca83062e0cbc85550dd80a610c286dc6e5077a20f286cc42121af19cc24150b1838206fc810411589b6045424c802a897f103459484bf08ba137c21c9011892a2cb27f2c7ad0fbd3ed6221847e897f2ca420680490c1a11742188437087212fc2828b2c922f10dc2a58439106e2cb436e8508922b0114024853e922701bc2b345438ebe04042a14907907620dc1d487a5032a050458549058ebe1a64404490189d223e63788afa91eb04f40154779900242c2271c77909c5198642086608db716a436d48b1835a3ed20dac601036921662f788b087df06ac1f7448983422162239c28508e506960d2848891cf068c80848e5833e3f920e5c1a103950a7e0d2829e853b069414e42a1834a0a8214dc1a50535073e0d081ce839b06840e642198346086210dc1a30435106e201841a883b100c20e441f8806107a0d9c19f036514d629085348a63148429844419226110242ec91310b9221e48b8886919f245c46748c3922e230a445c9171115238648b88f89197232c48348dd919623d246bc8cb11ad221646e888482db23740b6487b91ba21ea436c8dd10d922f648288bc9103241444048db922a236a42ac91510a9237e48a89008b9b23942e648db91be173246cc8e70b99221e47085cc88832364220488591b611020b6c88702d9219e442816c801f219c007485d90ba003a86ac62103a306840e850d3832e0d827c7c79f1f1d231e19888c686b314941ac5039807e40e20dcc1a90371074e0d181d287bf06ac1ef422f865e08ba10bc1ab042d3f060d58fc08e0306ac380442d880e10b2219c40708651d76294875c81ff14ac07f41db8352076a111c1ab0445151629285448a7f149429f45438a4a150a24fc40b093d10be203842e8863101c218444f8812113a115c1ab045508960d58224844f06ac1134d29801234a26a1c00d1a850ace0d682b282d304e40b450d1878e41b2867c199119943362c2866d0fbd41fe34c840d016a) (q (ReplayFast.packedGroup 6 0x1434596916720c645962df85770b520e94416882b099e45928b3c7e522cd45ae3398785215f0cec3ed4653828e04548b5865300fa024c23e8851022a2a0c2bb85bf0f0a08bc585812f21360cec0a98b1b0fbe42bc1d287f90aba3e1c41784cf018d45ae2c28850a2cb0614896c75f2109194e3298850a1f716fc29885330ebe04041d2882f030a1a6405a84b68ca7045432985190886051c2df86730f0a12141178b0b21362c6c1c987f9105e183436a86890d161a141b7818b0a15194e3298850a17344b43894653822a051c2df897312ee1e1419d8673221e1f7c2318423097215942ae8652828f2a0c2bb8b31022a2cd40a38b2b0dae1474352884f217244c46bb847d08f643ec599912fa1c6435c58550fba1861f842b290fb229542e63528a830aee42e42c2857f16662cbc88090eb029a2c2c1948f28a1731a942d6912f166642e48a0512f80fa16b48b090ca84bf0cec3ef41479506045459a8b310b7a051c594851b010a1254898884f04be43be2a985550ab2169428581950fca1b741d4883a84bf2a0c2bb8b29010a097c59781250a8214fc599840d21dd097e5418b29010a15dc2d691331666430c12f853502a61d7c2a6912f0fb5097e2d68a83165202142bb91331666430c898810122ca18f4230852f2152097c0c251698fce20da8b2d15f0aba25cc4bb915f0fb615843d58fa3190144be31e845e84bf2a0c5948085225d051e0a38b2f0afe049412f4147950615dc59a85ad1662213c0a391010a6a2ccc3af833b0ce61f6a0a3c1150a1a2cb42de810122ca051c8b18b33067619cc3f087970fce459e3718836a2c72a0c2d6876921d642a4585818520d6435a8b0c33b0ce6458c2b087e0828f2a0c03e814d028e45828b2ca83020216f42d685570b0a2ccc3b490eb21522c2c0c2912721ae0ca405f8fff01b5458654185770b5a45848b18b3322321da43e2840d0c7a12128b1ca830aee0cec33987db224612128b0c521150615dc08a8561086e11a42a8915f0f362cca8afc33b0fc1456e3d782a70eb945662ca8836a2ab3e1c06351518bd6453624d86f50a0544ae15190d106da0dac3fe83de9fd3238447649178fce0d7a455c3690b49209602280969037176c3ca42a5827a0a9225fc0bf229904565418577122e16fc08a8b29010a12fc7f48b2b22522cbc45585252242208c59990e31616435c064806901d6025c1418013008a01240c285451036207c41285a509fe1d12894c5ab150602142bb840f2102118422e8531166643b62a687bb02ad3fa625f81151652245c36190ed165e3fa45998b29150602142bb88ab21c62c2c86b80c900d2039404b80b5009213727f4c8411fd21e0c0b88828a1db1b0c54180850aee420459990e31616435c064915b01ca18f405a915908c142064b989772186198225fc11516522a0c04289170b7e15dc5989129097e2cac2d5882321da2cbc84091218b023fa43c181010a7a054c206911d8a9a1172876c5bf081e448429948238086031c00d8096897f2cc408a8b291506021448b85bf0aee208c59784bf21032ccc808c64908c2117c206854d0a96054c3de810121d912fe4118b2f1506045459480852252245c2df857712e625dc2c08fe90f0604040b7853d2156420425f4823966204545948a83010a245c2df857712e625dc8998b332256154c411863d0cba19a422f909d087240442d24823950604545948085166244cc59990c32252245c2df911d019201a40728097016a011402484dd030a209441187daa26715dc324846108be15342a581530a5e1ef2895c97712e6245c08a8a831652021489490c3223a42062df80c900d2039404b80b5008a012426e84db030a168c4128823210144762d4811516522a0c04290c3225215dc8958b3115f611cc07680b50dca1374483c6990e21045648b9137022a2cac2d58a830aee44cc33889071666245c4b9897722aa120c03e90e3161605048a8847f0aae435c064818b01ca02d485785350a66054483f83170f760c4418a8f69054e075c35950d78282065486883a920ba2c6a268c79b1071045689989071666245c4b98977022a2cbc268855921ae03248af50d78b522a0c2bb86c30ce216fc8ad807d0906103486b911d0b460a0c81384dea2bf3e740ca8b2d07522bec8aec79b224b1bc441e44d18b521b0c3388a830aee134403e915b01923e74892515b950603ac0728283016a44748acc40d09b944ce4839132a13f1d7c84f44ff8d1e13fc24f5091863a4242899c8512265455659585ab0b7e2a0c2bb840d0a6604041d28185016a013c7c58fa7018e122c59680a7227f110c2825137965e44d62bf8830a1b31b9c0698df4a1af16fc20685330a6204043af83a5030a135441750bb90a220a2857c5bf224113462df897312ee120c243840d0846156c2228531213a1d7c2689093874a20ba483c91712e625dc2c290bb120d41e683c909d1055241e2c28917150615dc5988907165616ac8318b2b0b0a19cc86b8b310b7e2bec23980ed016a1b9489a84ad0e21241e3398917150615dc4b98977215e2cbc2d4833b227e01f4049808d2262161433985bf12e625dc7ce8b2d2126241c2ca84e9086e152c23f883d081a0ea489a86c9017e00aa48bca830aee2cd42d6913721b22cac48b8b331a3245545948085224e065406480e5016a455c59788ab0b72) (ReplayFast.packedGroup 6 0x31a004cb35028e2bec59480f3195a1c142d880d1150625d44b885310a6a105c207810102062cac2de800902fe143c05a80cd16592bee0798cad0b622a0c29a8101020604148548afa995b1c140688a830ebe1da43b68b330cde0cec65685590b0a06445949147203532b68a787df075215940c84afb8e0a03444ba8971030205f42cd80b5019a039459680c908e7144489f40f38b620344541807d010a2ca42398535029a03cc5998d191203449c0c840f38ce216c42398531081a120c2898b2b01a2161419d80f3195a24040c844738ce216c4068875f0ed22ccc2c2833b01e6453c1d48190828f03440a3884b15f60a5c2398e3c92ef03240a0818e828f051c5988b3501a22a0c86189770ebe3fbc594901b0c7a35aa80dc46108be14bc80d4fef8ce635aa4bbc5b10a6a42a40808977030135ae42787da92ef16f40be8b2b016a1a944b9c4b50b2a202245fc2d3059a06020a3cb3501a22a0c0a38b3310a64404875814d16160ca47254147950616c40428b2900fa03442c28673067603cc0c883a922962bec14b87df08e638e43af8115829a14d2079c5850ac6159424291230fbd03464b98b3301a204545978a8301e62ca42bd808521c62c2c86b80c901ca02d42df8125223d04564b98b3301a216fc54180f3165215ec0428147022a44a459586c3117d25ce0688a8301e62ca40429081028d034659a80d1165e2a0c0798b290af602142a08b3321c62c2c86b80c901ca02d409285ad0b72061485488178af61d7c2a2840d08c21af6876845c887715340ab40d1950603cc594857b01a22ccc8ab843b0b7a2caa21dca8301e62ca42bd80851ad503462d88a8301e62ca42bd80d1028e19bc19d843b0fb616f43af904b165510ee0a3866f0b622a0c0798b290af602140688705022a25d44b8833b0fb641bc3af810102060414298840f1656143c596843b01990c1e2d184e081e703cc89b88171666051c08a80f30b7e2a0c2bb8513165616ac33880d112e625dc18385350ebe3f3458d83a50d7a20a4415871b213a11148158b0b11f3075c3d8863a860f051c08a80f3102e2ccc3cd85bf150615dc2898b2b0b561444596870512ea25c40808103020a0e94183481781e603448b540f3828e04545418513165616ac2888b2d091a19c40688b3501e616e45978817166643ac3b488f8902f051c08a80f30b722cbc59a8a830aee144c59585ab0a222cb433880d10e0a25d44b8858520de0cec8b08103020a1f6c03e875f019a14c43f3907f101103ce59a8147022a2a0c2898b2b0b561444596848d0ce2034440b8b3301e62cbc292857f216a3e3c47ccb0b21ae032427686dd0fce1bc44048fef0d321d02079c147022a2a0c2bb851316561444596848d21d644043b48b0b0202435c8b180c901e5205e59a88172195207e3d687e0902f16140a381151506144c59585ab0a222cb433880d10e0a25d44b8916120de0cec03e8101020604143ed80cd0ebe10ee05a88f881a3051c08a8a830aee0344597843b10822ccc8528b29010a438c58590d70192039405a81250b7214940c28817103e16942a284f709721452852c43b01a244da851c049012d10ee42690cb01a304545418577028e1cc40688b29010a10ec59a85bf108244a45998b2b117f438c2878b0b165a435c21c80c908ba13ac072840d091602d4270443b950603445948085022a16a42bb81470e4a1c144ba8971117e166c2de8b2b0a2a455c207853308c211742988103020a10dc21e843b0eda142c8a9864a917f2a0c0688b29010a15dc45f8b331ad744040809162917f2a0c0688b29010a16a42bb81470e0a1ed43f390a51ad614cc0a98151082a153c09788370646186c88488be9ad70454541857701a22ca40a380850fce42943da85a90e0a25d44b88103020a35ac596850f1656103c22e8531087a10ec3b6864b11d6215405b84911f1535ae5418105020604040688b29010a16a42bb81470e0a25d44b88439019a117405a852f11f342a40c240d1822a16a45418577028e1cc42888b2d01a216fc4208b330f360e946b585350ebe20bc3f288f9106d35ae06881151506051c4208b33074a1e6c2df8511165a16a42bb870512ea25c40808103020a0c1e0c280b521460334297814d0f81034659a80d1109a1eb4183914a915b01f424240d1966a034442640f3829a13ac2a587c081a304540a3851316561444596848d0b52148454185770e6e1c144ba89710b0a0cec3ef87e70ebe165c29a8531101203cc01f840d095a033403e84850ac6156c89e89011ad5033607280ed01a20334069828d10c622b2843c6730cd210c2837ca830ae242ac8538534a0c70e4c3fc90faa01301a404b4653a13a16920a3cb31022a194c28d8a83165202148978b330a3a12540a385bf0aee1e14898833b21de418c2d287f91636426c58587ad02821f7c2b3863d2011418e598855d0ab61f7c285863d0dba2bec23987128ca7051c2df8a831662045432990630aa616142bf8b33165e1e6c1d2906f21f61f948438836a1f720b441585a50c161a2436a506f8a1a45948b38b2ca0c7194c0a38a83166204548b58b330f3645b428c8443225e01f48318b2b0b5616fc541857712e625dc1d290fb20de1212897ca830aee44c4897506f8c7a19ac32f87bd213a41ba87dcb2b081a14c487d875f0fee20a430686d4a2db))) (q (ReplayFast.packedGroup 6 0xf7e345823307bd48c62fd922d1fce1ab2917c61b0bea471c916c0391a4d48ae2388ffaa45317042e286aca44f027c12e8218a44b06740be52238de220ea910c3930305487e37384eca43b1a14368453d8b0216dc3c1853ca4371bdc2248502a433035c05946538b76194a90bc4770c0e01242194fbb8bde3eea897c7f3225d48562de80c5030913a637188370a9613a2112c225045602a412d52138cd21f7a908c0490c0e11dc218520f8d16183c11c86d4a41b046c29f520b88a219d2904c60d0c2220a2903c2e3240b03ec15952038aea1f026c1c03d008200e46c15201918a2d0c69351ff869a3b2a8fec19b032147ee0d381ab1cf918ae31587b2a33f1e6c8cf51f988fe080c24051f78332060a8bfc67122fd47d606c80d7005547ce0708dc4a3e315dc04290e2a3df101430f888523db23cc32651eb8a2a47a63a484fd0e81450e8a1864ca3cf06a40d38208a3cb014402a853ea3c717742f186fca3c3174437e51df8b7214f284fc57d213e3e3a8eec59509d1476e2b1850aa13f427c0aa51d98b3a0dba8ebc21503b54756364819523a7158c09f850523a3127401551cf8d12127a8e6c57f090d472e07f802aa373012c027853e8b2316e40c891b90ab204fc0c9817f0a7e029c027802a891f029c06d405f8b221234247855111b2017c44251c99dfe038c6da51c78c9a471646e8892a387168c26c51c18ab2158c24251bf8bea349c7f581cea37b06648db51bb8ad605528dbc5bf236d46e609d8190a36f0e7c0c051b58b761b3c41651b390da23ca8d8c4fd0a3146be24684eca22b04fc88a51ad8d4a1fb440751ab870a06028d4cb4310e1469e362825aa34b1b1412951a380a640828d0c085217d467e3d28aaea33b16bc29a519b88f211a42b3462d8c5a18ac2b351998b5214d28cbc57715d945ae302916aa32b143426d5193834606d28c8c1b3231f09ec1bf518d825e05528c5c57d0f86153c0aa5189847605628c3c21f0bd546162b79100a30704bc8385181833206028bfc4430a22121a8bec42702460d628bdc8ff0d593e5e3618f96a2f316ec36184d8a2ef1da43e051758b0a19b423f51738c5e076a8b8c6e5107945be14486e50e2545b6056802aa2d7180c41451678c7a0a0c38a5165851203aa007c8e900fe003a8b1c7a520ce0ef4580516189fa146a8abc7f322ab0eec41c514fa29e20a2113c0a9044d454e2878506a29f1cbc3ed51478b7e420a89fc40b0b49184e3098794a27b211c45b51378cba4272899c6690fb544c63b49052a25f0eec46a5129a1520dda891c8bd0645447e34a80b1044d446e0e08206a21b42c417151098c161a142f5510391b23fe420d50fb8b7a02fc0c250538fce1e6c8294fdf90aa3f7a877c6730fc143b60cc8008a1af349c865c8d71125430e77b852f1c1d42ee33787daa173183421850b781ae063a85ac06901b542ae19c8162a153238c4624975893213820a3c33902bd00260a380090b06046c4ba8639028e00242dc858302363ea44ba88bea14f25c40c2507f8886140a59ac48d0b2d2cbe027842e965b18442194afb887243920a3c14715f52cae2d4856b081e14ca594c4330c1a137a57dd07f12ea2bec5948b2f0b5215ac59a90a71656103c5968530a14f2cd44ba8b2f0b522cb459a90a9166716f40c04b2d80121da4599858916594296183882ea1031fe488d4f978a1e3e5a83fc975207541be03e831702bd40463d290669fdf19a42f54d6b8ebe3f3268cc84f0fc132b624a850a96631da45854afb8012025457d4b2d826a0cf40b14b1b85b63f141714b0b8f361ef257dc009023225d40048587026a0582541c0b502f925d60cb8008915b1e143ef47b988861462187c6850da9051e08c800881a301b41034009828e049400480d12075051e59787b9115a162c3dc85590b52002418781470b7e034459685350a661d7c20683a5207604840c18afb018e029c0c748ad8f722a0c004830f028e1614594808521011ee659685a90a422a0c004830f0b7e034429a85330ebe10344ba8b33074a40ec090818316162ca4456854f0f720552585ca830b520c3c4ba8b330a6a02140a887bb203522b65418009061e051c2df80d10ce22bec06380a7221a15440a9843711592bee361851309b2168c417497580120c3c0a388410cde41ba187c5771505051e59880090b7e2a0c0a3854116660c3c594808520210c3e0a391350011051e597830f0aa615540a38b3315f62c6c28c8009074a16fc068903b12ea060c02587e5018e029c7d2879b0dba20da0a3ca83061e16145948085166203445968146861f2a0c59885a900120c3c594808522662ccc3c2833b165a14d40a9901b025e18f47f28b0a965b0024068810120750c3e5988a830b520c3c57d8b1b0a32110c0048b33074a16fc068903b030604040258535018e1274053910d0a16055436e87bb21712c6e57d8009074a16a42df80d12076060c08084cf0a6a1d7c85d4afb81a221447364975874a16fc81d818300964552187c0090b7e03443c28673067608bc3ef8b0b0aba426c58d83930ff2440c0c1882f1f0e012c1874971809e10c2004ca830aee2cd40048b2f12ea25c459485ad0a822ccc2dc80d11506049440b90b692eb00245978b351506021459489718b5a15fc2dc80d1024a3ea43af90b6828f054c898910c81e703640c740cd814e) (q (ReplayFast.packedGroup 6 0x2fdc0648c5503290d662ba85ab2096103c35e901a80bf24042ba8acb06b22f1418e805f0202463202fc12f063a1e7c2288575144a28a48c690bf110a3e3c2f8875f1fea30fc29090eb0ec614bc2a88c470c3e16fc1d2805f030a02d47c54359920216ac2ba83590202049461f9065188e4b345fb8b8109631e6c8ab435992022b5461f85250b7245f47fa8359226a1dfc20682a50b5628ac51380090742061405a80bd1f4e12c40158c390916111c06c85a51f4643443ff4ad58282240456584a115aa311c2df83a5259a06145fb80b518aa065406480a701ca0ca4988875f05c601340dd80c6a62315d436d814d20a931561d4905c95ab24043b4852d0aea16ac5659091230a00241d0905510021ed418b814d03764b0417182db0ba2182c1518bf70fda202425680ed05060892480c901262a4c4456a812518a94c569888ad526294c461cb8ad5262206640c085b918ab2bac8f88c54a62306648678be3237716e4842c39703012b56867908502022cac56a91bb179d42162ba85ab219e06648db90852622412c3b491f115e54c468678199236e421462d90eb15a9421629685750b564c443b48bea920342144809315020215d40928aeb262f0c748c65315a19e04945f14901a10a24043af90cf1fea2bac5f1831d033246dc3da83331092392a842c9010ed20e5c842810102424c5498b85bf23ee04040cc91bb12924c641e1894d22194c6684d8abca62f2bcc8ddc31d025e46ea98ad0cf033227744f08beb0b7e47dc3cd910d07520f0c82d8bb6a21b4c5c0c85085872e24043b490cf033246dc5f58af3063a04bc296875f094246ec2978333221a391a480d0cf1202421498a53178326029c9485315a19e06641cb8181020204945758be323070c748c150858b722bac7c78be2920315d42d58901210a46f2480d0cf12022bcc7c78beaa4cf27744f0802a920315d42d590cf0332424420690650202240409f813b072e05f42ba93150f3e3e3c3de8949129a18f48e08a890086499a98ac9dd13c22c5497892669203066448047b9890a1ee424152d58ed24b542c18c3ea5ab1d7c3b492d5187d40d60ce811920694c4e30691a2a6232f8c8258bcea60f103c7ae47bf8b6615bc3b48531260e1efa987c5070a16110c28e530d91da1932985c085102d4c262068544a60f128c404530580da076a981cffb0a894c060d382daa1f316fc092879121f14bfe0e082e2a5fb1a643af882ea5df2cbc977842ea5f70ed488952f9850e41da97bc88712051a76351869d110d4bd62be831f0f854bce102916704154b5e08c92d6a5e303041d092ef824205f2976c0bd03054bae19481bb04094ba620485270acd4b9e9068583220e4b52972cf231e5212b46d052e3855204cc07f52e18aa6157c0b152df893a02ca96ec1ad03520c4a96dc60720411f1676a8f13069a3ce23dfc5210b5e165a2a3c7bf0a8e1f1296cc2e305b61d541594161826e022c0b052d7812a051a96ac11b1fe542ae08c90aa836f0e9481d8113036e060a969c5b907164b4609281808b2715442c984d0a52304fc07c802a89ff166c27f50e98ae643a28cbc68b2521436e3d290daa23317d40d950e38aea465a848c56b223122162be90908e9f15f487145238a461d3a202c405110911062028440a5730e6495c453b8c2214ea967c7e7112947f609a91fca433127490c52218b7e4882111c0ad044512fe2de84bea59b0f1c22b41b5833e06d2965c56b0b5214ca962c13525894b263f983af09a1477637191dd10754746284850708964742963c19703014b160cd8ffca587169427fc0af09fd18e60cb8638a5830b8c16d87550f294afe3fc85bb0b4945960429164a57b101c95dc5b9024a14fa8a4c48d229113a63f984e8a35b0dd48d652b990864ade3c28828a56b211c1ff52b38b7e060a958c58123bd48362dc920c93130ea41fb497f92fe1b8c4c452af872a0ffa956c40724194aae3ff85a4a55304640be4f699ed23be43848f6aa54f1bec28552a5852a0ffa112c22504a54a8e2df92a18816149c94fc7f90b494a762879179880e102c8bc520d8b06483294dc5ab091a12d294cc6c5074620a28bac407081245d294bc581252b16e429f52938b0214fa09cc5890a4e10243d681390acd4a4611986d4a51f46241b8528d943e103c511528b863e41c2944c389250f06ec16e4fb58a223ed27f7c63d0e8114ee29d8432902319747f7480b8c521a342f5458f9016163c408503d809e183481e52858e4e1bfa941c9bf138217aa5a4c6f116914a06161836ca4ff1bc45a5527da3120dba93dc1ad03560dc28c4c0a923113f3e0d08fce90cb1d344325279a38a192a21ac435020d49de9368d26a4eb02a4111527380f600aa938c74d054117262e48892a4df041c21a835ca4db21b4448526b8bb21b52934c48d0fce13a2933c0bd0055499633e8218a4c703bc819829aa4c3224c47f86aaa4bf2e143788c3ca4bb1b8c5cf525b8de231c292cc6790d590d467f59244869f0d3c1a852578ae6309292ac05d2485494e02e81d0a4a31e14417524f9fd606ca926c6810431471e2fa870b0c36471c0d9524b8e16492630d864ca48f213c3c28850a48b018413f92438c46073a920c705243948fe35d85eaa47b3f5c4bd81d2a477018431081cea4731a4431a8702a46f237444e52358e0a1bfa919c0331a4d) (ReplayFast.packedGroup 6 0xc7c3cd812f07660bd441e83d904d2093aa25c02f0bde12b4a24c4590835511e1b18700a88b176c0ed433f867e4a92830c3ab20c10f6e14583da8c27184c16f54298b7a1b3c1d3882e845308a4a14540b8ad6502a0b0c58702c1163634a858c967f0c041b18b3f28873ecc11551218b6e448284fc31d213d406e2bd901aa1cf15e487351398ada44e2831c5bf20c5474e09d91d2a35b16cc8d65441892e1a5aa1ec07d0ce6121235bc7f9072649ec2de855d0f561ea42d292a30d6e125ca1e490781d202d4483543f8c6a06c2a1ec3e5105d50ee36384e0a8031b74a00438f871e4852a1cc32f0fbd50de408820ea86b102c20384e0a8671f9c4074ddd9afa038c6ee51dd907a152c8ee54318ebe1b6aa17c07d221d50b62248504a5ab125496a52ff86664bfa3bcc8b70b0a1de2041c083020a054a816c7fd0dea40b29d7c847066e0fe2816c4950a1e4ebc816537f816a4dfa9cfc60f03761b5297ed39f25fa12baa15c6310f6550a61d285bf024a1e448539080a84f1fe484087311055509606e8d60a84706ec16d54218652083aa0fc7691011462e18f918aa83b1264059541b8d9e096289fc527227d184e30982daa7af0e9c9eb539782024e5aa0cc6330df91c3e324870ea82f138426e84950a354c060d69300a82b125428354138d9e20baa08c3a12429503e3f6940d8b5a203aa05c5a90a61502629585290565501e24a93af0a1550162978be6a8070a2c58a54018192454e24a9152a31715d4324918b21cd4ffe79c88051ee508a63fc879104514ff636e8710a7f7158403d53f982024b2a9fbc8cf11d9230e4618896a7d316e49f442298b7a14949f48125045215129fac1130549209e0428826920f125428693ef09be1b7448353f38b7a0314366825b0c2a1382985c12526154fc63b487bca7df1254286907ea7af12542df86cf018a20b441484df0a1a4f5a9f6c08501d54fae90d9024a7af168c9eb8184a04b17ac7d59024a7d304947d853e7874a1e4409290a710514f9615780fea7c7192438a411d867204729f0c4490acd4f7e5f7915716f14f763069020a7b74d7c72553d98bf606ca9ebc4e10a77014c29d535f9c7a0f4c72d453f8a7e441c7d452e3a6be2ada087c10f25c54f565b6828718014f4e0d681ab06d54f469049020a79f0e9c97653cd887211729e5c84d1c95489608c839724494f261d4837307ed01c603a8070a78f1ce442953c58f36480a8bbc069005515be2b7917696532ca426d537b850a4dea9e1d1191fd6435208ec08f023a057a597c4c9165d4f0646d8908a77f16c43b4890ca77b0a1407553bb86ea42828c5c10123154ee614583d6a76f1a9458a45c38656170a9dac6011a4d4ece1c58180a7633e1c24f53a9871e4ea29d7c55b0b494eb62d8890ca75716f49d4c0c503054e9e36380c509bd4e964658892a7470ea41ec53a1881e4e7a9acc33926b14e7e2b785af0a614e761d29358a737366469f80dd1bc14e6611b9318a72f0e3c0c253958c1a10b29c9c5bf072606129c8c78f0efa17aa9c7c3a51059423612982510d3242329c6c36f27171a5424f5389850a2a429c3c2a325114e160808184a70703241c353818c7a2212872c54b21c94dfe34c84b2a6fb06ec0044fff86523ffa9a1d34306fd4dee1458ba8a6f30a2c62d48f5817a23d2945c3a126b13fc6362908085431e7c18d87c0849f0c7c4428f8f2516093c17982f50e9a03d41508ff11f9d4dc60929370a6ef16740c2537585c6182c96053738ed220329b8c7931fe51e363c686cb105d4dbe2c685a4a6db167c285536b83b6112431a850aa673173c99c53698bba179c3d992e8a557179c2f1840b25554d9e10281b9041d4a9e2ee84090bc6102c95353658a161c94282536384661b5a9b0c28f07fd4d7e2078abaa6bb0214691535b82024d660dd82e2a40f481c16e53578ba2174c3ff50a78b7215147fa931f214d4d563d887af1f214d4e068808d041d4d462e787b2a69f1d643d9534d824a05f29a5c471122a10c22c6c0b1045512de0d381ab04a112ce259858d096d4d263248f6ca68f155c2ac8312a68b02bc24f50f188de43c29a1c60124014d061bb827b03694cfe3828848a67b010430090d708394cee34586d0a673176436853378d1608aa8f9cd2323e638f299ac29307fd4cce4028f78a2fb15642ab831325ba45f2998c7530ffd4cbe2e885e10f294cb612086d6a657081c982820ea65308c498c53278c224c960279020a6474c7496b4303860a0c0c2b353038b720b449815321848e1b5a98fc60b0c1a151298ec5d30bc21b4298dc6f101a646ba98cc0a9018d4c5610e836ea62316e4981cff526054b5e3058794a5ab112c28551b78b7216928bec1d50055101620291eca1f316e42a240d181a2083a832c085175d3e2e38187469207240c3794ad58602081a514c6b50bd50346068809692030b6c1b482528d7b0ccc1fb435980fa42fa02fc05f06b2046486985ab0d7a2f143cf8575032e410462392d50f820c5c31c92d70b06309c8258c3e8d7b0f1c51443598232065c25087b5236e21240cb8135031e0e5c19a9035244a0ffc02180a7051e031a02fc9011596017c613835923e22f121accc27010a0d6461f81250d7928a662a8bf68d7b309c0428359187e16e435e8008944b0e9487c46bd865205041d081bb030a0b6c05a82a301ca))))) (q (q (q (ReplayFast.packedGroup 6 0x2f5c18b8221179e02148868bb71a324fb407680c9016a026c9c981010db614cc83d85fd082e04a42a7812b025a065443183a9121e20e43f7876ea21b15dc1d787f31f3e2c549ad8152a1231e141d288291f12524489b87da97af05845eb8bc49a3305849408bc4833b05845e2819d17d24434889480d824a3fca0cec33b101a2ab40b08bc5033a2fa418f8bd7a50241dc5b2419d901a2ab42bb85ad02c22f144ef89db0a822f8c848928116ca067408091990a6641ec3af812b025a08845e793ed1656021420b80cb1fbe03b20cecb15037642442a08be3101a2ab42bb85ad02c206745db838b10020e3c1718bd70ebe412c5e785851a3142460b08bc50f2e4434833507b82a614d4042875f04422f3a406c197100205845e2880d17d2214c83d8e4b063e2ab409a814700fa476a83dc80102c220344298be9033a2edc18b8b1527522f5c73692d3067206ec28e8be3155a389c2289185020a1da4848856f28ae151c20c879d2619203619d8161178a16b40ce8bb720f606448ed83a925020f648338b150a9e4ea45eb92d329362f8c556814d101941ee83d8161100215642b28135155a499c0428bcf1a3319cc68c526782c220044278d22a0f7058403e91db0aca15644008bc5109e392c83d87e10ebe080442f837326bd476e0b08bc5031e032494080eaa21b0ed45b2480d8aee14d4595853302a61d7c5e7840d285d16462c48638866b0ea4869419d82c22f140ce833502c22f141ba87ed0b5a203440783d507ae1d7c34c83170506500c1d081bb05c605bc12d433582c22f141d7837506862c541d083c91c9906761d68b6482c306740cc89dd13c20e5c0b08beb0b7e46f48fb804b221905864f089dd033a06640c88161222a4bc458a416193c227740ce83970b222f8c0cc81910aca04a40c98161155a029c8fb817d0b7a04048c2833517d116460cc85b9293e16420cec161155a06641e583a907862edc5b287f3033a2f5c02f9223107220ec5f48bdd0f2e153c36e8335162a0e6c0c0817d0b32166c05a91db019206340728085179e43962c290b2866b15dc080815502a60c5c03e8085179e1614110867300ca1ee20ced47b162905868728be329c22f5c0b08bcf081e14740ce8e6129c64bba0b0c1190b0e06740b094e302fa2c5405e80c124ce04cc19a8162a9c70e6c58a54e1a8f603360ce80cca8f716f4a3d48ef826623ba852c5bb0d9e4292a6fc4fd0dfd4ea62de93a8a9bb16f40c151598b7e45628ecd1d9030551262f994488017002c00282e9053e536e2e381d0a8ff188c340827528fd122680b8ff71fae171424454d9832e063aa6bcd791ef611647b254d58f3620f2766cecd08b234d2a69ceb304fe37da686c0351a19534630186d0a99f0a2c38a54cd9e8a3b2413a8eaaa3b7476c0c754078b7a501aa65c13701e553263c292b9867642ea8b3c39910864ae43ed83ff0d32459aa63c01f298b009406d54c3826a063aa60cc4505122e0aa5fc285174d4a061429280828f04640a34fed9fda02eaa5ec46b00de113aa5dc5ff246550663479418893f1a3c27a849ea9731cf414b54b78af651f2459c3c7116552d61da83af15f14a3e947903aa96704048de5333a6663df2a58c041295f435c20d54ada62a00aaa55c6f520fd52a62dd86cf2101529e01885f108b214bc20e93f7a7ee193aa52c03324a63d6e7f58d269d2317ec9164e8d9eb63a442fc8e8c9eb718042fd8f5aa94709a437954598de220da948c19103260484a2c9291030602b48ec54a1878606641fd528f90861fe4a268fcd058e4a3aa4fd1f727830484a2c48d58fce23527cec6c510823e723b8d3c10ee113c62a584f0a93b095c16a8254913f1eb444f549b826a046419e88eea9330cb43305497878e434a841c841210552561e490d287231fe41c8882ca92715cc9e654918f12180c3ed51038806440a828d05109114c7e98f85451f5213542bf897091a717f4469548f8c0e10ca469c52f116a234c3ba4e319c6639341a283571c614c9630393249c670d141a68e32a91b3f9c693435186a2349aa45ce3d1b8a037c6c454898bf6349c4448ff70cfa1222a43c70924b1521601e80411c31520e3a8875905c11d363a6829ea90317fc01e8d26a8bb0ba4a2e48a5913a2294a3fc1cf000a0862830c31920c151f618c918ca8f70e6c06291f6a8f301a42474d1f894214b420792ef1a3d51de09080c1030951d607a8106a8e751b43dc851ca8e3357422c8f32a8df009c00c80c6a8db161428e546b8936142aa34c01d0046036aa33c70b0e1a3dfaa32c4ad2461518e37184eca8c3094c4178f990fee08aaa2fc5750f85517680b903324a6171c14f545b9dfe1c2c7b653a78b7a125428793a6a8b305bc88648cf8be63f3c20d88cf112d515e30094559116349aa29c0ad0455514600980daa5030a2c5b245498a92153422f522585aa4a02842c199210940d62bd854d0296117a066c135244a40d41cb8119031e010c59980cca10b16e40929084a51f0e7c9479220a37715f418f87c0a1cb046c0ce91ba9c131bc46c5d0e5106d360e2c487dc9b03018413381ce806f360c01b8d81007e362a01bc03700763822a27c7a505e951362df87f9072620b28acd37710593e761d192b6920f3e74064828b120d2cd62d58b3492fb0ed48b844ef876225f2276c4ef09da152c8ac424fa592) (q (ReplayFast.packedGroup 6 0x36ca6c40298bce00a419b909914d2210c8a390cf056606645ab5099a13227e4459929913a942663f690cf2132275294cc9b3244f0ef480851738f5a459e0a092e8a2a716842b3507d8ae641f27f3c6790bf61aac7f3923294531b0451450718f5a21424dbc5f108b222d24cec67d244d0f160cc83c49337037c6f643c5a0e20f0c1e283a9079626dc8a785ad210a454c0ce899b16b226745b38b630fda0cdca4d8a8f10721e5c2a787a10f4620ec36f8af728f62d7c35288090ebe1db42e688bd16ce088419191a116b9454e1d49011136d453e4db83c3078a0ea48a7901116b1453e4db87ed18ab0ea426849b7a0e20f0c1e28c55033a2dcc5d4902b174e41c44dc89b721e70cdc421909098ab0f0c1e283a918aa453c5bb90f316d1453e1e183c5229e44945b3514fa1362dd4892c3370f0a459a879c7f3212d31561e183a9224a315487951258f36416c5bb509f8ea24d443ca507980225142838c19920e241e41e18b75078a0ea484f90f387860f145ac91bd020204648c18a90a13f2d643d2906716ed41e61cb907120f20f1484f8bab20562da284fc3c50752449c8088b66a0f341c43f983c5075241e42688b66a0f316fc4229079117e4a9283cc845253240ac5825071872e0cfe423833e9a3f347c203853c9c8f211c19b914e9a3f160483c4bb7834e06b474081a71d120d348fd4b5790861e141cc87db29ca0ffa5aac20522e6083a5a8c6e31b152d2e1de9124968b382457b4b278ab23ff2546c12f15192c6618c831b15152c1e09791a0951b02142bd831902ad26663be8bb6932f103c77b49958d1e1c0a4c9c31f25f110162028b19132e264c4598b269327265454689930012265c8a98b55225e2c1a4cbc993001226545468b57063e53da4c9c405219e2c62249c12f0f3e2214879874e880b265454682e50aee10145ab854116a20cec4c984930ebe4664a058101081a265c004831922a626624cbc6730b0a0cec0cc8397166605f405a899705060a540768b3d80fa1ee24cbc19907fe0fdc42383a9078653c24c9c40516ae15045a88995151a04bc59e91a129da021418c8101001243b41cb8b3302fa2d144118d1e89272654546867304421f6c84d8b2709260f2c8a9884e892700248769004880b2654546812f23e22cf42028b510afe16e484f4405932a2a348f8831d0f3e15dc0978997132614842d490bf00fe15447c7888520e21d7c3b5861f020214bc7238b27169600241d582f307aa0f641a7828b2286124c2024b4b83320e5c5a54e47932a2a3418e812f20e204047c7875f0716093c00490ed16970ccc97f8b3302fa4c44723499996aa13bc5834995933200249628b27132a53ca4ccc99516320ecc0cb8b07050a0f64a7a831b16ad265686994fb0662162409a8999132a0ea41e38b270fe62c1c9118197031e18e45a594cb01ae045aa7dd0cf00122d5c86983c725922c9a823c5b90236411c2c18197117e18e2a7cc7a5179d454e8a994f7960e49fe1da903ea2a70c6458c88b3164e0ebc3f989e106322c644598b270fe60ebc58385770a824fd45a891571076152c93f828529ee454c8398b45167a343e2078d0ea9ef26644ca80c901b2035c9f6802b167a45fe049858522fd53d618c949b1519477637191dca9e353c459394f3a1362c62a78c7e7202220ec0ce86e515ed53be09a94d8a2871dac3b19142a9db15ec80a54eb8352069c10354e988fa14727cbc5bb1f2d3a862d88ea09507040454154e7877a0ee457c54e583ea0b728a7c785229e0ffaa24c03528913af604280d301d53a862b685349bb33a846ec82731d7941e629e87830b6e482483c54e38a2241faa70c10128f952ee30187170da543c626490f0a93f181c4b85491829a00c4043453f885e14fc28e85150aaa1ca4285545d8c42193491b8fd6a8af068c051805b10a950be46f86f2a7cf1cf442948b5807e22d29e6c0f528b9242680b8908a6bf11c48868096a4e303d4938535b8a5e398a3b7c5ff08b252ec4478893203e23743b785c70c9d4c4602784311fea408203cc72f00f14c3602490b8a367193c8d98086a5030494988526788a2025a8edc6d70daa16fc3fb8f8690cb14bc01f80f510c944de18f83d889870e240dd82a306520db416e87e509854436973842ea1df16143d6832f21dd42ae86581b4810301cc06d400f8102003a0bfc825012e010c0bf507b810a039281bd1150acd35ae2c48d6aa06b1fcc41d44f18b2a13c26b5c34102cd346614283d697d71e6c2ca883897d30a1418d83d897c70dd41eb4bdd831e008401380da978b1e6c4be4bb78fea456a5b2c5bf0f2204942a283a5206e4f9c41484d526ed0e462dd86cf07212c5640284b2902f205c080815102a61eec81a4aad8b6e16924f0c6dd1075277620c84ae921f103c9e6419d955a2fa448787a90f5605845e287970aba06745f585bf13ba27845ee8b6525020ed48ab83d710722edc1b987e50b4a126c1f285eb1f321b2c58a4bdd82c22f14487879717ba2d945e7c3b522492ab60b087b510a205845e2890f0f2e15942ab819d17d64b245db8fcd0ebe46ec55681972155243e0b08bc5121e2fa45e78aad033a2fac428879b259246ec6b58bb697af02140764bcf833a2fac4efc1972081243e48789db832e526a487c7b5033a2fac0b08bc513be276c5568577074a15043c28be30b52) (ReplayFast.packedGroup 6 0x243c0bc92a3004e008448f87b526d204d44a189e5212e24ca4a1d2cf049e2562487cbcf1369169e8448a468a873e3c2a1931687331c6c38c8db501be3bfa0bcc9e302f2169c48c83988b4f278c0bc83990b4e243c9518a3a921f278c0bc83992546278c0bc83990b4e00a42f185e70bba175482589e529f24a0a1ccc5a702c2283c4878943073227b24a1c16113ee169c507890f1082101c29e89fb128627248b9858513e214549834943912a1f942df913e921f058420384090a3243644f885850ce611fa2d3c5a70052243c50f84e98fce13a2487c02902c2169c487904b13a6250a6e1c5850909274e3f38e09259e267a4a1d2cf13a5243e4fb89ed128627ec2b592cf139245cc09c8585127627c4042890e96af0a144bfc3b11a5d250e2038581241a16e48b9893b252627242bb94e08b4f24640b090cf13921e9483383a90b4d246601380210786250a0bcc91b13c624648ae840b0a4e4afc8ae897f1b8622cc0bc8b57229e24fa6e1c19911662d5c49f497f880e370a48cc9e3080e25fc48c8dc3824a370a48cc5bd227e1f948ae80210816149c95f8029004e39c448f80290872457448c915d1cae05e248cc5771232453c4b3812f2342459c18c85211445459e09787a50aa1453e1c28847066e5282738ca5111660e2c4e79011112a459c1d48a1714920a549d7497f93c645742c2914f22e625fc72bc577005216f489f81990fca395c1c78e71033a22545154e71a2ce259a72bc5bd080e102c080816f09c21a6472b91670dc61c4414589cc9caf0674a3e8a2a92ff453c8ae92d302f316f4205852722ba4afc2ea85e327521b4ca1a85dd0df246040bc810112fe10144c18e571ce2201436d51818b7a4eca8aec16122ba43644f891e3127615dc2c28407081245cc4e4812f0ce6121403e815302ae040418c89ed0b7a0e5c8c051e3805205848ae8a03066a47728b3c6e30f4a20da86cc4510a3605845018029004e00844d180db23c643628aec161123225ba8a7c51322e9449e3718e689b8716d49494b5792b24b3c49949e380522d5c013802101b600a40b08a0b13c61b7427649e3a54629ec86889e31b8606649678a329b87370c37889bca097009c010891f81b643420b0c161123e412c89351478f2e20da893d09b219e278a892c5211669440629392aaa1f3146c736509994da1da453c50898ed22942825c91f004e008406d81990052064c1d4915d229d390614583d8923f247c9648e409c8f15fc8ef4e4182c2247c01487f3075e488c4de4e33824a16dc20387910a892f7628d8b2896af034c4de4b27824a43e2534c5b52559299e0cb814694cb05ac87b4a638afe4af24d9c7691445247e0b0802914661e6c3f99459135524662de840708160314a1d45a78042009c4a1439581b606520b0c9b312320e542d38343213605842f185e70ffe247c53041618732433c0b08199224926ce48c83951366433c84d89d29367179c1a185e3100226ca48cc3950b4e0d0c2f185e7143e24644d9c7ff123d246648c85a7127e00a400c80210f0a426c4e6832d22e6161404b8a17010a41f431e83a50fb626cc87a43958052169c1ca87f309d338244d543958052123427483952136294e8678160872b211c25083950a2a06647364a3f8ad6412a1cac5a707320e542f188470bba19b414a87030e810e5642383370942178c2ea86d9072a0a4c0cc83fe944325640428a5087330e647ce90ed1c8d27e67268e331c81250e0cc80db0325247e2de913e923704d4013802116ad246684d85a7123204e44e6491983362f7245bc3af123d169e2d38029116e1fcc1d79223125522de1e58343027252522d3c029116e0ebc2f383430bc620043ff913f0b7215dc2de85a706ea1fb41e587b50802418483387970a961e8c3d0883b2446247c1ea83d70dd20c5c48c891b1286274c3bc848d139e13ac07089f892330f543da840122e6161448c89ad136227e40a68b2b136922de01487f3075e22dc91189c0916f00a41d787f3116e288491189ac944300a42bb83af0fe61ed4200883b244620e448f86ed0dd21e8448c808513f310e483e89d588ba17cc8a249b39082146a45bc5770b0a45cc1d787f3005222dc4a1d09b123e067245bc585080e1024420866d090a01f441c8f9f0f2e055c18b88b6923f1fcc371883a89b3101c20585bd09b100a659389430052288448f84010bc6179c2bb8a6514d216b43f392cf13aa26cc531909714ce1eb4459916713f21ffc2c283af06ea243451f906710760f5ca19876d0eca152c3d186790e12221c89f88ed0b7a192c8448a52a12f0c7c7b849b3805228845328a69259e27543f381412056299c26883b5136540ae2c087ad25d129960148a21254627e49648a67213627543c2832d136644bc532884121752f7609a8bdc964f2c9c4ef8a68964f2c9c533912721a52c9e5938a69253204e44ea4b278b7e434c89f813907521f9484b89d4805340ac01492a314d126262ba8101220100a64c48317164e00a45338a631ee31da49e24b27833240ac59392bc9313066481592d30052299c0cc902b070a4264080817d030216f47b887e70f3651bc149898910713dc6815802914ce06641c29099020206042de8a5314c61da440085e70baa1e542f18a650da21a9428c8f70a13300a4533918514c540ae86789d513f200a48158a6696af))) (q (ReplayFast.packedGroup 6 0x72a15fc62119a633340fc8cd705d6157418b855f038e0c54294852b035a0acc15f82c107020e341c48ca719b24604a408cd511223fe481c81cb04ca33148e6c723052d40e6292806100ba326463d921722ee333c64684ad207145d614e8ccb07da33340fc8cd705d6157418b855f038e0c54294852b039a074400391cd198e0acc1c49175052d473666682eb07760a6a14ecccd05d6157418b855f038e0c542d085290a560dcc1b782b3198e0d1414d829d000e536a8bcd17923830fd466e5179838e0c5c1b985a10a5214ac2ae855f22f2062c1b78315199a0acc1e682eb198e0d145d651798c7a17ec0d98889202e1a6418b83730a5215742cc8553193245e40309245194e435466b82e505d2331c90282c71f321f7c66e8727109545de02185270a56029c8bb5179807a040418b81af06e632648bc82e3248e33728dbc2970402334c8bcc5f506a2335c8bac72719b942e618b9300a12b154c2d2502ba79a21aa4e0c6e5222126f639e851c936b173c2e886fa936314948db49ad9eba3dcc2568db4935716f426f42458df606c412249a3814e06124cfc623294925ee22890b892bf222c495c0330495227e33c92308d7b12b46fd44e98d0209d427445438d0209d404f84e9a4aa25ec10c44c386ce16920bfc851109e1f344174139827226f40bf89c10b5a13a488983a90a8626ac42692c9259e268c4cf895f09860a4419483cd079e3b922a1c4e90052227c28889ad02fe270428789b1027226f48cc89b50a8616e4880417f82fe26ac09c86bc82ff13a4014889f0a2226b40108845078a06642df90d302fe348c042892a8273227c203902b0a7a26d427480290a2226b428789b1081e04e44d594b3259504e601484e92056227c28889ad0a1e26c4203853d136a103c42080190042398c84a899f027224ac04b80851ad142560148407081610243d283b31e9620f40c59094a057270481589ab09d2211c014889f0a2226b400c8021238224ac04b80850332348a815c4e90052227c28889ad0ae6143c4d887e7080e006401092cf133e04e44958097010a050481589b5081e11746b4854d0a961cf48d0883907a234ea44fd1e31356178c2f385dd0baa227c94191750d7b26f496486bca2eb13a42f385d50bc6177444f928322f226c4203853d108245d48e6489fa3c626ac01484090816140c36e87e7122e26f4967883b133e0ea41d78141113e268a8f1c19909d200a4204840b0a061b747368845108e270448b89bca39b26d498389aca3331da49d046bda546268a274c0290816178c20485dd0d7a13a428e86fb0a0513a68cc84e8a38304e4962899f2136268a8ccd47b12bd241e0dd932a8d7b13a41e2890712be0a0c0cc839b0d79241e2748907137a16142038409078a06648f181929ad70f14869490789d244f420380c901d60f14867819900fa434c0c8899f23824e0449545438aea101c1e191fd219e06640c8892b133e15648758543136913a68cc89a3120e26f495184e9138126e606493ec920f35ac8cc89a31356463c4dc858500524a8c4e091cd136216f448351cd8052101c20584090d4a4444a6786dd0c7a142c9c18484a33346644de91cd0b0a463c2038409227a478e064943d01d547368cc89bd1ad7463c4d6913d019203ac9f6807d125604d40cb8d6aa3334b244d544e99356463c89e80c90fce03a427480b527d226d28c7d18f14560a244d5518f85160a144dc518da31e349a040c0a709fa02027f4c5ef0c3621647f4864c91a71ca48d848cf807e234a01ac035119d37ee0208dfa9a3f210468f48658bfa2192512d135144928fe2d58a3e883f180420f51818d0a52ea686c07d1a19459e0cb94caa2bb126ca5548b58bfa22d289ed2a7005113fe2cf84fea24302c49c550d9a53a00a2861c285001116be2d792fc8ef344f43bc48278af2209a844c57b2241412e348936e92030e2448041b78b7e06da800c57723193c0e00893528b271e6c2c940838ae2020a75bc38d284d3a8e09294109ce30494981441f8082107a72bc20702ba0822723c14d010d38262de85b9204137ee30094ae9ba30f141e44c55809e40f426a91cd2171283e2fd8d2693ef0984051926493cb39cc3838e6e93c7430c78449d3815a064a4e4ce67095a39824a1c5fb2465247e2af85a49237246c75b826f1ba1246e13482671bf524667518f0304fe377a46ac28d200207323f1c5f51f0a1f8c9194395876a23520bcc1bb163505867b68f730e0e3dd2014c029123605e40b08395123224ec4f890cf23e22722487c79f025e15421cac91902f2058449d8395121e283c53189fb219e43ac4e4490f921e44d44fd490f8aea52cc8cc439582c205e41ca89fb0ed2283ca59816102f224ec2ba9317219e27221cac75f080e391a014c39502c227b401481790f362f3c4d14395872a16e489f87e502f24af42ac80270042036c62a8194872b05e42f185e70bba17541ca92a1227e1f943cd890f123e250c941491f82f21e6c89f87e5123e26d44a1c3b51071247e89f87e5123d243e0bc83950bce1ed42ea92a10f2a21345118a3b0ed2243c4d5491f82f213a63b4879b2226413c1e6856e872b4a8c0bc80290f360e5451d8bcf13810e560bc84e90ab2009c010911307520e52487c0290bc6177437887031f0513a62de80292546243c50f84e91475243e0bc879b0052) (q (ReplayFast.packedGroup 6 0xfc40718c8c87e331ec0708c9907e2334c1f5838d0a3f1c848d8438d99a631ec019824b1112405c0038cc919ae0f741c643f18066092c0708c991126237444490170bea492c66b8081197a18847e782890c990fb60a781af053a0a7c12a43eb894213246fd8cce87bb09a492a438d83da32f214fc52508a2116466784c727290a76292829c829f334466e829f2972053a1add3f708350ce63ea93c6806b116401a429f829e001c66483f1195505d62cc8184829f001c6648cc5029e05d41668cd882eb33140ba814f074a10120bac14f0bfe001c66481b31112223c81988810596329c01e817502ff0ad4663417599920b2c6538cdd07d6002407a92710e9a4184a3a414f800e332419d8007029e335c664833319ba21443928cd0829f053c66985f51996001c6648333001206cc44988dd11fe223c440888920663374385861b238e192c194833902fe0b4c15d8ca7198e00f40ba80f5080a0dd4a3a810921d606920bfccdd1996149466c829f080a20143b48cd502fe2d3214fc57919ba168428f8599105e05fc544819d025e42fc22a890e82ff1cc466841759002207442c8cd4829f33740038cc90faa053c65e8203066631ec019817519ae09a492a88971116092a0bac71f10a1053e00381ed1991001e0038cbd02ea05fc0a7838d111e22f414f432187ce337214fccab198a0c8414f8c98864303840f78c7a853f332c66283d300e618bc0ed81ef05ca31ec19080e3029a0a7c646414f82fe33140ba8ccb07a606bc0a78253053743b4655414f99560d6c63d817f198a334c2fa81b31126237447f814f05360f062388cd0829f0d6c63d817f198a05d46658cd307a606bc667814f04a243b20a7c007197a06a48bb816f194e0f042288cd1099e053c66e43c182fe33142fa81b311223fe40038cbd035214a429391c7116a335c66c863522110d6e0bf8317035e01f410743278e3a0b0634286fc853f05bc653417f82fe33741ad83170aba154c668873d10a222b4427417fa38232aa0baccab02ea05fc18b855d0abe154c6468039053e31ec1e08cd30426223c45e91fd194e05940a680dd193232ac1f6818b199a0f741608cd90fbe1eec193832507622a7a1eecccd062e15742af8cc706220b9c54783b515490f060bf835b800e07a465e429f82fe001c0f38cbc82ff32ac0ba817e853b114422c8ccf165e334214dc0490a4a2cb489d843319b2128430687bb19aa1c34914864a8487331464680e318f505fe6628c8d01be32641d090ed07a2062c666414f8b3e156c28a93650a39001e14e8525000e18042fd85f5199e3354669903d242e46046464007853a40c4655838d053a001c1748cc70a520b9429582b306b6332c1a1888f07c2053c80c8cc4829f05fc1c685c1199e010464c829d000e0ba4663852905ca14ac159835b1996053c64683e3236e091c66a91790402334a0bfc38d0b82333c0208c9906a2335c14e800705d2331c29482e50a560acc1ad814f191a071c18b81af0b42166463d80e119a232ac66283e30e520a5c123820b02fe3372003c14f191a0e344449033202e0a7418b81af10c6332c14d800718f6017492981cb0c46335c8188c9904ce33141ee82432399001e1008cc5078207340e585c7000e018414f8c99198e06b48bb43c184ce40e214dc1c70aba157c669862121aa494c003806118f632648bb81ad25ba331c14d820706860f02431c863195542e6302911690c70dcc0a78c8d071a223c45e8889202e218c190816f194e42e40a68c7b22ee326403090d50396334c13382011989218e1b9838d0b82333c0208889202e0a742d0859907960f4c6628cdd03163264030835121aa335c6698723209a1a140bf414f871a170466780411122223c45e8881111240cc80b829d035e067c05a9247029e0dcc94c8cd910c60b94655928306e60c8c3dd8cd321da08041284863a48e067c14e838d1122222480b9033111e22042e08ccf0082053c18b81af253214ac2948863198e0acc1a18cd907c215742a9837706fa0f2c1e98801100a331466e8cd50e6608043ef884aa53306bc14e838d1112405c81988910b82333c0209247033e223c440814f10c6331c1b980b5252716641638184a5070f2c1e98cc5031632640308351236e074466b82590c321c74803486385d202d41b985990306218c1288cc507a643b2431c18b1932018410090d519a5053e6658cab00fa100c7fc85290a5605c4653886306b60b041598cd905ca14bc0858109029e001c0e890d50c4e117c45a4863998e002c07a886300c2062c64c5247a3020a728f1c82f100a10122e0c5c1191a478c44988dd0a4a33449238c7b242e11c489d8cd3165a10cc263862119b2173c2e88cd50f76192c38287070df6335a923d175053947f60b88caaa3c70a74024918198f645d606e9039993240c60c58caa8b83224c46e8cd1009e149487884c919a64c9c217862119b211443dd864e871b0e342929030853b149414e889711161704818c6010bf6333c66a903d06ba32322e0c29d112e222c1c6cd27007a00e46538c8d057f05bc655429d999a0bac292829d2066222415f90d503a2334c2e08d27008200cc667921718f50afe292800100ba349c1098c7b0c02334c90b8cce853b3334175829d039a0994662917519550a7614e8ccb199a0bac2e382bf198e0a7c81880070776) (ReplayFast.packedGroup 6 0x27262df908081e7445407981b692134e4484e8f8887f715743478fe087030f0c1c083fa887715ec21d845c91e701a427e88ac919f1c1c92c48bd8bf200ec20d48ad815a036a435ce3b1a42038c6c3486590e22d0c10948638d0209d410c48598b9e49aa3bbc7770eb91d362c084328b970ab43ae45c18b7a42f21f6c5810acd0fae4e48d86878315ac871435785024fb2190c62120a10b9e7188e3e85af3cbc78683571d910b560eb8314859b15d42b58c76859301cc8eb42bf875e0f5215ec5fb291a1ab214ec33b24250a6e1a18fc0829f09a40a7425588e244ea124cca101ba321a121c31f163229fa0e8c30121f906be38d921c833717fc693417f91462d0c125414f8c460732018c2632499001e0038cb3006207ec0a78cab02e2329c0bf8ccf19a6001c65985250aba154c16b82c919b233243ef852f0f7606ec5a7417f800e32cc0188525053500c60a78007196600c41648cc882cb3fe447e88f324521932018c03119a631ec0038cb3029e0c5c16a8ca7029a154c2af81650aba0b5c66c87df0f7606ec545403198f605fc646803101c633120bfc007196631ec18b814f0aba157c2a9824905aa078c15e8ca702ca32f41898cc7029a0ba453f414f829e0afc0bf414f82fe332c0188cc5000e32cc2d08525194e053c0cd83d306ea332415b82d106e233644028cd5049a40f4590852f199d066e0cd800726fa32ca0a7c19b199600c466280071966053c65381af000e32cc15b8cc70b420b4466c8599105e10140bf800703a232ca0d7cca702fe001c6598525207a333c0d782b705a2331c4328cd8835f001c659819b199600c4662855d0abe33241e981af058a331c12a81e1197a0c4c17482431791095665381af0336332c0188cc519920f4c2af855318f605940a68acf0487207466e41af999600c46628cc907a605fc292903d199e066c653855f0aa6336412a852f0bfa2b2416681648337329c0038cb302fe14942af8553066633240d782c519b2090c12a829d199e14bc2fe819b049a0b340b28a86859b05fc0188cc5000e32cc0d3917703f6078464c8cd3197a1eec14f89090ee9066e6538007196606bc1628cd90666090c12a829d199e14bc2d085250b3220bc577819b25c10a760038cb302fe149485884c919a109566648007196614940a68c7b04aa333c14dc3c111e1095666c8007196616842cc8255105e06ec2024255800e32cc0bf814d18f633440a2824d099e07ec4118cd308a21eec467424399b20f2c0bf8ccb000e32cc4028cd5049a0a6a0d7cccb194e0f2c1998cc9198e06bc0d2c2e7068a172c0d241d18a4a219466780c5216105fe0e8817f000e32cc2cc81bb066607840fd818519a632f46648007196615742af855305b20b0c66c87df198e0c4c3dd82e9162d07460188242835f32ac1908ccc82ff00c46628ccb000e32cc0ba82cf029f33241e9937c8063001c65981bb029e31ec0038cb302fe0b64653803103ba07c40fa8cbd1992334c02e8621035e333c22c8e4710d6405c0e882e9058a331a0d7c05d000e32cc16c8ca7006214944788451058a391c8158cc682ff053c0038cb30b4214942ad85990aa633640bf81dd03e207d465e8cc919a617c43dd81af216223c424382d5098e332c8f18cd4835f334c3108c7b00ba001c6598ccf08b2193c475901703a20ba41618cc682ff001c659817f03e233220bfc14f18f6329c0188007196614940a681dd03ea32f4669805d0c4217c43dd94a7199e23c422891b2829f001c0f98cb2800f001c664817f03fa0954653800719920b2c0a781af057e094212ac17f000e33240fe8007199205fc12a8c99007a0a746698cc50496222480b83ed053f18846c04255853e336401e829d19a617d40bf814f000e33240d7855b0aa60954655815d0b823314125889311ba0b340219177201206a422891f9197a492c1f5838d19ae171e38291b08b83001c66481fd02fd09560038cc902fe00f40fe817f000e3324125825507db07ac65e42cd859a09421f4c04927b90a7e01e829d19a617d4693817f000e332414f8ccf07d232f40fe8255853a334c310817f0092222480b814f035e14946628d81193209541e0843284ab175c306917704a90fa60bf800703d633221c6c5f5056b1884326429f829e00f414e8cd30bea349c4488ff9111e2204444901702fe001c66481af0a5e22d422881fd03d6331465e86211b02326414f90090086042407a8cc7056a094214fc007199205fc0f581fd053a06bc72b8caa853b05fc0038203199105fe0bf838d198a001c0ff8cc882ff0e346628c7b0066053c0038cc9035e334c2fa824b112623740bf8451053a334464680dd053e326466a825907d20fb42e0862103ca32f22e0c64b19ba0fc63da873d10a10fb638287070a3613f466b417f99a631ec019824b112623742fa838d198a001c6648cd102fe335c30d864d0c9e1c143da8cdd07e621420bfcc7b071a33140a780071992149c292852b0ab6157c2a9872902fe326406e8c8d07d6147406080bd090a40840f285d724e505fe1c68cc50e52334c63d80330496222480b814f000e33240d7855b0aa613f48d8851b07d6121464684c722ea096466681e5197a017486a82f102fd0e366688c7b071a038464c438d98f60a0c1f883ed19a60e34390845122c10e3663d828307e20fb41c643f198f6)))) (q (q (ReplayFast.packedGroup 6 0x62c33f8f2f04da1bca7f6ce890c0200ec69344a79b4e11540a18f39256a129c77685151336227e0fd91e8894f4ad46d381431d123d0c2568eed0e0a3ce428a80df1bda13f444f8f4488ab050c77692af1b4d050e95a8455028505b67f6841a82874ad4382816d1e863ce439485151e8a19e40f98e89094e3ccc024910d220e40248518291052a07f40a180091e3a42ec12144a7a8ca369a0b6cda7256a05b47a184558e6a3ce20b6c7051e721cec3948f4502da139428a416d8cf23cf430d85ef1aba33cc8f68f331ff63a244a192311fce48bc4448891112616ac253857308aa237c46e86f30c961e6c3f384b10aa2165c07b809d02d947b630d85ef08b2512c7fc91eca5ff027c04d92ff1d9125c63068970a71712b479c84711e654e1e7a285431d554e067a288f31bd94df613e9254a6df0534085536985d643529a9c0e11bd94d4670a816f1cb54cd60718da6a62f029c6f6414385ca01640a181d508963aac03d820103e63cf49e18e88a60f114428a4f198bea3c62313c0dd1b4d019e3138067039d4c0e14f8eaaa5ff0f7c6f652fd80860612974c4fd1f6d4b86797818b1cb549ce79992731b4d4b4e3499452a58716342d252b58a3a3ce27adc5f51eb54abe0718d5ca08716348214883910600c2956c6930ffd4476042857b22394aae5fa8bf90ed22fea953c04301a14a9613c883a8dc71b943718b7ca2130a24884511da23a53b2950d12f16f145260699148a53b0a4c95a42d58f620b527c4c1bb052208220dec1bd1f114a663cf831b0f854a4615190e2a4db00cc043926d22b907264268ef282630724098528786363902941d19b0ce949ce2568f4285eb18f4103413182620bd2938c1870acd0e261c48a29052206ec10e8252a4d70ed45b9525d892a48fc329525b876606727f4c7071fd13e367c694c0a4b3188ca51449f8b3e127a8e8c50323a10a763c4829ca4a718c466748cf874251da1f9c5ef119d0ce61f98338a2bb00cc10948bd895a22f264cc7fb193143c602790f0902f14448ae44938afa124a2bcc579102d476e05e91daa2a34f4c9484205840a50da1ccc71d0731424619d909097d30ed45f4449f8b36127a487c57d121d44de14591368f5f1ec42b087af22a1345e06f8d16a49b0aa487f52479de6037c6f850ad854642b234bc6f5043e1a5a91fc7b127c1487e27d8566a4271bc48d74bd58812102c5ea51fd8dca2dc28fcc7cd1f41478e64092b8a39b0a2c1428ba0a393496c5d442cb85720b2c1b551c190825322818c3b5206146de3d69438a36714140145181876a0ebc5ba517986524e1a855d0ab05b945de3d587a91451438e1c490e2a2eb14bca4949078522241a896c215040d447e3368fb4a21719b42c28fb4979f0cbc85d46ed876a2a4221fc85d11c604c421f85508dd31ba437688e889e30ed43788bcf09e2488a884c6e51e0d1dde3fc87a905561dda1d1c3a3250d43f618c8a54a1e718f480d50e383764a24855d12d05b541867f087dea073442c38a5031875e2dda102c1a9034e0812815c3b507662a3a80cc1d7040d3f063728fbf876a20ea7cec6cd247d3e3614594be9f13173c332932a87a33cbc1e88f1c9e3f0a145824e578522395a72cce031c9e14bc72c4f19a4f206ca20ac41521ed1bf62ed86fc9dcf0404a184ee381a6487a37ec5e10df93a7e85b80d90055395e36086650e9113be18d84ee9c7f0e24a11469789361a5a188c7af0621241e337890682cf39cc1238d88826f04dc0b34e39873a4cd2717c0c901d1360e3868e649737360c63586e51735360e37886e3174133763d28b4a99b3444c136891687eb168c1b643e78b36168c41543e387ce3bb41f18f2e87cf0f9c1fa4c63875a34623b8c3af06ea1dc2630c3310f5a360a62fc0e31c7130be14992ae87eb0fd47734add87662b72604c28703392f56285802897270b141294b638aca156419d866f0fbd2d06264825a95bb0ed45b14a5587660f521c0c381181229546178e2f06ea318c5a08b93225e317c7ce92c918c1295e3d2915694ab0e0460490cf17aa0ee452a905d18c129561c08c09219e2f541dc87a514aa419c6314a5594ae2954879438199ba0e046308e3f185e395c56e886119b22f545f48b929c7f0e046308cdd14ae29544308bd51d3e318c71f91129d3f0f0c1c2929123790e0666e8381185e395ca4d8adc9caf33744308bd507661e942bb906718c6391ea70903a87030cdc66e88b307022f544238c5f21b62e4a66eccdd033230ba66ece47259a22cc6318c6119ba444a723cb9317aa0ef40cc8197185e2b7418c903e9c7f0ef45c9428f851e4aba718c1971cb538be5c98d81876a34623b8c7e709a216b442f90670f421e8c41d94330bee19e43b84cdd876a2e4a66cc3a906c113ae06984ea99af44842614cd58dca4972669d0ab083d33463cf945e999f1d443d94ccd8aaa155c31d4ccb8ff20dc2281c4090816140c0144cc985520db2663c6910e053316020860106a132f61338e9e955b14945564775881e12ca2e4c5c90ee932ce8e48d7299570a0c0708ddc9037173c40d4163851e0fda099c16302664b62653c0d71f4932862ed8fbe93f316eca0942e793f238c417383471c5d3266155875c991b1b3c2dd9416990f434c5484c7b826a3e32597d11f0b492c6678c8ee3079e3c7a121c24316322c5a596d2c30329) (q (ReplayFast.packedGroup 6 0x3a240788f3d020e11448ae85f51126237407088d6820f3a242fa8eed0a3a1c6c7a289711e6651c492588ed111606d2078ce891dda43c479986010e5a14742288699016a48cc99e8dfb111216a47fb80e11bda12d443b84911e8a00c48c48ec8813b00bc04e80f103e63a247a18f3900864ca476485fb0cfa03dc79e810708a211c47998833036a3d1444988dd083d041e07b8f3d0a3a1ca47a2861b00864ca476481e705223aac0639051262d03de39d94e881e300bc04e80f11e723bb40218f4324563ccc2fc93991d9203dc228847d03723cf46f6870d28ba078475540f780864e647648eed1e86147428a889f1bda07ec4fb8f3d114622640f0930281e33d0c7768e89013a00bc07b8f3908a217ec679847108fa3ccc79e8041036a4cf4386888f112615ac44088ff11ba193432885c50c3a187c3558551230a15bc0a480f1020d03de79c8f431dda3a24021851d0a2a139407b81a31bda050c98c88231d92443490682611e662c0457e840f15fd050e28e85151e86010c7768e8909ca03dc3a086f509ea068c67a8253044a050c799842f221a16e404b84c300d606520a1cded1e7a3bb474481b51112405c14f8eab03d633d472d816f02ee24042d240f78e0a48443908f331e8a06d433c888911be49640f78eaa813b00bc04e80f71e8607d479e823f009a4ca40638ec9014e19f46f681dd06423aaa07bc02f013a03dc79c8eed1aba050c228935303733d0c79e85ef1dda1c3402680a7018e08dc764867d03723aac0408f450e82492c30d82630a3223ac272942e83730974310864d11ba22920a1ceed028635720d1d1eb0a3903de7a18f391dda35749a98d5d21e23ccc2fc8403009a029c28f80c71e8a08dc76480f704c6068c33c870907ba188c44b889d202e23a4470887f114e1e8435588e7051a0ebc83340f783c63aaa04ecd5d1e8600bc74485fb013a3bb44a1889311ba03dc22880e11bda06e479e870d24960e347a28eab01023ce20dccf3908a203846f690f11e664cf42b5851f1e8a1c2431e894301c237b4444901719ea0f747f38eab0c5e06e433586730ce2433c0a092831f1a1e5c9f840f79aba00bc04e8f3901ee3bb40a1c51d0a2a47a49a940f7805e3a247768f4312863ce44449017293e3ccc07b933d0a5a147438287211e8a0f747f38eab100219bc0f68e5b02de2c6a07bce891e863ce4017949f1e66250c44988ff111e22042fd851d0e0a1c847a286790d5a103c01980851cb605bc0858e14813b3d0c74485fb1aba33d479c8943013a222444990f1009e237c47f88dd1e7a4ca476480f708a2118c20f8f450e52234c28c8ded09123aac31a8e5b02ee3e8c37d40f79e72441c28e85151e8e1c1439484e51f2a3d14401861b1f26192c13b87b71071027679984031e7217ec6ae8033036a2224448889310da237404e851d08a24cf40a180130182012c70a82c51e7a107c7a288d31fb237b407b8ec8883f1c1c92442c583d207fc7558f1d00ba52420a1cf331e7235742fd81b51126237404e851d08a24cf4448886d1112100c0198f3926523b2428e8451050602d407480f780b6515c043810326a10276382873b0e523cf47a28459249100be04e80f71e66129c6ae8da708a603dc79981432162369c6ae802f250207740f882c48287369c6ae841f08a63a246d381431ab921f606e8dec883f03dc799809d083e129e2388f3888ab0e348e28e90883f107c7a142c5824a11547558f1d058a385443e93cd1e19107e07b8f331b4e027420f80558c2a015470490b1024a061222ac52d1ce2049478e936f1c29107e6ae84531d1235742288f3908de3cf406e8ded11a63d14383922e81ef027407b8451083e129c6d38eed08aa3d0c79c847d1e7a17cc47e8ec9013e037c6f688771e8a00c4451885b249523f623e846b0c1e069c345920f04721b64288871b0b7e4704014809503ee242478e88f90306090c876445588a24e2c2fc88bd1ff205b406f88fd1e72027c6f684551d91129e20f81f301ed107e07b8da7013a11447448601094e3d0c20f8eed1e7211f479e823d1126237406f88d7a49637b47a288778e3646c220fcda7013a03dc2538f431d1233d479c8735083e3b244198f45036a222480b8ff710cf51fc0f38eaa9067234c0f38ded1d5619fe24488890369107e119841f26c505b601d816c894f3a24300803b08a2435c45e445588fa23cc79e83f31e8903de6d38d5d01ee114e0718eec81ef33d407b84530482183c79c8735265a1b542df900a88a703dc6ae8da7007602742288f43095a22f446b887701ba02ec6f6809f1e72396c76488d3031607741168f451e5e3aac13e8afe81ef35746d3809d08a23a2407b8f430287050c79c441fa0c60fba0a1d2ff02863cf48ae88891fee03746f688d307be396c7a28ec903161a0479782770431050e39a8603232e3b2406e85191bda13f40f4938681ef1af4744409d9b4e050c7768455013a3ccc89d804925ce037c8048dec813b11540a18eed1b4e027402380df1bda38c4804409da56a1c142538da702863bb474486011fda2224448889311162d0c46f88751ff223744548f390e5a1c6c28a8f3d1e8a139430d924b0c96114c2b980df1bda33cc72d809d0b56129405b818b1e5e09b414692c90f3620cc2a8859701ee219a04ec03b01be37b467980bb083e027405085a90b2e) (ReplayFast.packedGroup 6 0x1224444894302c9041e07b8ec903ea3a240ff8f1d02ca48cc444901700ba396c0c58f2f04e20bac0e540f78d220682078c067005e128407b810703e635740d18f3d044e3aac0788da701ba37b41ef94cd006a088a113c06703ba041a0d1c06703ea041e74480f7005e12840d18f3d0bea041c76480f11b4e05660dc91a92459041e74481a3020e03dc7448f3d005e12848c481591b4e026401c88650175068e74480f700ce00bc0d18ec91e8a08040f48d5d1d5653342a192551b4e225c26a888b036a3cca0d1c0670402068a111cf330433131c79c421796864ed20d1c0f700ce0f7c6f68d5d0c4e03dc078802e820f03dc7a28067005e128412382331b4e3b2497f8681037221c44378b431fee0864a6681e9047a3cf207bcf4300ce041c79e81a301ee073e0f98d5c81ef068c7a2802f09420fcc47d88d111ee405c0338cf528923ccc0e78eab1f9e491479c94cd04fa37b425c84c5045a03dc79741cf83ba019a0d1cf45005e12841f988fb168623dc7fb901700ce3a248ae8d5d0346219c76441b980723f720d1c02f09420fcc47d8b431d1245746ae885b11ee405c38381ab03463aac1c68e91141e49140da84511b4e00f46f68f33015238540348407022e428a0d1ce8922ba35740f38066834308c4113410780ce07d40338f43020e05961008d5c820f3a242fd8f45020e02747554107a466222480b9255248a09f49708dec813b07a4033cf3900ce041c04e802f099e369c2638f3300763bb425081651e8a1c6c0fd8f3d0be60684764809f017605b4438845111320784755829f22c237b20d0c09d02ca3d14033802f099e369c0dc8eec82cb019c083809d005e133c6d384c71e6600ec26584bb1dda128467a81431d9208e40fb81a30986088c4cd4143813e220c05d410780ce00bc2678da7098e3ccc083887116863fb2083c1071e8a019c01784cf1b4e131c799803b013a3bb425080df017637b404f88f31d91041e033802f099e3a246d384c71e6600ec04e8eed0942041c79e870b047a186c44488911116405c43a88a901be02ec6f680051cb6062c797826d039e0a3475581eb07a1041e033802f099e369c2638f330076027477684a11fda2224448901710ea037c05d8ded000a396c0c58f2f04da07bc9218eaa80cf3ce47a181431e7a17bc776870d00ce027401784a102ca369c0d08f4503c23aac31081071d9206e6479899a83433d0c017809d00ce050c7768f3d0e1a128433c861b07e623dc80b8ff711be07847558269053e51fc92c81cf1bda3b242728059115905967a18f3d094213240b285ef1dda1c3425081e11d5618840838ec9046e085a0b2cf331e863cf47768f4503c23aac13481a10c3619e420185ef0e1a0fcc47b88fb11fe405c46d885b115e053c3f7864b051a0ecc268414380ce07ec04e406780ce3ce2083c67d04ba45ec45240679e863bb4744802f0942019c6d3825b0072041c75581431e7a1c3411e9231112219e433e88751e8a3b2405d80991fb1041e01c8eed0bf6027401784a1141e22244498ff711fe2674083414383de0272083c0df290e4e0476440679e863bb474485fb013a00bc25084c91e6601040338f3d0e1a283c669889311fe237491486b10d5a192c2d8867b26e5019e74480411e863bb42fd8cf30c7a07bc7558a0f1bf6334c44488930ada405c7fb88ff290e3d140a18ec904ba49940338203000a041c78e414380fa23cc6f6826700ce117a04ec09d1aba3bb479c802f099e4cd204ecd5d1dda027499a40f78986088a04ecf391e8602746ae8eed005e12842648f330bf203dc79e870d28e20594a2440f79dda3d0c07b8f450e4218a40a141a39dda0f441fc80088287133467a80e11bda13f47d741079112405c0e582ef05da154207bc4c91e6617e4250948711ee23ec80b88d107ba512475581e31e7902766ae8eed005e027499a80f1899e3ce204ecd5d1dda4cd479c802f09423bb47a18e890bf635740198a0f112623fca438f4511223fe44448ff709923ccc20d944908a23cf404e80f122c237b44fb82171d9103c6062802e813b1c1439086ad0cf23d1203cc073115900be017809d00f203c407b81f31d1103de79c80f1048e01e402180c7014e37b49948ec919ea1cd407b810726423cf49048f3303ce010475586211eb63f5a078c07901e209340fd8f3d03c23aac3078eed008633d49cc80c71d92029c8ed825d1bda1c1414f889d11963ce40fd8f3d0c1e48ac0a18f331e8a17cc7c9945d09ca4c1a078c07901e23ce2000c5f50c420e3447588ed202e222c0e780011a4d03c67448eed00861a6405a81b92632031c7648099014e03c46f68f4504c21c6c187851d0dae482422881a283731a6405a823b1d9203c47a2871b236214746f6845108e2098405181a39e66464c99e8dfb111216a47fb82190d0612d2078c0f11e7a17d40d1845108e2492c79988ed1116464a0d1c26301e23cf43858515261a13947998f93274a464a078c72d29d101e667a80f100f201343078f39020f091c39a91db018d01e679c8e8901e2091c39a851910b2401c6ae93210b7e01e479e8247020e182c9048f4710563ccc2d1930f014e031c0258e152902432c4db4107a64216fc1238cf520161b5203cc24719ea402c03c40f1820e03c20a1c71b061d041e026824d1dda357406380a726a503c679c8d5d1dda))) (q (q (ReplayFast.packedGroup 6 0x16a41c050d780be302a866d1ff1e1d40162828507089206c27fecef31ac2038c6d64b41898e2d02328cdb9100a36f21c1c19925e23ff42b1855f0ab240141c183c327a60e2c81b80bd0ca142ae9e994aca0c71d7c8314905872e0b8c482825299930e5c6645063808e418602282e2a0a306b40d38612a05f1fbc3f890a8a01310643b5940a8f131e2417150038dca45a27f6c3c727a53f765bc90db17793f6637d85029faf21447ba44ed86220afa069c0d309d93ede14180e89f5f034c0744f9584da03a27c9cf51068e3b52786c1ad034e0b7271cc8451c713af63838efc9d2306b42eb81a70bd21e5416e4e319a4638f40718d8889db1bc42764dd983760b8216ac32905a9375e19d81bb0f0a0e8c63087590441375619d82e29b9b0cec9454d93878e364a6d9c78506761fd43fb8c61102207048304d93872e44aa188c2a706211d9e1cb87618ba2071436082248dd31d9c3b086e89b0b04049844d178bb61784995872b044933ce3af8cd382020b8a65ec04926bd31861cb920698bf0e5c96c4b2fa696095258dc6b123a52bfe35891d495cb0e5c87a46978ffa1a5a4fbc39726b10be61cb82f892230e5c48849b7872e520a170c39705c10b7e1cb82de85c70e5c17142dd872e0b7216dc39705b526761cb9300852b0a5400445c386362c1a099c5c3026505e61cb817890d30e5c43449078676241a309c397215506961e681a4857f0afc309438b87164542437c39726e9216615f92c09057326440887de8f4f436c55345f781920e1c9b343fd961244bc57b43a5872e0fdc1fe833710910e8666a91c8872f0e9415fc859071620ac15f83730742360457c42bf857e20ac1d78373074236048898b04857f276c1d0839700120dcc1d782bf25923c7c1eb42bf872e00241d787ed0b5a1e9c1b98541057e217c1eb83170ebe50cc2fb899d0aee22548338b130f2e153c2a590cd161a53b4042886e933b404453f45f78bee1d7c18b87b50e0a1eb486682850cde46dc53e8b0112ba256c57e856920ce1d94042854b0f4620ec22f867922890ee61dc83bb151d1e9e42c899d136e0e841c58397109e1e9c57290d313ee0ea457f911318351e9e1cb884f133a0e2c1d089b70f4e27dc5918affa5922d4a4fbcbf7188a444c1dd8b808f4f0cb42a0839707160e841b987a70f5a1f9c5658c3f209e1d7c3ee87db0b0a18f46138085203526de3f3837307420e2c1cb89f7136d2b961b98c610ebe217a4fbc009075e4ee24dbc0091f822be24cec82b133a0e841c592cf161126764ce909b0339267641583af06e64ee24b8c33b0f1244ca3d3c3cb16462c0c1d690c307ad10fe47187a7087d250e2b59256922706ac8b6819492131dec8ad48fd810a45d4a7648278a4216c42cb4579810a15e441348df9b32237c78248fb810a2bd247bccfb1a0e12b464b48e99a2e3442473cd691a2212b46bb48df895a3bda46bce0726b639da469c57b1a1d2346206911c9197380406f8f08915f037c6fb48a785123af2452c3292159227e8899011178d20ce2d8883290570e5c415489d80820d42441c5a50aba1f7a43fd1d7040d21f60718da890ef346c62f8d8490df14bc22e486782824b7474f818e90cb17642ed87fe90b71bc4572485987421012419c5b3070120ae1d08008904716c49b948039bea1ede06e8db28ebb364c06e8dd68e3b1a1427e890a876f1a141db46d9817a05bc8e546d78c1e093436c43ef8356064c0c783ef07911a0e6d186831dd11b5609d818e8d63102420591b28d5b13dc890468d8b7e4a7a341c0df1bd119f62de81848cf716fc0c24651833205f2317c0bf022e2cca313c23724e9187e2b293fa8c3b48dc86a45c584e2062c796456d88a2147228fc4891112250a266c06b1225097612e8dd88997167481743078b3a0c1a253c68d0df5031e05380c7009646f2248c5f524f245721f6c52507d9114e34782ec883f4cbc40d870287f3026c0b643f38c5206c215bc2b70eb90fbe10e911487c718a4318915e864343ec1c7822a861f44540c742efa22a0652176c177276200d212ec2ed1baa09746e642ed84c232f2162c2070c6a4caa14bc3690eb60aca139d2a7041d09a6237843284770cbc40f422789ee130ca29422381c6369210ccff728fd073e1ee82692005068e796818b1ca903c61349242813b11442184067a38a492a01ac1770b4900be04e802f043200bc250806701e202740e7824103e6357438e860f0d0a1b4c0fa8f3d03ba3aac67a85bb03463b241418f33006a09c414b83e31cb5073e7448f39013a03c4033802f094233d426384cf09963ccc6d381a31d9206e48d481b483471a1438e823307de2cbc3fc89b50da502761118067039e3ce404e8f3d005e019c0788f430346369c43e8067042e03c2111ce89005e019c0788f43013a3cf40d18da700721284748889110ea02ec04d8ded042e3ce20d1c1a31d12073c0d18e8903ba3aac79c80f71d9212842648f33006a09cc6f682178e52537a0d1c2171aba079c755862101ee3b2433e90511bda01a40d1848e842f12848ae88911ff2512479984c91e71041e314872303610276033809d03ea3a2204ec02f00ce03c404e8eab020e369c31487231e86128401c8e91112221d40dc80bb1d92026c7db8ded034713f479c4107820e3d0a0b2c041042d041e0fa8e8901ee3b242fd81071bda) (ReplayFast.packedGroup 6 0x500c9dc8375080a1e14110833716190de684d80c700124b2458b833b0fe60ebc41c87a10f46152c3cb896712c225944b1883b0ad616a43828661080a0dd49d6880f0ef21db433c8b0d228a408a19fcd93018e002419f808315022c9418f8af9076a0dce86183d88107031c00492c91516031c00483af0fe620e43d087a30a9620ec36e92c9131e262c4c689911f3e4fd45828f1f14ae44bc6c086eb07b22d4c1ba8083062e101459d867120e6205c22191f511f204840df939105c50cfe6c980c7001252d46c987ad065a050496e80c700120a54540896912da2be486180d3163e0ccc59191c1080a1f9c833883b1f3e152c3d187a10dba1bac0418b1d0b0a41cc28890b3031633da041c56b01050cce1cb86e5072a1c4441d84050d321f942df9250852b0cb41cb80c700121fcc41d8f9f1072152c3d187a106660a5414593b90dca0dd42028785045e2bf419bd4ed17ae040405a867a852b15ac0638009052a2c0c4c38985218636043758375080a1e14117808316710a563f985a9018e002414a91c1080a0dd49d68d81101e1db457e895b12ba19e444388fd12050cce4938a7d225e360454483750cc21012041d3ed010a020ca7680cb019e11740818414852b43bc117875f275a210420240c7879643b406341998b524582063d0cf018e0a5420292a303310a5606392c5052a489c53e8295244e031c1e1819301920e148758139160a0cdc1c583f702fa0a0c813429592ce031c0cc8333161a031c1c2856b0b5210143f38295033a0f0c1d29131162e0cdc19f86db101204049db91ab0b7a2c3a19fc5a90ad644c458b858505061d7c1b9879716421f7c726863d10690a5606383cb229e2c5c14a833e86e7400c57b40c786e60ccc1bc87a5078a2c8c58e83fd163e1444a739067107a101436e839f25664fbc0638f9a87fb1e945a58af8878b426c1bcc373033a2c243f98333161a14b457b91570776488c3cd883b16222c5c36e8511108e1614336911f27de1cfc1f4882086e70ff41b984050f4a539c8334373a13625ac4b785bf073e436c8fb91bd078a4f02199c373219e0ccc1fe90db21362be21b9d0cf06660dcc1bc83c321b64b140c98289137229fa1bcc3c310021c14962819314fa032404280eb05060e921b9d0cf0b520ccc2b58405251e40ec08085350ebe272434c8373078a436c372870f162d0dce1c2840525661d7c4e487f924f90cfe3cd8d6b062e15ba199c33f14a60f2c1cb829506660ffc6b5884508090cfe52988cd108e16a419f833321760dcc1cf875f06f21012466ca530796233458b909b052a0ccc592839722bd35ae3f391132792208a529cdd10202294c3d28ded15124b146b59157164537b6529856b025e40526e8ca53237a10149138b029a330e5c0be4b4fa10a03320ccc3c303320e2c8de4b4d867619a488d4b479c0220146fe46c390821b0c95b482b867620aa590c75f100a40e2461c577202204bc18c90fd289e426c1ec815706fa230c1ee4b139bda062c7974983824a260c3af8b271fea10346c98b130011260e092800913062c9c7fa840d1b262c4e5438a81163a0c7c580c08508752a1e9648008930700243c884051b2615d42d6890d20ae2a02066c0cd1306364c58949839642065c543898300120c641d983d921862c02590c0cd10c22c4c4c1800916020ec43d28b21150e15dc8338e4708092c864c1800913b62fa45a74983819a260c0cc90cf07862c4c1c5903b22c61012066cb21019a0024867909b1625033606683ad1601033658080cd150e2d1c1ba84050796430c1ec831f169e47048978b4c968f34645804981a0821012066c0cd0012434c1d494ef0192065c4c189811ba22d1c8b380d71602045c86193bd20de0f626e8c0cd001253bc06484f1160137261418dd11ed11e36062941a8b6f16dc3c6411b82364b1a6e3c1ab230d09fe13f8e7904f2371a13fc27f04ea372275ec7071ed938e6a2d8f749bcb3be475e8efa9ba31c2c7b74d9f9bca037c6cf4d1783ae4d1a5a4c49709bd295e5a48b0490b716b48a048438b36060a3bad08b0a150e7642d8a9c87071684316909c82c706640b1428fa03a31820b1c163051e0e74199884326c1058e147839d066638e495991bd0706058c3ba8d1714a6295c60d4d17851e0e7495991bd066638e41c181630eea433c68b477582721dd268bd12f21b62ee20b1d47b07961e6c0b1805f21ae455c5ca4163a19e345c6e881629a2f1e6c0b183a922e10e0e9518382851f433c1474cd3858e184a47ac0c111e92a0e2de8a82985f334ca764a83a70a46123bac3c513764f021cdc77515062caa147cd1707360ccc1478199253a06748bd8b69185e44bc5dd517b9a2e0e6c199828f03324a740ce947b185e464c8bd89c1851227028c9cbb1225e2d7a8bac08513ab275422f485d820a040c42e4d17851e0e6c1998d1703324a748ba917b878a058a8bac7a5077a058c1e1917120b6307268bc39b0f4a066483383a902c530be1e1816291d328fc6798b2a82c70ccc0b14849a7360a4e47480e101c635fa147d08503320e6c199828f052630bc1fb83c30ece06ec68b8859222e3182147c33310920a3a8b0c6a51011457e1e183f6a087410c1154137811204da8a8c4491f4944ce17180fb05b944ae8958563032944ae7d282eea21b26d428550fb9dbe0d3476050f58b56)) (q (ReplayFast.packedGroup 6 0x4fe40c243c58196101c2818bd50a3a0324075807d0ce61ee21cfc4070e2a1c4431e86dd0a062f549c1947286e703141b0432380120884191812d0a82288c145837286470884065839f064615041c0439f880e14f42df8a2322e644fc4ec87e511290c8e191854114e10c8e0658221080e1a942a08a2305161c54388863d0dba2f5406480eb167a0dca096c029080e102c2de80c52329032e2c285810ad2002411087b508020e7c48e8a2b1446285c04283c50b7a03141cb8185020244740a88153082e04ac097812d064622e409c8855019645921e2c5850442285c4ed80190042025c2c0840728da4a346b1439f93b600640108585012e1604203839f14da292404283c528da3f5452c43c58b0a0e7c52485570012101c2de80c5191a29e41cb8185020252dc0ce88a50272280c1d2c37518c50e7e2c28009080e0e7c1d280c5191a29441e1c39502710e962f185dd28da3f621cfc58513b600640108097001202141cf946d1ae61f3c3eb8ae4873f03141b086990717021414580290816102407580c927fa142a1b9c02908161024523808501d6032428586b117ae1b7428e80b50e221a641b0c5bd28690cfe1cb825686670e5c9544295874e002212bc257001109663c294a88487463c110c163001106fe12c800882fb15d4150411b8cba23e2066d0b1264e0b8a041c5b9072e4b42004c083019a16e40be81bf00120e5c2a0811b1516260c53f83b32022101411492c9150106fe0418b4e82fb020c06685b9072e150484281250012061405a817d1316263c0df8b250ee2101489a8b3b1e3e2f5a0dfc083019a421400485411b2608a458b92cf080905f604180cd210a00240928577028a0c7c4c1824f20aa1d7c5938ff5081a2c0458640c7872e4d32041c33f01062184063800904420e140be896707162bdc1d4896302021b6c3af8113024206fc86180d307b22c4412191f50666063c5b1819c84430cfc0418861037e0d0c110417d867e0e5c0be80b5010640ec2028b3310c206fc06380090ad616a49678a7f161e425c58b82950b0a0d847038e030db614cc4278805081a4a6c88f8b1086c3020c19f903b080a031c004856b0b524b3c43081bf14fe425c58b8397166605f405a82950b0a2c3c3f38361033214c40ce840d223e2d14588436190c20e5c599903b080a05f405a8b0f0a5a1d7c29784b3100a39648588dd4852b2c3c2968b0d25de103c51f8b151c9d06fe19f8361075206fc8209113080906fe19f8981067e020c43089db160a489c58b4083837e0dcc4c8898d010604d40638009052a0ebc3f9833f10762c1452b8d8122ce42dc1ba811707490dce14a80c7150d0cde1cb8e5a81070a540df80c70012426c9648083162d0a560df833f018e0024592829515020e1418f8b090282064457c83a906e50a560df8b250f360cfc1b083a920ce26020dfc9db073e06fc14a8a7d225e2a220dfc0c700120ebc3f9883b0dba0f0c0df4295872e15ac2d480c700120ebc3f98f9f067e0f14202903b0202055418b9051052a0cda1e2c80106ea213c72d43c3881600a45ea892729c6032409c93bd010a25e21d2d03b080906fe1cb8705018e00241d7856b0b521fcc41c87a30a961e5c41d909b0f6a0cfc296833b238219bc828840506ea4eb41eb880f0ef2394c3af876d0c962d8c47588ed202e222c470814f0366521c7148e2303c206fc4788d1d1cb2393c0708459022636fc8828e9f166d0e7e19f80c7001225bc4ed8a81070a2c243d68141031e064457c80c9075213c458f90c3065a4fd419993ed10ce2c8c8bf8b1c867f065c19f43798b7e4e4c9bf8f98867f0cfc1bc839f0443088453f80c700120ecc2b58a81259e10141c985bf0f4a20f444a87ef0fe2249449083a50f0a47047cc8a890d320a2c37093b90e2a0df432290a8874b24944908a7f04862a2c1ea92990c8e0df432090a8844329fc0638009076615ac3d2883d112a1fbc3f892cf124a2484542822104862a2c94c83a50f8108865408405072616fc4918927124a2484063800906761e148e0877704423e64544855d0f561b849dc900b0bd60df42f690a8873f0cfc0638009070a0de4584839f07862c3404294ed165605442a78b0f04862bdc0638009076a430c0698333277a20f4588940103390f0e2b585a9067e0de40638009070a2c241cf8533081a1b6c3af896712c60f0c0b983c50676443c2c28673044201f404687db0aca15742b091d708fe2bdca5c83b52186034c19993bd169a2c440ce80c907f641ca1e2c56b0b5214cc20680c700121b6c3af8385162e090c3cd909725ea0544202863d00fa3f342418eb710a10f0e0638009070a0f1458b879b07850f161cf80c700121b6c3af8385067608843cb83c2873f031c00483850ad616a41e287970f362c5c19d839f161a08842c286730ebe1e143f08531109e10347da8b1101a62bda1cfc3c50a9604040638009070a15ac042845d081e2c3c2de8fb1016a0e7a1e2c101018e00241c283c3a0ea0f0a0e0c1c10f110f0e1cb80c700120e1441c883d20ce1fc420285bf272602d41cf8b0d07861e148e0833b04423e64171855d0d6e402c9cf43c392c2259458b824325ea46ec1d2ce410c36450a1cfcbd721862bda1c2c3b30f4a230c41e4379867e0cde84d80c7001229fc1cb87f3075e20e43cb92c9162e3e7c19d8379033a) (ReplayFast.packedGroup 6 0x138a202c0191f55100600c8fac87ff00647c843fd803217aa015c01900550fee10a8312816700642b39037030e02ca1fbc5890fbd030e05f80c30787006488a8190864f18d419343a7996e16921c5c7ad07910d86362800884ef469400441438726050a129c735037d05c60b8816f048712dc004416384a600220a1c7f924f504e69768008819752a400440298b9e4782013c59d2385008600c81ab22d900660a181630052101c11080191476483495e85b912b215fc18f8a512342153c98591ba803304e40b192fb0b5a00a42dc913f0fca006495e857f0aae101c906822102c6178c0138a17127e47c44e680090522049419488a5037608ac48240198052101c90685d5048608840b18029019617744298277257a15fc00c86750a3a29449a48a78803300a40658407003217742ea80210afe025c33a851d1eda3d746b9850308b21b7451e8a490516444213bc0cb0442214c2ea82430bc61b440148a3b143e28ac8638a630a39090e110816307ee090c06283610d320e9c13b93e3145509de09c827707150e9e1108029257a04e42bf8a1704ee29421c5c3f700524af42bf85b514d2058c4ac8a51231629e213bd2fb02c503160628008844f088442641638196050c53d8029080e483495e89550afe08841e18a32828738cc014412d8d8e0022014c163019600a42058221025a050c51d8a331446287c3b48a3f142e089c13b94e2844f058c11081431476032c5198a230ed204b450f85e70baa1e542f186d110a63f8c5154143827204b40b18029080e102c2048227071629c453082850286142c358936508e61ca44cb8a508287058c1c58143050a032407480b506e6256418f907687174bec0a14373832e0cca13bc6dd122d089e2f185dd0df6050c0b18227178a29e2113c0cb02c608840a188530baa04b42f186d10bce1e548c78227072a29b2113c4070ed23d9c7c08227072a2962113cbd5019212b407441438196058c53d8143072a29d20a1c0cb14de04b452e816314f6179c2ea87950052102c004828502862f54a7180c9149a2cac9f6810113ee25520a1c6dd0fce3efa096c3f70bc617540b183730da61a6425080cb0032102c2de80c5025a2ca40a18227071629d2113c5e7019617540b187950bba19d411088531efa36f41138a2b14f229b452493bf1d424e5c5014227880e3d9c2f98649142e05b46fd828b013e3a74784822d1db5050e2ea85dd019619d4110816310a600a420385e30a4e09dc1cb838b074e169c79e8f611b6e00ec38a870f0dba050c5ea8ed7044e3d4c1e789b314750e2e06581630442179c2ea8795146629341c58955023227da1b9c37300110fde01483c5a74e00221d3c1630c92169a13bc1630196426453a4275816a0cca0b1c275016a00240b180cb0052102c2048139074e0a141e283fb07ee09da1fdc163074e0a140658029081610247de83f790a238bc9b243a78b7e44fc3f292a3019628cc4f6879b22a909de95185e3004e08ac09c83a702c616fc89f80cb080e05bc13b82851dda0fdc5378a0b13c643ec40c8b9287ef16fc89f87e507970ed426843c584ea02d40048283052238bc89e4277819628cc25889ec84eb00241d381630b7e44fc9518801080e178c2ee92b326ee0f141e586c510320fdc09c86fb227a463c0c583fb048209dc7658f571e963d6474582751d5a07940f381e91e4235847a987bb0edd09de20382771b2a3b3c7648edb1cfa0d742fe888f23220f841d6837c84ef032c13b82711f063d1475d834703ca07a47e88a0a87f73b0478382771de50fde95185e3004e08aa1eac8cb1b790f2e2f1802710520b6411581be878b058c06585e3004e214440a822b293a1cf43938502873f0e5c33d4323872e4aca131c7f313c1032e131880104420c8c2bb80cb073e0f1450b8139244e27348b98581144622cc88089ed0b7a455c50f854b1a1d0f1613180cb073e0c8c1e1d2cf0fce04e41428d81076a0dd4833883b0f2e1b745ea80c927da273c45289f084c7276c00c802101960e7c04b8029080e098c7cb850f1442140c80984d884c71504065826323822982131c2630646276c00c802101960e7c04b85e3004e0f0c5238a710b7e4a8c0428841227e27ec11581391a6e1f941d792a527790f0e131832313b6006401080cb073e025c20383c3010a103c6b18d69137a34ec14281388787032c1cf91c114a10e7e01484072215098e1918577019608844ed84070bc6009c51d853d21b204e45118a1f0b7e4a8c89f89ed04561f941dd82630dba20fc2a587a5139a45cc2c28d0f142d098e01484070032102c0108bd529c6032404b8a17010a103c9f68d3304c6359a191c9db044224fc09c8323073e25643f388b3112a24ca1cfc959074a24ea191d1c10197276c065894d06464a8c49d912f02710c8e06589db044225344ac83c3127d032e110918f0646088451580cb027225fc8b9819c8647032c00489db0032177401083230ae216a41e2869904860e7c38a85bd018a04b431e8097072e0cec0dd81850416184c16391b703b50f16004822106e6463c1cfc32300120e7c1e286dd0e2617bc1e580ed01d6032404d86b10a3a11441fb816d07a90fde25683d5a8164b2c3af81011b990f2e19183c50dba1c4c31e839f01960024203807d010a1ee4a398a3d0d621a940648a5101d216fc1d380b5095a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20ba26bc1772016135c1764a9d90261ffa545d37706d91f663f082d30fb12a2639d873d0fb52a1e2f985f10bde3d8a3ddcf810f763de2542c22515031a44342816294ff03142704a7d872e3b2253dc3971dd929662df92b309c606020afc0a714b2057c53cc0690055179e3c28f0d0bcd29d6348874094e306ec4744a6f995233a40a68c8a94db2f2418e8ace94d302f40154175872e05d20c2c3970309298e65d85a494c33a0c74e87bb1d2d297618287b28a0f141428384490e4e1bea4e9c19113a61772511c55f0ab614ac511462f8aaa156403d41838b7a18bc0c1425384a6094252cc0430096057a52bc73b0e5a096a529c3cd1ddd29461d983d8949b1d7c4b04a498aee51f22d3d0bd205a169a523d121239e058a379c6a50cf21a9c97b86f2936710dc28442af82820f1c868836f06da01a415786d290233c34408480f9e1a203a3b0c2910ec106f614881bc8f1b19744d94295852a1e3250fc75b143d27860d489e08f5f06ac3d746978d6a1a5a0e0c33b038128f60d6875507f920a61cb882888a705dc22943ef84420fba4aec32912b91ace06086b2871300941c44133872e04ca4f6c3cf1dfd20b637b89ec8bd717ac20a882c945328a41284a3ba24222aa519c59d06e128ae06c86be94531ccc0df4a2380f600aa510c0c5025a137250fc3692559285e6ae8d7b100a35da505cd9f1dc1280e034802093f738ec6e080e11a4127e606081c304b527de06c89f0916b432c45a4825904a4bf404b46bf8242044c01545a7892a1afc2d349f18226048401049ed8892196447c49e1814e01cc01549d98e92127c3a047af8c521eba4e7c7bb0e292736151880a93931e146ea43f78f5a0fda4dccf730e123dd24d9c32f2031265e3ad87fe932313eca5e84450a29263e71d8d8701be3702203c5b9080d0446088802a880f16042038ff2931b03fc015412382461494204898b861e01d435843938ff20e4c1b742b58bde0ad24c3ccab1bba03746cb48118aa614a44084985a49a0a941e449839bca37243868f689303191c1f6494b8c760ff24a4c3970305251e1cb8cec8187030ca6e439d872e395212cc22115960e7455e8a9d1f72260457992cd033a08845658be915e21e9457983b5157a25244a5894704521ddc4bc825915d61a641ff8adf21ea186441e889507ae1bac2ca87ef06fa12bc462841911c526061108acb153a0ed41ce8abd22262bc44599227033914ce34c8978873b08845658533213606749fa83af0fe620ec36e92c915e21eb40a08949153a0e741d28af30b7e233c387930f23a2167c279946d0acd14ce1108acb075e14cc575896d0a822bcc8898af08a670e5c1108acb0ad616a406288cb02021b6c2998a9d0ebe10341d2892315e525e61cb85bf0f0a3e624b7c075005525b65b2854110a120ae3d487ab082a0ffc417402f872e00ba02fcc3100be311240bc3930b7e065c963882b2565002640b80089017202c004425984b200222dbc5b70011006600c80088ef31de400447618ec200220dec1bd001125ae5a0800892d34c5400446d98db200224b3cdd900111d9e3b3800892cb375c00446b38d6600221f7c3ef00110c8619080088d2f1a5c00449639f1200224b0cff100112576948800892b727dc0044389871200224acce3f0011241e48380088ca7194c004464b8c9600224aad17900110e8e1d1800882cf059c004494d9cae002249fd1b50011233e467800892774eac0044933991a0022493d39d00110916122800882f305e400446418c820022112c22500112496846800892474294004439187220022490d3a900112476a308008922750a4004438f871e0022482cea30011240e9f9800892034f5c00448fd92020022293c527001123d6975800891c34bc400448cda5120022465d2150011230e8d3800891733f2400443ff87fe002235dc6bb00111ae635c8008849b09340044241848200220e1c1c3001108de11b8008847f08fc0044247848e0022060c0c1001108e611c8008845b08b4004423384660022118c2310011087e10f8008817b02f400441bb8376002235ac6b500110a46148800884b7096c00446cd8d9a0022365c6cb00111b063608008838b0714004425184a2002210ec21d0011219e871800890ab27e400446cf8d9e0022423c48b0b46423c25a433d835a069c08c833d05b5178629485e10fea0bb2422c0090f0a0cb49ce483f8602082a41ac6f11cd120ae163918919951e363c6800890430e5c0c048178b7e4f3a408c4b7101f191c3ef4219a02e0862405c1bb06520b6a3f8c52f1e8105ee0bd85a48f8305343dcd277010d1ebe34883fc8033006447a438380320e0a3bcc0191b8d1cfe00c912a8e1f00648fa46d9803242aa369c01912251b1e00c8db28d8b006441546b78032219a359c0190db118be00c862e87df00641f746b1803240da187c019061d0bbe00c82ee8cf700648f1467580321eba1c4c0190711198600c925c8ca700648bb464b80323e72079c01901e5191e00c8fe08c83006451445eb80321aca2f3c0192121178e00c93908bbb006488a45d580325262102c019040916d600c90248b4f00649f5452780324d52281c01922f9138e00c93c0836f00640db44d98032202a25bc019102112ce00c8652882b006484e440b8032320208bc019022d0f9600c83e4881300647ed44078032) (q (ReplayFast.packedGroup 6 0xe5c0df4163872e058a44dc3971c2922661cb8e4c912f0e5c67a436f872e0dba1b6c39706d921ee1cb8ee88fe30e5c6d1463b872e3a1231ac3971ab10dc61cb837086d70e5c1b54623872e351a2e2c3971e7114fe1cb8f3c89230e5c755444d872e3c7221ac3971ab90fc61cb8f4687bb0e5c79743158aba0c54a044055872e01521cec3971dda266c6d343699d9a3b4217ec4990b490a7e24a942c84e30e5c12884cf02c509860d682e084af0bf418082da80ef11342b380770c75088ea2083fc83f306a40eb85e283bb0e5c49d41a3872e232a07bc415109903561cb80d481e30e5c79b40d5a8f201a445681be810324144784079872e020477580f11bd6037c6d280c5072e03c46f580811dd6037c6d280f7046e3b1c0518261168a03846ad80791e7e07ec79d8f430e4a146427281e11d52018414f889b10f6035207bc39700f23cfc0408eeb01e237ac06f8da5168a058c054849f1d0e39540708d5b1e861c941108cef01ee1474228847102de00d47988e13109e4cf440987f081ef0e5c0408eeb01e237ac06f80c51b4903c61cb80791e7e2d147a18725010213f48d8851b0942114407b8e8704b6132407840f7872e2d140408eeb00f23cfc07b88f31ab608dc11140f7872e01e479f8b451e861c948d88081018a095a040c221010103c66fd8f3081030e5c0408deb00f23cfc10b8b4481030e5c0788da501023aa403080dd1ab607cc1cb8da51d0e06fc01c820103fa3cec78d81f91112405c9b490d51e5a0b941748f0b06c60f22078c397073a03c46ad81dd072e02047548f1b00ba01e479f80f71d8e08fc74381a31e760da46f5818b1e5a09c417581cb12be225a1b4c3970cfe3cc48788f3483bb07fc1cb80f11ab608fc743839d00f23cfc07b8ec701023aa479d81a3872e4574444901709123f3c2e28dea81e30e5c1ce80791e7e03dc76380811d5208fc743820103fa3cec31085f501e23cb40c588a11bd503c61cb8f1b1d0e09c4175924f039902061cb80791e7e079c6ad8b450e5207740408deb01ba369472a839700f23cfc0f38d5b0e5207740408deb00b63a1c0f48f3b22ba224443681e51e3602f406280c102ee05bc24f8e132922114422c853f1e6102061cb863501024ba40df407983760e5c03c8ea9073a03c40d1825b02c62b945a28cef030e03141ee86ad1ab601a41b44079872e0e7407881a304b6058c5728b4519de01cc03c818709ee0da601a92d306d21aca1eec3970346096c7758b451d0e0f747f584348347068c1cb86230c3622620d1c3971672369474383f11e7607a40ff8ea90346225c445835c83470e5c78d80f103463a1a1f8c397044203c459c81bf015a228c6ad8b451d0e33bc2fa915d112623741f884910c9e1c1422884591e863cc44de84c50972410c95f884e87e308845a2839707e23d0a59cc3971146356c5a28e87044210d4118888911263b1c46e82191d5207a479d85f50c360a447a18b390c9e1ed44284b39872e114422c8f3109921472451c39704023cec1cb8e870bea03c40fe8f1b0366222480b81e703463aa244ccf3b03d23aa20fcc39704963a1a0d1c1f9034503c61cb8deb11323bac07880e11ab510d61cb8b4c81e30e5c44c8eeb16963a1c5a2843500b201b475480f1112e222c0da8f3121e2446479d4435872e2d145a08b4b008622647758e8716723cec4518435012d228e1cb88a2886b0e5c57280431d0e058c054802b01de051408b8e13007a084c01e8434969f010c338809696830e5c79a8397169622647758e87168207bc0368f3b0bea031465e8f31036a224c46e856d24952d061cb8b4b11323bac6f58e871d520184078889711160e5c0da8f31099211c428e48a388a211c42fa924b1e6223b4020945491330e5c5a58deb169e356c1188ec703a6228c44c839703ce2d025a7c07d072e37ac5a58e871ab63cd41188ec703a6228c5a18b4da2ba3cec87881b51e612d2e1cb8deb1b4a2d2c1cb825b04020e5c6d28b4b072e096c0f383971d0e3cec6d280391d523d6c9224b4b81ba356a29dc4510a752d161cb8f34968349147544b3d8c0a28f259dc12521612ce61cb87371e851a0e1cb868287ef15741fb4b37872e32d46758c9b19e2331465f4af385c20b8c3ad8af2905f0e5c4174b3397ce0c646214b298522083a592cd511a9612b46854b2388b23b5a590c45121b92c76318934e94f3010c0538a78897b2c747bd8f790e123c0224fc4bd093d247e48f8194963f1d243a2894d0f5d09fe13f8e9a963b519c78287070e1a3c1a58bce1f1c421c1c70e48558bb6174c20a8854962b0cb420582a705b9242648483fc9623175c2f286d115c92c3ea26823307252c36334861694eb29d412b4181827210240c04b0999320ff2582c3d31e41113e2278566960703746fb44d98c0a136248dcd5f1e9211647a64919923624622c1c691209904de1cb8e50822304442c1813692971604a1c43f78ab614a44a54331907640d43f38bfa823f0cc41fb4111823e044227dc70f061d113e03a919b09f6113a53fc5bd14fd2bf61cb8da692df43fc177896f0d612be654983bb156526e64dc8efe95ef1d7c4ad493f927e1b3c1834af386520aca578c5ff0c023d7a1d0c80507411ee601987b895d704644ce4ae5834e06ac0b14adfa71a1692565c5bd20d111ce3878472957b26641ff482f8b7e) (ReplayFast.packedGroup 6 0x8846468221195a30946298197158615dc3f38a1514222ef40268101230a1b6c61487650eda2de44598bef0776455c41d854f0f461bac0aa91230b99013611093f5195a30943f38a13030a29943af8769185222cc1968bef05be0b8c0268b790c4e034c5c383bb02fa309c41d870f0dba41b48e8830115120974402824d1231299611080b527ea32b4612852118a6065c56185770fce16b450a8a11142614d42988809020a040c2fc8cef11662fbc0628a69184201645bc869f0946455c2cb87a30f422992677c2210b5a314c0cb8ac30aee32b461285351852444c82a83a9029a41b406480e4995b08846298197158615dc3f385ad1002284c2a08125185221340c291130f36245c05a83a90dba32b45de93f520da03240538cef0ebe414c40487bd184e1a6431e8fb70e8133be2a28fa9009e155c7ff802a995b0884646d22716f1314e1108a131292208402584e3075208848898c290fce044c8089067177a1e5c19686b710762de4628c6f102f9313e0628c4d825a2f760dd825a970f088486d912f17de22cc5de4b298ebe35b2412c15f13be525c41289db18b9209696789db17a10c36a7785151049057e18687b521a60ea48898b2902be277c82e8c049653434c1d49113032e22343cd85bf22e22e3a526c70521f10c3611092c90f6a29343828851061a2ad44c98b6c904b0324412430d96522e1c4c990d101921e6ca31817d23760c343af8fcd171d2e1e5e28a9496532ca4553828b06362942594c31f13262d741d98e40949b1ed40af8ab5063e49fc5b6415f8442057c4288a4d170e316a526c15f0aea277c7e682590ebe415a412d46302f9081645982048bef19bc19d81bb1651081648889db040a1e941d98a4d244e0e1456c420593b62d741da828501a60f640be8697120e06ec18b866f0522176c10282071e0617dc412859b26d529368338b8e9223057c2df9083021d057e0af89df259a244418d831f154d24460af85bf0aea293482a4515a9de459c4de80d7022d057e5c3815e861b32340a090d101ae036456885150b7210240c293e514d1057e0af8bd3292e2b6418f927f171d057e5f48b8e821f043c0af8ad721fa2f4486883c703920c3222bcd8117190c361108457109a0ca422641c9862e0c3448881d513e227320afc221032e0cdc4ef884c821f31345ee83d3062e292c0e48ad729de065c1b98119021e057a0e4c22106322f441e3845705220722626c3b517192f7681f8b8c8d8716f419685410d861b3c14a89330f0a20bc2c6948f08664b4c5ee8fe5136a15546564c238b4620ba534c0c114d127b64f68f5097fb06ec0684bcb86ea0cda5c3d11315a214541d483af07660ed4429875f0b7204944068b27030a155c2ac804f032a268c5b68b45249a00ac7ff8b5c95a31da442fd11310a715d442f83cd20a914563cd9067076a2e22277c22110a600ba0bec22109de313428a8c51184605f41148bfc89df08846118c4f15a2145462885750a42314c5e582a125321d3c487876b00fe47bc2778b8698a7088428a8c51184605f49668bfda5922ff2627c9df02f914560be851513be2b4228ac17d0a2a2ff48e08c4f225e2e1a28ac221184622cc1c28bca82fb08840be8c5319de2ff461188b3259e2f2a0bec22118a215d46298cef17fa308c2d68515189a1da40be895d179514561108c5118a633bc5fe85b9208e2b44678875f27d20494482931f0a2a21345a54cf18442308c18f93c499df088461183a5170d33b61e3836e94db08845364ceb86322942674c3e106f9332e021804704b523b63d487cb0f8e0acc16e47d185c21f4416d48eb8eb61d4c1704031947a1002001c5f5208a23ac4768ff7111600c4001821294eb1ad453a4cc58ca629d43234cbf8376375265ec22124bd0a7e14f9007282932de0d381ab0529179e19d85e6996b16744a4453f8fb61f843d5840a80f314fc03c48cb82de0c1c912453f8a7e1c1c46548559b7237f406e8d76872f0e5c42a4cab872e49ca129c39704a529d61cb8a7496230e5c5884181872e060264dc39727b52b2e1cb8aca8d870e5c3614ae5872e2b92542c397150932661cb93d095bf0e5c56f4a59872e296249fc397127d2a061cb8a8095170e5c54542af872e0aba52bc39714ad27e61cb89f8911b0e5c4464a17872e285a523c397148d20961cb882494670e5c51945eb872e17aa514c3971451211e1cb884683070e5c0c148c3872e230a415c3971055030e1cb80c282730e5c09c4923872e248a13bc39704ed0e6e1cb839a86f30e5c1bc4c8d872e3fb2121c39704852c4e1cb8b128b6f0e5c2db4843872e210a147c397051d2a0e1cb8a828ec30e5c3b0496b872e25aa4b4c39712d11b661cb86d887cf0e5c1f3467d872e19f2190c39706410fd61cb83f487a30e5c1e84c81872e332a58cc397163109161cb824485af0e5c16b49a3872e268a631c39725252ede1cb8bb697ab0e5c68f42e7872e0b9a12ec39704b924961cb892497270e5c8ec4b65872e53725a9c39722b124761cb891c84b70e5c12d45af872e16ba5a6c39726ed2d2e1cb93fe92070e5c4814b45872e4f4a5a0c39724f52ce61cb90a68f8b0e5c3e249bd872e4b1a4cdc397241108961cb822492bf0e5c8b54251872e094249dc3971fa510061cb840091e70e5c79948f1872e37a2465c3971e89228e1cb8e88837f))) (q (ReplayFast.packedGroup 6 0x4ce19f82510c1e1b42040c185009b02d405e80c101d20324177400f810207242df815f02d615dc0078133009a0c8c410804b0202044ca3e817d13de2ebc52c87ad065a0ea435b83ba82fb0204007816b0392057c3c2804d116e05f41d787f30b7e20840808323009615dc7cf815500120c5c78680f282bf08840e48705001e057c040804d14962144470800901e629320e4c00f02be04cc040804d0392300c52585bf0fe60c8c410804b022622545e88141171a063c069870f02f90726040800f039216fc0998c01075e013484d8323033a208402587ad27ea0cb435b903518a22e2a0e4d1c1010105ae007815f010205ac0e48ad7238209620e4c9df010105ae04089df0e0a003c0998081009a2ad41918fb9016a426c0748977154d04ce0268081207648840258143001205ac09980f302fa1bfc893804d106a2e2a099c08102d601340048921207648840258143026505ae488800e826703cc28b410f86762332040c081001e04cc0af8205021d04ce110804d0102213c73689210a390206040804d001e057c099816b0392301462d87f311c2077484d8c4b17a62d443d693f5065a1adc0be41c9801e04cc0408375054d05ae0078c5d06ea300a099c2210102213c0268336810304cc148808082670884026800f02be213462e8bcb1805034611083c8810301340408d1902420ccc337833b17f90206026866f067606ec1398589023204ca026c08102d64704068833b00990346007808102d608142a08bff148a29043b88c56809b0be4040816b009a003c8e081c9028a08141418385175e2f4c33781bb275a083c83180d085f302040b5804d001e470414281c9028a08142a08283065a2e245b68b8f0cde06ec9d68207284203443af804505f102060078081039201340b588b3071e0e14604438f801e07241c28b5c8103013400793d5001e0ebc3f9804d0102031428e909b08ae0a2c142838f0339115e110800f109e4de41ba85c481030884007804d0102213c9bc839f86ea00ba040c00f009a07242bb83af0fe60e7c08080810a3a3e7c0aa815307a60c3607187f08103013414189330d9e020412d41c9801e01340cb8285152901360b581c9116601320e4c00f03920c34026845703922a5222bc825001d0c366758b5c839301340b5800f03920c34412820504b10c360e4804d001e20940b588b30f4d09762b885b112b90726026816b001e22cc102897f033a1b941ca87110a662f4a026c16b001e072402687f304ba225418691c1225e0672186c16b065a1e1478685bf119e4fd48e0800f075e1fcc069830c84bb003c02683af0fe607241c7825c877747740be438f82d616fc8e0878527ea0cb44678f0d17164774186c83b02fa1b7438791d10376249c28e816f0d850976007804d0fe622545ae404d96da065c55a81c9001e0ed44bf8baf04ba300402686e510761c443f28699105d09764f785d502d5072600781c904ba0ebc1eb425d8392003c6c08b6c8393003c12e8c050fce16b444a8baf03920a9e600839516d907260cb8ab50aee2db40b5832d0a822ffc4f7800f076a488c0be81bb0cde0a44416861304e60a9c0e4425d801e065c0b587f3075e0dd456c8a4f0aee22542a08bd318ae0cb42d4883b03762e3c309912f0de20a9c62d817d0cde0a4441682730393190412d416b801e05ac0af8c0304ba072462c912f17190976007815f18ba0dd422b41c9801e057c0cb816b18061fcc44a8bd127ea0ebc52585bf1332233c5c680d3050a05f4387903507b21b7418b91d10ec206ec148882d0bd61cdc06841a582020e3a0b5c221001e065c0af810f171a2b5c7c68c5925f225fc5e883c703924342026c5bf0ebe01340b581a502021b6c12e904714860c3212ecad70f062b4a0d2c16b009a16fc4de878515ad05ae026800f051616fc0d2825d02d604040c280b501da05341ec8a51075e419212ec00f051616fc3af825d0db604040c280b501d203b4064814d274641b212ec1a5009a0974897878517190976601878317fd0696966804d001e0a2c2df816b0202061405a80ed029a003c528878517a105ae2bb800f0ebe1b6ca3e8bd10f062f32026c15f001f08840078c2b009a30944b6822114260134612800f18562f54614879b04524f7a026c221001e30ac0268c290f0a08840268c29001e30ac0b58bef1f9a21046138fdd0442003c615816b259a2fba0b5c221009a30a484d8bbd0442003c6158a130baa4a84613404d8442003c615804d13be2b0c8c18bbd259a0692026c2210a42003c61585bf142604044de81851586013461080bf159605ac5f792cd249a2ef40158f8f110a243c5bc80590ed6436c06991ee82d708840b5404d844201340d2cbef02d712c45bc404d8442003c61585bf020226f456192cd177a3e3c3af852f06f1003e1108a15142216b43f3804d0b7216f461289431842003c61491130f36245c8c287692012208c82a87bf10121ef40d283490d3e186c2919128801f088402685b9184a16f461089430b361f9c2d68a151422284c4ed8ac304ba2fbc84d8bbd27ea0cb43d68b7901a62e1c1dd915702fa309c41d87a30f421b7437582df001e1d7c45c870f23a2142c2aa91b70e6e1f72007c8d91ff2148429a85311012041408184a3117a165c0b590f7001e033c07242df8d4e1db442d425d844222cc6468bbc809b) (q (ReplayFast.packedGroup 6 0x169e1488b1e8a1f143c2d348478b36211a259ccb70965075e2ef81d68f0716043c148ed8f5a23b22e6c1a90b992c562f48b1495e743ec53d46518ca22bf20dbc009036d0bf62de82fc92971eb44a54a9d8ea62a72578c5ab218929763ac8a5c93a706ac4e94a81809e2fca05fc0bf283913663a984d88b1717d4578451b8f5a2d42130c1a704c11146228851a890f11442c5442d88a210b2219c451086510be228842e801f121c007447f88fe003a240c481001d109e213800e8a1b143400745118a22003a237c46f001d11c6238800e88431084007446b88d6003a233c467001d118e231800e8ce319c4007466d8cda003a049c093001d197e32f800e8caf195c0074425884a003a211c423001d10a6214800e8cc7198c007466b8cd6003a32dc65b001d199e333800e88f311e4007446988d2003a23bc477001d11f623e800e88db11b4007447b88f6003a045c08b001d0246048800e8aff15fc0074447888e003a222c445001d16162c2800e8cc332dc33047c1807a1f02363c7f90d8d176e0dd82e28237112408d41d78bb6176425b81d7199a46da0adc15b03090e8674e8e9b07423a624b2cbf51ae523be2d1912106dd044608888ee827b04f49f244ed8f6a20048c2911302020ea4276490995021bea339c55b26d911d62d1849b121111ce339800e886336b4a128df082bb37bc6d480dd1abd03f62b285590fbe20743f040d5882a0ffc849408d811a046404685bf01aa057441040d5811a16fc0c28d71019902365e48049011a10c4883913b0b6e1fe409290a3003a2bca046c5bf08ce11d45fe8bc92422012489a90211932173c2e985d70f1e424c84085a101aa11cc4b287b3011a07f42b3825b017a29a435f80fd05c111ce024921117922ff423a8467226a408464c832901ab1e3c16e90930b42174c8408c61060646dc89985a30bae1efc23980d520d92ff61f4913526191e0e3c1880e97f7034c5ba4bf9833a096418c831d0d4d2fde26393dc97eb3db422c8f5c97e713248104bf18abe06524b0c31f24fd120e241896097df1964332836117ab10544174b559a8a3b7c0718d9c969f0a440dd8224812f1d9c0dd885916aa16e48239043030a025c0be8b4f0afe44b25e9c1c504b5161e2c3800e961323648608a928cf71bd437b867a8c8f071436081628817102c3238b0897a30cec16d40039c7639a47328e35000638925e6ce671cd21c2471d4bcb85520b6a48dc91b0a4523c66e1800e8f631b3c41243fb8f620fea24fc6bf030902ae055849e916b22d4a4047f18c6a23c406e87f0890b12140074bc99ff644d485845138a26003a5e3c7f910492f0e0928184861b18d4186887a97830b645dfc25b0c162dfa5dec647044d2ebe3988824975b089c64d4b8f8c4246fa5c6c81510492e2e3e38226971316744104b87868633a24b0c459001d04e6595810102710de62df8fcd12c21efa09cca3f081e1d7c1bc40f38b7e233c09c80f2928f001c67b8347128d2e1689a800e9707034486941238246063a5c0c0c50d9e096a5bfc25b267609425bec375281d2dee046800e96f304040c24b6d8242010c68c47e9a3f23c323b2c7e90eca066221fc43f11892dae29586b087a30f4453d4b5d904a00ba5adce7105c1048e2dc858110422524053812296a30cb496e4b4b9fea003a221c443001d2cce872800e95f304040d14ad9820214ca56bd2cb14212b4e9658b9a959f04b43678834959b06ac35f93f505b64934a214acb873237da564c2a905c12b1e53482a90d652b16667931095870b0c1b5422184422cca07bc22101ed0cc61108330956b088457c498584422612559c22127cd25b6110896c80bf088402f438b84420e2a553c2212795227e110889e8dc708843714aa584424aaa54ac22120e128de1108a36935308844d449a58442269251cc221147128d61108a34944f08845134a31844228c2516c2211459269e11089a6945f0884517493d844224f2549c2211791272e11089ca951308846164a65844230ca52cc221177d293e1108c30943b088450e4a198442286250dc221143529361108c3a9497088461b4a45844230e2521c22116f929061108ac6942b08845f94a1384422f02508c22117e927be1108ac893d708845e149e9844231024f3c221187925fe1108c4692ef0884621494384423122499c221186924661108ac49223088456648d984422b3a466c221154922f61108bf890b708844f548518442279a427c221175921361108bf0909708845594841844227a241ac22110952096110884e8f7f088442847a784422e123b8c22116d51db61108b7a8ed708845bf474d84422e02378c22116b51b0e1108a928d6f08845e346a78442311234fc221187d189e1108bfa8c1f08845fb45eb83f6080c171866f040607ec7e282da8bab1bdc66645cd805601cc8e845cb85560dc207fc5cb05a628f407f45b1818a04b42c4c29104b515c65a58f768a7f16143a641818b720602117c22f001d14ce0dd832905c5148e241800e867b0cf428ec5d7034e17a43ca82608a2f16e489a8791164e233c21844578e8620743a343c98b36168c9c743bb867614fa1c7c18b1ea1025604a800e8667088437f8fd685f30f1c151836c854f41fc00742738c6a357c1a28d42840b06ec10741c98c120ff20bec291037619040b1416b84422e0a0afc64502b1) (ReplayFast.packedGroup 6 0xc6404b83a90762321a04bca5506360c6418b82e509d6281c55f854f032e53bc09a89df02320dcc1eb93b90b32051c08e80a700d226344ad828300be1d5404b44eb94aa0c644ed938907ad136e288844308fd11d60dd878d07ba017c412890922110f760dd878d27ea0cec337820703aa29a4128825b0d162c54320433d8522017a179c11903450966222847e849f161419787851fc9075e3c28824833b110c284412980be0a2c675411b8b7e020202fc129033a046c4ef8259070a017a094c11b259a04a20e0c47302ab1614221800e8253046c4ef825902aa16740a081290a360cbc2df896d119e06ec3c280d501e630544e485cf0cba05bc0808fe52596161429f840f1246302a0aac1410252146c0aa811b13be09642df878501aa098c0eb40d583762724080878513321eb455e80d5053a2c3446885848253055409481410236277c12c85770b7e017c3df81c10fe64b245398ba701a631bc4808c650b560f6441c83170a96289446793f5037640d4639870f0dba234c309819523a219cc2218301060611e423d820a8383046c4ef825900be2dcc4b08c1a82ab017c1d7926a825304a408083290236017c4b6828303762e041428b9516e647341d792c90db6416c5d3875f0f2e2fca094c05f050a046c2998785174e4b245b9411b867a068c19e805f023629dc588899d04c20a0c18b875f14a20f64429819d14e6050428d411b867a04a40cb825900be046c63381c1033a04bc18c87a502aa0ecc12782f318f20a6419d8958838304a40cb8259104a017c0e08c1d075e4b2482d8c790f2e152c196854118ea234c2c284730fc1070619e805f05f222cc86887e5169a31e406480b509a203a41e78b5c82370f7419e8129032e096426d819d023607044e68b728383136c0ce805f0b5a1204486411b89b6067402f8577050a4bec1d283b520ce08d41ec87970a961e843d186dd0dd60c5c0a690ad0b3a306c50089fd023607049de89d508ea0324221850a89b74b3c02f43dd867a04a40cb8259104a0f7402f8a49033a226c1ba83290a66273470884db063e1e2c60d43dd904a0cf46548129032e09642bb805f1c3614642b6844328fa06749bd8ba9076a0f6470b880b063e0c0c2c28c78867b04a40cb8259104a017c080812507ba0cf42758c7518ce4dec5d486db16560ed43af83d9062e0c7c63c84730fb513ae090811307ba04a40cb82590aee040402f8125067a51f40ce816f09d6136c86880c90e1e1b146358ba124260e02275c05f104a0dd45be84eb074a2bf45d084ad2595136e2bb805f28fa067460a8c0b0db646143af874d18350f76092812902de04040cb825900be069c0d58a6b14ee06fc34c86c516fa27fa19ec12502260484094817302de04040cb8259104a017c19e8a49033a136c30780c903160f742ce86c518d613c45d046c580be292412e819c87bb017c1ba83af07b9183e0a0805f21a206541d4859d17c60dd4141839c8b3b2dcc0698c0e89b7017c524819d0282125438790d1032a1f9c1d4859d2596103426d850d1f3e53b22cec05f182a47345f1433d904a017c63a86db25961d7c206937b1752034c1da8c7107b2125418b831f09b631e428687db010a43ca094c1dd0106209402f860f067a09642bb812902020484089947d033a05040c7870f14d6146c53b918514e504a619e8259104a183c02f859d031e064c6e2812902820ea40ce831907b2038485f459d9042167468c8083104a017c06c86a71cbe215c92d46a7831a2614534851d0a362d04068433d904a183c04190d306e6046419e91670d3f2614534460f8a3239b2275c05f172a0e9463344818ebe14ca198c00f25b612020aac05f259e426c60e40cb931600aa02fc4eb0b32153c12c805f02aa032c28c88251a05032e2758599119e017c29580cb144e1c3c3398bf10dba0ea4198454f832e22320aac1a3020213ac292869f2596103402f897f0a9e1da4353875f0ad6167c2ae855314fe1b3435d860f033a04bc0aa83171021183e19688250fb9153e57c86da80bf13ac292869f0b42017c52789131dce068a02fc4eb0a4a1a7c4ef82590b4216642a98a270942017c3c286c52126067455e91b70c7a196c042901b147d13ae2a78a4f09d6017c2a08785104e1a7a275c4eb0a9e293c4bf80cb0c1e017c2a0869f148a4282275c54f149e25fc2d980cb0c1e1fb4275805f0a821a7c4048a458ebe209e362819d0e9b1eb41968bf289d725fc402854f149e16cc065860f0fda017c2a0869f0a42502c36d8a3f094612b40808585069e209c1a4914b0e9a34642758567028206246cd8dab0ef604ec159474d8a9e293c02f85410d3e28fc2c28a27017a030435884eb886e110c52284eb0e992fce0dd88e91507161423987de8a9f077406281a3120a065c080869f04b21b6c965875f081a248c4bf91850d4e0404065860f0d8a06743d6832d0e9a20948ab87dd0a9e53b42c246c58196426c30740cb8d8a032c353805f072225fc482869f018a2a0a065c8b301951b1606588b30f7d032e5f987bf17e6150434f86c50b0a1f3c41280cb0272293a362c825144e16fc4bc87850d721b2c41586c497e72fe40ce85e717e625fa5fcc05f0d4e06741c8897f0aea40441d490d304b22fe482a90eb23e21d7c34f8421164d2fce913874c96a3024c2ee4b1f888614124b9c5b312e5)))) (q (q (ReplayFast.packedGroup 6 0x8ec99681e70b0223a4a698b708833017c4128e38820b0a4418e863d012e049c2a0833b037653ac4748104878b025c09383c500be0a448e08bbb141a0f721e2c10305161c1418e824f010a1284093856d01d603241e287110832103c21f8541183110fe1278085024e42248fe4419849e15ec2d58085012e049c88e8af1095e1174080848b086e14145d9884518250f16127857b0516021407680b501d6032438284a10ada1c1c2568afb223a11740808437030a166c2df850518250c7612780850af6040c18e828b299e03b42568460863b017c14881270cde093c042857b012e11842a4840d081e42fc0a98317020253ac94b810587ba2ed2081c127020619bc02f863d08e6041431386a50e2a0a243b84105849e02142bd8127211211842078a108207040c18e875f02090c760938097109e0cbc3d6894b17e62842082c127147e15045084103824e025c427884102060a441ee4103824e025c427832f0f5a16143f087df104a1e140934097824e040c04b91c10c4e489c3b84103812e017c17281030c4e210409387850a820cec0dd8a1118c21ea41cb8bf31099040e127885110b604bc09385410676284408294ed0202040c0d1884c820b049c127833b0a8204bc239831d15f2049c2c28a11049e15dc56b81530db61034082431d849e049c23985850a82284419d857710a2216c097884d063a040c0a986db020b01f43af90df0909040e3b286a50a4216b42bb8103020a0f140cc85310b1e25cc3f5841906ee02dc21f43c582021d7c2ed431d824e1504508840d21622b5c679940a85ab04b42654127849e049c16a88bd0c4e1e6c307805f06c21dc40698a15078a213c06891f1063a0ef46688511107a3fa47a743c585aa183c02f81270c4e1dc40698a15078a21342df88bd0f3621040a0851714224fd4467870f032a0ea441e8beb09a21b743f291d10b5e103c288451785aa183c02f81270c4e1dc40698a15078a1d8428b460f8e0a1efc09382d50c4e16fc45e87710b3b1b94144871106be1a643f2938e86e711fc046800e85ab049c16a8c1f0b3a305c1b98c0d049e16fc5028a090c1e04045958b7501a60a1c608805f088606ec1b082910a224534112460f849e15dc0c280b50c1e46743af80970a662ee2307c24f16ea460414283d9029a03b21b9caf906e5167609382d5183e2dd48c08285120a0f6418b8a2485ab093c18f927f012e15dc093859d0e0a39043df83a920aa1d7c5bb8b59134216fc6b6882902821fd416a83fe8b3b049c127831f24fe017c5bb83610aee41543af882f0fee2d3a093c6610c1e049c2ce833d1002089c02f824f063e16b4889879b122e4bd436e863d0e821a64a1983cf06523b92330c60f024e025c2ce833d049e0c7c2bb8801044e017c568879b122e41545da92f50dba1d7c092890516723fba2cec1271002089c307805f0522017c127859d181a2814504857716ea460498d828520ce08d46088eff0a961e843d186eb22ea14422cec3c517f630422bec5b91785049e45e879b049e15f43f3860f00be200411385ad20ce0ea448b86dd0cc2213c0a093f5032a03240938a11154a46142b788090f7a053434c863d0e820a0c07541278192093c2dc8125030a02d483d85b9024a061405a88410afe049c94a859d0e1e10344268fa71429198612790eb23e23e3c3628a108c1f183c12788bd0afa20042d690530ebe2a942dc85790cc1183e34e860e8d8b1d7c330469d849e264c3cd831f20522b44901875f16e219862bf880c8c1f0e545ba45b780fa003a2cec42125290a1e14386e5076a20ec3f7899312fa1c4c38887a30bde1a7468a4573892a2c7a293c5270acd153e024842e8a7311142b34127a372049c48a91e5084e015a0c1c63d0cde45bc02f415b811216f40ad8182823f15cc51f840f0ebe118431e811e86570cac575424f84ea093a215cbef00bd0dce062837287970f1402f4325a1621e2481042df80be19b426d4275a9de065c0648a6700fa09d4072424f849e017c16f8ab7078a167216fc2df1582093c02f91c1157e0d8442583250ebe20bc3f283cb15210c96425809715464fd4127805f23822afc3cd857506c224dc82a87bd062e18f40dd8291040e096c0ea8a6885bf212c376884b012e24e449a911320ce08d455f87a10f46150455d82df15220a1437583d9110e22ec192424f88562adc1278ab9091a3b8c548424f9096093c3078ac0849f14e4425809715462a445e2916f157e18f4127453988562adc2df8a910a72153c55d92e31656502c080875f030a4dfc417454f90962a4429c8aad0b6e126c5e292f922de2afc18b863d0f0514e642587e51f8110ae42585bd0b3a125404b8aa30d8a2b0436780c514fe10340a0854f030a2aec29c852508561982362c84b0c1f0e54548459d9572034c548454f8b7a03145bc92ca89e317dc02f44eb88b2121218dc12d00bd0b3621b90c90885025e967809713b6025c823809702320c6c60f82cd15ee0a8218dc9df012f4b3c04b4129838a108c30b4097812e0e145604097812e16fc18d805f025224d449c837d118a25b43d283b315764a1c2d48abf107a20e43c286df0dc216543f287ef1226424c4718ab70d32277218dc36123820e1455f87a507660c6c9e2875f105e1f9441c43738db64b2c3af840d1245051e24d8a46823b031404e409794aa) (q (ReplayFast.packedGroup 6 0x1142048c5850a261efa045c09101150bae118823f05290ba602292668117022c01542c58036499a15ec0970fe2350c641834d0b4a163469a428785220b04193846484d706b40d38bd08433111400741d1890a15b44b241cf897a1d0402f418d8a32000a09bc6bf131904462ac856308fd031e33884730f7d02964f8825080cf37ec71340039cda000c0338e35026e02941d48347012e0e4c41240a5822238ec00180c71cc2019c0dd8e251c6a32bc09b8e5d039e39a49428825052a16fc00480a51c5619fc6e084ff0d1a025c068818d01b20a1c17b830510424b7435f40a5818e02920e7c1bb1c4a031c7308067036a222471a82191c5602960f481e7014904460018111104a06ec71280c71cc21804020813710024632088c0030516017a001c1bb00ce0a440b18277022239b438c800303971ed411341118376019c14881630e5639b2063c1bb00ce0444063811782c6135412840c780ce06ec08884a1018e389471a8283040207a46908e2b00662284125889110ea06e407441118376019c0888163018e06fc0278e6d0e72421c3df4111818e181c0dd806702221cbc128804f013a19c2088c0c72422348403381bb1c6a04441238d8703d238ac2a18e690c520912088c0c72422348430380670376389409b82511256013c81e888f210e027429683e1203e197c7368835100220741be8e6b050e17fc3b981ad0e960ffa063c0670376389473285f5018e38ec0b18251207a183426a804f013a471c0d98e6d1cd2223c38c921d203e02348f381ca818f06ec0338111037e183408b80c7234634620e5ce6d0afe14b40dd8e251cca17d440086b9103a0dcc73584450ee61d2c1fe41178376019c1488295104a39b2088c29100ce06ec7368111052a2092088c291048e399c02f8e650e0e39a473689b5009e0444810857f250a20942218372822306ec71285f5026e1924088804f048e399c062809d085e18442968e6b100a1724312411180ce06ec7128e35037e361c306922d111e220408884a102b104460dd8e25007202742168053009214b47028d21010a042a052ce651a42120c7304067814a0c8c0338e6d01531c144124067814a019c4c7822d014a019c4c782331cda399c02f8d871c4a00e409b87271cd219e40548e6b057a12841f580651a3102a62fd880524c2066a033c05f00ce0a4471d406780ce02940dd828300be096c38c8e6c80cf017c14180a510d603bc05680a91cd201a403340ef847207ec0eb4067814a0a0c43581ab04b603bc088806681530a0c43580451a310296118918913f2045c1188e3b2312399c11b8e25026e029420c83d30686392473693d9111e0f841be880108bd029605280c9016a02a403e80e4815306ac05480a5022e072c72e8e6d039e01cc4f08b3f0d7e43fa0e7cd21046238ec11b8e2b0412073c2c18e6883970ea41e14117846238ec8c48e670e0a2f341f98d82814b08c408b80a91b8238ec4fd82372312389473393d91112222c80b88a9014a38ac03092452476072c7348e650406392417482eb1c86511c72e40a5826e07ac0f78e491b06029208bc0a91b8206ac8c48e67046238ec4fd826704de09ac66582371c5639a472e8e2503d601b40f781d1150a0b149ec802b1c860d0c1729263111103be93380ef015a530a077c1451c4a361c0d5802b01de140c08b8e048a0700e49374111931e21ac0348e251b0e1834024811100be04b4908809d245e3992088c04900561c143858e651cda080c90b921108ee1b3c93381111069117e19d822688bb1fe4113443f8e92017a21cc67100bd106604b81371c4a399c1ba85fb27b2224c47f86ab0cee089220bc0c9061d019e7128e6d1cc21cac38c81b50c0239940338e6885cf0dc41a68096850f38d41a68e42849f1f4411341d7930604ae3a1805e824f0b9c082c36b012d040e336805e8137196c12c4097820a017c04b87710512040c42681a3020203142de824f0dca034c3888a150d32125485e8a7f11a2143204bc09b018a16f4082805f051604ac1278127012e0cbc3d6814103464b749fa88cf03ae209419787ad0fb61f644b882c70ef614fc68b85030c9625d20ebc32f0f5a1e1406a89230fbe173c29f409b820a017c04b809b051604ac0eb81268137040c082805f0516093c2bb808527da2f5c2b680c9013602d41438645082e117401d80bb10e221cc5a183e11a4e06ec31d8b6f072a0df220bc24f086e153421c8153180e040428283c58b360612143c24f0aee1c4c83e845f0dba26cc603412b849e15dc08181270c7a11cc04293ed08c22f5c2a4845f0136100c206803b02a610f405d810110e24a5c0d1838113e6217204bc09702062ec406285bd020a017c427828b049e271c4e289c3024e15dc2a0833b0376068c5da81010b52184c965920528120b1c3d4875b05fa127c02c8a8327da2f5ca768417013604ac7ef41058522040c6278291012e049c5d889f507b9040e0828103050e049c23981d78b0a08ec19781d71fc90a1e093832f08e60a44a7583dc82070414081809716b20a14143805f0522034406983b5176614447774287812e040c12789c713860414143431d888616da082c097024e04142a0833b037623a45da4105849e040c1e2810500be0a2c88886dd010a03ac06484a10ada0c74400863d08322094093832f00be200425090c71ae6) (ReplayFast.packedGroup 6 0xec2b285630abe156439e873305aa137417e836d00a6410c35881a71451029601d8187018606ac093403b815e00ec0fe8195032202bc01d81f700d205bc052403b80760a54106403b832a02bc03490d3008a499c063803a852b06540578069032205bc0f081e7014908360dd820c84d33c34a188944841b0654057820705064e0a057c269052206540c88269007605cc0b78171052a0ae4514833f059e0b643958361041a21e411386bf015e3f0c44142b9852a04840ca8113032205c43878269007605cc0b780ad13e201cc15c87190e561b04096868b266e0fdc56f42b984b60b0c16782d9244a424c04b90430aa6157411387df0e6e0c3466f82b910fa31fa15cc34519c50a560908195032209a401d812502de0a5496985f708b90a5619f82f10e621cac04b830d05aa4f74291891b068e0da2134c03b032205cc0b78295032a09a40dd8b8d037d09a62d080ad04d10a560ca819102e600ec090811305720a54412803b105e0d2e3c287be864f0cec239820a852b090414a870f05ef0bdc41a833b0fd10bde0d6881d07460cec3df429587be209414a851906de025c14a86b9128e4d142d242b9807606440b9816f032a0bdc0dd8251015a4cdc1b682f905724d9a17bc25b05b2424c41242f1958628a2165c66d0a220552134cbc7208504a63e987c90c5a113a07dc9650a45038e20c90cc8077048401d40a19d9e37ec73e403b832205bc0b9800101c603ec094803b217a0ffa01dc12901f6038c0ca819102de05cc09280010076044c050809705960f9438786d31406114403994df08de3d5c1348f7f1af23aec7bd834b045a17bc3108f171d360bc4a5242cb89420c1c270836d092a0b0c22894df1d3607166fd8f64825303ec0718195032205bc1f28173024a00040508097007602b4287946901b6280c02c80730252144c0e288cb04b6295c39494d6838b144c25c8433038a240c30387291ef634247ab8e9b1d764f0c45582f11e2d04a626f83f50556169a07dc0e3032a06440b78173024a000405080970076040436e8269045a03ec26e90bd081a16c456940fba1a606440b78125000206540b980e3007600bc16580fb064e181c27082f70cd503ee8698195032205bc0b98125000200bc01d83e50142025c07182cb0dba09a41ad80fb0e1e0b1c094829108a10d6e0ca819102de05cc092800100760f94050809701c61b7413480ad06da0c1c2068291020228ac56942cb8142025c36e82690722128408082cb06960db4183840d086614342898ad2869708b407d86d314060ae4039820a859708b436e821f07ca040452b82cb06da03ec38782c715a611446fd83a0859716843fd82cb080909a612d81cf058618241b684cb04d20c1a071c19507ca0494000803b015a08cc096805f01c60d2c7798eff06b609f475288790d7d0d6e11982391cfe2fdc77b81b5022627c44448a0300e6405c69f92551d490d2e1458a2b0dc5038e000812d032a06440b7803b07ca038c6dd94df1b69038e0968233015a28aca3486ff14063c1c0718d78807700048698195032205bc0b981250142025c1c884a107ca0324080836b06de03ec16185a10ff61ff43878251037e192c15c82830d3204b430c86ff059600ec6dd8f7b1db23a6c18ac5f502b100ee02f8b9b19aa1b8c8c292cb0db603a401d85fd12761c54228835a81430d0c0508897062a2bf425082d714fa0b1c16183f108aa228a050c343094202846d6834b1d960d3478782c705863d6474584558bfe05621a5ccf9062b02b482140a186860284056831508aa410a18ac0ad01f61b4c15c8073062a410a050c34b06920d141a384a119b6365476182c705863b6c73e85ff057200e415a8d27079a22448c88875100e02ec050859687cb06b40d58b45012e0b5c1f28419868e0d1476143e5835a06ac5a28097219a0b5a000c125032205cc0b7819500020f94089870f035a175c0d385e502e22d148d181bf0522025c36882d7176e200420c84f708aa169440c8f0d03fe162c8c890cd08cb0ebc04b445599ca0d1467c43e5832a27dc00042cb896e197c243862c800306440b9816f032a0b2c23280010586115450183e5192e322c071829119c11156148825080030b2c0c8816f00020dac04b87c50376094a15acf21068e3b12000c483032a064416584650e0a05bc4f88a03045a0f7c02c807309fe4c1c394873b0a060ad422a8d911b6e36ec13e8000856b3a5c7408e991cf60ad4178861c88ab0d7444490170a2e3dec7bf84551d75145e9178eb504fa490a281cdad1d163d5c9178f5289ff3d447b98f131ae63acc74a85fb05e2267ca528f750c32331a241c19503220b2c232812502e605bc0b8848306da0dac3fd89f1140601cc03a81bb04b64f743208cb309ab4c1c396871b199a1212241c483092f06ec1284483812e02b450190431ffa2d541a2889688cb51a40ca42cb832a51a41654419835a06ac5a284188597146416583ff8dfe3dd2165c5191ea2171402f83ff1daa0d1c3718097059624ea1ffc1950a3206440b78a03196608b474a83ff00bd10663e2809687ff3d442e286e3127607f40ff8d731eda3af43f18f7304663b521f5c44508c63e2a1f2c0ad1476410a1e1d30712c90e4e1488bd2864f182452b430596d600aa048c49508a2125c2cf858d07ea06243df80910f8e14e41f242f7892a))) (q (ReplayFast.packedGroup 6 0x188c0778d51100a34940ae8d490c4a223c1f0837d0686041c698834d1a82353409381710415057607c8d550c4603bc6a888051a4a189444783e106fa0d1c6988107820e50fc10540ef81ee08cc07c8d551a4a17fc1238d0b0072349c4448ff703ee03bc342815d076e082a0fbc0f71a9a07dc6a984fd050d07de07b82331a62091c685809f0c4603e46aa8d250bfe00e469388891fee3e1443186811a9234b410d807306860d346a08301288a318207cc0f901ee35346ab873d1049064e39e805e82e30c0406840f99aae03e4382834a82531a3404b40f981ee017c39e8d4c81ef34e410280f91aa635340948d510e1203dc02f4129840a35343968d570f7e08146a6872d0252133c2b68472825334e41028d4d1aae31f4685887701be344c0c3812882bb41346ab4107820e03e2093c1271a26349407c8d3103d222846964127842e03e668d80f91a9a06ec0558c7d006a05bc4ce84d905c503e669c8d0b01f20cfc6a686290e424ba406f8d1281f3049c07c8d12824f34e406f8d0a81f31c5c38e8d4c81ef1cdc6ab40e19bce03846ab40ef9a2634c40e98d52818f1d5c95640bf969a00ec1b3876101a202fc50f82c3118502fe34980bf018e2b2c3a440c78b42090c38c8a9d04b607dc0f09347101e0fec07b40bf8d26075c077874706c22a74113832f05b900ee02a8097024e06ac01d85650ac6157c2ac8121017d02be093803b027e27c202ac127007604fc4f88343015e049c0d584e300aa00ec2b1815d018e03e413940c784b60b0c06340f9a1a600ec2af813f024e06ac2718343032605cc0ae80af028203e410687012096004c14b822d02e2499c238825f052a0d146d68e8b1eaa1af47a54295914623cc6558dfa84bf36747408f150d7a3c420b8c171005d08361a180550076158c2af819302e6097c093415d80aa00ec2b1855f032605cc7d180af024e06ac27185650ab20574139873d041909ce2c68504841b064c0b9812700aa00ec2b1855f041a097e7d29042841b00ec2ac855f0282049c0d5819302e60834825415d8356096c02886b115fe1cfc7e38725153a1efc1f982cf0fbd02be09381ab09c6015401d813f0ac6434c3459453046602bc0ae88490e321cc4284415d808a499c2888afe815f00ec093868b28a6064c0b981ab09c602ba063c39d018e0d1414a40af8d16514c0a080f90aca158c2af8559258608cc14b815d104a02ba0aec815015d049e093803b0242015490c85dd034e06fc12185e9035a030c0ae81ff04020b743f4881d2171057601d812100aa48642ee81a7037e030c51488250f7e0cec07e40c380aa00ec09f83e509c6486435f40b3812e038c16b405581860a4412f8055014a00ec0a085190166061c1918b93012e06ec0df931d240a20943e240b38186029412f851900aa00ec09f85630abe1564869819302e602cc022820103e6499c1b981bf08fe183480640b3832605cc052825f0a3201540ae812104be015401d85650ac6157c2ac80b3034e0f9417b81be82bb05743f885a311de0af415c809684bf0154093c16f09c606b409340c3807604fc061816f09c653140c940c3892e015601d813f115a06ac27180a5224200ec0a080f90aca158c2af8559032605cc2d2829700aa02bc14880c2820b0f0c24240c3835614642e28f511b6a3c4c6fb834501ba025c6b98045017f087435840af83560e7442480c7052a01141a282d50d61015605f80af007602940d584e3027e434c061804524ce19c4082811100aa096c09283e8820b06ac271873117b9030e05f80af007602940d584e30ac6156406193070e621cdc2428b3b04b5030e0c981730356138c01d813f130e127c10e8273012d02fe057803b0abe0294890819302e616940d584e30a32261c05f80c320b234f2061c1730aca157c2ac80c304b62054806829d1069030e2b2855903ee07ec3ef87be817f204c5e040af8076157c0529121032605cc2d280f902820a5c1168291015e204c41240af8f7e15942ac825f0faa0b72052c03b027e050407c855f014a06b406181870d7e0bf414b80be814b0294017803b014a0f9406181870b7a138c08280bf015e031c14a834505ab087404b4295a48e36b2063cde31dbe037c6ce40af807602941f280c3030e16f427180af020a02fc2af82fd043a08cc04b80c7060e1144238817188620d146f18d9d01ba3512082c3e50abe17740298045109200bc0b880e381c604120b8d04304660c1c1b640af80760f94061818709c604fc86980af0d7e16f40098975097e1cd42899267109102be01d83e50186061c271813f21a6014c09680c70a26499c1488848814b00ec2b285630abe1564052819302de02bc0b8829500a61ac424c82fd05e20b544818513024a10ca178c7b1007615642b280a5032605bc05782950abe158c0b880530d620bf405f869304b6031c30a845108de0b64167880f0f7d0a56052819302de16f401d855f052a0bf44ba84bf102a2eba14ac0a5032602bc0b8816f00761774028825b025a1ec2057c0a5032605bc05787b105290ae61a3875c852b02940c9816f0b7a00ec2af8295060e25d41b69043037e069c02885dc852b02940c9816f015e031c01d85bd0282156425c891f037606fc0d5820d8f7e1b1c41240c78b7a00ec2b285630abe156426e84cb00a60bf41b686b12086069c0df40af8b7a) (q (ReplayFast.packedGroup 6 0x4b43a2409b8b0a026a14bc5bd018a1aec5a44287899a499a13fccdf193a037c647427390061d7413984e90146027c6be42739b9e03746c74225977a043a10ec74700bd069632b805e821f1d1c0d241099c12061207ac0f5242202340eb86d10e8e150411340f58c1a181c0eb40b386d602ca052c60d0a4a40f413940798bea1f0203bc861012d01ae087806b08da01e4112821d021e0294035846d08e2118c237807700f2109421384210a4a14b40b79311065220c415d90ff04fe062c0c4856724a62e2c0e7829103ca017c28c807b162e142c53485a31682025c5db803d0496222444790171102042407a8f171d4e49146f1427f817a092428c829112c62b9443c8a688493144441a83e50e1e0bba112c5b9117e203210ec54100f1043e03c854100d601e42108471037611bc10782910a323e8410580a5017a16e4213852508c611b408784f700e627842d28409027643fc8a983090591043e0358079084211c40dd846f1f42082c05280bd08da118c21284270a4a1774177830f0d6208540b7830b158902962be807980f2029403b8393037601ac238846f00ee01e405286110852043c28880bd01b601cc104829100f1043e2eb85d1072602f418782ef02de0b8414880e382c60d8c11240a580ee06ec540858880f301dc035846f08c611c423681bb00be01e428c84c9098a12e44b581dd08460a1c0d180a503160624071821d250a043c12487071922327c06e8c8484930924649410f9912328c06e8c9481c7130c06386ff01a223e4259407980be01dc035846f08c611c423681bb0a1a038c017807923462a0481082971a322d4c12d8273002600b408784fd030e062c2b3829d05663f2c14a8a1704fd0ace3a8879504760b2419342959f9609fc99988050be23a647bf81b30c362224449901711ba193c3dd8f2903ca4df475c427f84fe18942ff9191111e2e1c818427f9d2e3a647f48e9a821f06fc106850b0e020d0c0d88ca107c61e54087837d118a2d0c10981af9b9634ac06e8d8c821f285c32880dd168d01e6071805f00ee01ac23784710376175c21480790abe14ac6838d05191632ec387870d043a32940c78ce1017a05bc02d8a2324da07945374079936a06ec035846d08e2118c237807701c6184421481af0bae174c2e7802f0a1a017c653873f0a160c3c1d4859b021e0614035846f00ee073c11881bb0c220a0c4cd85ed08e2033418b81e500f20f643d3919104fd043e0b781bf0b1a434408741af8bae1c3c06b86b1035e0acc105830b06120a52159c2fb05fe0a5601d90fe835f175c35885d30b9e25c43d940e380d6143403b846f08c611c423681bb01c6175c30884290f7e06bc14a82b30d6217743e589b5104a308c28582c904150ace4da8ca6852b175c295859f0e1e44320d7ca950282454c417882481c7468c5408294814f2e941d88be680ef01ac26380770a22038c053903d26260a52071c2b717ee00542639313207a01ac03b8511005e1834237846308da06ec14b8273030a2d3468c85bf035e2dfc98e850b0466062c0c380e306de159c159823b05f62162161c68528d50af60b38d2301ba371215bc06b00ee029e28884c70c1a11b42dc85251062403203bc4c700d611c428c87350e620adc5fb852500d611c426385190e6a1cc415b8bf70e3611bc231846d037601dc0538253015a0af2053c1bb00d611b4238846308de131c28c87350e361cc415b8bf700ee029c15ec0db00e6082203bc84923e60af40b7801f09ae23ac32080770c6e187a15ec849017a21248f9816f167247cc424816f09ae23ac15e91e70d610af60b786b506c215942a087ff158e0ae62ef8b45133a0bfc66742b78022004c02780db109101e603c8fcb100a285c74c8dfd1d723dfc0198350853b3d4c7ab87071ea90a5e2cd91a3150206120d7c60d035d0a560c285bf10490a1e0dd80c5098e06fa139c525234605d212fcafd079e366210bce7f079e228a108c4c30329056e43285a480d706ec035815b260e084412f85b9042e09cc027811d0bae1b043088163024a3fcc1708ac90ab20d8c387819484e706ec12d8fb10c1a2c8212fc1bb03ee10b4360825a842f084403581bb042e04742e886c10449085e108815b00d606ec12d82530c1a1ad4398809d0092514c4244211852201aa0adc06b03760a444b5406b88a215b426384c5037603140df821112423ec4029853b210201ac01d84950316130c412821c80d706ac062849502b6499c034806b25aa06541b389b5136210ca108c1bb018a06fc17981dd030a014c01d818b0422499c00d870125a908460c281bf035614ec01d821100a6049410b8432843b325c64580dd1949085e9ab89b5280d0846480882f072e1efc06887f706760b7425b883e841b36dc6fc80dd1ae90476027811c83ef013c062842e83a702b485a410f843a17740ca86b106c6043c3d941a59c72017a0b8c7191595057602f88250dfe12f2063c5670b4a130c06341278a22017a083ca33012d03e6347863107f903de16882b681df069456940e7837603dc148862301f2355469285ff01ee017c0778d51100a041c6a986790e0e353c6a680e71a6208c468580391a4e224c47f86af09422c942b6846e81cf017c0778d51020e354c6a687071a9e349407b8283042206fc05a90f11a9606d44448ff703a6039a083c0f91aaa) (ReplayFast.packedGroup 6 0x38f47168e271cde37141338041171d0a7629585e880bf313402f424f8e0a0a7204bc24f012d04b6096805e85730ae404b42118422025a05fc0bf00bd119626a805e86870d0c232456d8e0a15b231dcbcb012d0f761ee805e85970b2c02f45198e0a14621f5c3eb00bd0636382818c8c6f42b404b46278e0a482a22ec45d012d1896331805e83a31c140e844db89b6017a205c40b012d188e33d805e8c3f1c145df461d86862d3c02f41398272025a1bcc379012d18561a193368c1f0d0c5c1417182e2017a099c70502651826323805e8b6316c402f40318062025a22bc45700bd17f61a188ec8bf3331402f417d82fa017a2eac5d500bd17de53a805e894f1c14253425d84ba025a2f5c5eb00bd0cce382833289df1c1427745cb8b96025a17cc2f9012d17be6768096853f1c1414f45e98686410a2d3c5a700bd094e129805e8bcb2c3c04b45db8e0a2c422e9c343150917461a18ab48b9f1c14a0c40298e0a00a22e4ca8b012d0db61b680968b6f0d0c4cb42af855e025a2daca5700bd16be416805e8b43273404b413d827a025a2c7ca2100bd16364ec805e8b171c144b64589902e025a2c1c96300bd15ee82480968abf230c02f454392aa025a29fc65300bd14e64bc80968a2f017c34b809686c30d8402f427784ee017a289d24d012d050e0a180968a231de404b428f86860a3a287c05f06861d820dec1bd00bd1436382900489ff332404b44e992d2025a271c6d9012d138602f83430ecd13664528096899f1c14a1f44cd86864b0a265c705250513264ae8096898f19d402f4389812e0e2402f44c592b2025a261c343206112fe3bb8096897b4ae402f44bb979e017a25cc867012d0fd61fa80968967241c02f4499929a017a24bc7051735125664080968907335c04b447196c6017a234c70513690916382824488c70d0ca2944598e0a403222ac4c3012d0e661cc805e88a3190402f444f8e0a2a52218c34318bd10a638294d0884f22cc04b4425a382017a211c921012d1086a4b80968833420404b4409a89a025a114c229012d10162da80968803453402f43ff968a025a1fdd3b3012d0fe69b2805e87e71c1499c43f19682025a1f1cfb1012d0f7e9c98096878f0d0c99843c3868616321dbc70526450e8e3829320874323f404b439da436017a1cbd2cd012d0e4e868809687230d0c7d941b18e0a06c21c5c405012d0dc6200809686df0d0c380436b8ffa025a1b4c7fb012d0d9e3fc809685630ac404b436586ce025a1b1c6b500bd0d6e39b805e86971cd402f43458e62017a19cc72500bd0c9e391805e861b1c8402f430b8e3e017a184c71b00bd0c1e38c805e85ff1c5c02f42fd8dea017a17dc66f00bd0bde37b805e85e7196402f42d78caa017a115c34304550b061a187fe85571b0402f42a98cca017a151c72f00bd0a46396805e84e31cac02f420d86de025a0eec371012d0716155809683470d8c04b416d86ca025a0aec2a3012d056e38287be81a30d0c06840ef8552025a063c3c7012d006e00d801301ae530c93340a194f62bf406f8b12813f007c00b9266812306ec04880ef0346056c10681bf03ba00ec0c5809f175e06ba04fc51300d6128423e88251d1e363473e8e97013e17cc0b64091834602840ad850d0a2616f40358b65007606240c580c714fe16341b181c5045a05744918091127d0576412815d08fa21220e2c0ef02b6144c03584a1041a20947478d8d1b963a642fc83f8818f1b3c25d8233018d03be10680ef02b61434289806b0942209437f81c4841b056c289806b12460d2c49f40c7975e212423d846b05e2031a077c15b094237ec0ad850d0346144c080812515a502be057818b03b902860ad85130a1a177c0d381ab048632dc0df857d014211ec23e81fd05822ebc00f850d004a036c65b8e91034e06a428984a107ca1f841c580ef1bf63a5c74d8e7b1b96186c91e91fa81df01ac0778f648143069c0d581bf196e06b40ad806b09422ebc01780a1041a025c5db834d1bf63c42106ccb70afa069c0d581bf0bd2056c106806b0a262ebc13892d7094202841f285e50bbe1434490818b0df206bc2c58dfb02b203bc6d74271834e06a4193420d996e090c106833915661f34786420d82b611e423481a703561434289806b094202841f2802f0bd217940d381a90bbe242c106809712422d042d08189078e159c19387b2841b06a40d6834d1d4e35146ce85431e2d057e0e1805682b70bcc2de806b0522114424a84e10d761b3c106815f034600ec022818b24ce4b5400d806d175e0b5c380827104821bec432815b000f298c0038cc31142329216bc5bd00d60a44228849509c21b3c0af81a30076062c106804524ce2ebc96a86dd0d32017c17b82d704e306ec13842f78466130c178cc97194a037c67042d785061c420afc5bd00d60a44228849509c21b3c5d7820d1a3201149338069291608341488451092a16f403584e100be12841208233040239bc7138e3702be3622106c1dd0b7a01ac1488451092a13843678baf034600ec0c585bd00d60a44228849509c21a6402f82931092090411981af041a18f438a420d8942083416b864502b236c422c8d1085230a4462642d79d9e2c8c69b42b79dee34fc22c8f00843f087c04b429d80521bf431487af05820a72127c6d306c6093a159c7d5159d0a760dd81be825b))))) (q (q (q (ReplayFast.packedGroup 6 0x4940359294808f001404b80470b7204949b88b2f2529011e002809706120d8401180a10086011c0228b6d02ea21bc088899124e104460028043008a05d401183c100fa04442b3819508d60ea49838329233e419c57182cd15dd04460028043008a0f142b1850b260e024a050c005012e0fa418480bf08d602841b0802316f604244a8864112ae26244a24109817a1ac42958a688143025c18480bf0696008c1b082270376028205fc00524ce4c1c14380690ce5028626d846b04a2090c0e9948b05e21ac42b382d5028206241dc8502812f00140118361044e025c19e810f014215f40b893dd00d2499c0dd825909b6331c12840a1800a008c1b08227012e02f4050812d07d2029423380830d62159c0c483e48143001419e802306c2089c08786850dae462436e92bb00460d84001816f10de0ca48cf8837107a1f943f983a90419025e0118361044e010c023804516da15f40ba886f03fa023e0878171030e159c280907881132ba40698aa0804713c409d833d05f6008c0dd82510112023c19d8158811f04ec050833d03760944044825b00460bec00980150092011430a82ff078a023c3418171072608743e888b106760b5c505902b07a63bba047c2ab06c604ec19e8243014241e41ce840a811353bc1a08089011e16440868020804706ec002813b084a028419e8b7b012604d412182fb04a2096c89081d306c60aac29f827f02e208740848111013602fc0ca818f08a216940118173012e0f740684109800a161423383e90212159c1588180826b0014121805f088606ec12d82ab0a7e0fa4084818105620fb2050c4f1042204ec19e82430142065c09a808f1a3242dc08684fa81430bec09d8211024e13c419e806b05fe090c18a8013002a27e40e18045068a094468c833b07ba2f4416b902b11623bcc58280a0862b0bec09d8211024e13c419e83150b36090c933806f00d20fe4311850a862b0614022926700da0cec19042ff8486149490685b90b024ac448a82870f0e1f1c2fc42b1831200ea108c005260e161409d82b10422157411542b1827616142b2822b867a0bec19d81bb0fc20d1412d4211800a04ec19e824305f64c1c1758585067606ec1ee887e8047008c06d822b031e0844158817321fd0bae2c28b7b088e1914035800e82770014175858505f6150419d84f116f60bfc99383150aca04ec08887e1068a064c5728a68862b0014175854105fe4c9c02f84f106360c52190c1bb040d0c6e00282eb0a820bfc993805f09e22dec19d816f133a0cf40dd8a6907ba18eca3480d10d910bfe17584f1067611c417f805f063605bc65f431b88e20c56a3c818e85ff001478680430a8242c4192913302de29e40c742eb85f6276c19d82df867a03040dd815885af001448c8a7113dd0ace17c803b009a2d32151c4430b0a0b2c02f804906090a7e08c8c7b29de01a44de85bf032e2e2468c90d3208e1a9ca7742978b0e046431c4273800a2e6210aca6902ea085422881e1067a096a116c32b1395088e00285ad0b5624ca0dcc0c907250566107820700da499a096c00512f504ae8d791050dba10dc095847f0d32103457840c585aa4b7a057c2ab17a5024610f8363067d017e2c282de80a70bfc2e9400d8ba6075a005c5bf082a4e3a002c0c5000a0cf402f4005800a0bac05480c5001a0244250810f02c236d47b681bb04663a5418a8ed4800b0bac05480c5012236d40028eff054609ca002c091001a3db40628db500a612840dd81e703fa3a547598f25007217d411e81591112224476a9017206621d405d8099000a002c1b793691e26068c7a840538376014c11180c501223a5400684a11b6a3db42fa81591daa1a44190405380a648d404882a30ae5014e062800d05d6024409280af267e014c07d40af815e003411190ae80a7014c219860d0b8200a2057c00d05d6024429d80a912c90036057800d018a07fc5ee40af801a0acc0ff80c5001a0a8c1018848804f3c2453d88051e0900361168201018a16f40968091001a42f4151829e801b03142de800d015e0612006c091052e009c096822d0372031416b86690f9a20443f484b7037607a42de82dd0eb6133400642d785d64cfa0dcc027012206ec74a84a1018a0a5c6da803906ba224443a81b901763b5404c822a845b08b4151c0c50122000c127867c845b08b404880c51b6a3bfc139c091115d08b6096822385d602a2096c027025a024415181bb018a06fc1e189aa825b031402f402784e60f2c013411795ca0b7489980e30e1e2bfa013c2730122088c08b899d1e1a0fc429d831b004d045e139822d064e0cf408b80910b1d045e17580910376017c09681170982134c10f840505ae089a193c0910c06181c06284dc845b18a404882970e05088e139832704e6189408181a505d6088c1b4838b133a445c786422384e6189408181a505d60fc411383e30546088c1b8822d0b610dc61398625034a07141b842238a22088a1f1c09102590c9e0d2832705fe331c0dd816284e7031417580910b7a0f8c2118273049e02a410084de84e7108c2de83e305d6024412780a91dfe22bc6da424f831600ea006c0910402093c139800c89bf36d45818d7285d7191c19e85bb01221b3c32382eb09be308c3c2815b0791191e36780c517b9024606280908c8b11cc22384848c8309ac28e44d59cc6) (q (ReplayFast.packedGroup 6 0x2dec77f807b01c207b421f8c550a4500861f887b5044e006c0b78513008e1c3c17c80210045011e0bb88ce8047002c0a2848702de02f48e8802b089614142cf86b1213e2c744b34021800a002c0a287b5090e02141f88227003605bc28982f9063e0084011804304aa499c2f580bd03760cf402c806d05de011c6548ce11a0a33ec6618cbb050a00fc5c740478086002c0a287b5090e0a1c3cb91bb0752002c18f91130016021421d8a8d280a0542011c02102ee05bc0738c8b006a3e1c27a84f314d2004409f807b0d6207940f681df03b226dc22881ce804313dc53c8c8b0069006e00581450006049c9ae801b00860c3c06c92668017001400580210b0e411ca7790d3032e000c9839167023226f468c8b890b7e1a9a010c005001615a401180471222254401085bf06c215540658a9f01a60ed493f8ae7062e28942438aed024e025c20084190bc6069417b833d08ad011e00280210b7e0d840058023008e246449e80cb0d864c6c2588a41083208a428b878f090e178c8108127034a0bdc666845703ce148a023c02125920d84114808e8043011c5508021008e2364964800b0aae2fa493f8ab1062e18da023c0210f36002c2ac804720ce0ea401d819501921b0c2e88cd9244e03a446680b5169a0be2023c0210016155c9649113000a214c3af83a9007640ac038815d16b618da010c00b0aae008c57a89110fce2254557802106ea18dc54f831724fd008601189111b022a7a005c0050046008402390f5053e0f04005810100760ea405283610b7e03fc4f789110a6a41743af841881ff00140118361011e25445768ae116561b6c31281a50ebe2f52052c00500460f0431e80a501fe2bb45708b2b087103fe1d492992592444c0638ab08017011c14f80230782008431e800b014a03fc3cd87c3062e05e207fcaf5259e05e41948aae814b23644f78b311221002e05280210b7e061405e85bf06c2200415482f3067a06ec57282770856002c20a85e306b60c2c10f86950bd20e9c6418cff1fce33f2052c047053e008c1e080a5004218f403e85eb08720aa4179820303f608040f783610b7e249c04f846104ee096c05e877d00161054288836f078602d42f4835b074e03946608cff1d1a227207cd05b072503de41e82350f362bd2065c5bf119d029600280470042181c2168438808f001401085b90afa4dc495d91b9013a10e2010c00500460a7c01085b90afa20c49b8880d257602d48dc875f013a011c0528aa110be2a7a052c02301a60a141da80cb2226029457340cb95d2029607681270639011e01188d91222245c88986c305023e52010c29f01961b0c002829f01962464011891113de011c2df88cf004212c498d841914821d7c3c78a3f0149032e00280470b7e233c14f8023078200840478a9f15da2b8406983b515ce025c20c81390f1e029681084da812f00140118ae112a6253c4a8909b206a455c55786dd0dde1bac2a587a127ea1c3c8e8806b024e28fc207845b0ebe2a1c8a2408f800a16fc4008023078243d4964879b08320e5c3af902b20aa1ef415084d129aa0c5c5548a8f155624c449685950fde12e40dd833d050a3eec49281a31de1011e14f804700fa023c01188d912221b0c48b9113050209b4075408f800a008c1e090f5011e4b240388aef154213245f48ab0811f2bd454f92cf074a0a145578089837203aa023c33d008d01c697d8ad11535011e0118227004210fc03580050142073c36e8ae5087e011c2428105056e13f427a829323e602f406080350d621f948a34047800a2b9427c8633198e4c1c381833f088e1a3c05e8a6901b605dc36a4021853e00140118361044e1a6401085610f2e011c1a5809721ea01ac0528071090a0adc1428aa1000a008c34c836121ea0294113808e80e300141b080210f2e011c04b81bb00461a6487a80a500d60d2c03884db0112008c1b082270d321f9c8338809281a0ea41e782170076383c45a8ef6814b23644f789110fce507a038c00500460d84038891911b227bc8cc891080e3001401190f506c2089c34c8071011f1f9c8338809281a0ea41e783b50ebe00ec4f18a9a80e300140dd807d00460f041138ae315de2cac86488e9081e040421e831703d63abc7478f61290a49fc5c7404780421e5c2b0802306c2089c023807108fe027c2e2836305560cf41128eff0dba45a441e83cf11b101c6002802306c2089c0108561008e157402483e90c1a0cf47048125101a043c3bf80f92856013e194899c808f001407d800f0c1a31542be842c804300140118361044e011c01080fb014a01c402788e1067a023a038c00506c6008c1b08227008e008407d93dd025a15f40078443048e0faa010c04700460d84113834b00d6028401081210226032c424807113e206ec12940cb82de02f48f380ca8043008c1b08227008e01ac01080a18ab6322c67d84eb1a0900860028361012e008c010824d0a3a02f406085dd231201ac1a58047044e1ac405091f301ee4c1c22484f308a223ac01a40f7818202f426d8445088e135c228875b1319028600280c1017a1ac42ee8071243e29a44c69307055a11140be4021800a008c04b83610a3a01ac1a58047044e17dc42481751a322d34155815f00e2061c0c58567243e3ff4983844508a2008411c80f70b960c441dc402184a221bc07f8020812f) (ReplayFast.packedGroup 6 0x20a012c9e10411003600280070afa02f406081bb024a150419e800d004a144c018802b00ea08240ec8879044e011c0b1817d0efe2ce2023c0050afa02f42dc8525008d01d62be843905520bcc08e8b270efe144400a403180160cf457291e7044e10e414880851ae50096002800d000e15f405e81bb024a0cf42dc85250bd2058c59c875f0efe00540d691e7006209c41428af2802b02f406081bb067a17740be82f30412083c0ec82bb0d650036003857d017a03040dd81250a820cf42dc8525002a0a14012857f08722dec406937125761d7c3bf806b08ce008c2f4800d06c600c4084817d0c620892018d3bb137d0096002800b028a15f405e80c1037604942a0833d24ce027c09f806d00d20654012822700620aa4179921104060e2c59384c51362051c59e4031800a04942d0800b028a15f405e81bb067a16e429282df062e00c4023c45523121632018c005001615f4092860902c604741b18b39257600c466685d50dba2c1c0028b6115f62d7a012c0050afa02f40dd833d0b7214940234015800a002c0a280070afa02f406081bb024a150419e85b90a4a0054933809f00b204fc0368069032a2a3401280478a1e17a408e816325762c9c1b1877f02fa0bcc66685d5078e114a012c1bb067a089c73f8ea51bc24f0c4508f011d82080c0d184c4802b001c2be80bd018204942a0857f16f6203495d8467002a008e289802b07fe0fc415c818922a5005600280070afe4aec0359371101a10e42be80bd0376150419e85b90a4a17a40068363044e0f1c07a8af309ae0bdc51e4007800a00540118007004a31a2011c023002a001c023802118ed011e0118025044e000600283290282002c2bb90f5067a06ec26484e111d2184c42c843902422b5400040258042008e0028023002a001c5f68bdb17ce00940238be101a62da2023c0050596017c049840d21624084965861102023752012ca3f16561d7c0808cbe80470094005812f063215dc0118156804b002c00a800716ae2eaa00ad2cf0029008e03e84f0802b001401280070016051402382fb06760cf40dd84f129d6081c03680750ef6008c00a852b022618ec933832517a20dd41a180d107220b0402f808f0c3a135c44c4023800a0bec19d833d037613c4a75820700da01d43bd800b028a29a412d825108a20fa430c808f02b2004c09088e10c2a2f440d180910ab21f3c0ca83d10192008c78c8b1907a63c02048c33d03760bec19d94eb09e2081c0368a6904a2096c03a877b001605140478159002618540908bd10346238429f822b042a061c3418a0b07a6294a047c2fb06760cf4a7581bb09e2081c03680750ef6096c228853f0b0a08ac04d40758016051445c913324ce29a42c280af04b60d8c407407189e20bec19d833d0376081c03694eb197e12f48998bf30d7e1eac3d485fd0711011e012800717ca06ec19e822716ce00145ec828501a649fc77f8bdf062e23a40934025804a0dd419480210b420cf45d6824f0725009600280210652002c0a283c11066001c0128283050a06ec5cb8ba304ba23a4309850f087221641038301007500961eb83a9065200840a0803b06220afc1d7815c8043050428d833d07b9006e2708858800f4b2400381cb03760cf4128801b29163464718806913e1006e003802500360cf40dd81cb004236346cc825f0bea0a146d681b3031622244248d7f202e07ac91d8d908043001c012801b03760cf412d81cb00420e6406480df109239fc78381eb007217d41a88ea480431ed400380170396006c0dd833d04b600941288243015e024400f8309004601ac2da835d112623742fa8021008e01c442481eb1ba501c6121801700160514127818b030e17240e283fd0c32193424382c91d4a12441e78eac808f154c2cc852b05e202844678a02804301ac01281c707ee0082012c00b0f364bd2011c2171b96062c74540218c42002c1ae8889111e224c80b83e111ba0e340108de11bfe170c0a74021800a4c1c00581450f6a121c1278187243e1e5c8dd802106fa2c4c44d88f30a5e029a010d2fb001647c40e6401f9bee17140c589ec802f005c03b401b8396001c005831f0f6a2a9c6d0801703760cf40de8ee510b2037c1278de6802f05741c980c7049e1722003c7b50036005c1138005000e448406083f105f2008465889d307de007c0bd801d0d4d0086002918922420fc40b78177006a144c84a855b0a5229a42d3930700d610e45bd8484800f0fc410681dd044e07140778a69003e062c0028177017a06ec19e817d148e07640038034803f001453480bd0182000c187930700d2278421c8582802f002c3da831f08ba005c00f816f0a26011c1b4836b017a29a42ee80212312287c0d0823705c21e5420f8605039d00863da836903760cf40be881b05e607644b3820902da42d40ca401f800a11741b48e4b00062e24983803b0242044c1678365017a29a40be806b067a0c3c03a807316f611940b14017800a007c2eb81a9004a005c0d381ab0a3a408406d816f1cc637147168e270cfe38da00dc0b50f6a002c010845d003606a40d381ab0a3a05bc0018e2d1c4e38dc09388a120f5006e22e8369003605bc02385130e1e008c0b6836512ce206c0be4023817a0bba010c3f100160c7c3da8227003605bc28980470e1e0084093844316362c7c24e802b067a))) (q (ReplayFast.packedGroup 6 0xc340dd85d30c2e13540bb840480df0014000800b028a0304933806f010a02d407280c900a64c1c285848b03760004005806d001a006404280710c7a080c2a48c2e80e300140058007044602d419e8145039e081c34c8317096a2c24034ca59244e1db2029c00500024c1c006806b0016051419e806d013e021419c835b068a332c933806f00d20fe4a35859b0376081c30b8317177a054405f81010fae15142434019803200340108226803301c400c800b0002021404b806b00a635a420881bb086a0cf40038d2b2322285c148942080a70004038809700d60cf42d784bb0016051403681bb0a660ca42a18b270076048410382dd090e014c52e80be812f16bc0058085028a35cc24c809f098e01b404b809b83763a5204bcf770b8a050400680070bfe46442b8832909b20d8c22883130b6e456a036c00b028a01b2038c005001600040428145260e35cc0388eb300db01b40f081eb20c2499a038c00500024c1c00c82e5067a3bfc0389149014901c60058085000e290c46a862120f900660028007001a24cc50e8a190016000404285770eda050400c8a6500e24fb4064819507260ea48ab90350a961e843d186eb13a901c600280070eda003450d828308e900660058917222633641ab40018002001c006800b003201c43da8227012e444c1d4809b0de243ac01d8b4b0ed5026e88983a9122e1b742d1859b000e489c06984b104fa284c27f8127093a233c2e68eb2812f1e6c0058577000e05143d38a9314da034c09783bd1f1e221409885930be247ba038c0050032001c00680971266250c2a0807112ed025e0028007012e1db40b58541015d025e0028007244e296435b854100e227aa00cc0010b46166c003800d27ea456c05382270032250c5178075024e15c4467870f08a20bdc0ce40198002168c003800d00321e9c25882f88033003488980010752006405382270786030c299401982ba0fd2000c00d0002025c00c8b1f073a026c113800303161f9400387e70fe61e9c7a883bd05f22a4a04dc7e50596017c02487f3055e12ca00cc001001a006204bc001001a049c00cc0070fce1e9c06989e680030cf405081270002026c0068227000e025c03a879b106e32f400c8a43244e12c41c98a128033002c00384d107520f943cd80d300d62c9c3b590eb0ed215bc89288230de20f5418b834900320574276409b800e003409380970b0a040c04d8007019a290c91391b71425033600380d300d64ac4057c0710ed500060938001015e1e5c41c83a9007632fa000d4c7000e003403a879b09a220dc1d48cbd0002290c91384b104da0acc5094001801601d4003800d197a089c04b80d300d62c9c3b590eb00021bc2057c58502061f7c18b81270192001c0068097019a02bc65e8103024e032400580db220a01ac21b854d06b223c206dc0071486489c8ab8427142502be003854b0f4a441405740cd800e46bc41b87a5015f0cbc50940a1800a001c00680a1143624cc04b8b1f054e035c06c86dd122e20dc53287970545028619e80070006028458f839d08860a9c127818b080209840578f770b8a03341bb8513118a1c3c5a1802d0386066c74a40cd8b8a118c7c940af800a0984221840101b2035c0068227060e0b2c151805f080e332c3e590b1022d0286003800d0142279c52192271426029411380a78b0a040c8db40a5800e00344f3922714263bfc66c84bb149902860058007001a034c6c587a71352269436e80a1044e01d47bb85c51a02043c26886e9166a18f41a488c9110a0efa050c00b000e003411187a7091a161408181d702561a641b182ab10122bc425a880f081a037418b92b102a214bc3b5409b997a362c4f34097800a001c54480d30ed9024631281a507f901d6003816b01a62932023c16f061d00361b0882f0fee16fc30e8418800f001400385bf06c2002c00688cf067a06ec572855f02c602d40b780bd00ea0e5c9fa8329008e0dbc5348a25019a17a40ea8a230ce62cdc5bd930719ce0f4c5eb4075801a001c2df88cf06c20cf457281bb0abe02f42ee816f00ea06544c28007067a06ec2af836115ca29a42df88cf017a177403a819502c622c4003800b001a16fc4678361067a2b940dd855f017a177403a819501a205bc2628317123a025c0488b7b084a1d7c93f91a1278a04bc5b340978376058c57281d9123a034410f85e28123001419e855f017a0d8457285bf0412288c317807b05520e0c2258a470b4901d60028075000e0cf40dd855f017a00340b7836102c62b942df800b028a233c212818b0122280c38789e1123a4d9c10485e10f220aec21c862b090e021463f896e8123001c19e81bb0abe02f4006816f06c2058c2df852b0bd2144a03ac00d000e16fc4678361067a2b940dd855f017a17740b781630752065402380750686144a03acae50bba0ea40ca81bb02c6280c48e834326ce0aec2bd4047a7ea280c4f088f4801b001c21285bf001a0fec1bc8143129206dc3c7877d058e22fc16c849504621444018c1d905e6081a006c047001a00c400380090b7e0d8403a82d3059e247203ad03b000d011e003903b000e0c8c089800d000e0d840058145008e2b9453481bb00060d6c16f8b7b041d011e00680318326000a006c0070b7e0d849c78829066e32d45c482c7117e391464d834d046238da003c007001a) (q (ReplayFast.packedGroup 6 0x45bc0004135a25e0002098d053000104be89c80008257439c0004127a1d20002090c1b1000101960028064823b48d4000411b8c86000208bc63f0001044e145800082231b940004105800a2f6a081c6a3000103fe383800081f31c3400040f58e120002075c6a10001039e352800081cb1a6c00040df800a1aa400040db800a408206ac00518d1033600283808187001457040bf800a2502057c00513a102ae0028aa88153001453240a7800a2962052c005143102860028a1a812f001456d40918e220002047c005126502260028a5e80eb001448c4071800a2b8a037c6e7000101b6144800080d302a4000406382b6000202fc715000101660028b5e80a7001454b404f800a1db2018c05300020014018804f13262e62027c03100020c7c1458e41075200d401d804e80630014000828b18d2296c01a8031172d014e002800105162f6c4e88bd9063e3904021c3a9006b00ec08d401b8002001400d803517b2264c5af403580020a2c0ad8eff006a010c00292c9018e17945cc4043800a2e5a01ac00102b60ed47a88031a25e031a00dc001000a0a2c00d85550b0a02140188bdb004a2e62018c0050062008c5af4031800202141458031004a0014000828b172203ac45b81b88063000414580eb01920e4c28483af04c50096000912f0111006e002801b0b7e008c5af89af065e1e1406a865d1fc9008e00086e5051644bc38880218d3214e200dc001000a2f6c054823b03062e6200cc0050aa61564596400da01e0002005c001101a15043c8933e800f15fc94a4001800a003400085410032001c212875f001624cc4bb8a93147e502c206805f13ce33743d3400b801a150400c8007001627ac913876a80170014000875f000e003421282230fce202434c801b003201a400580010ebe1b6c0808513001a0cec17d8577000e10941118a3f067a06ec25c82eb13f2058c1d081a309c5006e002800d0676150400c82fb000e109411180010ebe426c3f98a9314b227ac40486db281628fc34c833d0376040420682eb011e058c1038431017a2b3200cc021001b00043af800d003628fc29680191036001c21c8023004a06ec19e932b062e4f1444f816b077a1ada012c0010ebe001c00589431f1e2a4a011c00b001a16a42bb84c900021d7c006832900321b6c080852d0376143c42c401b800a0064005800d00021d7c36d81010b5214b42bb800714ca3e3c52c8329067a06ec00d84c880330034011800d0a5a002c0a28019090e0094003800d0a5a002c0a28019090e154c000875f0db604042df81850efa1e3c19e81bb087209dc01886b72136144c288807514d207642ea4031801600043af86db0202061405e85a90aee17a4264402580021d7c36d81010b7e061405e80b50196002c000875f28161b6c2908577278a1e6c0a681490f7a03942a885f30192018c17791ef0752139c41e4019800a002c000875f001a1b6c08085bf030a02f405a80cb0a4215dc00380230032021451f8bd701ca299414180c909264f143cd81bb05de296418b87bd04ae0bd2011c0010ebe1b6c0808007145e267418b93c480330014000875f001a502c206877d0032009436d81010b7e061405e903b0f1e032c19e81bb04ee291c018848516f629a414e80228063156c22284150069009631e8075001615dc000875f16150066093844309b610040484015827a29a2006c007001a0054525800701a61daa00ac015000a15f405a80010f221dfc3c981250b72149405e80c1067a06ec00c80310356120c28885130bba06541798a79004900c62be80bd0b7214942f44019800e088c000875f124a058c246869912e6279a00ac00500021dfc092800b0afa16e4292875f000e286c5328f8f14b24fd419480bd067a06ec2d08a690bd200c40be400d800a002c000875f000e003450d8a6507021e4c3bf8f8f14b216bc1fe849b13621a4c0be400d801600043af8007001a15f44f48f8f13d6005c258876a801b0014000800b001a01f404281270886005499385370872003a00ac4390a45003605a800b0002001c07280ed01920a0c05e80c1001a0d843c88ae513d20bbc3a7879b075203e44f5400d816a03940648015001a02d407680e5019202f4060828300021d7c4b9869915ca0bbc1d48007222605ac1378234801b030405e800b0002001c51b894312ee0c3c3a785250b721dfc549800d0725005602180b501da039406484e500021d7c00380bd002a28b45188a2f13d20bbc3c883a9128625cc83382350f421e8c13786f2802b02d4076828301ca032405e8043001615dc000875f028a1e6c82a87bd062e18f4a7582df061e0bbc5bd816f0d3d00362f480148003002c0008085001a16e400c81511b0a2c0200cc00d03760c5c09282e2801b06ec00680010032002c042857700a60c5c171810102a6152419e90e080a700140058085000e42fc580812f14b2103c4f5400d83760164000805300060034036807102de01ba038c33d04b609c422f820680df117c1714059800e00040298003067a01b477f81bb1eee3acc74a85ff0366222c454828d04ce09941c78df680a70014000801900160cf40368085000e01ac02981bb0b6a081c18b90bf160204bc52c840f164e27aa029c00500a60004983806b0016051419e806d013e021405a80c101ca499c064805900de02ac17b82fd0612) (ReplayFast.packedGroup 6 0x2004001806b04a201a40338e62814b4b3c00340678376019a003c5ad000e1504066856b007e029c2648135009d026603487da80eb2004034403f828e013a003c5ad015215d40038075007e03343b48130807f02a42dc81d50afe20343af8130800f411c08c8801044e00fc003815712b500fe2d680a90aea03343b48531081a04644008227062e0a5c097825102f22fd2003c00701520cec00380a90a8203342b585ad089a3ca479280eb100a094429894b103763a0a003c801007e03342dc8125025615fc4068037000e3c9201fc5ad0aea02948c287690ade049c29885470f3e1e643ce803f0236029c881832901ca3ca2020c027013202b47728f2902061134792806b1e464b9411f82311d063b1402081b5231a223c1f0837d068e0f62056cf2901f203d47938f251e560944002847d01c1026601381bb1d061134792806b1e4601040da8601231a223c08983e11dca0df411993a30569009e05680270b6615d40984027815a07640138801044e039c3af876901321d7c08981ef1dca0f647948241075200ec171409981321daa056c1d9004e02b40a4816a815b16cc073816b13761f9c0cd92cf10122e745b3875f27ea0e4c45c870e804f200401380ad006e039c1138099012202c4088876a816302c43f3819881631da4088816a815b00dc073822701320c5c089806d02d63dc43b54099824a001c0ad8f72804f052401340838752434c8154027862e044c1ec83a907fe053c36e80e700be05c4194804d004e15f456e402783760ea41ff863d00d2039c01b804d00762d3410680391f0215c40138e1f0a5e01ac12881fd04b2359202bd1df04a215fa01bc03703fe00dc302833b05a60b4411380570efe16e40568163000e1ebc12b405785a2087415d82d3040e00dc302833b265e055c40d87950452080c0f68529136e1d4c4fc80bd00ae071c87f85dd08861c3c0824057843a02f44fc8605040e17740e28002806f020c19d8317044e0b4c16882bb043a15f414181fd03ca055c40d851d21fe08240df80b1049a0944035844300ae00dc0e8870f0ab218bc0ca8855035e00ac1d4824b0bf6026444888751ff202cc07383d9231902ce20d80bb1b6102c6090816081070b4c19d82d1010602c4305815701be1a1c34489b08163089c0b181cf024202c4003881a81070cec11382d1057602f4060823103fa079406a90ff0166020c28e815d09f6093407d40b3a1fe089c11880b3031606243e2824d04a2001c221851d020b01ec53440d5844e02cc08381dd1042168c0c580c3049a094400384431036085428540c39bee3a5476a88a11d65001e128806b000d02c67b98eff01f23db2056c60b02ae14940c9409784a2025a039d3430b8900e6119863d021e01ac77b82391cfe17d4783861b2312366401c8a7b19c202b40398ea5047a222444788911126405c1f08ff911ba49146f081cb053604a410e8f0906fa094420e87690c9d02b6119863d021e030c05680b1049a142c1288442818708cc31e810f0c2a030c0e58392818708e411991890c2a3384094821d0a8501ce31e8233021e338406181cb00e60a6c0ed812902d9030e31e8233021e462442480c3049a454498240c3846646246cc803910924c140b688010bea480430a837c817f3d540c58854815f3bfc74a8d7303d2267c75940ab9dc2294c43d4097849a01ac22188f08113110c12640718b7e0c8c0048821016a012c20b80e88047044c01183a9075600c61ff803b0111008e0898d2f042e277c0a38a9e8037006c0118031022601c403183b31a5e085c06183790b121022038c3ab070a085c4ef80c28063035410b83b104e5008e00d8113076634bc4ed814700a5006e011801b006202bc05585bf032e14540c640318046006c0188070811301341ef4071817e01c402980d3012e00561c98077049e036400a83de80e304d4029403193be008e00d810500e2276c06a92c90841006e00d8031049a09442218023020a15040ef80cd065a15dc3d680890b0a05042b3859908e60bac0dd822f119e0424631861280470944011825d8b0a0cb43c28f0d1fca196c3338415157a20ba011c02300b100064f2800082c305840004259852a0002002c0050b8e000212bc9b900010956002932484a71674000409d800a0272128c0050ada0002126c001000a14620c6c001000a0632122c005085d08de002854e846b0014216422b800a0dca114c627000108960028330844700145e4408d800a02320e8c00503a2000210fc00525b5087600080050c3d04ce00281330001085e9438000842b129c0004211a6920002107c333000108262778000840f000400285da83f7173c0004029805200020f7c9cf000107ae00291ce83c3162c0004199833200020efc00521e907664e0800083af143400041d58af200020e9c8a70001073626780008397001435641c7800a0bb20e2c4cb000106f6371800083732f1400041b7892e00020d9ce41000106c600284828353335400041a7a77200020d2c469000106861228000833749a400041938002001422c4183872a00020c0c44f000105f68ee800082f744dc0004175800a10a4000417187b600020b6c001000a0fca0aec005264d056e0028b3882af00141db800082a700141d1800082a34bcc000414fa22200020a4d1ad0001051e86d8000827b000400292408277)))) (q (q (ReplayFast.packedGroup 6 0x3acc02e93c307622e3a03ac01d088601d458f859f078a210c01d80738312018c039806880eb0184127832300d101860c285bf00d1007600e81970005010e0b78002804b01849e1401d8012044c00e852d0afa150409280b503c2089c77f8e1b048e08fc7b98e9527b200f4447888117ae042a00ec043003a07fc0fe833b004a032c122806301f500960138227042223ec6b9401d8012001c001802500ea089c49d83a9031637dc03b840f1eba00740fb80dd1b6901de013800915de05ec63b40758012001c01281bb0006032c011824500ee24ec7ae818b081e01d41c9807f0786075a03fc0c306021f1203bc02500c501d60048be513ae2aac57f83a902f5009600480430376000c08980250196179c3c289c91e1a44cc0b7824f23a2068436e85d90a0e308c34c8090804b001c013806912e23c9411a8f5d081e2e945778085004a0882021c0090006044c77f80430156062c031806901961e140dd81591e1a32fc899865d02de06848e84043800e00240898eff062e0cec19482270046032c1228ef5081e275c02181b280e7161459987c90455019e00481131d7e21ec1738edc80b3044c0044053802e0944006402780ea00241cf80590dba014c126801700ce142c06480070012009c08983870091019e003802700a6093412885850b46126c1f8847307750166003800901ce0156089809080a7001c004811301ce200477f8f7302da091c120805303423dd2029c009000e044c77f80e71ee6091c6da80b9016e090474a82331daa17141ba868102fe086a024c25108e6025a016c0691dfd005e1288088801b161c04a800e801300240cb8017001a00b2004c017001a0024016c1350d8500264348017009200b4004909b045a014c307800702d2231c03e810d023e022a029c063002e426c116802d0b7e145402c402d802e04d4003802d0f4e046446380268093005c09a876a808b1b2c3c0882e807f0944599824c802f005c01f9041032e00fe00b8143001a1b0c0a388cd002a034c5204017802e1084016c01700a600b437887a5066a419a016c1d9000d005e003800d11b20764361400d802e00fc0068007081e502c595875f15b100766b982371eb900360068017007e0214012876a801b00fc1288085001a00740de802c803b0474006c5b90a4a005c0a0803f04a2021400e802d034a1a3c00685df089218a44c08063042200940b5402d9eea35bc0348063011a14f200ec5b9007e04440ea854102d5005e00b813521361bc200bc03f04a2021400b805900d2018c024811d037a02346b7401780aa00fc1288085002e051400e8801008a018c024808d0c6a34a41bd9191118a17b45a1809d005a092a024c007007e14f409c876b028e27aa022c007100235cc0468f5d082601cc04d401d800e09440348d731a06027c0248e1b02e605bc02282e9003a112c8e88fa3034a037c04e89ac809309442e28377118a2d0c0338f5d009204b40dd8f7311ca3a52033c00704a2104c9da809a80ab00fc1288085028a036403380691ae6171493381c300923a549a08f5c809f093408e8efc807f01dc0278063005e015451a8a39007e1e9c088813502760d7c08b811b205e0dea02ac0070b7e01dc02a804f00c600bc02c8443011e003c2b4857f01321e6c129807f0ed6517c3de9009062e1d7c8c881bb14c102660318059145e05ac0a38135002a1ada03fc00700ee0154027806300b2110c047800f0ad215fc27285bf005e1e6c129811702361dac290837f232206ec4628d2b00fe110448785510de2052c1948040811f013c031863d12be197c2df80630aee04ec4d3816b082a1e6c59487bc801f003c0358484809f01dc2c28473009e023c1d484730b0a01dc02a85bf012e148c11581550446156c0fd81bd1ade40d40788f6b1d260dec13d915c811f11cc03b8055007602642df809705d606140aa848f011d0266239858500ee013e034804e80ef001c40080e70b66009c3f3833b08e602643af880880ab005c5bd807d00aa01dc033808f031216fc06880a1049a047402c81bd01e233fc0318df506f606c42c288c11da6475c2448eb081432dec04780d1028616fc050816f018a127a050cb7b011e03440a185bf0d3e0612047c5bf00761b240c28a6904d6018c1f24067802e061c0c5806680ef01f402a807d002e050401280670752062c063817d20ba40d482d8a4302d61b743cb84430b0a1dd2033c5bf00760654835818480ab015401f874f15261e9c012c06d00490156034858508e6013e11d8052802f001c00b806900aa00fc02780e700ce050403b87ad0a3604d402c81230ed632c41cd8b3280cf001c02787e70b66039c00b8069000601ac40481d90ebe1bc402b90110ed60ea401d88d680b309340de811d1ee9013e00b804e80ab001c00b87b5004e013e02780539526051c3d3404f802e01dc09a87a6807f001c0138942803709440014017800e005c03185bf0b560c8c05a8847196204a409a882100760ea482e816a802f16fc41081010f0a005c079818c802f3c3418b832d2002272a003c017000e00fc0534007802e001c04780a1009e01b409a80c70069005e00d8007800e005c052818300b1005e0298067002e05bc2d04017802e014e054800700a60dd43f68385034e413c1d483ad0ebe0154299805880a7001c1ba81a7075a014a054c19700cf) (q (ReplayFast.packedGroup 6 0x8c411981851052019403940118002171468185bf007606547c989a30bd100160008141028600541c980c70322093406485e5003d0006008800104a2002c002802700c10046000801304a2002c00c801100de018200cc00104a2006c05a857d0032040400581d3003a019c02d8481006d00660008251001600640e9805700390066009800100ae006200dc00104a2002c009806d00363ebc008401b800201b45eb40138002065c00d400180d20134017802d000209340dd801300523acc7b9802b1d2a0a0c9ec889110da04747ba816108ee07fc0578d731e4a0104019805d010d00a62bf85b9009a00b4000824d1a0607a40f3816104322652009c24d00260144126923903d20582009c24d1ee600ac74a85c51d6601441188db500aa349c444888f202e0f8401e805300520dbc00980da80a73dd40b09245043e41e46fb4051837e030412a80db00520582026c02f00020934306813d004e3dd2017c001049a00b42e28d011eba00bc12382331b6a3b54026805100a623140414053800209340dd8e9502ca3d72017c001049a00b40dd8e951eba17146808f7300e6014c01782311daa06d444783e1010700f41aa83530b2d00b60008059049a00b2000c069000101ee23d807a8013020c00440238046002200fc01f0011001e5f9800681134b24004407d908e001a03cc8df000d01de0dc8008804f009c0d44075834e0022039c9ad000d019e5ab800880c32bec003405f966a001a02dca3f000d015e595800680ab02e400340538946001a028c4a5000d01362558006809716ac0034047863e0022020c319001100f6013837c807312bc0034037804e2f82017c4a9000d00ae0818006803b009c6364019804e2bba008c02715d1003e1d78008801b0f640044005804e2e7a000c009000e002c03580010022044c00288df1e0205b4029800d026600643428f06801b048401c4005804e00240038011001601ac000800d1956001401d8b4d001e130c1e6836d09d24b940fe809702be03bc124400f800e003c7aa4005800e0034000800b088606ec0df81ab00d623dc00281890316007423d809316f600ac06281a3026d00ae06883c3247e0484285401d800e0024005800503160ea40068001037606fc0358cab0226239c05f81af1a1a283c44783e1003a0c5c1ec401d804e0044221820b039a0df41e1850a801f36b42568f4a801b110c008800d00021a64119800f00330024013811302222a846758b69003a0f6418b831f00322eaa00ec009004e0ea4261803b169a17ba00cc585103d003e02a8008800b001c005801100d600046c48843196a398c73780b91362100c25685f31ce609041198e27243238dc0cf8213267a222444988dd000a39d427e813d031e0af42eb8b50800b186c340864f11b61ed43b181571ced00060048001001601ac0898005044e3bdc008800f1c7a05bc7078205006e06ec78488b51cfd003e005847b0055001605a80110016025c03e80190011000600480b50022002c0898001012e01f40764001801202d408980ed0016089c0a98011088601f40078559003a05bc000818f000a39d200ec0090016007401b806b00ae044c28e804d00120c5c08993a2803b0024003800b044e054c05a8011022600ac2b4846d0b0e15fc74880bd047e007402680e90752032402d804307b200bc081803d1c3a1f0474b403d800e0044113802f02060ea407f803d1c16053407b403d8012009c00387c10f72386418f933d0ede4672017cf791d3201e470f402b8022110c007807d003b002405a8019822603b2008c00b08fa11bc23c803d0022006400e847303d208c40ff81f5005605bc94a8178805700240898d2302ce389c71b8e2d0a3e03a200ec01103fe00240138011003200f4005846f1b62325c23e8d1108f2362401784431b420f346d681890ace1e5c0fa8d8d0c0248cc44783e120b60df2008c009007a044c00880691b31004605e8207001611f4221802b002204fc06c807b008607b4023801d0081011e221800b08fa036409f81e300f5010610382ef02c62cfc16d402b8182081c005844308f200f402080c9008600ac2ee82ef02120c3c29590ff0c5a05dc7d1875902ea072407140438096011a020c009022603a201ec009001611e4237863d0226110c05a8041007a036406b80430d32017a021c009000e090c08988df04b6089c3e4806100a20c1201ec009000e010401e800b08de044c2218ddb095a00746ef4041800e00f405a800b08de11f42218019008237cc256801d10a901060038009001602d400c802f08de18f408981ff00be1a6425692e51cc60f340c58f4a807b001c05a800b08de11f422180c901ba0064473801d858605d200cc473044d002e004800b022603248138074801701d40608009000e010c00e80750226002c77f8df71c3608fc12382311d2a3dcc76a803d02062394051948911123acc7fb81e724ca35cc06781c103ca1f04020400b803a2c7c2cd8043093a168c0ce844300e60bbc00c81ad03562674005806703fa0892039c01d163e166c02188210b3e110c0394043808601d60048007004e01d46da80b902263bfc2e2801d00ee067458f8df7093a03746b9820103e6079c7b68e950426223c06183e106de0df203bc0070012000c03a8db50172044c77f818b12763d440f881fd03fe079474a8d731eda) (ReplayFast.packedGroup 4 0x3240c580e9016a0c8a009c00100b216fc0ca803b0192409c0c24009872e0002002c00100060c5c2bb804b0b7e01640c282e3016a1d7c08a80ec80070004001800500b209d40048a8f022204d40108090801300040018005002601640388275028e00240be909b153200c4005818b04a20284024401384ea24a40a3892e800b0004001827500462a3c03b8aae8007001400180010016094412e4003800200140a0851b00b216fc001803b0101000e08e824d05ca01640018013002a013c6fa87b71ade07cc10081e71d263dac0128eb0802b000400287ad03c20cb43c28007036d004e0008141000a000c28d80bd00862112008c23f1391000e126818b0005001602c8063000a0044005801704a2005400993f51c7a062c00c81ad03562bca00cc00100b2338403581410032212403c847b0a4d0066000805919c205042df80bd14d217a4579830100f60c0a00ac0010022018c0a085bf007606541f2818501b20a945344013800200442df82750026062c410810120be0ca413480f28027004403183a9000a098c00083290376002c1288b85002e09d4653946b0a160f9c1e481f90d32091c0a883c516f6040413486be8023018c002814100b209d41268d011dfe1714008820f0006062c6fb80131daa0d541a9827900be2a62009c0010b7e))) (q (q (ReplayFast.packedGroup 3 0x34048804702222d9a003c0090282004c1d49035000216fc00881850282004c00a83a900ea0164004804b0dba001c0058673002e09447d2850b0bd2006c00085a3091604041f3938f0ebe0b1c34c86db15e600e499e824119720d3c7404007800216fc00881850202050400980150012016412681e1036e1b6c003875f00c620a477f81bb046601fa003c00100b2050400983a9001a0c5c3d68785000d004600180010282004c00a818f00b20ea400680b502de2f5c076814d00321b7400e824d1c3638340088062803b00040258141088619cc285807d0037018c0c08b328033050400983a9206a002200ac00100b2) (ReplayFast.packedGroup 2 0xcec0014009896e0012001c001000609d400285390d72050c2df8367008a1e1441580cb01fa203c2a98585212a00fc042800b1a860b140f540058012022400180010012008c2bb804b0b7e0164031800703c2003c5f2800d0376001418b8cd3051d0026000800300b2018c003840902861a6401180350752)) (q (ReplayFast.packedGroup 1 0x1e1401d89268013000c00780590019000e000800506ce01643c28539000607741b6823907520b7418b800c800700040a18005097e14e435c80090532) (ReplayFast.packedGroup 0 0x8007000603440028009062e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42006 : (runProg 6 (evenMask 217) (s42006,get4 s42006 0) p42006).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6345 := (m.poolC false [17, 63] [40] 0 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [40] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h40 h48 h63 h64 h78 h79 h84 h87 h90 h112 h127 h176
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u176 := posOk (f:=f) (i:=176) ((endpointIff z 47 (by decide)).mpr h176)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u206 := (R u176 Z3758 176)
  have u208 := (R u176 Z3759 176)
  have u210 := (R u176 Z3760 176)
  have u212 := (R u176 Z3761 176)
  have u213 := (R u176 Z3762 176)
  have u214 := (R u213 Z3763 213)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3885 u214 214)
  have u77 := (R u109 (R u79 (R u78 Z648 78) 79) 109)
  have u136 := (R Z3395 u211 211)
  have u140 := (R Z3434 u209 209)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3618 u214 214)
  have u164 := (R Z3654 u209 209)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have good : Claims4 f s42006 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3158,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1034 84),Z4539,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1678,Z5721,Z1678,Z1678⟩,⟨(R u49 Z2532 49),(R Z7172 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z152 8),Z3417,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1168,(R Z4955 u22 22),Z1168,Z1168⟩,⟨Z1885,(R Z6005 u40 40),Z1885,Z1885⟩,⟨(R u49 Z2694 49),(R Z7443 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z459,Z3818,Z459,Z459⟩,⟨Z1397,(R (R Z5425 u22 22) u87 87),Z1397,Z1397⟩,⟨Z2041,(R (R Z6669 u40 40) u64 64),Z2041,Z2041⟩,⟨(R (R Z2838 u87 87) u127 127),(R Z7681 u64 64),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R u78 (R Z720 u77 77) 78),(R Z4346 u22 22),(R u78 (R Z720 u77 77) 78),(R u78 (R Z720 u77 77) 78)⟩,⟨(R u90 Z1546 90),(R Z5547 u87 87),(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R u107 Z2271 107),Z6902,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2983,(R Z7851 u64 64),Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3198,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1078,Z4564,Z1078,Z1078⟩,⟨Z1768,Z5753,Z1768,Z1768⟩,⟨(R u49 Z2579 49),(R Z7291 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3519,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1279 u26 26),(R Z4977 u87 87),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z1943,Z6154,Z1943,Z1943⟩,⟨Z2745,Z7503,Z2745,Z2745⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4061 u22 22),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R (R Z1434 u20 20) u26 26),(R Z5458 u22 22),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6773 u16 16) u40 40),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2872,(R Z7747 u64 64),Z2872,Z2872⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4378 u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u90 (R u78 Z1562 78) 90),(R Z5573 u87 87),(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R u109 Z2323 109),(R Z7000 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3301,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1134,Z4597,Z1134,Z1134⟩,⟨Z1807,Z5776,Z1807,Z1807⟩,⟨Z2636,(R Z7345 u16 16),Z2636,Z2636⟩⟩,⟨⟨(R u78 Z290 78),Z3598,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u90 Z1340 90),Z5010,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z1976,(R Z6378 u40 40),Z1976,Z1976⟩,⟨Z2773,(R Z7577 u64 64),Z2773,Z2773⟩⟩,⟨⟨(R u107 (R u79 Z557 79) 107),Z4090,(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,⟨(R u84 Z1459 84),(R Z5482 u22 22),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨Z2204,Z6829,Z2204,Z2204⟩,⟨Z2888,Z7792,Z2888,Z2888⟩⟩,⟨⟨(R u90 (R u84 Z924 84) 90),(R Z4416 u87 87),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1599,Z5665,Z1599,Z1599⟩,⟨(R u49 Z2490 49),(R (R Z7062 u16 16) u40 40),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R (R Z3075 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3324,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1151,Z4644,Z1151,Z1151⟩,⟨(R (R Z1863 u40 40) u164 164),Z5825,(R (R Z1863 u40 40) u164 164),(R (R Z1863 u40 40) u164 164)⟩,⟨Z2665,(R (R Z7377 u16 16) u40 40),Z2665,Z2665⟩⟩,⟨⟨(R u8 Z359 8),Z3767,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u90 Z1358 90),Z5033,(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨Z1994,(R Z6490 u64 64),Z1994,Z1994⟩,⟨(R u63 Z2792 63),(R Z7646 u40 40),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z613,(R Z4321 u22 22),Z613,Z613⟩,⟨Z1499,(R Z5525 u87 87),Z1499,Z1499⟩,⟨(R u107 Z2238 107),(R Z6862 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2947,(R Z7826 u64 64),Z2947,Z2947⟩⟩,⟨⟨(R u84 Z1018 84),Z4500,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1658,Z5691,Z1658,Z1658⟩,⟨(R u113 Z2515 113),(R Z7117 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3179 u64 64) u190 190),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z1038 84),Z4543,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5726,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2552 113),Z7195,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3488,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u8 Z1211 8),(R Z4962 u22 22),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1889,Z6018,Z1889,Z1889⟩,⟨(R u113 Z2713 113),(R Z7460 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3842,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1401,(R Z5443 u22 22),Z1401,Z1401⟩,⟨(R Z2047 u111 111),(R Z6706 u64 64),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2844,(R Z7687 u64 64),Z2844,Z2844⟩⟩,⟨⟨(R u79 Z756 79),(R Z4356 u22 22),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u90 Z1550 90),(R Z5553 u87 87),(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨(R u107 Z2278 107),(R (R Z6931 u16 16) u64 64),(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u90 Z2987 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3206,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1093,Z4575,Z1093,Z1093⟩,⟨Z1773,Z5758,Z1773,Z1773⟩,⟨(R u113 Z2602 113),(R Z7311 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3546,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1286 90),Z4994,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z1960,(R Z6230 u64 64),Z1960,Z1960⟩,⟨Z2755,Z7535,Z2755,Z2755⟩⟩,⟨⟨Z512,(R Z4066 u87 87),Z512,Z512⟩,⟨(R u90 (R u84 Z1441 84) 90),(R Z5464 u22 22),(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6787 u40 40),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2876,(R Z7765 u64 64),Z2876,Z2876⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4383 u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1572,(R Z5582 u87 87),Z1572,Z1572⟩,⟨(R u48 (R u45 Z2330 45) 48),(R Z7010 u40 40),(R u48 (R u45 Z2330 45) 48),(R u48 (R u45 Z2330 45) 48)⟩,(R u107 Z3028 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3311 u112 112) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1138,Z4608,Z1138,Z1138⟩,⟨(R u107 Z1827 107),Z5786,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2645,(R (R Z7356 u16 16) u40 40),Z2645,Z2645⟩⟩,⟨⟨Z300,Z3612,Z300,Z300⟩,⟨(R u90 Z1344 90),Z5015,(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨Z1982,Z6410,Z1982,Z1982⟩,⟨Z2777,(R Z7604 u64 64),Z2777,Z2777⟩⟩,⟨⟨Z568,Z4106,Z568,Z568⟩,⟨Z1469,(R Z5491 u22 22),Z1469,Z1469⟩,⟨(R u43 Z2214 43),Z6840,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2892,(R Z7797 u40 40),Z2892,Z2892⟩⟩,⟨⟨Z953,Z4472,Z953,Z953⟩,⟨(R (R Z1620 u87 87) u127 127),Z5670,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u49 Z2499 49),Z7069,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3083⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3328,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1155,Z4668,Z1155,Z1155⟩,⟨Z1869,Z5835,Z1869,Z1869⟩,⟨(R u84 Z2669 84),(R (R Z7385 u16 16) u40 40),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R (R (R (R u8 Z377 8) u16 16) u40 40) u136 136),Z3774,(R (R (R (R u8 Z377 8) u16 16) u40 40) u136 136),(R (R (R (R u8 Z377 8) u16 16) u40 40) u136 136)⟩,⟨Z1362,Z5040,Z1362,Z1362⟩,⟨(R (R (R Z2017 u40 40) u47 47) u167 167),(R Z6566 u64 64),(R (R (R Z2017 u40 40) u47 47) u167 167),(R (R (R Z2017 u40 40) u47 47) u167 167)⟩,⟨(R u63 Z2801 63),(R Z7654 u40 40),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z617,(R Z4325 u22 22),Z617,Z617⟩,⟨Z1510,(R Z5530 u87 87),Z1510,Z1510⟩,⟨Z2242,(R Z6868 u64 64),Z2242,Z2242⟩,⟨Z2958,(R Z7833 u40 40),Z2958,Z2958⟩⟩,⟨⟨(R u84 Z1022 84),Z4514,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1662,Z5702,Z1662,Z1662⟩,⟨(R u113 Z2519 113),(R Z7139 u40 40),(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3184 u64 64) u190 190),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1042,Z4553,Z1042,Z1042⟩,⟨Z1743,Z5735,Z1743,Z1743⟩,⟨(R u113 Z2556 113),(R Z7256 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z182,Z3495,Z182,Z182⟩,⟨(R u84 Z1240 84),(R Z4968 u87 87),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u45 Z1899 45),Z6082,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2720 113),(R Z7475 u40 40),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z489,Z3849,Z489,Z489⟩,⟨Z1409,(R Z5447 u22 22),Z1409,Z1409⟩,⟨Z2081,(R Z6730 u64 64),Z2081,Z2081⟩,⟨(R (R (R Z2864 u40 40) u64 64) u184 184),(R Z7717 u64 64),(R (R (R Z2864 u40 40) u64 64) u184 184),(R (R (R Z2864 u40 40) u64 64) u184 184)⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u111 111),(R Z4360 u22 22),(R (R u79 (R Z773 u77 77) 79) u111 111),(R (R u79 (R Z773 u77 77) 79) u111 111)⟩,⟨Z1554,(R Z5559 u87 87),Z1554,Z1554⟩,⟨(R u45 Z2306 45),(R Z6958 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u90 Z2991 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3210,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1124,Z4579,Z1124,Z1124⟩,⟨Z1780,Z5764,Z1780,Z1780⟩,⟨(R u113 Z2612 113),(R Z7323 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3553,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1299,Z5000,Z1299,Z1299⟩,⟨(R (R Z1965 u40 40) u166 166),(R (R Z6290 u16 16) u64 64),(R (R Z1965 u40 40) u166 166),(R (R Z1965 u40 40) u166 166)⟩,⟨(R Z2760 u22 22),(R Z7554 u40 40),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R u43 Z532 43),Z4075,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1449,(R Z5469 u22 22),Z1449,Z1449⟩,⟨(R Z2176 u170 170),Z6808,(R Z2176 u170 170),(R Z2176 u170 170)⟩,⟨Z2880,Z7778,Z2880,Z2880⟩⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),(R Z4392 u87 87),(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨Z1577,Z5655,Z1577,Z1577⟩,⟨(R u45 Z2335 45),(R Z7021 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u107 Z3045 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3315 u112 112) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1142,Z4616,Z1142,Z1142⟩,⟨Z1837,Z5799,Z1837,Z1837⟩,⟨(R Z2653 u20 20),(R (R Z7364 u16 16) u40 40),(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R u8 Z307 8),Z3635,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R u90 Z1348 90),Z5022,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z1986,(R Z6426 u40 40),Z1986,Z1986⟩,⟨Z2781,(R Z7618 u40 40),Z2781,Z2781⟩⟩,⟨⟨(R (R Z586 u16 16) u140 140),Z4110,(R (R Z586 u16 16) u140 140),(R (R Z586 u16 16) u140 140)⟩,⟨Z1473,(R Z5497 u22 22),Z1473,Z1473⟩,⟨(R (R (R u43 Z2225 43) u47 47) u171 171),Z6844,(R (R (R u43 Z2225 43) u47 47) u171 171),(R (R (R u43 Z2225 43) u47 47) u171 171)⟩,⟨(R u113 Z2921 113),(R (R Z7807 u40 40) u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z960 u20 20),Z4482,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1630,Z5677,Z1630,Z1630⟩,⟨(R u113 Z2507 113),Z7091,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3091⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3375,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1159,Z4688,Z1159,Z1159⟩,⟨Z1876,Z5848,Z1876,Z1876⟩,⟨(R u84 Z2673 84),(R Z7392 u16 16),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u1 Z408 1),Z3797,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1371,Z5051,Z1371,Z1371⟩,⟨(R (R Z2022 u47 47) u167 167),Z6590,(R (R Z2022 u47 47) u167 167),(R (R Z2022 u47 47) u167 167)⟩,⟨(R u63 Z2807 63),Z7663,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u78 Z709 78),(R Z4329 u22 22),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R Z1517 u77 77),(R Z5536 u87 87),(R Z1517 u77 77),(R Z1517 u77 77)⟩,⟨(R u43 Z2246 43),(R Z6872 u40 40),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z2970 u26 26),(R Z7838 u40 40),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u84 Z1026 84),Z4520,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1668,Z5709,Z1668,Z1668⟩,⟨(R u49 Z2524 49),(R Z7151 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u63 (R u45 Z3119 45) 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3189,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1065 u22 22),Z4557,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1748,Z5741,Z1748,Z1748⟩,⟨Z2575,(R Z7277 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z194,Z3501,Z194,Z194⟩,⟨Z1254,(R Z4972 u87 87),Z1254,Z1254⟩,⟨(R u109 Z1925 109),Z6118,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2734,(R Z7485 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z3918 u87 87),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1419,(R Z5452 u22 22),Z1419,Z1419⟩,⟨(R (R Z2099 u72 72) u112 112),(R Z6758 u40 40),(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,⟨Z2868,Z7736,Z2868,Z2868⟩⟩,⟨⟨(R u79 (R u78 Z806 78) 79),(R Z4364 u22 22),(R u79 (R u78 Z806 78) 79),(R u79 (R u78 Z806 78) 79)⟩,⟨(R u90 Z1558 90),(R Z5564 u87 87),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u109 Z2314 109),(R Z6981 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u43 Z3002 43)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R u63 (R Z3234 u47 47) 63) u64 64) u191 191),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1128,Z4583,Z1128,Z1128⟩,⟨(R u43 Z1789 43),Z5770,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2617 113),(R Z7333 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z260 8),Z3581,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u90 Z1336 90),Z5005,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z1970,(R Z6345 u64 64),Z1970,Z1970⟩,⟨Z2769,(R Z7563 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R u107 Z548 107),Z4079,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u90 (R u84 Z1453 84) 90),(R Z5477 u22 22),(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨Z2196,Z6819,Z2196,Z2196⟩,⟨Z2884,(R (R Z7786 u40 40) u64 64),Z2884,Z2884⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z4408 u87 87),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u63 Z1585 63),Z5660,(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7033 u64 64),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3056⟩⟩,⟨⟨⟨Z88,Z3319,Z88,Z88⟩,⟨Z1146,Z4636,Z1146,Z1146⟩,⟨Z1853,Z5811,Z1853,Z1853⟩,⟨(R u84 Z2661 84),(R Z7368 u16 16),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u79 Z344 79),Z3645,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1353 90),Z5027,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z1990,Z6442,Z1990,Z1990⟩,⟨Z2785,(R Z7631 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R (R Z591 u16 16) u140 140),Z4116,(R (R Z591 u16 16) u140 140),(R (R Z591 u16 16) u140 140)⟩,⟨Z1481,(R Z5521 u87 87),Z1481,Z1481⟩,⟨(R u107 Z2230 107),(R Z6850 u40 40),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2934 113),(R Z7817 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u84 Z972 84),Z4492,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R (R (R Z1650 u16 16) u64 64) u160 160),Z5684,(R (R (R Z1650 u16 16) u64 64) u160 160),(R (R (R Z1650 u16 16) u64 64) u160 160)⟩,⟨(R u113 Z2511 113),Z7109,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3099⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3382,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1164,Z4716,Z1164,Z1164⟩,⟨Z1880,Z5869,Z1880,Z1880⟩,⟨(R u49 Z2682 49),Z7398,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3811,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1388,(R (R Z5420 u22 22) u87 87),Z1388,Z1388⟩,⟨Z2028,(R Z6626 u64 64),Z2028,Z2028⟩,⟨(R Z2834 u127 127),(R Z7673 u40 40),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u78 Z714 78),(R Z4336 u22 22),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R (R Z1541 u22 22) u26 26),(R Z5542 u87 87),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u43 Z2250 43),(R Z6882 u64 64),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2975,(R Z7845 u64 64),Z2975,Z2975⟩⟩,⟨⟨(R u84 Z1030 84),Z4528,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1673,Z5714,Z1673,Z1673⟩,⟨(R u49 Z2528 49),(R Z7166 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R u109 Z3141 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3163,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1035 84),Z4540,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5722,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2549 113),(R Z7179 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z156,Z3418,Z156,Z156⟩,⟨Z1201,(R Z4956 u22 22),Z1201,Z1201⟩,⟨Z1886,(R Z6006 u40 40),Z1886,Z1886⟩,⟨(R u49 Z2700 49),(R Z7452 u64 64),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z463,Z3820,Z463,Z463⟩,⟨Z1398,(R (R Z5427 u22 22) u87 87),Z1398,Z1398⟩,⟨(R Z2043 u111 111),(R (R Z6670 u40 40) u64 64),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R (R Z2839 u87 87) u127 127),Z7682,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u78 (R Z721 u77 77) 78),(R Z4348 u22 22),(R u78 (R Z721 u77 77) 78),(R u78 (R Z721 u77 77) 78)⟩,⟨Z1547,(R Z5548 u87 87),Z1547,Z1547⟩,⟨(R u107 Z2272 107),Z6910,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2984,(R Z7852 u64 64),Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3199,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1089 u87 87),Z4568,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1769,Z5754,Z1769,Z1769⟩,⟨(R u49 Z2588 49),(R Z7298 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3521,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1281 90),Z4991,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z1949,Z6158,Z1949,Z1949⟩,⟨Z2746,Z7508,Z2746,Z2746⟩⟩,⟨⟨(R u78 Z503 78),(R Z4062 u22 22),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R Z1435 u20 20) u26 26),(R Z5460 u22 22),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z6778 u16 16) u64 64),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2873,(R Z7753 u64 64),Z2873,Z2873⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4380 u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u90 Z1563 90),(R Z5574 u87 87),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u109 Z2325 109),(R Z7003 u40 40),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3303,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1135,Z4598,Z1135,Z1135⟩,⟨(R u107 Z1815 107),Z5777,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2639,(R (R Z7347 u16 16) u40 40),Z2639,Z2639⟩⟩,⟨⟨(R u78 Z291 78),Z3599,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u90 Z1341 90),Z5012,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z1979,(R Z6398 u64 64),Z1979,Z1979⟩,⟨Z2774,(R Z7587 u64 64),Z2774,Z2774⟩⟩,⟨⟨(R u107 Z558 107),Z4096,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1466,(R Z5484 u22 22),Z1466,Z1466⟩,⟨Z2205,(R Z6833 u40 40),Z2205,Z2205⟩,⟨Z2889,(R Z7793 u64 64),Z2889,Z2889⟩⟩,⟨⟨(R u90 Z926 90),Z4469,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u79 Z1601 79),Z5666,(R u79 Z1601 79),(R u79 Z1601 79)⟩,⟨(R u49 Z2491 49),(R Z7065 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R (R Z3077 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3325,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1152,Z4652,Z1152,Z1152⟩,⟨Z1864,Z5826,Z1864,Z1864⟩,⟨Z2666,(R (R Z7382 u16 16) u64 64),Z2666,Z2666⟩⟩,⟨⟨(R u8 Z365 8),Z3769,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u90 Z1359 90),Z5034,(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨Z1995,(R Z6510 u40 40),Z1995,Z1995⟩,⟨(R u63 Z2795 63),Z7647,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z614,(R Z4322 u22 22),Z614,Z614⟩,⟨Z1503,(R Z5526 u87 87),Z1503,Z1503⟩,⟨(R u107 Z2239 107),(R Z6863 u40 40),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2949,Z7828,Z2949,Z2949⟩⟩,⟨⟨(R u84 Z1019 84),Z4504,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1659,Z5694,Z1659,Z1659⟩,⟨(R u113 Z2516 113),(R Z7127 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3180 u64 64) u190 190),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1039 84),Z4544,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5728,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2553 113),(R Z7201 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z176,Z3489,Z176,Z176⟩,⟨(R u8 Z1221 8),(R Z4963 u22 22),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1890,(R Z6026 u64 64),Z1890,Z1890⟩,⟨(R u113 Z2714 113),(R Z7467 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3843,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1404,(R Z5444 u22 22),Z1404,Z1404⟩,⟨(R Z2048 u111 111),Z6721,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2847,Z7701,Z2847,Z2847⟩⟩,⟨⟨(R u79 Z758 79),(R Z4357 u22 22),(R u79 Z758 79),(R u79 Z758 79)⟩,⟨(R u90 (R u78 Z1551 78) 90),(R Z5555 u87 87),(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,⟨(R Z2294 u112 112),Z6939,(R Z2294 u112 112),(R Z2294 u112 112)⟩,(R u90 Z2988 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3207,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1094 u87 87),Z4576,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1774,Z5759,Z1774,Z1774⟩,⟨(R u113 Z2603 113),(R (R Z7314 u16 16) u40 40),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3547,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1287 90),Z4996,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z1961,(R Z6242 u16 16),Z1961,Z1961⟩,⟨(R Z2756 u22 22),(R Z7538 u64 64),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u43 Z516 43),(R Z4068 u87 87),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u90 Z1442 90),(R Z5465 u22 22),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6792 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2877,(R Z7767 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4384 u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1573,(R Z5584 u87 87),Z1573,Z1573⟩,⟨(R u48 (R u45 Z2331 45) 48),Z7014,(R u48 (R u45 Z2331 45) 48),(R u48 (R u45 Z2331 45) 48)⟩,(R u107 Z3033 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3312 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1139,Z4610,Z1139,Z1139⟩,⟨(R u107 Z1828 107),Z5794,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2650 u20 20),(R (R Z7361 u16 16) u64 64),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u8 Z303 8),Z3613,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R u90 Z1345 90),Z5017,(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨Z1983,Z6414,Z1983,Z1983⟩,⟨Z2778,(R Z7611 u64 64),Z2778,Z2778⟩⟩,⟨⟨Z573,Z4107,Z573,Z573⟩,⟨Z1470,(R Z5492 u22 22),Z1470,Z1470⟩,⟨(R u43 Z2222 43),Z6841,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2893,(R Z7802 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R Z957 u20 20),Z4474,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1625,Z5673,Z1625,Z1625⟩,⟨(R u49 Z2502 49),(R Z7081 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3085⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3351,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1156,Z4678,Z1156,Z1156⟩,⟨Z1870,Z5839,Z1870,Z1870⟩,⟨(R u84 Z2670 84),(R (R Z7386 u16 16) u40 40),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R (R (R (R u8 Z378 8) u16 16) u40 40) u136 136),Z3793,(R (R (R (R u8 Z378 8) u16 16) u40 40) u136 136),(R (R (R (R u8 Z378 8) u16 16) u40 40) u136 136)⟩,⟨Z1365,Z5043,Z1365,Z1365⟩,⟨(R (R (R Z2018 u40 40) u47 47) u167 167),Z6574,(R (R (R Z2018 u40 40) u47 47) u167 167),(R (R (R Z2018 u40 40) u47 47) u167 167)⟩,⟨(R u63 Z2802 63),Z7656,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u45 Z638 45),(R Z4326 u22 22),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R Z1513 u77 77),(R Z5532 u87 87),(R Z1513 u77 77),(R Z1513 u77 77)⟩,⟨(R u48 (R u43 Z2243 43) 48),(R Z6869 u40 40),(R u48 (R u43 Z2243 43) 48),(R u48 (R u43 Z2243 43) 48)⟩,⟨Z2960,(R Z7834 u40 40),Z2960,Z2960⟩⟩,⟨⟨(R u84 Z1023 84),Z4515,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1664,Z5703,Z1664,Z1664⟩,⟨(R u113 Z2521 113),Z7141,(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3185,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1057,Z4554,Z1057,Z1057⟩,⟨Z1744,Z5736,Z1744,Z1744⟩,⟨(R u113 Z2557 113),Z7261,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3496,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1242,(R Z4969 u87 87),Z1242,Z1242⟩,⟨(R u45 Z1904 45),Z6086,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2725 113),(R Z7476 u40 40),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3854,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1410,(R Z5448 u22 22),Z1410,Z1410⟩,⟨Z2087,Z6738,Z2087,Z2087⟩,⟨(R (R (R Z2865 u40 40) u64 64) u184 184),(R (R Z7722 u40 40) u64 64),(R (R (R Z2865 u40 40) u64 64) u184 184),(R (R (R Z2865 u40 40) u64 64) u184 184)⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u111 111),(R Z4361 u22 22),(R (R u79 (R Z774 u77 77) 79) u111 111),(R (R u79 (R Z774 u77 77) 79) u111 111)⟩,⟨(R u78 Z1555 78),(R Z5560 u87 87),(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u45 Z2307 45),(R Z6965 u40 40),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u90 Z2992 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u63 Z3226 63),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1125,Z4580,Z1125,Z1125⟩,⟨Z1781,Z5765,Z1781,Z1781⟩,⟨(R u113 Z2613 113),(R Z7324 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3555,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1306,Z5002,Z1306,Z1306⟩,⟨(R (R Z1966 u40 40) u166 166),Z6298,(R (R Z1966 u40 40) u166 166),(R (R Z1966 u40 40) u166 166)⟩,⟨Z2762,(R (R Z7556 u40 40) u64 64),Z2762,Z2762⟩⟩,⟨⟨(R u107 Z542 107),Z4076,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u90 (R u84 Z1450 84) 90),(R Z5470 u22 22),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R Z2177 u170 170),Z6811,(R Z2177 u170 170),(R Z2177 u170 170)⟩,⟨Z2881,(R Z7781 u64 64),Z2881,Z2881⟩⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),(R Z4396 u87 87),(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨(R u63 Z1579 63),Z5656,(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u45 Z2337 45),(R Z7024 u40 40),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3047 u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3316 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1143,Z4624,Z1143,Z1143⟩,⟨Z1840,Z5800,Z1840,Z1840⟩,⟨(R Z2654 u20 20),(R Z7365 u16 16),(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R u8 Z310 8),Z3637,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u90 Z1349 90),Z5023,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z1987,Z6430,Z1987,Z1987⟩,⟨Z2782,(R Z7620 u40 40),Z2782,Z2782⟩⟩,⟨⟨(R (R Z587 u16 16) u140 140),Z4111,(R (R Z587 u16 16) u140 140),(R (R Z587 u16 16) u140 140)⟩,⟨Z1474,(R Z5503 u22 22),Z1474,Z1474⟩,⟨(R u107 Z2226 107),Z6845,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2924 113),(R Z7811 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z962,Z4484,Z962,Z962⟩,⟨Z1636,Z5678,Z1636,Z1636⟩,⟨(R u113 Z2508 113),(R Z7094 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3095⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3376,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1160,Z4710,Z1160,Z1160⟩,⟨Z1877,Z5857,Z1877,Z1877⟩,⟨(R u84 Z2674 84),(R (R Z7394 u16 16) u64 64),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u1 Z411 1),Z3799,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1383 u155 155),Z5052,(R Z1383 u155 155),(R Z1383 u155 155)⟩,⟨Z2023,(R Z6597 u64 64),Z2023,Z2023⟩,⟨Z2810,(R Z7666 u64 64),Z2810,Z2810⟩⟩,⟨⟨(R u78 Z710 78),(R Z4330 u22 22),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1519,(R Z5538 u87 87),Z1519,Z1519⟩,⟨(R u48 (R u43 Z2247 43) 48),(R (R Z6873 u40 40) u64 64),(R u48 (R u43 Z2247 43) 48),(R u48 (R u43 Z2247 43) 48)⟩,⟨(R Z2971 u26 26),(R (R Z7839 u40 40) u64 64),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u84 Z1027 84),Z4521,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1669,Z5710,Z1669,Z1669⟩,⟨(R u49 Z2525 49),(R Z7157 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R u63 (R u45 Z3121 45) 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3191,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1067 u22 22),Z4558,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1754,Z5747,Z1754,Z1754⟩,⟨(R u49 Z2576 49),(R (R Z7282 u40 40) u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3505,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1275 u26 26),(R Z4973 u87 87),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u109 Z1930 109),Z6134,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2736,(R Z7487 u64 64),Z2736,Z2736⟩⟩,⟨⟨(R u78 Z498 78),Z3926,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1420,(R Z5454 u22 22),Z1420,Z1420⟩,⟨(R (R Z2100 u72 72) u112 112),(R Z6769 u16 16),(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨Z2869,Z7737,Z2869,Z2869⟩⟩,⟨⟨(R u79 Z809 79),(R Z4373 u87 87),(R u79 Z809 79),(R u79 Z809 79)⟩,⟨(R u78 Z1559 78),(R Z5566 u87 87),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2315 109),Z6984,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R u63 (R Z3235 u47 47) 63) u64 64) u191 191),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1131,Z4584,Z1131,Z1131⟩,⟨(R u43 Z1792 43),Z5771,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2626,(R (R Z7337 u16 16) u40 40),Z2626,Z2626⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3582,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u90 Z1337 90),Z5006,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z1972,(R Z6346 u64 64),Z1972,Z1972⟩,⟨Z2770,(R Z7565 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R u107 (R u79 Z551 79) 107),Z4080,(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨(R u90 (R u84 Z1454 84) 90),(R Z5478 u22 22),(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨Z2201,Z6822,Z2201,Z2201⟩,⟨Z2885,Z7787,Z2885,Z2885⟩⟩,⟨⟨(R u90 (R u84 Z920 84) 90),(R Z4410 u87 87),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨(R u63 Z1587 63),Z5661,(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R u109 Z2363 109),(R Z7035 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3067⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3320,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1147,Z4638,Z1147,Z1147⟩,⟨(R (R Z1858 u40 40) u164 164),Z5812,(R (R Z1858 u40 40) u164 164),(R (R Z1858 u40 40) u164 164)⟩,⟨Z2662,(R (R Z7369 u16 16) u64 64),Z2662,Z2662⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3649,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u90 Z1354 90),Z5029,(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨Z1991,(R Z6445 u64 64),Z1991,Z1991⟩,⟨Z2786,(R Z7632 u64 64),Z2786,Z2786⟩⟩,⟨⟨Z602,(R (R Z4313 u22 22) u87 87),Z602,Z602⟩,⟨Z1493,(R Z5522 u87 87),Z1493,Z1493⟩,⟨(R u107 Z2232 107),Z6852,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2937 113),(R Z7819 u40 40),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z988 u87 87),Z4497,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R (R (R Z1651 u16 16) u64 64) u160 160),Z5685,(R (R (R Z1651 u16 16) u64 64) u160 160),(R (R (R Z1651 u16 16) u64 64) u160 160)⟩,⟨(R u113 Z2512 113),Z7111,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3100⟩⟩,⟨⟨⟨Z139,Z3388,Z139,Z139⟩,⟨Z1165,Z4724,Z1165,Z1165⟩,⟨Z1881,Z5978,Z1881,Z1881⟩,⟨(R u49 Z2686 49),(R Z7410 u64 64),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3813,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1390,(R (R Z5421 u22 22) u87 87),Z1390,Z1390⟩,⟨Z2029,(R Z6650 u64 64),Z2029,Z2029⟩,⟨(R (R Z2835 u87 87) u127 127),(R Z7674 u40 40),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R u78 Z715 78),(R Z4337 u22 22),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R (R Z1543 u14 14) u22 22),(R Z5543 u87 87),(R (R Z1543 u14 14) u22 22),(R (R Z1543 u14 14) u22 22)⟩,⟨(R u43 Z2251 43),(R Z6883 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u90 Z2976 90),(R Z7847 u64 64),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u84 Z1031 84),Z4532,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1674,Z5715,Z1674,Z1674⟩,⟨(R u49 Z2529 49),Z7167,(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R u109 Z3150 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3176,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1036 84),Z4541,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5723,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2550 113),(R (R Z7182 u16 16) u40 40),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z159 8),Z3445,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u8 Z1209 8),(R Z4957 u22 22),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1887,Z6010,Z1887,Z1887⟩,⟨(R u113 Z2708 113),(R Z7455 u40 40),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z474,Z3823,Z474,Z474⟩,⟨Z1399,(R (R Z5428 u22 22) u87 87),Z1399,Z1399⟩,⟨(R Z2044 u111 111),(R Z6686 u64 64),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2840,(R Z7684 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z4353 u22 22),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u78 Z1548 78),(R Z5549 u87 87),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u107 Z2276 107),(R Z6922 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u90 Z2985 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3202,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1090 u87 87),Z4573,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1771,Z5755,Z1771,Z1771⟩,⟨(R u49 Z2590 49),(R (R Z7301 u16 16) u40 40),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3525,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1283 90),Z4992,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z1950,(R Z6166 u64 64),Z1950,Z1950⟩,⟨Z2748,(R Z7511 u64 64),Z2748,Z2748⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4063 u22 22),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R (R Z1437 u20 20) u26 26),(R Z5461 u22 22),(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6783,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2874,(R (R Z7758 u40 40) u64 64),Z2874,Z2874⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4381 u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u90 (R u78 Z1564 78) 90),(R Z5575 u87 87),(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z7005,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3305,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1136,Z4599,Z1136,Z1136⟩,⟨(R u107 Z1818 107),Z5783,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2640,(R (R Z7352 u16 16) u64 64),Z2640,Z2640⟩⟩,⟨⟨(R u78 Z293 78),Z3601,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u90 Z1342 90),Z5013,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z1980,Z6402,Z1980,Z1980⟩,⟨Z2775,(R Z7596 u64 64),Z2775,Z2775⟩⟩,⟨⟨Z565,Z4098,Z565,Z565⟩,⟨Z1467,(R Z5486 u22 22),Z1467,Z1467⟩,⟨Z2206,(R Z6838 u64 64),Z2206,Z2206⟩,⟨Z2890,(R Z7795 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u90 Z927 90),Z4470,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u79 Z1604 79),Z5668,(R u79 Z1604 79),(R u79 Z1604 79)⟩,⟨(R u49 Z2495 49),(R (R Z7067 u16 16) u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R (R Z3078 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3326,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1153,Z4660,Z1153,Z1153⟩,⟨Z1866,Z5832,Z1866,Z1866⟩,⟨(R u84 Z2667 84),(R (R Z7383 u16 16) u40 40),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R (R (R (R u8 Z375 8) u16 16) u40 40) u136 136),Z3771,(R (R (R (R u8 Z375 8) u16 16) u40 40) u136 136),(R (R (R (R u8 Z375 8) u16 16) u40 40) u136 136)⟩,⟨Z1360,Z5038,Z1360,Z1360⟩,⟨Z1996,(R Z6530 u64 64),Z1996,Z1996⟩,⟨(R u63 Z2796 63),(R Z7651 u64 64),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z615,(R Z4323 u22 22),Z615,Z615⟩,⟨Z1505,(R Z5528 u87 87),Z1505,Z1505⟩,⟨(R u107 Z2240 107),Z6865,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2952,(R Z7831 u64 64),Z2952,Z2952⟩⟩,⟨⟨(R u84 Z1020 84),Z4508,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1660,Z5695,Z1660,Z1660⟩,⟨(R u113 Z2517 113),(R Z7131 u40 40),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3181 u64 64) u190 190),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1040 84),Z4546,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1731,Z5729,Z1731,Z1731⟩,⟨(R u113 Z2554 113),(R Z7232 u40 40),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3491,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R Z1223 u20 20) u22 22),(R Z4964 u22 22),(R (R Z1223 u20 20) u22 22),(R (R Z1223 u20 20) u22 22)⟩,⟨(R u45 Z1892 45),Z6050,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2718 113),(R Z7468 u40 40),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3847,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1407,(R Z5445 u22 22),Z1407,Z1407⟩,⟨Z2076,Z6724,Z2076,Z2076⟩,⟨Z2853,(R Z7704 u64 64),Z2853,Z2853⟩⟩,⟨⟨(R u79 Z767 79),(R Z4358 u22 22),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u90 Z1552 90),(R Z5556 u87 87),(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨(R u45 Z2299 45),(R Z6945 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z2989⟩⟩,⟨⟨⟨Z35,Z3208,Z35,Z35⟩,⟨Z1122,Z4577,Z1122,Z1122⟩,⟨Z1778,Z5761,Z1778,Z1778⟩,⟨(R u113 Z2604 113),(R (R Z7319 u16 16) u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3550,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1290 90),Z4998,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z1962,(R Z6254 u16 16),Z1962,Z1962⟩,⟨(R Z2757 u22 22),(R Z7545 u64 64),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u43 Z521 43),Z4073,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u90 Z1443 90),(R Z5466 u22 22),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨Z2155,Z6796,Z2155,Z2155⟩,⟨Z2878,Z7772,Z2878,Z2878⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4388 u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1574,Z5653,Z1574,Z1574⟩,⟨(R u48 (R u45 Z2332 45) 48),(R Z7015 u64 64),(R u48 (R u45 Z2332 45) 48),(R u48 (R u45 Z2332 45) 48)⟩,(R u107 Z3035 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3313 u112 112) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1140,Z4612,Z1140,Z1140⟩,⟨(R u107 Z1830 107),Z5796,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R Z2651 u20 20),(R Z7362 u16 16),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u8 Z304 8),Z3632,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R u90 Z1346 90),Z5018,(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨Z1984,Z6418,Z1984,Z1984⟩,⟨Z2779,(R Z7612 u40 40),Z2779,Z2779⟩⟩,⟨⟨Z579,Z4108,Z579,Z579⟩,⟨Z1471,(R Z5495 u22 22),Z1471,Z1471⟩,⟨(R u43 Z2223 43),(R Z6842 u40 40),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u49 Z2902 49),(R Z7803 u40 40),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z958 u20 20),Z4476,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1626,Z5674,Z1626,Z1626⟩,⟨(R u49 Z2505 49),Z7086,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3089⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3357,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1157,Z4680,Z1157,Z1157⟩,⟨Z1874,Z5841,Z1874,Z1874⟩,⟨Z2671,(R (R (R Z7387 u16 16) u40 40) u64 64),Z2671,Z2671⟩⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u40 40) u136 136),Z3794,(R (R (R (R u8 Z379 8) u16 16) u40 40) u136 136),(R (R (R (R u8 Z379 8) u16 16) u40 40) u136 136)⟩,⟨Z1368,Z5044,Z1368,Z1368⟩,⟨(R (R (R Z2020 u40 40) u47 47) u167 167),(R Z6578 u40 40),(R (R (R Z2020 u40 40) u47 47) u167 167),(R (R (R Z2020 u40 40) u47 47) u167 167)⟩,⟨(R u63 Z2804 63),(R Z7659 u64 64),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R (R Z639 u14 14) u15 15),(R Z4327 u22 22),(R (R Z639 u14 14) u15 15),(R (R Z639 u14 14) u15 15)⟩,⟨(R Z1515 u77 77),(R Z5533 u87 87),(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u43 Z2244 43),(R Z6870 u40 40),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2963,(R (R Z7836 u40 40) u64 64),Z2963,Z2963⟩⟩,⟨⟨(R u84 Z1024 84),Z4516,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1665,Z5705,Z1665,Z1665⟩,⟨Z2522,(R Z7144 u64 64),Z2522,Z2522⟩,(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3186,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1063 u22 22),Z4555,(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1745,Z5739,Z1745,Z1745⟩,⟨(R u113 Z2558 113),(R Z7264 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3498,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1245 84),(R Z4970 u87 87),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u109 Z1918 109),Z6090,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2726 113),(R (R Z7478 u40 40) u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3866,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1411,(R Z5450 u22 22),Z1411,Z1411⟩,⟨(R (R Z2097 u72 72) u112 112),(R Z6742 u40 40),(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,⟨(R (R (R Z2866 u40 40) u64 64) u184 184),(R Z7729 u64 64),(R (R (R Z2866 u40 40) u64 64) u184 184),(R (R (R Z2866 u40 40) u64 64) u184 184)⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),(R Z4362 u22 22),(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u90 Z1556 90),(R Z5562 u87 87),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u45 Z2309 45),(R Z6970 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z2993⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u63 Z3229 63),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1126,Z4581,Z1126,Z1126⟩,⟨Z1782,Z5766,Z1782,Z1782⟩,⟨(R u113 Z2614 113),(R (R Z7326 u16 16) u40 40),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z247,Z3557,Z247,Z247⟩,⟨(R u90 Z1334 90),Z5003,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R (R Z1967 u40 40) u166 166),Z6314,(R (R Z1967 u40 40) u166 166),(R (R Z1967 u40 40) u166 166)⟩,⟨Z2764,(R Z7560 u64 64),Z2764,Z2764⟩⟩,⟨⟨(R u107 (R u79 Z545 79) 107),Z4077,(R u107 (R u79 Z545 79) 107),(R u107 (R u79 Z545 79) 107)⟩,⟨(R u90 Z1451 90),(R Z5471 u22 22),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R Z2178 u170 170),(R Z6812 u40 40),(R Z2178 u170 170),(R Z2178 u170 170)⟩,⟨Z2882,(R Z7783 u40 40),Z2882,Z2882⟩⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R Z4400 u87 87),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨(R u63 Z1581 63),Z5657,(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R u109 Z2360 109),(R (R Z7026 u40 40) u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3052⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3317,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1144,Z4626,Z1144,Z1144⟩,⟨Z1847,Z5803,Z1847,Z1847⟩,⟨Z2659,(R Z7366 u16 16),Z2659,Z2659⟩⟩,⟨⟨(R Z326 u15 15),Z3639,(R Z326 u15 15),(R Z326 u15 15)⟩,⟨(R u90 Z1350 90),Z5025,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨Z1988,Z6434,Z1988,Z1988⟩,⟨Z2783,(R (R Z7622 u40 40) u64 64),Z2783,Z2783⟩⟩,⟨⟨(R (R Z588 u16 16) u140 140),Z4112,(R (R Z588 u16 16) u140 140),(R (R Z588 u16 16) u140 140)⟩,⟨Z1475,(R Z5504 u22 22),Z1475,Z1475⟩,⟨(R u107 Z2228 107),Z6846,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2928 113),(R Z7814 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u84 Z970 84),Z4488,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R (R (R Z1648 u16 16) u64 64) u160 160),Z5681,(R (R (R Z1648 u16 16) u64 64) u160 160),(R (R (R Z1648 u16 16) u64 64) u160 160)⟩,⟨(R u113 Z2509 113),Z7098,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3096⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3378,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1161,Z4712,Z1161,Z1161⟩,⟨Z1878,Z5858,Z1878,Z1878⟩,⟨Z2675,(R (R Z7396 u16 16) u64 64),Z2675,Z2675⟩⟩,⟨⟨(R u1 Z414 1),Z3800,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1385 u155 155),Z5054,(R Z1385 u155 155),(R Z1385 u155 155)⟩,⟨Z2025,(R Z6598 u64 64),Z2025,Z2025⟩,⟨Z2816,(R Z7667 u40 40),Z2816,Z2816⟩⟩,⟨⟨(R u78 Z711 78),(R Z4331 u22 22),(R u78 Z711 78),(R u78 Z711 78)⟩,⟨Z1523,(R Z5539 u87 87),Z1523,Z1523⟩,⟨(R u48 (R u43 Z2248 43) 48),(R Z6877 u64 64),(R u48 (R u43 Z2248 43) 48),(R u48 (R u43 Z2248 43) 48)⟩,⟨(R Z2972 u26 26),(R (R Z7841 u40 40) u64 64),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u84 Z1028 84),Z4522,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1671,Z5711,Z1671,Z1671⟩,⟨(R u49 Z2526 49),(R Z7160 u40 40),(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3195,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1076,Z4559,Z1076,Z1076⟩,⟨Z1755,Z5748,Z1755,Z1755⟩,⟨(R u49 Z2577 49),(R Z7286 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3506,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1276 u26 26),(R Z4975 u87 87),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u109 Z1931 109),(R Z6146 u40 40),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2737,(R Z7488 u64 64),Z2737,Z2737⟩⟩,⟨⟨(R u90 Z499 90),Z3934,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1423,(R Z5455 u22 22),Z1423,Z1423⟩,⟨(R (R Z2101 u72 72) u112 112),(R Z6770 u16 16),(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,⟨Z2870,(R Z7740 u64 64),Z2870,Z2870⟩⟩,⟨⟨(R u78 Z815 78),(R Z4375 u87 87),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1560,(R Z5569 u87 87),Z1560,Z1560⟩,⟨(R u109 Z2316 109),(R Z6991 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u43 Z3007 43)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R u63 (R Z3236 u47 47) 63) u64 64) u191 191),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1132,Z4592,Z1132,Z1132⟩,⟨(R u43 Z1793 43),Z5772,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2628,(R (R Z7342 u16 16) u64 64),Z2628,Z2628⟩⟩,⟨⟨(R u78 Z281 78),Z3585,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u90 Z1338 90),Z5008,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z1973,Z6350,Z1973,Z1973⟩,⟨Z2771,Z7569,Z2771,Z2771⟩⟩,⟨⟨(R u107 Z554 107),Z4082,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u90 Z1455 90),(R Z5479 u22 22),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨Z2202,(R Z6823 u40 40),Z2202,Z2202⟩,⟨Z2886,(R Z7790 u64 64),Z2886,Z2886⟩⟩,⟨⟨(R u84 Z922 84),(R Z4412 u87 87),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u63 Z1590 63),Z5663,(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7036 u64 64),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R (R Z3073 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3321,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1149,Z4640,Z1149,Z1149⟩,⟨(R (R Z1859 u40 40) u164 164),Z5814,(R (R Z1859 u40 40) u164 164),(R (R Z1859 u40 40) u164 164)⟩,⟨(R u84 Z2663 84),(R (R Z7371 u16 16) u40 40),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u8 Z354 8),Z3756,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u90 Z1355 90),Z5030,(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨Z1992,(R Z6446 u64 64),Z1992,Z1992⟩,⟨Z2787,(R Z7637 u40 40),Z2787,Z2787⟩⟩,⟨⟨Z608,(R (R Z4315 u22 22) u87 87),Z608,Z608⟩,⟨Z1494,(R Z5523 u87 87),Z1494,Z1494⟩,⟨(R u107 Z2233 107),(R Z6855 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2942,(R (R Z7822 u40 40) u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u84 Z1016 84),Z4498,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1653,Z5689,Z1653,Z1653⟩,⟨(R u113 Z2513 113),(R Z7112 u40 40),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3101⟩⟩,⟨⟨⟨Z141,Z3412,Z141,Z141⟩,⟨Z1166,(R (R Z4952 u22 22) u87 87),Z1166,Z1166⟩,⟨Z1882,Z5990,Z1882,Z1882⟩,⟨(R u49 Z2688 49),(R Z7422 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3816,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1391,(R (R Z5422 u22 22) u87 87),Z1391,Z1391⟩,⟨Z2032,(R Z6658 u40 40),Z2032,Z2032⟩,⟨(R Z2836 u87 87),(R Z7675 u40 40),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u78 (R Z718 u77 77) 78),(R Z4338 u22 22),(R u78 (R Z718 u77 77) 78),(R u78 (R Z718 u77 77) 78)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R Z5544 u87 87),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u43 Z2252 43),(R Z6895 u40 40),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u90 Z2979 90),(R Z7848 u64 64),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u84 Z1032 84),Z4537,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1675,Z5718,Z1675,Z1675⟩,⟨(R u49 Z2530 49),(R Z7169 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R u109 Z3151 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3177,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z1037 84),Z4542,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5725,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2551 113),(R (R Z7187 u16 16) u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3447,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1210,(R Z4960 u22 22),Z1210,Z1210⟩,⟨Z1888,Z6014,Z1888,Z1888⟩,⟨(R u113 Z2712 113),Z7457,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3825,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1400,(R (R Z5429 u22 22) u87 87),Z1400,Z1400⟩,⟨(R Z2046 u111 111),(R Z6698 u64 64),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2841,(R Z7686 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u79 Z755 79),(R Z4355 u22 22),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1549,(R Z5552 u87 87),Z1549,Z1549⟩,⟨(R u107 Z2277 107),(R (R Z6926 u16 16) u40 40),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z2986⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3205,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1091 u87 87),Z4574,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1772,Z5757,Z1772,Z1772⟩,⟨(R u49 Z2591 49),(R (R Z7306 u16 16) u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3545,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1284 90),Z4993,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z1953,Z6182,Z1953,Z1953⟩,⟨Z2751,(R Z7521 u64 64),Z2751,Z2751⟩⟩,⟨⟨(R u90 Z505 90),(R Z4064 u22 22),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R (R Z1439 u20 20) u26 26),(R Z5462 u22 22),(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6786,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2875,(R Z7762 u64 64),Z2875,Z2875⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4382 u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u78 Z1565 78),(R Z5581 u87 87),(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨Z2329,(R Z7008 u64 64),Z2329,Z2329⟩,(R u43 Z3019 43)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3308,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1137,Z4600,Z1137,Z1137⟩,⟨(R u107 Z1819 107),Z5784,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2642,(R Z7355 u16 16),Z2642,Z2642⟩⟩,⟨⟨(R Z296 u72 72),Z3602,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u90 Z1343 90),Z5014,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z1981,Z6406,Z1981,Z1981⟩,⟨Z2776,Z7601,Z2776,Z2776⟩⟩,⟨⟨Z567,Z4105,Z567,Z567⟩,⟨Z1468,(R Z5488 u22 22),Z1468,Z1468⟩,⟨(R u43 Z2213 43),Z6839,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2891,(R Z7796 u64 64),Z2891,Z2891⟩⟩,⟨⟨Z936,Z4471,Z936,Z936⟩,⟨(R u79 Z1610 79),Z5669,(R u79 Z1610 79),(R u79 Z1610 79)⟩,⟨(R u49 Z2496 49),Z7068,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3079⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3327,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1154,Z4664,Z1154,Z1154⟩,⟨Z1867,Z5833,Z1867,Z1867⟩,⟨Z2668,(R (R Z7384 u16 16) u40 40),Z2668,Z2668⟩⟩,⟨⟨(R (R (R u8 Z376 8) u40 40) u136 136),Z3773,(R (R (R u8 Z376 8) u40 40) u136 136),(R (R (R u8 Z376 8) u40 40) u136 136)⟩,⟨Z1361,Z5039,Z1361,Z1361⟩,⟨Z2015,(R Z6546 u40 40),Z2015,Z2015⟩,⟨Z2797,Z7652,Z2797,Z2797⟩⟩,⟨⟨Z616,(R Z4324 u22 22),Z616,Z616⟩,⟨Z1507,(R Z5529 u87 87),Z1507,Z1507⟩,⟨(R (R u107 Z2241 107) u111 111),Z6866,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z2957,(R Z7832 u64 64),Z2957,Z2957⟩⟩,⟨⟨(R u84 Z1021 84),Z4513,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1661,Z5696,Z1661,Z1661⟩,⟨(R u113 Z2518 113),(R Z7136 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R u63 (R u45 Z3108 45) 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3182 u64 64) u190 190),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1041 84),Z4548,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1742,Z5734,Z1742,Z1742⟩,⟨(R u113 Z2555 113),(R Z7237 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3493,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1238 84),(R Z4967 u87 87),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u45 Z1898 45),(R Z6078 u40 40),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2719 113),(R Z7473 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u90 Z488 90),Z3848,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1408,(R Z5446 u22 22),Z1408,Z1408⟩,⟨Z2078,(R Z6725 u40 40),Z2078,Z2078⟩,⟨(R (R (R Z2861 u40 40) u64 64) u184 184),(R Z7711 u64 64),(R (R (R Z2861 u40 40) u64 64) u184 184),(R (R (R Z2861 u40 40) u64 64) u184 184)⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u111 111),(R Z4359 u22 22),(R (R u79 (R Z772 u77 77) 79) u111 111),(R (R u79 (R Z772 u77 77) 79) u111 111)⟩,⟨(R u78 Z1553 78),(R Z5557 u87 87),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 Z2300 45),(R Z6953 u40 40),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u90 Z2990 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3209,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1123,Z4578,Z1123,Z1123⟩,⟨Z1779,Z5762,Z1779,Z1779⟩,⟨(R u113 Z2605 113),(R Z7321 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3551,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1292,Z4999,Z1292,Z1292⟩,⟨(R (R Z1964 u40 40) u166 166),(R (R Z6270 u16 16) u40 40),(R (R Z1964 u40 40) u166 166),(R (R Z1964 u40 40) u166 166)⟩,⟨(R Z2759 u22 22),(R Z7551 u64 64),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u43 Z522 43),Z4074,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u84 Z1448 84),(R Z5467 u22 22),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2175,(R Z6800 u40 40),Z2175,Z2175⟩,⟨Z2879,(R Z7775 u64 64),Z2879,Z2879⟩⟩,⟨⟨Z883,(R Z4390 u87 87),Z883,Z883⟩,⟨(R u63 Z1576 63),Z5654,(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u45 Z2334 45),Z7019,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u107 Z3041 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3314 u112 112) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1141,Z4614,Z1141,Z1141⟩,⟨Z1833,Z5798,Z1833,Z1833⟩,⟨(R Z2652 u20 20),(R Z7363 u16 16),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u8 Z306 8),Z3633,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R u90 Z1347 90),Z5019,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z1985,Z6422,Z1985,Z1985⟩,⟨Z2780,(R Z7617 u64 64),Z2780,Z2780⟩⟩,⟨⟨Z581,Z4109,Z581,Z581⟩,⟨Z1472,(R Z5496 u22 22),Z1472,Z1472⟩,⟨(R u43 Z2224 43),Z6843,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2916 u185 185),(R Z7804 u40 40),(R Z2916 u185 185),(R Z2916 u185 185)⟩⟩,⟨⟨(R Z959 u20 20),Z4480,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1627,Z5676,Z1627,Z1627⟩,⟨(R u113 Z2506 113),(R Z7089 u40 40),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3090⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3372,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1158,Z4684,Z1158,Z1158⟩,⟨Z1875,Z5847,Z1875,Z1875⟩,⟨(R u84 Z2672 84),(R (R Z7391 u16 16) u64 64),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨Z406,Z3795,Z406,Z406⟩,⟨Z1369,Z5045,Z1369,Z1369⟩,⟨(R (R (R Z2021 u40 40) u47 47) u167 167),Z6586,(R (R (R Z2021 u40 40) u47 47) u167 167),(R (R (R Z2021 u40 40) u47 47) u167 167)⟩,⟨(R u63 Z2805 63),(R Z7661 u40 40),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u78 Z708 78),(R Z4328 u22 22),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R Z1516 u77 77),(R Z5534 u87 87),(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u43 Z2245 43),(R Z6871 u40 40),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z2968 u26 26),(R Z7837 u40 40),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u84 Z1025 84),Z4518,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1666,Z5708,Z1666,Z1666⟩,⟨(R u49 Z2523 49),(R Z7146 u40 40),(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R u63 (R u45 Z3117 45) 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3188,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1064 u22 22),Z4556,(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1746,Z5740,Z1746,Z1746⟩,⟨Z2574,(R Z7271 u64 64),Z2574,Z2574⟩⟩,⟨⟨(R Z189 u72 72),Z3500,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R Z1251 u72 72) u87 87),(R Z4971 u87 87),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R u109 Z1924 109),(R Z6098 u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2731,(R Z7482 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R u78 Z496 78),Z3868,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1413,(R Z5451 u22 22),Z1413,Z1413⟩,⟨(R Z2098 u72 72),(R Z6747 u64 64),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2867,(R Z7731 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u79 (R u78 Z804 78) 79),(R Z4363 u22 22),(R u79 (R u78 Z804 78) 79),(R u79 (R u78 Z804 78) 79)⟩,⟨(R u90 (R u78 Z1557 78) 90),(R Z5563 u87 87),(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u173 173),(R Z6976 u40 40),(R (R (R u45 Z2312 45) u47 47) u173 173),(R (R (R u45 Z2312 45) u47 47) u173 173)⟩,Z2999⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R u63 (R Z3232 u47 47) 63) u64 64) u191 191),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1127,Z4582,Z1127,Z1127⟩,⟨Z1784,Z5768,Z1784,Z1784⟩,⟨(R u113 Z2616 113),(R (R Z7331 u16 16) u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z251 8),Z3559,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u90 Z1335 90),Z5004,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R (R Z1969 u40 40) u166 166),(R Z6326 u40 40),(R (R Z1969 u40 40) u166 166),(R (R Z1969 u40 40) u166 166)⟩,⟨Z2768,Z7561,Z2768,Z2768⟩⟩,⟨⟨(R u107 Z547 107),Z4078,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u90 Z1452 90),(R Z5474 u22 22),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨Z2195,(R Z6817 u64 64),Z2195,Z2195⟩,⟨Z2883,(R Z7784 u40 40),Z2883,Z2883⟩⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R Z4406 u87 87),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1583,Z5659,Z1583,Z1583⟩,⟨(R u109 Z2361 109),(R Z7030 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3054⟩⟩,⟨⟨⟨Z87,Z3318,Z87,Z87⟩,⟨Z1145,Z4628,Z1145,Z1145⟩,⟨Z1851,Z5805,Z1851,Z1851⟩,⟨Z2660,(R Z7367 u16 16),Z2660,Z2660⟩⟩,⟨⟨(R u79 Z341 79),Z3641,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1351 90),Z5026,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨Z1989,Z6438,Z1989,Z1989⟩,⟨Z2784,(R Z7626 u64 64),Z2784,Z2784⟩⟩,⟨⟨(R (R Z590 u16 16) u140 140),Z4114,(R (R Z590 u16 16) u140 140),(R (R Z590 u16 16) u140 140)⟩,⟨Z1477,(R Z5506 u22 22),Z1477,Z1477⟩,⟨(R u107 Z2229 107),(R Z6847 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2930 113),(R Z7816 u64 64),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u84 Z971 84),Z4490,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R (R (R Z1649 u16 16) u64 64) u160 160),Z5683,(R (R (R Z1649 u16 16) u64 64) u160 160),(R (R (R Z1649 u16 16) u64 64) u160 160)⟩,⟨(R u113 Z2510 113),(R Z7101 u40 40),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3097⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3380,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1163,Z4714,Z1163,Z1163⟩,⟨Z1879,Z5860,Z1879,Z1879⟩,⟨Z2681,(R (R Z7397 u16 16) u64 64),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z417 1),Z3810,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1387,(R (R Z5419 u22 22) u87 87),Z1387,Z1387⟩,⟨Z2026,(R Z6606 u40 40),Z2026,Z2026⟩,⟨Z2819,(R Z7672 u64 64),Z2819,Z2819⟩⟩,⟨⟨(R u78 Z712 78),(R Z4332 u22 22),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R Z5540 u87 87),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u48 (R u43 Z2249 43) 48),(R Z6880 u64 64),(R u48 (R u43 Z2249 43) 48),(R u48 (R u43 Z2249 43) 48)⟩,⟨Z2973,(R (R Z7842 u40 40) u64 64),Z2973,Z2973⟩⟩,⟨⟨(R u84 Z1029 84),Z4524,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1672,Z5713,Z1672,Z1672⟩,⟨(R u49 Z2527 49),(R (R Z7162 u40 40) u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3197,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1077,Z4560,Z1077,Z1077⟩,⟨Z1756,Z5750,Z1756,Z1756⟩,⟨(R u49 Z2578 49),(R Z7289 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3517,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1278 u26 26),(R Z4976 u87 87),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z1939,Z6150,Z1939,Z1939⟩,⟨Z2742,Z7492,Z2742,Z2742⟩⟩,⟨⟨Z500,Z3946,Z500,Z500⟩,⟨Z1432,(R Z5457 u22 22),Z1432,Z1432⟩,⟨Z2102,(R Z6772 u16 16),Z2102,Z2102⟩,⟨Z2871,Z7743,Z2871,Z2871⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4376 u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u78 Z1561 78),(R Z5570 u87 87),(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u109 Z2322 109),(R Z6995 u40 40),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u43 Z3009 43)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R u63 (R Z3237 u47 47) 63) u191 191),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1133,Z4596,Z1133,Z1133⟩,⟨(R u43 Z1804 43),Z5775,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨Z2633,(R Z7344 u16 16),Z2633,Z2633⟩⟩,⟨⟨(R u78 Z282 78),Z3587,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u90 Z1339 90),Z5009,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z1975,Z6366,Z1975,Z1975⟩,⟨Z2772,(R Z7572 u40 40),Z2772,Z2772⟩⟩,⟨⟨(R u107 (R u79 Z556 79) 107),Z4084,(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨(R u84 Z1457 84),(R Z5481 u22 22),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨Z2203,(R Z6828 u64 64),Z2203,Z2203⟩,⟨Z2887,Z7791,Z2887,Z2887⟩⟩,⟨⟨(R u90 (R u84 Z923 84) 90),(R Z4414 u87 87),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨(R Z1593 u15 15),Z5664,(R Z1593 u15 15),(R Z1593 u15 15)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z7059 u16 16),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,(R (R Z3074 u64 64) u188 188)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3322,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1150,Z4642,Z1150,Z1150⟩,⟨(R (R Z1862 u40 40) u164 164),Z5824,(R (R Z1862 u40 40) u164 164),(R (R Z1862 u40 40) u164 164)⟩,⟨(R u84 Z2664 84),(R (R Z7376 u16 16) u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u8 Z356 8),Z3765,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u90 Z1356 90),Z5032,(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨Z1993,(R Z6470 u40 40),Z1993,Z1993⟩,⟨(R u63 Z2789 63),(R Z7642 u64 64),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z612,(R (R Z4316 u22 22) u87 87),Z612,Z612⟩,⟨Z1497,(R Z5524 u87 87),Z1497,Z1497⟩,⟨(R u107 Z2234 107),(R Z6857 u40 40),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2946,Z7825,Z2946,Z2946⟩⟩,⟨⟨(R u84 Z1017 84),Z4499,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1656,Z5690,Z1656,Z1656⟩,⟨(R u113 Z2514 113),Z7114,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3102⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3413,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1167,(R Z4954 u22 22),Z1167,Z1167⟩,⟨Z1884,Z5998,Z1884,Z1884⟩,⟨(R u49 Z2692 49),(R Z7433 u64 64),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R Z455 u77 77),Z3817,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1393,(R (R Z5423 u22 22) u87 87),Z1393,Z1393⟩,⟨Z2038,(R Z6662 u40 40),Z2038,Z2038⟩,⟨(R (R Z2837 u87 87) u127 127),(R (R Z7677 u40 40) u64 64),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R u78 (R Z719 u77 77) 78),(R Z4344 u22 22),(R u78 (R Z719 u77 77) 78),(R u78 (R Z719 u77 77) 78)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z5545 u87 87),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u107 Z2270 107),(R Z6900 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u90 Z2982 90),(R Z7850 u64 64),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u84 Z1033 84),Z4538,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1677,Z5719,Z1677,Z1677⟩,⟨(R u49 Z2531 49),(R Z7171 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R Z3153 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42006 ok42006)
