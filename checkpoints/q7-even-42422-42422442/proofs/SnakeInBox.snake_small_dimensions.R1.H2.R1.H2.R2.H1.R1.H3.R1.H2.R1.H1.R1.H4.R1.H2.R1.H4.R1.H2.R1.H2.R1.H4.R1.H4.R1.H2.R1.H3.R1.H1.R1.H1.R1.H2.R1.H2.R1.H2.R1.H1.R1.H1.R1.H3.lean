import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s14807 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1098966279136378888) (lf 57349) (lf 57349)) (lf 133603213615283) (lf 1925227) (lf 100065759707160)) (node (node (lf 5033517067) (lf 10738302996) (lf 5033517067) (lf 5033517067)) (lf 12819284126) (lf 3293449) (lf 927841589400289310)) (node (node (lf 1677910023) (lf 103365099749412) (lf 1677910023) (lf 1677910023)) (lf 120960037978252) (lf 3408207) (lf 113263120072776)) (node (lf 99517413531813) (lf 2056413) (lf 12214337571) (lf 950352988990685192))) (node (node (node (lf 2483134469) (lf 103363220471816) (lf 2483134469) (lf 2483134469)) (lf 103915996995749) (lf 16443662515) (lf 12080021532)) (node (node (lf 112709673787525) (lf 765703206855852070) (lf 112709673787525) (lf 112709673787525)) (lf 8412634141899923931268) (lf 3440925) (lf 86869875097630)) (node (node (lf 88520954929289) (lf 134153036005432) (lf 88520954929289) (lf 88520954929289)) (lf 53331750363153) (lf 3539297) (lf 100067638509620)) (node (lf 1384489) (lf 6241755165) (lf 7600815242275805528080) (lf 14161281104))) (node (node (node (lf 10134560903) (lf 103364831576076) (lf 10134560903) (lf 10134560903)) (lf 35737953542169) (lf 8523800691) (lf 954865381221548060)) (node (node (lf 927828394321764486) (lf 882803394237464626) (lf 927828394321764486) (lf 927828394321764486)) (lf 57729259970569) (lf 3326247) (lf 12215287860)) (node (lf 1279072873654468620) (lf 729159) (lf 3277173) (lf 12214599744)) (node (lf 10994736873683535806474) (lf 106994141370981130044981282) (lf 900799095143661584) (lf 116009886089258))) (node (node (node (lf 84122371432581) (lf 1098966279539032078) (lf 84122371432581) (lf 84122371432581)) (lf 105015911276715) (lf 1711436586065756252) (lf 774706003769131038)) (node (node (lf 10805715087) (lf 107762877792324) (lf 10805715087) (lf 10805715087)) (lf 13893197963) (lf 3375425) (lf 1491070)) (node (lf 10805821584) (lf 2023575) (lf 107212048416784) (lf 927853678659469376)) (node (lf 12684992677) (lf 6778560549) (lf 7379454317788934766616) (lf 630578719991365640)))) (node (node (node (node (lf 1138821) (lf 738665111048454152) (lf 1138821) (lf 1138821)) (lf 1482805) (lf 7449960523) (lf 83571205996568)) (node (node (lf 13624254603) (lf 12616925204) (lf 13624254603) (lf 13624254603)) (lf 565315) (lf 3326223) (lf 100066162360350)) (node (node (lf 12282175639) (lf 103365233541158) (lf 12282175639) (lf 12282175639)) (lf 122059683872966) (lf 3391829) (lf 116561923440716)) (node (lf 8412490009117514285188) (lf 1826971) (lf 12215148668) (lf 950363984375562252))) (node (node (node (lf 4630814725) (lf 855758701360300040) (lf 4630814725) (lf 4630814725)) (lf 1098981675319574692) (lf 64329148440629) (lf 13422362652)) (node (node (lf 7527046280383705464964) (lf 882796797167697958) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 5302198343) (lf 3490079) (lf 11275305000)) (node (node (lf 10738671752) (lf 12617318480) (lf 10738671752) (lf 10738671752)) (lf 1728707) (lf 3178857) (lf 837768495193604148)) (node (lf 31338833174537) (lf 778319) (lf 9664200720) (lf 14966587502))) (node (node (node (lf 13355835527) (lf 87970326347788) (lf 13355835527) (lf 13355835527)) (lf 1531963) (lf 2023607) (lf 8456241180)) (node (node (lf 44531361898505) (lf 107762877497400) (lf 44531361898505) (lf 44531361898505)) (lf 13490503876) (lf 3309867) (lf 116560312827956)) (node (lf 10551960982613777399830) (lf 679959) (lf 3187075) (lf 112162400632908)) (node (lf 837764100167843978) (lf 1990887) (lf 918813497277120528) (lf 122608298721342))) (node (node (node (lf 110511187435657) (lf 103363623321614) (lf 110511187435657) (lf 110511187435657)) (lf 103916399665325) (lf 14093884496544365527102) (lf 10603724830)) (node (node (lf 10805715081) (lf 10738303080) (lf 10805715081) (lf 10805715081)) (lf 44535388872717) (lf 3522881) (lf 116560715481146)) (node (lf 319523) (lf 5973385241) (lf 13087522846) (lf 8456732736)) (node (lf 846771849111306380) (lf 1892455) (lf 102264782405656) (lf 87970057191432)))) (node (node (node (node (lf 1204363) (lf 747672310303211528) (lf 1204363) (lf 1204363)) (lf 29140480991253) (lf 137454725709994) (lf 837756396002066460)) (node (node (lf 7453250302387237781643) (lf 765702107344224292) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1613893) (lf 3178773) (lf 900806791725056030)) (node (node (lf 12282224791) (lf 103365233967142) (lf 12282224791) (lf 12282224791)) (lf 53331750412365) (lf 3359067) (lf 13825441870)) (node (lf 10847144904496058220550) (lf 9224371956932425629850) (lf 13087260768) (lf 116009885581332))) (node (node (node (lf 11074117765) (lf 74774173319176) (lf 11074117765) (lf 11074117765)) (lf 105015642841255) (lf 13724904574675183108148) (lf 786460)) (node (node (lf 1171471) (lf 801734202898137130) (lf 1171471) (lf 1171471)) (lf 15503843527) (lf 3227941) (lf 927833888658145320)) (node (node (lf 3959660571) (lf 12617367660) (lf 3959660571) (lf 3959660571)) (lf 64327135043605) (lf 3178861) (lf 98964503003188)) (node (lf 57728185999397) (lf 1826975) (lf 9664692240) (lf 1004407181514620964))) (node (node (node (lf 79791760605864921497911300) (lf 103363488907276) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11585104749883086422042) (lf 2015476) (lf 8322285596)) (node (node (lf 1225023080250851340) (lf 10738319416) (lf 1225023080250851340) (lf 1225023080250851340)) (lf 13490487432) (lf 3227955) (lf 12483739706)) (node (lf 105014166282383) (lf 1728711) (lf 3441021) (lf 12214845536)) (node (lf 1417261) (lf 7315726437) (lf 83567178907672) (lf 14966816876))) (node (node (node (lf 7379454313395251101828) (lf 91270202834964) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12685050028) (lf 3252619) (lf 10604232734)) (node (node (lf 29139004497941) (lf 747687703466000420) (lf 29139004497941) (lf 29139004497941)) (lf 100344237589254090412032012) (lf 3260741) (lf 13422362688)) (node (lf 1368227) (lf 761883) (lf 1597622) (lf 112158642536524)) (node (lf 11544101008) (lf 15503777959) (lf 10201563160) (lf 765699906710355976)))) (node (node (node (node (lf 1409359877) (lf 103363220275208) (lf 1409359877) (lf 1409359877)) (lf 64325255864341) (lf 69826438291535) (lf 11274616860)) (node (node (lf 42334217805837) (lf 882795697656070180) (lf 42334217805837) (lf 42334217805837)) (lf 117111747322053) (lf 3408153) (lf 86867861569566)) (node (node (lf 31337759285257) (lf 103365502418986) (lf 31337759285257) (lf 31337759285257)) (lf 53331750412305) (lf 3408225) (lf 1015904)) (node (lf 1035927981128999074) (lf 6510321693) (lf 900799095143366672) (lf 14966587448))) (node (node (node (lf 1006706695) (lf 738678309214519308) (lf 1006706695) (lf 1006706695)) (lf 1107986125593821334) (lf 16443547829) (lf 12214337564)) (node (node (lf 113810124955787) (lf 93469226434602) (lf 113810124955787) (lf 113810124955787)) (lf 57729259987013) (lf 3162407) (lf 7527082324569524437036)) (node (lf 12550660251) (lf 1098999269653364932) (lf 3285391) (lf 102266796212282)) (node (lf 92919941079177) (lf 1585320401457315920) (lf 100065222590480) (lf 116011094589482))) (node (node (node (lf 84122371432583) (lf 738678309348737038) (lf 84122371432583) (lf 84122371432583)) (lf 103916399648939) (lf 8389615675) (lf 819747501761691678)) (node (node (lf 88520417992845) (lf 12617777260) (lf 88520417992845) (lf 88520417992845)) (lf 13893214411) (lf 3359035) (lf 13825917006)) (node (lf 8191210140077751713934) (lf 2023647) (lf 3383707) (lf 102262903668794)) (node (lf 59926403915789) (lf 7852630117) (lf 711652310450946072) (lf 116011630952516))) (node (node (node (lf 1006739467) (lf 12617777172) (lf 1006739467) (lf 1006739467)) (lf 69823350956063) (lf 3326211) (lf 810734802801426462)) (node (node (lf 83418980840614172431630340) (lf 103365099323428) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 120960038027460) (lf 3244363) (lf 786496)) (node (lf 29140078370853) (lf 104576584825608356753915930) (lf 1597564) (lf 116556689047636)) (node (lf 92487031319405306755432466) (lf 13282128667113555558440) (lf 810731504132325400) (lf 882793497022201864))))) (node (node (node (node (node (lf 90117) (lf 6125057697579801018376) (lf 90117) (lf 90117)) (lf 102816619585683) (lf 7449976939) (lf 837753097870065688)) (node (node (lf 9597722763) (lf 134151156957204) (lf 9597722763) (lf 9597722763)) (lf 175926223028280) (lf 3326217) (lf 954863187164561438)) (node (node (lf 10268893331) (lf 103365099765796) (lf 10268893331) (lf 10268893331)) (lf 61028331806735) (lf 3211601) (lf 116561655005256)) (node (lf 125906229436549) (lf 1810587) (lf 12215148608) (lf 122606285062156))) (node (node (node (lf 4630618117) (lf 103363220668424) (lf 4630618117) (lf 4630618117)) (lf 134702322573477) (lf 2007157) (lf 1490972)) (node (node (lf 112711552868493) (lf 801732003874881574) (lf 112711552868493) (lf 112711552868493)) (lf 8412670170696942895236) (lf 3490077) (lf 86869875327006)) (node (node (lf 10738671766) (lf 107764756643908) (lf 10738671766) (lf 10738671766)) (lf 12396576851988690042896) (lf 3162467) (lf 100067638738996)) (node (lf 31338833174565) (lf 8389369885) (lf 774698309201002512) (lf 14966587472))) (node (node (node (lf 11208302727) (lf 882793497290637324) (lf 11208302727) (lf 11208302727)) (lf 31339638497305) (lf 8523800679) (lf 116553870213148)) (node (node (lf 1187857) (lf 97867272945714) (lf 1187857) (lf 1187857)) (lf 57729796874249) (lf 3162411) (lf 102266661453876)) (node (lf 1279072873654419468) (lf 974937) (lf 3309941) (lf 12214829120)) (node (lf 90068884532266470469812234) (lf 1892581) (lf 927820693310537744) (lf 116009886138410))) (node (node (node (lf 92919001325701) (lf 846766899428884494) (lf 92919001325701) (lf 92919001325701)) (lf 138001528610995) (lf 1711436586065690716) (lf 98966650126366)) (node (node (lf 88520417976457) (lf 107762877825092) (lf 88520417976457) (lf 88520417976457)) (lf 1679437) (lf 3408193) (lf 12482773050)) (node (lf 88521290481808) (lf 1108007568218308758) (lf 10201096216) (lf 112158508154944)) (node (lf 11611185293) (lf 16443547845) (lf 7822176175558769311768) (lf 720654014831771656)))) (node (node (node (node (lf 1204357) (lf 738665112659066888) (lf 1204357) (lf 1204357)) (lf 31339638579237) (lf 7449960491) (lf 83571340214296)) (node (node (lf 11476787339) (lf 12617351188) (lf 11476787339) (lf 11476787339)) (lf 614467) (lf 3375377) (lf 837756398552432670)) (node (node (lf 10671546515) (lf 91266444886054) (lf 10671546515) (lf 10671546515)) (lf 122059683872910) (lf 3424597) (lf 13690994764)) (node (lf 8412526037914533249156) (lf 1728715) (lf 12215148670) (lf 1004407179904008204))) (node (node (node (lf 9463472261) (lf 882780299124572168) (lf 9463472261) (lf 9463472261)) (lf 134153036538034) (lf 68727329300565) (lf 13690830876)) (node (node (lf 918828891648401546) (lf 91270203375654) (lf 918828891648401546) (lf 918828891648401546)) (lf 6912811079) (lf 3522847) (lf 11275321384)) (node (node (lf 1269787) (lf 12617351248) (lf 1269787) (lf 1269787)) (lf 1990867) (lf 3211625) (lf 98964368523316)) (node (lf 57728185999399) (lf 1040479) (lf 109960827043856) (lf 950352990869733412))) (node (node (node (lf 13356032135) (lf 1098966279404814348) (lf 13356032135) (lf 13356032135)) (lf 34638576115755) (lf 16577880247) (lf 113256140750876)) (node (node (lf 44531361882121) (lf 10738073656) (lf 44531361882121) (lf 44531361882121)) (lf 110514207752328) (lf 3326251) (lf 12080382004)) (node (lf 88521357615255) (lf 778263) (lf 3219847) (lf 112162400878668)) (node (lf 1053944578930204834) (lf 1990891) (lf 927820696531877904) (lf 116011631607876))) (node (node (node (lf 110512261243017) (lf 103363623354382) (lf 110512261243017) (lf 110512261243017)) (lf 12685099188) (lf 3162371) (lf 116558836432926)) (node (node (lf 1204243) (lf 134151156957288) (lf 1204243) (lf 1204243)) (lf 59928820162573) (lf 3547567) (lf 12483035194)) (node (lf 352291) (lf 6510288969) (lf 1490979) (lf 109959619280968)) (node (lf 1417385) (lf 7449944167) (lf 10201071640) (lf 74772159561736)))) (node (node (node (node (lf 7158066364012550996100) (lf 747672311913824264) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 64324987412501) (lf 68726792233005) (lf 954849988058529820)) (node (node (lf 1155085) (lf 801730904363253796) (lf 1155085) (lf 1155085)) (lf 97926681079912863791333380) (lf 3277077) (lf 918821190502973470)) (node (node (lf 12282159239) (lf 91266445082662) (lf 12282159239) (lf 12282159239)) (lf 44535523155985) (lf 3391835) (lf 14227865684)) (node (lf 10847144904496058220550) (lf 6510321749) (lf 819738704729014288) (lf 14161510420))) (node (node (node (lf 13221601413) (lf 1098953083654373384) (lf 13221601413) (lf 13221601413)) (lf 855784546461073558) (lf 112434676543674628493180980) (lf 1015836)) (node (node (lf 9961593089371192508422) (lf 93469226237994) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 13893165191) (lf 3260709) (lf 92367299018792)) (node (lf 3959676955) (lf 102762089264516544363790356) (lf 3244397) (lf 98964503232564)) (node (lf 57727112224777) (lf 12986944728738600517712) (lf 9664708624) (lf 950352991003951142))) (node (node (node (lf 79791760605869319544422404) (lf 103363489103884) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 94905178124557991190806554) (lf 2056315) (lf 8456503324)) (node (node (lf 1225023080250851336) (lf 107764757299268) (lf 1225023080250851336) (lf 1225023080250851336)) (lf 1663051) (lf 3309875) (lf 1491008)) (node (lf 8191075032088930599054) (lf 2023635) (lf 3506557) (lf 12214845564)) (node (lf 24741897609229) (lf 7852597349) (lf 86871619387416) (lf 134154580099188))) (node (node (node (lf 7379454317793767399558) (lf 93469226123284) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 1564735) (lf 3285391) (lf 819754098831556638)) (node (node (lf 46731190542357) (lf 747687705076613156) (lf 46731190542357) (lf 46731190542357)) (lf 100344827939107644646129676) (lf 3293509) (lf 13690830912)) (node (lf 1400995) (lf 1007691) (lf 1335360) (lf 112158642765900)) (node (lf 1466419) (lf 135255433986214) (lf 10201579544) (lf 801728703729385480)))) (node (node (node (node (lf 2483101701) (lf 74772159856648) (lf 2483101701) (lf 2483101701)) (lf 64324987297813) (lf 1648378493627318350) (lf 92363272028188)) (node (node (lf 81000833945388945089052676) (lf 90170691551268) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 125908377215173) (lf 3424537) (lf 86869740617758)) (node (node (lf 10330428896601853558792) (lf 103366038847538) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 53331750395977) (lf 3440993) (lf 1032288)) (node (lf 1035920284480454790) (lf 8389369941) (lf 927820693310242832) (lf 14161510560))) (node (node (node (lf 2617319431) (lf 747685508469276684) (lf 2617319431) (lf 2617319431)) (lf 1107989974220062870) (lf 16443416757) (lf 116560447045660)) (node (node (lf 113810124955783) (lf 93469226631210) (lf 113810124955783) (lf 113810124955783)) (lf 57729796874309) (lf 3211559) (lf 100067101884460)) (node (lf 12550627475) (lf 120960574963908) (lf 3342703) (lf 102266796228666)) (node (lf 11342766217) (lf 843877) (lf 100065222836240) (lf 122608164356138))) (node (node (node (lf 92919001325703) (lf 747685508603494414) (lf 92919001325703) (lf 92919001325703)) (lf 138001394393267) (lf 8523833403) (lf 756691605259616286)) (node (node (lf 9731956877) (lf 12617777262) (lf 9731956877) (lf 9731956877)) (lf 15772262603) (lf 3391803) (lf 14228570196)) (node (lf 88521357598865) (lf 1826967) (lf 3408255) (lf 102263038115898)) (node (lf 11611234469) (lf 7315693637) (lf 711652312329994264) (lf 14160855120))) (node (node (node (lf 2885787659) (lf 107762877497364) (lf 2885787659) (lf 2885787659)) (lf 69823216705567) (lf 3350935) (lf 837769596852715550)) (node (node (lf 1237015) (lf 90166933258276) (lf 1237015) (lf 1237015)) (lf 112713499443340) (lf 3391821) (lf 1015872)) (node (lf 88255274378863047984037892) (lf 1827037) (lf 1597566) (lf 8456732768)) (node (lf 102816619602099) (lf 13282128667113555558440) (lf 810731504266543128) (lf 87970057682952))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 738665109437841416) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 133603213631667) (lf 7315742795) (lf 837753101896597528)) (node (node (lf 10403029131) (lf 103365099159572) (lf 10403029131) (lf 10403029131)) (lf 21475369022) (lf 3195149) (lf 100066162114590)) (node (node (lf 10671562903) (lf 1098981674178215972) (lf 10671562903) (lf 10671562903)) (lf 100948774286038799349235726) (lf 3293521) (lf 13422559304)) (node (lf 6641602578041397330052) (lf 1827019) (lf 12215148640) (lf 116011094343692))) (node (node (node (lf 2483200005) (lf 103363220701192) (lf 2483200005) (lf 2483200005)) (lf 134702859460773) (lf 68727329415253) (lf 12482723868)) (node (node (lf 112711552835717) (lf 91270202982438) (lf 112711552835717) (lf 112711552835717)) (lf 8412670172895966150788) (lf 3359007) (lf 12215189544)) (node (node (lf 10268885128) (lf 107764756840516) (lf 10268885128) (lf 10268885128)) (lf 696403) (lf 3228003) (lf 100067638755380)) (node (lf 22542605918217) (lf 14832804045) (lf 12214992912) (lf 14966587496))) (node (node (node (lf 13355786375) (lf 87970326118412) (lf 13355786375) (lf 13355786375)) (lf 35737953443865) (lf 2023667) (lf 6442975260)) (node (node (lf 9346855575561) (lf 97867273142322) (lf 9346855575561) (lf 9346855575561)) (lf 99135164195684672269221896) (lf 3195179) (lf 12080119860)) (node (lf 1302559) (lf 729111) (lf 3252619) (lf 109963377606728)) (node (lf 10994736881380117200906) (lf 1925349) (lf 79173159223312) (lf 1098994318964588586))) (node (node (node (lf 110511187370117) (lf 846767998940528654) (lf 110511187370117) (lf 110511187370117)) (lf 9224227824150620029082) (lf 14093884496544902529118) (lf 12215107614)) (node (node (lf 9731940489) (lf 1098986071956291652) (lf 9731940489) (lf 9731940489)) (lf 59928551710733) (lf 3440961) (lf 109963645616186)) (node (lf 10805772432) (lf 6510288981) (lf 1335324) (lf 113256140750912)) (node (lf 12684992653) (lf 16443547813) (lf 98966247473176) (lf 846754804398145544)))) (node (node (node (node (lf 1138823) (lf 747672308692598792) (lf 1138823) (lf 1138823)) (lf 31339638579221) (lf 16846250155) (lf 83571340443672)) (node (node (lf 13624270987) (lf 134153036005396) (lf 13624270987) (lf 13624270987)) (lf 1614019) (lf 3490065) (lf 837756400431480862)) (node (node (lf 12282159251) (lf 103365233737766) (lf 12282159251) (lf 12282159251)) (lf 122059683840142) (lf 3490133) (lf 13691240524)) (node (lf 8412526040113556504708) (lf 2056395) (lf 13087719550) (lf 116007872856076))) (node (node (node (lf 11074084997) (lf 74773770665992) (lf 11074084997) (lf 11074084997)) (lf 134152566751396) (lf 68727329169461) (lf 13825064988)) (node (node (lf 918828891447050372) (lf 91270203408422) (lf 918828891447050372) (lf 918828891447050372)) (lf 13893181639) (lf 3178789) (lf 100066833203240)) (node (node (lf 2080612379) (lf 12617367632) (lf 2080612379) (lf 2080612379)) (lf 1728659) (lf 3309929) (lf 918833288486420532)) (node (lf 57727112241161) (lf 778271) (lf 116557896908816) (lf 116011094540324))) (node (node (node (lf 1122313) (lf 846766899294666764) (lf 1122313) (lf 1122313)) (lf 11585104751532957909018) (lf 16577781943) (lf 116554675683356)) (node (node (lf 1224988445433233416) (lf 10738270264) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 110514207752328) (lf 3162419) (lf 12080611380)) (node (lf 88521357615247) (lf 974871) (lf 3391869) (lf 113261912506446)) (node (lf 1053936882281627786) (lf 8929278100447367282850) (lf 79173293703184) (lf 12617146448))) (node (node (node (lf 6198790635083801870468) (lf 103363623370766) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12685099180) (lf 3187075) (lf 10603986974)) (node (node (lf 3422724115) (lf 747687701855387684) (lf 3422724115) (lf 3422724115)) (lf 59928551661581) (lf 3178821) (lf 12483264570)) (node (lf 417827) (lf 6510288921) (lf 1491107) (lf 927853681880711244)) (node (lf 1417361) (lf 7047274535) (lf 116558433779736) (lf 738678308946083848)))) (node (node (node (node (lf 1089541) (lf 765686708812726280) (lf 1089541) (lf 1089541)) (lf 31339638464533) (lf 13429720636300764741676) (lf 86867861291036)) (node (node (lf 24740957921293) (lf 90170691354660) (lf 24740957921293) (lf 24740957921293)) (lf 97926681115941660810297348) (lf 3293461) (lf 927828389891932190)) (node (node (lf 1253401) (lf 103365502173226) (lf 1253401) (lf 1253401)) (lf 53331750412361) (lf 3318163) (lf 14228095060)) (node (lf 127005875314855) (lf 6510321741) (lf 684626316519211024) (lf 116009483894820))) (node (node (node (lf 13221798021) (lf 846754804666581004) (lf 13221798021) (lf 13221798021)) (lf 1107989974220161190) (lf 16443662549) (lf 1032220)) (node (node (lf 87420906365067) (lf 103365502828586) (lf 87420906365067) (lf 87420906365067)) (lf 8486430125394151096454) (lf 3309861) (lf 92367433236520)) (node (lf 10671579283) (lf 102762974726248130400632852) (lf 3309933) (lf 918836590779400250)) (node (lf 57728185999369) (lf 1585320401457348696) (lf 810727106220032016) (lf 950357389318963242))) (node (node (node (lf 79791760605869320014209030) (lf 103363489136652) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (lf 105016045559987) (lf 8523849851) (lf 8456732700)) (node (node (lf 1225023080250834952) (lf 12617777232) (lf 1225023080250834952) (lf 1225023080250834952)) (lf 5302231115) (lf 3424565) (lf 13423263816)) (node (lf 8191210140627843104918) (lf 1728663) (lf 3539325) (lf 918836583665762362)) (node (lf 59926403964965) (lf 7047258181) (lf 819742003800817688) (lf 122608298065982))) (node (node (node (lf 7379454317793767399556) (lf 97867272699924) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 35738356244511) (lf 3293443) (lf 810734800788160542)) (node (node (lf 46732801155093) (lf 846770199440212004) (lf 46732801155093) (lf 46732801155093)) (lf 112713566560397) (lf 3342661) (lf 13825065024)) (node (lf 1466531) (lf 614427) (lf 1597504) (lf 113258154164302)) (node (lf 11289668610479358230546) (lf 1621353597059760200) (lf 7379508360984463310872) (lf 87970057486344)))) (node (node (node (node (lf 4630585349) (lf 74773770469384) (lf 4630585349) (lf 4630585349)) (lf 11363716797751741530132) (lf 7852679219) (lf 927833887449874460)) (node (node (lf 112709673787531) (lf 90170691747876) (lf 112709673787531) (lf 112709673787531)) (lf 125908377247941) (lf 3375389) (lf 954849988864278558)) (node (node (lf 10330573028832560988180) (lf 12617318456) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 44535388905489) (lf 3490145) (lf 1032316)) (node (lf 8486322021408760414342) (lf 6241820701) (lf 819742003263946768) (lf 14966816928))) (node (node (node (lf 2617368583) (lf 765699906978791436) (lf 2617368583) (lf 2617368583)) (lf 9076653868811560468630) (lf 1103514964915290292) (lf 12214599708)) (node (node (lf 927820697673220230) (lf 1098971778305130538) (lf 927820697673220230) (lf 927820697673220230)) (lf 44535120437257) (lf 3227943) (lf 7527172396562072010796)) (node (lf 1279038238836817932) (lf 134155184283858) (lf 3178869) (lf 109963377180736)) (node (lf 11342749833) (lf 876645) (lf 837748699823554576) (lf 1004407181917274154))) (node (node (node (lf 110511187370119) (lf 765699907113009166) (lf 110511187370119) (lf 110511187370119)) (lf 103916399583387) (lf 16846315707) (lf 756691607272882206)) (node (node (lf 88520417992841) (lf 134153036365940) (lf 88520417992841) (lf 88520417992841)) (lf 13758980235) (lf 3506491) (lf 1491040)) (node (lf 88521290481808) (lf 2023623) (lf 3506559) (lf 954873077803057216)) (node (lf 12684992683) (lf 7315693605) (lf 711652312464211992) (lf 720652915320127496))) (node (node (node (lf 5033271307) (lf 10738073620) (lf 5033271307) (lf 5033271307)) (lf 105015911309471) (lf 3178761) (lf 900819991636017182)) (node (node (lf 1677910035) (lf 103365099520036) (lf 1677910035) (lf 1677910035)) (lf 120960038027404) (lf 3490125) (lf 1032256)) (node (lf 88255274414891845003001860) (lf 1810643) (lf 100067638149155) (lf 87970057707528)) (node (lf 100617462112403) (lf 1621353597059530792) (lf 100065759461400) (lf 87970057879560))))) (node (node (node (node (node (lf 1106053) (lf 846766899026231304) (lf 1106053) (lf 1106053)) (lf 8929061900174174208146) (lf 7315742763) (lf 900803496814116888)) (node (node (lf 11476770955) (lf 103366038798356) (lf 11476770955) (lf 11476770955)) (lf 21475369016) (lf 3293455) (lf 100066162343966)) (node (node (lf 10268893319) (lf 90166933454884) (lf 10268893319) (lf 10268893319)) (lf 113813078204559) (lf 3375445) (lf 13422805064)) (node (lf 8412526040113757855906) (lf 2056415) (lf 13087719520) (lf 122608164110348))) (node (node (node (lf 4630683653) (lf 103363220717576) (lf 4630683653) (lf 4630683653)) (lf 103366241173668) (lf 68727329415221) (lf 524316)) (node (node (lf 774698310208405636) (lf 103365234393126) (lf 774698310208405636) (lf 774698310208405636)) (lf 1630279) (lf 3408159) (lf 11274813480)) (node (node (lf 87971199107208) (lf 107764756873284) (lf 87971199107208) (lf 87971199107208)) (lf 1745107) (lf 3309923) (lf 837768495059386420)) (node (lf 57727112241189) (lf 794719) (lf 102264245534736) (lf 14966587500))) (node (node (node (lf 11208351879) (lf 87970326315020) (lf 11208351879) (lf 11208351879)) (lf 1405154423310975000) (lf 2023655) (lf 8322023452)) (node (node (lf 44531361898509) (lf 12617777208) (lf 44531361898509) (lf 44531361898509)) (lf 110514274869385) (lf 3244331) (lf 112162266251316)) (node (lf 10551960965571011592206) (lf 974931) (lf 3449251) (lf 109963377623112)) (node (lf 129205167038635) (lf 1925351) (lf 900799098767605776) (lf 14966816824))) (node (node (node (lf 92919001391241) (lf 846770197963816974) (lf 92919001391241) (lf 92919001391241)) (lf 9224218816401005428890) (lf 14093884496544902398014) (lf 102265185058846)) (node (node (lf 10805715085) (lf 134151156957264) (lf 10805715085) (lf 10805715085)) (lf 59928820162629) (lf 3506497) (lf 112162668904506)) (node (lf 303139) (lf 5973385289) (lf 1597468) (lf 8456503360)) (node (lf 103915460010125) (lf 15369543845) (lf 12215058456) (lf 639585919246123016)))) (node (node (node (node (lf 1204359) (lf 846767998537875464) (lf 1204359) (lf 1204359)) (lf 64325255864371) (lf 15772246187) (lf 10603446300)) (node (node (lf 13624500363) (lf 747687708834709540) (lf 13624500363) (lf 13624500363)) (lf 1630403) (lf 3522833) (lf 837756400565698590)) (node (node (lf 10671546503) (lf 103365233934374) (lf 10671546503) (lf 10671546503)) (lf 999912930287337614) (lf 3359063) (lf 116562057658446)) (node (lf 1324114368224616482) (lf 1663131) (lf 10939777120) (lf 14966587412))) (node (node (node (lf 13221568645) (lf 74774039101448) (lf 13221568645) (lf 13221568645)) (lf 134153036538020) (lf 13724936101522781798452) (lf 14227767324)) (node (node (lf 918828891648401540) (lf 1098969579281874982) (lf 918828891648401540) (lf 918828891648401540)) (lf 15503794375) (lf 3195173) (lf 92365419708456)) (node (node (lf 1946378251) (lf 12617351272) (lf 1946378251) (lf 1946378251)) (lf 1744981) (lf 3342697) (lf 98964368785460)) (node (lf 31338833158153) (lf 1827023) (lf 9664462864) (lf 122608164306980))) (node (node (node (lf 40134926016521) (lf 846770197829599244) (lf 40134926016521) (lf 40134926016521)) (lf 11585104751532957843482) (lf 2023669) (lf 116556688949276)) (node (node (lf 10035389073414974177288) (lf 10738303032) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 13490503816) (lf 3195187) (lf 12080627764)) (node (lf 105014166282395) (lf 103367511432038938879508502) (lf 3416479) (lf 12214829152)) (node (lf 1053944578863022218) (lf 1876069) (lf 79173293932560) (lf 14161510508))) (node (node (node (lf 7379382255801213173892) (lf 90170691190804) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 103916332548268) (lf 3219847) (lf 10604216350)) (node (node (lf 945853788618670227) (lf 846768000416923684) (lf 945853788618670227) (lf 945853788618670227)) (lf 100344827939109294114947140) (lf 3195205) (lf 12483280954)) (node (lf 1351843) (lf 1007709) (lf 1491011) (lf 112158508318796)) (node (lf 1384593) (lf 7449927719) (lf 10201333784) (lf 747685508200841224)))) (node (node (node (node (lf 872488965) (lf 801715505831755784) (lf 872488965) (lf 872488965)) (lf 64325255864357) (lf 69826438324303) (lf 86869740339228)) (node (node (lf 42333143965709) (lf 103365100175396) (lf 42333143965709) (lf 42333143965709)) (lf 97926681115943859833552900) (lf 3375385) (lf 954849988058808350)) (node (node (lf 31337759301653) (lf 103365502402602) (lf 31337759301653) (lf 31337759301653)) (lf 44535523123217) (lf 3375457) (lf 14228111444)) (node (lf 819747502366670982) (lf 8389402717) (lf 9663905808) (lf 122606553661476))) (node (node (node (lf 1105927) (lf 87970325626892) (lf 1105927) (lf 1105927)) (lf 1107989974220161174) (lf 16443547861) (lf 98964502642716)) (node (node (lf 113810124972175) (lf 882798996190953514) (lf 113810124972175) (lf 113810124972175)) (lf 1646665) (lf 3326245) (lf 11543248940)) (node (lf 10671579275) (lf 102762974726246480931749908) (lf 3342701) (lf 102266795982906)) (node (lf 11342766245) (lf 1585320401457348688) (lf 100065222328336) (lf 116009885696042))) (node (node (node (lf 79791760605869320014209028) (lf 87970459844622) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (lf 105016045559979) (lf 8389615723) (lf 92369580261406)) (node (node (lf 79724190736521) (lf 12617777256) (lf 79724190736521) (lf 79724190736521)) (lf 99740291179273090748661770) (lf 3178809) (lf 13691699276)) (node (lf 8191210140627843104910) (lf 1827015) (lf 3359103) (lf 954865381221597242)) (node (lf 59926403964941) (lf 7047258149) (lf 6862900447727854010392) (lf 116011630723140))) (node (node (node (lf 1138699) (lf 10737877012) (lf 1138699) (lf 1138699)) (lf 69823350956091) (lf 3318163) (lf 810734802667208734)) (node (node (lf 46732801187861) (lf 846774597486788644) (lf 46732801187861) (lf 46732801187861)) (lf 121509793800333) (lf 3424585) (lf 14227767360)) (node (lf 1351717) (lf 1007643) (lf 1015843) (lf 116556554829908)) (node (lf 11289920812058490978322) (lf 1621353597059760168) (lf 7822230218754297856024) (lf 103364831543304)))) (node (node (node (node (lf 1409392645) (lf 882808890184990728) (lf 1409392645) (lf 1409392645)) (lf 11363716796102272647188) (lf 16846332147) (lf 11543085084)) (node (node (lf 112711552835723) (lf 90170691797028) (lf 112711552835723) (lf 112711552835723)) (lf 8412670172896167502018) (lf 3391773) (lf 86869740879902)) (node (node (lf 10330573028832560971784) (lf 12617351224) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 53331750395921) (lf 3514795) (lf 837769598329110580)) (node (lf 1035927981061849222) (lf 8389369933) (lf 92368640737296) (lf 122608701145156))) (node (node (node (lf 9597689991) (lf 87970325921804) (lf 9597689991) (lf 9597689991)) (lf 35737953542185) (lf 2023543) (lf 102258876825628)) (node (node (lf 927828394321764490) (lf 97867272749106) (lf 927828394321764490) (lf 927828394321764490)) (lf 57730333745221) (lf 3309863) (lf 918828890439909420)) (node (lf 1279072873654468628) (lf 134154714497220) (lf 3195253) (lf 112162400469056)) (node (lf 92919873962120) (lf 942183) (lf 837748703850086416) (lf 950367284923760682))) (node (node (node (lf 110512261111943) (lf 103364831592462) (lf 110512261111943) (lf 110512261111943)) (lf 138001394393259) (lf 16846250171) (lf 819749700784979998)) (node (node (lf 9731956873) (lf 107762877595716) (lf 9731956873) (lf 9731956873)) (lf 15772278987) (lf 3350935) (lf 1491068)) (node (lf 10805821592) (lf 1630359) (lf 89619862372368) (lf 109959484866624)) (node (lf 11611234445) (lf 7852564549) (lf 6641584554839210524696) (lf 846753704886501384))) (node (node (node (lf 2885804043) (lf 10738270228) (lf 2885804043) (lf 2885804043)) (lf 12819316894) (lf 3211529) (lf 918834390145531934)) (node (node (lf 2080579607) (lf 103365099716644) (lf 2080579607) (lf 2080579607)) (lf 990904631520952460) (lf 3359055) (lf 112163608428616)) (node (lf 88255274414894044026257412) (lf 1810635) (lf 100067638272052) (lf 87970057805832)) (node (lf 102816485367955) (lf 1621353596925313064) (lf 100065759690776) (lf 87970057912328))))))
set_option maxRecDepth 524288 in
private def p14807 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x4b41d684aa823b03fc08e44eb8a3e1432247c4eb091d047e2ac84fe8237047c1a2811a930f0ddc1b7813e930b0474272c49b09c90ce6193833889e70c9c2794983820a056c091451d8a3a147c2738286930303cc09f4541875a15024bfc83109c5143e1d5850e92970eac4a5497d8762044409c815892c704c44bd495b85b20e4211ac3a7072e11544b1423384660d8411a455d8946147c2a9450f8aba0522030c3b112b5016603080590025136e2a784da869f1564287834e89d313ac274496388ce258c1da497b81e204fa4bcc36b06420eca4a8c39912a125b60f98236894b138427385590a3e129428e896d029112ae4a880ff0a42052427584aa92ef0e641b68951023a146c24dc547093511162238445079915062a0814892df138427385590a3e129428e814906e20ed24b2c3ab073225ba19fc327067d12a6254896505090cf619383a5067925d6193833c86730a6419c4973864e0ce24b8c51f0a3925be1b68969076914de098813e893304fc24f8498892f04b407f8537029101d624b811c80e701cc003807492db0d141da496b81e6128619284a090231164230426583f609922a6c3ab076a145c2ac84a50aae2042253c3ab0a9904de1d184a6816b04dc05a815292d30a0c4b3c51d12cb147c27349638a2e25862ac855692bf1124088895d83f608da4adc27d02220552253c279094d254e1b8846092a30db41da494b88ce155c2ac84e10505250e13c83ad0a9b0e5c29f88150a9a0d0c2a78519076920ce3f584609063153c2a6482f875a09d409981489057154428583349053146449b481b8a1a147c2a98460902f11843f589368a17151c28543ff864a0d9419a83ff126d20561d584550a7e119c2a6854f0ab5129e1d584550a7e15342a784a70ab620460a4834d08cd128619a850b0a8e128409f47eb928615323f3c10902451f8628f84a88a87251409f449f8a9e127a2a0c283094a1564270453f88aa118229bc13f094a156424e417b805205ea279c3a505320cea25cc0510972152423e43f1888e0fc2057c0db014d02ae0558009015d133e205807f0381133604581cc898b0a241768296897b145427944bb834e2042242c28906620a521f8c3f106c511ee2a5848488ef14fc2a5852a88e71524266438d871a0bf2238c4770a850a9614682a488df012c1b1446d883a11ae27884730a8210c20f3c16f0062079c0c24421808e066a1e7c47b0a6d09662a484b8849705bc01a83e7031508c62988414830711c425e403782de108440d87eb006e0824106894b0432060c40b8815106606840db816b07ca2044416818d07da002c018826f0fc209240c7882f038712ec2a584c4806f1fac210816f038606dc4a6882b030620c41258829006e06240038197046220b440b83d501da208411288330662107423681f68497070c41881b7030611bc12c40378fd60f944198421038606dc4a682d112b60f3c1e184ed102a20c40c1882b004e0a240b78199033600dc02387e700fe254412588290462205c076841d000a10c4267846a92a3070c0db883104b2060a276c1b702de1ae40c483c3078a13b2418c1b7030610840b7816b02da205440b86b903120f0c1e2819903f6072a35cc0070012066c1e381cc88df06dc0c1842102de09241258815039607241e280090311092e125846e830710844a6882b02de061c0c18184899f152429e446f92a6205a12cc421038606dc4a6882b04b2254c3f5883306620f7c40b841d03ea11b6266846d0a7a10c212cc1c3036e10840b783e5030e089441041c38fd610840b7881102d2254441983e50d7220a44108225030e06340d08009001600c441687e107da070c0c784bb08de1314267882f102a07d412c881683eb03b40fa482f80f6071420588308387092413788170496070a35cc9511066208441783e5084205bc112818d001200c401a87e110560bec17686b903ae205412b81c889af13342a484d685430a3401a83e70541256e197833110562566146803507ce0a8a4a8c8110842254440b882112af088413849558a520fda24ac0f908ef11dc24a495384422082261c549098525460b487eb084203b420e81f7099a11b429e8951129a20ac1ef8331086125460b4841d0fd603b40fb84cd08da14a40d0882d07a60fb41fb494f8a96133a276c19b001a0732180c44908a10bee180837f05f510860f0882085bb0b7417e426f8842081a0e1c1c91029060e3f580310fc20054004828902de0f141e783e5030620bc41982ed06620a5c276846d0986073440a816b080e01ec0eb81c3049209bc410494d82de00d41f381888a6714cc258c545096109662108259040d252e3f5881b041a08644108817106609641f28421040e002c0c6452588e214941e0494989861524298419182d600f40c840c18ab2129205fc0bf001a0302284c03b0a11251e1938362927f0ebc49f478b810e077c05347898f121e2c1b1440d881a073222ec45f08ba0f3249cc93902b204dc009450987da064a1ffc51907fb153c28443bb87fe0eec1fe4945893e250e2a7851892830b54178434b869a0d2c233493f855a0c3224bc4a50ab2125a2aec4670952147c2ae493d82620932281c4ef0a96140a49dc3eb0816106a49cc10b026a05620aac13902a924de1d3836507260ed249ac395063e0bc2044c08501120e42499c16702f5) (q (ReplayFast.packedGroup 6 0x861ab8021070a0dec3c187990f3a0b24112843b0872099417e87970f4a1ea414681b1056e23d20fcc41d03f11e2600681cc8d7b00b40c443898f5e07643e8435987ee277c0be4357940203a41ad83b113c10bfe3ce82c90f4e08940ec879685930d6422842658f3e1e0c1c2835706f61e9416487a705fe1e8c15d82ed0d7905fe0b080e3024900861d8826504d209fc0e8820906ae0d641ad87c9071207740f081e50f7a1ec43c487d500f6101c01081c1098e12c41ee817e8f930ec431386f90dfa19a44c586e284cf011c0cb426584ce1f2413383b113e609944fa86e087130ec41c486ef04f2199a1c4c3b104ea09dc3384387860624ea140c3b102bd09961c4838704c9099e13383b104fe0a040fd81db044d281602181968ebb0dac3ae4a0384f209dc33d4a01876205824ffc27f046d27f6252828493e300ec4f849fb81d205824fcc03b032502fe06180be93ef00f44f842678762099c14049f58cca09e436949f393e61bbc4fa89f304f21b8a4fac9f30762199a4f9c3b113e627d413b866893eb27cc1d8867093e709ec13a86fc93e30fbc0c9426784ce09fa4f7c0e702c12786092815e84cf0e241c38266921710ec18043b386ca0eca133c1fb04cd24161fc8511098123ce10a89048a670f744798533082923d61f583d713c223ce0108932903b13d4241481385620c2214ec3a505b20a7417c480b86d60ea20d4c81311f623cc0d4880a902720740d181af1025207640e81a51215213e3fe88ab034a22720e9c1d311ea213c0ea884c91eb075c47a41d390aa24040e9891693db123c29049eb87ca061a47ac1d911e927a64a2814092c727244b14143837a061209ec13d06e2050a4f3c0b900250c7604b831d019d0b86170801293cb020c05e49e386da0ed24f0c3f913bf144425b49dd8272055a4edc35f0599270621683fe92f30e4c4bc493993820a4a09ac135127127661fc805113af1204296498d825a263240dc81b06692756209846293a70f940c6407581fe01d44c649d186de0ed24d8c131074605024a4c2ad059d14e61cc89b08a6303c429c44c3882a25240e04251882a07cc298825109860702414c49f1051273e079853889f3106427c49cd840a07ec21e400589ea0012292c08b00250b5e29282d693971154415454381e60e74096854312a127264a28950938f021c0e6499b8086266a1d9c39307652716207808f0399270e018818c938313d425b49bf825a052215ac2b506c526f61398154937726c44a283b4937325c41da49b78106029a4dac2ad061126ce28c896f893e20c44b749b1825a04fa02dc05b020e04924d7c38f05f926b601983e3054525e64bc833484630f041184405880a0de24d5c35f02490a961f382a493530414093406f805e01ba4d3c0b102b1269601f806e934700bc01582fa93430ddc23342df85be0c224cfc13902b125ee211897482270b6c1c8410d822604320a3c399076a04b428b80c1028d25e61fe8519076925de22a846692df261c230496b8aa2118249cc10b01dd205e1398158901311d427c46b9874620422acc03507ce06322a7c2d9061d152e15682c88a9301141b14547853a25ca086c10d002512861ce84a08a770e5c40b4539874e25da297c3a712dd125e1d684968a4f0e744b544a5874e1292236c20f08d9148e1d8893887ff0e4c1ff451f874625ea28ac3a712f105ee1f0817a8a270e8c29f44c587b613120fac16d03e914260d68508877305cc35c43a9874e0ee20fbc16d03ed07e60b681f8831f05a40c741c182d607020e2c16b03890a4e1448292852b0a2414a429785120a5a0bfc16702fd0c161d48304866b0c9419a4337864a0cda1dbc3a7076d119e1d58466828f0eb40a34469875611a2232c3ab08c905f60b3817c891b147c24644a38a3e128a277c54b09dd12be2a584ae89ab151c26a44798a9e11e227dc54f09f50de62ac837889b3156426c44df89be14ea288c4df0a5d13d626f84f48a0b145428244878a2a121a240c5150901124e29c84928783152429183c089f3149c1e043798a220de223cc51306f10b5e27c82d6800b11e400244cf87da064e0b4819282930eb40a443b3874e0eca19cc3a5067113360b584ce884305cc266440d82e21082137c17504dd0a7e0b9840c831b05bc0c6418b82de062a146c28d053d0a8e14682a281df0cb4077418782de061a0c4c16f031106160b78184833b05c40ce419f82e2067a0e4c1730391066e0b8819a833305c40cc419782e2065a19dc32706750ad614782b4839f05cc0e741cb82e6072a0e6c17303990c2e1d7830a86130ebc184430d875e0c32187c3af061d00de01b8808840f05d410341538762054a0aac3b102a9055e1d8815692fb09f44be44ed83b613b20acc3b102b126761578362933700ac036499988aa11844cbc42308a1086e10c821b11f102d61d880b4932b09f40888236905710b44154993874614da4c7c42d131d13f62a9851f09f920ae19283a31055264608481249057118407b882a92a30e9c4a8498f874612821dac3a7076926361d680ff0291155e1ce80f30a6d13de2a384f68a8b15641d5855708cd13462a284d093170e6422d813104f615362a683450686143a050c0a100250cce19283329313025c0a0450d893e138a250c0f7094113fe07b813e8427084c09f4475800a145423a44ab8732) (ReplayFast.packedGroup 6 0x21ca057c083015d12d60bb87ff035e085441584b5090212f408c802503aa076441e83dd03a221244718033115a014c0008039018626dc42e48ad83aa22e416188ba909327d445c47ff912a0754459430f83a227ac1f289d31386068400a8035005a21243ff81b7144e2874474830f115a0fb401d805308fa09644fc4a2783ae21cc45b88bb11662284160898f023200ec27a848300a521260d088371092210c3ee81b707b6211c41d883f05820fb401d8119143d28962418a238a220fe250dca1b1081238e47181d5116d288645d81d511d120be41788d8898b21cc45888b3066211b426247ff8ffe075c3f84439805a10e21e5c3cb0879287e1fd89d700a5287647482c111c5286e46c81d7116928660e880aa942f08944e942df848214c2156c12d073227f214dc2ad0a961e9416f829b088915160988544892f05940b08105133d09d61ce80f304ea125a4eac3a313a903461cc809501a10cce07983328f7709e4255450f81fe04b413c850e89a7134c1bb87ba866b0e7419a496b8a160ddc4b544e581e20904272813d093e138c14344e581960a1c272811a942b10ec19e43138742025c18943ad825a0eb22aec55d0a2526fe06089be9427127424f89610a32119c1a183b48f0704140ad87829423018c0924975887625d2068c0d1076d034e47a80d2941f02c40ac82730509262619884608467019c092417582ea05c411948f187aa2622123c24711e206b40d2424782ee06cc0d2420f841e091a4b4c1030245257e4b48950811b023405e492184f204b422a894b069a1502444c27d12bd13fe07380db02a5086e444821b1241135e1ce84fe848f091c26b89e8852b00641e982c106620a54506c82d07f5282e0f0814294130f0c4dcc43d08a124f622c893c9037206c1424431868626e21e0c241078210c2503c4230a25280e35c81f3084608b2500c11307992576224895c9343012c0cd452f89c214bc2528961068626821d4c24106da0ea414149f585ce0af4149446b866211ac24249f386060c8a226c10908990026006800900e127b607680f893d310740fb49e180fe1334264c0b3090e13224efc3d702f911c613c8496886703b4198841d01f211c421944f181f213c414b476f87420e8c3b740d193da03424edc25908e627e41df81f6903b0f541608001103a0a4a4e8c945132525b601c8017018a01423d1c3d107da0b0c1fc440f8632103a3d0c7a10f460e422a2c51709b225b4126414988aa09e40968149050a0d342a249bb87361e3a15ac3f1056926760788496872b0e5418f83b686570c9c195843c9337254429084e904ee0a124c7c01707a20bb44c4c2c1052520561a1881480eb03cc03a4799808606ec0cd478f81e6125a2c1c5830a8f0424224878e881f0e5c1db413b886e151a02bc79900ad03be09d80ee80ab035c02a408f881e023a1d6c397075925fe16d84108f3f0e5c3cf837292cf00bc15183e308a1202e190880a8a8b1514270452f84f21384273852f12c225c44e8834a92b7095411d494188aa118a49dc4230a7d0ace16c82b292371ef437f43a992ce0ea2489c3970a7d03be10180ee920f017409247eb8fd6118a278c49309e123d6026812486170b64185429d864e0ebc16c8813053923ce1d7895a905b13bc29544fd85b226d214ec29d09f90ac6158830c834b20b448381a5122522061588362866b03cc19a453981e614e2417c1d5116920ae00d83dd02f91f863f082828983137c260481b9372139a11ec17502e208f23f0c4e3093e261a3ccc2790f311f561d1841309a61574231453d939226c207ac39b01e907fe09d81fe87830f0429e44d3874202640a0427b83e60932099c13304f51256076849509a512a604a8140829312a40a447c985320b421cfc39b10210ca622c832908c10dce1cb83b485df0e7c231837305dd11fe13c86ce85ab0b5423f444d889a26723dec10900d604923ddc39f13a9142613c85f286270c4c4a044fd88ba0e42114c1fb04510bce27e82f288ff0c4c182447b88f611fa07ac0f50a111ec613c8750897305a401d84b8854b09e438d421191f2246c108888884a7001c05441cf806a0a920b6c16b02da094a047c08f039d1ea61e581ce8f4f00fc036430f861e233a132c3e503c60992187c88102321ffa159c2b3061d1e961d782ad128d1e7e3f5881087e70abc1f9479984ea1cea02bca0300ae1a3a194c97f05090a3e147832906c507fe0ff80ef820603ba3c7c17502e208e202bc2750f1d015601f802b00e1000602a800100ad1e3e13b86888a6707642994527874226221abc21911e504de096813682f706ec1ab4143805a050a0b3c16702f5131601184c489bb03dc29343ad88aa09e42a6427b849a137426d87e10ab609ea170c30d06160acc170434981820eb422c882f02660d241bc4787931e0ddc41547838272054a293c39306ca26ea284c42d103510e60de81888767276c093427b826609ec1c4c467070b0d340a4437b872627a41d9435b86520a3c224810906c508a6134818104510b261b4852682ff0e243c3402182fe1e7401080e714010a063dd81d50fa105fe0108209059208940bf82810f321e5c3d387a50f1e1ea41ee81b1004a0d661f5835882d305a4284435781ca266a17fc04300d90a361e381cc84cb00c40c4417f86b60ec40bf812280430d5c01082ff0f05))) (q (q (ReplayFast.packedGroup 6 0x2ac05382f700ee022413682090492096c44981c5098e13440fa886e802b00140a180d5002a237c0e881d7108623840188a1711ca23241ec887b0432009c0f3818904420f0c460841d01da05a43fc80a911520fb40d5817c82d306d40b4402791c206840de81b70ff2009c454401581aa05dc00a417d87ee07dc4a7852a82d30b0c1dd852908e607e408bc24904d9005601a81d107ce0634110894d0342285c21c80151196230c4738037022e21f200ac1d1129a0f9c21c8035031a08840d08a17002a21fc47588c50ffa045c466401583a225340db83e7006a063411081a1142e00542ef8871115e228c4528117823203b4107401587a206841f68027002a2552013c0270f45035600281d111a6231c1f3894d087206840db87f711ae229c01d88d505861e8c296848110f2046400c805280e70fac23b40278a5209640b4400987de0c0c059841b09be1222002c00502ee227400480050766050c0eb884703a200c450b88eb119a007443f81190432009c4ab88c4804f0cc41ed80ed0866104c2784009800a0ecc0a181d700121ff40e8802d108e233450b8a0b01ca23ac110887f004e2312004c177113a001600282c1056e050c0eb8177001221bc3f48837037a00b40728072802b09640d085df07da063a004c1770012001415d889a8013001415c82bf05760b041d982910286075c0e88009061e05f4198817d14161f7409487f50efe1df400a8219030a045c0c385ad01aa1144245843f069d061e4b983a50155061619f85f682fb282c4004009800a0b0415b83b30286075c0e8822502fa2004004884a82fb001416082b70286075c0e8817d0fea20fc004c1bd005a00220bec3b30442001415d82c1056e050c0eb88450062005401387f3037a01ce038807302d7041c09140278662009c1ed81d108da20ac14b401581ca1fea002c0150766050c00281908153010c0bd87e7033900160eb81d1000a05ac0c28a0b030e001c3ee83c3033602a441d416b8412089441b846b109500161ed8291051205ac0f38265041208840f880e501b604a417382d102fa01fc3fa88cb10ee22fc00e8039000907c60e881f0800b27d4076800482fb05f44418801023206d42f0417d88d61fa443a841d02f90b9e430846b10ad06460a181d702ee074441c819107f6227c17383db077e0a4a1fdc01d0fda039405543bf87d612f4217419185c6050c0bb81d1002a075c41c819110b20efc06180e50fda007401c88f109ea120c02881b511290efe0e8801503e1064606d81f0815306b4242401587b6050c0eb817703a206840548015003a177c1f683bf10721fb407289b7032221621dfc5df07da06841ed81d7037a12b40c8c905032102a605483ed077e0ecc0a181d702ee07442ef83fb036e229441d8031142e22bc0be821910e10fee0bb814303ae02a41fd83ed0bbe00e40d083db0ffe12444fa889a892313d42418053023221ba1fdc3eb113e0fb40e881b71076124442d40a9899e13140d083db0286075c0e885f5036e20ec42d83fb0062020c06d852b015213bc45645f582ee06841ed82e7141a0a4a173c2e71135133e0d084cf07b6050c0eb817703a206442fa852b0a5a13bc240829305c6177c01c805101861e640db80ab10711e66055883a8beb06841ed83fa8bbf177c3f781b70fd9177e0dd81bd111d133e1ed8904898b0684242814303ae05dc0e884ad037a20e442c84b5805603944db44ad83a21fb43ee87e3092300c405743b382ee225c1d981a1037a06dc3fb88d7114e12161f682c107b611de4828168876705dc44b8a1b006207440c2826511ae21e446e820903a20ecc235c02707b6121423584bd077e10be29683f487670adc16080090fed05f61ed801d036a05f41498413085e11dc1dd417d897a14b41dd41439166124445b83db02860adc0bb889103a212b425a88bd116a05f40c2802d10e61fc41d988bb043206d408c85de896b074418783e502fa06240188a1a895b22d40d08491116e0f6c0a182b702ee22440be830f141606dc45e88bb0fe222841f6829510e51216013848482fb05f40138872892305dc44881d107ce124421c87f0892322cc0bb889103a2253424881b7114112460bb8891006a07441f3818d041225340d08143056e00ec43980190232014c23e83dd1162088445a43dd81da276a0a1c1771122050c3f883dd034206dc45088b3095a22dc01a81d107ce063424882a3067a0a82248c209006a0f9c151832f044621cc4588019023203b44f689db092112b60bb88911176050c1e888b50fe20b0400e817d061e12b20bec22510e622f40be848487bb22ec0a187f102ee22440e8894d116e0b0400e83db10e60f7450d883d131e05f44f584ad917a21cc3f888b30252046410c85f482fb089445e833102f90f764a688b707b600c41328185117a0cc424288b502fb0884458846d1165050e0bb889103a222ec1e8802d028610e40de83e507ce22f445b8009143620f411084c480130394004417783aa05dc012887282ef212410481770ffe075425a87f103b220f41ee81d102fa12b425b82590a2228840d884cf056e1e641fc44cf917206ec45080e50056029c041885d007a133a45cc0e50056002600480a6915b0b8c149417d82fa06c445d479987d20fb43cc88a090930744138882e90570b8c05541f981da07e225ac1d5096a) (ReplayFast.packedGroup 6 0x24c14882ed05f61b1a06cc71d01b213e62fd84870c15036615c839d06d21e1c398872506e625f4030851902ca127c1fe883101b2261c09e831508c60a4417682fb0e5911d644486df11121b842f3836901e622241ce847506e6146424f83fd106204f418a833301260bb414882fb0dad11d644486dc882f11d420b84f884f704c422d827704f5140e2738238826704cc0f989fe841304c422d8277041113d61b2881a89df13bc30044f18b2616742a185b889df1d442a186888887110c11844e786c60fc44d042c9873a0b244b5830e893303dc24c44d384ee1bb2268c2770dd5133e24386ce857303dc15c44c98d0e262c3a744c58aae09dc10c44c1926e146424f85570dd912fe13b881a84a71d6c3bd82530c1912b61ce842d102a272a250c12d004e135c2fc448b81be26a21bdc7250e420eb42454313926e146441884fb073a0dec0bb831306ee262224cc42d07a50826104828486f70c7c04b837a83eb126425085d90bb6175c0fa837289430b24187813107fa1a2c346851906e51276419837289330d941b485d8868b04b426b83450941125e36084870dbd087607b842d043912563f380e90249124633184870cdd122e3a784dd0e45122634286730d0e121e07b89c0890b26ec3a7448192a2150c28c849f0aae19ea23ec0b70a9d11de365842d0e3111ce501893c88df04c40a0446d8a1a04f200fc4db003d0936418849f09a50826104824c850f0a1c37b871704ee0f7438a446b86320eda233c06b07dd115e13b83dc856700fc15944538a2e258422d827708ce10fc2a24441826212a213dc27b045510ce4b880ec8863145c28c84d9093e007e418801e885f09dc1e04287850e18ba20ec15b00c105160a281610fcd0a1e3748287083a1b6c22483990cd61c5c38a8061132a056c2d68451084627341f1853f0aa625c4405840f0e06152c38744219062266220ec6f708371c5c1d68714850f18bc37485ed0db6106c44486f712a2148427486c904820a1a20dc5ed0e2e1bdc3dd866a81430274050440986c21142109c35f133d007e098893d07461ae44c989b10426007a1e0c455072e0db42538373046a145c28c85210882110c4b0883109d211a44a0828307b2100c1e04405925e23fc0ec885287db06cc40c421b834e2032046c04906a20e4410d808c800f001c00680ac807700ec1f689d887ef0b6440940ab87ee02ac45243f787ee23340d1889c87ef069c0d58894820f041c483423187b208c2095c39909520a14068812b07ed0fee22b840508c50fde058881687df0494094810502c10f7614284e109ce25844b8818487a70e8c4b743cf87b6008c14943cb811602f21dfc3d7036624ca1c7c1ad071d0eee17486fe871f005c25c438581b627921a2c49d068a26fa1acc5470b090d562a38588869f0e644b1400b801601c2076c3990a2902060988397074e127c26d883108f212a4293824f08c2118c204808103820f6426583cf0829007e076801f092a27a2183c3a308a60e04418897b08c10a56070816484b306ec0924223808e0fc40cd420989b213820f0c1430475064e1c289768233116c13b8283129610c4273405380a60d3c3ed40a985da1f2a029c2e9060d00661ac87ab03c20d643d58119003202a43dc401987761e041ac87ab02321e4400c81a1036e1ecc3db87c100760fb410487bf0582014c23e82590325082601d83590f561e4400c832712b2156415b82090446014c1c787b482331f143db83bb0f021e4400c83590f560c9c1aa8119024a0efc0d081b70f661f0401d83ed07a60a543df8959056e287a1dfc3bb0f0204641ac87ab064e25343df83310bc606d43e043bb86b21eac0f083590f560d4c21c83b387ca11420f0c1e10f710ebe1eb81a707da0fe21acc7b70f2200941d787c30f820f5c0d88358875f08543c843238526140c191439f87de27dc260841a871f0f7423e4357860602ce4fb84bf090e02ca0a8c15101c205821a7c2ed0fad0c1e17587d884370ebc1a883070721085e10d8357110a085c44641c3881627c40e181c0867709e42974335803a20720b3c02902cd0a761b2829c86670e8c4a0431586d20cca187c36906690b9e1cc876e82770e9409d42d7881a0f1c21042bf825a12a215cc5fb01e618da029c11900a5059e1f0893902cd0ad647d81ad11d90aae1e283ca85530d74167429d81e625e214bc49713b9067614b819d0ae10a5e2b485710aea15ec2248451084615e409b8566851f0c543d04265874a0cea12dc4550fd5094e4e4855683eb07d428c40a381460bea110c19d0b0d086624f820f89c60a120fcc245050d047624c811c81eb0da407a41f788920a3a0fac831073d079e21d833e838b20bc44b419d88920ec4088828e819f0504067812b134d002620180088323254407889b2831b076c21c418985520aac16b41878106094c4f2418586e60d0c4bb417d871e0be208bc117072905de04b8395128a04f20b4c39d1301050e23782b4822f251429340d587021042055c8ab0362223a054c22513d501d6096836900e902261d2829c80ff0e8c4ce4027873a1e3a00ac2eb0a6500160028177002a225c0e88270800b05dc0a181d7002a20e444b81d11136001406180e501b61fb442c81170072101c44f807f060613240e2400582ee050c0eb80151072001444c8033112e1e5c3ca840703a2)) (q (ReplayFast.packedGroup 6 0x254428d849b0a3220c424f851712c21154199891307b21b0416f80f10482147c21380fb069a040407e834b027a046c097846504e6005c201899f0ade15ac40480b708321b620f0c88903de1a94122851d12a1075e21d840882db038436e40dd8fc203720aec0f1048203764a58283069a0d0c4c240cd819a075c4c1816d05ce037438d844908a2108c2f989510a3220c40ae41d7804e01d421d83010dc105b607086e0828b0d3c36640e180c203844be4133848a1ab2066c02700ea033450a898300ea1c6c1cc813309e605b2099c51910620cf42118145026603c42f940dd8ea2180439d834f0e49033619383b10dc21124088806104fa25f406680dd0f9207820b6c39912a20ed41b5860682bb0514078872910221cca0a2c49f0a6e0f4c3ad41338e521ae439940cd816e084c23e4081850e1c4a03ac2870ef1015e47a80cc804f01d4040802700ae04cc26e83ad0d9904ce13c8133089205144cb8344828b0524397413384f20dec256874e823b01a4167405780ae1a1c224869f046219da02bc4890892114421185130aa625c449b8675043e12b2013c11d004e01d40408057028a09e410c81490eb2116c13c8109089204ca0a2c081004e047402b807504fe0424336893708a6199a02bc11d00ea020402b8145029201d20a2c4c90e71015e040811d00ea015c264868c80af01d4040811d00ae0f74342411d80ea0204013811d04f20e740a484f50e310476332810912ba09cc18084230cde129c33640758102009c08e8075021212540a2407580ea015c3a8812d073a27f208ec027010201d41ce868f0d461a8449b8519106220442118301073a0d9402b881a80eb01d4338811d0ef61374399411d80ea19c42678731085a1cc4152834480eb1b84338810912ba09cc156871a804f01d4013811d066e0524304411d873a03cc238402780ea009c08e412b89ce08ea08ec5f304ea1bba03ac081004e01d4224899703e901d604085d5004e0204344848104f5009e0408027023a01d4095821d0ba611244cb829c825724dc29084e9068217540fc865880eb0204013811d025609e42f789bb00ea0914359412b82be176432d80f3048a21da08ec4ef023a04ac2a185f282571a8c2ee865d090e091433c89cf12be03ec139895c823b0e7435a86a10c16091409680f306d20472013c081025605740b6802703ae0f7c10ec3ad0f7617c20ebc12b010205740b68027126e1464418839d0625009e10f82890846009c1148476804f009c2ec866101e60254236828482db0204095815d02da0d04332416d810204ac10e815d818605740eb82c9057205b443b82410a8619e2095c08104a604ac49b8519093e0b541b383df075a12821efc08109210d9e13c849086830eb43dd85fe85ab094c040812b126e1464418839d05aa0c4e1898218866f0eb42f8431384e609e44ae866f061f24ec20442d5810207bc278412b859207bc09542c989de0864139895d0812108c14e85090bb9094e040825303ad0a2614485d9026e1822144c30f0a0e142c0608551131a144c34f4253843e19b4013c0270bdd087e13c866c843b020410e8685090a17f210ec2790d09075e35082a50d421dec4dd860a82cf1ab411f872081b309dc39b40d383b22102040c0d301b20e740eb816706ca087404084bf0dd9020649b85191062145c4b083250a26108c04083010da1020622a8080843b08744c185b0843b260c22b85a682cf075c069871909a20e7436e844902ce1baa0f9c37d05f9020613b808108d103d626d883101e9075e06986e10e3a11241ce871b06ca0dcc28c88310dde265c408416788a2108c19440d381b2034c224888903ae059c49b8519106207cc228842307fe03dc36641ff80c6279a0f9c449132e244a0b3c719111211244ca81f3083a16bc365839d01ee1e1c21683670a26154c2a884a309d6135409e8337043a087c04a8097047e059a0ebc88904fa25f408284490476011c20e81d703fe1ccc118c0f7132e0ffa0ffc889099d075e224899512fa02c4444832f0b9a1dec398878709320d041b385010ed611444e683e30a961dd416a877113ca0bea069c0d3092e1b72095c5cf090e16d2069c1d701b21b8409586dd126e148424786df0b4a07fc082819d0ada0f74139899f016202ec05c8013024a034c03283210da904ae08286dd0dbe24dc29084e90a3220c424f851712c21154289833308461094228843f08ca100c2d2856f0ad61b641898319083204ac118424f833a004a10cc365073a206a0ebc0d903ae1e0a000c9d70001075e0ad848a82db13e4306409381260bea06cc0d904a60eac1ce832504320d9449b85170a32136424f8831051217c429f8455066610942f4813104ee093c0b689b108f20fec11a856303ae0b94221428981b2094c10c84c1073a24dc28c83fd062a0a4424f855701e620c4199813d05da024c17d86e68433036412985ef09a20864375427b898a1cda10cc2190aad094e12985f306d21c6c1b98519093e155c37740f584f611cc0c0826c81b311d406c80f50be203cc1ce8719126e0a7428b851912c2127c1fe831505120f7c36f897d00c2059405b86cd048214c421484d7130e04f41a6810101fa04bc01185770e22105c23240f581ea17bc24385e481eb036422a839d01e60da416480f508ee0dcc28c849f07fa20c409e83150666) (ReplayFast.packedGroup 6 0x236485869c80ff007c0318027011a01fc07a86de811b03b403fc66d0d060e642ce86870d12025c33f807f0a3220c4068853e80ff1454207867d0d020a642a5401f80c6023400f80d901f601fc06e81ef07320cec1d6827905061b3411f86a881bb052438c407f80fe1c6c0f78399021204b419380dd094a0a0c367823f0d550376224827308fe08ec06e86aa81f70364031801f00fe040437080fb0221040606c81010dc1044608883ad0dbd04460b389210e3104062288423026e1b7a07dc36104650366031808d003e036403f866d0ce2112408481ef01f60f7433740fb864e09cc11d86570cc60376273823f0f8e07b413840d980c6199203fc0fb01ba0c0421180d9025a01fc09b82790c121cbc07f82410a8101fe152807e81bb03ec180842301ba03c433780b79226154c4b880b681e30e642ee867903221a8a06ec6750bb21a840788241043e037207dc66501f60d0430080ff05be1c9203fc7310c1601fc3bd40fb8f621d3c2fe807f0e41007e046843b0602007a05bc9510ba5007e046843b00c6009c05b8a1503ce0b9c14880fb02020a84117801f02221d4c3a2827906d6206a088c12d075a1d1c3a5836b06360dcc28b8519093e13ec418824d02820bbc35d82e504d20d2439d401f8d0e0454344867f08aa007c04c867b04d2197a080c0691356047204cc41301321f544ea837505e503ee34280ed8e3205243a840b780c603b433280f5016e17fa07ac3ad0dc103b6031808d0d0a03b421f80fc81db1d3c3a885fd08aa143a06cc0cd019f17c43dd80ff05be1cca066c3ad0be603fc25582df08fd02de3dd8752811b018c013808d083619aa046c69d0eee01d60a4877880c701d403180b7004e020404680cd019e036407686ed0732040408c86cd041a0822076c115003e1b4404b86e70602108c28984f30aa610cc37240d981b2134c07681450be103b6302872709ca0ea206cc09708ae0e642f486c30dce0644068c3a512f5033e06781150b62007c2d340cd8102034406c81151216285406686de81b3020421d83010dbe03d4368856b0ade10ba068c08112161692067c0cf0b7e266c2ca40cf8b4e266c07a40cd812e007c39a408d80c601d438c84d107461b742248421041d01d603180b70762009c040832700ea0334082808d06aa1b7c224827d12fa07dc11b836300920572046c08d0a8e15b2046c0d1012e04141cc83270762023436b844904fa25f411d83f1081a0c0421185130aa625c428a891a812f0e5404b8519052220c4503833e811b0e940ce813b020a0c9c09c83b10226033c1b1827d011a25f2067c3a502760c9c09c83b1019e044c1b182a701b21b5419c82af086a04ca06cc3a507620c84076852109d21b6450780d881a304141cc832707621694224827d12fa08ec1f8840d0602108c289855312e20ed43de836b0b55023611d808d07e21172066c0b702ca018436f80b702ca0184031802700ea020422a85e712a2033428b86c112c20b7c07d89bd06950336030856b0ade0f0413981d702a901d6040807504421c641ac85af020a0c9c09c83b10dba112413e897d046e0d8c11d80b1040a0fc420681330602108c2898553091a26ac3de870b009a0c74382407582ca018436e4063816e01d438d85b300c604c408b80cd0e1a0c04211871d0f3e0dac2798706819b1d4c3a5833d08461e7c1b584f30e8d018e03186ee812f025c1ca81170a320dd427d893480eb009c03a4063804e02dc03a811100c6034408d831f012e04141cc83950a32148424f84fb1062123c293837506ee0bc4148833f084611843a9827d0199046e068810500c60e6419383b10b9e16ec097844904fa146411d824d0b4607ac27340d180c60594030811f0b75018e0b681e101620614082832702720ec408d844904fa07dc11e8363132a08ec0248203040a0fc4099877301a202e4273801300c60fba068c32707e204cc1b182a701621db418c845101a2036421b86bf06fe0e041e681c70821046e193858d0ea6162c3a5813b074a033c089874d06c60c6408d41e192fa1b820c2c105064e04e41d885c90b76157c2b0844904fa265411d820507e204ca0b6c16500c21b82088c075064e0ec42c8858f0ea21124088806104fa25f41b18165009226540aec23b0406139c233812503fe050a099c32702760e9422e8a00825f15842af83b5076e0dac18885c70536172a08fc09707420e540bb8519093e13ec418852706ea0ddc49a8291067e108c21d84610e6603c4306411b854e03661cc83b70a2e036428c4113888e111422e811281b3047c182832705a60c1c1c840cf91e6117c22e84451101033647a80ce816f033401380b701b1040613b839908b6284c29b40d981b2260c2f785f101eb17a400fc455073209dc2188a13030a007c2ad40d9930603842f340b7804e033405b80d912a2146441880f502020c04211851309a6259412086cc820304041a786d082031c7c2bf857d085e1c8a07ac08108760c0406c899b0da1036607a80d90eb21cbc22d827702b9036626880d90846144c2aa84e90506090436540d98602036439b872108b6057207ac08108760c04040874f01b20eac1d184550e6e04c407a81330506252c27084e3068e0de424f8831142a11bc19982e50e9103d621d80fd087e25dc07a855a81fb10ec22840b7819a05b407081e10dbe)))) (q (q (ReplayFast.packedGroup 6 0x256046807d07620d6c05a8095048a04440988399074e116408b8287064a0d9449b81070f3e145c28c8013084610ac26c849f106201dc09e844108c60fec128407d81c2056c03e823d027e0dac00f8131022e1cfc19e84230f3e1d0a09fc01f0e7901f6107844902ee04c403e8117064204fa107c01f01c20884224836b04fe17120adc07d02b5079e21d81e7142a0a8407940b5803e03842d4407d803e02d437e801f01c20234082807c816b007c05a86fa82ef007c378416989e61cfa09fc399076e146c27b85191062023408283b1003e0494026813f128e0a9c22884230d721d7c3b1836b058a0a44132413f87320edc28c849f026204fc00f8283050e03dc13f872a82b704c400f811f050e03dc362411f873204fc414828680fb01f43a140e19306023600f86d301c20594030808c81470ddc05140f184ea08ea070c0f501c20236078801f023e023407e411f869e1b8a046c155003e03c404686e3003e056c3a189510a3220c428b80050732007c22c853d08c6285437983a705d60b943e6811e82b7007c123408d803e03c4371801f011a1bea0aac88901e9047e1d182408137031404d40d781ae047a09ec005045503ce002822e819f001413840cd800a09aa05bc005044d00ee0d6803a8163111c05b40a3874612a204cc279052500160028213000a1bea049c741003e18f2002c1f90126001410c4093800a1bf202bc6b7003e187a002c0050162015c0498005014618e422a890b0c860d9404c40a388aa0e5c096854d04e61b4c084895c800b001410e80a2812700140668093003e02c43084057800a015c10e80b184f20f72051c0050cd1015e22a80570ba20db431c809984f60166211830080af0014049815f0bd609a435b89510a32093424f83fd072e015c143825b033a097c12e8173138a1bcc0b48089074a13cc348828f0d29015e29c80cf0d25001600282190dfa0016002820f019a08cc002c00508aa0e5c04982690d6e079c14882530132189a002c059000a024c1438627040a24dc290848f08aa0d9413d842300ae09cc12a8235045a10fc1124057820a09a435b82970162015a049c0cd0dc5001602c80cd02ca024c14382690d6e0e5c49b8519106225040028257061e0552049c6030eae18fc2de80f312a205dc28c8755093e0ff40494059814604140ad89a912d215cc02c40a38c4e0334051828704d21adc49b8519049a1bcc49b851907fa127c2f580cf81e6024e067813d0522024a051c3970c061d5c13680f312a2146424f83fd106204f4067894105da0a440518754819b0a2410c80cc8513115c066c0b50da501f6098807d142a16dc08b873e80fb04c41cb83a7050e0a0c19289370f3e0a2428b85190a36109421583310482127c41884f7024a05044a083fb009a16dc2c0873d00fa0b9419080cd058902d6224890b050e0d9413f408d816a023212dc39712a2001412d40b586ca02d2149c28509c20cec060896106e20dbc1c4428d8ed2007c32a428b822218ca05ac0f30511016605a819d00b105a609689e30a32127c0b48a15050d0a264e8837285070d943ae427f88a2108c3cf427b872e127213ac32709cd094e50a86f2848f189c09889510a32127c0b486f6848b04240328124848311640988378847b007c2d442378d36007c30b4225844a1142119c01f0c4908c610c86fc84531a5c00f86128443170400f85988143028417d420f9112083a10fc01f0c55087600f860e8433007c31a4213803e18ca107c01f0c45083600f8618828f007c31440ff81fe0db40a341d783ae24a441082c11245082e00f876484130f0c1e28789033505260af88d8808700b40218149089a01c20e6c1d1039908162d4801f0b2d0106020854881c7038c46c40a783a2029a0bec38302f9080e3fb8841019623520ffc381071907f61c189ae82b304140ac415782ca055a0fcc6f903ef007c31841a382c207120c4c189034e24740d188fe83eb240c0ea891883c3011c1c241d783ae2494161881e83af0aec15e88228397072c47b820d1109072e1058215110d069e0d3818882db05b449541c7838e23fc40381b511f1071e0e381af0362208a0e3c3ed1239069e0d581a711f10666435883503b2218a0cbc19703320034146419190c607544334189921e23bc0d88908830b24ac47e81d910a105b648a81d511f9059e090836282bb07440e54149805a0bfa0a2c40300c5050e3e987cb06621e4a014c3e100520a4c41683ae82770b0c0394055837600fc1c284fd00a904de0ef89c6826b0394015878a8137005c03c896d08f6026a099c047079504be512896c823f00ac3d3411d8c4e189413b86348237001446c40d391b2034c44b40758aba01d208cc01f0de9044e00f86f68223007c37d4101889608144ca40fd803e1b1207dc01f0df103d600f86d281e3007c2f5409583fa04d202bc09500ad03b63de814281bb0674170409d813a0b7206cc01b077d034617683ce819f0e7418a40cd8516062205bc3c91411002601e800880e706b4039407f809a091a03ac3a3057d018e181839e804f25c4235401f80c6009c00f816100fe01d406880b7019a1f9c06740cd82c21f9c06640b780c619bc0318027003e01fc03a80d102c21f9c1808423016e03c2068c66d0e32052438d407580ea0236485828680eb0234224807501fa1dda03ac90b00e9) (q (ReplayFast.packedGroup 6 0x7c2cd4051800a04fc48b84cd098e12c406c892e803b0014480801d0169011e062803d80020812011c21511150076002817310d6215403c80011256031c181801d104a24bc0118927005e247c0d88007122206ec005c00b0b410076002886b1256215449783d707d606cc161812e802f00f40594007807a0d5a000c0050002028c4128007124e24ac15e82d1002e036c1dd8854802f001400e81ef008e24c40cd800701460b44412892712560af443582b1002d012e09b8916808f00140518825000e249c49582bd003a011c435804b05a224c4186801786061c02003c0050146209400e81ef0002030c00b892f023e03bc06d890110d624ac00d81b307ae00e41618051090614441fc83e9000e066a00bc005125e001400e81ef002e21ac08f818103a602d200bc0050146209449582c310aa005c0f780c30072047c0c0890103660f5c028893109060fac511401d800a244400e80a110490076002801d035a24ba00ec00503de0074033892f058624aa00ec005003a006c00b8927120203bc42a4067800a030c25c892e8003001404d80a3104a019c480892b018624c449783eb058606cc1eb809907f20454000409b800a019c48080a3104a006c08f892b05c6030c0608855016a07bc49782c303660f5c01d81431222007c0e9809b10d5030600280a3104a019c480892b03de036c498830b10d624bc18181b30d62009c30e40a3800a028607488d880cf047c00280a105c6030c033882503de06044938099125e04540ea833480cf028405180670131028e00280e30215026600281488127001446b408d800a1fda040c005023501d621d8423011a01d4040828d046e191c04c8650810303dc04086150ca609e422a80c0810302041b280f0810309ec22a863480eb007c2d480810df6024c34c80750ecd024e49b83650a3209ec24f80a2811b0234319808d0876108c04980f78c8a192432184550a75024e046843b0846024c31a8455094e09ec13b83650c82222431d40938c9a194c0be8555012613a444484d10509034e00280d281eb00140c640ed800a0712068c0051435004e00981a901a2086c40240d183660ad2067c8cd01ee1fd2029c02b0106014a066c0e503e102261ce83930736194203ec0f3000a07a2030c3d102750016067811700c2043c002807f047e090c2f54061819e04f40ad8061000a047c0b1883f11a2233446788b31196100c1e882eb00f6130a030c005019a0184046862280c3018414a897c802706a40d880d0800b004c04680048027033c0f280f5000b189c0f1860f0c460334224800501c204140c9801312fa011c12c807c802709f4224810507620c9c044801301d907ae37c80270c4d003e006800f0f52081a0e5c1ad111d06d60fa893081ab0dfc06a41ab82c2034a0c6c16501a5062e3f681b51139050e0f586ae81a306ac0da8802815302e40e5821080a700fc127401986a20b3c00c83e70392006419381cf07160df402b82fc803300641a882ca8033014c1f281c90316014c1f28005056e1f2c3e78057031a0f6c3c2801905da034420384bd0a6a1052029c05303da0d4402b82cd01ca2862029c18b03da001419381430e1202a4029878c815302a43c24143831600140a1418b86a20b3401681bd03160d4c1d941ed87160df417c41e9842e02e20efc91f035624420c8c19110d507564978825036a247a0bac0c3143104460ba8110822703840894195803a077a0b8c17103d1010e0ca804281bb00643e781d50f59002e49f800b01b907ae013861a83d3020c023824e82570424224812a83cb1f9c08f816080470aec01183d505d20c8a0f1c01f0c6a02640fb40c181820a120c9c95b0471030627084e3018225844188953032502c61f18967065602c20bec39b0a7d043e00280b88143047c0f781810142043c0be84fe821f07bc085c18105f502860f7818102de043c08580a083bf0f54160803a83a3074410441dd83a21af20cbc1d1032d001e0e8800683b7074425a41d383a20b5a0c3c1d1030d02be0e880ae8393074421c41a583a215620cec1d1138906060e8894c82ef07441dc416983a20a7a02bc1e300ad056e0f28056814b029402b415583b6015a09fc1df00ad04f60ee8056813f027c02b41398302015a098c1d10391047e0f68056822f07ac02b40ad83a202b2067c1d1019d044e086845082231124083823a80270674009410d833a1112083c19d021903f60ce852281f706741e640f783662252050c19d014103c63278943045103be0f1894c81c315cc00f8564817706740b98524817303f431040b583d2074c02b40b1858e0d8a04bc20b0c9501fe10686a6806f01fc0d284bb006d02561e484471371023601380fa81131124078400b801e002a03ec0b10335009e00f8573003e1bf405a8095003e009c046807d02261bec09c801f033a022404b86f2811b009c04a808d003e01f437b80f5064e04141d8844904fa08ec076827480fb0cbc03e4013820a0ec44be844904fa03bc05d80b90476004c5088274812b0554013407d803e1bdc36284870df5009e00f86e3004e025405a807d0262045c00f8168804f04c405a8117011a01f404a8105003e11243d284510846009c2798762804f04c408b8399003e13cc4088761004e154a04ac08d003e160c07a80950262007c08f828701ee0d94395844904fd) (ReplayFast.packedGroup 6 0x7e2012c9ab00a1000e019817500ca00f40238003004a076c03580c5061602cc033c321012d019609a800280c30c840fc405f80820d8c018802c80bb0f8c0174031818600c2029c0c300d9013606180bc8097030c0b040478186059201ec0c303e100e603482048067039c102400180020812006c04d001900960de802480630adc038402f856e0a8a016c2c701dd008e02e80ee803b01940774009829605340a780fc8003047c019802d0002001407480d08003047c0f780c3003a13b4001800101d2037c0ee83c5039a01dc03c801700760024011401d823e00cc00e402d823e00cc0f78181003b017c001401b81de24fc008c1190c59000e002801d003607c4001801100c5000e00e801b03e206841028001033a0044071802f03b200b4001402f80ce032c0294011834206dc008402d840a00440508047058600b407789b5026500b606480cb005d00760038a19003707bc03f81ef030202ea008c0cd040a0014000801103e2001c0df82a112920adc167835f024a007401c8187005a00c4064801a807308140b280b6803b010c0258099003a0f440394031840a032401e8061006100b601c807b00860514016403381ce039408f8081000a021c01980070159016e00b809b0576024a028c2cf01dd004e10f86f28023045c03f400d909e06cc0e54007800e00440198085002600340c04013800e00440428033014e004407281ef017601fa008c1fd000d00360f780a6800f00340f7801107ce069400380750226114416d835d05fa0e944ac81c9059d00460068007015e018c0f7807d033a0f8c17e80f501c20e940828075089e025405882ab087a016c0df815d0202067a006c007030207c4031819d05fa01fc1be83a5002200340e8805f0025004603f89a302ee004a006c07f030202d4071806303e2030c17182a3056e003405c8179000201bc1e883eb07ea14b428289f301b2037c0e98012801b01fc0318173015e02d40f88011001a04c4028805f032e004a02fc0e901a5014622481fb020e140a006c3c700fe00340cd80c0802305cc0ae810d002a07ec100819707e603ea003c2f7000e004404e80510302039c0b480ec80a307bc008c011034a0f9c0e48075034a114415481e712b1004600380330f160144053807d0022020c07580f3002a10ec131826e80a3001c03e841f07c601d421e4007806601441a8832d064e006406d800702e6021c03e81f1049e26b402f82ce800f001c0284019864e00644ac400781ce001a028c2f505ee0e440288021034a00cc051878b015101a603480ee800b001416880ee80d701ac07740f785b226d407740f382b2055a078c2330dc503be0a386f0819b07bc03f405181ce0142059c0b3018a0c0c0664005800a075a075c0050345038e002818481c300140d540dd800a062206dc00501b903660028198819b00140da40c5800a05b2060c005034d02ee00281c6816f001410140b5800a1012059c005032102be002817e8153001414040a3800a1eba050c00510a5026e00288d281330014496407b800a209a03cc00511b501be002890280cf00144264063800a02d2029c005100d0146002879c809700144864047800a2142021c005104100f60028864807700144534039800a203a018c00510d100be0028834805b00143f24023800a217a00ec0051251006e002886c802f001446a4015816e0014054400b800a225a003c0050f35000e002882710421f7c20180148003001449880010036002c00181b703e1000e0028911000a007400b88251256008c49782c3005a21ac0318007077a000c01d402d800a24ac00b8825125e0b0c00e802d071e2152016c0050016006c00e8017104a24bc0ca8927006a02ba00ec005002e2094005892b0036032c064885510d600c405740178016006c000803c801700144958023003600043e787d10086215400580170196209446c8155003a06f401689170f4e102c03d81210382088c26389110306063a00bc0050036005c4128023000206f42cf4017800a005c4888005003605540178916802f008c00d8001036e167a005c0050086215449580230036000443580790606031c00b89110016209401c89e102aa245a005c16f005a06e4005404380ae006a01ec1bd03e100be00280230036015c0e1807b10a9008e002801b034200bc0128855004621ac01e80c7125500be002801b0342008c435802f104a011c42a402f800200ba011c00500460752017c1f100ad00960668056804700140d0801b00021f3c3e88023000a077c4974023881a010c133401d800a0fac497401b800a240448f801b036224ba00dc005009624044458025003a006c412891f004600fc4958001125e0f5c1f589df017212cc25b80f3092614441fc82b70576249c01783e3054601bc05d832f022a03ac07c404b800a2404445802501c2007400d8825123e008c4958001016a00ac02980eb125e0f5c1f589df017212cc25b80f3092614441fc82b705762694493811507c60a8c19780f880470014011890080370014480801b125624bc1eb83eb03660b0c1fc852b095e277c011891e803b00144958005009621ac00e813f122e133426584df070e24ba025c00500a2209400e886b019a06840dd892b1222018c200840b00950146002801d10d62404000805114320014435800112560c2c06483030b86))) (q (q (ReplayFast.packedGroup 4 0x27bc0228007024e015400240078006045c03f805713de02aa002c0330035000e000803d000e000c00281bd0376000417180470076026c005805b0052024a001c001000e00f4002806b05f6001c001805a801f0924007401f8492007a01ac249011d00be4be80f0804b0984078402383d6012a004c00905f5008604680cf035e062a006c00d0119007621d805c8033022c01f804c8013002408b824a8013055400481cf07ce25d421d80d5022500260008009008e055409c800900ae008405b803507ce00640b78053008207fc4bf810c8013015c0b78035003a0094034802300720f9c09c8021003200bc082805f0246043400482db03fe0e42017c02500d200e4025801d05ba01b2012c129024a04140258000803b0f9c01a83a5005e00940aa838105ee0e9400083e7006a00bc1c1837f004200640b7802d12fe01bc086809106c6040c00e406f92fe04341848363020a02fa036c969006a05bc0b5824e80d30f9c01a8a15005d007e00f811c80cf007c3114065803e1932022c04b002d00ae18b8066804f011c00b401d803a008c127401f803e07ac01580270bd61b4c4fd87e68057007c01385eb003e2644369402783f2007c013866901fe04b408a815f12a2146424f83990282000406380168037006c01580670062011418640338632) (ReplayFast.packedGroup 3 0x139c01b400b80060014004806300a2005403e8025089e00d40f98166800f0004003830b03f20c6400840078002001c03080f6800f000c002800900c6022c000802b003201340248050800b000c02b8001022e01fc0038047000a035c00681e107ee1032002c0030002001c023811700ae00140bd802100fd00160018001000e011c00b811700fe015c002800c800f001c001811700fe015c0058a050175002e001811700fe015c06e40078006045c02b809f014a042422483010846001c1d887e7001605440958111065a05c2005c3b100fe0a2c000802f0046007c19480dd072e022413a8064800f042400181170002)) (q (ReplayFast.packedGroup 2 0x20c402c853e8007001c0018117000201fc02280270016013c02189a300620acc00180050012018c08b81fd05f6000400c89a30062056400a807d004a0074007400b8002001c0228003004e04141d88005022e01fc004806303fa03dc00680510032054c0058158801b000c002811700120bec1ae8351005a) (ReplayFast.packedGroup 0 0x1f900ce000c145800104620e5c00983950a32)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14807 : (runProg 6 (evenMask 217) (s14807,get4 s14807 0) p14807).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 15] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h27 h30 h64 h74 h78 h87 h88 h92 h96 h108 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u119 := (R u128 (R u120 (R u88 Z2875 88) 120) 128)
  have u118 := (R u128 (R u120 (R u88 Z2881 88) 120) 128)
  have u116 := (R u128 (R u120 (R u88 Z2884 88) 120) 128)
  have u104 := (R u128 (R u120 (R u88 Z2886 88) 120) 128)
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u126 := (R u128 (R u124 (R u120 Z3301 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have good : Claims4 f s14807 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6777 u16 16),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1287,Z2681,(R (R Z5001 u27 27) u127 127)⟩,⟨⟨(R u1 Z213 1),(R (R (R Z7184 u16 16) u74 74) u118 118),(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R (R Z1623 u87 87) u96 96) u127 127),Z3357,(R Z5251 u27 27)⟩,⟨⟨(R u43 Z521 43),(R (R Z7457 u30 30) u118 118),(R u43 Z521 43),(R u43 Z521 43)⟩,(R (R Z1995 u104 104) u118 118),Z3682,(R (R Z5552 u23 23) u87 87)⟩,⟨Z920,(R u109 Z2316 109),(R (R Z4473 u27 27) u96 96),Z5978⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z6850 u30 30) u104 104),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1338,(R u113 Z2928 113),(R (R (R Z5102 u23 23) u78 78) u87 87)⟩,⟨⟨Z286,(R Z7307 u16 16),Z286,Z286⟩,Z1780,Z3454,(R (R Z5306 u112 112) u127 127)⟩,⟨⟨Z596,(R (R Z7739 u30 30) u92 92),Z596,Z596⟩,Z2067,Z3764,(R (R Z5593 u27 27) u112 112)⟩,⟨Z989,(R u45 Z2338 45),Z4792,(R (R Z6270 u16 16) u104 104)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z6923 u16 16) u30 30),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1425,(R u43 Z3011 43),(R Z5142 u78 78)⟩,⟨⟨(R Z351 u87 87),(R Z7346 u16 16),(R Z351 u87 87),(R Z351 u87 87)⟩,Z1853,Z3506,(R (R (R Z5509 u23 23) u27 27) u87 87)⟩,⟨(R (R Z695 u16 16) u30 30),(R u43 Z2212 43),Z3847,(R (R (R Z5667 u27 27) u96 96) u112 112)⟩,⟨(R Z1065 u23 23),(R u49 Z2505 49),(R Z4859 u96 96),(R Z6430 u116 116)⟩⟩,⟨⟨⟨Z178,(R Z7066 u16 16),Z178,Z178⟩,Z1503,(R (R Z3181 u30 30) u64 64),(R Z5217 u112 112)⟩,⟨⟨(R u88 Z387 88),(R (R Z7378 u16 16) u116 116),(R u88 Z387 88),(R u88 Z387 88)⟩,(R u109 Z1931 109),Z3614,(R (R (R (R Z5531 u23 23) u27 27) u87 87) u127 127)⟩,⟨(R (R (R Z827 u78 78) u96 96) u112 112),(R u107 Z2240 107),(R Z4048 u127 127),(R Z5761 u96 96)⟩,⟨(R u88 Z1132 88),(R u49 Z2532 49),Z4943,(R Z6725 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6787 u104 104),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1307,(R u49 Z2693 49),(R (R Z5049 u112 112) u126 126)⟩,⟨⟨(R u65 Z227 65),(R (R (R Z7248 u30 30) u74 74) u92 92),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u49 (R u1 Z1688 1) 49),Z3390,(R (R Z5257 u27 27) u127 127)⟩,⟨⟨(R u107 Z548 107),(R (R Z7522 u30 30) u92 92),(R u107 Z548 107),(R u107 Z548 107)⟩,(R (R Z2043 u104 104) u119 119),Z3708,(R (R Z5560 u23 23) u87 87)⟩,⟨Z932,(R u109 Z2321 109),(R (R Z4506 u27 27) u126 126),Z6070⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6857 u104 104),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1355 u92 92),Z2956,(R (R (R Z5106 u23 23) u78 78) u87 87)⟩,⟨⟨Z296,(R Z7313 u16 16),Z296,Z296⟩,(R u43 Z1789 43),Z3465,(R (R (R Z5338 u23 23) u87 87) u126 126)⟩,⟨⟨(R (R (R Z617 u74 74) u92 92) u108 108),(R (R (R Z7782 u30 30) u104 104) u116 116),(R (R (R Z617 u74 74) u92 92) u108 108),(R (R (R Z617 u74 74) u92 92) u108 108)⟩,(R u109 (R u107 Z2139 107) 109),Z3793,(R Z5607 u127 127)⟩,⟨Z997,(R u45 (R u43 Z2393 43) 45),(R (R (R Z4816 u23 23) u87 87) u96 96),(R (R Z6284 u16 16) u119 119)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z6928 u16 16) u118 118),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1466,(R u124 (R u107 Z3035 107) 124),(R (R (R Z5156 u78 78) u96 96) u127 127)⟩,⟨⟨Z360,(R (R Z7355 u16 16) u92 92),Z360,Z360⟩,(R (R (R Z1884 u104 104) u108 108) u116 116),Z3524,(R (R Z5515 u23 23) u87 87)⟩,⟨(R Z747 u16 16),(R u43 Z2218 43),Z3866,(R (R Z5682 u27 27) u112 112)⟩,⟨(R Z1089 u87 87),(R u113 Z2512 113),(R Z4882 u127 127),(R Z6572 u30 30)⟩⟩,⟨⟨⟨Z185,(R (R Z7140 u30 30) u116 116),Z185,Z185⟩,Z1550,(R Z3235 u64 64),(R (R (R Z5225 u23 23) u87 87) u96 96)⟩,⟨⟨(R u88 Z396 88),(R (R (R Z7388 u16 16) u116 116) u118 118),(R u88 Z396 88),(R u88 Z396 88)⟩,Z1956,Z3619,(R (R Z5536 u23 23) u87 87)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u43 Z2246 43),(R (R Z4200 u23 23) u87 87),(R (R (R Z5788 u96 96) u126 126) u127 127)⟩,⟨(R Z1146 u118 118),Z2575,(R (R Z4968 u23 23) u87 87),(R (R Z6748 u16 16) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6800 u104 104),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1315,(R (R Z2731 u118 118) u119 119),(R Z5062 u78 78)⟩,⟨⟨Z244,(R Z7294 u16 16),Z244,Z244⟩,Z1731,Z3412,(R Z5268 u96 96)⟩,⟨⟨(R u107 Z557 107),(R (R Z7535 u30 30) u118 118),(R u107 Z557 107),(R u107 Z557 107)⟩,Z2051,Z3733,(R (R (R Z5570 u23 23) u87 87) u126 126)⟩,⟨(R Z959 u23 23),(R u109 Z2328 109),(R (R Z4708 u112 112) u127 127),(R Z6182 u74 74)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z6871 u104 104) u119 119),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1397,(R Z2970 u60 60),(R (R (R (R Z5110 u23 23) u78 78) u87 87) u112 112)⟩,⟨⟨Z300,(R Z7321 u16 16),Z300,Z300⟩,(R u107 Z1827 107),Z3491,(R Z5398 u112 112)⟩,⟨⟨(R u45 Z628 45),(R (R (R Z7791 u30 30) u118 118) u119 119),(R u45 Z628 45),(R u45 Z628 45)⟩,Z2175,Z3810,(R (R Z5646 u112 112) u127 127)⟩,⟨Z1004,(R u109 (R u107 Z2421 107) 109),(R (R (R Z4824 u23 23) u87 87) u126 126),Z6320⟩⟩,⟨⟨⟨Z164,(R (R Z7003 u30 30) u104 104),Z164,Z164⟩,(R Z1491 u30 30),(R u124 (R (R (R Z3102 u92 92) u108 108) u116 116) 124),(R (R (R Z5185 u78 78) u112 112) u126 126)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R (R Z7359 u16 16) u92 92) u119 119),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,(R (R (R Z1889 u104 104) u108 108) u116 116),Z3557,(R (R (R Z5521 u23 23) u27 27) u87 87)⟩,⟨Z758,(R u107 Z2232 107),Z3876,(R (R (R Z5701 u27 27) u112 112) u127 127)⟩,⟨Z1095,(R u49 Z2523 49),(R (R Z4911 u78 78) u96 96),(R (R Z6588 u30 30) u118 118)⟩⟩,⟨⟨⟨Z190,(R (R Z7174 u16 16) u74 74),Z190,Z190⟩,(R (R (R Z1571 u78 78) u96 96) u126 126),Z3322,(R (R (R Z5234 u23 23) u87 87) u127 127)⟩,⟨⟨Z471,(R Z7405 u104 104),Z471,Z471⟩,Z1965,Z3637,(R (R (R Z5542 u23 23) u87 87) u96 96)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u45 Z2301 45),(R (R (R Z4376 u23 23) u27 27) u87 87),(R (R Z5831 u112 112) u127 127)⟩,⟨(R (R u88 (R Z1248 u87 87) 88) u96 96),(R u113 Z2617 113),(R (R (R Z4977 u23 23) u87 87) u126 126),(R Z6766 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z6839 u30 30) u92 92),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1323,Z2804,(R (R (R Z5074 u23 23) u78 78) u87 87)⟩,⟨⟨Z267,(R Z7300 u16 16),Z267,Z267⟩,Z1768,Z3433,(R (R Z5272 u96 96) u112 112)⟩,⟨⟨Z579,(R (R Z7602 u30 30) u119 119),Z579,Z579⟩,Z2058,Z3759,(R (R (R (R Z5579 u23 23) u87 87) u112 112) u126 126)⟩,⟨(R Z984 u87 87),(R u45 Z2333 45),(R Z4759 u78 78),(R (R Z6256 u16 16) u92 92)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6917 u16 16),(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1410 u92 92),(R u124 Z2987 124),(R (R (R Z5128 u27 27) u78 78) u96 96)⟩,⟨⟨Z341,(R (R Z7326 u16 16) u104 104),Z341,Z341⟩,Z1840,Z3498,Z5435⟩,⟨(R u109 Z660 109),(R Z2202 u108 108),Z3823,(R (R Z5661 u27 27) u126 126)⟩,⟨Z1018,(R (R Z2460 u16 16) u64 64),(R (R Z4844 u27 27) u112 112),(R Z6414 u30 30)⟩⟩,⟨⟨⟨Z172,(R Z7053 u16 16),Z172,Z172⟩,Z1497,(R u45 Z3115 45),(R Z5196 u27 27)⟩,⟨⟨Z381,(R (R (R Z7366 u16 16) u30 30) u118 118),Z381,Z381⟩,(R u109 Z1918 109),Z3589,(R (R (R Z5525 u23 23) u27 27) u87 87)⟩,⟨Z776,(R u107 Z2236 107),Z3881,(R (R Z5745 u112 112) u126 126)⟩,⟨Z1114,(R u49 Z2527 49),(R Z4932 u112 112),(R Z6638 u118 118)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z7179 u16 16) u30 30) u74 74),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1582,Z3327,(R Z5246 u127 127)⟩,⟨⟨Z483,(R (R Z7444 u30 30) u92 92),Z483,Z483⟩,(R (R Z1990 u104 104) u118 118),Z3665,(R (R (R (R Z5546 u23 23) u87 87) u96 96) u112 112)⟩,⟨Z894,(R u45 Z2312 45),(R (R (R Z4416 u23 23) u87 87) u126 126),(R (R Z5856 u112 112) u127 127)⟩,⟨Z1279,(R Z2651 u56 56),(R Z4989 u126 126),(R Z6772 u16 16)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z6779,(R u1 Z4 1),(R u1 Z4 1)⟩,Z1292,(R u49 Z2682 49),(R Z5002 u96 96)⟩,⟨⟨(R u65 Z221 65),(R (R Z7186 u16 16) u74 74),(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R (R Z1648 u16 16) u30 30) u64 64),Z3359,(R Z5252 u27 27)⟩,⟨⟨(R u107 Z542 107),(R (R Z7458 u30 30) u119 119),(R u107 Z542 107),(R u107 Z542 107)⟩,Z2006,Z3690,(R (R Z5553 u23 23) u87 87)⟩,⟨Z929,(R u109 Z2317 109),(R (R Z4474 u27 27) u96 96),(R Z6040 u16 16)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z6851 u30 30) u116 116),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1342,Z2946,(R (R (R (R Z5103 u23 23) u27 27) u78 78) u87 87)⟩,⟨⟨Z289,(R Z7309 u16 16),Z289,Z289⟩,Z1781,Z3456,(R (R Z5312 u126 126) u127 127)⟩,⟨⟨(R (R (R Z614 u74 74) u92 92) u108 108),(R (R Z7776 u30 30) u104 104),(R (R (R Z614 u74 74) u92 92) u108 108),(R (R (R Z614 u74 74) u92 92) u108 108)⟩,(R Z2072 u56 56),Z3765,(R (R Z5596 u27 27) u126 126)⟩,⟨Z991,(R u45 Z2339 45),(R Z4812 u127 127),(R (R Z6272 u16 16) u104 104)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6925 u16 16),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1427,(R u43 Z3016 43),(R (R Z5151 u78 78) u96 96)⟩,⟨⟨Z353,(R (R Z7347 u16 16) u104 104),Z353,Z353⟩,Z1856,Z3517,(R (R Z5510 u23 23) u87 87)⟩,⟨(R (R Z697 u16 16) u30 30),(R u43 Z2213 43),Z3848,(R (R (R Z5670 u27 27) u96 96) u126 126)⟩,⟨Z1067,(R u113 Z2506 113),(R Z4861 u96 96),(R Z6438 u119 119)⟩⟩,⟨⟨⟨Z181,(R Z7073 u30 30),Z181,Z181⟩,Z1505,(R (R Z3182 u30 30) u64 64),(R (R Z5222 u23 23) u87 87)⟩,⟨⟨Z390,(R (R Z7379 u16 16) u118 118),Z390,Z390⟩,Z1943,Z3615,(R (R (R Z5532 u23 23) u87 87) u96 96)⟩,⟨(R (R Z828 u96 96) u112 112),(R (R u107 Z2241 107) u108 108),(R (R Z4067 u23 23) u87 87),(R (R Z5766 u96 96) u126 126)⟩,⟨(R u88 Z1133 88),(R u113 Z2556 113),Z4946,(R Z6732 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6788 u116 116),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1309,(R u49 Z2694 49),(R (R Z5050 u112 112) u127 127)⟩,⟨⟨(R u65 Z232 65),(R (R (R Z7261 u30 30) u74 74) u118 118),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u49 (R u1 Z1697 1) 49),Z3392,(R Z5263 u112 112)⟩,⟨⟨(R u107 Z551 107),(R (R Z7526 u92 92) u116 116),(R u107 Z551 107),(R u107 Z551 107)⟩,(R (R Z2046 u104 104) u119 119),Z3710,(R (R (R Z5561 u23 23) u87 87) u112 112)⟩,⟨Z933,(R u109 Z2322 109),(R (R Z4510 u27 27) u127 127),Z6072⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6863 u104 104),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1356 u74 74) u92 92),Z2963,(R (R (R Z5107 u23 23) u78 78) u87 87)⟩,⟨⟨(R Z297 u78 78),(R (R Z7315 u16 16) u116 116),(R Z297 u78 78),(R Z297 u78 78)⟩,(R u43 Z1792 43),Z3467,(R (R (R Z5339 u23 23) u87 87) u127 127)⟩,⟨⟨Z618,(R (R (R Z7783 u30 30) u104 104) u118 118),Z618,Z618⟩,(R u109 (R u107 Z2140 107) 109),Z3794,(R (R Z5615 u96 96) u126 126)⟩,⟨Z998,(R u45 (R u43 Z2394 43) 45),(R (R Z4817 u23 23) u87 87),Z6298⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6930 u16 16),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1477,(R u107 Z3041 107),(R (R Z5173 u78 78) u112 112)⟩,⟨⟨Z366,(R (R (R Z7356 u16 16) u92 92) u104 104),Z366,Z366⟩,(R (R Z1885 u104 104) u108 108),Z3525,(R (R (R Z5516 u23 23) u87 87) u112 112)⟩,⟨Z751,(R u43 Z2221 43),Z3868,(R (R Z5686 u27 27) u127 127)⟩,⟨(R Z1090 u87 87),(R u113 Z2515 113),(R Z4888 u127 127),(R Z6574 u30 30)⟩⟩,⟨⟨⟨Z187,(R (R Z7141 u30 30) u118 118),Z187,Z187⟩,(R (R (R Z1568 u78 78) u96 96) u126 126),Z3317,(R (R Z5229 u23 23) u87 87)⟩,⟨⟨Z406,(R (R Z7390 u16 16) u116 116),Z406,Z406⟩,Z1959,Z3620,(R (R (R Z5537 u23 23) u87 87) u112 112)⟩,⟨(R u49 (R u1 Z849 1) 49),(R u43 Z2247 43),(R (R (R Z4373 u23 23) u27 27) u87 87),(R (R Z5810 u112 112) u127 127)⟩,⟨(R u120 (R u88 Z1240 88) 120),(R u49 Z2576 49),(R (R (R Z4969 u23 23) u87 87) u96 96),(R (R Z6758 u74 74) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z6801 u116 116),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1317,Z2754,(R Z5067 u78 78)⟩,⟨⟨Z247,(R Z7296 u16 16),Z247,Z247⟩,Z1754,Z3417,(R Z5269 u96 96)⟩,⟨⟨(R u107 Z558 107),(R (R Z7552 u104 104) u116 116),(R u107 Z558 107),(R u107 Z558 107)⟩,Z2053,Z3735,(R (R (R Z5572 u23 23) u87 87) u112 112)⟩,⟨(R Z960 u27 27),(R u45 Z2330 45),(R Z4739 u27 27),(R (R Z6198 u30 30) u74 74)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6872 u104 104),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1407 u92 92),Z2971,(R (R (R (R Z5113 u23 23) u78 78) u87 87) u126 126)⟩,⟨⟨(R Z323 u23 23),(R (R Z7322 u16 16) u92 92),(R Z323 u23 23),(R Z323 u23 23)⟩,(R u107 Z1828 107),Z3493,(R (R Z5410 u112 112) u126 126)⟩,⟨(R u45 Z634 45),Z2177,Z3813,(R (R Z5652 u126 126) u127 127)⟩,⟨Z1005,(R Z2457 u16 16),(R (R (R Z4825 u23 23) u87 87) u127 127),Z6350⟩⟩,⟨⟨⟨Z165,(R (R Z7004 u30 30) u116 116),Z165,Z165⟩,Z1492,Z3105,(R (R (R Z5186 u78 78) u112 112) u127 127)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z7363 u16 16) u30 30),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,Z1890,Z3560,(R (R (R (R Z5522 u23 23) u27 27) u87 87) u96 96)⟩,⟨Z772,(R u107 Z2233 107),Z3878,(R (R (R Z5707 u27 27) u126 126) u127 127)⟩,⟨Z1101,(R u49 Z2524 49),(R (R Z4923 u23 23) u87 87),(R Z6594 u30 30)⟩⟩,⟨⟨⟨Z192,(R (R Z7175 u16 16) u74 74),Z192,Z192⟩,Z1572,Z3324,(R Z5235 u27 27)⟩,⟨⟨Z472,(R Z7406 u116 116),Z472,Z472⟩,Z1968,Z3639,(R (R (R Z5543 u23 23) u87 87) u96 96)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u45 Z2309 45),(R (R (R Z4382 u23 23) u87 87) u96 96),(R (R Z5837 u126 126) u127 127)⟩,⟨Z1254,(R (R Z2626 u116 116) u119 119),(R (R (R Z4978 u23 23) u87 87) u127 127),(R Z6768 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z6842 u92 92) u104 104),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1327,(R (R Z2810 u23 23) u56 56),(R (R Z5078 u78 78) u96 96)⟩,⟨⟨Z269,(R (R Z7301 u16 16) u104 104),Z269,Z269⟩,Z1771,Z3434,(R (R Z5275 u96 96) u126 126)⟩,⟨⟨(R Z586 u16 16),(R (R Z7688 u30 30) u92 92),(R Z586 u16 16),(R Z586 u16 16)⟩,Z2060,Z3760,(R (R (R (R Z5580 u23 23) u87 87) u112 112) u127 127)⟩,⟨(R Z985 u87 87),(R u45 Z2335 45),(R Z4761 u78 78),(R (R Z6258 u16 16) u30 30)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6918 u16 16),(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1411 u92 92),(R u124 Z2988 124),(R (R Z5132 u27 27) u78 78)⟩,⟨⟨Z344,(R (R Z7327 u16 16) u116 116),Z344,Z344⟩,Z1849,Z3500,(R (R Z5453 u27 27) u127 127)⟩,⟨(R u109 Z663 109),(R (R Z2203 u74 74) u108 108),Z3825,(R (R Z5662 u27 27) u127 127)⟩,⟨(R u88 Z1021 88),(R u49 Z2490 49),(R (R Z4848 u27 27) u127 127),(R Z6416 u30 30)⟩⟩,⟨⟨⟨Z175,(R Z7054 u16 16),Z175,Z175⟩,Z1499,(R u45 Z3121 45),(R Z5203 u112 112)⟩,⟨⟨(R u88 Z382 88),(R (R (R Z7367 u16 16) u30 30) u119 119),(R u88 Z382 88),(R u88 Z382 88)⟩,(R u109 Z1924 109),Z3591,(R (R (R Z5526 u23 23) u27 27) u87 87)⟩,⟨Z808,(R u107 Z2237 107),Z3882,(R (R Z5752 u126 126) u127 127)⟩,⟨(R u88 Z1122 88),(R u49 Z2528 49),(R Z4935 u126 126),(R (R Z6658 u104 104) u118 118)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z7181 u16 16) u74 74),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1588,Z3328,(R Z5247 u27 27)⟩,⟨⟨Z512,(R (R Z7448 u92 92) u116 116),Z512,Z512⟩,(R (R Z1992 u104 104) u118 118),Z3672,(R (R (R (R Z5549 u23 23) u87 87) u96 96) u126 126)⟩,⟨Z906,(R u109 Z2313 109),(R (R (R Z4420 u23 23) u87 87) u127 127),(R (R (R Z5868 u112 112) u126 126) u127 127)⟩,⟨Z1281,(R Z2652 u60 60),(R Z4990 u127 127),(R (R Z6773 u16 16) u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z6783 u92 92),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1293,(R u49 Z2687 49),(R Z5010 u126 126)⟩,⟨⟨(R u65 Z225 65),(R (R Z7193 u30 30) u74 74),(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),Z3373,(R (R Z5253 u27 27) u112 112)⟩,⟨⟨(R u107 Z545 107),(R Z7459 u30 30),(R u107 Z545 107),(R u107 Z545 107)⟩,Z2018,Z3694,(R (R (R Z5554 u23 23) u87 87) u112 112)⟩,⟨Z930,(R u109 Z2319 109),(R (R Z4494 u27 27) u112 112),(R Z6066 u30 30)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z6852 u30 30) u118 118),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1351,Z2952,(R (R (R Z5104 u23 23) u78 78) u87 87)⟩,⟨⟨Z292,(R (R Z7310 u16 16) u92 92),Z292,Z292⟩,Z1782,Z3460,(R (R (R Z5328 u23 23) u27 27) u87 87)⟩,⟨⟨(R (R (R Z615 u74 74) u92 92) u108 108),(R (R Z7777 u30 30) u116 116),(R (R (R Z615 u74 74) u92 92) u108 108),(R (R (R Z615 u74 74) u92 92) u108 108)⟩,(R u45 (R u43 Z2103 43) 45),Z3769,(R (R Z5597 u27 27) u127 127)⟩,⟨Z992,(R u109 Z2360 109),(R (R (R Z4814 u23 23) u27 27) u87 87),(R (R Z6276 u16 16) u116 116)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z6926 u16 16) u104 104),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1430,(R u124 (R u107 Z3028 107) 124),(R (R (R Z5152 u78 78) u96 96) u112 112)⟩,⟨⟨Z354,(R (R Z7348 u16 16) u116 116),Z354,Z354⟩,Z1859,Z3519,(R (R (R Z5511 u23 23) u87 87) u96 96)⟩,⟨Z724,(R u43 Z2214 43),Z3854,(R (R Z5678 u27 27) u126 126)⟩,⟨(R Z1068 u23 23),(R u113 Z2507 113),(R (R Z4866 u96 96) u126 126),Z6442⟩⟩,⟨⟨⟨Z182,(R Z7086 u30 30),Z182,Z182⟩,Z1515,(R Z3232 u64 64),(R (R (R Z5223 u23 23) u27 27) u87 87)⟩,⟨⟨(R u88 Z391 88),(R Z7381 u16 16),(R u88 Z391 88),(R u88 Z391 88)⟩,Z1953,Z3616,(R (R Z5533 u23 23) u87 87)⟩,⟨(R (R (R Z829 u78 78) u96 96) u112 112),(R u43 Z2243 43),(R (R (R Z4134 u23 23) u78 78) u87 87),(R (R Z5769 u96 96) u112 112)⟩,⟨(R u88 Z1135 88),(R u113 Z2557 113),(R (R Z4966 u23 23) u87 87),(R Z6739 u30 30)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6796 u92 92),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1310,(R u113 Z2725 113),(R (R Z5056 u126 126) u127 127)⟩,⟨⟨(R u65 Z233 65),(R (R Z7263 u30 30) u74 74),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u113 (R u65 Z1714 65) 113),Z3397,(R Z5266 u126 126)⟩,⟨⟨(R u107 Z554 107),(R (R Z7533 u30 30) u104 104),(R u107 Z554 107),(R u107 Z554 107)⟩,(R (R Z2047 u104 104) u119 119),Z3713,(R (R (R Z5565 u23 23) u87 87) u127 127)⟩,⟨Z934,(R u109 Z2325 109),(R (R Z4512 u27 27) u127 127),(R Z6086 u118 118)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z6869 u104 104) u116 116),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1357 u74 74) u92 92),Z2965,(R (R (R Z5108 u23 23) u78 78) u87 87)⟩,⟨⟨(R Z298 u78 78),(R (R Z7316 u16 16) u118 118),(R Z298 u78 78),(R Z298 u78 78)⟩,(R u107 Z1815 107),Z3488,(R (R Z5358 u27 27) u112 112)⟩,⟨⟨(R u45 Z622 45),(R (R (R Z7784 u30 30) u104 104) u119 119),(R u45 Z622 45),(R u45 Z622 45)⟩,(R u109 (R u107 Z2141 107) 109),Z3799,(R Z5631 u127 127)⟩,⟨Z999,(R u45 (R u43 Z2395 43) 45),(R (R Z4820 u23 23) u87 87),(R Z6314 u30 30)⟩⟩,⟨⟨⟨Z141,(R Z6937 u30 30),Z141,Z141⟩,(R Z1489 u30 30),(R u107 Z3045 107),(R (R Z5178 u78 78) u112 112)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R (R Z7357 u16 16) u92 92) u116 116),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,(R (R Z1887 u108 108) u116 116),Z3553,(R (R (R Z5519 u23 23) u87 87) u126 126)⟩,⟨Z752,(R u43 Z2224 43),Z3874,(R (R Z5692 u27 27) u127 127)⟩,⟨(R Z1091 u87 87),(R u113 Z2521 113),(R (R Z4897 u112 112) u127 127),(R (R Z6577 u30 30) u104 104)⟩⟩,⟨⟨⟨Z188,(R (R Z7142 u30 30) u119 119),Z188,Z188⟩,(R (R (R Z1569 u78 78) u96 96) u126 126),Z3318,(R (R (R Z5230 u23 23) u87 87) u112 112)⟩,⟨⟨(R u1 Z414 1),(R Z7401 u92 92),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1962,Z3632,(R (R (R Z5540 u23 23) u87 87) u126 126)⟩,⟨(R u49 (R u1 Z850 1) 49),(R u43 Z2249 43),(R (R (R Z4374 u23 23) u27 27) u87 87),(R Z5822 u127 127)⟩,⟨(R u120 (R u88 Z1243 88) 120),(R u49 Z2579 49),(R (R Z4973 u23 23) u87 87),(R Z6764 u16 16)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z6812 u104 104),Z35,Z35⟩,Z1321,(R Z2757 u56 56),(R (R Z5068 u78 78) u112 112)⟩,⟨⟨Z261,(R (R Z7297 u16 16) u92 92),Z261,Z261⟩,Z1755,Z3418,(R Z5270 u96 96)⟩,⟨⟨Z565,(R (R Z7599 u30 30) u104 104),Z565,Z565⟩,Z2054,Z3756,(R (R (R Z5575 u23 23) u87 87) u126 126)⟩,⟨Z971,(R u45 Z2331 45),(R Z4749 u126 126),(R Z6234 u16 16)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6892 u30 30),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1408 u92 92),(R u124 Z2975 124),(R (R (R (R Z5114 u23 23) u78 78) u87 87) u127 127)⟩,⟨⟨Z328,(R (R Z7323 u16 16) u30 30),Z328,Z328⟩,Z1833,Z3495,(R (R Z5411 u112 112) u127 127)⟩,⟨(R u109 Z657 109),Z2178,Z3816,(R Z5655 u27 27)⟩,⟨Z1009,(R (R Z2458 u16 16) u64 64),(R Z4837 u127 127),Z6406⟩⟩,⟨⟨⟨Z166,(R (R Z7005 u30 30) u118 118),Z166,Z166⟩,Z1493,(R u45 Z3108 45),(R (R (R Z5192 u78 78) u126 126) u127 127)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R (R Z7364 u16 16) u30 30) u104 104),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,(R u45 Z1892 45),Z3566,(R (R (R Z5523 u23 23) u27 27) u87 87)⟩,⟨Z773,(R u107 Z2234 107),Z3879,(R Z5709 u96 96)⟩,⟨Z1102,(R u49 Z2525 49),(R Z4925 u27 27),(R Z6616 u118 118)⟩⟩,⟨⟨⟨Z193,(R (R Z7177 u16 16) u74 74),Z193,Z193⟩,Z1575,Z3325,(R Z5242 u112 112)⟩,⟨⟨Z475,(R Z7414 u30 30),Z475,Z475⟩,Z1976,Z3641,(R (R (R Z5544 u23 23) u87 87) u96 96)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u45 Z2310 45),(R (R (R Z4384 u23 23) u87 87) u96 96),(R (R Z5846 u112 112) u127 127)⟩,⟨(R Z1275 u27 27),(R (R Z2649 u56 56) u60 60),Z4982,(R (R Z6769 u16 16) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z6843 u92 92) u116 116),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1330 u30 30),(R u49 Z2902 49),(R Z5081 u78 78)⟩,⟨⟨Z277,(R (R Z7302 u16 16) u116 116),Z277,Z277⟩,Z1774,Z3451,(R Z5298 u112 112)⟩,⟨⟨(R Z588 u16 16),(R (R (R Z7736 u30 30) u92 92) u116 116),(R Z588 u16 16),(R Z588 u16 16)⟩,Z2062,Z3762,(R (R (R (R Z5586 u23 23) u87 87) u126 126) u127 127)⟩,⟨Z986,(R u45 Z2336 45),(R Z4772 u27 27),(R (R Z6260 u16 16) u30 30)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6919 u16 16),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1412,(R Z2997 u126 126),(R (R (R Z5133 u27 27) u78 78) u112 112)⟩,⟨⟨(R Z349 u87 87),(R Z7330 u16 16),(R Z349 u87 87),(R Z349 u87 87)⟩,Z1850,Z3501,Z5473⟩,⟨(R (R Z692 u16 16) u30 30),(R (R Z2204 u74 74) u108 108),Z3842,(R (R Z5663 u27 27) u96 96)⟩,⟨(R u88 Z1027 88),(R u49 Z2491 49),(R Z4849 u96 96),Z6420⟩⟩,⟨⟨⟨Z176,(R Z7055 u16 16),Z176,Z176⟩,Z1500,(R u109 Z3150 109),(R Z5207 u127 127)⟩,⟨⟨Z384,(R (R Z7368 u16 16) u30 30),Z384,Z384⟩,(R u109 Z1925 109),Z3595,(R (R (R (R Z5527 u23 23) u27 27) u87 87) u112 112)⟩,⟨(R (R Z824 u78 78) u96 96),(R u107 Z2238 107),Z3885,(R Z5755 u96 96)⟩,⟨(R u88 Z1123 88),(R u49 Z2529 49),(R Z4936 u127 127),(R Z6715 u16 16)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z7182 u16 16) u74 74) u104 104),(R u1 Z201 1),(R u1 Z201 1)⟩,Z1610,Z3351,(R Z5249 u27 27)⟩,⟨⟨(R u43 Z516 43),(R (R Z7455 u30 30) u104 104),(R u43 Z516 43),(R u43 Z516 43)⟩,(R (R Z1993 u104 104) u118 118),Z3677,(R (R (R (R Z5550 u23 23) u87 87) u96 96) u127 127)⟩,⟨Z907,(R u109 Z2314 109),(R Z4421 u27 27),(R Z5965 u16 16)⟩,⟨Z1283,(R (R Z2653 u56 56) u60 60),(R (R Z4997 u27 27) u112 112),(R (R Z6774 u16 16) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z6784 u30 30),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1305,(R u49 Z2688 49),(R Z5028 u127 127)⟩,⟨⟨(R u65 Z226 65),(R (R Z7239 u30 30) u74 74),(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),Z3388,(R (R Z5256 u27 27) u126 126)⟩,⟨⟨(R u107 Z547 107),(R (R Z7474 u104 104) u116 116),(R u107 Z547 107),(R u107 Z547 107)⟩,Z2035,Z3707,(R (R (R Z5558 u23 23) u87 87) u127 127)⟩,⟨Z931,(R u109 Z2320 109),(R (R Z4496 u27 27) u112 112),(R Z6068 u30 30)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z6853 u30 30) u119 119),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1354 u74 74) u92 92),Z2953,(R (R (R (R Z5105 u23 23) u78 78) u87 87) u96 96)⟩,⟨⟨(R Z294 u78 78),(R (R Z7311 u16 16) u30 30),(R Z294 u78 78),(R Z294 u78 78)⟩,Z1784,Z3462,(R (R (R Z5330 u23 23) u87 87) u96 96)⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R (R Z7778 u30 30) u118 118),(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,(R u109 (R u107 Z2129 107) 109),Z3773,(R Z5606 u126 126)⟩,⟨Z993,(R u45 (R u43 Z2383 43) 45),(R (R Z4815 u23 23) u87 87),(R (R Z6280 u16 16) u118 118)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z6927 u16 16) u116 116),(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1437 u27 27) u60 60),(R u124 (R u107 Z3033 107) 124),(R (R (R Z5155 u78 78) u96 96) u126 126)⟩,⟨⟨Z357,(R (R (R Z7353 u16 16) u30 30) u92 92),Z357,Z357⟩,Z1867,Z3521,(R (R Z5513 u23 23) u87 87)⟩,⟨(R Z746 u16 16),(R u43 Z2217 43),Z3861,(R (R Z5679 u27 27) u127 127)⟩,⟨Z1077,(R u113 Z2511 113),(R Z4875 u127 127),(R (R Z6536 u30 30) u92 92)⟩⟩,⟨⟨⟨Z184,(R Z7098 u30 30),Z184,Z184⟩,Z1517,(R Z3234 u64 64),(R (R Z5224 u23 23) u87 87)⟩,⟨⟨(R u88 Z393 88),(R (R Z7386 u16 16) u104 104),(R u88 Z393 88),(R u88 Z393 88)⟩,Z1955,Z3618,(R (R Z5534 u23 23) u87 87)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u43 Z2244 43),(R (R (R Z4136 u23 23) u78 78) u87 87),(R (R (R Z5782 u96 96) u112 112) u127 127)⟩,⟨Z1138,(R u113 Z2558 113),(R (R (R Z4967 u23 23) u27 27) u87 87),(R Z6742 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6797 u30 30),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1311,(R u113 Z2726 113),(R (R (R Z5059 u23 23) u78 78) u87 87)⟩,⟨⟨(R u65 Z239 65),(R Z7293 u16 16),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u113 (R u65 Z1720 65) 113),Z3399,(R Z5267 u127 127)⟩,⟨⟨(R u107 Z556 107),(R (R Z7534 u30 30) u116 116),(R u107 Z556 107),(R u107 Z556 107)⟩,(R Z2048 u119 119),Z3716,(R (R Z5566 u23 23) u87 87)⟩,⟨(R (R Z958 u23 23) u27 27),(R u109 Z2326 109),(R (R Z4706 u112 112) u127 127),(R (R Z6172 u16 16) u74 74)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z6870 u104 104) u118 118),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1359 u74 74) u92 92),(R Z2968 u60 60),(R (R (R Z5109 u23 23) u78 78) u87 87)⟩,⟨⟨(R Z299 u78 78),(R Z7318 u16 16),(R Z299 u78 78),(R Z299 u78 78)⟩,(R u107 Z1818 107),Z3489,(R (R Z5377 u96 96) u112 112)⟩,⟨⟨(R u45 Z627 45),(R (R (R Z7787 u30 30) u116 116) u118 118),(R u45 Z627 45),(R u45 Z627 45)⟩,Z2155,Z3800,(R (R Z5645 u112 112) u126 126)⟩,⟨Z1003,(R u109 (R u107 Z2419 107) 109),(R (R (R Z4821 u23 23) u87 87) u112 112),(R Z6316 u30 30)⟩⟩,⟨⟨⟨Z160,(R Z6962 u30 30),Z160,Z160⟩,(R Z1490 u30 30),(R u128 (R u124 Z3079 124) 128),(R (R Z5182 u78 78) u127 127)⟩,⟨⟨(R Z375 u16 16),(R (R (R Z7358 u16 16) u92 92) u118 118),(R Z375 u16 16),(R Z375 u16 16)⟩,(R (R (R Z1888 u104 104) u108 108) u116 116),Z3555,(R (R (R Z5520 u23 23) u87 87) u127 127)⟩,⟨Z753,(R u43 Z2225 43),Z3875,(R (R (R Z5700 u27 27) u112 112) u126 126)⟩,⟨(R Z1094 u87 87),Z2522,(R (R Z4903 u126 126) u127 127),(R (R Z6586 u30 30) u118 118)⟩⟩,⟨⟨⟨Z189,(R (R Z7173 u16 16) u74 74),Z189,Z189⟩,(R (R Z1570 u78 78) u126 126),Z3320,(R (R (R Z5233 u23 23) u87 87) u126 126)⟩,⟨⟨(R Z455 u74 74),(R Z7402 u30 30),(R Z455 u74 74),(R Z455 u74 74)⟩,Z1964,Z3633,(R (R (R Z5541 u23 23) u87 87) u127 127)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u45 Z2300 45),(R (R (R Z4375 u23 23) u27 27) u87 87),(R (R Z5830 u112 112) u126 126)⟩,⟨(R u120 (R u88 Z1246 88) 120),(R u49 Z2588 49),(R (R (R Z4974 u23 23) u87 87) u112 112),(R Z6765 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6833 u104 104),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1322,Z2801,(R (R Z5071 u78 78) u126 126)⟩,⟨⟨Z262,(R (R Z7298 u16 16) u30 30),Z262,Z262⟩,Z1756,Z3432,(R Z5271 u96 96)⟩,⟨⟨Z568,(R (R Z7601 u30 30) u118 118),Z568,Z568⟩,Z2056,Z3758,(R (R (R Z5576 u23 23) u87 87) u127 127)⟩,⟨(R Z983 u87 87),(R u45 Z2332 45),(R (R (R Z4754 u23 23) u78 78) u87 87),(R Z6236 u16 16)⟩⟩,⟨⟨⟨Z88,(R (R Z6901 u16 16) u74 74),Z88,Z88⟩,(R Z1409 u92 92),(R u124 Z2986 124),(R (R Z5126 u78 78) u127 127)⟩,⟨⟨Z335,(R Z7325 u16 16),Z335,Z335⟩,Z1837,Z3496,(R (R (R Z5421 u23 23) u87 87) u96 96)⟩,⟨(R u109 Z659 109),Z2180,Z3817,(R (R Z5658 u27 27) u112 112)⟩,⟨(R u88 Z1016 88),(R (R Z2459 u16 16) u64 64),(R (R Z4839 u27 27) u96 96),(R Z6410 u92 92)⟩⟩,⟨⟨⟨Z167,(R (R Z7037 u16 16) u74 74),Z167,Z167⟩,Z1494,(R u45 Z3113 45),(R (R Z5194 u23 23) u87 87)⟩,⟨⟨Z380,(R (R (R Z7365 u16 16) u30 30) u116 116),Z380,Z380⟩,Z1913,Z3581,(R (R (R Z5524 u23 23) u27 27) u87 87)⟩,⟨Z774,(R u107 Z2235 107),Z3880,(R Z5711 u96 96)⟩,⟨Z1105,(R u49 Z2526 49),Z4926,(R Z6630 u104 104)⟩⟩,⟨⟨⟨Z194,(R (R (R Z7178 u16 16) u74 74) u92 92),Z194,Z194⟩,Z1576,Z3326,(R Z5245 u126 126)⟩,⟨⟨Z478,(R Z7435 u30 30),Z478,Z478⟩,Z1987,Z3654,(R (R (R Z5545 u23 23) u87 87) u96 96)⟩,⟨Z883,(R u45 Z2311 45),(R (R (R Z4413 u23 23) u87 87) u126 126),(R (R Z5855 u112 112) u126 126)⟩,⟨(R Z1278 u27 27),(R (R Z2650 u56 56) u60 60),Z4985,(R (R Z6770 u16 16) u30 30)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z6849 u30 30),(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1332 u30 30),(R u113 Z2924 113),(R (R (R Z5088 u23 23) u78 78) u87 87)⟩,⟨⟨Z283,(R (R Z7304 u16 16) u119 119),Z283,Z283⟩,Z1778,Z3452,(R (R Z5305 u112 112) u126 126)⟩,⟨⟨(R Z591 u16 16),(R (R (R Z7737 u30 30) u92 92) u118 118),(R Z591 u16 16),(R Z591 u16 16)⟩,Z2064,Z3763,(R Z5587 u27 27)⟩,⟨(R Z988 u87 87),(R u45 Z2337 45),(R (R Z4785 u23 23) u87 87),(R Z6268 u16 16)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z6922 u16 16) u92 92),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1424,Z2999,(R (R Z5138 u78 78) u96 96)⟩,⟨⟨(R Z350 u87 87),(R (R Z7343 u16 16) u92 92),(R Z350 u87 87),(R Z350 u87 87)⟩,Z1851,Z3505,(R Z5487 u127 127)⟩,⟨(R (R Z694 u16 16) u30 30),(R (R Z2205 u74 74) u108 108),Z3843,(R (R Z5664 u27 27) u96 96)⟩,⟨(R (R Z1039 u92 92) u116 116),(R u49 Z2496 49),(R Z4857 u126 126),Z6422⟩⟩,⟨⟨⟨Z177,(R (R Z7059 u16 16) u30 30),Z177,Z177⟩,Z1501,(R u109 Z3151 109),(R Z5210 u27 27)⟩,⟨⟨(R u88 Z385 88),(R (R Z7377 u16 16) u104 104),(R u88 Z385 88),(R u88 Z385 88)⟩,(R u109 Z1930 109),Z3613,(R (R (R (R Z5530 u23 23) u27 27) u87 87) u126 126)⟩,⟨(R (R (R Z826 u78 78) u96 96) u112 112),(R u107 Z2239 107),(R Z4046 u127 127),(R (R Z5759 u96 96) u126 126)⟩,⟨(R u88 Z1124 88),(R u49 Z2530 49),Z4939,(R Z6722 u30 30)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R (R Z7183 u16 16) u74 74) u116 116),(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R (R Z1622 u87 87) u96 96) u127 127),Z3352,(R Z5250 u27 27)⟩,⟨⟨(R u43 Z519 43),(R (R Z7456 u30 30) u116 116),(R u43 Z519 43),(R u43 Z519 43)⟩,(R Z1994 u118 118),Z3680,(R (R Z5551 u23 23) u87 87)⟩,⟨Z908,(R u109 Z2315 109),(R Z4423 u27 27),(R Z5967 u16 16)⟩,⟨Z1286,(R (R Z2654 u56 56) u60 60),(R (R Z5000 u27 27) u126 126),(R (R Z6775 u16 16) u118 118)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14807 ok14807)
