import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s28040 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878301993096364056) (lf 57349) (lf 57349)) (node (lf 127005338427527) (lf 9150359766565317345310) (lf 127005338427527) (lf 127005338427527)) (node (lf 1026930679425286276) (lf 954876376337989708) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040943787) (lf 846774597218435122) (lf 16040943787) (lf 16040943787))) (node (node (lf 92919001325703) (lf 927848738104918074) (lf 92919001325703) (lf 92919001325703)) (node (lf 33538124849165) (lf 819747495453573160) (lf 33538124849165) (lf 33538124849165)) (node (lf 1712209) (lf 7674512142180183867400) (lf 1712209) (lf 1712209)) (node (lf 2023607) (lf 846770192460939306) (lf 2023607) (lf 2023607))) (node (node (lf 1543675923) (lf 819738698689445912) (lf 1543675923) (lf 1543675923)) (node (lf 92487031301390908245950482) (lf 7822347323339725979692) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14564368585) (lf 8707601870102859120652) (lf 14564368585) (lf 14564368585)) (lf 3473695)) (node (node (lf 3959676955) (lf 1116987273641295900) (lf 3959676955) (lf 3959676955)) (node (lf 855787295844221098) (lf 1117009263874179124) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1990851) (lf 1062937482922655764) (lf 1990851) (lf 1990851)) (lf 3440975))) (node (node (node (lf 1204363) (lf 116561319460892) (lf 1204363) (lf 1204363)) (node (lf 57727649128457) (lf 1116979577059967006) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527527676485877828) (lf 950349690724188172) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1958123) (lf 7674611236765148987428) (lf 1958123) (lf 1958123))) (node (node (lf 10403045515) (lf 954873085252239432) (lf 10403045515) (lf 10403045515)) (node (lf 1062944631225090188) (lf 8265096200508301541416) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1843409) (lf 7674593206973476683784) (lf 1843409) (lf 1843409)) (node (lf 16376496348) (lf 8560226092389193351210) (lf 16376496348) (lf 16376496348))) (node (node (lf 83418980840616371454885892) (lf 8264979098121896673304) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 33538661720085) (lf 7379535394676855488558) (lf 33538661720085) (lf 33538661720085)) (node (lf 614427) (lf 846753699786522636) (lf 614427) (lf 614427)) (lf 3244331)) (node (node (lf 10551960982613777399830) (lf 136347495333916) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 95507501207548606221221916) (lf 954863182198439990) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15638241445) (lf 801722100888240148) (lf 15638241445) (lf 15638241445)) (lf 3391835))) (node (node (node (lf 10000343173) (lf 878297596391964716) (lf 10000343173) (lf 10000343173)) (node (lf 90067113590792198824411146) (lf 7822320294045380313118) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893197963) (lf 116011094507580) (lf 13893197963) (lf 13893197963)) (node (lf 15973843176) (lf 7674692301558441803812) (lf 15973843176) (lf 15973843176))) (node (node (lf 1171471) (lf 774702701744455704) (lf 1171471) (lf 1171471)) (node (lf 61026049810471) (lf 927836086473228332) (lf 61026049810471) (lf 61026049810471)) (node (lf 9003002018649834406036) (lf 7674692286165279014920) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3219847) (lf 1044949469739221040) (lf 3219847) (lf 3219847))) (node (node (lf 2080563207) (lf 8265096191712208519192) (lf 2080563207) (lf 2080563207)) (node (lf 12819292327) (lf 1008901980485681198) (lf 12819292327) (lf 12819292327)) (node (lf 6241755165) (lf 9002866868873060663308) (lf 6241755165) (lf 6241755165)) (lf 3424567)) (node (node (lf 123156108132504) (lf 123151745286172) (lf 123156108132504) (lf 123156108132504)) (node (lf 34638576082975) (lf 8265042167208377647162) (lf 34638576082975) (lf 34638576082975)) (node (lf 16040911047) (lf 7674728321559367811092) (lf 16040911047) (lf 16040911047)) (lf 3211625))) (node (node (node (lf 11208351879) (lf 4295393315) (lf 11208351879) (lf 11208351879)) (node (lf 26941055131685) (lf 774711499985092648) (lf 26941055131685) (lf 26941055131685)) (node (lf 100949364644900102929465414) (lf 1062965521945559082) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13724918087124272316500) (lf 846767993437683750) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 9597722761) (lf 6346436649659320827928) (lf 9597722761) (lf 9597722761)) (node (lf 1071961176664227982) (lf 8264979109117012951084) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 2023623) (lf 6272559594774731063308) (lf 2023623) (lf 2023623)) (node (lf 3326221) (lf 8560226102284798001212) (lf 3326221) (lf 3326221))) (node (node (lf 1261056275853262856) (lf 92362466721820) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 34638710399027) (lf 109955995140148) (lf 34638710399027) (lf 34638710399027)) (node (lf 942181) (lf 846754799298150414) (lf 942181) (lf 942181)) (lf 3178821)) (node (node (lf 94569275629700) (lf 1117015860944044060) (lf 94569275629700) (lf 94569275629700)) (node (lf 4362592317) (lf 113254932774976) (lf 4362592317) (lf 4362592317)) (node (lf 15638241481) (lf 93469226172458) (lf 15638241481) (lf 15638241481)) (lf 3309941)))) (node (node (node (node (lf 155655) (lf 107212584878104) (lf 155655) (lf 155655)) (node (lf 1035927981128999046) (lf 783713200876404766) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 5302198343) (lf 1117015860944044108) (lf 5302198343) (lf 5302198343)) (node (lf 59930564993069) (lf 1062952876890751036) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 13490135177) (lf 1008913531397734458) (lf 13490135177) (lf 13490135177)) (node (lf 103915460059301) (lf 7600896320263237877800) (lf 103915460059301) (lf 103915460059301)) (node (lf 53331750395977) (lf 846764700003172360) (lf 53331750395977) (lf 53331750395977)) (node (lf 13872496543863466164312) (lf 1062942977795948586) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10403094675) (lf 83567984410648) (lf 10403094675) (lf 10403094675)) (node (lf 133603213598867) (lf 9150539918246993887276) (lf 133603213598867) (lf 133603213598867)) (node (lf 16711950553) (lf 7010510422517748121612) (lf 16711950553) (lf 16711950553)) (lf 3195173)) (node (node (lf 12550627475) (lf 95662612267036) (lf 12550627475) (lf 12550627475)) (node (lf 855786745484361882) (lf 837769591349788726) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7852597349) (lf 738671705970737172) (lf 7852597349) (lf 7852597349)) (lf 3293521))) (node (node (node (lf 1089541) (lf 107212987334686) (lf 1089541) (lf 1089541)) (node (lf 11342766217) (lf 8264961087021922041886) (lf 11342766217) (lf 11342766217)) (node (lf 128107132035269) (lf 950362884863918092) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911023) (lf 846766893926055972) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624500363) (lf 116561319460940) (lf 13624500363) (lf 13624500363)) (node (lf 26941189349415) (lf 6862972516317008347180) (lf 26941189349415) (lf 26941189349415)) (node (lf 1728707) (lf 7231889363602151653384) (lf 1728707) (lf 1728707)) (node (lf 134156258083004) (lf 936846584397054000) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 83572884127876) (lf 927825091357048856) (lf 83572884127876) (lf 83572884127876)) (node (lf 11363716799950764785684) (lf 9150422825756193669166) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1810635) (lf 1044912086343614476) (lf 1810635) (lf 1810635)) (lf 3244337)) (node (node (lf 105014166282395) (lf 927841584031383580) (lf 105014166282395) (lf 105014166282395)) (node (lf 11658630518499183001628) (lf 8265069186607118663734) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 16443547845) (lf 936830091722620948) (lf 16443547845) (lf 16443547845)) (lf 3408225))) (node (node (node (lf 11074117765) (lf 107213926957100) (lf 11074117765) (lf 11074117765)) (node (lf 102816082665643) (lf 1116979577060163614) (lf 102816082665643) (lf 102816082665643)) (node (lf 59928820162629) (lf 116009482977316) (lf 59928820162629) (lf 59928820162629)) (node (lf 15839592656) (lf 9002866882067200196644) (lf 15839592656) (lf 15839592656))) (node (node (lf 43433863667727) (lf 83567178907672) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015105904807) (lf 819749694476828716) (lf 105015105904807) (lf 105015105904807)) (node (lf 974937) (lf 7674701293364533772296) (lf 974937) (lf 974937)) (node (lf 3318163) (lf 7010609522600271380530) (lf 3318163) (lf 3318163))) (node (node (lf 10671562903) (lf 774706000279355420) (lf 10671562903) (lf 10671562903)) (node (lf 9076653868811560468630) (lf 8265096203806836424750) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794719) (lf 8707800028486463782924) (lf 794719) (lf 794719)) (lf 3440955)) (node (node (lf 417827) (lf 954873077803057180) (lf 417827) (lf 417827)) (node (lf 105015911309487) (lf 1116994970222952506) (lf 105015911309487) (lf 105015911309487)) (node (lf 9076870068535266164902) (lf 765702107344224292) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178861))) (node (node (node (lf 7305658333200028598407) (lf 116561319460916) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 33538124898341) (lf 9150359772062875484200) (lf 33538124898341) (lf 33538124898341)) (node (lf 100949364644899552838074382) (lf 116011630624816) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16712114405) (lf 7674647266661679644710) (lf 16712114405) (lf 16712114405))) (node (node (lf 14026924169) (lf 6862963498122637312024) (lf 14026924169) (lf 14026924169)) (node (lf 11215908654132681343016) (lf 927836086473326636) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1777753) (lf 7231790286609372577804) (lf 1777753) (lf 1777753)) (node (lf 3375385) (lf 8707746012778725933118) (lf 3375385) (lf 3375385))) (node (node (lf 10268893321) (lf 927833887449874460) (lf 10268893321) (lf 10268893321)) (node (lf 94902964506261946789871642) (lf 123151745286196) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 942187) (lf 7674692289463813898254) (lf 942187) (lf 942187)) (lf 3342661)) (node (node (lf 125355869642884) (lf 8264898036627138740254) (lf 125355869642884) (lf 125355869642884)) (node (lf 565315) (lf 954876376337989696) (lf 565315) (lf 565315)) (node (lf 16712016073) (lf 1044928582776586282) (lf 16712016073) (lf 16712016073)) (lf 3449251)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116999920173121560) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 819741997224329246) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503777927) (lf 9150593983432754987092) (lf 15503777927) (lf 15503777927)) (node (lf 1941739) (lf 6567788577942053109796) (lf 1941739) (lf 1941739))) (node (node (lf 1138699) (lf 113262784528448) (lf 1138699) (lf 1138699)) (node (lf 130304812884139) (lf 92364077531176) (lf 130304812884139) (lf 130304812884139)) (node (lf 14027448521) (lf 738665108900970504) (lf 14027448521) (lf 14027448521)) (node (lf 16712114393) (lf 8707664936990316838954) (lf 16712114393) (lf 16712114393))) (node (node (lf 7748434236364146507923) (lf 6863008534118911098904) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 133053390676114) (lf 954858784151732270) (lf 133053390676114) (lf 133053390676114)) (node (lf 16711884953) (lf 6567806579146423091212) (lf 16711884953) (lf 16711884953)) (lf 3326245)) (node (node (lf 10478020865789331144716) (lf 1116988373152940060) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 35738222026781) (lf 100060658925622) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315693637) (lf 8560027921910960783380) (lf 7315693637) (lf 7315693637)) (lf 3424597))) (node (node (node (lf 4630585349) (lf 927848736225869854) (lf 4630585349) (lf 4630585349)) (node (lf 15637749925) (lf 8264979101420431556638) (lf 15637749925) (lf 15637749925)) (node (lf 7969930299079227113608) (lf 950352989393338382) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040943823) (lf 1062939679261065252) (lf 16040943823) (lf 16040943823))) (node (node (lf 42333143932933) (lf 1008919579315667022) (lf 42333143932933) (lf 42333143932933)) (node (lf 34637904994343) (lf 7600842279266732589100) (lf 34637904994343) (lf 34637904994343)) (node (lf 64327135043605) (lf 846751500763267080) (lf 64327135043605) (lf 64327135043605)) (node (lf 1949886) (lf 936852081955274800) (lf 1949886) (lf 1949886))) (node (node (lf 116558232961156) (lf 7822320290746845429784) (lf 116558232961156) (lf 116558232961156)) (node (lf 11437260579116744491030) (lf 954858784151830574) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1663131) (lf 8707664920497642422284) (lf 1663131) (lf 1663131)) (lf 3195187)) (node (node (lf 855771900802187414) (lf 900822184887795740) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 35738356244535) (lf 9150593966940080570422) (lf 35738356244535) (lf 35738356244535)) (node (lf 7986815079) (lf 7010564470111323176980) (lf 7986815079) (lf 7986815079)) (lf 3514795))) (node (node (node (lf 13221798021) (lf 1008913530458210348) (lf 13221798021) (lf 13221798021)) (node (lf 102816082649227) (lf 9150539910550412492830) (lf 102816082649227) (lf 102816082649227)) (node (lf 59928551661581) (lf 950362886608748582) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577896691) (lf 8707800041680603316260) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222791) (lf 1008889885857382424) (lf 11745222791) (lf 11745222791)) (node (lf 131404458746027) (lf 7822239236948668891180) (lf 131404458746027) (lf 131404458746027)) (node (lf 103367511432038938879508502) (lf 8560226073697495678984) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3211529) (lf 8707746006181656166450) (lf 3211529) (lf 3211529))) (node (node (lf 10671546503) (lf 900806791724777500) (lf 10671546503) (lf 10671546503)) (node (lf 16711491737) (lf 100060658843700) (lf 16711491737) (lf 16711491737)) (node (lf 12986944728738600517712) (lf 666610813397794830) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162431)) (node (node (lf 88255274414894044227608610) (lf 116553870311452) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12819325103) (lf 8265096210403906191418) (lf 12819325103) (lf 12819325103)) (node (lf 13282196222757368004648) (lf 936838893184614436) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3342701))) (node (node (node (lf 9740061028098481635332) (lf 107214598045750) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 59927477723179) (lf 7600842277067709333544) (lf 59927477723179) (lf 59927477723179)) (node (lf 113813078204559) (lf 6272523563778688778248) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023543) (lf 7674692302657953431590) (lf 2023543) (lf 2023543))) (node (node (lf 14027071629) (lf 7600833261072361553944) (lf 14027071629) (lf 14027071629)) (node (lf 1369129474381414440) (lf 900814488574951468) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 5973385241) (lf 765699906978791436) (lf 5973385241) (lf 5973385241)) (node (lf 3522841) (lf 9003074085033454960744) (lf 3522841) (lf 3522841))) (node (node (lf 14563877013) (lf 94561490010140) (lf 14563877013) (lf 14563877013)) (node (lf 105016045559987) (lf 1117002666804314164) (lf 105016045559987) (lf 105016045559987)) (node (lf 1925349) (lf 738678309751390228) (lf 1925349) (lf 1925349)) (lf 3457353)) (node (node (lf 56628540203047) (lf 6715389548831227346974) (lf 56628540203047) (lf 56628540203047)) (node (lf 1613893) (lf 1117009263874179136) (lf 1613893) (lf 1613893)) (node (lf 9150634525732254580904) (lf 103364830920752) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 107214597963804) (lf 1597573) (lf 1597573)) (node (lf 57727112241161) (lf 86866519293982) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874309) (lf 116007603929096) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941677) (lf 9002758795676143108132) (lf 1941677) (lf 1941677))) (node (node (lf 9597722763) (lf 123158389325888) (lf 9597722763) (lf 9597722763)) (node (lf 130303739076749) (lf 1116985074618204200) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712335) (lf 8560027915313891016712) (lf 1712335) (lf 1712335)) (node (lf 16443613405) (lf 8707709972986590625834) (lf 16443613405) (lf 16443613405))) (node (node (lf 46731190542357) (lf 7379535382582227583000) (lf 46731190542357) (lf 46731190542357)) (node (lf 64325524299827) (lf 819750793988456494) (lf 64325524299827) (lf 64325524299827)) (node (lf 761883) (lf 8560054939110678544396) (lf 761883) (lf 761883)) (lf 3309863)) (node (node (lf 85837127663780156267462668) (lf 5100699676) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35738221977645) (lf 1116992771199598646) (lf 35738221977645) (lf 35738221977645)) (node (lf 6778560549) (lf 8560036929110215540756) (lf 6778560549) (lf 6778560549)) (lf 3359063))) (node (node (node (lf 2483200005) (lf 878296496611885096) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 927828389891932190) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443753096) (lf 90170691575844) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040960209) (lf 8560090981101837107236) (lf 16040960209) (lf 16040960209))) (node (node (lf 9887797121271134789636) (lf 1117009268907638868) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 61027123601455) (lf 837764092583641132) (lf 61027123601455) (lf 61027123601455)) (node (lf 121510330671253) (lf 1062924286098276360) (lf 121510330671253) (lf 121510330671253)) (node (lf 211114286383168) (lf 1062953972912341040) (lf 211114286383168) (lf 211114286383168))) (node (node (lf 1677910023) (lf 1008889885857775640) (lf 1677910023) (lf 1677910023)) (node (lf 12819292339) (lf 7600959373956556062766) (lf 12819292339) (lf 12819292339)) (node (lf 6510321741) (lf 8707709956493916209164) (lf 6510321741) (lf 6510321741)) (lf 3506485)) (node (node (lf 10805829785) (lf 109955995140124) (lf 10805829785) (lf 10805829785)) (node (lf 35738356211743) (lf 954865381221597242) (lf 35738356211743) (lf 35738356211743)) (node (lf 16040927463) (lf 8560136008302017871892) (lf 16040927463) (lf 16040927463)) (lf 3228003))) (node (node (node (lf 2617319431) (lf 900827139535339566) (lf 2617319431) (lf 2617319431)) (node (lf 1053937981860438154) (lf 6715389554328785485864) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 100344827939109294114947084) (lf 950363986388828202) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2007157) (lf 9003074047650059616292) (lf 2007157) (lf 2007157))) (node (node (lf 96217938911371) (lf 6862900447727854010392) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403384938639) (lf 7379535393577343860780) (lf 131403384938639) (lf 131403384938639)) (node (lf 1777815) (lf 9003074032256896827400) (lf 1777815) (lf 1777815)) (node (lf 3178765) (lf 8781505966376422457404) (lf 3178765) (lf 3178765))) (node (node (lf 1261021641035644936) (lf 1008893184392282140) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 136351657033880) (lf 102258876825652) (lf 136351657033880) (lf 136351657033880)) (node (lf 123709823778976) (lf 1071944681774759950) (lf 123709823778976) (lf 123709823778976)) (lf 3440961)) (node (node (lf 95119098552453) (lf 1008919572671741980) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819292319) (lf 927851479636181056) (lf 12819292319) (lf 12819292319)) (node (lf 16712016103) (lf 91270202916902) (lf 16712016103) (lf 16712016103)) (lf 3482023))) (node (node (node (lf 9740205152083657170950) (lf 1116999922186387510) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 59926672416805) (lf 92363272126504) (lf 59926672416805) (lf 59926672416805)) (node (lf 936862535504150670) (lf 7674476113383164837896) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16712130791) (lf 8707718977986822127654) (lf 16712130791) (lf 16712130791))) (node (node (lf 114359947870348) (lf 783709901536215064) (lf 114359947870348) (lf 114359947870348)) (node (lf 32439150206995) (lf 9150485875051465343020) (lf 32439150206995) (lf 32439150206995)) (node (lf 8120901705) (lf 6272631652368769122316) (lf 8120901705) (lf 8120901705)) (lf 3522845)) (node (node (lf 7969714099905612644488) (lf 900814488306286620) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103916399583387) (lf 954876376337989684) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990887) (lf 801728704534691860) (lf 1990887) (lf 1990887)) (lf 3440973)) (node (node (lf 88859811120682653817520134) (lf 774706002426953758) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115941660810297348) (lf 9150512912042392404040) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449960491) (lf 127554087092272) (lf 7449960491) (lf 7449960491)) (lf 878294296514854936))))) (node (node (node (node (node (lf 90117) (lf 878304192119652376) (lf 90117) (lf 90117)) (node (lf 819750800968704134) (lf 783713200071098398) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8412670170696942895236) (lf 1117005965339246668) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15772246187) (lf 1062947379332612146) (lf 15772246187) (lf 15772246187))) (node (node (lf 10268778629) (lf 954870335869190202) (lf 10268778629) (lf 10268778629)) (node (lf 59927477723173) (lf 837761893963087912) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535523156041) (lf 8707529810309797806088) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577781943) (lf 882798990016774186) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812111379) (lf 837753097467363352) (lf 1812111379) (lf 1812111379)) (node (lf 92487031319405306755432466) (lf 8265069181109560524844) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16711885013) (lf 6272640659568023879692) (lf 16711885013) (lf 16711885013)) (lf 3490079)) (node (node (lf 10671579283) (lf 95661001654300) (lf 10671579283) (lf 10671579283)) (node (lf 855787295844221082) (lf 1117015860944044084) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1089999768121016514) (lf 1098966279941685268) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3457359))) (node (node (node (lf 1597579) (lf 123158389325852) (lf 1597579) (lf 1597579)) (node (lf 11342766245) (lf 6863008537417445982238) (lf 11342766245) (lf 11342766245)) (node (lf 99135164195684672269221896) (lf 950350790235832332) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040943823) (lf 8707628904894762926116) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476787339) (lf 1008916280780783688) (lf 11476787339) (lf 11476787339)) (node (lf 1062952877763674252) (lf 9150593959243499175976) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1728595) (lf 8560036922513145774088) (lf 1728595) (lf 1728595)) (node (lf 16376496316) (lf 8707908131370195288106) (lf 16376496316) (lf 16376496316))) (node (node (lf 83418980840616371656237060) (lf 9150422813661565763608) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 64325524299813) (lf 837765193303277614) (lf 64325524299813) (lf 64325524299813)) (node (lf 1007643) (lf 855760899175481356) (lf 1007643) (lf 1007643)) (lf 3326251)) (node (node (lf 10551960982613777399822) (lf 100059853537308) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11658630518499585720364) (lf 1008906378532192310) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 16443613413) (lf 846758097833033748) (lf 16443613413) (lf 16443613413)) (lf 3539291))) (node (node (node (lf 11074084997) (lf 107213926858796) (lf 11074084997) (lf 11074084997)) (node (lf 90068884532267570048622626) (lf 8265042151815214858270) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 15772246155) (lf 107762877620292) (lf 15772246155) (lf 15772246155)) (node (lf 130857723298000) (lf 8560136017098110894116) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 25840603750411) (lf 783709901133414424) (lf 25840603750411) (lf 25840603750411)) (node (lf 61027123585067) (lf 954857684640104492) (lf 61027123585067) (lf 61027123585067)) (node (lf 9002984002601856041108) (lf 8560136001704948105224) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227907) (lf 1062963868517138480) (lf 3227907) (lf 3227907))) (node (node (lf 3691241495) (lf 9150539907251877609496) (lf 3691241495) (lf 3691241495)) (node (lf 12819292311) (lf 1116988373153185838) (lf 12819292311) (lf 12819292311)) (node (lf 15101305045) (lf 7674728317161321299980) (lf 15101305045) (lf 15101305045)) (lf 3506487)) (node (node (lf 303139) (lf 136347495432220) (lf 303139) (lf 303139)) (node (lf 34638307647519) (lf 9150485882748046737466) (lf 34638307647519) (lf 34638307647519)) (node (lf 16040911015) (lf 8707745989688981749780) (lf 16040911015) (lf 16040911015)) (lf 3228009))) (node (node (node (lf 13355835527) (lf 4496818228) (lf 13355835527) (lf 13355835527)) (node (lf 33538393350187) (lf 7600833269868454576168) (lf 33538393350187) (lf 33538393350187)) (node (lf 100948774286038799349235726) (lf 1071972721200316458) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13724904574675183108148) (lf 936839987327270950) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10805698701) (lf 6420241640352802766872) (lf 10805698701) (lf 10805698701)) (node (lf 35737416622125) (lf 9150422824656682041388) (lf 35737416622125) (lf 35737416622125)) (node (lf 1630359) (lf 666609713886167052) (lf 1630359) (lf 1630359)) (node (lf 3178773) (lf 8707800054874742849596) (lf 3178773) (lf 3178773))) (node (node (lf 1261056275853246472) (lf 837761893560287260) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 34638710399019) (lf 5100798004) (lf 34638710399019) (lf 34638710399019)) (node (lf 827459) (lf 882783596853985294) (lf 827459) (lf 827459)) (lf 3195205)) (node (node (lf 125355869667493) (lf 6346436652957855711262) (lf 125355869667493) (lf 125355869667493)) (node (lf 4362592305) (lf 116553870311488) (lf 4362592305) (lf 4362592305)) (node (lf 15638241449) (lf 801734202898137130) (lf 15638241449) (lf 15638241449)) (lf 3252619)))) (node (node (node (node (lf 548871) (lf 927848735823216664) (lf 548871) (lf 548871)) (node (lf 1035927981531652230) (lf 7822203200455068467230) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13893181639) (lf 8265096221399022469198) (lf 13893181639) (lf 13893181639)) (node (lf 1639370194860933164) (lf 1044949473497514064) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 13490266249) (lf 1116999922454822970) (lf 13490266249) (lf 13490266249)) (node (lf 95119232770189) (lf 8264979106917989695528) (lf 95119232770189) (lf 95119232770189)) (node (lf 1513254010252525640) (lf 936836692550746120) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 16712130805) (lf 1071950177184907306) (lf 16712130805) (lf 16712130805))) (node (node (lf 12013707411) (lf 927825091356950552) (lf 12013707411) (lf 12013707411)) (node (lf 102266796662930) (lf 9150593961442522431532) (lf 102266796662930) (lf 102266796662930)) (node (lf 15101272217) (lf 8707610877302113878028) (lf 15101272217) (lf 15101272217)) (lf 3227941)) (node (node (lf 12550627467) (lf 927837185984806940) (lf 12550627467) (lf 12550627467)) (node (lf 1548349) (lf 8264979114614571089974) (lf 1548349) (lf 1548349)) (node (lf 7047258181) (lf 6936714443421567451156) (lf 7047258181) (lf 7047258181)) (lf 3342673))) (node (node (node (lf 872488965) (lf 107212987432990) (lf 872488965) (lf 872488965)) (node (lf 15637749927) (lf 9150404802561591132190) (lf 15637749927) (lf 15637749927)) (node (lf 128107668906181) (lf 950363984375562252) (lf 128107668906181) (lf 128107668906181)) (node (lf 1958095) (lf 855774093315014692) (lf 1958095) (lf 1958095))) (node (node (lf 7453250302387237781643) (lf 123158389325900) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34637904994347) (lf 783720897457799212) (lf 34637904994347) (lf 34637904994347)) (node (lf 1990867) (lf 7674611221371986198536) (lf 1990867) (lf 1990867)) (node (lf 16577847487) (lf 1062947375842476080) (lf 16577847487) (lf 16577847487))) (node (node (lf 954846693886673028) (lf 954846689523925016) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11363716799950764670996) (lf 900815587818078254) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1810587) (lf 1062926485121531916) (lf 1810587) (lf 1810587)) (lf 3260721)) (node (node (lf 105014166282383) (lf 1008906378532012060) (lf 105014166282383) (lf 105014166282383)) (node (lf 12685107373) (lf 9150512902146787754038) (lf 12685107373) (lf 12685107373)) (node (lf 16443547813) (lf 1044916484390125588) (lf 16443547813) (lf 16443547813)) (lf 3440993))) (node (node (node (lf 13221601413) (lf 94563100622883) (lf 13221601413) (lf 13221601413)) (node (lf 96218878664843) (lf 7822347315643144585246) (lf 96218878664843) (lf 96218878664843)) (node (lf 44535388872717) (lf 950362886474530852) (lf 44535388872717) (lf 44535388872717)) (node (lf 1990771) (lf 7674728330355460833316) (lf 1990771) (lf 1990771))) (node (node (lf 10671480971) (lf 900803493189877784) (lf 10671480971) (lf 10671480971)) (node (lf 96218744414351) (lf 7379517379178834346028) (lf 96218744414351) (lf 96218744414351)) (node (lf 729111) (lf 8707718961494147710984) (lf 729111) (lf 729111)) (node (lf 3350935) (lf 7231979458684443410482) (lf 3350935) (lf 3350935))) (node (node (lf 10268893319) (lf 783713199668314140) (lf 10268893319) (lf 10268893319)) (node (lf 12282306713) (lf 9150539919346505515054) (lf 12282306713) (lf 12282306713)) (node (lf 778319) (lf 8707908114877520871436) (lf 778319) (lf 778319)) (lf 3178813)) (node (node (lf 1351717) (lf 1008916274136809500) (lf 1351717) (lf 1351717)) (node (lf 105015911309471) (lf 7822347331036307374138) (lf 105015911309471) (lf 105015911309471)) (node (lf 1908841) (lf 90170691289124) (lf 1908841) (lf 1908841)) (lf 3195245))) (node (node (node (lf 1122313) (lf 123158389325876) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 783718697629237288) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912858300615) (lf 127557509644336) (lf 114912858300615) (lf 114912858300615)) (node (lf 16712114389) (lf 8560090982201348735014) (lf 16712114389) (lf 16712114389))) (node (node (lf 14027071631) (lf 774702703086764056) (lf 14027071631) (lf 14027071631)) (node (lf 1369121227842879528) (lf 954857684640202796) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 6510288981) (lf 8559955859918876213260) (lf 6510288981) (lf 6510288981)) (node (lf 3408153) (lf 8707908142365311565886) (lf 3408153) (lf 3408153))) (node (node (lf 88520954912905) (lf 1008898681950502940) (lf 88520954912905) (lf 88520954912905)) (node (lf 94905178124558541550665770) (lf 136347495432244) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 876611) (lf 8560136005003482988558) (lf 876611) (lf 876611)) (lf 3375433)) (node (node (lf 1368103) (lf 9150341752166807830558) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 1008919572671742016) (lf 1614019) (lf 1614019)) (node (lf 16712016041) (lf 1062942981286101034) (lf 16712016041) (lf 16712016041)) (lf 3187075)))) (node (node (node (node (lf 1106053) (lf 107212987154460) (lf 1106053) (lf 1106053)) (node (lf 57727112241189) (lf 837756396002246686) (lf 57727112241189) (lf 57727112241189)) (node (lf 8486430125394151096454) (lf 116009886015530) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726061) (lf 6936723459416915230756) (lf 15906726061) (lf 15906726061))) (node (node (lf 1006739467) (lf 116553870213155) (lf 1006739467) (lf 1006739467)) (node (lf 130303739125901) (lf 927833887450071080) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027448521) (lf 6936714436824497684488) (lf 14027448521) (lf 14027448521)) (node (lf 16712016089) (lf 7231970447087142141994) (lf 16712016089) (lf 16712016089))) (node (node (lf 1220629) (lf 819738699360550936) (lf 1220629) (lf 1220629)) (node (lf 1089973376620322962) (lf 1008901980485484590) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 761939) (lf 6936741460621285212172) (lf 761939) (lf 761939)) (lf 3162407)) (node (node (lf 10478164980977407000588) (lf 102258474123292) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 33539064504365) (lf 927841584031465526) (lf 33539064504365) (lf 33539064504365)) (node (lf 7315693605) (lf 8707601874500905631764) (lf 7315693605) (lf 7315693605)) (lf 3473749))) (node (node (node (lf 1409392645) (lf 954870333990141982) (lf 1409392645) (lf 1409392645)) (node (lf 128104447385737) (lf 9150422816960100646942) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560226109437932765320) (lf 116009215361044) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943791) (lf 1098968476816900132) (lf 16040943791) (lf 16040943791))) (node (node (lf 42334217805837) (lf 1117005965339246627) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941189316623) (lf 7822203208151649861676) (lf 26941189316623) (lf 26941189316623)) (node (lf 102762974726248130400632900) (lf 882780298319101960) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16510730430) (lf 1044938474622779440) (lf 16510730430) (lf 16510730430))) (node (node (lf 116558434312324) (lf 8265042148516679974936) (lf 116558434312324) (lf 116558434312324)) (node (lf 11437512784544503578662) (lf 1008901980485582894) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 120960373571738) (lf 7231970430594467725324) (lf 120960373571738) (lf 120960373571738)) (lf 3227955)) (node (node (lf 855771900802187406) (lf 954865381221548060) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 35738356244527) (lf 900822184887844922) (lf 35738356244527) (lf 35738356244527)) (node (lf 7047274567) (lf 7674647256766074994708) (lf 7047274567) (lf 7047274567)) (lf 3539297))) (node (node (node (lf 7231862348606289805445) (lf 1116999921515298860) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 129205167055019) (lf 9150593953745941037086) (lf 129205167055019) (lf 129205167055019)) (node (lf 100344827939109294114947140) (lf 116009885630506) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16443662515) (lf 9002947946860493013028) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745353871) (lf 1116976278524887064) (lf 11745353871) (lf 11745353871)) (node (lf 131403384971407) (lf 8264961094718503436332) (lf 131403384971407) (lf 131403384971407)) (node (lf 1777875) (lf 8707800026287440527368) (lf 1777875) (lf 1777875)) (node (lf 3227913) (lf 9002947954557074407474) (lf 3227913) (lf 3227913))) (node (node (lf 12282224791) (lf 86866519113756) (lf 12282224791) (lf 12282224791)) (node (lf 12215189656) (lf 927841584031383604) (lf 12215189656) (lf 12215189656)) (node (lf 123709823844560) (lf 747685508603494414) (lf 123709823844560) (lf 123709823844560)) (lf 3350935)) (node (node (lf 88255274378863047984037892) (lf 123151745384476) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819325087) (lf 9150539925943575281722) (lf 12819325087) (lf 12819325087)) (node (lf 13282128667113555558440) (lf 1062939682751217700) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3162479))) (node (node (node (lf 9740205143286557491204) (lf 927848737836482614) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 59926403964941) (lf 7822203205952626606120) (lf 59926403964941) (lf 59926403964941)) (node (lf 131405532717199) (lf 630578717843881992) (lf 131405532717199) (lf 131405532717199)) (node (lf 8121147447) (lf 8560136018197622521894) (lf 8121147447) (lf 8121147447))) (node (node (lf 14027071625) (lf 7822194189957278826520) (lf 14027071625) (lf 14027071625)) (node (lf 1466419) (lf 7600959372857044434988) (lf 1466419) (lf 1466419)) (node (lf 6510288969) (lf 87970325856268) (lf 6510288969) (lf 6510288969)) (lf 3375389)) (node (node (lf 10805780617) (lf 819749693805658140) (lf 10805780617) (lf 10805780617)) (node (lf 105016045559979) (lf 116553870311476) (lf 105016045559979) (lf 105016045559979)) (node (lf 1990885) (lf 747685509006147604) (lf 1990885) (lf 1990885)) (lf 3539273)) (node (node (lf 88858040197222780681601030) (lf 6862963501421172195358) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 46734412161093) (lf 1117015860944044096) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925227) (lf 104464342564912) (lf 1925227) (lf 1925227)) (lf 3277185)))) (node (node (node (node (lf 1138823) (lf 107214866432028) (lf 1138823) (lf 1138823)) (node (lf 26940786647049) (lf 927828389891833886) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535120437257) (lf 936823494854443016) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676909) (lf 765702099828031524) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403029131) (lf 136352529055808) (lf 10403029131) (lf 10403029131)) (node (lf 130304812884109) (lf 7822320299542938452008) (lf 130304812884109) (lf 130304812884109)) (node (lf 15101206729) (lf 8707601867903835865096) (lf 15101206729) (lf 15101206729)) (node (lf 16443613373) (lf 7674728333653995716650) (lf 16443613373) (lf 16443613373))) (node (node (lf 46732801155093) (lf 837753098675372056) (lf 46732801155093) (lf 46732801155093)) (node (lf 29140480991253) (lf 8264961095818015064110) (lf 29140480991253) (lf 29140480991253)) (node (lf 680011) (lf 8707628891700623392780) (lf 680011) (lf 680011)) (lf 3326247)) (node (node (lf 10478164998020038557708) (lf 113254932578332) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 35738221977629) (lf 7822320307239519846454) (lf 35738221977629) (lf 35738221977629)) (node (lf 15906709733) (lf 8707610881700160389140) (lf 15906709733) (lf 15906709733)) (lf 3424599))) (node (node (node (lf 4630683653) (lf 107213658521640) (lf 4630683653) (lf 4630683653)) (node (lf 32438747504683) (lf 954849988058808350) (lf 32438747504683) (lf 32438747504683)) (node (lf 1663051) (lf 116009483894820) (lf 1663051) (lf 1663051)) (node (lf 16040927441) (lf 8707664933691781955620) (lf 16040927441) (lf 16040927441))) (node (node (lf 11610988683) (lf 1117015865977405536) (lf 11610988683) (lf 11610988683)) (node (lf 61026184060943) (lf 94562295382060) (lf 61026184060943) (lf 61026184060943)) (node (lf 134704470204565) (lf 7674647250169005228040) (lf 134704470204565) (lf 134704470204565)) (node (lf 3162371) (lf 936856480001851440) (lf 3162371) (lf 3162371))) (node (node (lf 3691192343) (lf 1116976278525280280) (lf 3691192343) (lf 3691192343)) (node (lf 12282388647) (lf 7822320302841473335342) (lf 12282388647) (lf 12282388647)) (node (lf 6510321693) (lf 7231979437793722482700) (lf 6510321693) (lf 6510321693)) (lf 3522869)) (node (node (lf 123705863954585) (lf 5100797980) (lf 123705863954585) (lf 123705863954585)) (node (lf 35738356146207) (lf 1008908577555349562) (lf 35738356146207) (lf 35738356146207)) (node (lf 16577798375) (lf 8707709960891962720276) (lf 16577798375) (lf 16577798375)) (lf 3309923))) (node (node (node (lf 2617368583) (lf 107214061273134) (lf 2617368583) (lf 2617368583)) (node (lf 1053944578930204810) (lf 6862963506918730334248) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 100344827939109294114897932) (lf 950367284923760682) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66528306159669) (lf 765703199339659302) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 96217938911367) (lf 7822131139562495524888) (lf 96217938911367) (lf 96217938911367)) (node (lf 131404458745999) (lf 837764093791649836) (lf 131404458745999) (lf 131404458745999)) (node (lf 1728711) (lf 720657313635139596) (lf 1728711) (lf 1728711)) (node (lf 3195149) (lf 7674728343549600366652) (lf 3195149) (lf 3195149))) (node (node (lf 10330573011789929414664) (lf 1116979577059786780) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 136351657033880) (lf 954865381221548084) (lf 136351657033880) (lf 136351657033880)) (node (lf 123709555343520) (lf 6936714440123032567822) (lf 123709555343520) (lf 123709555343520)) (lf 3506497)) (node (node (lf 125905692598437) (lf 1117005965339246620) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819226783) (lf 954873077803057216) (lf 12819226783) (lf 12819226783)) (node (lf 15638257833) (lf 846768000148668454) (lf 15638257833) (lf 15638257833)) (lf 3178869))) (node (node (node (lf 9740205152083657170948) (lf 107214866481210) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 33538393350157) (lf 92364077432872) (lf 33538393350157) (lf 33538393350157)) (node (lf 1071971074416656526) (lf 8707493781512778776584) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16712130743) (lf 9003056034351061729318) (lf 16712130743) (lf 16712130743))) (node (node (lf 114359947870344) (lf 783709902341521432) (lf 114359947870344) (lf 114359947870344)) (node (lf 63225878454323) (lf 927836086473424940) (lf 63225878454323) (lf 63225878454323)) (node (lf 5973286937) (lf 738667307924226060) (lf 5973286937) (lf 5973286937)) (lf 3359007)) (node (node (lf 1269787) (lf 94563100622876) (lf 1269787) (lf 1269787)) (node (lf 105015911276715) (lf 1008919572671742004) (lf 105015911276715) (lf 105015911276715)) (node (lf 1892547) (lf 846764700808478740) (lf 1892547) (lf 1892547)) (lf 3457357)) (node (node (lf 100617059377319) (lf 7600833264370896437278) (lf 100617059377319) (lf 100617059377319)) (node (lf 97926681115943859833552900) (lf 8265096218100487585864) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040960235) (lf 129753110380592) (lf 16040960235) (lf 16040960235)) (lf 878296495538143256))))) (node (node (node (node (node (lf 155653) (lf 107212584779800) (lf 155653) (lf 155653)) (node (lf 1035927981531660455) (lf 6715398556030482104350) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1026937276495052932) (lf 1008922871206674508) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1071986469458493610) (lf 1098976176351641650) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 11342520453) (lf 1008908577555300387) (lf 11342520453) (lf 11342520453)) (node (lf 59926403915789) (lf 7379535391378320605224) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750412365) (lf 765699906710355976) (lf 53331750412365) (lf 53331750412365)) (node (lf 2039929) (lf 936842186350526506) (lf 2039929) (lf 2039929))) (node (node (lf 3422724115) (lf 83567179104280) (lf 3422724115) (lf 3422724115)) (node (lf 92487031319406406267060242) (lf 9150512896649229615148) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 14564368537) (lf 747674507178983436) (lf 14564368537) (lf 14564368537)) (lf 3522847)) (node (node (lf 10671579275) (lf 95661806960668) (lf 10671579275) (lf 10671579275)) (node (lf 855787295844155546) (lf 837769590544482358) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1876069) (lf 6125057704176870785044) (lf 1876069) (lf 1876069)) (lf 3539279))) (node (node (node (lf 1597587) (lf 136352529055772) (lf 1597587) (lf 1597587)) (node (lf 92919941079177) (lf 819741997895434270) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135754527527676485877768) (lf 950352989259120652) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040943791) (lf 9002776810074652622884) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624270987) (lf 1117002671837872200) (lf 13624270987) (lf 13624270987)) (node (lf 1062952877763625100) (lf 783720896652492844) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 696403) (lf 765686706665242632) (lf 696403) (lf 696403)) (node (lf 16376365244) (lf 9003074050948594499626) (lf 16376365244) (lf 16376365244))) (node (node (lf 117108257235091) (lf 900803493190172696) (lf 117108257235091) (lf 117108257235091)) (node (lf 64325524299797) (lf 7600896323561772761134) (lf 64325524299797) (lf 64325524299797)) (node (lf 104576584825608356753915930) (lf 882782497342357516) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3178801)) (node (node (lf 10551960982613777367054) (lf 900819985864507420) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 11658630518499585654812) (lf 1116992771199696950) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 15906676933) (lf 855765297221992468) (lf 15906676933) (lf 15906676933)) (lf 3318163))) (node (node (node (lf 13221568645) (lf 878301994438541356) (lf 13221568645) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 9150485867354883948574) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1053955576127045770) (lf 127554087092307) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15973843152) (lf 8707709969688055742500) (lf 15973843152) (lf 15973843152))) (node (node (lf 43432789794827) (lf 83566373601304) (lf 43432789794827) (lf 43432789794827)) (node (lf 61026049810447) (lf 1008900880973856812) (lf 61026049810447) (lf 61026049810447)) (node (lf 9003002017000365523092) (lf 8707709954294892953608) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3252619) (lf 1062977062656868400) (lf 3252619) (lf 3252619))) (node (node (lf 3691175943) (lf 9150593950447406153752) (lf 3691175943) (lf 3691175943)) (node (lf 16577454263) (lf 7822347324439237607470) (lf 16577454263) (lf 16577454263)) (node (lf 1843421) (lf 8707745985290935238668) (lf 1843421) (lf 1843421)) (lf 3359035)) (node (node (lf 319523) (lf 109956263641116) (lf 319523) (lf 319523)) (node (lf 11732417495893935570990) (lf 954865381221695546) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 16577781927) (lf 9002947938064399990804) (lf 16577781927) (lf 16577781927)) (lf 3309929))) (node (node (node (lf 11208417415) (lf 13086752820) (lf 11208417415) (lf 11208417415)) (node (lf 26941055131661) (lf 7822194198753371848744) (lf 26941055131661) (lf 26941055131661)) (node (lf 100949364644900102929465358) (lf 1098994318964588586) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16712114419) (lf 1044926379994775590) (lf 16712114419) (lf 16712114419))) (node (node (lf 14026924173) (lf 774702702281457688) (lf 14026924173) (lf 14026924173)) (node (lf 35737416622121) (lf 900814488306450476) (lf 35737416622121) (lf 35737416622121)) (node (lf 2023575) (lf 6567707499954620760076) (lf 2023575) (lf 2023575)) (node (lf 3227925) (lf 8707908141265799938108) (lf 3227925) (lf 3227925))) (node (node (lf 10268893333) (lf 92363272028188) (lf 10268893333) (lf 10268893333)) (node (lf 33539064487979) (lf 113254932676660) (lf 33539064487979) (lf 33539064487979)) (node (lf 876647) (lf 1098956382188994574) (lf 876647) (lf 876647)) (lf 3227973)) (node (node (lf 1026915284316102788) (lf 756691602306826270) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 4362575921) (lf 123151745384512) (lf 4362575921) (lf 4362575921)) (node (lf 136904835899561) (lf 846770199171924010) (lf 136904835899561) (lf 136904835899561)) (lf 3408249)))) (node (node (node (node (lf 155659) (lf 954870333587488792) (lf 155659) (lf 155659)) (node (lf 1384489) (lf 8264925058224903012382) (lf 1384489) (lf 1384489)) (node (lf 15503794375) (lf 9150539936938691559502) (lf 15503794375) (lf 15503794375)) (node (lf 13429720636300764741676) (lf 1099008062188847212) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 110512261243017) (lf 109964249595968) (lf 110512261243017) (lf 110512261243017)) (node (lf 130303739125925) (lf 9150422822457658785832) (lf 130303739125925) (lf 130303739125925)) (node (lf 1513262256791076936) (lf 6125057697579801018376) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 136905641238745) (lf 1098971775351783466) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12013723795) (lf 1008889885857579032) (lf 12013723795) (lf 12013723795)) (node (lf 133053390700723) (lf 837765192095268910) (lf 133053390700723) (lf 133053390700723)) (node (lf 16711885001) (lf 9002758782482003574796) (lf 16711885001) (lf 16711885001)) (lf 3260709)) (node (node (lf 837756402512576650) (lf 954858784151683100) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 35738222026805) (lf 9150422830154240180278) (lf 35738222026805) (lf 35738222026805)) (node (lf 7047258149) (lf 7010501419716539875348) (lf 7047258149) (lf 7047258149)) (lf 3375445))) (node (node (node (lf 1409359877) (lf 900827138461597726) (lf 1409359877) (lf 1409359877)) (node (lf 128104447402121) (lf 837756396404949022) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595131529) (lf 950367282910494732) (lf 128106595131529) (lf 128106595131529)) (node (lf 1958063) (lf 936838887815643172) (lf 1958063) (lf 1958063))) (node (node (lf 1155085) (lf 136352529055820) (lf 1155085) (lf 1155085)) (node (lf 26941189349391) (lf 7379481350381815316524) (lf 26941189349391) (lf 26941189349391)) (node (lf 1728659) (lf 8560054936911655288840) (lf 1728659) (lf 1728659)) (node (lf 2015470) (lf 1098976173398310960) (lf 2015470) (lf 2015470))) (node (node (lf 116558434312338) (lf 1008889885857677336) (lf 116558434312338) (lf 116558434312338)) (node (lf 1499191) (lf 95662612414510) (lf 1499191) (lf 1499191)) (node (lf 1728715) (lf 1098955282677366796) (lf 1728715) (lf 1728715)) (lf 3309873)) (node (node (lf 105014032031887) (lf 1116992771199516700) (lf 105014032031887) (lf 105014032031887)) (node (lf 12685099180) (lf 8265096208204882935862) (lf 12685099180) (lf 12685099180)) (node (lf 15369543845) (lf 1062930883168043028) (lf 15369543845) (lf 15369543845)) (lf 3473761))) (node (node (node (lf 11074183301) (lf 94563100811308) (lf 11074183301) (lf 11074183301)) (node (lf 129204361732267) (lf 9150512888952648220702) (lf 129204361732267) (lf 129204361732267)) (node (lf 59928820162573) (lf 1062965521542905892) (lf 59928820162573) (lf 59928820162573)) (node (lf 8255348851) (lf 8560172045895129923620) (lf 8255348851) (lf 8255348851))) (node (node (lf 11745222795) (lf 83567984214040) (lf 11745222795) (lf 11745222795)) (node (lf 131403384971431) (lf 819749695282135084) (lf 131403384971431) (lf 131403384971431)) (node (lf 581655) (lf 7674728314962298044424) (lf 581655) (lf 581655)) (node (lf 3547567) (lf 8707718984583891894322) (lf 3547567) (lf 3547567))) (node (node (lf 12282175639) (lf 86864908501020) (lf 12282175639) (lf 12282175639)) (node (lf 16711606441) (lf 9150593962542034059310) (lf 16711606441) (lf 16711606441)) (node (lf 778271) (lf 9003056020057410568204) (lf 778271) (lf 778271)) (lf 3195197)) (node (node (lf 55528894308389) (lf 1117002666804314140) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819325111) (lf 8265069188806141919290) (lf 12819325111) (lf 12819325111)) (node (lf 66527500738633) (lf 801730904363253796) (lf 66527500738633) (lf 66527500738633)) (lf 3244397))) (node (node (node (lf 40133852209157) (lf 136352529055796) (lf 40133852209157) (lf 40133852209157)) (node (lf 59926403964965) (lf 783718698434543656) (lf 59926403964965) (lf 59926403964965)) (node (lf 131405666967755) (lf 5460866824533992112136) (lf 131405666967755) (lf 131405666967755)) (node (lf 16443547861) (lf 8707664934791293583398) (lf 16443547861) (lf 16443547861))) (node (node (lf 10805682313) (lf 7379472332187444281368) (lf 10805682313) (lf 10805682313)) (node (lf 1369129474381430828) (lf 1008900880973955116) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 5973385289) (lf 8707529812508821061644) (lf 5973385289) (lf 5973385289)) (node (lf 3424537) (lf 9003074061943710777406) (lf 3424537) (lf 3424537))) (node (node (lf 10805780629) (lf 1116985074618007580) (lf 10805780629) (lf 10805780629)) (node (lf 94905178124558541550665754) (lf 954873077803057204) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 106994141370981130044981282) (lf 8707709957593427836942) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408201)) (node (node (lf 30239724216359) (lf 6420241643651337650206) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630403) (lf 1117005965339246656) (lf 1630403) (lf 1630403)) (node (lf 15638012073) (lf 1098971778305130538) (lf 15638012073) (lf 15638012073)) (lf 3219847)))) (node (node (node (node (lf 1138821) (lf 107213926793244) (lf 1138821) (lf 1138821)) (node (lf 26940786663433) (lf 86865713987614) (lf 26940786663433) (lf 26940786663433)) (node (lf 1646665) (lf 950336496316022792) (lf 1646665) (lf 1646665)) (node (lf 1941733) (lf 7674593222366639472676) (lf 1941733) (lf 1941733))) (node (node (lf 2885787659) (lf 116553870237760) (lf 2885787659) (lf 2885787659)) (node (lf 103915460010125) (lf 954855485616947240) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101206735) (lf 7231862342004387381256) (lf 15101206735) (lf 15101206735)) (node (lf 1121531563521933528) (lf 7674692304856976687146) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 46731190509587) (lf 8264961083723387158552) (lf 46731190509587) (lf 46731190509587)) (node (lf 33538661834789) (lf 1116988373152989230) (lf 33538661834789) (lf 33538661834789)) (node (lf 761931) (lf 7010528436916257636364) (lf 761931) (lf 761931)) (lf 3211559)) (node (node (lf 10478164998020038606868) (lf 4295393308) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 33539064504349) (lf 954863182198341686) (lf 33539064504349) (lf 33539064504349)) (node (lf 7852564549) (lf 747678905225494548) (lf 7852564549) (lf 7852564549)) (lf 3490133))) (node (node (node (lf 2483134469) (lf 1008913529518686238) (lf 2483134469) (lf 2483134469)) (node (lf 15637749897) (lf 900806791725056030) (lf 15637749897) (lf 15637749897)) (node (lf 8560262138234951729288) (lf 950352989795991572) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040714415) (lf 7010564478907416199204) (lf 16040714415) (lf 16040714415))) (node (node (lf 9887797121270128132100) (lf 1117005970372755534) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 61026184060967) (lf 8264925065921484406828) (lf 61026184060967) (lf 61026184060967)) (node (lf 102762089264516544363790356) (lf 936823494652854280) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16510730430) (lf 1062952873400696880) (lf 16510730430) (lf 16510730430))) (node (node (lf 1237015) (lf 9150485864056349065240) (lf 1237015) (lf 1237015)) (node (lf 11437512784544503578646) (lf 1116988373153087534) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1810525) (lf 7674692288364302270476) (lf 1810525) (lf 1810525)) (lf 3391797)) (node (node (lf 855771900802154638) (lf 1008908577555300380) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 35738356244511) (lf 102259682181178) (lf 35738356244511) (lf 35738356244511)) (node (lf 7047274535) (lf 7231970434992514236436) (lf 7047274535) (lf 7047274535)) (lf 3162467))) (node (node (node (lf 1105927) (lf 95662008336430) (lf 1105927) (lf 1105927)) (node (lf 837765199746654346) (lf 6420241649148895789096) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 100344237589254090412032012) (lf 950357389318963242) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577880243) (lf 8707908128071660404772) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892837519) (lf 6346391613663047041048) (lf 13892837519) (lf 13892837519)) (node (lf 105015105872015) (lf 9150404810258172526636) (lf 105015105872015) (lf 105015105872015)) (node (lf 1777863) (lf 8781587002582412951560) (lf 1777863) (lf 1777863)) (node (lf 3293449) (lf 8707908135768241799218) (lf 3293449) (lf 3293449))) (node (node (lf 6715326495144419672198) (lf 927828389891653660) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16644489384) (lf 1008906378532012084) (lf 16644489384) (lf 16644489384)) (node (lf 1013430876934635680) (lf 87970460073998) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3375425)) (node (node (lf 88255274414891845003001860) (lf 136347495530524) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 105015642808479) (lf 9150593969139103825978) (lf 105015642808479) (lf 105015642808479)) (node (lf 13282196222757367775272) (lf 1098968479770247204) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3211631))) (node (node (node (lf 9740205152082650513412) (lf 954870335600754742) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 33538393350181) (lf 8264925063722461151272) (lf 33538393350181) (lf 33538393350181)) (node (lf 131405532684431) (lf 6936606350433440595976) (lf 131405532684431) (lf 131405532684431)) (node (lf 16712130803) (lf 8707709970787567370278) (lf 16712130803) (lf 16712130803))) (node (node (lf 87970460827784) (lf 8264916047727113371672) (lf 87970460827784) (lf 87970460827784)) (node (lf 32439284441139) (lf 7822320301741961707564) (lf 32439284441139) (lf 32439284441139)) (node (lf 8120967257) (lf 846764700271607820) (lf 8120967257) (lf 8120967257)) (lf 3391773)) (node (node (lf 14563942553) (lf 837764092583575580) (lf 14563942553) (lf 14563942553)) (node (lf 105016045559963) (lf 123151745384500) (lf 105016045559963) (lf 105016045559963)) (node (lf 1876163) (lf 765699907515662356) (lf 1876163) (lf 1876163)) (lf 3375437)) (node (node (lf 88859811120685952419553314) (lf 774706001621647390) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 46734412128261) (lf 954873077803089992) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449976939) (lf 107762877497392) (lf 7449976939) (lf 7449976939)) (lf 107212584484888)))) (node (node (node (node (lf 1204359) (lf 13086752796) (lf 1204359) (lf 1204359)) (node (lf 57727649128485) (lf 954849988058710046) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259970569) (lf 950373879711924232) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 6567806592340562624548) (lf 1957999) (lf 1957999))) (node (node (lf 11476770955) (lf 109964249628744) (lf 11476770955) (lf 11476770955)) (node (lf 846771849111306380) (lf 954855485617045544) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15101206729) (lf 747672308155727880) (lf 15101206729) (lf 15101206729)) (node (lf 16443482301) (lf 8560172049193664806954) (lf 16443482301) (lf 16443482301))) (node (node (lf 46731190509573) (lf 7600896311467144855576) (lf 46731190509573) (lf 46731190509573)) (node (lf 64324987412517) (lf 9150404811357684154414) (lf 64324987412517) (lf 64324987412517)) (node (lf 679963) (lf 9002776796880513089548) (lf 679963) (lf 679963)) (lf 3162411)) (node (node (lf 1302559) (lf 116553870114844) (lf 1302559) (lf 1302559)) (node (lf 35738221912093) (lf 8265042165009354391606) (lf 35738221912093) (lf 35738221912093)) (node (lf 16443580645) (lf 765693303735009300) (lf 16443580645) (lf 16443580645)) (lf 3539287))) (node (node (node (lf 4630814725) (lf 1008913530189774888) (lf 4630814725) (lf 4630814725)) (node (lf 58827026571307) (lf 1008893184392560670) (lf 58827026571307) (lf 58827026571307)) (node (lf 5302231115) (lf 116009886548010) (lf 5302231115) (lf 5302231115)) (node (lf 15906709713) (lf 7010609514903689986084) (lf 15906709713) (lf 15906709713))) (node (node (lf 11610988677) (lf 711652306021744664) (lf 11610988677) (lf 11610988677)) (node (lf 34637770743847) (lf 900814488306352172) (lf 34637770743847) (lf 34637770743847)) (node (lf 9003002018649834406084) (lf 8707664918298619166728) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3187075) (lf 1044942872669356080) (lf 3187075) (lf 3187075))) (node (node (lf 2080563219) (lf 7822347312344609701912) (lf 2080563219) (lf 2080563219)) (node (lf 12282388631) (lf 8265042160611307880494) (lf 12282388631) (lf 12282388631)) (node (lf 6241820749) (lf 8560145011103226118156) (lf 6241820749) (lf 6241820749)) (lf 3359031)) (node (node (lf 15100813471) (lf 113254932676636) (lf 15100813471) (lf 15100813471)) (node (lf 34638576148527) (lf 1116994970222854202) (lf 34638576148527) (lf 34638576148527)) (node (lf 15638257863) (lf 8707718968091217477652) (lf 15638257863) (lf 15638257863)) (lf 3342691))) (node (node (node (lf 9597689991) (lf 1008913530592428078) (lf 9597689991) (lf 9597689991)) (node (lf 1053944579064422538) (lf 774711499179786280) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1695823) (lf 950373881993625642) (lf 1695823) (lf 1695823)) (node (lf 66528306044981) (lf 6936741474914936373286) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 113811198828687) (lf 8264852997332330070040) (lf 113811198828687) (lf 113811198828687)) (node (lf 1071952929991475342) (lf 7600896322462261133356) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 2023635) (lf 6051198665889813790732) (lf 2023635) (lf 2023635)) (node (lf 3244301) (lf 8560172059089269456956) (lf 3244301) (lf 3244301))) (node (node (lf 1261056275853262868) (lf 774711497837576220) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 16644374680) (lf 1008908577555300404) (lf 16644374680) (lf 16644374680)) (node (lf 843877) (lf 6936723447322287325198) (lf 843877) (lf 843877)) (lf 3522881)) (node (node (lf 125905424130181) (lf 1008922871206674460) (lf 125905424130181) (lf 125905424130181)) (node (lf 860289795624386718) (lf 1008916274136809536) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 136904835915945) (lf 936839992696242214) (lf 136904835915945) (lf 136904835915945)) (lf 3228021))) (node (node (node (lf 10268778631) (lf 900827140340645946) (lf 10268778631) (lf 10268778631)) (node (lf 59927477755949) (lf 954855485616848936) (lf 59927477755949) (lf 59927477755949)) (node (lf 1071971074416623758) (lf 6936615357632695353352) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2023667) (lf 9003074048749571244070) (lf 2023667) (lf 2023667))) (node (node (lf 114359947853960) (lf 7822203197156533583896) (lf 114359947853960) (lf 114359947853960)) (node (lf 92484965266054652776169490) (lf 954857684640301100) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8120901657) (lf 6567779557548658819084) (lf 8120901657) (lf 8120901657)) (lf 3408159)) (node (node (lf 2080612379) (lf 954857684640038940) (lf 2080612379) (lf 2080612379)) (node (lf 105015911211163) (lf 1117005965339246644) (lf 105015911211163) (lf 105015911211163)) (node (lf 1990891) (lf 882793497827508244) (lf 1990891) (lf 1990891)) (lf 3359055)) (node (node (lf 96218610196615) (lf 7822194193255813709854) (lf 96218610196615) (lf 96218610196615)) (node (lf 1026937276696404162) (lf 9150539933640156676168) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15906726059) (lf 130852622024752) (lf 15906726059) (lf 15906726059)) (lf 878297595049787416))))) (node (node (node (node (node (lf 90119) (lf 900827138058944536) (lf 90119) (lf 90119)) (node (lf 1035923583082487942) (lf 6862972508620426952734) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1630279) (lf 1117009263874179148) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 1044938478381236284) (lf 1941613) (lf 1941613))) (node (node (lf 11342651529) (lf 1008908577555374138) (lf 11342651529) (lf 11342651529)) (node (lf 59927477723149) (lf 837761894768394280) (lf 59927477723149) (lf 59927477723149)) (node (lf 53331750412361) (lf 87970057420808) (lf 53331750412361) (lf 53331750412361)) (node (lf 8121131113) (lf 1044928579018031146) (lf 8121131113) (lf 8121131113))) (node (node (lf 10134659219) (lf 900803493190074392) (lf 10134659219) (lf 10134659219)) (node (lf 133602945163411) (lf 8265096202707324796972) (lf 133602945163411) (lf 133602945163411)) (node (lf 15101272265) (lf 6936723446222775697420) (lf 15101272265) (lf 15101272265)) (lf 3178789)) (node (node (lf 12550660251) (lf 900815587817930780) (lf 12550660251) (lf 12550660251)) (node (lf 846779546229620890) (lf 7379535399074901999670) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 7315726437) (lf 6272631656766815633428) (lf 7315726437) (lf 7315726437)) (lf 3244369))) (node (node (node (lf 873778601320824964) (lf 878296495940796446) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 128104447402149) (lf 7822239229252087496734) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147973) (lf 116007872364556) (lf 128106595147973) (lf 128106595147973)) (node (lf 1958119) (lf 801730896981262372) (lf 1958119) (lf 1958119))) (node (node (lf 11476885643) (lf 113262784528460) (lf 11476885643) (lf 11476885643)) (node (lf 1433647) (lf 6715398563727063498796) (lf 1433647) (lf 1433647)) (node (lf 1745107) (lf 6936741458422261956616) (lf 1745107) (lf 1745107)) (node (lf 15839494332) (lf 846774590507466800) (lf 15839494332) (lf 15839494332))) (node (node (lf 117108257235077) (lf 83567984508952) (lf 117108257235077) (lf 117108257235077)) (node (lf 64324987297813) (lf 8264979110216524578862) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810643) (lf 936825693676109836) (lf 1810643) (lf 1810643)) (lf 3211569)) (node (node (lf 86441664369572064459407374) (lf 100060658843676) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11658617006051033448476) (lf 7822347328837284118582) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 15906676901) (lf 882786895388868628) (lf 15906676901) (lf 15906676901)) (lf 3375457))) (node (node (node (lf 10000375941) (lf 878304193461829676) (lf 10000375941) (lf 10000375941)) (node (lf 90068884532266470469812234) (lf 954849988058906654) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 42336231399437) (lf 950352990869733412) (lf 42336231399437) (lf 42336231399437)) (node (lf 15973810384) (lf 8781496945983028166692) (lf 15973810384) (lf 15973810384))) (node (node (lf 43432789794823) (lf 837753097467166744) (lf 43432789794823) (lf 43432789794823)) (node (lf 61026049777679) (lf 1116987273641361452) (lf 61026049777679) (lf 61026049777679)) (node (lf 729159) (lf 8781496930589865377800) (lf 729159) (lf 729159)) (node (lf 3293443) (lf 1099008059235991600) (lf 3293443) (lf 3293443))) (node (node (lf 10268893331) (lf 756691601501437980) (lf 10268893331) (lf 10268893331)) (node (lf 105015642841255) (lf 9150512897748741242926) (lf 105015642841255) (lf 105015642841255)) (node (lf 1810645) (lf 8560226075896518934540) (lf 1810645) (lf 1810645)) (lf 3391803)) (node (node (lf 352291) (lf 927851479636181020) (lf 352291) (lf 352291)) (node (lf 11732417495893935505438) (lf 1008908577555447866) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15503777959) (lf 8707908119275567382548) (lf 15503777959) (lf 15503777959)) (lf 3342697))) (node (node (node (lf 13356032135) (lf 113262784528436) (lf 13356032135) (lf 13356032135)) (node (lf 59926672416811) (lf 8264916056523206393896) (lf 59926672416811) (lf 59926672416811)) (node (lf 100949364644900102929432590) (lf 116011093688368) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443662549) (lf 1062940778772693030) (lf 16443662549) (lf 16443662549))) (node (node (lf 10805698697) (lf 6715389545532692463640) (lf 10805698697) (lf 10805698697)) (node (lf 11215908654132681343016) (lf 94563100786732) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1108004269683425430) (lf 7010429357724455305228) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3293461) (lf 8781713131959281877052) (lf 3293461) (lf 3293461))) (node (node (lf 10805780631) (lf 92364077334556) (lf 10805780631) (lf 10805780631)) (node (lf 34638576115755) (lf 116553870213172) (lf 34638576115755) (lf 34638576115755)) (node (lf 942183) (lf 7231970431693979353102) (lf 942183) (lf 942183)) (lf 3293509)) (node (node (lf 125355601207428) (lf 756691603112132638) (lf 125355601207428) (lf 125355601207428)) (node (lf 1441187619047702576) (lf 136347495530560) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 128108474212521) (lf 882798996190953514) (lf 128108474212521) (lf 128108474212521)) (lf 3424633)))) (node (node (node (node (lf 548875) (lf 1008913529116033048) (lf 548875) (lf 548875)) (node (lf 26940786663461) (lf 9150368773764572102686) (lf 26940786663461) (lf 26940786663461)) (node (lf 13490512007) (lf 9150593980134220103758) (lf 13490512007) (lf 13490512007)) (node (lf 1639370194458083372) (lf 747687701318516772) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 7379454317793297612932) (lf 13086851136) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 103915460059277) (lf 900812289283194920) (lf 103915460059277) (lf 103915460059277)) (node (lf 1513262256791060552) (lf 6272631650169745866760) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16712114409) (lf 7010564482205951082538) (lf 16712114409) (lf 16712114409))) (node (node (lf 12013756563) (lf 1116976278525083672) (lf 12013756563) (lf 12013756563)) (node (lf 133053122240658) (lf 95661807009838) (lf 133053122240658) (lf 133053122240658)) (node (lf 14564270233) (lf 765688905688498188) (lf 14564270233) (lf 14564270233)) (lf 3309861)) (node (node (lf 33537050976269) (lf 1008901980485435420) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738222026797) (lf 900819985864589366) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852630117) (lf 7674584206371291693076) (lf 7852630117) (lf 7852630117)) (lf 3391829))) (node (node (node (lf 2483101701) (lf 107212987531294) (lf 2483101701) (lf 2483101701)) (node (lf 11342749833) (lf 7822257243650597011486) (lf 11342749833) (lf 11342749833)) (node (lf 8560262142083443769540) (lf 1044951121422778380) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040714415) (lf 1044925280483147812) (lf 16040714415) (lf 16040714415))) (node (node (lf 42333143932939) (lf 954876383787122766) (lf 42333143932939) (lf 42333143932939)) (node (lf 61026184060971) (lf 783720898263105580) (lf 61026184060971) (lf 61026184060971)) (node (lf 1744981) (lf 8707628889501600137224) (lf 1744981) (lf 1744981)) (node (lf 2015422) (lf 882808885621522480) (lf 2015422) (lf 2015422))) (node (node (lf 954846693886673028) (lf 1116976278525181976) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638307680295) (lf 927837185984954414) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728667) (lf 8560090967907697573900) (lf 1728667) (lf 1728667)) (lf 3162419)) (node (node (lf 720663361889681550) (lf 102258876825628) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1564735) (lf 9150539923744552026166) (lf 1564735) (lf 1564735)) (node (lf 7449944167) (lf 1098959680723877908) (lf 7449944167) (lf 7449944167)) (lf 3490145))) (node (node (node (lf 13221666949) (lf 954870334929666092) (lf 13221666949) (lf 13221666949)) (node (lf 102815948431499) (lf 8265096195010743402526) (lf 102815948431499) (lf 102815948431499)) (node (lf 51132458639373) (lf 950352991003951142) (lf 51132458639373) (lf 51132458639373)) (node (lf 7852679219) (lf 8560226089090658467876) (lf 7852679219) (lf 7852679219))) (node (node (lf 10671480967) (lf 927825091356753944) (lf 10671480967) (lf 10671480967)) (node (lf 105015105904783) (lf 7600878308063751618604) (lf 105015105904783) (lf 105015105904783)) (node (lf 974871) (lf 8560172030501967134728) (lf 974871) (lf 974871)) (node (lf 3178761) (lf 9002866889763781591090) (lf 3178761) (lf 3178761))) (node (node (lf 10671546515) (lf 86865713807388) (lf 10671546515) (lf 10671546515)) (node (lf 16711606425) (lf 100059853537332) (lf 16711606425) (lf 16711606425)) (node (lf 1843297) (lf 9003074034455920082956) (lf 1843297) (lf 1843297)) (lf 3244349)) (node (node (lf 88253503491431971867082756) (lf 113254932774940) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 105015911243935) (lf 9150512904345811009594) (lf 105015911243935) (lf 105015911243935)) (node (lf 66527500509225) (lf 846766900637040676) (lf 66527500509225) (lf 66527500509225)) (lf 3309933))) (node (node (node (lf 40134926082057) (lf 878304194132918326) (lf 40134926082057) (lf 40134926082057)) (node (lf 33538124898317) (lf 783718699239850024) (lf 33538124898317) (lf 33538124898317)) (node (lf 131405666967751) (lf 720652915320127496) (lf 131405666967751) (lf 131405666967751)) (node (lf 1117027414004498644) (lf 7231970444888118886438) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 14026907785) (lf 774702703892070424) (lf 14026907785) (lf 14026907785)) (node (lf 1369129474381430824) (lf 1116987273641459756) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 8120901717) (lf 738678309214519308) (lf 8120901717) (lf 8120901717)) (node (lf 3473689) (lf 9003074065242245660740) (lf 3473689) (lf 3473689))) (node (node (lf 10268876937) (lf 783720896249823260) (lf 10268876937) (lf 10268876937)) (node (lf 94905178124558541550600218) (lf 1008916274136809524) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892581) (lf 8781496933888400261134) (lf 1892581) (lf 1892581)) (lf 3424585)) (node (node (lf 30239724199943) (lf 774706000816341022) (lf 30239724199943) (lf 30239724199943)) (node (lf 1663171) (lf 1008922871206674496) (lf 1663171) (lf 1663171)) (node (lf 136904835670185) (lf 97867272699952) (lf 136904835670185) (lf 136904835670185)) (lf 3416479)))) (node (node (node (node (lf 1204357) (lf 13086654492) (lf 1204357) (lf 1204357)) (node (lf 57727649128487) (lf 900806791724957726) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729259987013) (lf 950352988990685192) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676909) (lf 8560036937906308562980) (lf 15906676909) (lf 15906676909))) (node (node (lf 2885804043) (lf 116561319460928) (lf 2885804043) (lf 2885804043)) (node (lf 130304812884133) (lf 1008898681950699560) (lf 130304812884133) (lf 130304812884133)) (node (lf 15101206735) (lf 7674584199774221926408) (lf 15101206735) (lf 15101206735)) (node (lf 8255266875) (lf 8560136020396645777450) (lf 8255266875) (lf 8255266875))) (node (node (lf 29139004497941) (lf 837753097870065688) (lf 29139004497941) (lf 29139004497941)) (node (lf 33538661834773) (lf 6863008546213539004462) (lf 33538661834773) (lf 33538661834773)) (node (lf 1007709) (lf 7231889365801174908940) (lf 1007709) (lf 1007709)) (lf 3227943)) (node (node (lf 10478164998020038606860) (lf 109955995041820) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 33539064438813) (lf 1008906378532094006) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852564517) (lf 7674593213570546450452) (lf 7852564517) (lf 7852564517)) (lf 3539285))) (node (node (node (lf 4630618117) (lf 1116999920575774750) (lf 4630618117) (lf 4630618117)) (node (lf 1044928033423917192) (lf 86866519392286) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8560262142083443769480) (lf 116008409235476) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040960233) (lf 7674647265562168016932) (lf 16040960233) (lf 16040960233))) (node (node (lf 81000834017453136196747268) (lf 1008922877850550356) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 34637904994319) (lf 9150368781461153497132) (lf 34637904994319) (lf 34637904994319)) (node (lf 102762974726248130400632852) (lf 1044909887320358920) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8120967233) (lf 1071960072789655600) (lf 8120967233) (lf 8120967233))) (node (node (lf 2080579607) (lf 954846689524023320) (lf 2080579607) (lf 2080579607)) (node (lf 11437512784544503480342) (lf 900815588086579246) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510321749) (lf 8560136003903971360780) (lf 6510321749) (lf 6510321749)) (lf 3424565)) (node (node (lf 855771350710796430) (lf 1116994970222805020) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 35738356211759) (lf 927843783054721082) (lf 35738356211759) (lf 35738356211759)) (node (lf 7449927719) (lf 7674692292762348781588) (lf 7449927719) (lf 7449927719)) (lf 3195235))) (node (node (node (lf 1006706695) (lf 107214061174830) (lf 1006706695) (lf 1006706695)) (node (lf 1053944579064430763) (lf 774711498374479912) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 100344827885064449117683724) (lf 950362886877184042) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1108019665060905138) (lf 9003056033251550101540) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 13892968591) (lf 711652307498156056) (lf 13892968591) (lf 13892968591)) (node (lf 131404458746023) (lf 837764092986343468) (lf 131404458746023) (lf 131404458746023)) (node (lf 2023641) (lf 9002947931467330224136) (lf 2023641) (lf 2023641)) (node (lf 3326217) (lf 8707718990081450033212) (lf 3326217) (lf 3326217))) (node (node (lf 1253401) (lf 954849988058529820) (lf 1253401) (lf 1253401)) (node (lf 16644489368) (lf 1116992771199516724) (lf 16644489368) (lf 16644489368)) (node (lf 123709823844512) (lf 936836692953399310) (lf 123709823844512) (lf 123709823844512)) (lf 3408193)) (node (node (lf 88255274414894044026257412) (lf 954876376337989660) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819292335) (lf 109956263641152) (lf 12819292335) (lf 12819292335)) (node (lf 13282196222757233557544) (lf 765703206855852070) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3285391))) (node (node (node (lf 79791760605869319544422404) (lf 1008913531129298998) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26941055082509) (lf 837761893560385576) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071971074416656582) (lf 7010393326728413020168) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2040055) (lf 8781496947082539794470) (lf 2040055) (lf 2040055))) (node (node (lf 114358739894408) (lf 9150359763266782461976) (lf 114358739894408) (lf 114358739894408)) (node (lf 63225610018867) (lf 8265042159511796252716) (lf 63225610018867) (lf 63225610018867)) (node (lf 6510288921) (lf 1062937482385784844) (lf 6510288921) (lf 6510288921)) (lf 3440925)) (node (node (lf 14563877001) (lf 94562295316508) (lf 14563877001) (lf 14563877001)) (node (lf 103916399648939) (lf 136347495530548) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925351) (lf 87970862727188) (lf 1925351) (lf 1925351)) (lf 3391821)) (node (node (lf 88859811084653856798556166) (lf 7379472335485979164702) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681079912863791333380) (lf 1117002666804346952) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315742763) (lf 114359947362352) (lf 7315742763) (lf 7315742763)) (lf 878288798956634136)))) (node (node (node (node (lf 1597575) (lf 113262784528412) (lf 1597575) (lf 1597575)) (node (lf 57727112224777) (lf 1008893184392462366) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874249) (lf 936823495659749384) (lf 57729796874249) (lf 57729796874249)) (node (lf 1648378493627318318) (lf 6936741473815424745508) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 13624254603) (lf 927851487487967304) (lf 13624254603) (lf 13624254603)) (node (lf 1062952877763674276) (lf 9150512894450206359592) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1712329) (lf 6936723444023752441864) (lf 1712329) (lf 1712329)) (node (lf 15906611389) (lf 8707746001783609655338) (lf 15906611389) (lf 15906611389))) (node (node (lf 46732801187861) (lf 7822257240352062128152) (lf 46732801187861) (lf 46732801187861)) (node (lf 64324987412501) (lf 837765192497971246) (lf 64324987412501) (lf 64324987412501)) (node (lf 1007691) (lf 801717702841729036) (lf 1007691) (lf 1007691)) (lf 3195179)) (node (node (lf 10551960965571011592206) (lf 123151745187868) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 33538661785629) (lf 9150485880549023481910) (lf 33538661785629) (lf 33538661785629)) (node (lf 15638241477) (lf 8707628896098669903892) (lf 15638241477) (lf 15638241477)) (lf 3359067))) (node (node (node (lf 9463472261) (lf 1116999921246863400) (lf 9463472261) (lf 9463472261)) (node (lf 58827831894059) (lf 1116979577060065310) (lf 58827831894059) (lf 58827831894059)) (node (lf 15772278987) (lf 116010423418930) (lf 15772278987) (lf 15772278987)) (node (lf 130857723298000) (lf 7231970443788607258660) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 94567463469188) (lf 756688302966538264) (lf 94567463469188) (lf 94567463469188)) (node (lf 25841409253391) (lf 94563100688428) (lf 25841409253391) (lf 25841409253391)) (node (lf 8117540287063797563540) (lf 7231970428395444469768) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3195139) (lf 1062957271447273520) (lf 3195139) (lf 3195139))) (node (node (lf 3691175955) (lf 9150512885654113337368) (lf 3691175955) (lf 3691175955)) (node (lf 16577388723) (lf 954858784151928878) (lf 16577388723) (lf 16577388723)) (node (lf 6241820701) (lf 8707718963693170966540) (lf 6241820701) (lf 6241820701)) (lf 3408183)) (node (node (lf 15100813465) (lf 116553870213148) (lf 15100813465) (lf 15100813465)) (node (lf 34638576148511) (lf 7822320309438543102010) (lf 34638576148511) (lf 34638576148511)) (node (lf 15638257831) (lf 9002866873271107174420) (lf 15638257831) (lf 15638257831)) (lf 3178857))) (node (node (node (lf 11208302727) (lf 1116999921649516590) (lf 11208302727) (lf 11208302727)) (node (lf 1417261) (lf 7379472340983537303592) (lf 1417261) (lf 1417261)) (node (lf 61028331806735) (lf 1044951123436044330) (lf 61028331806735) (lf 61028331806735)) (node (lf 66528305913909) (lf 8707628905994274553894) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7600842271574514024582) (lf 9150296712871999160344) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1071961176664260750) (lf 7822257251347178405932) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1728663) (lf 6124985642184786214924) (lf 1728663) (lf 1728663)) (node (lf 3293453) (lf 8707746011679214305340) (lf 3293453) (lf 3293453))) (node (node (lf 10330573011789929414664) (lf 783718697226534940) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1531963) (lf 1116994970222805044) (lf 1531963) (lf 1531963)) (node (lf 876645) (lf 6936741461720796839950) (lf 876645) (lf 876645)) (lf 3547567)) (node (node (lf 125905692565637) (lf 1117009263874179100) (lf 125905692565637) (lf 125905692565637)) (node (lf 35738356260913) (lf 1117002666804314176) (lf 35738356260913) (lf 35738356260913)) (node (lf 16712016101) (lf 1071947981517602854) (lf 16712016101) (lf 16712016101)) (lf 3277173))) (node (node (node (lf 11342520455) (lf 107214866579514) (lf 11342520455) (lf 11342520455)) (node (lf 59926672416781) (lf 1008898681950601256) (lf 59926672416781) (lf 59926672416781)) (node (lf 1071970524325265550) (lf 7674485120582419595272) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2023655) (lf 801734195516145706) (lf 2023655) (lf 2023655))) (node (node (lf 1204243) (lf 9150368770466037219352) (lf 1204243) (lf 1204243)) (node (lf 92487031319406406334308386) (lf 1008900880974053420) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 15101272277) (lf 6936714439023520940044) (lf 15101272277) (lf 15101272277)) (lf 3440927)) (node (node (lf 3959660571) (lf 1008900880973791260) (lf 3959660571) (lf 3959660571)) (node (lf 102816351084699) (lf 1008922871206674484) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925315) (lf 936836693356052500) (lf 1925315) (lf 1925315)) (lf 3408207)) (node (node (lf 127005875364007) (lf 8264916051025648255006) (lf 127005875364007) (lf 127005875364007)) (node (lf 954873085387358340) (lf 9150593976835685220424) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040943819) (lf 134151156957232) (lf 16040943819) (lf 16040943819)) (lf 107212584681496))))))
set_option maxRecDepth 524288 in
private def p28040 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfec257811f016e0254655828919820c5c65d8f3b0d1e1922127cfa1049e3e8e14683049f3f1c4c35e87c90c150c161188648849f3e84182823119a2088c65085b51f3e093c65d820d19561d347bd82f70e3e1b0438a81f700163e8c66985870f793e8e1068f9f1f4232ac7bd871d0d7a0c1465a829719821d2c3928f7f07360b9a7d0c305049e32ec7d0804900a207740268c81062e0c7c6608fa319ad3d3e7a784511f4b1a6c6694fa38d363d566668c7919a611447aa4fa1860a08c46688223194216d47cf824f1976083465a81e90ae216142d385ad0b56334c6668cd707d2193c18c8cc10f7a32ac426809d04b60dcc66482eb065e3e5e39481f51f171b1438b484d909a03da3decf970bee1c8c2b686cb0f790c1665a825f060a3e2c655430584be08c46688223194216d47cf824f1976083465a8fa1060a33547d181e90ae216142d385ad0b56096c6698ccd19ae09f42fa83e90c9e33042b683730f6e3324360832f0e2a07d27d1c24f197632d4024804d18f2320413f827b063e334c66086098d36335a182cfa104be088c6508f9f049e32ec106860104b20b4c1688c7f1992016c19781f30e261c5435e86c10ec21efc35f87310f6e0c140f48029009201440268c79199a320404983e9020a0042182c23119a2088c65085b5049e32ec10685850b4e16b42d58cd3199a335c1f4864f0ba215b4182865f0c1200141fd4fa184be32d400a809d03d231e42d3827f19a53e7e23a82231e613e763068f9b88a219867968ccc88eb0a9c65a82230462328415a82b319aa31fc30080a3074b0964146864880c70fb403184750b82104a127c3a51902013412781e90ae6198477a4f9984ce09f47a8cf511955198608586609f2f17dc1214f7d86723322127c3a5190208341278cab044608c43a68ca11e6233441968f7b0b6a3bd438e86530d7a335c3df85890ba21a14645816d06ad3dee12f8f7b19690d1e6558cb51e620aac1a38cc88e9b32ac12f820d1efa32d2127c3a51902042c026824f0cc20c2a127c2891982097c085804d041a32d41bd824f19920f7c3a68581004e015411182311942334415885b51f2b07dc7c9c2e91f1f1c4c3f587248e9b042c0268ef50cc30d2c09443a5841a32d43308cab1f1e097c144828b198231e40c7832519ae088c6508f9306f6332415883df05d21c9c360874d07493e4e3298cc1196a0c3419c8cc907be26ba7c7cf8f0ae215cc2d58cd7064a33041bb83110042096a7c7c1e9002a005c7c78f91862215f412d4f8f83d23e340248c79196a0dec1bb8cc91982063c1ef89769f1b012463c8015196a09ec13f8cc119a63e0e1bb8f6a8cc332d47c186611f1709941338c7919a63e260248f798b4e07a2330cf79065a3e0c1188cd10472088c798820d196a19842d38cd30bee090c7bbc71d0fb71af439282ea8cc33e1c66b8589196a07a400b804900a20c3c63c8ccd0c963ddc258871d0d7a1f6c34386609f0f16ac32981e9002e0c3a7c1c239041a097c11182311e6233447c18cd30bee161c1218f858e3a1af43e48f109f07097c65a82970532330463c8f771f031c7435e872507ca0ba27bfc3e507493de611c820d196a3de412f8f7d844608c46508f3119a216d40fa87150d821c7c7bdcf77048631e42fb829919a53de611c820d196a088c1188ca11e6233442da81f50e2a1b0438f8f7718f201240f485a719a617dc13382429eef025413282409eeb1c547b9c7ed0e3d3dc608282fc8743063c04a826f074209047b4874a9edf0fac02885ad08013db61f580510b5a100a7b5c5fd04b51b9e36486e69ed31fac38e4f6783ea0bfc7b2c7150fda1cc27b1c01b04b13d867a282468dbb1b747afc7e30ec93d7632983109eb701442d681e49eb31f347abc7e30e153d5655f831b192e07a40f18cb50462088c4258cd09ea7180c054825a9ea30ddc6604f4d8b56194c188801703d1213605185cb03d215c42d3825905a6190a425cf4d1942172c10b8abf0b6a0a9c425884d002e00a40248051009a31e407b8ccd1902162c7a78cab05a6191a7a7c0950db21af4389871d03ea090419682f506be0c2c65d46d98db21d8405b811f07f53d366508aaf1e623d2e15982b518fe33547a4c0a31e8f180412c4f458c1a1c743f587c89e87150c27f85549e83071c02d82bf03ed3cfe3f886fa9e7b16943504f3b8ca619ba79ccc9719820c846404f3780b216d40fb4f35815214ca0afc4cd02bd3cce3ec87709e63328465a82a919553cbe283849d0aa910ae10b820f1931109e215842709cd10e60c28026881b1034207820a886710e426a84329e5b0fac25d85a908093cae2ff85329e531ea42ebc7ef0f1d17562eb855d0ba93c9e3c887e90ded3c9629d81930aa23c8e37a87ef0f513c861cd83e688ab10f422a4f1f881611f278ec6810d6a0b4c1c24f1b8c02097278cc54d09fa04dc0d281611e2f1bec3f886e886db05fc1ca836c9e2b180c2994f1386f2029c12d4f118bee182a787c2d904153c3678689b5071e25fa786c391073a2b8230dc54d02fa3bfa309c6130c36160a785c18703613c261d88f0785ea0cd2782c4e109ae023604684349e070bd41c683289e0321b42c14eff87723bea77ec179010e0d5277dc1430341027e04d809f0a653be62b88ef7809a07a2161c1c705860d8c1214ef582160c3a779c1c303a5) (q (ReplayFast.packedGroup 6 0x335c13f826704fa31e46558cc1013a096412d82a706be3e641b98cbb199207243278223194216d41978f668243097c65a8121198209ec326412184be048401481e88243097c65a812119a609fc326412184be0484326cc79089f01240f443a78d3e027a123c4af09623d5466641df87d2165425883fa8243097c77b8c810c12097c65a8265195617f40f48cb504ca32ac12f80b7002a01447c6825b199a32ec1af83e90b2a12c40e4864f020a0c0c39786bd0dc61d8409080b307f50406080825f03c6040465a85a719a609fc13e8c790f6e3302080c1df1982091c66b8f5d002e00a40248c7900a2333402681011901040e3f5872e820312c42ca818f016e32d460f8c1b02020ea41d383df06be332408186e7020a32ec091c3390615040e325864f19760ce41874101896216541f4874f0d8a1b943b287dd0242048c1fc83fb0cc6040408184fb089e111c32685250f460584366c6cd0de11b9e33181210dce1f827cdc5a703cd3e162fa85af0c1615b43e487eb0f693d760f385a71eb93d8616b8cc89ebb091c0ef86a29eab0fac2024f4f80ce139a7a2c7d70fbd212e30582e9068f1b643e541df848e335c05b8fa1199a16541a385a719a61edc63c8451157e0a2465581df049d1ede024829503c1093e2fb81c7012a11441274347848e335c7d08ccd0b2a0fa40f181e705120a5414b8029009a32ac0ef8c7919a632040e380950bee1144258824507f61c743f58760848f16ac123834719820a240f146df80c2081a36cc7ed0e4d1b261538cb5056a0acc66a8c7f08eb028c78d4347848e0bec14585ab051a079c63c8cd3016e01440268ccd190211440c7899885f716ac0f142478b56078c2d5824705f60a8c02481e685f732ac1238cd30bee077c0e382951f4231e4666809508a21644127cf450489091e65585ab052e3304123835f06ca32ec7ae801703cd077e6558cb51e620ab40ef806118fd091e14c8c79052e330465581c70b5602dc65a81e70026013464081df07ca0e820efccab196a0a9c79882af040e170c66a40b78d92091c1af82fb08ea097c0ef81e7002e093c66b80b71eba0a3414b8cbb19560d94660424f85f6077c0f3804d1902012463c8029002e11d412f8fa1199a0fa4364824706be165418f8325197633041858289052e0d1c6558cd30dbe025422882451ed21b620efc47504be0bec36482470b4e093c65581df18f20a5466083651f3632ea0efc47504be0bec2d3824f1956334c2d58cd70dbe077c2c2856f1f4233341f486c9006e0254228860d0f921f3435e86c50e3a1d9412283fb054e3cc425784b1040e320400e813088eb0bec65a81e303c2169c0248cd31ec2212a17dc475041a1b24123835f196a088c1188ca119a216d417d85ab03d2005c014804900a201347ae8c79199a320465d83e90b160c5c66087b719563cc41328f4e8f6f1b24123835f0b5607a400b8f5d19760134640804918f2014400a8cb504b617f4669827f1ea90bee1188cd108ea1b241238cd705f632ec7c28cc11f360c946558fa719010bee1188cd10b12088c65085b508ea0834364824705f60bd418f8c81009a07a42d385ad19a633341f48fa719563cc42fb81f50ada1c543f687b69f4f3be402686c9048e0d7c12d8f97813a21327c2c4750d92091c1af83ac88eb1b24123825f08ea32ac7cb8cbb044608c47988cd11f36330414a829718f2334c04a85f70b0e3e141224f9b86be0d8c6648339061a0c2c329810b19ae0c946404f9788ea32ac12f86c9048e0bd41b28cc1052a0a5c63c8cd3012a17dc7baccab041a088c1188ca11e6233442da81f51eea091223ac1d904be08343648247051a0a241458cd3198231e47cb8cbb062e11d418c82f51902335c11182311f36328466885b503ea161c38d860f0d971b2c3e84f978d92091c1c6820d06be32d47d3810b19020c9466b8653044608c41868ca119a20cb419c8f969f4f1b24123838d041a0d7c65a830b065a088c1188339194233447cbccc90b6a0ac47cb82e89eff1fac38946c9838a328411181c719561b2412785a7051a078a364c1c91976071c655825f1f1a0782127c0b710961b2466b4247996a093c123825f03c607842d3804919a63d8613f8c78848f093c65a82470b4e078c0f3829705320a3400b804d198231e46558c81064a0c5c0c78cd71976194c18783471ef61c7435e874b1efd091e1278fa1199a0fa466980b719ae163c36f884b0d9232ac7b081e7005201240268c791902025422886d91ed2091a7b0c24f016e335c42586c919561b7c669858f1f4233342b98f6118f20a546608319064a32ec6408f111dea1f241a386bd0e3a3dea7b0c09508a23d827d0c0510b5a079a425c0b719ae334c65a8f5b03c60784666856f0b42004c024804d19a231e4640845101ee0c7c425864319760cec78746df816e335c66985f30bea17dc66a8cab0d92078400a804904b20b4c07b46c999a632d4144828b198231e418c832519763204026810b03ce15cc2d085ad1dea0c446688ccd06760ce4124845119421b2466440b799a632d42d581e303ce005c00c8029009201440268c79199a320422880b70be617d42fb8cd519560a2466083171976194c7ae830f0b060dec124833b0b7233246508cd10d93085c1588a6e816f334c2c8845107d216ac30687cd0f9e1b1436487650dbe) (ReplayFast.packedGroup 6 0x97c13b827504c231e46608cab013a0ddc1698254848f328465a8009192e091c185830f0ca6335c3628009192e165c1af81c3075232ac1bd8377199233041ef8323074607421d4c71d0e26090c1208565000e07da123c71d196a005c0858c8107521a7c18685730c96194c66b8009192e00e40e183270b2e075438687d70fbe091c33146db8012325c12f826104b632aa34fc009192e1a7c362c27504c23d4234fc35f0012325c64080390386090c655837b06ee33246608f3907be073c2f9c7090fda1c9c17443a98012325c0858c8100721c743898ca1196a070c2af856503ea07dc003805b18fe0ea41af856b19560dec1bb8cc919823ce413a83df03aa0e8e38587e30e9e0e8a2b5c1c304c209021d4c55f0be6002464b810b190200e40108cb503860c3432a865319ae0c9c0ea870b0fc61d3c2b58cd30d3e08dc5358a77075232ac2fc8cd505b633241d88a788ad717cc2fb856b0d830974655469f8012325c19385f30d3e097465585f90c6e335234fc009192e00e40e1855f03aa1c2c3f1874f0be60ea465585f919aa0b6c35743a9859e096c1498cc904be0a4463c8cc1031e0f7c1d4456b8bee17d465582d319a90e860048c9703860cb419d8ca1041e07d20c4c01d0615048619e810d061d040625d8130816f33340048c9706360c746408cd70067013c79640098202088c004400f848a003c2b6400d8fc61f0a005c18b0312009a004ccb502020834090800919563284798823119a216d400587db0d91002e0048f31024202dc65a800b154a1b6c66483e31575002e0048cab0bf233542fb8cd30ad600346508101046233442da8f31038e083414b8299198231e404a869f0016332416d8c7f00b63d0438a87310d8203fc08586bf0065002e08081d9001a32841188cd10b6a002c0048f311956071c10680b7196a0d8c1ef8f7b0e9a0e8438f832d19021b040858ef50e2a16040fb8055004d1a7e66080091e6202dc65a83e5161d003665d8101041a0024798800d0d3e1c72006cca1020208c466885b500123cc46558121041a02dc362800d06be0d941d68cc08db7002465585f70bf2334c66a85a70db500360e38243048215a4003800d03ee3d9418146c5801232ac0e38f7b0d8a0d9404a8cc1052a31e236dc1e905b6012407b46c9838e1c4c38e81f7000e0912048c7ed0db500ce00880331901002e04886c91976002c010801500123cc46508cab038e0404106823119a207a42da857303ea0cb418740918016024400a80091e6232ac0e381210dc51b260058091002a00247988cab038e048436486e38e2a1b0438f82450bee3de466946c981221b9c36480091e62328465581c70242040410681f51e820cbc63f8cc905b633542fc82450e3e1b043ea861e8017328408086e300123cc4048800b19761b1438f86c10faa1c543648ca11956071c080820d03ea3d041978c7f19920b6c66a85f90c3d1b160048cab038e04847bd824506ca17dc660829719a502863908f8b1e81002e37386e5198204040ed86c90122008c010801500123cc46508cab038e04841068c1d0e6207d40fb8f41065a002c63f830b061e0294050835f070a192c329853304820b6c66b872119aa1b142fc87b90ada1654666854708091cc60048cab038e1c54360871f0e611b9e65086e302011b960808091004200247988cab038e048414b8cd30bee091438f86c10e2a1b941968f748dcb0a5c669810100123cc46508cab02420834185830f06be192c3298cd70b1e1b8c0e381f700161ef2364c091004200247988ca11956071c0908101016e1b2442a823119a216d437286e719820a5c66985f70b0e09147ba8721065a1b1418787b90c9615b2373c6e50d9200840048f311956071c37387319ef60d7c1b18f7d06151b9e08080091e6204841068f8119691b9636480091e6232ac05b8cbb0dca33041b28b0d03160e1a372c10104620a5c32446e38b6a08c466846c980123cc436446bb8d760042364c121016e2a9217ec2b905d100260908101041a32d41118231194233440e285b500120d7c36482fd0c021b8c1448cc10dca097416882d3199231fc1ef805b1f291b96371828b014603da371c2fd0c0200241af81010462334412d80151f2d1af635f801085fb0404118800906be0bf432185a70bfa07a41d2c01504b50bf614686e2801304041188647001232ec080823119a2088c65085b5038a048410680b7196a0e9463f805b056607dc38986bd0e960bf41688cc90dca2ae41bb8cc107be0e8a17ec2fd0dcb0a2c07b43a58c02040411880a305a60e92371c1010462190a17ec121016e32d47a58aa4801304041118ca100120cbc664823105fa1b8c024809d03d215c42d3825905a2190a371cc7919a2048405b884d157201341b98c811982063c4b842fd9f460402004c6e3020208c46688223194216d40e28121041a02dc17f8f7105fa15842b4864f1902002466b804d03f216ac0f48713051a0a2c35e8cd318f21f247ce46e3820208341118ca1046233442da87310d821c54326872f0d7a1f243df8121196a1b8c15982b518fe3354051860104b20a341458cd318f2161c2e984150c1e11447b78ccc8dc70404106872f0d3f1af4392812105d632d2326c1c5054e07d40fb832f00b633241678c7e8243040410680b7196a097c09085710b42169c2d58cd119a6))) (q (q (ReplayFast.packedGroup 6 0xcbc1b08cc106ce32ac1af82a70386030402d82e103e6180438987150fd61fb438386bf016e073c17c81cd18f200d404981d30ac600420e6c09d051e096a05bc009192e09dc36d809d18f100ce2b0855d03861c5c39981f5039a0bfa001c009192e000c655860d0065000e0018009192e0b2465a820f194100ce0018009192e070c01987e30e4232d41078ca105ae0b541fd403380661ccc3858003041a002464b81c3196a083c10e8ca119a20b5c16a8cd518fe0e9c39187530fa21a7c0078cbb0012325c0e18c1d016e335c18e864f03ae001401c80350606320463c836519820a6c17440b7868202da019c733000608340078cbb0012325c0e185610b2e16340e68cd719a200cc640810506020cb405bc68f06a900ce0048c970b2e335c2cc80331999000e0078cbb0012325c0e1800319420b2416b82d5196a32ac66a8c7f04c20e9c39087e30e1602da003c00f1976002464b81cf063a335c18d8c8103860b6a001c2a7001e32ec0048c970386074465582c119a6164c2fb826d056e0c6c18e8c8119ae0ea417a85f30fc61c841228003000e074c12381f28be7070c385871703a600040f943a98012325c136859303860ea43f5870705b7074c014803d0cc10b0616d82c119810b6e0e88cab001e32ec0048c97062a09a415b42c1801e32ec0048c970c9a17cc15bc1d11956002464b81cf056e1c1c63f87eb05b60b0466a464d83a232ac0048c970c1b098465a45f3863a18220e8c00f1976002464b82d1196a33542db864d0e261fac38381d104ee09d413c8c791982334c1b984ba83a3003c65d8009192e02de0e181cf063a0c5466b8cc10d36334c2c981d3007a02da0e7c009192e070c0e781d1005200f401c8597199a32047968cd6897717f404e829304b512e636c8708881f029c29944058b8618047b1820a858317e416043fb99aa31fc1d3c5f9058a025c12242b780b60afc0e183a703ee15742b281d1056e0d8a1d3c1c30e261c543f587ed0e0e1c7c0e8855f06c50e8626b86ac86c7025c15f824485830b042db86c886b31594306431387d211441fd42e9808e0e9c05f42c3813e02fa15bcf690e0d0a463d28766848f3dfc383424194f229dc1c889608313011c094412184be0eb2087c40f004d04061f484b107f1003e65a8009192e003c1078ca1041a0cec10e8cd10b7e08240328067003a307418785730caa139c34983590a1e17c2007ccb50012325c0e182470676043c1af8291054e0ba4655826103120adc0808209198208ac0908cd10482160432583090ca6335c16187070fd61c743da856b001e025c66a82d918fd0b0e0048c97038630740e881d3064e00a401e80351902009c6668c79013e12e409842418012325c13082a703863bd41618c8119aa00e416c81d318fe1c1c04b87eb0e3a090215bc009192e15e42e185bf19aa33442c682c283130d7c60e8013003a019c0328061056e31fc32a865309ce062466b42e9996a091c0878291054e002464b82c906ee12ec664429186be0cec0048c9705220adc101820b0456170c6688cd50b1a0b0c655837706f63304664827505721012161c009192e070c13082af0bf2090c39087e30e16074c01c8ef519010ade19d801d061d0a461af833b183a15e42be83090caa194c1058cd70026006c033806500c2139c63f8189195609641bb837b04be330466482b7080906260048c970b2e070c1568261012e090439087e30e1607441938c8102e204a2087c2470676043c14885790312082a148c33b0619043e123833b052206240874291848e0cec2bc830c821f32d4123833b0626002464b81c3041208ac668858d052232ac130830d0616192c329810f021a042c66b8c8100720c9c0e787070e121fac3f6871d0f6a1c9c0078cd505ae0b6466481b718fe025c2b582e9076a0ec4508400f8bf216bc00741018012325c130833b02021c1c3f5871d06c6025c63f8f0f05aa335466485f905850a4665a824707420cec1898009192e0b341648cc9052212ee660827508090a46186857d04b60a44321440582020f7c2f943a18676008418543638012325c13a81c3048a15ac2fc83631ec23352189c2a70742006c010820b0af20c4a1d0c2a70742082c00e8061062631fc2be82ad0d810e8615385770b86097466a82af1955091e65a8ca1048e0a9c1598f31056a0ac463f8cd51992028c300837b04b9091e6508cb50012325c0e18c1d048e1fac383810119820e8409081d300520004001803d007200d46668c8118f20fac0858129026205c40b284b9080a15cc32a809f09ce009c2078400880b042c0048c9703863bd4188832d06be0ddc0f98cab0e2a3dcc12041218012325c2cb812119ad0e860048c9704be09dc130827918f232ac669809d1f0504860048c970b263e92080c009192e070c1c582750742335c0908cd30b2607440e98f39005200f408581011999048632981210012325c0e18c1d0b4610140e781d31e7216642c68ef5199a334419f83eb009e12ec2138402880b168c0048c97005200f401c8ccd19020fac25d84048743070c2cb832303a1091e6508cb50742091a34fccd319aa0e8e2fa860a87431c743898009192e070c19683a1067207cc2ae85650b6e3324000800700b6335463f83a303a609143848cab0fda180416980a30e4e09741bb8cc107be0ba21d1c009192e) (ReplayFast.packedGroup 6 0x1adc50086770d5a189c1028dd894c71b0452fc6b71401295e41386b7140219dc28886ad0d7e295a397c3d30d821cbc160835a94bb18b4358472f8d02307c39742c187a60b02260c66b0981296e30085fd0c89296606981b68fa713c43e94a578d46295631b8694858306e416049e380c2080a4aec15d11c3045c55d47d789223c7a3c1cf170341157e4ae8a5d14ae1f5c66489e314b2296c1da85450d021ab435783d714aa18740be854d0abe0e2c52b87dd0c56297c53184090192068c37d87010fe21f6437987830faa11a427f850b0a2a29944708ccd82320652664c7d70e3b1a0438e455f92ba333447087d70d02295c66486af09fe0f64532855f13c5333652b850b19931f5c3408a570a8a154c35686390d4d328602580f698ff1c4c0ae4c1f879a061c60e83851e3a3d2260ec1531837061c0db4b0d82fe0e5408b819494ef04940134a6b8cce160a534c11f0a7e197c1e24a678a7e046409b856294c3047c25b4a598b8e1f5a2afc13702fa157c53484fd0a7e04640ae85630e671bac32c87ef0dea1ccc0ca4a5794ba157c53486b714cd21562eb87e4909b020c03e80268e8f1fbc3a34839894a0fcc25947f38fe21cf23f0c50b0aad18ce31987de8f331fc43cc84d08fbf19f433f85828fbb126c28385528ebb1d7c3ae47db8fb21e0a3ebc7d70abe29a452e86b714ce142c1ad47d78abe29a452e86b714ce1f562a2874a8fa704640ae47d18ce63c1a3e5c4a10ab10db617a836c8f870f4c78547bf895614ca23ec49908f91ef630886a08f7316840f144c18a8e1302382c75f0e091e8e37f83350edb1fa43a0476782ba1d963d587518fd21bb23a7c5450e9b14243a5c4a10aa51cce1c586da8e6318ac23b455f8abe2972330c549030215443d387f1026e0f04330469f8d3e1bea32bc4ab0cad1cbe1e986b48e57035423c471f894e1302372c1430ad51b663ad830303451b260358160897b129c25e455f8e5620e436486770dca1a544ae871f13c61b642af8a650d5e129c35685b90cee188431685df0b060f7419c86568e571b2433b86e50d2a257438f89e30d5e05f42a683cd07a21ab452c8a550c3a3bfc38087d90f0617a43158a5f14c610240648469087a298236cc38b0db1157e2af853f02fa0b9c0ca8a590dea0d3c3f788e10dd61c8609b84f102b91c7e4ae871f11c20d3c0dc8a5707361c84532811f0b8a296452b8a5b075a0bd46bd8e010e47042c185472192ba1b2433b86e50e3e238452b839b069e29640dc81490d2a20e425386af09ce0f4c35685bd14b60eb417a8e01061617a4315801d08251c7e33b81570d5e0f641a9471d87b21aba38bc17f07220652372c4e90a22140c284850d0dc91c4e17f86ea85c305f409b82e103411c2e78b815c8dcf04dc2b546e594ce299452f88e10a9214dc252895d14c2046424483f3096a3ca415b46e387b61ace31686b28db7151435246d98d5a18dc35143678bbe0d9a35fc6770d7d1b2633b88390d7f199433486be8d8b04641e2c4a507891b0633b86ae8d7f1ab435cc6210c4e160a34fc7f10f4d198637d81a0830b061406581ae8ac713c425285628c9b1ebc30fc7b10eb5183625284f1026e046c0ae86e90dd61fc43f786fb0f1e068428c84b68c1317f412c45f38796054c78541ff83fe0d222e3c3cd000917161e982c08ad715341da8181034115a63c787ef0ed9159e3f487908ac712dc0ae85618f1e1fbc375455f823e295a1fdc78f0fde1bf21e3c50905f10f1625b83a98f221fa437b8194874f16e435643678cee17642c186210d590d9633286690b050c0e3d8870285ff1fbc37a42f98a8a155a174c6fb0fe21d52173c17d0c360b860ca82db8df61fc437942c182923c2a15bc4f70aa1074e01e81d2853713f40b04243813a07d61668f46816f01d438987eb0d9d001e2e385c509cd001634086ae8007003c65d8009192e070c65a8007000a097c130827904ee09d46558cd318f2330404e8033190200e418d8105000602dc0ea87070fd61cbc181864f0c1102de65a8009192e001413c8cd304ea33042cb8608800732d40048c97000a09e4669821d19a218dc00186b08067011c05f4005996a000c66483e3000e32d40018cc9054e003c65d8009192e070c0028c7f0066328416c82cb19aa32ac2fc82430e3e1fb439382ec80670cbc10782e70e521f8c01985f2800b32d40018cc9054e003c65d8009192e070c0028ca1065e083c02d82e71f1e07ca002c00700063324153800f1976002464b80050636320405b87250e561fac3eb87510fe60f141e3832d033a322c0b6835703821a142a786b8800b001c65a82a7001e32ec0048c97000a33541668cab012e15ac38f87ed0e4e02da002c1c305da1ca439287e30fd61c2c39987d303ea075c00283030ad2159c30f41f58aba157c30f40b7996a0a9c1764007800633240078cbb06ce32ac00382cb016e03da0e8c2ed0e4e1fb43e5860a839f1c243f6872705d5073638587e30f9a182a05bc0031992003c65d836719560d7c25d8007059a1912003c0031992003c65d836719560d84660835f196a0a9c0048c9703863284197820f016e31fc1698cd50b6e07d438987eb0e0e073463c84bb19a6164c13c8006839b002464b820f001e32ec0e18277006a073c0e9831d0b263e9466b40b7996a002464b8ca1041e003c65d80031992)) (q (ReplayFast.packedGroup 6 0x1e7c500444787221c743ad84470eae1fbc37a8b0d158d2c162af82b70aae058c58284250faa2bdc57089ff11ea13ec037813702c23c5c2b54b058aae1f2a4f8c8f5156a2b4c1d9867319a11cf62a287828aaf0adc0b1855f0aae1cf44f886e515c23c340bf87b18dca2b844ff83b510a21e443d849f18a921adc4298ae31402295c0bf83910f3f0ed4429879f0c5a1ec6356867d0cfe127c32386450bc21ebe30885828f3f1e7c55b86fb8df60b943f8875507cd1cf60b182b70abe1f8438e875b0f5e2b847868b0b15a62ad41d8867303da29943aa87f10e7a0ccc17a8ac48f5f058c15b85570eb61c742af853b0d6e2b8c56a8ab7072229943ab87ef0dea1c5c0898741829206e404481788dcb15143ee45578aae157c0b182b7084a2b84786817f0ee227fc1da87910d5a19c43408ad30dca050c37f87e90e823c2456247918a9a18b43158ab516060b9436cc0c90db11df62418afe8eb70f6c52e4425884a1adc57c44258d6e10940bf839113e21a042a48ad507621d6c5008efb0df61fc43d3847d0f211d6e58286b107b61df43ad87b10f5e1dac3c84b058c5a18ac3be864d0f2127c62a486af0d5a0ebc316862b0f221e9c3d787f10f621bec3ad877d0e3a1adc3cfca01156e2c1406481a28f2313cc29d85490d6e15442438b048efb1adc223cab714ca2b52212c6b715c50ade21282b70e9e2bb215bc55f02c6109479888eb0a76152456b817f0cee1ab430e862b15d21e44281850d15d62b942438409056e111c3d3851f0fe21df423047918cee1ab431686c109ee2b5c3c88f6707b9111e08c84a509ee14ec2a482b71e4a1e9c3d487f10fde1e7c3c78525096a111c57347918cf613dc29d8abb161a045c37a86f70fde1fa4375879102b227c403786950bd22b92798c4251092058c473c5110cee1afc35686950c6e0eb435146ed8372052406980fb035e01f40418183087110962af816315de239c3768aed084a27d43e5c71d06b51e0e0de87ca8ddb23ac27e8ad702fe21247b389f51e621bb43748ae50fe2295c37d878315d13d9e29d871d159204ec4ae86eb0fde1bd4664cb0d1575239e3b88aef02c6239c7858aec91cf2b5c0bf853b09ea239a52bc62b081612443568477087e1f7c2f0864691cf27d42a6847d15d21e0c37d87f10f4e295c2a847838a9a3ce456486810d5e0ebc1eb81a301922aaa23ec62b0d5a1ac4270868107ba035c23e472b8816124c39547718e3a0d523b5c62b01aa1ab4270847c8e9b297c3b544c9894a12d20b1c8e70a8a1d342af84c91ece058c47385450fba1d2c26b84e909fe1e0c7c087711992239455e8f750d5a01bc3158f1901922b02664c17d0a9a3c843aa87570fe21fbc37d878f0342332409b88f28f070b947ba87831f030ebc3574f7d826e045c29f8f7b8cbe158a3c1c7830ee13dd67a38aa48f0705f47ba85c70f053dd60be854d1dfe050c33986fb0dfe1fc43f486e90f1a1d04664833711e6085414d4771958e0e6c3b848278232158a3b8c54d11ee2c2408b853f05c11bbe17f87568db31b641f3442591d604dc0be854d09fa3cc437486ef0fe21f6437d877103420ebc47584fd104e151421284d70d5d109647585530902127424b8ae515d201bc2048424878f06fc1e34f6791ce3c2e28585578a8a155a664c53f1e15130628184c091cf171c66483528f07153456588e700de04dc3c181609993058c2648f1f1ece2b142888cc907363dd41a78ad29eeb0b9c2a08afe878b14fc1e24f679e3e058c264855f069e3d9a7b8c11f07893d9e2888f671eea210c7b84f7590861afa7b3c53b02fa15341cd8f671eea3bfc17386fb0226047c3f884c10eaa3d1c5328ab29eeb21147b8c6770d821ab47b4c69519ae18dc1b886a29ecf14ec335839b1ece0b9c08f884f909e1afa7b3c8450d7d3d9608f81949ec7153477d83af0d8127c633589f1094a2baa264c16310923c7c0be854d0abe1b042e383af07a22b2455581431df607b437d86ff0fe21fa43748741066e0cc426482f312ba23ac7b0c51119ad3d7637f876d066d1b1e00887a50d8d3d4609b815c9e97022424f80fa9e9302b407b4f4787a229727a0c5c715923ce62a68f1d1df62aac1d78a5c9e6304dc4ae4f2d8112143c0bc814d06a91bb627a853b02fa153409b895d0dd21bb43f887e90df61eac0d082b7075e121c574862b0d613c7e2e383549e3b15341e18efa9e17129408f865f096d3c1e20587308e5f143c04480fd01f6026405f804b008e10c4271817882c71cbc2a2874d0e5e058c50085451c022354783855e8f2b1ec43ca4f0789fa15143ee84a113ee154c03784ff13fa129429f811902b21bac3f7878f096e197c4f74e018a16155e0df855682c7058c531c1bd078d297e3f8877c82c71f841ae415982c6132c0ac48278a8a173c3ee8ae48fc315140dd87e08e5f298c4ff8a5f0d821cbc1e683528e5f298c4ff8a5f0d821cbc1b88a6313fe297c288882719af19dc35f8cd58d2a195c1b34a5f94be27d2669c3d30d81334609d81ed14ca0cdc3f987549993044c08f8b070983129c2604c1f894a13bc08f865f0a7e12da532c2e5076e0f9a531c3d3000a0f4c36083548cf319e42ec869494c3139c34a85e90825295e2428ae693e319643358a6115d51cbe39789f513fe295c0e085c713ea298c4f889f50abe0f444f682e503da) (ReplayFast.packedGroup 6 0x23ac47089768f1f1e3c5764cc9829e04424aecf571de5057e0af84a112b932ee2a0811919a12b5e363879a82bf33244bb8cbb02be2bbc78381bd13ea23ac09b84fd02c21bac2eb82b70a7e04642648ad701162b941f98ae699932bb447589770ac21eac3a88cbb11c2056265dc97712ba06f44fa8f070fa723ac09b806b0a7e04643e98ad782fa1ba43758f3f05fe32ea4aecf1915d6151c25388eb12ee2bb42b087a905fe1e9c52f853b03822574266813b15923cc46648ad69e63061c55585330182035421d846315d12576475897715da15843d5875102be2bbc27e895c9e4b167c2004f1991d625dc57685610f52175c0af8aef1e1b307c55d4f0795d63bfe2a184ff0aa53bee582853915cd325e02887ef8b5a07a23f4c62b0d591f8e3d886ac8f7710f423045618a762c120afc97711d6057c3dd878f15da06f424e89f515ca13ec0be82b7069a158456486e91e7e3d8a3c7c9770f7623ac29d84f7160a1eac3a88561856e23ac1a6878e82bf23ac0af8aed09ee15820afc7e302bd158647582b70fde15823b3c04f080115864bb815f11d6158458287670f77238447545618a0614ec3dd8aec82bf25dc4758aeb09e214fc08c8efb02be2b9c64b855115da06f424e89f515ca04dc211c3f302b61584264415f9df625dc4758aeb023214fc27882b715ce1fa40458ae507e613243c987971e661b340af84229df725dc4758aeb023214fc278806b15ce1fa464b855115da06f424e89f515ca04dc668c3f309921e5c36687d2992f23ac57582b70f561d441a68c968fd325dc47581190a7e13c415b87e909921e343cb85d71e7e1be43d4855115da06f44fa817d026e32ee0cf819301823d223f4c3f107e61fa45724c9795921fc609d87d28fdf04ec1a68ac88fdb14fc58287ab0fd71d443e947e98bde10ca3f3c59f07f91f8e28187ba856f0adc4bb47d98082011425f47c7881610c23ddc5430aa51ed622984610eeb297c3ba447d8ed611f23d2c53f1ee10b862a682e08d8b14fc36247a18a923c92330c4f70cc118362a6860c849f09cc127449189223c1a0e9c59903a50d8e0e2836286271644189442b842a10aa3afc2191e6d068e2a681a283e707140f9430183920c020fbc1c503ed09160e3824487ef0fa41fb43f987d20fe20ebc1c303ad118e2a58462896f129425b44b3894a12ca0d3c54d034d067e2a6819e834b15340d244698a9611a2233c54b08cd11862a5846088cb152c23241d58386075239dc75f0e7500463f180108da71f8c36946bd8fda1af23b1c7ed0ec51c263f687088ef71f643bd46c38fd21b0a3cec7e90fcd1cde3f487368a4b1fbc29247778fde1dda39ac7ef0e691d163f887448ea71d4c3e3478b8ea61e2a3b4c7530ed11e263d287888dab1e9436a456d8fd615b235dc7eb0d7515b63da856c8f371eec2b645258f421492268c79d09a11b0e3cd84d080231b0c0084c418b6a07e60e281f8983b050c0d0c54d03412c1627b85518a92154256dc37b04ae15f412a802106212b662a68efe8e83143c3a041df8076077a559c5ab1e750ff61f583fc88070fac2014111895a0442262c4a7098912fe25384be8987129c261444587de11121ffc3eb07fd10061f5840088270fb420940098012325a007c00f19752aae1e58c1c93e319f432b48e9828e05e23c7c78f02b9239e2058493086d215628688478bd21a523e5c185004d0e9e33f83a68f6319b433386b88f5f046c7bd479f8c221f7a3c8c5bb0be11b8e33b86e28f1f04ec56447738f1e1fbc37581588e0715a421046f590aa1a22065c0cb019e009a378c7c313e91ace0dc849f011227d421b817d1df63c7427083af0d662aaa2abc54d026e0682212c53f02321c5a0b1c55f02c60adc38184e9084a1444281850d0a121bd426b86ad0c5618b436083af0a761bc40bf83910f221c743b98ad900de155c5598b0113fa121c3304791884a1c0c3b7c51106a51d363f4876e896b129408c87171e4e12d237acaf715c22c1c37a88f48e07157c15b84250d820ebc33b86ad02c61ebc381874d02fe0e443cf871d0faa1e444ff47af856e153c21286770d82058c381874d07221e7c38e81c1075a31041a1833909ce0fb466b479f82c6109415b870306a51d36360884719ae0ce41a947038cee1ab431686c10e060e441d6874d0f3e0d3c1ee479f8292139c0dc8c408e9b0fb44734703908e239a30fc6150f5d111e381861f07cd109615b81630abe111c26b86af0d5a0ebc31684250a0e143c280874d15c23c34585817f13e21c743d8474d8a761adc47b8ae316122adc1c8811905ca1c5c377c6ef07cd10962af8163056e111c26b86ad0c5618b435783af09d210943a6879f09fe1bc40bf83910f961dcc56c806f0aae23a45844ad995ea2bcc4fb853f0232152c17048e98aae27f45598b0101923c623b9c8e311e2235417286d98a961b62378c62b11d22b6456f8add00de04642048adb02b2120c1f986f108461d7c3b9479f8c5a1e7c7868b0b02fe27c43c8871d13fd1d3626b86ad0c561874274850b0a0a2bdc5858b071606173c2a5840915fe120c21e83f308c21d3421046f98ebe1be23cfcae30d6e2b8237ac06f0aaf14fc08c81590e261c5a223c2b702c6157c2ab8b050dca111c5708f0d161605fc3d8871d0eb627c2223c5490a761adc42988f715c605fc1c8844714ae)))) (q (q (ReplayFast.packedGroup 6 0x4c270ece911cfe09e470e501f813e400405f4a6989de29a237ac65f0de940762d381e29e1f011c098473f8e7e1d1c1b4419b8b863c3a0c8c1910a32066a80dc5470c2a19b43505019825212fa80bc465202b14542a850138cda169425e50118a361b0a807c04d00a212fa7ffc7b11ffe1912806c6af0d6218843ef445988b21ea2804c4bd20121c7a805c30d0caa1aba804c04f0251400e24f9002a00f001c10550058d4e3ffc35250038bda10da52dca5b04b1377e1598ddea003011c02584be819706c40654fff8f3e1f8a7fecee5083a3b7a065c0cb02a106ce2a384be82a306c40da81b302a210e2066c0cd01a2009a7fdc08500fe009a7dbc0491f6d18ce35786330d613fe664b82369fef15cc1864ff58ba61d4c388477987e6102429b87789fa3061c0d9457d8afa19ba664c08b1fa106c60c1814f036115262a483f68e87060c6644303877e050c7eb81810e860c0c0d3419389d614ec37e8f3f05fe175c3d381930992112c2a847398cbe307c08f839505ea1ce27f9c277050a36b27f8c5d31fdf01d47f6c6d50f892576178859312ba1ca27f5c1170a7631fe63f8b0c9fd310f42324fe78c321a9a1c0cfd71fb23d8a124c249070137460a88dd08f1f12843c74fe5823213c40be870a9fc7034c0da4fe18c5a19023bcc4550e061de47efc74d0d0e108237ac4ef0dea12da413c53f0276209a7eec6190d453f5e0a18fd69fb711142994fd986061d0a7d3c0c91f4e069a7ebc3bf0fa13f561df870b82861c2c60e4fd3896e1ce639c83289fa317b424f84329f9f18641524fc99f923f447e78e810502343a7e8c26104ee09d46894fcf84d209ac6904fc99f9238a467d826f1c353f267e48cf904f6387a7e6c26104f209d474c4fcb84d209b475a4fc984ca098c67f4fc7820e05527e2c04d1f8716ac0f44fbd89ea3ef27e0c619053d3efe09b870b0aad3ef627784fd128116f62de85bb09cd3eee4a184f718213ee62d5866e88b31ddc22c4fab8b3a3eaa7dbc5a7053207a27dac13b02b93ece1f984c88f2b005412c42938526182239cc7950e713dce7b987269f63045c0ae4faf85fe065a099c69f1e7504b6099801702593eb63d68466885f14342f4842e8ef713b43bd4fab8b361a8a7d4c0dd08fd3e9e77d84669f4b046c0ae4fa3813a09627cec3ef0a653e66064819e9e83194c1c14af38c562bca79dc5370aa13ce60c083c103452bbe2fd858295db1b741fb45498ed21c420afc15f0a92142c17c815f037e1522574cf3b08a92b2638f84bd0d42049c7ca49f58ce61a22395c6ad0d5e18741d7872b08cd25de0be81a09093104c27347038a7a115438184b28e571e1438281a28de33dd40cf45c59e7e068a2a4c15f10922bb42a48ac90a8e25dc0b18ae702261cac3d886ad09ca1e7c35383ad0de2171437989f51e7e05f47a0472b82be15244248ac912ee058c57381270a8e141435084bd0f3e3e5435686390e552b9e2a385050e3e1ec435684e50f3e05e411a86409593057c0b68aed1092057c2a4897702c60d4457784f50a76151c28284bf0e3e16a43d886ad0d621e7c3ef86810d4e2b241d6837307a618144fa843f02fa2b9c5748f39090a3d9a7cbc7a70aa13e5630a84009f1b138421b46f192ee14ec1c583ad15d61bc27c5c40b08ed2bae0be81948f3f18543cf4ae589ae13940bc4abb80960ffa2a4c54915ca2bb4575853709d62b9c24483f30aa21ea42eb84c912ee047c55d40db88121eea06cc0d901b6009a787c0611e1d3d9e34f85509e1b19dc35645e58bca160a2a4caed15d614dc275897702c615247b38aef0e5612042a887a90bae3c322a4c97702c62bb42a48aea8d6716b47aa454992ee3d9c57785ed02be143c2a4834b15762b2460f878d1e7e1aca3d6c7db0f593e067c084b69f0713247c0c5d71ef71ea42a84f75899a118a7b8c4850f753d9e1a8815e9ec70efc0c08c1c9e5f15147974f498096100279dc3f1022612fa79bc3d30d5d3cce00e81289e0f1abc35683af0c3a06942328efb8fb61c022b1c11b0ac523ae21f862308ed1f4e01081288ad315a425944738fbe1ab2211cf2b08e611120b0c13b02c10ade204846282bf057c24082b708461e3a395c08b0bda03f407d84330096026405f442395ce0adc0af848111d606f44fa8977026e15042a286e515ca154c27d84ff15d604643e98422888314242a942b782be120415b8aed15ce12242428ae515d2022c2f688e70866140422080fd00963d542d286488883057c5768ae709122b9424082b7011617b4219848515d2070439580d5088203dc705c04b017d370609b817d033d1dee1f984c908a61c0e3bd87928b9b14f4381415f82be12842e6470387e61c0c26448e189fe0be20afc15f11d62bb477d87a714be238409a84cd027604dc56489f507b21a040da80c101aa2ba46e086b491c323844758aed1df61eac3a884f702b937460a780269b83187423340ab8156009a668c5a90801322e1f98dc08b9b057c2e6878f8a8a15622e6caed0b9a3c1c4758cd102b11736783878f15de057c15b820d191608d4117808b1c1637446fb8ae50b9a00e4798cef309720bc278cc43d08c53c1e0af8aed11c23c1c4fa806b11d613dc4bb85610f4e1eac52f875102ba03f407d84cd015a030406a87a115d214842314f0791d613dc09b815d19a31d443d58efa91c3) (q (ReplayFast.packedGroup 6 0x10440345111850a37ea887c65f0c192c5e1dc8b1699a312fc668871ea21b01340f0491f923e246a885c06f053544260a183b90349441e07a80fd0182120423151058c320eb2881c17d022e3efa2dbc2150b6d327664e8f54a2030d0435750ff873a43ca87ec8e9004d3d760a183c31e3a07b47ae50d189c2135c2f690d0a1f712140648fe8a1f3050c0d350f7890a2d9287ac2f30651017602e8026a1e715040598196a1e30f5c3574b1787762c5a877c09f088943664e4848313ad1e4e1f9879321d9125686c862b092a14a423b84e10d5943b624180da8b8b17143aa446f88de139a875c49f0c910f16277865f02fa047c1cd83c49e33121478c50e78c5643923c9c79321cd43a61f990e789de14f425950e58d020f3435a43fd8b4a0ff2871c81907ba1aba870c4951dfd437e3018444a1bb3b6c2288d34a1b71374356410f87da043a22bc60708ad1eee30e87baa1b318ac24a83a10aa5435e34086ac9e87125c7a14525887a149286ac1c500b202da85cd0b91031434e1dd83b916351c2e09b870b183a0c5c3d150d1811610da3c9c7db0f2511ee315847a964f0eec1da8b26a19f012486046b380a21aca866c6390d59247e1f9891ea19732741fe4515809a079a102c04d1ef1080e101820500ca001a22dc0a904b9115e22b851508b53c962148f24a19316a40258f54a18f13bc27c8bfaa18b17f412b50c3890203f2860c5ab03cd11ee24c847aa17f18bc06b847aa17b16b422745578782155a85dc62b0d5a42e63cf86a68afb15c42be47d98fb205e278bcefb08c50a6e1da81370aae3c5c14d50b787ae001285ace311f963a22859c25b0ae207a2858c3ed0952139a856d0ad090a271a857c0bb017a009a474c505024a23a2856c48309122762855c4d709ca1a0477e44df89a6137c0bc4e259c4a42ac13c82611d4942ae763826d1d1942a6854827f04ca3a7a854cebf04e63a0a853c1470221427e0a5806899bb33b466e827919c5328e0448ca3213d208621b84310b3e3d5240cc62d0d591496252853d0a4915a6410802680f7206401340798ad21082000c079000201ea852c3cf1fa1428e340867d061d15560a983d50369135624b855509aa136423c8531035d3ece29e8fb29f1f085c7c7473f85ea1cfa7d8c13b1f61173627685cca07b13f44fa4f818a6e3e027e5c2611f953eee7de8fba82c313f40b04aeb8a762baa817c5c3205d074e04e903c8387070c0e94313806e0c4a202c2cd08093e0e27585371f05179627f85e4888315142204423890e102423040a58a66029421147b5887a1ed2850c187035d399621e90469c2f12a41f685110cee139a651c57b0aea32342f8454389fe150c25e4c8d893e424a215cc8d1cca10ac70b821b1945427e1f583ed0a1e10d284ec4a907da1a4434584e6a1370df429950998df20662046c50f07d60fb42f6808ca11b1a048465097890210bc84ad095090a122444f5095914e121c44e44598a72121421e84591e75424e1f583ed0112143c21850918932423e1f783ed0e6139966468cb71c5e0844732442f87d60fb421750278a6e409c79d508d829a139a845c39502fe0652586c5611e462c32844c11b022e2082099c133034142161cd9084a10f0fac8225085823e14fc17350839af20c746b85081911e0fcc44b507f8c3a172c32045e58a8612fa1b5c3d10d5d0da61b5852306d117762ee85e48d8b13c4362507d8a160be2825c0a30c02412a83dc04b20f316947aa50778c5218942c1475f8026005406f4293813a0a4a2aec05b0ab907160e2875ea06301248185075813a0952839c5a120e301240f2506f868241b62df82048aaf06042ab5063810e07023bcc4f90ef108b61169062a0d701d436a870e855f0994157506988a22bc2833c16d038108062bd8201004d41962df8208849f164412743018c9e041418050638b7e017c10442458bee0912830c5c30409417e02f8206a0bb16fc103505b815a3f3a82cc05700e9415e123904e8b6f01642db50558b86081a829c05903f141462d785d2a09f016c16385b78b6e07da826c7a71e7713ac79d44cf8ba61d4c38d43338b861b7a198c333099e0cc27fac0a3059609627b9c02f1de517e62d785f8855f025415745f98b1a3fd401a8ef2855f17e415782eb1ee609127c7c05b1f1d412e16982589f1f16d42aec2b305d63e3c0fb43598aba0d62824c7690dad411e204848708c5411628185470cd612f2216c42d0b3e01142014f858b0e3e1234fc4c7099a154434f81a081071414041812702f1410e6908e29050a3ad2820c25704ba0274152503f808a167c2168400a07b0a2c02480be9c1f21dc4078823104e22da64ec5a50b521a8a3bcc4890ef1323664e821d042e08846464c9d9c1e087c1098c9c9c1f383c648503b8cde1a8a81cc6011f4540de09d87ec9fcb0f0c7f250358046006405f5033831a14ca818c5a703c93e062758f80a05f0b34102413389d604ca816c3950f490cae32f832a9f5f14ec7d786fca0572b1c17a8ae2a0533d9c0cf4f3d8a8e19b479e84bca04f3c8c0cb4f7b85fe3dea72cc86f0d710cae60f811f0f2e1cec1954e259c4a39641338e32a04b180412b4e0f8432383a811c9a1136e0bd44d64fd797062f5417a8bb08e7f06047eb83bf0e7d3fae09d84f71fd5387670e90231d56098471d502384ce09b471350218042) (ReplayFast.packedGroup 6 0x4068e28de70b2246ec8da8dc90c0e097c8d98103045e08c464291a31bd246f43ea8101237d040e6f68591082a07843db81e30026005c026804319e215bc2b985a11aea32142288de900761d847bf8103238637b453d82191bae0824196833b0602378a080c7c11aea01241fc403b807604028e2d1b51b921fbe028825f0fdd0fe63b183f8a3870c7c6f1830f065a0cec6eb81f980b216d410c81f8a37746d46e4860704be468c3ea804903c2097c8da8dc90c0e468c3ea80491f8637b42c791bb190a471477b85a10b5a37a46f391c307f300c420e83f9095e04c40108032a38b46d46e491bb190a35d48de8f6f1bcd46f612f91b51b92181c8d187d500923f0c6f6858f237a470e14887c5237d47062d0844ea37f083411182311bae37a42da841d0ba546f6016825f236a372430391a30faa01247e18ded0b1e040420e82311bd146ee8da8dc9237308bc8dbc25f008607828dac27904da37828d9c25f0b56113c8d8d1a30fa946be22884b1126d46b689d85d4a347468c13f82731bc1468e6f582651bf51f566798cf704ce33c227fc4ff0fa945561da818122a915568d18a6081a7034c2aa42e18a7e04641da839105c1335633b8cd4a3570e748d4c2e307cd469e08c84c8a34b151c260866b208a1a840278f94a3471e3452f90ec997704dc65d45dd8d2a17741a944b78a7e12da8d0c5470a65467e79f8976a14305240dc90a0891706fc245519d8a4e139a2a9c5450aa5466e13f8cc4a3230f9c17486e6a2ab046c7df45ff9e561772222c5ff0889429606990a48fd71fac37b51258b561452877c58b22a93a6e0c383d3070932ae74d841d1955404630c91248d6b0f6c35a4fcb89123cea58bc7010fb61bfc2a68409019240442344ab58fbe2062207cf530bfa103c12d4aa987720ed45c64aa7942e0fcc50e4aa589560c42511c149035d28165528a0714460ecc5024a0787620edc5034aa5876a2c5a504d0ef0a6527b61398e1a91c72c7c50483bf16311bae0a6814907b911b6795846d0889147655a851d1e16238a28ecab512de057c3c781bd13da1bac552811707360b9c28e8aa68dd71504557451d873645741da85c71551144e09d8fb1022e0e6c37486eb0f320bfc28e851303293e2e2e390250d592ab65588aad156a2abc70fd0ed09e614e48c846238c463f347e58e808c4738a472282671c3d05a63118f8a80fb01f4044816910913d9629f8f64a33308ac832519782ea059c2734a8d95162a3435b8a82a32b010409851938ce63d727d3c4091f4d46463d68550a31f187435651598a9a1e043c286c30e0a45628c6c3d90d81462e22085450cee433435f86a0a3130edc1f382e9230944961d586a698ff045c63f5057888e30723b9c11b0ee537f60a98a5886c70e4489240a181420d8a6efc2cb0b7e1b7a2adc44908360fda245c50b0ab5117e22f848a9bab0c6c18f8dd49ab3415c0ea4d539aa637f46ef8d589aa7354c15d82c71bb1354e6aa82b51aa5461e6f8820f1bb5362e6c58039007a36d26c5cd8b007638fa8c2c0c9028606928c1c62b08e546060c181ae8ee71dcc53044d5892e135278bc0c90776068c34f8f168297052c0dc80cf035d029605286aca2ff16a47a45099a1321e5a8bec109031945ee29b85390a762742814c17d09ea14ec8144f7b89ea14ec7bd8aeaa2f30f4c0c386af0d62139482581b6a093162c20e800120920fda8bbcf9b054607828bac0a304a945ce25684a702611f6628281270fb145c6329830c94d7151c80d8a6b0d4145be0158074a087162c0e283f70ec61c5237ccc1f023e1e5c37c819099ff410c67f4f2f837a3cba8b6c481026545ae3158f0ca2d3006c1035167808645962d081e6a2c7114404980b480b7016c15981f6a087458c821827504ee34e2821d1631a560a04821516385060a1413c8d2099ff458c67f8cfb050e410a67fc27d19fd458e7188d0104f639128b0c3c906ad457e83b8640a2bb045c17044e38a8e1a8226ac0d509aa06f4294852b08f2138c0d7515b8b3617c28acc51d034d01de03b811b07f13e4600b801506ee0a247c851578056161c2289155883a0fda146c28d1ef140b60bf902ca2a7180c12c515182323efa899c11905c143460c083b50345405e0d281a3099644ca233c701202e1f6c263846689ab06f426a50c7893e43427d9c4f5218d29862768fb288b7180c22d46798cf22982564c547159132ee2788cbaa29f0ee41dd8b1c95f313cc57c514d819211928a5c2a31f360a7267fc27f19fd452633b86950bd60d4a8a1c0c92285451e3d6846298d331a42995145826e06928a1c3bb0349450626c8348a27f0f045c24f9d89523e7289ec5750b0219ba378c4ab0cdd148e0fe909e8a3f297c79f85230a3e1bc289dc7630f8144e61e88632a26f14e433051358cbe43a280ac7011e7e1f6c3d3901508c5119635686af0c3a0ebc80b81a30a3214842a887ad08c91efe3df8582a26714642a8513194be1e9c58250178e023cfc3ed87a7202d1cc624c8730a25f03c4324512d878605f460e512b8756057a38fc5470e3e1a94089838b15d544a65b28395176d449e80d87b10d7327c435c5125872e057a0ffc3c903fd12de08c84b6a24704645b3512197720efc5ca511fa036403288ec61d21ad446e2448b2aa233042c88bc04d026144561f988aa84930f441d58248a227))) (q (q (ReplayFast.packedGroup 6 0x12f41f5858293fb151c25e45898b12107401d49fb85120ddc85949f9845e43024fbc6a313e718640b141e79fee079a4f7cc93042a384a4c0c5eb0c9125fe00a81e892fb1acc11b497b848e3dca4bcc11b1ea125d61dd88f292e71e643c690e892df403c7e149498a7e333203cc4ed07e6120c2048078834305f457582db034123de275902c8e931d242b38a6091eb3c541c447138ca63bd20adc71302b523c60a184850265235629d817d1ece3c7240acfdf0f011df63f584248ee71e1438290d08df700c487746058c4218122afc01f004a055485843d1878646121a1ce611ac20afc7404303830217120b1c6fb06060d0c0b1815f0a220d3c78686c10cee157c40c8c85102a462c33b88190fd23c3440a897f12e625bc35f81ed05ca25ec34a8855215a18ec73143438df61b041d78f0d0cee0c0c2af874f06861a3c0af81630fd217a440c863707a21a8c27182e5071625fc4be877d0c990d0e18186fb0e9e3c3436086770abe252447b89810b8e1c741a1815f07a21fa44ba869509d2140c3b988f511e223543be914c8ee727cc3be8979229a27dc4fe89ef13f201bc3b949f3958a2b844ff9155160d2606181835292f327ec5588afb226e2b723bec77d15e6122457d49759e1a189c31086690cca42742c149498df63c3433b850d0d2a127c3108627085e0d9247bc3d706a50ffe02783fe91e705f4278915091df3e5435048ed8026006c05f48c189ee3ec2429c17102ca139a427c7490eda0cc20c6c023004a06347ce48438af217c239dc11f0e751bee37d830306a91fee80e82fb0d451cee29f86f48df71bec181855f02be058c35b897f0a8a1b942e3871d12f225d44a4910b1c0223022e2c5c507cd1bee18181631301147637d81a28607147418180048a6f14fc899451d8a3a3c2c29b83568e3f13c48aa45a98fe21c4c212451d860608340af871f0d5e1a045698a5d0a3a0edc428911f160e1e7c80686c1161619f43588ac50cbe16a44bf811f0736421460f89ff0f2e061c8bc873b21ea0e222d4cb0b160e2b1432f858515a6402c570902505ea3a3c7668ecf1e223ee42d487cd1c6a3b2c7ab81c28e3f0c0c35786810d82057c35b8ad514ba2adc1db8357158e1c7c8058ae320560e341d68ec88e3f1b045638853223e2c24357868115aa260484282c11401158e0be8fbe86070c0c29b85631e160d5a2b1c3030a6e0d2c19c83450e3e158c47287fb0dca1fa435688ed11e2187489388f30cbe1e4c477456389fe13f41d7884315860f341ec8adf13fa06042b18fbe9087057c42183cd07b22ae44f782e112e1210e27e83af0cbe443c1e683d913e640b44a4471f82be2b1c47b84ff161213c41e683d915c64554500430382be14dc1d7830306960ce41e6871d21ae1c7c4298ac7161623dc5718a0109ee45548938b088e3f1adc56288f510a227fc893910f160d0c0e29b815f06060d5c42186b70e3e2b52326c3e70c9a3cea38fcac710a6057c4c0853b109e280430d90850dfa3cfc58482ff0f4e141438f8fff0902127c57c8550909f057c563839b10a60ebc1e98ae32056213c0bf8b09155f3d9437982ff0fe61d143ab8aad86620da415483e6908714dc0af8ac516162144569884307a62b844278b070cbe25fc60f811f0f2e1cec781484f875a21162a3900490872c2c569867310a2057c1d789ff028625fc30d90850dfe2c1c3ce876d066a0bcc89386ad0f3e431c271864115ee19642e584f913e914de1a8834d0a6e1fec4728f0d0cee1afc477861d0c56452442a88f10a0623b44798555023e230229bc34d06a21d3c29b45638236045c4be4537908645ac2b18b03159e3c3433b813b0bd614dc42a869515f62bcc28184891602046c1f98f828ac73c3430e8562908312142b045638cee158c42286bf22922154566850315962b4408d85548ac704ec42085378cb22ab442785370ac5213e335884e955b214435f48418cee452442a88410efb2ab4243877c955b2bdc2428af09083140c274884115ee2ab457a48418a0613a409d884115fe2bf4556c11b1e761d947da4841a1da1e0452f87510f4e05744208a7b8a721542421c8431e1a19dc30e8a7b158a1afc3158855157e2b0455e8539090a44c48764a7b9086462a181c3030e9e0c0c39f83d09083044c08d84c1160d1cfe3168f0c87a3210428e8f0d0cee1afc30e862b155e2154558848515590c0e181851d156e1adc0af430394f6379c0af86b707ae0f6c1e88ac510a22b4c4ff8ae10c5a20641c683030f3e1cfc0608641047208ac16e4de7958e057c1eb83db07a22b545008ae31032050c338856b1fb23c226f1c4810c8931be26b874a94f73c2c1eb83568fab0dc418643f98b3e3d22080c3f9020209cc13391b504be372c6fa90bd19e50fe6080827304ce46d412f83f91b9633cc8e08df887f30fe4080827304ce46d412f87d5083a372c53d87b703c2010c6374dd78a0a12f23eac3f9020209cc13391b50faa372c3db8cf2860308641804c85868241823eac101236a1f5401882671b9629ee1178c868fab040413391b50faa16d453d47d58202099c8da87d514f7372c1118dd88fab08342c8810104e6099c3ea8c870ba61f043b183f7089233cc0778df68fab01647f785910ba50fe6080826704e237c2180c5b5083a1644104c4cf0389040e12f81e0820304046f2827d1bc1) (ReplayFast.packedGroup 6 0x6a4036888b00f622ec24288250ac21eac3a887a714be070409a8879118221b209acaab01823fa430e90e480f72094456807b090604d203dc4ff094201ec09ac6e5114901ee40883eb0032009445c812b0232322a037ce951d0a09d4710406d80f601bc03686b70ac604d40a986e5191a203a0a9c15302ae06cc2af86e5116d06ce3be813b0dca21da0a9c50f0a0e140435b856310ee203c2d488b6826b144c35b85630dca1a0440781350a0222dc170871d106904d627e817f07d642c40a98135106a1df41da8fbf116e044c0d945638dca208a289c4a907da143c84644bf83720524289407b80de01b403d8825097e22e4646881105c220dc3be813b0e3a21e225fc4bf0dca22ea25fc5010ac60fac412853b0afe16042bd85750a8e12fc25e8f010226196438b86f70e6e3c0c0b088788ac714042afc3eb003200942a390188a371f9439a8f028a270f6c7f1406f80de0d7c39e818c88c30fcc25a416189520fb4282908c80df01b403d835f035215fc011857b003e01bc0b086b711461d6c38e882304ba217410588770ce6102427c86b70a960fac455854108c21dfc17f8717022621ac39c8513116e203c231c50503651186241843d081243b4230846282c30d7c2bf80230af6007c45d88a50e3a13cc243875b104a217c12e820b0a7615443d38a5f115a399423090ec80df01b403d81a900de06a403686b7114620d420488ab087a120c0b080c910ba42dc43b838110d5058641a81a90ee6118a037c8bb106e22942798181090e22b421e853910623c5c3d3885f1e7e42dc56c887880db01b403d889b0a362264037882b1e1620140b0835a80df06f441d889b07d600642bd8575003e3c2c79788e1100a22342f8808f2102173c0378cce8a3701ec03681a911361dc4415851b111a102427a888f10621e9c79f8a5f1ec63dc488e88708a371dc44158ca3100a223c29c84850cc20d6c85b885680db01ec44d81a907d601b44028f0b113213d4664888d090e223c29c8f97111e0fac664888d08120d7c79f8a5f1ee2399430e90d710e2146c3ad8f631055146e2bf80230af6007c42b825d0416118616382bb058a396a036c07b035201b423088991136146c39e882a8a37128434381611dfe21c440e8827112d1186447853907d6332444684870abd01b61f58cc9111a01ec0d4806d0e3a11843ad885688c321c41de889b027619cc204881d111e10f4241873d113215843d387f314be0cdc7b882c708c501b603d81a910560fac664888d113613f4036887102c222642438681216e453442b416189fa128477f881d112e046485b88570782158a036c82b026e060420484fd02ae152c1f58673077e3d8c7df806d0dfe044c3d986c3113212942f2889680db0efc3398137081213f4106854b1ec60e0437f87010f3a1d443b686c30fb640f40b083370a36310c622859500da106c118846108c6356461c47b38a9e07022b4d14d10b5157e4328b0d1039142621788a082bb1024243901480f705743a7807b07d62264402881d212e10bc82285091119142e3d388308a13225c08c90811f050f1e24388d483773d9c4bb415d8e9e06a403d815d07d641140dd8a5f111e04cc87641bb9132121c826889682bb323444641338c3a3c3203dc3eb00f605740dd8181026614241e38801208a142c40681350ffe15ac1c686fd05fe3d943fa43c7878e04ca284c15d02660f1c19685090cee157a099c15d026601ec2b4880e82bb04cc03d815d14c6203a0ddc13300f620d41e387f6826706ec099856987da12a4288908d0cee0d7c871413380f606ec3fb8181076a06a41f59097208a203427581330cee1b040a1914d10020f5c3fe41bb80f606a41f5815d0fea411484b871d1e1a1b8c1c8880d100218743fe8f3b0f4e1ecc52f875d1012299487687f91992201a0aec1491c2d01ee40f8a6302ba04d4265813b00f615a443b8abf0376143445b88a30a7e445425a4569903e057409d807b026a15a421282ff0f52425c79d45698cee42c4281871d10e905760ae856902ba207c531880b09ee14ec63f908710d1057627884af103e298c3be8823212e3cec3d5875102ba422440b481f86be207c420818d8a8a0632420c84110160b8441148418dce3cfc3d388410ad2425c2b0484183020ed409b9097026520c62428a7a903f06a41f5904510660d7c409818d084a151417f8835105e1ea4420442f893e10ba405c3eb208a22da2b4c3eb00320094011801f208a15a203dc019004a008c00f918d00f515661f58019004a04a42f2450b8cf62b0a0ddc5030cf642c20d4c81f112206ec40583eb035222c427b86b70a7622d48229097115e2c1408c87a90f560bfc3a887171f6a22042e3887283531b9444f88a709420fbc2a284a90a6606ec40585530ab23bfc26b88af0d5e32ec0d4883083772b2c458850b10ce06ec17c486787da12a456588b10a164234439881f11220fac4188acd115e1794089886707360b9c2a088a6959b22441f684a9159622c4285908d10e62b3c40f4acb91220fac40f8acb116a2b344398e17208a05244578acf90ce42144184acd959622d428884a907da4232565c6b711212b1e0c38f9c958714248584ac18466459a55fc67b02a7054c8584abd8902424c84a4ab98bea164c3058f591ee52ade2fe8ff4956314ac3534a018a762c323dec5470f7a)) (q (ReplayFast.packedGroup 6 0x3174017821b0b2e1c3c14880350396129c26d84d318c20a842ad8c5b0b3e012c4108402845b305c16a822d18be18ec60b82d5045a317c15a8c6285ab305c017821b0b2e1c3c36a80350396416461885b105420bf431c82d48b6316c460b42d598be305c16a8c628b63086c01785970e1e1b5482c80e5186116be2da85d285fb00d412f81cb184a0a8431c85f918c508b601a81cb0cc608b415042d5805e086c2cb87090e4e1c1c7bf803504be04e417e8c4f18b20b5439942b5805e086c2cb87090e4e1c1c7bf803504be04e4627822b0b7e0bac15382bb0dbe30c209cc2b50b6d000610d802f0b1a107c82c85d30baa123403a8001091e16bc2d985b109fa10f409c86c30f0211a2116c4a7082a10741164597806a097c77985970b1a31940ea8c5e8cc7129c40842d3894e12b48ca422d87fa316a0fbc41d0f65075625584a70b3a1a3c337403598a607dc01a8c650d360b4c630403598a6058c13b8279184a318401a820d043a083c10d8c5f189e305c2df822d20be0174409834105bd00d60ea80348c9f12c461a41d5864e202461a4035806a165c0fb81d50e1a3d14253907b18b612ac4048c350962198c5b3864f18aa1dc41f18c5883ef315c13a81628257016c0fb812b1861204e25584a90b362bba01ac4a7007a00d462d907b1849204620a841d1576316a406c2a102c52026023917282d703b461e412b83560a9c1ee4099825630f202ec03f095212b404c805c8257129c256816b0255201e269853288bf112422f480384c634e2400c8011006343c1388d2090070a1c1398e80900334ac744826f1d691ffe3ff827704fe099471147ff8ffe34041308d1a8fff099c13c8cf88ffb09dc13f8c4c8ff313b441c47f789c21aac23b46138cfe19f430947f5a1ae0f723c3c68107b90e960e183a51dbd117e2ad841b1ebe1e1c22f47d5940a238a3d9c0312085148e0189048866700f419941a9851206a203cc53d00f1020604085228f5b13c48d347998d023e2a2adc5910ab51dee1dc8a06848b099c12247739f2227ea3b8c3390fa912de27884b682d310fc0b4403b8b2a00ea399c22b20dd1ad602189f885330a6481840a98152437a33cc0a922a51796847801e8b9f424400f45a985961b7c2bb8ff48b33007c33c457f89fa3efa2b4c505159115662a790ac8a9314f43bd45438116400a0ffc68303fd144e2a28fe68a0305cc11b4475841601947a741bb8a7606ea217c1490106032a1e5c14303410a9667f82a502c50bf61f182fc866716642a481c285b30b6419943a58b263bca122c2ad012e09121bec27904fe33ba169c27902c506a60f181e10ae20e92047c5931ee50236169847480f718d435a406d90ea1adc5d786bf1e1a19dc5d0861d0c5621545d384851c3e2e6a012c0c90776068a011c4ef094a152c2048972803f008c40e801f004601b4012807b0352226444784f5087a121441887a714be02340648f4710ad02367ba90288047023400fc4a10aa6135c2a28e01004a01b43728513033a0064011801f1e8e1abc06f837506fa3f9c0b1903501ee3f24117808e831b127c2f8408d80da009403d85c71e8e1adc411887710ba434c0be867315b23d7437e8f3f107a175c3aa91ab10a20eac30c8fe70d46151c4558659116e383c874808d114501b6012819d00da0f2c0c68888879701b443d86b700f500962b4806d004a140444485431036200c1f784a90a8a156438e88830a6621bc29f811902f61fc43998826804b14042b4842f101e150c03d86850032160401285751046157c45b812b023222642bf83cb10d619bc32f8dbf07c636ba2bfc55f116e383c32f886a885f10bc2a1457b89ca3cda2b4c5430582150c280806d0fc22222280c5010a85158e339813b0f31157e2a38ac68a0301ec03681a907d60fb435b887b030e2b1c1e98f370d62223c2a384d709ca187424287c3036e039c28080eb0861150e03d8543106a1adc415454380f61a141f5878f0a8644f42f2816d0ab1150e289817b102615141f585430d4a20cc1c58a691051144e1f784a90a8a14ca099c17d034501ee099874f00f5142e0b181b38a8a4042099c1b3026601ec0368889106a226428983cd10ee202c28588228a271b0403d450ba10a21aa284c1011bf510be2a28ac6836704cc03d806d0366298c44441b399a601ea099c07b03661424669806d035204cc217887c826712140998e1e8a1301b4669887e836701ec786842f212a06a430e81b3105e387c41641b3885e142444e84f3212a01b40d481b30cee15a2284c42f212a06a41f590450a16297c3d388311e7613cc284450b8c3a10bc87690fb0c5a2162280c88d112e43b43d68f3a83db13cc8768a5f0a1506ce43f81538cee0daa09ad197038101ee03d806d1e8e222a03dc07b115a01b444581a902a622ec64688a5090604d41608836826b06fc0d4806d1116217c09a8023003e067406f84a11aad054e412806d111601ec160883702fa06a4036888b115a01ec42f82c1106e14e455e843d1e2e226a09ac0c10192428441b407b835222b421e806d111615ec00f881100f622ec24288250ac21e9c79f8a5f026a054c42f81b3106e17cc43c820b03da03041e98fd083db0fac82388a5093e33246ee81ed107d06ce09b817d1f31054e4568485104a15843d58751214a20dc43684f7022e3d4209ac811115a) (ReplayFast.packedGroup 6 0x1cea06cc0d902a11b76282826c8d1b0404354868d1bf51b0e01f80be8d5304046f5468d84c2374a1bec68d06fa374c13b8cf68d1b372c8888cf28cc72c444c1811911f109ae3ff826a84ab09548ba8657814e06ba136c547192e09b2262c5470989193e7468d1d04fe3a922fcc5f904ca09cc6d645f999c6099c67644bd84ae09542b8897e84db25bc25e426b84d609b414289ec84db33ec1368d0e8bcf005c05f45d58742099c6c945bd8b7a17c22dbcf23106116ce00a90208083010409445b18236165a2d7c5ab089d165e1f984891f0516361368dac8743367c6ce82791b0d0be61d082f88a4704dc27b81ba899f1afc216426b8ffe38c4744826b1a5512a6254839b071a26da254c9a107222d7a251caa914560ec4519418b84b219e412b818b0a6511d62f38f04886f28143ea8437077a0f0c5164437a27e2892019c09f006510b62868677108d100e1cd811f1eca0ff67938a6087ef164401b83f687bf01642da82191fe1087e2c6821f1de50e1e3328656870b00ac86a4361823e064a188cb33141a2c4c5a48b1b210a263a17ec68d2339091613382ad1eee091216acfbb1f7a13ac278894485a71bcc265919e8573004c79942b582fe29a214ec11f022e24aa14bc0150fa5052e0a587ca8523046c4df4289a02619042cf859d097908b632c8fd2844b001c23a4179909a05e2109c5c10825081608b857e83d30a747e4816283bf0a7c311816283af32c410c8eb2839b12b4552412f85760baa095c5f50399016e10b805a81570a240b1409980363c6a049c0ad1019011625384db09a641e41fe8045086d01762e182d7041500ee112905e806b020401340018002311c01d8ac10002311c01d804318a612ac25384ad18be017462d8035184a1ad463282d3045e30d47cd84b118c2114454e8b73042e0c7c6278c5506760c3a01ac001188e00ec01a822f0f6d00ee01a8c530002311c2538c170132055c0558c5f0126088401d8297184a318409586b318b504ae2288522815700046238035182e314c25385a103aa08c40b58c650f6e1ee47d085150026309414b8c5b186a318422884b1153a2dcc10a831f189e315419d9198813300046238035094e02642d081d5046205ac63287b70f723e8428a8029184a097c14b8c5b186a318422884b1235e077c5b98769022e1b8405c40998002311c01a8c1718a6317c110803b184a024c12f829718c2161c02e8c5b083a455c22882910f9e1f141ac85d28127317c01d8001188e00d460b84db09a6325c62d8435083a026434d820518ca024c61a409998b630946298c6104fe41a2049cc170002311c64b8c5b083a314c11084a70962162454d8af50ec2088c7bf8bdb189e0b8c0e2403b98a6305c1108001188e00d402482950cc61edc40481e91f86325c1118c350b0a319462d8c4f0b1216d401cd13b0ba500d625684ab0a5e00d401c8386806b315c62984ab095a0c4462a803518b20f7c1b0803b0156305c0008c47009205ac62f812b0cc62eca01dc4ad0002311c2539117184a315c25584ad0622315401a8c5906c230d40c78317132500d625584ad0622315462b8c530002311c01a832d0126309413d8341189e00ec021804d182e30d410a818f062e25c40ec8960807730940008c4722ee05ac1178c5f182e00ac01d40938156305c0008c471f6e3184024832d18a605ac1a08c5f189e08842c3866300b216d42678c40806b12ac256831118aa315c0008c47094e024c6128049025e0c5c18c8035186a0264632412f812630940558001188e012462b8c5302d60f94097416b84624592097cc170002311c62f866316c204ae25384db09a61acc21a40ab8002311c7db8001188e149c35a86a88127000462380ad0126305c021822f22ed024e05684ab095a0c4462a8c570002311c0498c4f0156088c095804d22964432095c001188e088c6298c5704f602b461a818f12e225848a582210026419462f40ab8002311c1118034812700ac62b84ab095a0c4462a8001188e129c0498317063200d461a8c65009a026609783511f71024e62982150002311c25380930d66317c2da8c53042a016462d841d00ea1b3c61e8f7f0255024e0008c47094e168402e823103aa145462d8a7d0c9e319202ec001188e129c359403b98a6085402c8001188e129c62087190daa01d420a841d1eda316a01cc30f06720e1201ac001188e0c5c18c8c35224a3192000c001013230d2000cc3d000200e46328035039603b401d405b8b6a016a01dc29d0d360a8201cc0010072039c61e4039806a097c01c809318be163419381d70e1e0a44000805d18b600ec20c8c5d01e630f202ec001006a14bc29684a9095a011402e8c4f00be42bc055405d8126317c2da82130002011438887530e0e3dfc01a81cb094e314c02d8c3100ba100c20a80b480bb169402e82a0816b163410985ae813300040208098812700040b584a7085a316c61e81cb006a00041698c35184a00f412f80f301ce3174150829d1862112c34d809318ca02d436e81de82d705ac000cc53182e00bc01a825f0436165c38387110e123dfc3a98727045a31740008c6302720bac62782a7057231643998c5f0b1a107c8284001982e08b462e802f0436165c38487270e221d4c38787890daa00d412f8c1309460ad462f841f0002175435b82f0856b16e44098c17045a))))) (q (q (q (ReplayFast.packedGroup 6 0x2484499893902fe100a102cf0d0c56007c3138621040a0e2c42e420586a63c3410286590cd21994362882702fe3962102c11909e217ac786862b0c3a12bc09686770a7e10b443983ad0c3219242408883084a28042a887ed0f5204ec2eb8204884b046444584250efa1bcc09d8a5f17462e748768ba891172f045e68555178d220e08c84f10a7e220c2a887ed0f4e133409d8a5f16a63dc45a8488396f62dbc2aa8b7490e718b43158db90d46432c30c90cd1b6a058c6d18db708320b8c59e8b39090a2cda434c4af025a19dc79b81c110d221c608f811911ad21a6786862b003e189c31087eb1af621761ce81630c3221323f5cf0d0d820dcc1b883ab02c604046c0869b0c56007c31389f10c3d0576064815d004908161028b8885a705f416947a5a082077a169cf6505a61e923d6c33105520da2395c52f035d1bbe1c8839b16b915fe1c8839b1205148e09b817d023214fc3f58194887710f4064872b099a3c1a1ebc6ef21150a6e1eb86c0840b14fc4888b8707e61eb208bc29b0a46219c08b8943169629441dd843b022e219c4a1852305362d2c52883bb10ca3cfc3aa8205235606cc58442058536148c08b894310ce29445a583bb040a10ee21d8c10840b045c14d85231286219c5288b4b10ca1c043ed8495181a1b9442f90d717fa187443c411790ce148c14d811711b623f40be86b7128212542a286e5127a1d2c49880c909ae220a08bc8670a460a6c08b86b71692293c0be83bb040a2dfa08bc4fd0a46219c14d857f022e171c44881b302c646ac3aa87591e7e1d44432885c822f15fc24a887111161514372885f21ae18741748541111e1d5437991ab02c63f9c1c58195022e21a45bc8b6d026e21ca44bc6170bc61922448c3b70776289a447cf3f14be219452590ed1481222e1d983bb145d15fe505817d0a8a1d2c26b86af075e15fc102866290cf1c741ab452385362fc459888671476222c495817d09fa171c5ca83c30a463efa445c92b147605f427e8b311772155c79f87a711162fbc1748831111b11f45f4488b94761254372885f17d22f6c34080c911071024395848305d1219e39e8bef10ce21fe2e3835690cf2ee438e8867172907c60f88ad685370a6c437cf47216e1d6c42fc54510bd148e1488b6685371d6c0e088831e8e42dc14d894318222944251843b85d221bc291429b9e8e42dc03685cf0c5a1adc4a08a4f17a2186c14d90e308fa1bf4380806b0f3e0ba460582ff0fb619142a0843b10fe127c0568bfb0812441a441c92b17de28ec1748f47216e11f48908be9090a148a440c0cf00d121fe0bf8391032d21f61ce816290f343b4174406d80da2eb243acbbf03da2f2a21dc43b087a302c24c90be90e7120c7d3487182fa05fc517486f917212242428bfd14ae30321b6c74506d921a638e8a1c90cf219c7f58b810d6e2d9a433c9430d6e24aa036c06d172917ce0dc85f288ff11fc00f4865826e0eec4bb485d944e3ec450e47c3a2f23a6a2ccc98106a50ba61748a4710ba2f8a174c2e9180a16643e18c068b332f8c1748c05231a2e842cc89d08f871adc5f1457b8af61f0a174c73d148e0ba45f14599865a217452388a90a9e21946038867178a2dcc7f589370292144433b8cd70d7e45ac0e6830b003a1662433c85d19a6291a42ec2e9180a217435b8c0690bb217449b88a90cee219c360916b1ec220646008339167e0f445d0486785d2301433b88a91e1a45ac26788190c3a30045fa8b3f0192121c233485d85d2301445486b7180e133c5fa82e9180a1adc6038677026e3c348b588190c3a300459f80c9090e119c8a142e985d21d3c60342e985d23c2c49b42e990ba0ba47a38b3e85d30ba4432c6b718090ba642e82e90b8e2e82174c3bb0366058c4e8861b05d246aa42ec19d0d6e30142a2885d10bf31bc871485d915200142e383af178a06048c58c0713a208145b9485b86f202a429948598c32239242bc61911d92156024916490a32b04152429da2462412148c29d05222322426c3650d45211e5998b1f11f626145958b2d0912280240ec5e71e1d206e35c847284e31414253901e80df01bc1388269103509c640e8e4082ef09c47e0816280fb05dc03e4843864e3ab2420ccfd1c4e09fc71d483f8ae6210a41ec1ed091224f45e58a0113ad20e66a7831f1a6120de024882f9ef23f0c351482d81e2373a415c0590b6a3fc2414ccb104d23292387c3ef0e1d20967438d2904de3aca411ceaf1a4a09bc741445994e61164537481f84ca09ec74b481d80de098c716481b9d2a098475848179b9e37941308df088ef0fb41f78477003d188e0b182718c46205c138826304fa388a138ce3104e2386a40bc6231f9a0a0c85a47698ed2058a23cc3ed07de007c24c8478902715e42ec866e8d8702743614811813a096a23cc477209618bc33c84789007187452081ed14951fe629e87f89003247c48c47ff95122a2c54381ed15091c3e1f6870f003d1f56317801f20ed1f4e5e989b7096e248a292c54b0a491f3e24481ba8f9730345fe8c1103da301a3d9cb7d16ee2e0c0f68b708f1303dc04686448ed320043b4878904ca200a3c4c7691d3209ec68d476984fa09fc1338d128bcf00842f345d58baa3622397c2b31cb91c6625391a08e1f126423c470d893e1cba370c01d002604c236fc11f0a7e426460f41518b96) (q (ReplayFast.packedGroup 6 0x17340be82e90a7619dc3608f0d22d620641d7861d0c42189c00f83650926133c8a4839b22ba24c42b384e902ba24f22e6c2e9144e287446d84f711821d443d5916b1062292a2dbca4f175a186c38087db0a2d15ae2a082e88a2f202c786916b099e1874605887917f511de33585030cee3c3452a84e2888f0dc43914427803e126423b43f18a061a5215bc483056d0db61d7915c840b0ec41f382050eaa145c1b643eb87220fc20c8c0b303210f6653180c30dc61b047868cd307b20fac174806d0b9e45ac213844709263fac26486bf0a22189c33b83670d29159e5a281ed167513268b58f0d0c3a20f42678930892745ac786861d16f2133c0f68b6c888f45ac786861d099e21d2213d16b1e1a187436083af0dde2dfc5e88b491816133c17a8bfb21da1dfc3c087850e8e1db43ae8aac87e30e6c5ad43eb8cee129c28185470cd613048228f3d0d2a0fac3b3842702920fc21fec5d90c8d0fc638e86771e6e1c8c3568503094e1a5480489f106a6060c2ff413d8a7e04f2127c0870a8633242f6824e8323064417f875723550f5e0a08356819b05f40bf8a32806b033401a4195823206521eac7d507de3ea400f43cf87fa06421d4c4d909ca1a52102c39107ad068634786a2832b23cc1f0817d0a7e065437b87510e4105a65538a1882830f546fe413d8752298206ec187079e2962061c0dd1e16081424980dd02ae14fc22384eb0ad6047c1cd816908fa16dc2e685e102fa2bac37986f705fe3cfc2b387a90992154432b83e907e212041dd8025034204cc5d588b31806050409e80c321ae165c1fa84490d7a2fe43688089086633240398637153e0b9465c45e1823e13ac29f85e08b9b42143bd8a0f0b9a28ca2dbc2050926111c2b5839b02d211f408f84eb0a7e42dc2f0908515d62eac2db8ba48bc328cc5268623149105a62b5839b023e111c2758205092614fc7a385c702d228ac58e817d15d6453c37982ff1e7e1ea409980250aa22e940608bab091218ac3eb8b9e82d3081424984470ad6047c7a385cf073603748428a0f076e29242cb8a450a1e127c044864d090a29343f488e702d217843ef464d8c9a3e0c17283f1199227aa2efc3ab1fb915ae2238205092614fc510817d0ad62c542ef847d16fa11845bb45df89260814510817d0b8e2d5c56c8f3f0f4e111c2b58b1510da14fc5bb84611f962df452b8b708ad7124c1028a2102fa111c7a38b5f076a42dc23e8b5716fa23c45bb4447840a124c06e853f1706294c08f839b210a05f45d88f650de61bdc79f85670bbe2f542b584cb216e2d340128c0f088e30222efc2051706124c52990850b8e2ec2249c5df09d61c74249811f01ba081429f84bf0582036423e86570d8a2e345d5862317491b161cd811f0b9a2f3c5e484850b2e3e0c3268bc307e20b946648a8c8caf2ca45a18b470c4716dc84545cd85ea17322efc4930e3a08145d880dd097e0b045a680d917aa3f5c2e6c17f07362aba2bfd08b0de61fcc3a287ac8a6f17b48754493840a2e0c06e81b905821dac5af8b7d0926044c3a090ab0d5a18743d9449389d6081429f871705fe1ea44188b76888f2984264844717fd118621e84851e2d111e1f8850f0112124c3e3442d8c561f5a201c61b0772111a170cb1d0c36283a16dc2551bc90b5620484830b99036606c8b8d076e2ca206ec20505aa243c16d892302fe03742a287dd126a100c49d42d589e210b406e82050a7e171c2bf86e5000a0b541d78537146629142308a4885ab037421690b7040a12bc1c583910db628cc32c82d507f61f4a16dc5c708590b56170886516510376102842d0d0242dc06e8945121e23fc08f839b0e3a1fa446f893f02fa2bac16d802481bb10b434084af025a081416a81190afe07042e785c721ae1abc25480dd0c420ebc6bd88f3075a28845198a01205a0ce41ae84810cb2225c40d457f8e3a10b6102835683631ea441840dd97aa0b8452940d987660ec458e407b87b601ec0d8801f01b101ee1ed807b01ba13940da440d87a61ac214fcf3707a6139460d4205840a3c34315801f0c4e144433b829f06ce1032212cf1b011a195a1b3c34f003e144433b85e90d1e0d9c66a84ab028e0c2a14fc2051e1a18ac00f83510a2219dc14f840d8d7e1a5214fcf0d0d8218ac00f85df0d1e18dc66a837106f60a7c0f18622853f0a7c42a82a2828f00740a38848878f0a7c86782a285a709ac40642058e9e0812127c40d12f90816257812d0d820ebc102819d038223cc1e3824f0b8e0d341a08339084a047c1698d7b1ae635e418e83ad1ae218640d48d80884b3c34315801f0c5a19dc48684eb099e243447c890b120e03242438464878f3c34315801f07160e741cd88590d7e1a8a127c19d0cee438c0e084af025a093c08f87eb1af5093e36083af11e63c34315801f0c5a243427584cf121a23e4480890b078e241a102c6c1095e04b410285c707b207041a68341067221c42128d731af2093c6bd442587220e6c509424f9e1a18ac00f862d075a18646c08425035235c418e86bf1b0506a60d487b71f4235d466d8d7d1aee0aa41274425940627941728d76840b21a4102857f06a63c34315801f0d7e17ac7868677229210b4274862b0c3a12bc096853f084a1b1408f8873075a186432484811f06154440087a905fe422a362c90b120e07b44844425921a) (ReplayFast.packedGroup 6 0x1a2102c16305ce00d41b78087014a1bbc23e85cf0c3214dc1028b1300d20eca102c17f006a02940dc853f1f6608145b78b7b16ea2dfc204848307e604f4089843f0d5a18741d8c793102a43b2102c2890762029401a82f50e7208141748bfb1816044c21f86ad0c3a43b43bf87810f0a1d1c3b6875d06d20cc41548f208a7f173c03443b38e722d22173c0350ce6029437783d916ba2214443888908fa18645e68355010e14dc5e08bc709f2150421e848300d22f4432f873b023e15243c982e71fa501a60a481b9030a10bc04184e311d21f8c3d8802709c21904067873300d10dbe1ec835485cf0bdc7c2423f8d2e08fc1b741ef858206520d9c03507361be20a2c1ef0289065601a81950bfe1adc05283d9101e24840d985cd022e0f1448641b3814a00d448a83811219065605280350d6e160446e4145828a0cda0b4c5cb21d502960d984ff07b205a42a28e01022e05f405281950a8a1f740ce8907092a217c48590b711f2009448441b3836621f42a5816309fe0f640b485451c02045c29f80a50766100c1738f4705c6198a2a5c4ff07b205a42a28e010a46045a1d9c5c712010a2629f856a82d31cf43c786e5037e0ecc27f83d9022e029446b816905110ece3c781bf0e7a125427f83d9022e129437280a5006a284c46b8a171436171c2a5840914220ecc37487f089a7225c0b140a589fe0f6405283c51e16045a052cf0b0bfe151401a84ff07b2045c60f87970d9a197c08f84ef073629a437c902d02f602b439e88d902b2217c250874b00d61a0426980a501ed17fe1ec887e804b0094064819183221c022f9c2e3231116061ec88668a5b0f641ab442f837210ba236c52d08d90f561ea86ec88bf15bc40943ed8062117a144c53f05110f561f683d4843f00bc10f43f788a20fda1c3c675070d156e018855a878b0f1401a456980963c922b1c6b700690f6634283d88abf189c310862b003e160a1b2cf0d0c42189c8b5801f06c912d601580b688db14a4236443f8cee42aa1f7c5e51ffd0ece27e8562851313c425a41918fb60ada06cc1430f46186a061c67d21c500d601a83d90186151406c8e01022d036627f803587de03641ec819101862f4c21f8baf076600d45a5853b05d205fc1448a51037211f45c0820502261d04855918f0f9503661d9855f029206e404181850a0a0f6401a8191087e16dc39181250ed6007c06580d91652449c01386ad019e1e7c6a987330c81036621f803503220f642af83b30a0a16dc3b5801f0e46044c29d87170dee1cdc06c83d907662c7458a91271e060d543568659218e15a206cc3d90766157c21f85050b6e044c29d871705fe1ea43ab86f314be00d40c880d903720524041876b003e032c2a385812356058c30c86a10a6e1f8c35586450c82120411585511aa6131c27980c117ee3c645fc458187b20d522afc035087e06441ee85cf223d10fe1ec80c30bc210fc38e8a50887f0f640c880c30bc22f4c0bf803516960ba429d828988c211f46064035a16e10fc2af819107b2151c1d985050b9e18b4871828909c219fc33e90b90f3e1f7c3de8fff075a3f8424f824d0f220b843028cd10886049401a455f897e0eca21fc19107660f6406188b905d201b425f8a510c363cfc31690e308fa1e9c3cf8c0d0c8a20c424f84f317f90fbe1ec80c3182222ec1f785cd03220f6445d80c3182210fc1ee911e887f0ecc06183d91822141445d8191029206e42178083030a21142db83ad088e04940b78619224e009c3568641019e1384399909e87df42dc1ec819117aa0ecc25f8a531762050c30d86ff0eda2e0c1c1cf090ce2438a0c8c5c703210576279815c85c3400480782a0832f0f4c2af911e83230ecc1c182c10a76065c1ec85cf1e8e06440be914f07de151c80d901102c643fc3798f3f0c360b84099846101822eac23d843f23050fbe1ec914f032e151c8088163174a0e741ec861b1e7e1d548d48b4283233d1c2e7853b0766065c28284a707b228845158a0f07360edc2a3911f108a406c808837506e2058c299912723561ab43ab87df0eee10fc5248a4d016606442428ae887070ecc0cb850507b222ec5d882c107de294c0be861b0772415c3808f3f1e8e1f6c3aa8b4d23560b945858aa30aea303c1c18c088aeb18ac24c86ad0c2619121c1c0c9087a0adc5ff849f0bda150c323840707050ade21e82b687071874234419787b2030c608853b05d20ecc0cb8baf0be629440be90e5216e18ac5a584611819065e1ec80c317020e6c608853b05d20ecc1608a5102fa186c37e82ff1e8e43fc0cb8b4b161202b423086192022177c1d58fcf181a2ac42948ab309321fa43fb838282f305240dc818502f10f562ba858107a90ece06183d9022e0ecc2f0c5cf0b9b1a0435686270c42171c422857fa20a29aa290c52108d111fe1d5816287df0f6445d838b10890ece1ec835687230fb41f7847e840b0bd41d983910afe08122dbc14903723bf22b3c66b11de41121ecc74f07b1145e47a858289930ee482b4493837e3d0a1f5cefb21d90f6623b80c307b2159c1a785b70a2e159c174853b0b8e1b048b583eb075e007c249915d099116de2e685178ace293c0be916b216e145c6058b490f0a1c1401245678b6e159c28886770d823c348b590e30c42189c00f83651ed1173617488331e1a45ac26788028acf))) (q (q (ReplayFast.packedGroup 6 0x276a2e2c9b9138626ec4df8793137916964c889850d6e263a1e3c1df078e1fea2c6c601109916060ef86010f4915ae02e82368ac73b746b38f8f1cdd153614590388a971e6420242ad855a357c1548d5c855b0ab4397453f8b7216842f8452d9d5e1144690451b8d5a211435184d18cfa3ee225cc4a513a912ce4ea89bb094b1adc4e941d183a21902221c6b50d4507460e88645093e3dbc22181a103a216842f885790d46118e892846288531acc2148efe88c73ee4231835c888708c40e8441798ea33142288cbe85470a8c3b44403a33631d21f6c221042a39ca1e2ce971dca09146b54359876e0a920e8c1d1054a0aee6f880f10c8907461e281d0848f09e477241d183a20d640ef824707b20eac10d820d04be16a46ad8e45054a02746e780f11c820fb47058e3e83a30a9415d81d0874703b46e742bb81de19120e8c24703a2391c10d8cc683a31914201824707b20a940ef86410ad2105c7228e3f1ab617d42c882bb074638f41f181d0882f0a94123821b01e23222201c24707b208340ef8ddf0c810f664f7821b041e327a1e2c64501de0a921dbc0ed1be10ece0778cb0848f191412382a501e203bc64443ab992609e466243a385921cca1b7c41d06dd091e32082a5048e19121cecee31c8a00bc03a841508360fe476f412f8ad204bc1d143599dce09e4723424786b2091c1ce83a38742058c13c882c848f15a412f812f1c523adc01783a50e0e3dfc82780e51ac104be12f824701ca04bc6b78e4705660bac01784b9074904be09c87151efe1c24392808f025e356a123cee71c8a04e4017824707490e6e1cd8e1286b320b41ac839d02c609e41d0c0f11c110e760788df08737398413c8e7486b3097c1ce80e506b239847098e751cee357404784b9025d0d6612f856903be0d6415382c9073638a47228e3f1c8e38f42fa859107c6212a1cdc2a7005e0e94384872705d63ad455c8eb686b30d647148e471ab60aec4af435984be00bc39983a30b0a3dcc1cd87110e121b2c393835907410e8e2df849f034217c21d0ceb507463ada1cec25f0456384c73a8ab91ced0e6e6b78ab91ad90d660978ed907c63cc201cc0390df50d1e159855d05d60d1c1ac436f8062162c82c8fed20a10cce2248332817300dc2258aed01710c462d28f4885cf26244e780c912a50b86278897885b7022c66485ed1ff10ad64c4898b0906261a04cc09900b90a862a286a684e3116c29942498baa0e84130858c83d704046c041b3820238220cac505192e25bc6eb40d98cd604b2052c7511f6100d65348bee804b036434090f101b21a040ca8035004a055c05283d90d6e171c35786ef075e06cc589886b143e25d42e681168367065406c8025006a13f40ab80a507b2440c41a8a310b9a05fc5348116832b1c7406c418d829e060c52c40d9804a055c29640258ac60092034c61d03d900960c68069004a42dc1ce839b014a1bbc052803516aa2b14124867307720bcc06c4025832a0634034817d073a0e6c052886b158a18642ba8537004906560c68195014a171c377419580d205f40c6839b014a00d45aa8a7f23262c4a034c18d073601a40528a1e831b06540c681b3069607aa012cb1316f62dd40128b6e83d71a048788681014a171c2e787e90b9a07ac13883c514fe0b94589427195420b945a441eb814a2c9c0be81eb078a05f405285c5162603245bd41eb98161b645a441b3831a02940348a1f006a029403488350b8e173451882b5149d06360c68195014a0f640d9836f1e8e07ac5aa8877078a2eb42a3850514ba206413888452036431c3cf81fd05920eb455a860505c2110c53b8cd083d700d41ec86730286186c1dc86ff0eda0cdc0f582718b9e18b440c867d0f3e3f8432285e3156a09c41d68845207509c612682dd01ca08c415041b386de065404380a500d2173c0d983dd04e22d541e2911f175909c6871867107ba173c05290d30286186c20186ff0eda0cdc0f5911f201a0c442f1823705c6076e0ed8162836701a42e78195014a06cc5aa83c5175a14142a3911f108a40441b8837304e22b4a0d9c0a521a600d40be86730286186c20186fd0dfe1c0438282ff0bae1e743b687db066e06cc0b182e321fe2d020d9c5cf006a02942a686192022177c29b85350a8e19642ba8fb306221a2415981b3094a0f1425984d1082e2dba0d9c2e917f60adc605418d814a01a40d98a29032a00d450f818d05b628c439c8a4f0a0a151c5188a1f106a206480d88450cfe19f486387df0f3e1ef41d68a43049a3f8432c84f905c2172c66889f50226146a0c6c0a500d2287c0d98a29106a00d41ec82db14621ce4527862d1032406c33f879f1fc2063432242db9e8e06ce0528069141a00d45148195143e0b9c17189ff05b6293c39c832b1462072c0d983ab20b50b6e41a911f05b60f72173c0a500d2287c5148035106a0b9c1ee8a310e72447c52742e7832a02940348a1f141a0edc01a82db149e307c3cb875d1e410b6e41a85050a8e211488f901106e20dcc4ff827184da449c356879f04e209aa12ac4f9162d01a63ad8068840b020c87e406980d206540a482c103720e7412f825502020eb416d8e0903df37c412f826104ca373c7c48cf480db1d04092810e80d3158c38e819503de058c01a80a507b21bbc1028b8b10ee2d540bf861914d201b428285b702de) (ReplayFast.packedGroup 6 0x19147d585bf093e17c403c812b03a603c407781f501a60d3c2968dcf043632220fac12b001a19043228fab0b7e127c2f8842720ca23b4097c24d109904ae320800d03be089c42a40918b8645a40fa403fa18201442314019a0ba004c8b2400d80320244006822f05490036048800d01de1922006c091007e003473a8e6103a2009400c820d0466178c2f68e130736164c7988401007a39ba048c00d1cea39840e880250032083464f8091046e39cc0958d0704fe0bc43948f5f22ae39bc29b8f6e825700640488237001a39d4730820d0c92074c72e824501ca3572048c00d193e07440128019041a08c41d1408f89e61f3a01bc37b024500ae299909b014e3c6a006c1d10032083404782a3054a14dc01586850bd626043208f6f045e009422f82bb006e03ac825825f05e21ca40068f5f0da602442b88ffd02563b742da85870ba104ae8ab8e068123330c65f85b50b161742015c08f054a006411780190a6e023c15281cb05460744012820d025619047b7845f057600dc825808d04be0bc43948f5f0da6024402c802b00e2055c43f4091804a331420b8cbf06262f9c1958b62806f0aec01281f70ac60bc401b87290e4e1b4c048812f0ae2107477291631ad504be0978cc283ef100c13f80b31dca35b476f82b303ed0aee69b8d3918ea1134699412b811e006411882a4811f07440128019041a14dc15d825f011e0a2c7b7812b0c92039407781a108be0f141d5812f9f1e31f2095c08f04620062047c019074e0aec12f80190a6e0744012820d07f204ac07080e5025e0bc43948f571ebe1b4c1568059073a023c720855b1c7d04ae15d80190a6e0fe40ef80bd0176097c0e88025041a1c3c095808701de03b43228601076e0bc43948f570bb60834535812d1b160e946e7412b8a6e0fe40e88025041a04ac31d812f05e21ca47ab86d3055a01641ce808f1ab6390471f8449068d0ab61568c92825f3ad47148cb11d623abc20d8332825719141fa812f198a04ac64943f59c52110c65842bb906e006415d83a78bea192215dc1df08f2027400c85db0bc6179c1fa8ffb02c608341d3812f05750fd604e86012072096c2c182d10d462ac47a043ab87ea0f12095c5930c7615a46638cbf0256070a1d3c3ab19610d0e20e91ad0df50ab60e18cbe83430ab41a140798bd2172c03c4019874e068400c83f70c3a0744351866b0c92009453c8a9521d6126408f8a8f15221554549445f9d6a32c47598eaf089b161c20e803110550fde0d08649074e187400c81d1004a1a8c32c90eb09322a3c41d8a9915222a4c422879315290fd67c981c4874f068432043a39cc239d41cd83f71c2501e624c8a8f15222a4c351866b0cb201e454a41a1834200641d183f50c7612e40e88025074e3e842268a9087eb0e8c0e88025003220ec28d43a380320fd41d1412f854a04bc32243f587ea0e9a1d1c3a30549110e75a85931d6e191407280bf1ac2097c4bd904e874f07440128a9710763eac54883a70be2295c24f8a93090a3b8a1fbc02f12b90fd615281df013a02b40e88025152e20ec54c86a31f56211480684f50cb22a4454a83a70be2295c54984850e0616441fa83f7093e02f432282d114b50fde05f849f04be3cc472043a39d6a0744012883b0d463eac4228a9121920e9c75785f10892127c758435981da38220ebc1d7042e0854661401980320d641d1864901e6376a1d1c35900322b041528e1301da461a1acc0191cc2327c1ec83ed0342168425c8ddb054631441aa835d02ce05d42de849f0b8e1e2200cc019088600641ac820f07460a921acc44306b1006610885a50032085c10a8cc30d464304024840307ed00660e88eb50d46072c01290c10032014402483551d5e34842288be716c6173419582e887ef168463a8cc50d463e8465f84170b22183c3e68f5f07ee0c4c20a84af08be17c22d2c5a5042e08540d08cc28b4b32c410c81a11d6508461ec82111c5115c602c916e83c3078c0f085710f29163614889048adb2ccc012898e8acb170c81782070036171c78d40398b6a107401c454d8a9a3b7420f8cbe8a9b106420d8cc2889b437422684491a65074615081d089670b4431941d189660744310862b0c4e007c426452d838237c2108c211196112e686786a28967163475a81d10c5a18ac351801f0f6212cc25c854d219e1acc296454d9e3e160225cc4b30c56007c3d886590c5a3ad410683b30b561acc559855f1d5e3a9c32583e90b22072425c8eb308a234842a6844f1d02097c2fb8f110f9215b42da82231cc112e6315861d0c7617b475885c5089212e21d9ceb503be0a9471490392192164c12f8eaf03861c4436587530c1e182c22485651d6218ec75985d3083a0eca2c6c5a50b1a17fe25086488b4b1a8c1b285a4878f0f1c35145f5854a03bc11b45a58b1a1a8c32c81d10c3a18b431586a70a8e17d42d2861321d60b942e245f583a21a8c31586a70a8e196430e85370be916362c6862d03a116360e885b90bfe186c31181df0b9e1632311c5b910aa459415180190b19186e31d8fab0b7217c437285a50c4218ac2e786a70a4e184c17289c1137626f480687df090a0d74399807d1ce20854660461392da259435b896a8bff1a8c32c81d10c3a17ac29b862b0d4e15142a385f58b8a12e42fa89e113b227743c989ca8beb1adc4e685d583da)) (q (ReplayFast.packedGroup 6 0x10bc1ea806d021e150c1a0820282a306e40a88178845b2204013410f804e043c440413d829204f2101c9e30e56080a0a8c14903061d0c0d7830d01aa15e432a8146827b06bc84f8438814b1c740528cd306ad02961d281510e3a153c0af80a5090204f42e7861909c61ec4322413d8a9e0e940af81510e3a00941d38117045a2e1409e8bbc845b00940bf8feb072a29a45cc4151874a0094402822d19a60f4c357829f0af624bc33880eb201a185480d864902a224aa116c0250e3a0e941d8822d0ed624a21d8c71d075711dc1ab422d804a244c48b82f5072a14ec148892b09d61ce44978f0d0c3a08b44928555124d08b6116850d0cee1a542f78352874b219c01289050cee1c745a7847716ce40dc1d287e916c90e9e05284810c321662052c4f7004a158450087ab014a2e120afc02502be0eb41cf800c874b12145b143a38bd243aa12bc48304ad07de24181f686df0b342a5422184420dba1cec4291edd024616680908737007c36d43678bb20d9a127c34b049d0e4600f8512870b14e42304147895a051a1bdc5470acd0db610c8384868f1a6c30a861110350cce27286eb0d5d0bc64d389a503da26a2165c48508750b263fa86b0856b2e5c01289aa848b28f4012895883430b8c6f9413d804a197c39c8827122d007e7858245004a0e2c00f8541027a0ad427f82c9034224ac0698b6706da1b02164c245056a04f41c5874f004a28fc291892e856b1c745318356827b09140128685027a13fc033413d827a091200fc495003e091401282b523162f9a15ac245004a249c15a8245004a1a141c58523146e1c740ab8356856b128477f82e8848b15143ee8e01092a1e0c250874b09fe110426b86ad0d5e206430e83af05960eb430c86a10cb217141788333059209141a3898d13ae26cc86c82b4868f443c4658793119d0cce4d08999132e266c3c9899c85e3254c4ad809912aa1e4c06942cb8a8a3804250844110fd0b26174860d11990ad60c0843a85330ed48c8425787e613b420483b083ef0fcc29e81f6848b234c4db89db139a0fac3734229888a40ca10fc13b0ce6008a103c11309820a4209ec38b040e15143ee8e01004a0e2c39e821f044e04f41e7817d02fe02cc8958a2c844f12bc01281190b19087e012892501323df45b04207804a249c39e8523146d07de20487b483cb06044d741d185c6462446741ab931a17cc4eb41a1822e277a0adc9910be6276a097c17d026e04ba09ac5cb0c7d04be27889490232056a069ca3b004a255a04cca35004a254203cc17d1459003e6ea8e05064e3732004c00919020c6c0074067822e26fa032c41f20d6087a006c06700f20194006806120ba0b6404c80e50c8d0036033806500f200340698299059604d2069c06500ce0b2c03c800d03a207a204cc00d00ce019403c86190b5240740f4407980ca01e40068067013204d40f440998c322ada03fc681220101c62a6824480cb0194006807100fe019c2e1862d10ae081a03fc06500e2019c00685c30c7203dc82f82cd00fe07a2038c07100cb00343878064810b034c244848517b101c6033800d0c7208a407b862d00e218542e1870f11da082c1a0900c80f3088c033c0670c5a003403c8085025e0a6414980ed013104be00680670c5a04bc0f4807102c607dc33c81d7014e14cc31686390bca185434c900d15b61ae2097c08500f2003403fc5a7008601fa042c07900ce18b4006808505320a4c097813581c60262097c0670c5a00340428293015a18dc09780790c7217943158607034229d4538884508b10216006806700f218e42f2862b0c5a03dc07e808503d2186482540858b4e40340d5875f00ff18640f2407980ce18ac316800d0c7218dc03f8293010a038404580ed026a01e414981a104be0ccc15a8025044d04d6006806700fe08bc042c6371f6e08da03fc0670c5618b40068637010a04d411b81e900fe039c04680a30af6037a09ac22f0269089e596911b166504d600680670c5a18ac04286390bca169c80686390c320bc2042c00d00ce18e42f286270c5618b42fd80f701f2022c03f808508260b240f486150c321e7c30f80a904ae12ac11387c302690b2600680670c720b22199ceb11ad23b847c78e70862712ac01586ae85fb18d400f84b285e303f40d5875f105d04d62938134859308bc07b42bb81f2418c07b42ad97e600944f0410d821a0c2a122cee11982107476d423384ca34d20a7c14f2301089e207800b0f7d08462cd847283ef18247a38f6a83eb17f40c541df802e0c2a0ebcc4b18ce09dc614412f83ae04bc73041d18c324072097c1d707da327a095c42700c9034e5ee848317d5026630c8079902e058a038c6190019019e213800d00cb1e7c356401d84220f64730401985920262006c00d00ce088c00c862d001a170c2c085c70416015400e806700ca192415280ef00f2152c05e825f21d618ac00f820d03a200943518365108a45fc1ab83b30262055c1788d8b0e523d5c3698071055901e6033800d0446077a033c00d003218b42b283c680cb0034115800d003218b482e8565002645940ef4019801a1904322806505460a941138ddf0722127c00c800d054a089c2df85a10be20a8c09787fa80cb0034320822b0c823eac322849f001a16fc2f8807920ba41b403380650cf61a8c17e86a680f3003432081d1004a) (ReplayFast.packedGroup 6 0xcb40ce801f029a0f741b883730ada0684224832d06aa007c012856d05c627841a386730342050c1dc8537139613e413589dd05fe10fc3f486ad13b2187412a80c90812069c8ac852085ff007c1c983ff0b520fcc8548d2484d7129c2598547080200cc13541a185c604cc1dc832d004a007c468850d0eb21d4417083ab13b905361dc801f034215b2099c01f074a04cc2f88069029a05f41a4838b0b8e2d3c23f8f47161e44b437e82ff21e62d8a099c34902660534292c069132904ce1a485f516d613d45ac8995024204cc85b8b4f02860efc0dd848113e613ae316864482670d24587819d05920d245ac83c1132a17d45b584f509d604cc79f87a70c562d944188b6289d70d24064847d16c906c62758525036117d61a485f38cee3c343f484730c3a2d945b181ed16c1152621e85490c0e05e22f8c99506931adc01289a11e1a18748b584731336265c0f68998829b007c50f8a150d6e2884786847322d6187450b8a1903da286a048c14d06920d2c04845e98d623eac2f3c60102bd17964c9802516b1177e2c385b50432174a12dc60104b517765dd85d9804a26d22e8ceb91cce0af474445cf91ea062a2e6c64f1d8e09cc69643d99cfe0f641398d1e8b9317241f643df8b1610741ef45c58aca3a6a12fc25f1021024612f809083c3097c0f045c384be1b0a0fac25f03e916f612f907086df097c1b742db84be0b6a0cac25f032912ce12f86dc82c712cc0b145af84be1822161c25f058516a612f881c8b4b097c476459984be47022c9c25f0e1900ce12f80328b1b097c2d7418b84be062a136c25f04d9160e12f85e6881f097c207458184be41d22bfc25f1ed515d612f910c8ad3097c3dc456784be2ada17dc25f05f5113e12f844e8acb097c8bc456384be19e22b0c25f1f850e461c881628807100c0b1455b84be41ca2aac25f2071153612f904a8a97097c7e2454384be3bda202c25f0809090e12f82428a83097c7ad452d84be3d4a291c25f1e99146e12f8f868a33097c77c41d983b2058a14ac29502c50a2e1458162851f0a3c0b1451784be3c4a126c24d02c5092e125816283c7097c0f140bf84be02fa12dc25f04b5096612f82588a27185c0b140bb8176058a05ec0bd02c514361cc83e6897b097c7409075218a12f467f4001800214341318261189514366338269189114261588300899f408c0348fd6877b0ef413d826318e10ef6639826f19490a167718e4104f23ac213bc31b04ee0a141de44c18c020fb2065c5cf01950d9e2e783668163173c058415f8b9e057a09ec5cf02790d1e2e783468423173c10842058b9e081225cc5cf0a2d12ce2e785748937173c42644798b9e1ae2239c5cf099d118e2e7900c88c3173c30f445f8b9e3fea22cc5cf108911362e78dd08893173c7b044478b9e3352221c5cf227110e62e7915e885f173c53544298b9e460a213c5cf224d108e2e790b8882f173c85d44038b9e42ba005c5cf001510062e78ae687ef173c3cf43f58b9e1f7a1f6c5cf0b05009e2e78026848f0fb472182471d650fb61f6827505063b121f6ce5504fa38ba094c263191d013e094812d009e27f21f5ca37004a254a1f2c26704e631ca1b6c41d06d90f667558d3104ca3a421eac2b106d90f3e2fc8d9e84ef210475582771a610f1e7f98cdc878b31243fe8c20877b09e468f43b79cb609fc68143b3a152345a1d8c5cf0bb90eb624d840085330e3414c43a79306009458743a596d200944cf4249875e001421b41e78492387418f8e2482b3046c0ac41b383ce06ca1cfc3e5001909067138e33063e36220f7c1011c1207bc6f2422d804a25341dd8982827704ec7d240cb837202c40d680ca83e30904116802503e10e4e5f2802513a505860b082c506cf1c742e390b705922114310857e86c72ef4198c025136d0ca61cf8393073226ba16ac9e7004a251a162c505094e053434184e70b821ab2160c28f1f4508fe536802512bd08b64b2838d12c507c61ca8a8283cf142413186a883bf05f487c419982761c2c28c87ae82d3077c0f3415f8fbe1aba0a8c573061d052e551806912d9051634f87ba815f09fc75840a59f963ca43fc40698296065c052814b0a0a0514034802510f601b425f842f0e3a21140a883ad088e186489380ae8297052c16080a482970514034854f004a2ef45dc8b5902be13d460f811f0cbe18643b5871d0bae2ed45db8b850fca05e44fa8169176505166698203014904fe08f8596821f177c0b140b1829206e40a540698a9e01a438e8477014a141479e810f0eb6186427186670abe1ac4057c6ad09c214140a481b9030a173c04185b70c8204940b78733045901a62a7835f021e029430c871d040601a429b835480d3153c3ad871d021e1864052853b004a06e43b582d5112a224c5ed8bf116ce2e541748b3117d20e5417a83bd087a01a40578423208e0b14163884f06d102be1de82f5072a19cc0bf877f0f020bfc39a87470eda0664194823f0fa20cc40a280b1015e197432d813f03e101a605281b9022610fc03486ac85ab009416a811f06c60d9c39c8bdf02f22fb21b3cb8f02f22e4a1b1c02517ce1ce45c842d596d62d845b18b6504ae05e430e8113087e1ab2101c51106ca19dc8b583670d2905e62aa907f05a9043e1af83ad06c60032036c741024a022424f8c8d029206e40418505030a)))) (q (q (q (ReplayFast.packedGroup 6 0x5d2082c5ab0a9616342b080150052010c17d820d02aa1a6c009822304621a7411e818b19720f9408281751949062e3f78133057a1dcc1b9818b038a09fc0e48c6d18ee0f8c30183670ac50716665826d1905062e3f782bd06e604cc0c5834f05ee0ac41a881c51efe1c941f182ee86a304cc1368dc685ef04cc6cd826d87c6096e148820704da0aec1ab42098b1610742da82b10411062e13f825b11ea062c15382f71a7a34241808d3a85ef09fc1b5835105ee33a21b5c2f719d50d9e14886410c5210ba1a8c2a704fe0c0466f82f78c8218a41f1842f0521096e13f8c2f185a308c2848c2a847b0bec118869b0ac20054291803904b619020e4cc150a65041660c8532812b31ac299403985f608c4111869b041a158402180290fde163415e807707b242a404a8273076e16442288e870072329204ac69b0fde163403b90a907d2072417d8231044608342b08043005204cc2a583cf1d1232e47338ec5020a025420e80590b6a162c1af86c7096a0bdc0e2823d0f350af615e827f06cd0af615e8d1b18f635146858d4b05520b6e20e858b0b6a082215ec267076e0ecc68c83df18e10aee26b914082eb180c29682bd0ac5004e17d85ab06a212cc37882db02ea0bec118835102aa1584021801500261fbc2c6801f0b561a74259857d0cde15e4328836b0576104c8cb42bb8372465c299847108d60aea1b5c43508163f6a16dc2fb04621a6c0aa85610086152c26f869d0a660054324846d0c81055634d8154832b099c1db83b31a2a34642848c7082ab16340aa8187003e04840e08379236105560aa852b032a0bec2c6857d0a2e08c432085610b5619bc328852f0026088c16d86490932084c8cb91b086cf09948548ea31cbe0f7c657435f85f608342b080430fde163403b8cb91d7e399c76280591882107425a41558ac2005c00982fb0d1e088c1a8834d0d161a440c3864102aa19220c3c18702410556297815509ce11bc16d8212869f332c7748eeb07be39e219bc5b9098101de3f78d251a5616442b0804318e6152c671802905f608340998231044634a4682841d00b2177c3e087c50ec61b5403b4335804a25ac35b896c86630ca42f28397071e265218dc31b00650c9e5cb8069134503e62a680f8863b1a8418dc5470b510bfe79f87a70e021f6c41884c71e3106ae09982bf0356009454188f715290bd63b7869485e70d4c2f58356800f05940b8800685c30d541ab816f046d0b7e6cb831b1cd102e620c858b01710b1e029802684ab0f7421b825484830904135c26b1b420c746d7426b8636210a12ac26b04a9003e00790831b050afe4a3814d12c904ee582876502750af61fa836a8537007c833415b82b60b7a14cce2d1d520c6c6d4426b84d6392418f8e3484d70c9c18d8ece84ab36c46c6831d1b7d07ae0f58e531c6e0c7c6c741eb83d63b4c18d8dc48423268c17a89ae83d70c741938db283a326f40a68954839b05344e041ab803e27a40a68a968343073461d8c33063630fa0c0cae506ad05ee70c8d85063e38420aec2bd0601054e00f81c0829b054c0a681a1035606040ae834f0d6e1a0401289910fd2276c1c289d482bb054c0a686810d5a068435b802502660574469871f0c4e0d9c4ef415d82a60d7c09081ab03420604012813313e60d948b5847309c605ec38f89c9131a05744eb417b804a230c467815d119505360ce815306be06ac1ee81a1029a0094360817a83571cfc85b81aa834306840a6801f056a0d3c108815303d6007c0a682b50342009409988d105320b940e84211803e053415a829b034107461a6896a8343053400f81a1216e0ad20d0c15306be05340ce801f056a0b243138367003e00944ee83930266068432f81d102a60d7c1da81eb13e6007c012838b03020674164847d0c3a27640648793139614dc28e896a83d7007c2b641d182a60d7c09041a1804a007c4f0415b86820b72048d0e50d0202441c4415382a6171c0ad415382b6054c0d081ab829a009400f82b502f71adc4d6415b82a6080c0ad80250d6e26da0adc025003e26d20a9c01f02a6176435b8153029a056c39f90b71719056e0a9819d0592092430e862b02f611cc0ad81d10356247448c81ed123507465918b2503da2c820d5c1370266054c1c582e507ce1d543ac8f3f0ea246948a182e1179505ee35b81530661056e164862b0c3a007c360847307ba0d343ff415382b6171c0a9415b829a009435b85c7135a3c348b584730c3a0bc20a9c14d003e0ad20a6c14d004a04cc00f815302b627841c0847f1369056e0a9814d0266050c196819d004a1adc23f89b71ec61bfc3b6838282a719dc0a6832d033a11fc871414d829a04843608371089204cc090814d033a054c0ad84af02361b041b88373003e0704096834703d5054e090814d004a0e2c78681530c560744461415b82b611dc0a6415b82420534012838b1e8e45ac0d5414d82f60e2c0a686b7004a056c0d3c62b09321ab427088eb0c8e084432241a18d820dc4224414d829a05ee7a38120829b053409081a10d8204cc0a183b9004a007c1c5856d13c20b8c8c486730a1a13244ec875502f63cfc3f99109066a030417983890ac611ea0d0c13302860ee4196819d004a007c1c583dd06e20dcc2b681c105c6462428689d90eaa3cfc3f99109089227843398337057e0b1c3158e8a829b) (ReplayFast.packedGroup 6 0xc7c71c42db8c8a126442d41e583821a320bfc4a70de101e60f2817f00f107960f2894e858b007c1c5810701a60ba45f789bf1ef6121444642ab82660e2c534426d8d3a167409284dd1e2a0fd2092c6ad024a0cdc22d826c8217042c1b890a30d5d0a06186865521c5041e01282530d6e277204fc09f020e203213ec01f004a05344ad86b70489094e4ef802517e108265f3802513a907fe7a3869d04f907f616f8e1483af17e46ce418983120834118822303fa075c66c8ef11cfa3bbc1048eec83fb371c6e18dbd1906366c20e83d483af0c7c7688ed51cda3b341048cbc83133b1c6d6831f1d55061e3f780130266061c0c485f904ce20e46a283711a7e0aac8dc8c7b0206342c10a82db1a960656118856882070cec11181028313004c0c387ef0266346c3278ce1063e34441b891b9031215a4081833b0329062611882230329061e099826504fe3a940c48d9f0fde3a7c2ca85750fde3a7c8dc8187195d06263f78e9f0b2a0c7c74891b9195e061c2b481031d460cb419d85891cbe1d842da82191efe414a0c3c20d0462088c7518e5f02b710742da82810ba505061fa812585fa1ab2083c0a71e69010608380410249049e0348025147e2e640eb83ca824b42dc09083550d3620647f085bb0cfa167411883ed049a056c40641078d361994334868f08710106020810702da11fc2a585a90d360df423f4041820e05b423f854b0d360df4335814106aa19b40838127024a199c0b2804102b60274129802707da07f40689112828319b4333810708fe152c34d82c507da094c0ad82d2820f11fc2a5869b0d3a04b4253866b0cda199c1ab9161020e06240ff8187028107fe14d837c820f0424083810b03fe12e2020c16f008204b4083810b0cd619b433382dd06ae094c0ff83ec85bb042409291610711056e34d82fb0c82191434780e502b60b74115835485f71a7434d88090c5218bc312842f0b663c3c08484450a650a7654b802512d50a162c0827d86e60ddc1bc85ce83df0094103829c800f001c17d418b850a062c13e82751ca1078e0f781e2867b192429f864486270f8400643038a520c0630283f50d590bee208909e85ef0ddc0904095812a2a5a09ac60702690b9641c8cec85430dc40904281883a1f1436a857083af075c2518a3f077e2e620ebc4a3177906ce0d981d704f60a04624428d84b60bda134c01f0541096e30085fb02ed08ce46188cf117e22f446488c701920b9418141b38366075a0f7c82304ca09ec74941e39046098c68b411d9a32047469b41b3984e09d461041b19d2a08cc7584129839209d40948c908327003c099410d8d26139c19e810c822b04540f741518a8a201c2a9411d84c634a208cc191132904560d9811504f609d41318dc91f6e33c208acde104de09a46798fb71b95040e08181e3002e0542063c5af002a0a32062c6a50cca19a412d87d507f901ce0c88073142a1cf42928b6880e706444ca807305f606442f98b6880e70bec0be8133001a06445b48b6b09ea11645b18b670602063c0398b61014a1de432c8b650d4618ac0954073832204cc17d8b6916d611645b3817d09ea0c0408e8115023224145b1886310c2105424f808903262d9441881b1090a1e9c28f80c50192031c35d83a70d9e01cc0014301832204cc22c8b6716c6165c5b0819316ca12143d08f81016619644fb4193882e14a42484119832204cc17d8b6908b22d9c5b1817d033a055c08c81c1025a064c2cb8dc116c2030424f842d21ee35fa17dc19105f62d64785890509423bfc5b384f1132a089c0be8301074e42dc7ea8b4e86030f0447942fb83223c2c482899509423bfc5b38f470b8e0e9c7f28b4e8477028c2d7422d85c60e3c11d84bc834b10f424283bb01920bfc0d29017099a451a0c8c02503220d244cf4191804a0bec4a68f0b118a266424a899b026615143728423132e08b40c8898285f7009417d873d133d0bee09980250a9e1adc00689a119a60d9419889f6829f06140a7845e81230f3404842f7a08205da177c03107bd0af632983ec8507109c80d86530abd080e3608365088e3c3433b86950c6e1a8c1b8833904060bca015c2d1005509b633e8312849f143c12740db85d2275c4e490d901b5064606481912289096e23086a6847b2f6401289c6839320a46484139827232ca0e2cbdf004a27320c5c18b1d8505d60e281c902ea32420e4c27904fa324a0e2ccb9193609d4662418b850638b20bac2831961055613a8e4c827309d464a410584ea392a05bcd4904fa349a04ac06912c901de02c80b7027100e64e1806917e500a6733836d1d89004e17d82310446004c34d8155041a15840218029002a16342a5869d047a062c03b8e6700721dcc1b98eab1d720cbc1af4039847a00e42e3851a80ef04142c6869b0a96158400a802900860bec10681550026088c118869d047a062c03b87ef04e602547438e5b07be3a0a04ac1050a9616342b080150052010c17d820d02aa1a6c009822304621a7411e818b0fde1dcc1b98175012a096c0994175986e369c6ca8dab11ea0c041538258812b152c2c68561002a00a402182fb041a055434d8013044608c434e823d031607140ba8094838b0094082858d0d36152c2b080150052010c17d820d02aa004c11182310d3a08f40c580770fde007c0ba8c6908a212941a141758b56)) (q (ReplayFast.packedGroup 6 0x2ec78686770d4209cc29380a70e3a1134010809f01e2260204fc1af01c20354067819b046e027c0c940a7812627cc03e86c104d604cc00f81c1001e0ce4140409f8bde084c086407d84d601f2049cf0d003227cc40686c10cee09ac099801f0b8e334c1b8802103820d9400789f1025a0ae4404850307e23f1c1d885ef09ce18c41094091803e0e2c5f9812700b9023600f8bf304d624b2041c0191e1e0574098400786ae05240dc818513e6006425384e30a0a23a404182050b6e02c406580070a62181410e407d81b2138c096405d92b605344e1402b83b6118a013c28309c500861a9826b06a9006e4f9801902660e2c19586df0396024a00cc01904d6009c23f80ab012201f400d802102921c74053808d036a0b442124021803600842b780b30ae601f4013847f0122006413580ab0266017406e842b06aa05cc0b78681216e1abc22d877102f61a740d0802a80bb006c03e8027003202ac185401b804215bc013847f01220b3478d801b00fe082a010c02708fe024430082fd02be3c6c00d802120aa031c02e40218032009c23f809105fa0ccc300815f00fa09ac0558021013e0f7421280a78a020d5204fc02708fe024417e8f1b08b6029c38c871d018e0372010c09f004e11fc04882fd1e36116c05387190b66008403e80ab0266013c0bd409f804e11fc04882fd1e36006413580ab13e61a740bf809e81bb0064135813307160b5415f814d02fa2a645348a94818f0d2c00c407d8122180400c802708fe037403e834b0bc60bf41ee815e80fb009c4f980c70d42149c04885b9003209ac23f828f06aa1a04315863b00fa1e2206ec027018e27cc139801904d611fc048808d02921c741aa81b705a23c6c010804f13e2178c19b40c781221804013847f0d3a16741fa812481670244300802713e610ba048c019018e09ac013847f0d6202443fa80b302da435c1aa82350e661ab433e84e109ca178c2f680dd0d3a09b43378183035a1f6409e40dd818e044c00c826b004e11fc35880910fea02cc2e583af0d5a19c486b89f3047204cc00f838b0d42138c29a80dd004a041c37a8363099e07141b4874913a9037600c826b0266007c01c86f501b9031e013847f0d6202443fa801904d6435c35684d70b6d024686b802708fe1ab433e830d09c2139435889f3049a0b3c1fa80910c82009c125801904d602ac4f9828f0b3a167c1aa8273010208d408882c681231ac41678019004e0a3c048816f01e9024635883db0535006601380910e3a02ac06383650031031e43380908167009c4f986408123009c23f80b3052e04b48be8547004e11fc4f984e3012219b41268140816702cc0638339067e1aba063c02708fe02ac8b8801906ad02ce00f8027038202ac099800f01660d941ab40b3804e27cc00f81c108fe02ac0d08133001e1a7404f90d7216e3c6a048c2711e36436a027d0a302461aba013c04f004e004c09083730d82171c35786b1080a19fc33e860107da1674170404f8242009c009869b009e04cc17b8091078a07fa048c277078d013e0278027804e0482027c04f02420dcc360857d1e8e0b02027c4a70d3619b4333869d02420a143ea82da804f0dcc360825d01560dcc013851905be297412c402784ba02ac8dc802706e6171c0c086ae804f09740558373004e146416f825902da013a013c25d01561fbc0e5837706e604cc01380ad1e8e031c0f086b10d5e159430e86010a9a135c1fa84c302a611d41a1815b04fe18ac04882fb031a07440f682e905ce0862048c1330716009405982e906562f9a013c25d0156009c1af8356804f0974055813306ee074c8dc87ef098a0de41b990a7023e1ac4357856501220dbc300854d09c20fd423a818d01ee427c0ee82fb22f60d3c240802709e6154412887a90bae0ac40a682e312950ac64dd89c3226a26fa08fc3770266097405581950692072c1b9801f004a171c1aa8223069e047c1298bef0d0e01a47a38d0d1a820ac40c3411f804a04cc1c5811f065633946738cdf065e2e6212ec5c704b90d7e1bc801f03820f5c555854d01d608ec322425d84ba0dcc360425d84ba11fc1aa835706e61ac41b7830b810e08da12ec3730d820d541b986b10d5e18042f183f4803327cc13586c10cee0dcc7868601011a0b4400c827304ba0f74010830b13e20ec41a984d90d2606bc11b80f313010d46026816a80cb00bc032433b89ae3e3218fc09d017d0b9612989dd0d6e26fa16ec363072e0e3c4e14085810a00942ac41a1834204ca06cc26b01b109ce29586a084d71444101425f88ce3ce2120c25f05490876333866d07d9047608e881f104908666b28d63096235420ebc52f0a560dfc20740f981f2190a0e6ce031b020c7c706418d803e0734122417b848206340bd821705b90636135821d041e0cea0c4c14d149d061e505814d1661057602682d282b70624172410389b612ac2e440dd937e01a45f740298fde04840eb818706e217348dc8103005203746878d291a4a348c639815d1a0903762c782732152396c7438ca50432056a014cd2b1d7e32e42e88028809f007c0e0818d009e0372048c35d01220d521a7cd1f1a5a0c7c67143499a5e33ac18f8d4c809f13640274343810e46da0ebc133030e17341ec831f03ad0cee6cc8e6b063e39ea17dc099029a26e216fc297096616ca16ece571b22) (ReplayFast.packedGroup 6 0x3c239837a8037007c0048245029a2fcc013801b001d009e0c6801f048a05f4155401b800e006456080270c810026004800700322b0432484810c82187400d826b1fc218ac01a86210c4e09f400f847f085e0104014403584fa07444a7898508fe032403c824908ce068a00dc00700322b04320862b0c42189c7f08009003609f400f861d0c921204099847f085e00a403382910cbe3e0200dc01900121cfc0038ac10c82189c01d86c1075e18848b5801f03821874324848100d604cc23f847306ca10bc101807d07ba45ec274834d067215440e687a70f56297c3a8801b03de06a46b9401b82660e2c119815901b50066009916b1e1a187400c8025029a006c0c681d108e602640f683ea8037006401280131e1a18748b5826b0266007c38e847308ee0d9410186a109d214d400d89d913960e4c4ee88d1023605e200dc2f10036275c4e389cf0b62233a00dc01b05d223344e284870275006e2ac81ed139204ec465401980263c3430e916b04d604cc00c847308ee081c00d8069137a26e40f689ba8037007c5f58bdd072605e45f740198026002478686c1075e1884313916b0e7e19dc1358685000e0a54099801f0716006400d8245011a4574217828880370024009916b04d61cfc36083af1e1a187400f81c1000e0a5433b8019003628e41d1809903da28da00dc53b000e0a54099838b02fa457447d89290192068c86184668033007c0e089c1129e26140e888c9019213dc86184648027002400f80130c921904240861d1fc2189c310862b08fe10bc00c827d005200d40e889bf093e006a01ac01f0012004c32484810c8218747f0862b08fe006413e802900f21884313842f02660e2c01a8041801211fc03c86410c3a192424084f50a7604cc1c5855114d21e9c0698be905d2061c52f90fa80530d8c5f98a3f17da2cd4064825e8033002438e80130c821884313842f08fe18ac30e8649003e127c00c8039064e029c4de89bf003726ec12b89b88033007c0128107003227844ed81c503da275200cc025003e1adc4ec839304ae272a00bc363002b1adc2ee4013800e1684004801302fe00642be866f08fe1a7432884290d5a08c40b58021002a005c38e82288033004c00382310cce00fc0034013800e1684004801308c6006423f86a1060618b42af847907ba0c1c0274013801211fc00385a100321c74350830308f208c40b4400f803e06245f740098012001c0ca86410c92004c00c812104e61a842938547005201342a19119025a04c42b7838902ca05c40b686ab08de164c0a34009801e001c0ca864901e2004c00c8133001204040e6400f800e004c18e4009800e113c2b981210b8e160c18740078012024c007805d06ae05b400c89f305a6011c0898133071611fc003804100f61a84271827d00f2024429a82c50036197c27782111fa5001e004805d012611fc007801913e60b4c03181090136020c003917c80c7024c23f8009001e01741ab816d003227cc169806300fe1ac43c38a2301ca1912003c35702de001a03fc0630cfe024c004801913e60b4c404807f0a8e138c795821c80ff19f40048093001e01741ab817102ca008400c89f305a62024370900701620b82031c09308fe0024007805d06ae05b40b88165004200644f982d310121ab43578853044a0f741708a230bda018a02ec0090d02435c357833900ba109c096405d8032024c4f982d30012058437085b31e1e435c404868110a617040b8871d003e419c85b87e901be3d2c0a340098032024c4f9800f0266007c004835706ba42dc2e3871d00fe09f40e0805d052214dc6ba8d771ae60aa4423405d801e00242f083568013024c4f9801905a602b40078133003e002421f86ad0c3a0204010805d004a1fa429b8401020e021c35b865f13b2272c3c989d2810f27544f089db139a0fcc29e808508aa1dd4876405d810211fc0ab801f0716021c01c836300ba28fc0468b99019a3ebc7b1408781020084043843f08fe007c8718007064e1d0405389c1137e26ec4dc87e90ef226f2053c133003e01a42ee873917dd020621f8157003e1c740b0834b1e5a09f404080a7138226fc4dd89b90fd21de40e840a788fe09f403c86ad0c3a007c00d8bef05d22f6c3f481ed17d1020613e813300ba02341298be7027e0712004c09308fe055c4f9801905a602b400780ed01e206e4040868102c201fc1a586af06721fa4004827d00f202cc0534009826600240fe81eb0532085432c81aa8167007c055801b1382074424289ba81572fbc5f4848505d1029e1c5805d011a2fb41298be7090a409a040c1b9012611fc8718093004206e400c89f305a6038c0b3847f0266138433e830d014e14ac34e811104aa020420140a78126008400c89f305a603c400786a107de19f407884d30cdd024e00780190126029c055868106ae0b4c05980f1087d02ce00c8093014e0b4c00780ab0d020d5c010867d087e44bc32280b18bc6157a055c6ad0d5e029c049801902661fa431080ab02420dc41ba82d30c92079c0ea869d141102ae00c80a70d5a0b4c31d86af0242171c07780210b4a15aa053c3f70d5e027e15083468127024c404831a812704840858019068e0b4a007c00f04d611dc096400f81261b0413580190266007c0908cd306e207940e0869b001d024e1b2809313e601f400c880d017a))) (q (q (ReplayFast.packedGroup 6 0x38c075851309a60cf40404091804a00bc048809513c209a430381bd09aa0be447089d513b618740fb89de812b1d3c669801b0bb90246012802f019600b41b183d30d62275430e862b0ba901362548012805f025404c802f004a01344d8875b130e02440568390812b00bc048804d005e009478589b109fe232c4e4871f00e501360178091009a00bc01284950e9e3d1c2e3823d003e07144c389a501320b8c1dd86731e16232c27f84fd139246240cc8072809b00bc2858090805f01344928f0b005d0136017804d09fe2f6a026c9b9005e0e6c32c804d14ce0262042c6590735013639e802f937201340178099005a071427a8085171e050c04a8b2b0c5a297409583af09d612040dd4095809a26e40178099010a2e3c0be912d010e2f5c5ed836116c1021685b8b2b009a26e401780990d0205f43f48bd7047a021421d4091809a1adc01681c4809b03045ee402981220134014823f0e7e0cd2014c02905aa02440128967009a0a740d2833522d625a2014c091009a0a7400986b702960334669838f005102460268a91010e2a5414e809513ce25940be809114da004c53c81f106c2171c8968a80812342dc043862d14ba2a0454a812b075e050c8b684ea809b1d3c785835c806f0134020841b00c500b61018677019e1ab431086270d5e334c288874f06ca043c04881c108c200b41c38309006d033e3a78073019a0ca400940cd93e60d9400440cb8a9e006a019c9bb00d20e4a018c03300620032063c40d07a6179c04140c588ae0022060c025139501c605283250b2d001e0038070817f001c18940bd800e047205dc007051902e600381c8816f001c09440b5800e06ca059c007036102c60038c9c815f001c0f140ad800e08b2053c00702e9027e00385e88137001c0c54097800e0e7a049c007048d0246003849a811b001c151406f800e01ba043c00708b1020e0038e9a8103001c152407f800e108a03ec007219501ee003841680ef001c7d54075800e07a2035c0071a6501960038e9280c7001c7574061800e1a9a02fc007198d016e0038e3e80b3001c6494057800e05da02ac0071dc1013e0038eb2809b001c7584047800e31d2020c007196100ee0038e94806b001c6534033800e00cc0578d3480670a1c05b40319d8609ec6a4402f97ba01a44dc402d800e0452014ca83004a258a013c119032201a45b4401d800e0a3486b4011800e0072006c0071d6a001c0178cc5006a3b7c021800d00620fa40168027005235b407b805700664174153864505ae0b3476b8e9902ee0f8c0e380970ab60bb4201872901fe0042019c6430c5a4152014c007008600bc016802705b2190c014803a801b001c0198007005a01846b68055005e331401a8edf0062009c771841b1d6a03dc07d800d0bfe153c0de85a50082086c42a8e44808301d416a86d70daa1e2c396848d01920baa01ac0410c92001c1d080348083010c01a804b0b3e010201ac007005e00b40138043006a00ec7724041807a3d5201dc0070546377c07b4035800e172c0168027006a35b416c8642806b00bc06080f6805f001c01780f31c1100be003802f0c8600ec428402f800e00b402f802720aa0b341ac82a2805b001c73a802d198a0d640038e75005a33140178edf207e3b9475a82170b6a009c15285410aba0102017c0071cea00bc0038ee5005a33140138eb5042e00d46b680e101ce03a469c82a301f23b8c05c844b004a2a4201ac007042e162c2da805b0e361d4c2e98419009900be0038e75005a33140178e451d6a05dc152820f01c235b42e182b3039e070a017c0071cea00b45608cc4805b001c01682151d6900b60038027005a00d420a802f1dbe011c772841f0099011e021803d0fcd00be003841b009900b60038031005e00b476f8e451b7616b428a4035800e016401380750dae1d4c01a8ee505de02d476f8fa11c8900d6003805900ea1b5439686d70f16009c0218ee3001a153c2478035073a168476f844b1a7216f40e98eb51d320aa4175403d800e00f201ac007008600d401eceff001900d60038e4500b201d43688709006a00f42c28f72807b001c722805900ea1b4438482a5006a02f40e18f551dbd00d60038eb502ee0a9403b8ee704b609047a38554804f001c1068eb5006a391415280471dca178c2f680431e923b8c76f803d004e331420d804f01c635b402b90590d9e3dfc1158e75056607cc19682f31e160032027c0071c11009e0038035004d011e0038035054a0d6400385cb008e35b401a82a502ee027475a8cc5046e013c1218ee704423b7c02ec04b017d013e00380471ada015c01a8e45041a0194026c0331dc5011e003803500520a92021c007006501066b680e71c1100ee0038358806b001c182803389420032014c0e31c11009e1ac82a4803f001c2e2401b800e00341c681908003001c2a5800103d2168c0d98699081e110c0fa40018b46006c2a5831b000e12ac00085fd07d9006e003854b0b461a6400d831b000205fc062829280371a64023854b0b4618e431e8033000e15dc26e84ad0002040c04e82010525006601291288027001c00640098d46001e003800913e6169c04f8462801f04dc3d740098026002400380191582192433b871d06ca0ea417a80f301d2053a004c0070032010c035801f07160024122818d029a006c342808d025e) (ReplayFast.packedGroup 6 0x442a980210882005a010c5db0b7e01ea00bc59b0bfa12ec149915b07360d5c15e81fb07920aea008c03700b201bc00b841b04c2016a006c0430c8a00040108057001a090c008802b199200a2015c09d00b9008600680430002008429b85408043001c664855a801b010c0068001005e00840248f6f006e099c18f8017006900860178001014e026c010841f07f2024a010c0a7001a020c01b401780ca106c01d400180261284005802f004200040068017006200dc20d827f00d50086000808100a216b401083ad0025008601080010102150407b85ed00bd00860008f6f01010006000807500563dbc015802f0002010405e8021009e107401f402b8056011e24e8012808318f4015403f808e099401a402b805618dc00080b30082002c0178037007e0834026841b009f01ac1328064807f002c015800100ea004c220839b107e00fa020c02b000201d411885408057000403a87ef000d00060008043003303dc2a6864680030004017800b8dca004a000c0010c7a03da000c0010026105427f807c800318f407e823b01ae034416780a30afe159c05480130736054422081bf0aa600040eb800b0576006402940218082018c0274017808209fc0234005802601cc1c6802d000a171c00b4005805a00140098073071a0e6405f809706aa0d5c0b68021004a27cc00480870cb2007c08386b713560e4c2ee867307a6091429b8163028600bc01189d8804300ac71583211b4900160108005010a008400980730732025c1a283391bde0c5c18a83191aee372c6ff86b501ea02244f9808c8113008416780870b660f3478d86ac810b00840098073073202fc04b832d1be60ce41a08def1bb20c5c18a83191aee372c6ff835105163edc35a8df91bc237ec64385f70b0e3e7c0fc4021802601cc1cc8097010a008410681d902d6088c6fc8dd90b6a02241458fb71bc237ec32485f7014203946aa4089802601cc1cc8021012e02140ec802d003e1adc67989f3010e02c46fd839308a237d2042c01300e6025c6e5832306420c546ff8d770e2637ba041c09b04f2106c02d4063883a018a03dc0110051001e2198007005d01e620e802e80cf01d405a81f480330d6c1178231000d003e2e38067001e1a043f48beb003226f2033c00f0e3a021c0428067048a253c06984f500ef20c403d87a880cf42dc38e8079010a019c4e084f50a7201da033d0b70e3a021c03c80850512019c041856c80cf021c06480670bba02245f74085946e019c5f2408389ea01da033c083033a019c0428be1216e171c0438b2d176a0ba406480899e7201ec37e4085810605f429d84f5003242dc03b4083a1ce11f200cc54f0b8e0064009407b8bae01b203bc19d0d0220c424287a714be171c35682490289019e34089bb216e171c3f4898500f20b2c4de401580ce0052034c78d003e13d429d854f0aa201a4038c62b010e02ac036cc1f00e501a624f812b0c89019e0168067005a0d5a033c4bf00da093c1aa405f8c8615340464059817202dc02c8261006901361de8047008200d4157805e806714a4030401f803e069c033401f8066007c012899100d20ab402681a5041101a6250807100d21874019801f004a264402683bb019208247f487850e0a451424588d280e33bfc12980690c3a00cc00f8025132201341dd80c9033a1174104843d090600bc785850711a604dc27891450dfe1c043a887db0d9211a4203843110421d7c65040698066007c0128991009a03241048eff087a094c29e86e5005e102424182b707e613b43bf87810eee1d3422981350841013600f802512b6005424f801f004a256c03480150e3a01341e980831e6e022404f833a809b013400f4069803e009439e895a807305f429d8467033e132c2668fad0aa1007e00f800f8a8a1f74007401f80d2019c0198b3513860ab401c8a3f0192007c5cc912d05fe082200fc0130b8e007a034c077092e01c44e1807b147e122c49780690dfa175c04284b680d3270c0198b35225a155c034407780e202444e182ad002601dc01782091e761ea43bb8597014a0fcc0c78659018901c60388077005d0226044808b06b501c6129809100f628fc0198b35138601c44978493055a13cc46a8161173101c627d809100f628fc0198b3513864384156853b0cc201c2048c49500ee00bc1568489041101ee26a803880ef102c398852900f5007e4e1801f06c501c646a806986c6171c5cc403390de00ca033c9db004a2fb2019cf4700660b7400940339e8e009e4f9862d216e1ab43ad807f1fc2030c33f852900ee0fb41268300803f0e545b5401b814a00ba007c087092a003c3a78015005e3c2c08b801b146e007c51c401b9e161d3c00d801f17ce249c7be8072803f3c2c11384830a91006e24a8be1197624a2007c015137613fc4df853d129e1d3c4e18f0b1192003c03940158e3a00543f0874f06ad005600a8091005a00e200ac087002600540348685005e007c00d82e4803f005435b8032803701c401340158e3a005415a8087003627045f7873916d100560178067004a024400a83d3012a065c358801f021e1874315850b0cb227644ee87930725025603386b70121005603380910e7a0052033c02f012a26bc03485dd0e9e06f426a871d07360d8c83e88e1176e2e1432c891700ce087c5da409599a60a7c2bd801f018e)) (q (ReplayFast.packedGroup 4 0x106c75e401180120182007ce4f04ea3b02006c78f0009001e000800d000e09bc655400d80aa351c1378ea08013151400240079a8631e46a3843300f10016016800f010e171c7a3801f002a001400684f5000e004c0088009147500462e3801f1e8e005427a801300361ab427086b1075e004400b89bd025600cc398401b810e2e54004c12b0012191432c849f0035005e0be8143183a023c79f802f0f4e01a2009cb9107d626ec596812b1bc62352003c00d09ea171c00a8f47000e2e441f589bb00262cb2003c62b001a13d42e38015010e001c4a78a3900ee28ea003c62b0c3a00347a385c7000e2c644d18b930192121401c40078c56003427a8f47002226f4003801391aa44b41fd8070802313d404388310f4e1ea479f85d707a226140368b30801b171c00a8f4713820e4c51e8b970ada19cc0a183c3001a18743158beb0192077c37e87010bae1f6c0388fe8801b021c5f7812b0c8a002424c849f0cb200345f5400f80260cc400289f3001200442d58463003e005c355801d001e438a00ec71d0029005e043800909a21ab2008c02713e6007405d801505910036011802e80173aec20e8ec0800f262c0128b2e80030004006800720f600f4000800d000e011c18840078002004c25080070b32000400984a1001a001c245800b005e) (ReplayFast.packedGroup 3 0x141c88011000218dc09540018022003400380f10002012c022800905850006006800701da00040788011086600bc0058263001e000c6558419083e32a2007c0010016098c219802f00063a8474e841b1959000e1498fb70005002e219802f001e004c0058cb48027106420f8cb2801f10cc009802e800710cc01780010006003c00a841b196e09d464c401582aa3af2001c433005e00040018015083e0414005401582720002001c419083a000a003c011000e002403f8066800f0014372802f000a46e400084a100323dbc05e8007083202ba009cec1196e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28040 : (runProg 6 (evenMask 217) (s28040,get4 s28040 0) p28040).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h64 h72 h78 h81 h88 h90 h92 h96 h102 h120 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u126 (R u109 Z3134 109) 126) 127)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28040 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4076,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z981,Z5219,Z981,Z981⟩,⟨(R Z1780 u102 102),(R Z5817 u102 102),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2720 113),(R Z7344 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z175,Z4528,Z175,Z175⟩,⟨Z1112,(R Z5353 u96 96),Z1112,Z1112⟩,⟨Z2049,Z6758,Z2049,Z2049⟩,⟨(R u127 (R u107 Z3044 107) 127),(R Z7569 u88 88),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4979 u90 90),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1278,Z5488,Z1278,Z1278⟩,⟨(R u107 Z2270 107),Z6942,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3464⟩,⟨⟨(R u45 Z634 45),(R Z5099 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1514 u125 125),(R Z5640 u90 90),(R Z1514 u125 125),(R Z1514 u125 125)⟩,⟨(R u113 Z2518 113),(R Z7184 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4168 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1008,(R Z5244 u90 90),Z1008,Z1008⟩,⟨Z1858,Z6042,Z1858,Z1858⟩,⟨(R u127 (R u120 Z2815 120) 127),Z7417,(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨(R u65 Z231 65),Z4600,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1144 u88 88),Z5403,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u120 (R u72 Z2095 72) 120),Z6800,(R u120 (R u72 Z2095 72) 120),(R u120 (R u72 Z2095 72) 120)⟩,⟨(R (R u126 (R Z3205 u125 125) 126) u128 128),Z7618,(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩,⟨⟨Z484,Z5007,Z484,Z484⟩,⟨Z1324,Z5533,Z1324,Z1324⟩,⟨(R u45 Z2310 45),(R Z6973 u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3521⟩,⟨⟨(R Z747 u16 16),(R (R Z5124 u78 78) u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1540,(R Z5681 u102 102),Z1540,Z1540⟩,⟨(R u113 Z2552 113),(R Z7227 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4316,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1063,Z5279,Z1063,Z1063⟩,⟨(R u109 Z1931 109),(R Z6258 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),Z7455,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z300,(R Z4906 u78 78),Z300,Z300⟩,⟨Z1161,(R Z5436 u90 90),Z1161,Z1161⟩,⟨Z2204,Z6850,Z2204,Z2204⟩,⟨Z3320,(R Z7673 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u43 Z530 43),Z5042,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u92 Z1391 92),(R Z5561 u102 102),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u45 Z2338 45),Z7014,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3575⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R (R Z5152 u78 78) u96 96),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1586,Z5720,Z1586,Z1586⟩,⟨(R u113 Z2613 113),Z7272,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4429 u90 90) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1096,(R Z5319 u102 102),Z1096,Z1096⟩,⟨Z2017,Z6434,Z2017,Z2017⟩,⟨(R Z2967 u62 62),(R Z7503 u88 88),(R Z2967 u62 62),(R Z2967 u62 62)⟩⟩,⟨⟨(R u72 Z380 72),Z4937,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R Z1199 u88 88),Z5459,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u107 Z2238 107),Z6904,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3380,Z7782,Z3380,Z3380⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z5075 u78 78) u90 90),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1467,(R (R Z5608 u90 90) u96 96),Z1467,Z1467⟩,⟨(R u49 Z2492 49),(R Z7109 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3632⟩,⟨⟨(R (R Z930 u81 81) u90 90),(R Z5184 u78 78),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨(R u64 Z1629 64),(R (R Z5761 u96 96) u102 102),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u120 Z2666 120),(R (R Z7320 u16 16) u88 88),(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4092 u102 102),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z986 u81 81),(R Z5225 u96 96),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u43 Z1789 43),(R Z5829 u102 102),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2744,(R Z7366 u16 16),Z2744,Z2744⟩⟩,⟨⟨(R u72 Z185 72),Z4536,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1126,Z5366,Z1126,Z1126⟩,⟨Z2060,(R Z6770 u16 16),Z2060,Z2060⟩,⟨(R Z3076 u28 28),(R Z7574 u88 88),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4983 u90 90) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1299,Z5496,Z1299,Z1299⟩,⟨(R u107 Z2274 107),Z6951,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3489⟩,⟨⟨(R u109 Z663 109),(R (R Z5107 u78 78) u102 102),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1518 u125 125),(R Z5655 u102 102),(R Z1518 u125 125),(R Z1518 u125 125)⟩,⟨(R u49 Z2524 49),(R Z7190 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3694⟩⟩,⟨⟨⟨Z35,(R Z4204 u90 90),Z35,Z35⟩,⟨(R u92 Z1023 92),Z5253,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1875,Z6066,Z1875,Z1875⟩,⟨(R u120 Z2820 120),(R Z7425 u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4628 u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1149,Z5420,Z1149,Z1149⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6811,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u126 (R Z3209 u125 125) 126),(R Z7637 u88 88),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z5014 u96 96),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R Z1330 u28 28),Z5539,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 Z2315 109),(R Z6977 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3547⟩,⟨⟨Z753,(R Z5131 u78 78),Z753,Z753⟩,⟨(R Z1545 u62 62),Z5688,(R Z1545 u62 62),(R Z1545 u62 62)⟩,⟨(R u113 Z2556 113),(R Z7232 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4332 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1070,(R Z5289 u102 102),Z1070,Z1070⟩,⟨Z1955,(R Z6302 u88 88),Z1955,Z1955⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),Z7466,(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨Z320,(R (R Z4911 u78 78) u96 96),Z320,Z320⟩,⟨Z1185,(R Z5444 u96 96),Z1185,Z1185⟩,⟨(R u43 Z2213 43),Z6857,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3326,Z7697,Z3326,Z3326⟩⟩,⟨⟨(R u107 Z545 107),(R Z5058 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1412,Z5572,Z1412,Z1412⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7023,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3593⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5159 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1609,(R Z5729 u102 102),Z1609,Z1609⟩,⟨Z2626,(R Z7294 u16 16),Z2626,Z2626⟩,Z3810⟩⟩,⟨⟨⟨Z139,(R Z4448 u90 90),Z139,Z139⟩,⟨Z1100,Z5324,Z1100,Z1100⟩,⟨Z2022,(R Z6466 u88 88),Z2022,Z2022⟩,⟨(R u126 Z2983 126),Z7516,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u72 Z386 72),Z4955,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R Z1223 u56 56),(R Z5466 u96 96),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2242,Z6910,Z2242,Z2242⟩,⟨Z3432,Z7799,Z3432,Z3432⟩⟩,⟨⟨(R u92 Z599 92),(R Z5081 u78 78),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1487,(R (R Z5612 u90 90) u96 96),Z1487,Z1487⟩,⟨(R u49 Z2499 49),Z7139,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3641⟩,⟨⟨(R (R Z934 u81 81) u90 90),Z5203,(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5768 u96 96),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u120 Z2671 120),(R Z7327 u16 16),(R u120 Z2671 120),(R u120 Z2671 120)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4112,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z992,(R Z5235 u90 90),Z992,Z992⟩,⟨(R u107 Z1830 107),Z5854,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u126 (R u120 Z2762 120) 126),Z7400,(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨Z194,(R Z4564 u96 96),Z194,Z194⟩,⟨Z1130,(R (R Z5374 u96 96) u102 102),Z1130,Z1130⟩,⟨(R u120 Z2081 120),(R Z6781 u88 88),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u92 Z3094 92),Z7584,(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨Z455,Z4991,Z455,Z455⟩,⟨(R (R Z1305 u81 81) u90 90),(R Z5515 u90 90),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨(R u107 Z2278 107),Z6960,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3496⟩,⟨⟨(R Z692 u16 16),(R Z5112 u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1522,(R (R Z5664 u96 96) u102 102),Z1522,Z1522⟩,⟨(R u49 Z2528 49),Z7197,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4228,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u92 Z1030 92),Z5263,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1885,Z6118,Z1885,Z1885⟩,⟨(R u127 Z2827 127),(R Z7430 u88 88),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨Z265,Z4656,Z265,Z265⟩,⟨Z1153,Z5424,Z1153,Z1153⟩,⟨Z2175,(R Z6820 u88 88),Z2175,Z2175⟩,⟨(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R Z7654 u88 88),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z5023,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R Z1381 u28 28),(R Z5545 u96 96),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2326 109),Z6988,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3555⟩,⟨⟨(R Z773 u111 111),(R Z5139 u78 78),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1573,Z5699,Z1573,Z1573⟩,⟨(R u49 Z2577 49),Z7240,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4352,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1082,Z5300,Z1082,Z1082⟩,⟨Z1962,Z6366,Z1962,Z1962⟩,⟨(R u113 Z2921 113),Z7475,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z332 72),(R Z4916 u78 78),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1189,Z5448,Z1189,Z1189⟩,⟨(R u43 Z2225 43),Z6869,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3352,Z7714,Z3352,Z3352⟩⟩,⟨⟨(R u107 Z556 107),(R Z5064 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u92 Z1459 92),(R (R Z5590 u90 90) u102 102),(R u92 Z1459 92),(R u92 Z1459 92)⟩,⟨(R Z2457 u16 16),(R Z7041 u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3606⟩,⟨⟨Z905,(R (R Z5166 u78 78) u102 102),Z905,Z905⟩,⟨(R u127 Z1613 127),Z5738,(R u127 Z1613 127),(R u127 Z1613 127)⟩,⟨(R Z2650 u56 56),(R Z7301 u16 16),(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3817⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4476 u96 96),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1104,Z5333,Z1104,Z1104⟩,⟨Z2035,Z6718,Z2035,Z2035⟩,⟨Z2999,Z7533,Z2999,Z2999⟩⟩,⟨⟨(R u72 Z394 72),Z4959,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5473 u102 102),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u43 Z2246 43),(R Z6919 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3439,Z7844,Z3439,Z3439⟩⟩,⟨⟨(R u92 Z607 92),(R (R Z5089 u78 78) u90 90),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1493,(R Z5622 u90 90),Z1493,Z1493⟩,⟨(R u113 Z2507 113),(R Z7173 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3656⟩,⟨⟨Z954,Z5210,Z954,Z954⟩,⟨Z1731,(R Z5776 u96 96),Z1731,Z1731⟩,⟨Z2678,(R (R Z7334 u16 16) u88 88),Z2678,Z2678⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4144 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z999,(R (R Z5239 u90 90) u102 102),Z999,Z999⟩,⟨Z1849,(R Z5982 u88 88),Z1849,Z1849⟩,⟨(R u126 (R u120 Z2775 120) 126),Z7409,(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4572 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1140,(R Z5379 u96 96),Z1140,Z1140⟩,⟨(R u120 (R u72 Z2085 72) 120),Z6788,(R u120 (R u72 Z2085 72) 120),(R u120 (R u72 Z2085 72) 120)⟩,⟨(R u126 Z3201 126),Z7601,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z472,Z5003,Z472,Z472⟩,⟨Z1314,(R Z5522 u96 96),Z1314,Z1314⟩,⟨(R u45 Z2301 45),Z6966,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3505⟩,⟨⟨Z696,(R (R (R Z5119 u78 78) u90 90) u102 102),Z696,Z696⟩,⟨Z1530,(R Z5669 u96 96),Z1530,Z1530⟩,⟨(R u49 Z2532 49),Z7210,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4256,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1042,(R Z5270 u96 96),Z1042,Z1042⟩,⟨Z1889,(R Z6233 u16 16),Z1889,Z1889⟩,⟨(R u120 Z2869 120),Z7439,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z273 u8 8),Z4684,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1157,(R Z5432 u90 90),Z1157,Z1157⟩,⟨Z2199,(R Z6825 u88 88),Z2199,Z2199⟩,⟨(R u64 (R (R Z3289 u56 56) u63 63) 64),(R Z7663 u88 88),(R u64 (R (R Z3289 u56 56) u63 63) 64),(R u64 (R (R Z3289 u56 56) u63 63) 64)⟩⟩,⟨⟨(R u43 Z521 43),(R Z5031 u102 102),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u92 Z1387 92),Z5552,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u45 Z2331 45),Z7005,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3569⟩,⟨⟨(R u72 Z808 72),(R (R Z5148 u78 78) u96 96),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1578,(R Z5711 u96 96),Z1578,Z1578⟩,⟨(R u113 Z2602 113),Z7260,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4388,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1091 u81 81),Z5315,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1967,Z6418,Z1967,Z1967⟩,⟨Z2946,Z7484,Z2946,Z2946⟩⟩,⟨⟨Z340,Z4926,Z340,Z340⟩,⟨Z1193,Z5455,Z1193,Z1193⟩,⟨(R u107 Z2230 107),Z6879,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3372,Z7773,Z3372,Z3372⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z5068 u78 78),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u92 (R Z1463 u90 90) 92),(R (R Z5598 u90 90) u96 96),(R u92 (R Z1463 u90 90) 92),(R u92 (R Z1463 u90 90) 92)⟩,⟨(R (R Z2485 u111 111) u128 128),(R Z7065 u16 16),(R (R Z2485 u111 111) u128 128),(R (R Z2485 u111 111) u128 128)⟩,Z3616⟩,⟨⟨Z921,(R Z5173 u78 78),Z921,Z921⟩,⟨(R u127 Z1617 127),(R Z5754 u96 96),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u120 Z2659 120),(R (R Z7308 u16 16) u88 88),(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3830⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4504,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1108,(R (R Z5342 u90 90) u96 96),Z1108,Z1108⟩,⟨(R Z2044 u111 111),Z6725,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u107 Z3033 107),Z7542,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R u72 Z403 72) u88 88),(R Z4966 u90 90),(R (R u72 Z403 72) u88 88),(R (R u72 Z403 72) u88 88)⟩,⟨Z1260,Z5478,Z1260,Z1260⟩,⟨(R u43 Z2250 43),Z6933,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3458⟩,⟨⟨Z613,(R Z5093 u78 78),Z613,Z613⟩,⟨Z1500,(R Z5632 u90 90),Z1500,Z1500⟩,⟨(R u113 Z2512 113),(R Z7177 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3674⟩,⟨⟨Z960,(R Z5214 u102 102),Z960,Z960⟩,⟨Z1755,Z5799,Z1755,Z1755⟩,⟨(R u49 Z2694 49),(R (R Z7338 u16 16) u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4080,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z983 u81 81),(R Z5222 u90 90),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1781,(R Z5820 u102 102),Z1781,Z1781⟩,⟨(R u113 Z2726 113),(R Z7349 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u72 Z178 72),Z4532,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1113,(R Z5363 u96 96),Z1113,Z1113⟩,⟨Z2050,Z6760,Z2050,Z2050⟩,⟨(R u107 Z3045 107),(R Z7571 u88 88),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4980 u90 90),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1279,Z5489,Z1279,Z1279⟩,⟨(R u107 Z2271 107),Z6946,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3465⟩,⟨⟨(R u109 Z657 109),(R (R Z5102 u78 78) u90 90),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1515 u125 125),(R Z5644 u90 90),(R Z1515 u125 125),(R Z1515 u125 125)⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z7186 u16 16),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4172 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u92 Z1017 92),Z5247,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1859,Z6046,Z1859,Z1859⟩,⟨(R u120 Z2816 120),Z7419,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u65 Z232 65),Z4604,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1145 u88 88),Z5409,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2102,Z6801,Z2102,Z2102⟩,⟨(R (R u126 (R Z3206 u125 125) 126) u128 128),Z7623,(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩⟩,⟨⟨Z485,Z5009,Z485,Z485⟩,⟨Z1325,(R Z5534 u102 102),Z1325,Z1325⟩,⟨(R u45 Z2311 45),(R Z6974 u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3525⟩,⟨⟨(R Z748 u16 16),(R (R Z5128 u78 78) u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1541 u62 62),(R Z5682 u102 102),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u113 Z2553 113),(R Z7229 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4320 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1064,Z5280,Z1064,Z1064⟩,⟨(R u109 Z1936 109),(R Z6265 u16 16),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z7456,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z314,(R Z4907 u78 78),Z314,Z314⟩,⟨Z1163,(R Z5437 u90 90),Z1163,Z1163⟩,⟨Z2205,Z6851,Z2205,Z2205⟩,⟨Z3321,(R Z7674 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u43 Z531 43),Z5044,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u92 Z1392 92),(R Z5563 u102 102),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u109 Z2356 109),Z7016,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3578⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5154 u78 78) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1589,Z5722,Z1589,Z1589⟩,⟨(R u113 Z2614 113),Z7274,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4431 u90 90) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1097,Z5320,Z1097,Z1097⟩,⟨Z2018,Z6438,Z2018,Z2018⟩,⟨(R Z2971 u62 62),(R Z7506 u88 88),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R u72 Z381 72),Z4952,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1203,Z5461,Z1203,Z1203⟩,⟨(R u107 Z2239 107),(R Z6905 u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3412,Z7783,Z3412,Z3412⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z5077 u78 78),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1468,(R (R (R Z5609 u90 90) u96 96) u102 102),Z1468,Z1468⟩,⟨(R u49 Z2493 49),(R Z7111 u88 88),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3633⟩,⟨⟨(R (R Z931 u81 81) u90 90),Z5193,(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨(R u64 Z1634 64),(R (R Z5762 u96 96) u102 102),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u120 Z2667 120),(R Z7321 u16 16),(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4096,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z988 u81 81),Z5229,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u107 Z1815 107),Z5838,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R (R Z2756 u56 56) u62 62),(R Z7383 u16 16),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R u72 Z186 72),Z4544,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1127,Z5368,Z1127,Z1127⟩,⟨(R (R Z2072 u8 8) u56 56),(R Z6773 u16 16),(R (R Z2072 u8 8) u56 56),(R (R Z2072 u8 8) u56 56)⟩,⟨(R u92 Z3082 92),(R Z7575 u88 88),(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4984 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1301 u81 81) u90 90),Z5500,(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨(R u107 Z2275 107),Z6955,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3491⟩,⟨⟨(R u109 Z664 109),(R Z5108 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1519,Z5658,Z1519,Z1519⟩,⟨(R u49 Z2525 49),Z7193,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4216 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u92 Z1024 92),Z5255,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1877,Z6070,Z1877,Z1877⟩,⟨(R u127 (R u120 Z2821 120) 127),(R Z7426 u88 88),(R u127 (R u120 Z2821 120) 127),(R u127 (R u120 Z2821 120) 127)⟩⟩,⟨⟨Z244,(R Z4632 u102 102),Z244,Z244⟩,⟨Z1150,(R Z5421 u96 96),Z1150,Z1150⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6812,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u127 Z3255 127),(R Z7639 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z507 u78 78),(R Z5015 u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1333 u28 28),(R Z5542 u96 96),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u109 Z2317 109),(R Z6978 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3548⟩,⟨⟨Z758,(R Z5133 u78 78),Z758,Z758⟩,⟨(R u126 Z1554 126),Z5690,(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u113 Z2557 113),(R Z7233 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4337 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1071,Z5292,Z1071,Z1071⟩,⟨Z1956,Z6314,Z1956,Z1956⟩,⟨Z2893,Z7468,Z2893,Z2893⟩⟩,⟨⟨(R u72 Z328 72),(R Z4912 u78 78),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1186,Z5445,Z1186,Z1186⟩,⟨(R u43 Z2214 43),Z6859,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3328,Z7705,Z3328,Z3328⟩⟩,⟨⟨(R u107 Z547 107),(R Z5059 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u92 Z1447 92),Z5574,(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7027,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3598⟩,⟨⟨Z883,(R Z5160 u78 78),Z883,Z883⟩,⟨Z1610,Z5732,Z1610,Z1610⟩,⟨Z2628,(R (R Z7295 u16 16) u88 88),Z2628,Z2628⟩,Z3811⟩⟩,⟨⟨⟨Z141,(R Z4452 u90 90),Z141,Z141⟩,⟨Z1101,(R Z5327 u90 90),Z1101,Z1101⟩,⟨Z2023,(R Z6474 u88 88),Z2023,Z2023⟩,⟨(R u126 Z2984 126),Z7517,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u72 Z388 72),(R Z4956 u96 96),(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5467 u96 96),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u43 Z2243 43),Z6912,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3433,Z7808,Z3433,Z3433⟩⟩,⟨⟨Z602,(R Z5083 u78 78),Z602,Z602⟩,⟨Z1488,(R (R Z5614 u90 90) u96 96),Z1488,Z1488⟩,⟨(R u49 Z2500 49),Z7140,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3652⟩,⟨⟨Z936,Z5205,Z936,Z936⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5769 u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u120 Z2672 120),(R Z7328 u16 16),(R u120 Z2672 120),(R u120 Z2672 120)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4124 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z993,(R Z5236 u90 90),Z993,Z993⟩,⟨Z1833,Z5903,Z1833,Z1833⟩,⟨(R u126 Z2769 126),Z7402,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4565 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1131,(R Z5375 u96 96),Z1131,Z1131⟩,⟨(R u72 Z2082 72),Z6784,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨(R u92 Z3098 92),Z7598,(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨Z459,(R Z4992 u96 96),Z459,Z459⟩,⟨(R Z1306 u81 81),(R Z5516 u90 90),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u45 Z2298 45),Z6962,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3498⟩,⟨⟨(R Z693 u16 16),(R (R Z5116 u78 78) u90 90),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1524,(R Z5665 u96 96),Z1524,Z1524⟩,⟨(R u49 Z2529 49),Z7198,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4232,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1031,Z5265,Z1031,Z1031⟩,⟨Z1886,(R Z6170 u16 16),Z1886,Z1886⟩,⟨(R u127 Z2828 127),(R Z7432 u88 88),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z267,Z4661,Z267,Z267⟩,⟨Z1154,Z5425,Z1154,Z1154⟩,⟨Z2176,(R Z6822 u88 88),Z2176,Z2176⟩,⟨(R (R u127 (R Z3262 u111 111) 127) u128 128),(R Z7655 u88 88),(R (R u127 (R Z3262 u111 111) 127) u128 128),(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z5024,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R Z1382 u28 28),(R Z5546 u96 96),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z7002,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,Z3557⟩,⟨⟨(R Z774 u111 111),(R Z5142 u78 78),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1574,(R Z5708 u96 96),Z1574,Z1574⟩,⟨(R u49 Z2578 49),Z7242,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3764⟩⟩,⟨⟨⟨Z87,Z4360,Z87,Z87⟩,⟨Z1083,Z5304,Z1083,Z1083⟩,⟨Z1964,(R Z6402 u88 88),Z1964,Z1964⟩,⟨(R u113 Z2928 113),Z7477,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u72 Z334 72),(R Z4918 u78 78),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1190,Z5449,Z1190,Z1190⟩,⟨(R u107 Z2226 107),Z6870,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3353,Z7721,Z3353,Z3353⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z5065 u78 78) u102 102),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R u92 (R Z1460 u90 90) 92) u96 96),(R Z5591 u90 90),(R (R u92 (R Z1460 u90 90) 92) u96 96),(R (R u92 (R Z1460 u90 90) 92) u96 96)⟩,⟨(R (R Z2482 u111 111) u128 128),(R Z7054 u16 16),(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,Z3613⟩,⟨⟨Z906,(R (R Z5167 u78 78) u102 102),Z906,Z906⟩,⟨(R u127 Z1614 127),Z5740,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R Z2651 u56 56),(R Z7303 u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3818⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4488,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1105,Z5334,Z1105,Z1105⟩,⟨Z2038,(R Z6719 u88 88),Z2038,Z2038⟩,⟨(R u43 Z3009 43),Z7534,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u72 Z397 72),Z4960,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z1254,Z5474,Z1254,Z1254⟩,⟨(R u43 Z2247 43),(R (R Z6920 u16 16) u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3451⟩,⟨⟨(R u92 Z608 92),(R Z5090 u78 78),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1494,(R (R Z5626 u90 90) u102 102),Z1494,Z1494⟩,⟨(R u113 Z2508 113),(R Z7174 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3660⟩,⟨⟨Z957,Z5211,Z957,Z957⟩,⟨Z1742,(R Z5780 u96 96),Z1742,Z1742⟩,⟨Z2681,(R (R Z7335 u16 16) u88 88),Z2681,Z2681⟩,Z3890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4148 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1001,(R Z5240 u90 90),Z1001,Z1001⟩,⟨Z1850,Z6005,Z1850,Z1850⟩,⟨(R u126 Z2778 126),(R Z7411 u88 88),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4580 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1141,Z5384,Z1141,Z1141⟩,⟨(R u120 Z2092 120),Z6789,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u126 Z3202 126),Z7612,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z475,(R Z5004 u102 102),Z475,Z475⟩,⟨Z1315,Z5527,Z1315,Z1315⟩,⟨(R u45 Z2306 45),Z6967,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3506⟩,⟨⟨(R Z697 u16 16),(R (R Z5120 u78 78) u90 90),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1531,Z5674,Z1531,Z1531⟩,⟨(R u113 Z2549 113),Z7211,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4276 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1044,(R Z5271 u96 96),Z1044,Z1044⟩,⟨Z1890,(R Z6234 u16 16),Z1890,Z1890⟩,⟨(R u120 Z2872 120),Z7440,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u72 Z276 72),Z4700,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1158,(R (R Z5433 u90 90) u96 96),Z1158,Z1158⟩,⟨Z2201,Z6833,Z2201,Z2201⟩,⟨Z3317,(R Z7667 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u43 Z522 43),(R Z5033 u102 102),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u92 Z1388 92),Z5553,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u45 Z2333 45),Z7009,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3570⟩,⟨⟨Z810,(R (R (R Z5149 u78 78) u96 96) u102 102),Z810,Z810⟩,⟨Z1580,(R Z5712 u96 96),Z1580,Z1580⟩,⟨(R u113 Z2603 113),Z7261,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4392 u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1093 u81 81),Z5316,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1969,Z6422,Z1969,Z1969⟩,⟨Z2950,(R Z7489 u88 88),Z2950,Z2950⟩⟩,⟨⟨Z343,Z4931,Z343,Z343⟩,⟨Z1194,(R Z5456 u102 102),Z1194,Z1194⟩,⟨(R u107 Z2232 107),(R Z6901 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3373,Z7776,Z3373,Z3373⟩⟩,⟨⟨(R Z587 u16 16),(R Z5070 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R u92 Z1464 92) u96 96),(R Z5602 u90 90),(R (R u92 Z1464 92) u96 96),(R (R u92 Z1464 92) u96 96)⟩,⟨(R (R Z2486 u111 111) u128 128),Z7073,(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩,Z3618⟩,⟨⟨Z922,(R Z5175 u78 78),Z922,Z922⟩,⟨(R u127 Z1618 127),(R Z5755 u96 96),(R u127 Z1618 127),(R u127 Z1618 127)⟩,⟨(R u120 Z2661 120),(R Z7311 u16 16),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3842⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4516 u96 96),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1109,(R (R Z5344 u90 90) u102 102),Z1109,Z1109⟩,⟨(R Z2046 u111 111),Z6727,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u107 Z3035 107),Z7559,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R (R u72 Z404 72) u88 88),(R Z4969 u96 96),(R (R u72 Z404 72) u88 88),(R (R u72 Z404 72) u88 88)⟩,⟨Z1261,(R Z5481 u102 102),Z1261,Z1261⟩,⟨(R u43 Z2251 43),(R Z6934 u88 88),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3460⟩,⟨⟨Z618,(R (R Z5094 u78 78) u102 102),Z618,Z618⟩,⟨Z1503,(R Z5633 u90 90),Z1503,Z1503⟩,⟨(R u113 Z2513 113),(R Z7179 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3675⟩,⟨⟨Z967,Z5215,Z967,Z967⟩,⟨Z1756,Z5802,Z1756,Z1756⟩,⟨(R u113 Z2708 113),(R (R Z7339 u16 16) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4084 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z984 u81 81),Z5223,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1782 u102 102),(R Z5823 u102 102),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R Z2731 u125 125),(R Z7351 u16 16),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u72 Z179 72),Z4533,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1114,Z5364,Z1114,Z1114⟩,⟨Z2051,(R Z6766 u16 16),Z2051,Z2051⟩,⟨Z3052,(R Z7572 u88 88),Z3052,Z3052⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4981 u90 90) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1280,Z5491,Z1280,Z1280⟩,⟨(R u107 Z2272 107),(R Z6947 u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3467⟩,⟨⟨(R u109 Z659 109),(R (R Z5105 u78 78) u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1516 u125 125),(R Z5653 u96 96),(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨Z2522,Z7188,Z2522,Z2522⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4180 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1018,(R Z5248 u96 96),Z1018,Z1018⟩,⟨Z1862,Z6050,Z1862,Z1862⟩,⟨(R u120 Z2817 120),Z7421,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u65 Z233 65),Z4612,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1147 u88 88),(R Z5418 u90 90),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6806 u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R u126 (R Z3207 u125 125) 126) u128 128),Z7628,(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩⟩,⟨⟨Z489,(R Z5012 u96 96),Z489,Z489⟩,⟨Z1326,Z5535,Z1326,Z1326⟩,⟨(R u45 Z2312 45),(R Z6975 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3545⟩,⟨⟨(R Z749 u16 16),(R Z5129 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1543 u62 62),(R Z5684 u102 102),(R Z1543 u62 62),(R Z1543 u62 62)⟩,⟨(R u113 Z2554 113),(R Z7230 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4324,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1065,Z5282,Z1065,Z1065⟩,⟨(R Z1939 u102 102),(R Z6273 u16 16),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),Z7457,(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨Z315,(R (R Z4908 u78 78) u90 90),Z315,Z315⟩,⟨Z1164,(R Z5438 u90 90),Z1164,Z1164⟩,⟨Z2206,Z6852,Z2206,Z2206⟩,⟨Z3322,(R Z7678 u88 88),Z3322,Z3322⟩⟩,⟨⟨(R u43 Z532 43),Z5048,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u92 Z1393 92),Z5566,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z7018,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3589⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5157 u78 78) u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1594 u63 63),(R Z5726 u102 102),(R Z1594 u63 63),(R Z1594 u63 63)⟩,⟨(R u113 Z2616 113),Z7281,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4432 u90 90) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1098,Z5321,Z1098,Z1098⟩,⟨Z2020,Z6442,Z2020,Z2020⟩,⟨(R u126 Z2973 126),(R Z7507 u88 88),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u72 Z383 72),(R Z4953 u90 90),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1206,(R Z5464 u96 96),Z1206,Z1206⟩,⟨(R u107 Z2240 107),Z6906,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3415,Z7787,Z3415,Z3415⟩⟩,⟨⟨(R u92 Z594 92),(R (R Z5078 u78 78) u96 96),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1471,(R (R Z5610 u90 90) u96 96),Z1471,Z1471⟩,⟨(R u49 Z2495 49),(R Z7116 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3635⟩,⟨⟨(R Z932 u81 81),(R Z5195 u90 90),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u64 Z1640 64),(R (R Z5763 u96 96) u102 102),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨Z2669,(R Z7323 u16 16),Z2669,Z2669⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4100,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z989,Z5230,Z989,Z989⟩,⟨(R u107 Z1818 107),Z5840,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2757 u56 56),(R Z7393 u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z187,(R Z4556 u96 96),Z187,Z187⟩,⟨Z1128,Z5370,Z1128,Z1128⟩,⟨(R (R Z2074 u8 8) u56 56),Z6779,(R (R Z2074 u8 8) u56 56),(R (R Z2074 u8 8) u56 56)⟩,⟨Z3092,(R Z7576 u88 88),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z446 65),(R Z4986 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1302 u81 81) u90 90),(R Z5510 u90 90),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨(R u107 Z2276 107),Z6957,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3493⟩,⟨⟨(R Z665 u78 78),(R Z5109 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1520,Z5660,Z1520,Z1520⟩,⟨(R u49 Z2526 49),Z7194,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4220,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1025,(R Z5258 u96 96),Z1025,Z1025⟩,⟨Z1879,Z6074,Z1879,Z1879⟩,⟨(R u127 (R u120 Z2822 120) 127),(R Z7428 u88 88),(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩,⟨⟨Z247,(R Z4640 u102 102),Z247,Z247⟩,⟨Z1151,Z5422,Z1151,Z1151⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6813,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R Z7641 u88 88),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z5016 u96 96),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1360,(R (R Z5543 u96 96) u102 102),Z1360,Z1360⟩,⟨(R u109 Z2322 109),(R Z6980 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3550⟩,⟨⟨Z764,(R Z5135 u78 78),Z764,Z764⟩,⟨(R (R (R Z1566 u78 78) u90 90) u96 96),Z5693,(R (R (R Z1566 u78 78) u90 90) u96 96),(R (R (R Z1566 u78 78) u90 90) u96 96)⟩,⟨(R u113 Z2558 113),(R Z7234 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4339 u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1072,Z5295,Z1072,Z1072⟩,⟨Z1959,Z6334,Z1959,Z1959⟩,⟨(R u49 Z2898 49),Z7469,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4913 u78 78) u102 102),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1187,(R Z5446 u102 102),Z1187,Z1187⟩,⟨(R u43 Z2223 43),Z6863,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3339,Z7708,Z3339,Z3339⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z5060 u78 78) u90 90),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u92 Z1448 92),Z5578,(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7029,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3599⟩,⟨⟨Z898,(R Z5162 u78 78),Z898,Z898⟩,⟨(R u127 Z1611 127),Z5733,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨Z2642,(R Z7296 u16 16),Z2642,Z2642⟩,Z3813⟩⟩,⟨⟨⟨Z156,(R Z4460 u90 90),Z156,Z156⟩,⟨Z1102,(R Z5330 u96 96),Z1102,Z1102⟩,⟨Z2025,Z6714,Z2025,Z2025⟩,⟨(R u126 Z2989 126),Z7518,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u72 Z390 72),Z4957,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5468 u96 96),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u43 Z2244 43),Z6913,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3434,Z7813,Z3434,Z3434⟩⟩,⟨⟨(R u92 Z603 92),(R Z5085 u78 78),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1489,(R Z5619 u90 90),Z1489,Z1489⟩,⟨(R u49 Z2505 49),Z7141,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3653⟩,⟨⟨Z941,Z5208,Z941,Z941⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5771 u96 96),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u120 Z2673 120),(R Z7330 u16 16),(R u120 Z2673 120),(R u120 Z2673 120)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4132 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z995,(R (R Z5237 u90 90) u96 96),Z995,Z995⟩,⟨Z1837,Z5954,Z1837,Z1837⟩,⟨(R u126 (R u120 Z2771 120) 126),Z7405,(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4567 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1138,(R Z5376 u96 96),Z1138,Z1138⟩,⟨(R u120 Z2083 120),Z6786,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R Z3099 u128 128),Z7599,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z466,Z4997,Z466,Z466⟩,⟨Z1312,(R Z5518 u90 90),Z1312,Z1312⟩,⟨(R u45 Z2299 45),Z6963,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3500⟩,⟨⟨(R Z694 u16 16),(R (R (R Z5117 u78 78) u90 90) u96 96),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1525,(R Z5666 u96 96),Z1525,Z1525⟩,⟨(R u49 Z2530 49),(R Z7203 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4236,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u92 Z1035 92),(R Z5268 u96 96),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1887,Z6182,Z1887,Z1887⟩,⟨(R u127 Z2833 127),Z7436,(R u127 Z2833 127),(R u127 Z2833 127)⟩⟩,⟨⟨(R Z270 u8 8),Z4664,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1155,Z5426,Z1155,Z1155⟩,⟨Z2177,(R Z6823 u88 88),Z2177,Z2177⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R Z7656 u88 88),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨Z512,Z5026,Z512,Z512⟩,⟨(R Z1383 u28 28),(R Z5548 u96 96),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2329,Z7003,Z2329,Z2329⟩,Z3564⟩,⟨⟨(R Z775 u111 111),(R Z5143 u78 78),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1575,(R (R Z5709 u96 96) u102 102),Z1575,Z1575⟩,⟨(R u49 Z2579 49),Z7258,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3765⟩⟩,⟨⟨⟨Z88,(R Z4371 u90 90),Z88,Z88⟩,⟨(R Z1089 u81 81),Z5313,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1965,Z6406,Z1965,Z1965⟩,⟨(R u113 Z2934 113),Z7479,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u72 Z335 72),Z4922,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1191,Z5451,Z1191,Z1191⟩,⟨(R u107 Z2228 107),Z6871,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3357,Z7723,Z3357,Z3357⟩⟩,⟨⟨Z559,(R Z5066 u78 78),Z559,Z559⟩,⟨(R (R u92 (R Z1461 u90 90) 92) u96 96),(R Z5593 u90 90),(R (R u92 (R Z1461 u90 90) 92) u96 96),(R (R u92 (R Z1461 u90 90) 92) u96 96)⟩,⟨(R Z2483 u111 111),(R (R Z7056 u16 16) u88 88),(R Z2483 u111 111),(R Z2483 u111 111)⟩,Z3614⟩,⟨⟨Z907,(R (R Z5169 u78 78) u102 102),Z907,Z907⟩,⟨Z1615,Z5744,Z1615,Z1615⟩,⟨(R Z2653 u56 56),(R Z7305 u16 16),(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3820⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4492,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1106,Z5335,Z1106,Z1106⟩,⟨Z2041,Z6722,Z2041,Z2041⟩,⟨(R u107 Z3028 107),Z7535,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z4961,(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨Z1255,Z5475,Z1255,Z1255⟩,⟨(R u43 Z2248 43),(R Z6923 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3452⟩,⟨⟨(R u92 Z610 92),(R Z5091 u78 78),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1495,(R (R Z5627 u90 90) u102 102),Z1495,Z1495⟩,⟨(R u113 Z2509 113),(R Z7175 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3671⟩,⟨⟨Z958,(R Z5212 u96 96),Z958,Z958⟩,⟨Z1749,(R Z5790 u102 102),Z1749,Z1749⟩,⟨(R u49 Z2682 49),(R (R Z7336 u16 16) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R Z4052 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4152 u78 78) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1002,(R Z5241 u90 90),Z1002,Z1002⟩,⟨Z1853,Z6006,Z1853,Z1853⟩,⟨Z2787,Z7412,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z226 65),(R Z4592 u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1142 u88 88),(R Z5391 u102 102),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u72 Z2093 72),(R Z6794 u88 88),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨(R u126 Z3203 126),Z7613,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z477,Z5005,Z477,Z477⟩,⟨Z1316,Z5529,Z1316,Z1316⟩,⟨(R u45 Z2308 45),Z6969,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3517⟩,⟨⟨Z724,(R (R Z5121 u78 78) u90 90),Z724,Z724⟩,⟨Z1533,Z5675,Z1533,Z1533⟩,⟨(R u113 Z2550 113),(R Z7215 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4296,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1046,(R Z5272 u96 96),Z1046,Z1046⟩,⟨(R u45 Z1892 45),(R Z6242 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2878 120),Z7453,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u72 Z285 72),(R Z4904 u78 78),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1159,(R Z5434 u90 90),Z1159,Z1159⟩,⟨Z2202,Z6835,Z2202,Z2202⟩,⟨Z3318,(R Z7668 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u43 Z525 43),Z5036,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u92 Z1389 92),Z5554,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u45 Z2334 45),Z7011,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3572⟩,⟨⟨(R u72 Z812 72),(R (R Z5150 u78 78) u96 96),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1583,(R Z5714 u96 96),Z1583,Z1583⟩,⟨(R u113 Z2604 113),Z7268,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4404,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1094 u81 81),(R Z5317 u96 96),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1996,Z6426,Z1996,Z1996⟩,⟨Z2961,Z7492,Z2961,Z2961⟩⟩,⟨⟨Z346,Z4932,Z346,Z346⟩,⟨(R Z1197 u88 88),Z5457,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u107 Z2233 107),Z6902,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3375,Z7777,Z3375,Z3375⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z5073 u78 78),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R (R u92 (R Z1465 u90 90) 92) u96 96),(R Z5603 u90 90),(R (R u92 (R Z1465 u90 90) 92) u96 96),(R (R u92 (R Z1465 u90 90) 92) u96 96)⟩,⟨(R u49 Z2490 49),Z7086,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3619⟩,⟨⟨Z925,(R Z5178 u78 78),Z925,Z925⟩,⟨(R Z1619 u96 96),(R Z5756 u96 96),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨Z2663,(R Z7314 u16 16),Z2663,Z2663⟩,Z3845⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4520,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1110,(R Z5346 u90 90),Z1110,Z1110⟩,⟨(R Z2047 u111 111),Z6739,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u127 (R u107 Z3037 107) 127),Z7562,(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨(R (R u72 Z405 72) u88 88),Z4973,(R (R u72 Z405 72) u88 88),(R (R u72 Z405 72) u88 88)⟩,⟨Z1275,(R Z5482 u102 102),Z1275,Z1275⟩,⟨(R u43 Z2252 43),Z6935,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3462⟩,⟨⟨(R u45 Z622 45),(R Z5096 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1506,(R Z5635 u90 90),Z1506,Z1506⟩,⟨(R u113 Z2515 113),(R Z7181 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3680⟩,⟨⟨Z968,Z5216,Z968,Z968⟩,⟨(R Z1778 u102 102),Z5804,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2714 113),(R (R Z7340 u16 16) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4088,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z985 u81 81),Z5224,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1784,(R Z5825 u102 102),Z1784,Z1784⟩,⟨Z2734,(R Z7365 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u72 Z184 72),Z4535,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1115,(R Z5365 u102 102),Z1115,Z1115⟩,⟨Z2054,(R (R Z6767 u16 16) u88 88),Z2054,Z2054⟩,⟨(R u64 Z3063 64),(R Z7573 u88 88),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4982 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1296,Z5494,Z1296,Z1296⟩,⟨(R u107 Z2273 107),Z6950,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3488⟩,⟨⟨(R u109 Z660 109),(R Z5106 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1517 u125 125),Z5654,(R Z1517 u125 125),(R Z1517 u125 125)⟩,⟨(R u49 Z2523 49),Z7189,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3691⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z4196,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1019,Z5252,Z1019,Z1019⟩,⟨Z1866,(R Z6054 u88 88),Z1866,Z1866⟩,⟨(R u127 (R u120 Z2818 120) 127),(R Z7423 u88 88),(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4624 u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1148,Z5419,Z1148,Z1148⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6809,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R u126 (R Z3208 u125 125) 126) u128 128),(R Z7634 u88 88),(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩⟩,⟨⟨Z500,(R (R Z5013 u96 96) u102 102),Z500,Z500⟩,⟨Z1327,Z5537,Z1327,Z1327⟩,⟨(R u109 Z2314 109),(R Z6976 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3546⟩,⟨⟨Z750,(R (R Z5130 u78 78) u102 102),Z750,Z750⟩,⟨(R Z1544 u62 62),Z5687,(R Z1544 u62 62),(R Z1544 u62 62)⟩,⟨(R u113 Z2555 113),(R Z7231 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4328,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1067,(R Z5286 u102 102),Z1067,Z1067⟩,⟨Z1950,Z6298,Z1950,Z1950⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),Z7458,(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨Z318,(R Z4910 u78 78),Z318,Z318⟩,⟨Z1167,(R Z5440 u90 90),Z1167,Z1167⟩,⟨(R u43 Z2212 43),Z6853,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3325,(R Z7683 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u107 Z542 107),(R Z5057 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1397,Z5569,Z1397,Z1397⟩,⟨(R u126 (R u109 Z2361 109) 126),Z7022,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3591⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5158 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1596 u63 63),(R Z5727 u102 102),(R Z1596 u63 63),(R Z1596 u63 63)⟩,⟨(R u113 Z2617 113),Z7283,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4444 u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1099,Z5322,Z1099,Z1099⟩,⟨Z2021,(R Z6458 u88 88),Z2021,Z2021⟩,⟨(R u126 Z2978 126),(R Z7508 u88 88),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u72 Z384 72),Z4954,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R Z1222 u8 8),(R (R Z5465 u96 96) u102 102),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R (R u107 Z2241 107) u111 111),Z6909,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3418,Z7791,Z3418,Z3418⟩⟩,⟨⟨(R u92 Z597 92),(R (R Z5080 u78 78) u102 102),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨Z1477,(R (R Z5611 u90 90) u96 96),Z1477,Z1477⟩,⟨(R u49 Z2496 49),Z7138,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3639⟩,⟨⟨(R (R Z933 u81 81) u90 90),(R Z5198 u96 96),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨(R (R Z1646 u16 16) u28 28),(R (R Z5765 u96 96) u102 102),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨Z2670,(R Z7325 u16 16),Z2670,Z2670⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4104,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z990,Z5232,Z990,Z990⟩,⟨(R u107 Z1819 107),Z5844,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R (R Z2760 u56 56) u62 62),(R Z7399 u88 88),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z191,(R (R Z4560 u96 96) u102 102),Z191,Z191⟩,⟨Z1129,(R Z5373 u96 96),Z1129,Z1129⟩,⟨(R (R Z2075 u8 8) u56 56),Z6780,(R (R Z2075 u8 8) u56 56),(R (R Z2075 u8 8) u56 56)⟩,⟨(R u92 Z3093 92),Z7580,(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4988 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1304 u81 81) u90 90),(R (R Z5511 u90 90) u96 96),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨(R u107 Z2277 107),(R Z6959 u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3495⟩,⟨⟨Z688,(R Z5110 u78 78),Z688,Z688⟩,⟨Z1521,(R Z5663 u96 96),Z1521,Z1521⟩,⟨(R u49 Z2527 49),Z7196,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4224 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u92 Z1029 92),Z5262,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1884,Z6082,Z1884,Z1884⟩,⟨(R u120 Z2823 120),(R Z7429 u88 88),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨Z256,Z4652,Z256,Z256⟩,⟨Z1152,(R Z5423 u102 102),Z1152,Z1152⟩,⟨Z2155,Z6814,Z2155,Z2155⟩,⟨(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R Z7653 u88 88),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z509 u90 90),(R Z5018 u96 96),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1371,(R Z5544 u96 96),Z1371,Z1371⟩,⟨(R u109 Z2324 109),Z6987,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3553⟩,⟨⟨(R Z772 u111 111),(R (R Z5138 u78 78) u96 96),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1572,Z5695,Z1572,Z1572⟩,⟨(R u49 Z2576 49),(R Z7236 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4348,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1076,Z5298,Z1076,Z1076⟩,⟨Z1961,Z6350,Z1961,Z1961⟩,⟨(R u49 Z2902 49),Z7474,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u72 Z331 72),(R Z4914 u78 78),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1188,Z5447,Z1188,Z1188⟩,⟨(R u43 Z2224 43),Z6864,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3351,Z7710,Z3351,Z3351⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z5063 u78 78) u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u92 Z1449 92),(R (R Z5588 u90 90) u96 96),(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨Z2435,Z7032,Z2435,Z2435⟩,Z3601⟩,⟨⟨Z904,(R (R Z5165 u78 78) u102 102),Z904,Z904⟩,⟨Z1612,Z5735,Z1612,Z1612⟩,⟨Z2648,(R Z7298 u16 16),Z2648,Z2648⟩,Z3816⟩⟩,⟨⟨⟨Z161,Z4472,Z161,Z161⟩,⟨Z1103,(R Z5332 u102 102),Z1103,Z1103⟩,⟨Z2028,(R Z6715 u16 16),Z2028,Z2028⟩,⟨(R Z2996 u90 90),Z7532,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u72 Z392 72),(R Z4958 u102 102),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z5470 u96 96),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u43 Z2245 43),(R Z6917 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3436,Z7828,Z3436,Z3436⟩⟩,⟨⟨(R u92 Z605 92),(R Z5088 u78 78),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1490,(R Z5620 u90 90),Z1490,Z1490⟩,⟨(R u113 Z2506 113),Z7142,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3654⟩,⟨⟨Z953,(R Z5209 u90 90),Z953,Z953⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5774 u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2674,(R (R Z7332 u16 16) u88 88),Z2674,Z2674⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4140 u78 78) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z996,(R Z5238 u90 90),Z996,Z996⟩,⟨Z1840,Z5978,Z1840,Z1840⟩,⟨(R u120 Z2773 120),Z7406,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4568 u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1139,(R Z5377 u96 96),Z1139,Z1139⟩,⟨(R u72 Z2084 72),Z6787,(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨(R u45 Z3125 45),Z7600,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨Z471,(R Z5002 u96 96),Z471,Z471⟩,⟨Z1313,Z5521,Z1313,Z1313⟩,⟨(R u45 Z2300 45),Z6964,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3501⟩,⟨⟨(R Z695 u16 16),(R (R Z5118 u78 78) u90 90),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1527,(R Z5667 u96 96),Z1527,Z1527⟩,⟨(R u49 Z2531 49),Z7209,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4244,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1038 u88 88),(R (R Z5269 u96 96) u102 102),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1888,(R Z6186 u88 88),Z1888,Z1888⟩,⟨(R u120 Z2867 120),Z7438,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z272,Z4676,Z272,Z272⟩,⟨Z1156,Z5428,Z1156,Z1156⟩,⟨Z2178,(R Z6824 u88 88),Z2178,Z2178⟩,⟨(R u64 Z3283 64),(R Z7657 u88 88),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R u43 Z519 43),(R Z5030 u102 102),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1385 u28 28),(R Z5551 u102 102),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2330 45),Z7004,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3566⟩,⟨⟨(R Z776 u111 111),(R Z5145 u78 78),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1577,(R Z5710 u96 96),Z1577,Z1577⟩,⟨(R u49 Z2588 49),Z7259,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4384 u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1090 u81 81),(R Z5314 u90 90),(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1966,Z6414,Z1966,Z1966⟩,⟨(R Z2942 u125 125),Z7481,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u72 Z336 72),(R Z4924 u90 90),(R u72 Z336 72),(R u72 Z336 72)⟩,⟨Z1192,(R Z5454 u96 96),Z1192,Z1192⟩,⟨(R u107 Z2229 107),Z6872,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3359,Z7772,Z3359,Z3359⟩⟩,⟨⟨Z565,(R Z5067 u78 78),Z565,Z565⟩,⟨(R (R u92 (R Z1462 u90 90) 92) u96 96),(R Z5595 u90 90),(R (R u92 (R Z1462 u90 90) 92) u96 96),(R (R u92 (R Z1462 u90 90) 92) u96 96)⟩,⟨(R (R Z2484 u111 111) u128 128),(R Z7062 u16 16),(R (R Z2484 u111 111) u128 128),(R (R Z2484 u111 111) u128 128)⟩,Z3615⟩,⟨⟨Z908,(R Z5172 u78 78),Z908,Z908⟩,⟨(R u127 Z1616 127),(R (R Z5753 u96 96) u102 102),(R u127 Z1616 127),(R u127 Z1616 127)⟩,⟨(R Z2654 u56 56),(R Z7307 u16 16),(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z3823⟩⟩,⟨⟨⟨Z165,Z4496,Z165,Z165⟩,⟨Z1107,(R Z5341 u90 90),Z1107,Z1107⟩,⟨(R Z2043 u111 111),Z6723,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u127 (R u107 Z3031 107) 127),Z7536,(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4963,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1258,Z5476,Z1258,Z1258⟩,⟨(R u43 Z2249 43),(R Z6928 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3454⟩,⟨⟨(R u92 Z611 92),(R (R Z5092 u78 78) u96 96),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1497,(R (R Z5629 u90 90) u102 102),Z1497,Z1497⟩,⟨(R u113 Z2511 113),(R (R Z7176 u16 16) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3672⟩,⟨⟨Z959,Z5213,Z959,Z959⟩,⟨Z1754,(R Z5793 u102 102),Z1754,Z1754⟩,⟨(R u49 Z2688 49),(R (R Z7337 u16 16) u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4164 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1005,(R Z5242 u90 90),Z1005,Z1005⟩,⟨Z1856,Z6007,Z1856,Z1856⟩,⟨(R (R Z2809 u56 56) u63 63),Z7414,(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4596,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1143 u88 88),Z5400,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u120 (R u72 Z2094 72) 120),Z6797,(R u120 (R u72 Z2094 72) 120),(R u120 (R u72 Z2094 72) 120)⟩,⟨(R u126 Z3204 126),Z7614,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z478,Z5006,Z478,Z478⟩,⟨Z1317,(R Z5532 u96 96),Z1317,Z1317⟩,⟨(R u45 Z2309 45),(R Z6971 u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3519⟩,⟨⟨(R Z746 u16 16),(R (R Z5122 u78 78) u90 90),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1536,Z5677,Z1536,Z1536⟩,⟨(R u113 Z2551 113),Z7223,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4304,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1057,(R Z5274 u96 96),Z1057,Z1057⟩,⟨(R u109 Z1930 109),(R Z6250 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R u120 Z2887 120) u128 128),Z7454,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4905 u78 78),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1160,(R (R Z5435 u90 90) u102 102),Z1160,Z1160⟩,⟨Z2203,Z6849,Z2203,Z2203⟩,⟨Z3319,(R Z7669 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u43 Z528 43),Z5039,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R u92 Z1390 92),(R Z5560 u102 102),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u45 Z2336 45),Z7012,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3574⟩,⟨⟨(R u72 Z821 72),(R (R Z5151 u78 78) u96 96),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1584,Z5719,Z1584,Z1584⟩,⟨(R u113 Z2605 113),Z7270,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4412,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1095,Z5318,Z1095,Z1095⟩,⟨Z2006,Z6430,Z2006,Z2006⟩,⟨Z2962,Z7497,Z2962,Z2962⟩⟩,⟨⟨Z352,Z4934,Z352,Z352⟩,⟨(R Z1198 u88 88),Z5458,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u107 Z2234 107),Z6903,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3378,Z7778,Z3378,Z3378⟩⟩,⟨⟨(R Z589 u28 28),(R Z5074 u78 78),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1466,(R Z5605 u90 90),Z1466,Z1466⟩,⟨(R u49 Z2491 49),Z7098,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3620⟩,⟨⟨Z928,(R Z5180 u78 78),Z928,Z928⟩,⟨Z1627,(R Z5758 u96 96),Z1627,Z1627⟩,⟨(R u120 Z2665 120),(R Z7317 u16 16),(R u120 Z2665 120),(R u120 Z2665 120)⟩,Z3847⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4524 u102 102),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1111,(R Z5347 u90 90),Z1111,Z1111⟩,⟨(R Z2048 u111 111),Z6742,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u127 (R u107 Z3042 107) 127),(R Z7567 u88 88),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨Z406,Z4976,Z406,Z406⟩,⟨Z1276,(R Z5483 u102 102),Z1276,Z1276⟩,⟨(R u107 Z2269 107),Z6937,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3463⟩,⟨⟨(R u45 Z628 45),(R Z5097 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1509,(R Z5638 u90 90),Z1509,Z1509⟩,⟨(R u113 Z2516 113),(R Z7182 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3682⟩,⟨⟨Z980,Z5217,Z980,Z980⟩,⟨(R Z1779 u102 102),Z5808,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2719 113),(R (R Z7341 u16 16) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R Z4072 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28040 ok28040)
