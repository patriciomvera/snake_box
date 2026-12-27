import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s26154 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 116561319460892) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663461) (lf 864790088797028380) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560226109437932765320) (lf 1507411) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 131407344877774)) (node (node (lf 110511187370117) (lf 927847081589628992) (lf 110511187370117) (lf 110511187370117)) (node (lf 401449) (lf 7822284265248361283614) (lf 401449) (lf 401449)) (node (lf 5436448785) (lf 90169483231246) (lf 5436448785) (lf 5436448785)) (lf 1711436586065756268)) (node (node (lf 10035389090457605750792) (lf 6715425569931664982032) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 101717107974313) (lf 8264961094718503436332) (lf 101717107974313) (lf 101717107974313)) (node (lf 15101272265) (lf 15973466174) (lf 15101272265) (lf 15101272265)) (lf 3309875)) (node (node (lf 101715094462613) (lf 6862999526919656341528) (lf 101715094462613) (lf 101715094462613)) (node (lf 21475369022) (lf 7527109351664846848054) (lf 21475369022) (lf 21475369022)) (node (lf 1990819) (lf 1071986467645784144) (lf 1990819) (lf 1990819)) (lf 3441009))) (node (node (node (lf 1089541) (lf 1135014319085289502) (lf 1089541) (lf 1089541)) (node (lf 101716705222821) (lf 1008911876090232860) (lf 101716705222821) (lf 101716705222821)) (node (lf 59928551661581) (lf 6494001586253917896712) (lf 59928551661581) (lf 59928551661581)) (lf 16846332147)) (node (node (lf 10403045515) (lf 1135019269370642508) (lf 10403045515) (lf 10403045515)) (node (lf 105564995944592) (lf 7379472340983537303592) (lf 105564995944592) (lf 105564995944592)) (node (lf 1008921229322190992) (lf 6494019607249497178132) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 25636585534)) (node (node (lf 10134659219) (lf 8264979093723850162192) (lf 10134659219) (lf 10134659219)) (node (lf 12819325107) (lf 7600959372857044434988) (lf 12819325107) (lf 12819325107)) (node (lf 1728715) (lf 828755800930730020) (lf 1728715) (lf 1728715)) (lf 3178821)) (node (node (lf 12550627475) (lf 7379535382582227583000) (lf 12550627475) (lf 12550627475)) (node (lf 1663171) (lf 9298167919530025418806) (lf 1663171) (lf 1663171)) (lf 9003074085041038983332) (lf 3473789))) (node (node (node (lf 13221666949) (lf 1135001672419401772) (lf 13221666949) (lf 13221666949)) (node (lf 3959791659) (lf 6641602572536254922782) (lf 3959791659) (lf 3959791659)) (node (lf 8707854109071898132620) (lf 96766418878476) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139104664461525)) (node (node (lf 774698310208405636) (lf 7600743184681767469072) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 64324987412517) (lf 9297978760649094119464) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002018649834406036) (lf 107763145932836) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3547567)) (node (node (lf 117110136283283) (lf 8265096187314162008080) (lf 117110136283283) (lf 117110136283283)) (node (lf 138551351525548) (lf 7527091336166825705524) (lf 138551351525548) (lf 138551351525548)) (node (lf 15101305045) (lf 1071984265803923494) (lf 15101305045) (lf 15101305045)) (lf 3457359)) (node (node (lf 999903581552459926) (lf 7600977376260437671960) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8412670170696942895236) (lf 7527172407557188288576) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7047028777) (lf 878307490117713936))) (node (node (node (lf 40133852209159) (lf 954870335600754742) (lf 40133852209159) (lf 40133852209159)) (node (lf 59926672416805) (lf 8264952079822667284510) (lf 59926672416805) (lf 59926672416805)) (node (lf 1712209) (lf 8707628891700623392780) (lf 1712209) (lf 1712209)) (lf 206715971502168)) (node (node (lf 113809185431687) (lf 7084261372214724771856) (lf 113809185431687) (lf 113809185431687)) (node (lf 1499191) (lf 9298113868637915480104) (lf 1499191) (lf 1499191)) (node (lf 2023575) (lf 12349472816) (lf 2023575) (lf 2023575)) (lf 3440925)) (node (node (lf 10268893319) (lf 7822131139562495524888) (lf 10268893319) (lf 10268893319)) (node (lf 4228341815) (lf 7527172400960118521908) (lf 4228341815) (lf 4228341815)) (node (lf 15101272273) (lf 130854635896894) (lf 15101272273) (lf 15101272273)) (lf 3318163)) (node (node (lf 95119098552453) (lf 1134993975837704220) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729796874309) (lf 8265096218100487585864) (lf 57729796874309) (lf 57729796874309)) (lf 15772246187) (lf 1008913529116033048)))) (node (node (node (node (lf 1335429) (lf 878294296917508126) (lf 1335429) (lf 1335429)) (node (lf 57727649128487) (lf 837769590141796380) (lf 57727649128487) (lf 57727649128487)) (node (lf 1663051) (lf 76974940848136) (lf 1663051) (lf 1663051)) (lf 16040902862)) (node (node (lf 110512261177481) (lf 1135012670153392192) (lf 110512261177481) (lf 110512261177481)) (node (lf 3288703017) (lf 9298059819944828796958) (lf 3288703017) (lf 3288703017)) (node (lf 6510223377) (lf 15973072910) (lf 6510223377) (lf 6510223377)) (lf 1711436585663037532)) (node (node (lf 114908697059469) (lf 7527082309176361648144) (lf 114908697059469) (lf 114908697059469)) (node (lf 101717107875993) (lf 7527109346167288709164) (lf 101717107875993) (lf 101717107875993)) (node (lf 1007709) (lf 129756331606096) (lf 1007709) (lf 1007709)) (lf 3424567)) (node (node (lf 972861642219094152) (lf 7600869289869380583448) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953575601) (lf 7379562420672666271798) (lf 12953575601) (lf 12953575601)) (lf 7315693637) (lf 3375481))) (node (node (node (lf 1409392645) (lf 1008913530189774888) (lf 1409392645) (lf 1409392645)) (node (lf 128105521160357) (lf 954873077803057180) (lf 128105521160357) (lf 128105521160357)) (node (lf 100344827939109294114947084) (lf 828759097586614280) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 2007157)) (node (node (lf 7453250302387237781643) (lf 1008922875703066708) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 63225610002451) (lf 8264916056523206393896) (lf 63225610002451) (lf 63225610002451)) (node (lf 1745107) (lf 8707655917696434176020) (lf 1745107) (lf 1745107)) (lf 16913268928)) (node (node (lf 15944596496403) (lf 7600923328666862616592) (lf 15944596496403) (lf 15944596496403)) (node (lf 16845856939) (lf 7600977387255553949740) (lf 16845856939) (lf 16845856939)) (node (lf 9224371956932425629850) (lf 8707655926492527198244) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3375433)) (node (node (lf 1279072873654468628) (lf 8264979098121896673304) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 97926681115941660810297348) (lf 7822284280641524072506) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16577798375) (lf 3383707))) (node (node (node (lf 1006706695) (lf 878304193998700596) (lf 1006706695) (lf 1006706695)) (node (lf 1053944578930204834) (lf 7379472335485979164702) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1504246261309063238) (lf 107761535320076) (lf 1504246261309063238) (lf 1504246261309063238)) (lf 1135041812513980596)) (node (node (lf 918828891447050372) (lf 774698303697944592) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12148170917) (lf 8264979106917989695528) (lf 12148170917) (lf 12148170917)) (node (lf 729111) (lf 93469628776486) (lf 729111) (lf 729111)) (lf 3440913)) (node (node (lf 117110136283269) (lf 774702701744455704) (lf 117110136283269) (lf 117110136283269)) (node (lf 35738356244535) (lf 7084387492795500675124) (lf 35738356244535) (lf 35738356244535)) (node (lf 16980353237) (lf 855785096081817648) (lf 16980353237) (lf 16980353237)) (lf 3391829)) (node (node (lf 303139) (lf 9298086838244058185752) (lf 303139) (lf 303139)) (node (lf 6912811079) (lf 7600977398250670227520) (lf 6912811079) (lf 6912811079)) (lf 128108541542568) (lf 1008913528579162128))) (node (node (node (lf 40134926082057) (lf 878307492936286266) (lf 40134926082057) (lf 40134926082057)) (node (lf 8707655931444491223180) (lf 7379517371482252951582) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535523155985) (lf 7674638245168773726220) (lf 44535523155985) (lf 44535523155985)) (lf 1007731)) (node (node (lf 711647915559436422) (lf 7084306408210998558736) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 101717107957927) (lf 7084360466799689891884) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973385289) (lf 127555160834096) (lf 5973385289) (lf 5973385289)) (lf 3359007)) (node (node (lf 10671546503) (lf 7084306412609045069848) (lf 10671546503) (lf 10671546503)) (node (lf 4228309023) (lf 7600977391653600460852) (lf 4228309023) (lf 4228309023)) (node (lf 1925349) (lf 130855843856464) (lf 1925349) (lf 1925349)) (lf 3473761)) (node (node (lf 8412490009117514285188) (lf 1134999473395925020) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 99135164195684672269221896) (lf 9298086866831360507980) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 8389501005) (lf 107212987154460)))) (node (node (node (node (lf 1335431) (lf 878304192522305566) (lf 1335431) (lf 1335431)) (node (lf 57727112224777) (lf 900822184887795740) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772262603) (lf 93467615510536) (lf 15772262603) (lf 15772262603)) (lf 7315529777)) (node (node (lf 7379454317793297612932) (lf 954873085252239432) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3288670225) (lf 9298086841542593069086) (lf 3288670225) (lf 3288670225)) (node (lf 123709085573321) (lf 104463537258516) (lf 123709085573321) (lf 123709085573321)) (lf 2072821)) (node (node (lf 97316510998665) (lf 9297969740255699828752) (lf 97316510998665) (lf 97316510998665)) (node (lf 106115288604825) (lf 9297996777246626889772) (lf 106115288604825) (lf 106115288604825)) (node (lf 1007691) (lf 15973810280) (lf 1007691) (lf 1007691)) (lf 3522875)) (node (node (lf 972878684850651272) (lf 6863008534118911098904) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953526449) (lf 8265006136212335362102) (lf 12953526449) (lf 12953526449)) (lf 15638241477) (lf 3473785))) (node (node (node (lf 9463472261) (lf 900814494413422636) (lf 9463472261) (lf 9463472261)) (node (lf 128105521160329) (lf 954876376337989660) (lf 128105521160329) (lf 128105521160329)) (node (lf 130305886871693) (lf 8707908112678497615880) (lf 130305886871693) (lf 130305886871693)) (lf 8389566549)) (node (node (lf 42333143965709) (lf 1135030264486920288) (lf 42333143965709) (lf 42333143965709)) (node (lf 133602945179827) (lf 7527082322370501181480) (lf 133602945179827) (lf 133602945179827)) (node (lf 1744981) (lf 130854232948756) (lf 1744981) (lf 1744981)) (lf 3252619)) (node (node (lf 46731190542357) (lf 7527172381168909221904) (lf 46731190542357) (lf 46731190542357)) (node (lf 16980123835) (lf 7822347323339725979692) (lf 16980123835) (lf 16980123835)) (node (lf 8389402717) (lf 8707908128071660404772) (lf 8389402717) (lf 8389402717)) (lf 3490121)) (node (node (lf 1302559) (lf 7600923333064909127704) (lf 1302559) (lf 1302559)) (node (lf 125908377215173) (lf 7822338323837052616762) (lf 125908377215173) (lf 125908377215173)) (lf 16577781927) (lf 3506559))) (node (node (node (lf 10134560903) (lf 927848737702264884) (lf 10134560903) (lf 10134560903)) (node (lf 1417261) (lf 9297933719155262193694) (lf 1417261) (lf 1417261)) (node (lf 1504245711217672206) (lf 15973056524) (lf 1504245711217672206) (lf 1504245711217672206)) (lf 16577880247)) (node (node (lf 1140973575) (lf 864770297587531792) (lf 1140973575) (lf 1140973575)) (node (lf 16443187381) (lf 7527172394363048755240) (lf 16443187381) (lf 16443187381)) (node (lf 1540279456575832086) (lf 96768432144426) (lf 1540279456575832086) (lf 1540279456575832086)) (lf 3375385)) (node (node (lf 954862087049461892) (lf 918817891967795224) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362592311) (lf 7822257255745224917044) (lf 4362592311) (lf 4362592311)) (node (lf 1826975) (lf 130854233178160) (lf 1826975) (lf 1826975)) (lf 3539285)) (node (node (lf 1351843) (lf 774706000279355420) (lf 1351843) (lf 1351843)) (node (lf 13490512007) (lf 7822347334334842257472) (lf 13490512007) (lf 13490512007)) (lf 7315742763) (lf 810737553325326360))) (node (node (node (lf 92918464454791) (lf 954865386523361338) (lf 92918464454791) (lf 92918464454791)) (node (lf 4228210703) (lf 9297978755151535980574) (lf 4228210703) (lf 4228210703)) (node (lf 6510223439) (lf 8707664920497642422284) (lf 6510223439) (lf 6510223439)) (lf 16980599027)) (node (node (lf 927828394254614662) (lf 6862963493724590800912) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 135802505322663) (lf 7822230229749414133804) (lf 135802505322663) (lf 135802505322663)) (node (lf 794713) (lf 15973367858) (lf 794713) (lf 794713)) (lf 3490079)) (node (node (lf 13745439023113) (lf 7084324427007554584600) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691405495) (lf 7822347327737772490804) (lf 106115691405495) (lf 106115691405495)) (node (lf 1925351) (lf 130857722904684) (lf 1925351) (lf 1925351)) (lf 3162467)) (node (node (lf 3691323431) (lf 864785690750451740) (lf 3691323431) (lf 3691323431)) (node (lf 110514274869385) (lf 9298167936022699835476) (lf 110514274869385) (lf 110514274869385)) (lf 110016824868412175078228012) (lf 105557411520540)))) (node (node (node (node (lf 1597579) (lf 918841536971112478) (lf 1597579) (lf 1597579)) (node (lf 92919941079177) (lf 900825483422728220) (lf 92919941079177) (lf 92919941079177)) (node (lf 8634004080183119200394) (lf 6125057697579801018376) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 202317119488048)) (node (node (lf 9597722763) (lf 954875282128011340) (lf 9597722763) (lf 9597722763)) (node (lf 106114751766673) (lf 6641602578033813061672) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912724066449) (lf 6272631656766815633428) (lf 114912724066449) (lf 114912724066449)) (lf 3129466)) (node (node (lf 792713258540826760) (lf 7822239221555506102288) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 864792845361676440) (lf 7822284272944942678060) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1827037) (lf 828753601907441700) (lf 1827037) (lf 1827037)) (lf 3440961)) (node (node (lf 3959676955) (lf 7822239225953552613400) (lf 3959676955) (lf 3959676955)) (node (lf 1597507) (lf 7822347328837284118582) (lf 1597507) (lf 1597507)) (lf 15906676901) (lf 3375485))) (node (node (node (lf 10000375941) (lf 927848737165393964) (lf 10000375941) (lf 10000375941)) (node (lf 8560118005452542083208) (lf 6346436652957855711262) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 130306960629901) (lf 6493920523659648335884) (lf 130306960629901) (lf 130306960629901)) (lf 68727329169461)) (node (node (lf 95117487743109) (lf 6862873421732043227152) (lf 95117487743109) (lf 95117487743109)) (node (lf 6863008549520194945170) (lf 9297969753449839362088) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 102762974726248130400632852) (lf 93469494558756) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3326211)) (node (node (lf 83418980840614172431630340) (lf 7822338300747308433424) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16980123829) (lf 9298167914032467279916) (lf 16980123829) (lf 16980123829)) (node (lf 6241820701) (lf 828760199111524390) (lf 6241820701) (lf 6241820701)) (lf 3490125)) (node (node (lf 1288063580368977934) (lf 7527172385566955733016) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 125908377182341) (lf 9298086856935755857978) (lf 125908377182341) (lf 125908377182341)) (lf 7047274569) (lf 878285499884830736))) (node (node (node (lf 11208417415) (lf 1135014320561684532) (lf 11208417415) (lf 11208417415)) (node (lf 24741897609229) (lf 7379508364282998194206) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092566125297862) (lf 828752500785184780) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 25233883240)) (node (node (lf 5301854223) (lf 1134986279256293392) (lf 5301854223) (lf 5301854223)) (node (lf 16443154597) (lf 7822338313941447966760) (lf 16443154597) (lf 16443154597)) (node (lf 1728711) (lf 114360618450986) (lf 1728711) (lf 1728711)) (lf 3490073)) (node (node (lf 3691192343) (lf 6641539518842936737816) (lf 3691192343) (lf 3691192343)) (node (lf 532543) (lf 7527136372163099492404) (lf 532543) (lf 532543)) (node (lf 193520556802136) (lf 8707908134668730171440) (lf 193520556802136) (lf 193520556802136)) (lf 3539287)) (node (node (lf 1351717) (lf 864777994168942620) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 7600977402648716738632) (lf 1646665) (lf 1646665)) (lf 16846282987) (lf 878307490654584856))) (node (node (node (lf 84122371432581) (lf 900827140743299136) (lf 84122371432581) (lf 84122371432581)) (node (lf 4362477613) (lf 9297996769550045495326) (lf 4362477613) (lf 4362477613)) (node (lf 5436448841) (lf 8707800028486463782924) (lf 5436448841) (lf 5436448841)) (lf 16846250171)) (node (node (lf 26939175854089) (lf 7600833256674315042832) (lf 26939175854089) (lf 26939175854089)) (node (lf 9076626847213796245654) (lf 7084369473998944649260) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 729113) (lf 15570763880) (lf 729113) (lf 729113)) (lf 3227943)) (node (node (lf 10330573011789929414664) (lf 7822194189957278826520) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105565935583414) (lf 9298113875234985246772) (lf 105565935583414) (lf 105565935583414)) (node (lf 1990891) (lf 8707908142365311565886) (lf 1990891) (lf 1990891)) (lf 3178861)) (node (node (lf 1035920284480454790) (lf 954857684640038940) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912455598217) (lf 14161182740) (lf 114912455598217) (lf 114912455598217)) (lf 1135037413930598604) (lf 109964249595932))))) (node (node (node (node (node (lf 1106053) (lf 123158389325852) (lf 1106053) (lf 1106053)) (node (lf 22542605918217) (lf 900818886352863260) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262138234951729288) (lf 15570108499) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16040935654)) (node (node (lf 110512261111941) (lf 927848738507571264) (lf 110512261111941) (lf 110512261111941)) (node (lf 4362477585) (lf 8265006123018195828766) (lf 4362477585) (lf 4362477585)) (node (lf 6510223433) (lf 93468018163726) (lf 6510223433) (lf 6510223433)) (lf 1711436586065756252)) (node (node (lf 10035389090457605734408) (lf 6862999522521609830416) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 101717107974297) (lf 9297978762848117375020) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101272217) (lf 114362363281476) (lf 15101272217) (lf 15101272217)) (lf 3391797)) (node (node (lf 101715094446217) (lf 7084360455804573614104) (lf 101715094446217) (lf 101715094446217)) (node (lf 175926223028272) (lf 7822257256844736544822) (lf 175926223028272) (lf 175926223028272)) (lf 8929278100447367282850) (lf 3457393))) (node (node (node (lf 872488965) (lf 774711505823563816) (lf 872488965) (lf 872488965)) (node (lf 97318121808009) (lf 1135012667535654940) (lf 97318121808009) (lf 97318121808009)) (node (lf 100344827939109294114947140) (lf 828753600028393480) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16443662515)) (node (node (lf 11476787339) (lf 954876383787122766) (lf 11476787339) (lf 11476787339)) (node (lf 864788446778294416) (lf 7527046293573482151976) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1008921229322158224) (lf 828755799856988180) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 16980385985)) (node (node (lf 10403094675) (lf 9297996761853464100880) (lf 10403094675) (lf 10403094675)) (node (lf 12819325099) (lf 7822320301741961707564) (lf 12819325099) (lf 12819325099)) (node (lf 1728667) (lf 8707628904894762926116) (lf 1728667) (lf 1728667)) (lf 3293509)) (node (node (lf 15944730714125) (lf 7527109335172172431384) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 7379562422871689527354) (lf 1613893) (lf 1613893)) (lf 7047274567) (lf 3506557))) (node (node (node (lf 13221798021) (lf 1135014320024813612) (lf 13221798021) (lf 13221798021)) (node (lf 3020251147) (lf 6715389548831227346974) (lf 3020251147) (lf 3020251147)) (node (lf 8707854107422429315212) (lf 97865930522636) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139104664330421)) (node (node (lf 918813498284261508) (lf 7822104113566684741648) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64324987412501) (lf 7084387486198430908456) (lf 64324987412501) (lf 64324987412501)) (node (lf 9002984002601856041108) (lf 127554355527716) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3326217)) (node (node (lf 99516071190661) (lf 9298113855443775946768) (lf 99516071190661) (lf 99516071190661)) (node (lf 138550948823212) (lf 7822239241346715402292) (lf 138550948823212) (lf 138550948823212)) (node (lf 15101305037) (lf 828759099868315690) (lf 15101305037) (lf 15101305037)) (lf 3490127)) (node (node (lf 999903581552459918) (lf 7822338305145354944536) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8412670172895966150788) (lf 7600959383852160712768) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 128108608430249) (lf 927848735286345744))) (node (node (node (lf 13745036271621) (lf 1008913531129298998) (lf 13745036271621) (lf 13745036271621)) (node (lf 59926672416781) (lf 9297969747952281223198) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535523156041) (lf 1071950179198124044) (lf 44535523156041) (lf 44535523156041)) (lf 2056315)) (node (node (lf 113810124972175) (lf 7822131135164449013776) (lf 113810124972175) (lf 113810124972175)) (node (lf 1396149973036711974) (lf 9298167911833444024360) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 9076798002143725928598) (lf 104465416306736) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3473693)) (node (node (lf 12282175639) (lf 9297870665461944008728) (lf 12282175639) (lf 12282175639)) (node (lf 4228341791) (lf 7822320306140008218676) (lf 4228341791) (lf 4228341791)) (node (lf 1013431976714764496) (lf 1062957276547874884) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3375457)) (node (node (lf 99517145063557) (lf 774711497837576220) (lf 99517145063557) (lf 99517145063557)) (node (lf 44535120437257) (lf 9298113886230101524552) (lf 44535120437257) (lf 44535120437257)) (lf 1941613) (lf 1134990677302861848)))) (node (node (node (node (lf 1597573) (lf 810734797835231262) (lf 1597573) (lf 1597573)) (node (lf 57727112241161) (lf 864791188308672540) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302231115) (lf 78074452492296) (lf 5302231115) (lf 5302231115)) (lf 131407344877774)) (node (node (lf 110512261243017) (lf 1135014321366990912) (lf 110512261243017) (lf 110512261243017)) (node (lf 4362477613) (lf 7822338308443889827870) (lf 4362477613) (lf 4362477613)) (node (lf 114912858317001) (lf 93468420816916) (lf 114912858317001) (lf 114912858317001)) (lf 16980599029)) (node (node (lf 97316511015049) (lf 7600869285471334072336) (lf 97316511015049) (lf 97316511015049)) (node (lf 106115288703145) (lf 7600896322462261133356) (lf 106115288703145) (lf 106115288703145)) (node (lf 761883) (lf 15973613648) (lf 761883) (lf 761883)) (lf 3506487)) (node (node (lf 972878684850667668) (lf 7822230218754297856024) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1581247) (lf 7527136373262611120182) (lf 1581247) (lf 1581247)) (lf 6778560549) (lf 3408249))) (node (node (node (lf 4630618117) (lf 878300894926897196) (lf 4630618117) (lf 4630618117)) (node (lf 128104447385737) (lf 1135017065582231580) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344827939109294114897932) (lf 8560081958509419560968) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 8389566579)) (node (node (lf 1155085) (lf 1008922877850550356) (lf 1155085) (lf 1155085)) (node (lf 92487031301390908245950482) (lf 9297933724652820332584) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728707) (lf 9002803822876323872788) (lf 1728707) (lf 1728707)) (lf 1835200)) (node (node (lf 46730922074131) (lf 7822284257551779889168) (lf 46730922074131) (lf 46730922074131)) (node (lf 9224227823600260169882) (lf 7822338316140471222316) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810525) (lf 855785095276511268) (lf 1810525) (lf 1810525)) (lf 3408201)) (node (node (lf 1279072873654468620) (lf 9297996766251510611992) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 117111747322053) (lf 7822320309438543102010) (lf 117111747322053) (lf 117111747322053)) (lf 15638257863) (lf 3408255))) (node (node (node (lf 2617319431) (lf 864790095440904244) (lf 2617319431) (lf 2617319431)) (node (lf 1053936882281627786) (lf 7527046288075924013086) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 12322785372643846045710) (lf 114358605185036) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 1135041812513849524)) (node (node (lf 918828891648401540) (lf 810727101253779472) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12148170901) (lf 7379562412976084877352) (lf 12148170901) (lf 12148170901)) (node (lf 680007) (lf 96768163708966) (lf 680007) (lf 680007)) (lf 3457297)) (node (node (lf 810731505810817156) (lf 837753097467166744) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4362592315) (lf 7379535397975390371892) (lf 4362592315) (lf 4362592315)) (node (lf 16980353229) (lf 936849889374634032) (lf 16980353229) (lf 16980353229)) (lf 3424597)) (node (node (lf 319523) (lf 8265096191712208519192) (lf 319523) (lf 319523)) (node (lf 98531217785703672605851654) (lf 7822338327135587500096) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1049465172316979368) (lf 1135014318145765392))) (node (node (node (lf 79791760605864921497911300) (lf 900827140340645946) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288653839) (lf 7600878300367170224158) (lf 3288653839) (lf 3288653839)) (node (lf 53331750412361) (lf 8707655913298387664908) (lf 53331750412361) (lf 53331750412361)) (lf 1007723)) (node (node (lf 927820697673220230) (lf 9297915697060171284496) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 105015777091751) (lf 7379508371979579588652) (lf 105015777091751) (lf 105015777091751)) (node (lf 729173) (lf 129754184122416) (lf 729173) (lf 729173)) (lf 3408159)) (node (node (lf 12282224791) (lf 6641602569237720039448) (lf 12282224791) (lf 12282224791)) (node (lf 516151) (lf 7822338320538517733428) (lf 516151) (lf 516151)) (node (lf 1990885) (lf 1062977067757174888) (lf 1990885) (lf 1990885)) (lf 3490145)) (node (node (lf 8412526037914533249156) (lf 810742494416699420) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 99135754527527676485877768) (lf 8265096220299510841420) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 8389500973) (lf 94568939094044)))) (node (node (node (node (lf 1597575) (lf 864780749256523806) (lf 1597575) (lf 1597575)) (node (lf 57727649128457) (lf 927843783054671900) (lf 57727649128457) (lf 57727649128457)) (node (lf 13758980235) (lf 96766150443016) (lf 13758980235) (lf 13758980235)) (lf 7047094321)) (node (node (lf 7379454317793767399558) (lf 1008916280780783688) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 4362477585) (lf 8265096195010743402526) (lf 4362477585) (lf 4362477585)) (node (lf 114912858284177) (lf 114359142055956) (lf 114912858284177) (lf 114912858284177)) (lf 2072813)) (node (node (lf 114908697043081) (lf 6863008529720864587792) (lf 114908697043081) (lf 114908697043081)) (node (lf 864792845495992488) (lf 7379562415175108132908) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 614427) (lf 15973843052) (lf 614427) (lf 614427)) (lf 3350935)) (node (node (lf 1269787) (lf 7084369463003828371480) (lf 1269787) (lf 1269787)) (node (lf 1581241) (lf 9298059833138968330294) (lf 1581241) (lf 1581241)) (lf 15638241445) (lf 3506553))) (node (node (node (lf 10000343173) (lf 900827139401121836) (lf 10000343173) (lf 10000343173)) (node (lf 6789194545579406164104) (lf 1135020364117164060) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 130306155323589) (lf 1071984263790657544) (lf 130306155323589) (lf 130306155323589)) (lf 8389566517)) (node (node (lf 42334217707533) (lf 684626310076760080) (lf 42334217707533) (lf 42334217707533)) (node (lf 102816619585683) (lf 7600869298665473605672) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327135043605) (lf 1098979474081218580) (lf 64327135043605) (lf 64327135043605)) (lf 3285391)) (node (node (lf 46732801155093) (lf 7600959357463881646096) (lf 46732801155093) (lf 46732801155093)) (node (lf 16980074677) (lf 9298086849239174463532) (lf 16980074677) (lf 16980074677)) (node (lf 6510321693) (lf 1071984265669705764) (lf 6510321693) (lf 6510321693)) (lf 3375437)) (node (node (lf 1288046537603203086) (lf 7822284261949826400280) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 117111478853765) (lf 8265060181606887161914) (lf 117111478853765) (lf 117111478853765)) (lf 15503777959) (lf 3539327))) (node (node (node (lf 11208302727) (lf 954862087988478004) (lf 11208302727) (lf 11208302727)) (node (lf 26941055131685) (lf 6715425577628246376478) (lf 26941055131685) (lf 26941055131685)) (node (lf 131405666967755) (lf 134149814779916) (lf 131405666967755) (lf 131405666967755)) (lf 16577781943)) (node (node (lf 2080514063) (lf 900799095143366672) (lf 2080514063) (lf 2080514063)) (node (lf 101716973625493) (lf 7600959370658021179432) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777863) (lf 97867943788586) (lf 1777863) (lf 1777863)) (lf 3408153)) (node (node (lf 954862087250813060) (lf 954846689523630104) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 35738356211743) (lf 8264979113515059462196) (lf 35738356211743) (lf 35738356211743)) (node (lf 1843297) (lf 1098979475960266800) (lf 1843297) (lf 1843297)) (lf 3359063)) (node (node (lf 1368227) (lf 810734797835190300) (lf 1368227) (lf 1368227)) (node (lf 15503843527) (lf 9298086860234290741312) (lf 15503843527) (lf 15503843527)) (lf 16846266603) (lf 878300893584719896))) (node (node (node (lf 92919001325703) (lf 954870335869190202) (lf 92919001325703) (lf 92919001325703)) (node (lf 1360121175547920398) (lf 7084387480700872769566) (lf 1360121175547920398) (lf 1360121175547920398)) (node (lf 53331750412305) (lf 855785093665898508) (lf 53331750412305) (lf 53331750412305)) (lf 16980599019)) (node (node (lf 1187857) (lf 7084324422609508073488) (lf 1187857) (lf 1187857)) (node (lf 7010591510958326464662) (lf 8264952087519248678956) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288921) (lf 12752191550) (lf 6510288921) (lf 6510288921)) (lf 3522847)) (node (node (lf 1261021641035644936) (lf 7379472332187444281368) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 106115691405471) (lf 8265069185507607035956) (lf 106115691405471) (lf 106115691405471)) (node (lf 1990887) (lf 1099008063799459948) (lf 1990887) (lf 1990887)) (lf 3260771)) (node (node (lf 88859811120682653817520134) (lf 900814488306286620) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912455614601) (lf 950356287794053132) (lf 114912455614601) (lf 114912455614601)) (lf 139104127639757) (lf 105564055535644)))) (node (node (node (node (lf 1335443) (lf 927848736225869854) (lf 1335443) (lf 1335443)) (node (lf 101716705222823) (lf 918839882200645660) (lf 101716705222823) (lf 101716705222823)) (node (lf 1679437) (lf 6493992579054663139336) (lf 1679437) (lf 1679437)) (lf 1657384043480219696)) (node (node (lf 10403029131) (lf 954875284275494988) (lf 10403029131) (lf 10403029131)) (node (lf 106114751733905) (lf 6715389554328785485864) (lf 106114751733905) (lf 106114751733905)) (node (lf 123709085556881) (lf 6493992585651732906004) (lf 123709085556881) (lf 123709085556881)) (lf 25636585534)) (node (node (lf 936845489248256136) (lf 9297978747454954586128) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1531963) (lf 8265006130714777223212) (lf 1531963) (lf 1531963)) (node (lf 1810643) (lf 8560036937906308562980) (lf 1810643) (lf 1810643)) (lf 3506497)) (node (node (lf 10671579283) (lf 8264961083723387158552) (lf 10671579283) (lf 10671579283)) (node (lf 565315) (lf 9298086854736732602422) (lf 565315) (lf 565315)) (lf 16443547845) (lf 3391869))) (node (node (node (lf 11074117765) (lf 1008913530458210348) (lf 11074117765) (lf 11074117765)) (node (lf 8560118009301034123400) (lf 7084306415907579953182) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8707854109071898132676) (lf 90169349013516) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 139104664576213)) (node (node (lf 112709673787525) (lf 7084234350616960499728) (lf 112709673787525) (lf 112709673787525)) (node (lf 8929043885775664726162) (lf 6863008542915004121128) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974708232082422267924) (lf 96768029491236) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3350935)) (node (node (lf 83418980840616371454885892) (lf 9298077826646756917264) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16980123821) (lf 6863008549512073887796) (lf 16980123821) (lf 16980123821)) (node (lf 8389369933) (lf 1044936279760633894) (lf 8389369933) (lf 8389369933)) (lf 3359055)) (node (node (lf 10551816850382935736334) (lf 7600959361861928157208) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8412670172896167502018) (lf 8265096210403906191418) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 860261) (lf 878288798419763216))) (node (node (node (lf 13356032135) (lf 878304194132918326) (lf 13356032135) (lf 13356032135)) (node (lf 59926403964965) (lf 7527082316872943042590) (lf 59926403964965) (lf 59926403964965)) (node (lf 8191291231262545068174) (lf 8707601870102859120652) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 25233883224)) (node (node (lf 87420906365067) (lf 6346391609265000529936) (lf 87420906365067) (lf 87420906365067)) (node (lf 16443154581) (lf 9298077839840896450600) (lf 16443154581) (lf 16443154581)) (node (lf 1728663) (lf 127554758180906) (lf 1728663) (lf 1728663)) (lf 3522841)) (node (node (lf 3691241495) (lf 6862900447727854010392) (lf 3691241495) (lf 3691241495)) (node (lf 4362592287) (lf 7600923348458071916596) (lf 4362592287) (lf 4362592287)) (node (lf 193520556802128) (lf 9003074054247129382960) (lf 193520556802128) (lf 193520556802128)) (lf 3359067)) (node (node (lf 29140078370853) (lf 900806791724777500) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259987013) (lf 7822338331533634011208) (lf 57729259987013) (lf 57729259987013)) (lf 16040943819) (lf 918841536568459288))) (node (node (node (lf 92918464454789) (lf 918839888039215168) (lf 92918464454789) (lf 92918464454789)) (node (lf 401453) (lf 7379562407478526738462) (lf 401453) (lf 401453)) (node (lf 44535388905489) (lf 1071971069919363084) (lf 44535388905489) (lf 44535388905489)) (lf 1135045111048913082)) (node (node (lf 26939175837705) (lf 7822194185559232315408) (lf 26939175837705) (lf 26939175837705)) (node (lf 9076653869361651826838) (lf 7379517379178834346028) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272277) (lf 15839199340) (lf 15101272277) (lf 15101272277)) (lf 3457327)) (node (node (lf 1261056275853262856) (lf 8264916047727113371672) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1581121) (lf 9298167918430513791028) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 8560226106682844512324) (lf 1925315) (lf 1925315)) (lf 3244397)) (node (node (lf 8486322021408760414342) (lf 1008900880973791260) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128106595131529) (lf 116010825973780) (lf 128106595131529) (lf 128106595131529)) (lf 1135037413930598572) (lf 112163272884252))))) (node (node (node (node (node (lf 1138821) (lf 138549404860444) (lf 1138821) (lf 1138821)) (node (lf 57727112241189) (lf 954862082686615580) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262142083443769480) (lf 116010826121254) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 131407344877774)) (node (node (lf 92919001391241) (lf 954870336271843392) (lf 92919001391241) (lf 92919001391241)) (node (lf 532529) (lf 9298023791147809767454) (lf 532529) (lf 532529)) (node (lf 53331750363153) (lf 96766553096206) (lf 53331750363153) (lf 53331750363153)) (lf 1711436586065690716)) (node (node (lf 79724190736521) (lf 7084360451406527102992) (lf 79724190736521) (lf 79724190736521)) (node (lf 106115288719529) (lf 7084387488397454164012) (lf 106115288719529) (lf 106115288719529)) (node (lf 14564270233) (lf 129755526299716) (lf 14564270233) (lf 14564270233)) (lf 3359031)) (node (node (lf 119307280490633) (lf 7379508360984463310872) (lf 119307280490633) (lf 119307280490633)) (node (lf 175926223028272) (lf 8264979114614571089974) (lf 175926223028272) (lf 175926223028272)) (lf 7315726437) (lf 3482023))) (node (node (node (lf 1409359877) (lf 878296496611885096) (lf 1409359877) (lf 1409359877)) (node (lf 128104984289445) (lf 918844280247222300) (lf 128104984289445) (lf 128104984289445)) (node (lf 100344237589254090412032012) (lf 8560036922513145774088) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16577880243)) (node (node (lf 11476885643) (lf 1008919579315667022) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 7600833269868454576168) (lf 1466419) (lf 1466419)) (node (lf 696403) (lf 8707628896098669903892) (lf 696403) (lf 696403)) (lf 2064608)) (node (node (lf 12013707411) (lf 7379562399781945344016) (lf 12013707411) (lf 12013707411)) (node (lf 12550824107) (lf 8265042159511796252716) (lf 12550824107) (lf 12550824107)) (node (lf 2056395) (lf 828759099465662500) (lf 2056395) (lf 2056395)) (lf 3342661)) (node (node (lf 1279038238836817932) (lf 7600896311467144855576) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 46734412161093) (lf 7527136375461634375738) (lf 46734412161093) (lf 46734412161093)) (lf 7047274535) (lf 3539325))) (node (node (node (lf 7231862348606289805445) (lf 837768490630152227) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7181131819) (lf 6862963501421172195358) (lf 7181131819) (lf 7181131819)) (node (lf 8707854109071898083468) (lf 12349177868) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 134705544077493)) (node (node (lf 7527046280383705464964) (lf 9297843639466133225488) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1387172460461588500) (lf 7379535391378320605224) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 9003002017000365523092) (lf 129753378816036) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3375377)) (node (node (lf 117108257235077) (lf 9298167898639304491024) (lf 117108257235077) (lf 117108257235077)) (node (lf 138551351476396) (lf 8264961099116549947444) (lf 138551351476396) (lf 138551351476396)) (node (lf 16980386013) (lf 8707655929791062081578) (lf 16980386013) (lf 16980386013)) (lf 3539279)) (node (node (lf 999903581552427150) (lf 9298077831044803428376) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1630279) (lf 7822320312737077985344) (lf 1630279) (lf 1630279)) (lf 128108474212521) (lf 954852740864573456))) (node (node (node (lf 22541666230281) (lf 1135014320695902262) (lf 22541666230281) (lf 22541666230281)) (node (lf 59926403915789) (lf 6863008537417445982238) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750412365) (lf 828759097855049740) (lf 53331750412365) (lf 53331750412365)) (lf 1024123)) (node (node (lf 113810124955787) (lf 9297870661063897497616) (lf 113810124955787) (lf 113810124955787)) (node (lf 1396149973036711958) (lf 6715425585324827770924) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 1777753) (lf 107763951239216) (lf 1777753) (lf 1777753)) (lf 3490077)) (node (node (lf 10671546515) (lf 6346436649659320827928) (lf 10671546515) (lf 10671546515)) (node (lf 516155) (lf 8265042163909842763828) (lf 516155) (lf 516155)) (node (lf 106994141370981130044981282) (lf 1044949475108126800) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408225)) (node (node (lf 6641602578041397330052) (lf 864783491727163420) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729259970569) (lf 9298167929425630068808) (lf 57729259970569) (lf 57729259970569)) (lf 7315742765) (lf 1134990677303123992)))) (node (node (node (node (lf 1138823) (lf 810734798842003486) (lf 1138823) (lf 1138823)) (node (lf 26940786647049) (lf 954863182198259740) (lf 26940786647049) (lf 26940786647049)) (node (lf 5167996939) (lf 90169080578056) (lf 5167996939) (lf 5167996939)) (lf 7315726417)) (node (node (lf 7379382255801213173892) (lf 918844288233209928) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3288702993) (lf 9298077834343338311710) (lf 3288702993) (lf 3288702993)) (node (lf 123709085573325) (lf 96766955749396) (lf 123709085573325) (lf 123709085573325)) (lf 2072827)) (node (node (lf 114908697059465) (lf 7822230214356251344912) (lf 114908697059465) (lf 114908697059465)) (node (lf 106115288703129) (lf 7822257251347178405932) (lf 106115288703129) (lf 106115288703129)) (node (lf 680011) (lf 134154378182736) (lf 680011) (lf 680011)) (lf 3522871)) (node (node (lf 7969822186296669536392) (lf 8264952076524132401176) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953575609) (lf 7600923349557583544374) (lf 12953575609) (lf 12953575609)) (lf 15906709733) (lf 3424633))) (node (node (node (lf 4630683653) (lf 864785697394393132) (lf 4630683653) (lf 4630683653)) (node (lf 101716705222793) (lf 954875276826345500) (lf 101716705222793) (lf 101716705222793)) (node (lf 114912724082885) (lf 936849886690279432) (lf 114912724082885) (lf 114912724082885)) (lf 7852679253)) (node (node (lf 42333143932939) (lf 1135023665269669972) (lf 42333143932939) (lf 42333143932939)) (node (lf 92487031319405306755432466) (lf 6862999535715749363752) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1990867) (lf 936849887495585812) (lf 1990867) (lf 1990867)) (lf 16913268928)) (node (node (lf 46731190509587) (lf 8265006115321614434320) (lf 46731190509587) (lf 46731190509587)) (node (lf 12953542837) (lf 8265060173910305767468) (lf 12953542837) (lf 12953542837)) (node (lf 6510321749) (lf 1044936279626416164) (lf 6510321749) (lf 6510321749)) (lf 3424585)) (node (node (lf 10478164980977407000588) (lf 7379562404179991855128) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125907840344261) (lf 8265042167208377647162) (lf 125907840344261) (lf 125907840344261)) (lf 15638257831) (lf 3441023))) (node (node (node (lf 4765048839) (lf 878307492533633076) (lf 4765048839) (lf 4765048839)) (node (lf 8633913990596238000266) (lf 7822194193255813709854) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1504246261309063182) (lf 127552744914956) (lf 1504246261309063182) (lf 1504246261309063182)) (lf 1103514964915290292)) (node (node (lf 1171471) (lf 819734300642738192) (lf 1171471) (lf 1171471)) (node (lf 12416622757) (lf 7600923341861002149928) (lf 12416622757) (lf 12416622757)) (node (lf 679959) (lf 12349390886) (lf 679959) (lf 679959)) (lf 3522833)) (node (node (lf 954846693886673028) (lf 864774695634042904) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35738356244511) (lf 7527109350565335220276) (lf 35738356244511) (lf 35738356244511)) (node (lf 1843423) (lf 1044936280431722544) (lf 1843423) (lf 1843423)) (lf 3473749)) (node (node (lf 352291) (lf 9298113859841822457880) (lf 352291) (lf 352291)) (node (lf 13893181639) (lf 8265060184905422045248) (lf 13893181639) (lf 13893181639)) (lf 128108541313192) (lf 107212584484888))) (node (node (node (lf 79791760605869319544422404) (lf 918841538850160698) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 4228210727) (lf 7822239229252087496734) (lf 4228210727) (lf 4228210727)) (node (lf 5436465225) (lf 1071953477733056524) (lf 5436465225) (lf 5436465225)) (lf 1007675)) (node (node (lf 927828394321764490) (lf 6641602564839673528336) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 135802505339063) (lf 7527082324569524437036) (lf 135802505339063) (lf 135802505339063)) (node (lf 5973385241) (lf 15973351472) (lf 5973385241) (lf 5973385241)) (lf 3440927)) (node (node (lf 12282159239) (lf 6715389545532692463640) (lf 12282159239) (lf 12282159239)) (node (lf 4228309023) (lf 8265060178308352278580) (lf 4228309023) (lf 4228309023)) (node (lf 1876163) (lf 130857454469224) (lf 1876163) (lf 1876163)) (lf 3514795)) (node (node (lf 8412526040113556504708) (lf 819749693805658140) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99135754527527676485861384) (lf 9298113888429124780108) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 7315497005) (lf 107213926793244)))) (node (node (node (node (lf 1204363) (lf 878307491057238046) (lf 1204363) (lf 1204363)) (node (lf 97318121824421) (lf 954865381221548060) (lf 97318121824421) (lf 97318121824421)) (node (lf 15772278987) (lf 12349145096) (lf 15772278987) (lf 15772278987)) (lf 202317388120144)) (node (node (lf 7379454317793767399556) (lf 1135017070347386952) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 106114751766697) (lf 9298113863140357341214) (lf 106114751766697) (lf 106114751766697)) (node (lf 123709085573265) (lf 129752305074196) (lf 123709085573265) (lf 123709085573265)) (lf 2072797)) (node (node (lf 114910844559501) (lf 7084369458605781860368) (lf 114910844559501) (lf 114910844559501)) (node (lf 864792845495992472) (lf 7527136367765052981292) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1007643) (lf 16376512628) (lf 1007643) (lf 1007643)) (lf 3375425)) (node (node (lf 2080612379) (lf 7379517368183718068248) (lf 2080612379) (lf 2080612379)) (node (lf 1581233) (lf 7822338321638029361206) (lf 1581233) (lf 1581233)) (lf 16443613413) (lf 3539321))) (node (node (node (lf 11074084997) (lf 918828892922937388) (lf 11074084997) (lf 11074084997)) (node (lf 8560118009301034123428) (lf 1008922871206674460) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912724033677) (lf 78074720927756) (lf 114912724033677) (lf 114912724033677)) (lf 7852564565)) (node (node (lf 42334217805837) (lf 6346364587667236257808) (lf 42334217805837) (lf 42334217805837)) (node (lf 133603213631667) (lf 7822230227550390878248) (lf 133603213631667) (lf 133603213631667)) (node (lf 102762974726248130400632900) (lf 9003074038853966594068) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3293443)) (node (node (lf 46731190509573) (lf 9298059812248247402512) (lf 46731190509573) (lf 46731190509573)) (node (lf 16980074669) (lf 8265096202707324796972) (lf 16980074669) (lf 16980074669)) (node (lf 6241820749) (lf 828759099599880230) (lf 6241820749) (lf 6241820749)) (lf 3391821)) (node (node (lf 1288063580369010710) (lf 8265006119719660945432) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 125908377247941) (lf 9298077849736501100602) (lf 125908377247941) (lf 125908377247941)) (lf 1908841) (lf 107214463729699))) (node (node (node (lf 13355786375) (lf 954870335466537012) (lf 13355786375) (lf 13355786375)) (node (lf 26941055131661) (lf 6862999530218191224862) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912858300559) (lf 6272631652368769122316) (lf 114912858300559) (lf 114912858300559)) (lf 135805928259766)) (node (node (lf 43432789811215) (lf 927820693310242832) (lf 43432789811215) (lf 43432789811215)) (node (lf 134702591025301) (lf 7822320299542938452008) (lf 134702591025301) (lf 134702591025301)) (node (lf 2023641) (lf 12349423658) (lf 2023641) (lf 2023641)) (lf 3424537)) (node (node (lf 1237015) (lf 1134990677302804504) (lf 1237015) (lf 1237015)) (node (lf 4362592311) (lf 9297996781644673400884) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401323098192) (lf 8560145030894435418160) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3424599)) (node (node (lf 1400995) (lf 819741997224149020) (lf 1400995) (lf 1400995)) (node (lf 13893165191) (lf 8265096213702441074752) (lf 13893165191) (lf 13893165191)) (lf 15906726091) (lf 878304192119652376))) (node (node (node (lf 110511187370119) (lf 1008913531397734458) (lf 110511187370119) (lf 110511187370119)) (node (lf 1360121175547887630) (lf 7527109338470707314718) (lf 1360121175547887630) (lf 1360121175547887630)) (node (lf 5436465169) (lf 1062950676525318156) (lf 5436465169) (lf 5436465169)) (lf 16980598971)) (node (node (lf 9346855575561) (lf 7379472327789397770256) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653869361651925158) (lf 9297969755648862617644) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 729161) (lf 13154844740) (lf 729161) (lf 729161)) (lf 3326245)) (node (node (lf 10330573011789929414664) (lf 7527046284777389129752) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115691372703) (lf 9298086853637220974644) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892547) (lf 7674728344649111994430) (lf 1892547) (lf 1892547)) (lf 3309923)) (node (node (lf 819747502366670982) (lf 918828887084204060) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 128106595147913) (lf 1062965519932293132) (lf 128106595147913) (lf 128106595147913)) (lf 139104127590605) (lf 105557613084700)))) (node (node (node (node (lf 1597587) (lf 954870333990141982) (lf 1597587) (lf 1597587)) (node (lf 97318121824393) (lf 927847081589604380) (lf 97318121824393) (lf 97318121824393)) (node (lf 59928551710789) (lf 8560027915313891016712) (lf 59928551710789) (lf 59928551710789)) (lf 7852679219)) (node (node (lf 11476770955) (lf 1008918479804039244) (lf 11476770955) (lf 11476770955)) (node (lf 864788446778294416) (lf 6862963506918730334248) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 123709085524113) (lf 8707601874500905631764) (lf 123709085524113) (lf 123709085524113)) (lf 25636585534)) (node (node (lf 936845489248239752) (lf 7084387473004291375120) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11585104751532957909018) (lf 9298023798844391161900) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1810635) (lf 1071947981785448484) (lf 1810635) (lf 1810635)) (lf 3522881)) (node (node (lf 10671579275) (lf 9297978751853001097240) (lf 10671579275) (lf 10671579275)) (node (lf 1614019) (lf 8265096208204882935862) (lf 1614019) (lf 1614019)) (lf 16443547813) (lf 3416479))) (node (node (node (lf 13221601413) (lf 1135001672419213347) (lf 13221601413) (lf 13221601413)) (node (lf 8560118009301034107016) (lf 7822176178857304195102) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8117504253868195217548) (lf 91268860657676) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 139104664576181)) (node (node (lf 112711552868493) (lf 7379382255796850196496) (lf 112711552868493) (lf 112711552868493)) (node (lf 8929061900174174208146) (lf 7084369471799921393704) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9003002018649834406084) (lf 12349374500) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3482023)) (node (node (lf 99516071190675) (lf 7822347307946563190800) (lf 99516071190675) (lf 99516071190675)) (node (lf 16980025517) (lf 7084369478396991160372) (lf 16980025517) (lf 16980025517)) (node (lf 6241755165) (lf 130854233096230) (lf 6241755165) (lf 6241755165)) (lf 3408207)) (node (node (lf 105014032031887) (lf 7822320290746845429784) (lf 105014032031887) (lf 105014032031887)) (node (lf 7822338331541218279556) (lf 9298113878533520130106) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 860233) (lf 878304191582781456))) (node (node (node (lf 1122313) (lf 864791194952532022) (lf 1122313) (lf 1122313)) (node (lf 59926403964941) (lf 7600869293167915466782) (lf 59926403964941) (lf 59926403964941)) (node (lf 8781650092566125265038) (lf 6494019602851450667020) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 206715971502168)) (node (node (lf 113809185431691) (lf 6641539514444890226704) (lf 113809185431691) (lf 113809185431691)) (node (lf 134702322458773) (lf 9298086847040151207976) (lf 134702322458773) (lf 134702322458773)) (node (lf 2023623) (lf 129753781469226) (lf 2023623) (lf 2023623)) (lf 3375389)) (node (node (lf 10268893331) (lf 7084261376612771282968) (lf 10268893331) (lf 10268893331)) (node (lf 4228341815) (lf 7822284277342989189172) (lf 4228341815) (lf 4228341815)) (node (lf 193520556769360) (lf 936853188446388286) (lf 193520556769360) (lf 193520556769360)) (lf 3391835)) (node (node (lf 88255274378863047984037892) (lf 927828389891653660) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 40136939708425) (lf 9298077857433082495048) (lf 40136939708425) (lf 40136939708425)) (lf 16040943787) (lf 927848735823216664))) (node (node (node (lf 110510650499205) (lf 918841539252813888) (lf 110510650499205) (lf 110510650499205)) (node (lf 4362477609) (lf 7527136360068471586846) (lf 4362477609) (lf 4362477609)) (node (lf 6510223437) (lf 1071986463082381324) (lf 6510223437) (lf 6510223437)) (lf 2072701)) (node (node (lf 82209907429028706310520840) (lf 8264916043329066860560) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 9076653868811560468630) (lf 7527091331768779194412) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564368585) (lf 1949880) (lf 14564368585) (lf 14564368585)) (lf 3162419)) (node (node (lf 1261056275853246472) (lf 9297933715856727310360) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 175926223028272) (lf 7084387493895012302902) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925283) (lf 8707800059272789360708) (lf 1925283) (lf 1925283)) (lf 3375473)) (node (node (lf 1035927981061849222) (lf 1135001672419213340) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8560262142083443769540) (lf 14161362986) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1135037413930401964) (lf 113262784528412))))) (node (node (node (node (node (lf 1204357) (lf 138551552344092) (lf 1204357) (lf 1204357)) (node (lf 26940786663433) (lf 1135006070465789980) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560262142083443753096) (lf 116010826203184) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16040935630)) (node (node (lf 110511187435657) (lf 1008913531800387648) (lf 110511187435657) (lf 110511187435657)) (node (lf 401425) (lf 7822320294045380313118) (lf 401425) (lf 401425)) (node (lf 5436416017) (lf 12349194254) (lf 5436416017) (lf 5436416017)) (lf 14020088513050675347548)) (node (node (lf 97316511015053) (lf 7379508356586416799760) (lf 97316511015053) (lf 97316511015053)) (node (lf 106115288719513) (lf 7379535393577343860780) (lf 106115288719513) (lf 106115288719513)) (node (lf 761931) (lf 127557308317776) (lf 761931) (lf 761931)) (lf 3408183)) (node (node (lf 828746454143238280) (lf 7527082313574408159256) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 21475369008) (lf 9297996782744185028662) (lf 21475369008) (lf 21475369008)) (lf 7047258181) (lf 3506545))) (node (node (node (lf 4630585349) (lf 878307491728326696) (lf 4630585349) (lf 4630585349)) (node (lf 101716168319113) (lf 927851479636181020) (lf 101716168319113) (lf 101716168319113)) (node (lf 100344827885064449117683724) (lf 1071947979906400264) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 9224480056519836713138)) (node (node (lf 13624500363) (lf 1135020368882270286) (lf 13624500363) (lf 13624500363)) (node (lf 32439284441139) (lf 7822194198753371848744) (lf 32439284441139) (lf 32439284441139)) (node (lf 679955) (lf 828759098391920660) (lf 679955) (lf 679955)) (lf 2064576)) (node (node (lf 1220629) (lf 7527136352371890192400) (lf 1220629) (lf 1220629)) (node (lf 12550758555) (lf 9298059827641410191404) (lf 12550758555) (lf 12550758555)) (node (lf 1663131) (lf 8560081973902582349860) (lf 1663131) (lf 1663131)) (lf 3342663)) (node (node (lf 10478164980977407000588) (lf 7822257240352062128152) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 97926681079912863791333380) (lf 7600923351756606799930) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040927463) (lf 3359103))) (node (node (node (lf 1105927) (lf 837768491234181172) (lf 1105927) (lf 1105927)) (node (lf 837764100167843978) (lf 7084324430306089467934) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1695823) (lf 104463000387596) (lf 1695823) (lf 1695823)) (lf 1135041812513980628)) (node (node (lf 918828891648401546) (lf 711647907975233552) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 101716973740181) (lf 7600896320263237877800) (lf 101716973740181) (lf 101716973740181)) (node (lf 729159) (lf 15973253156) (lf 729159) (lf 729159)) (lf 3408145)) (node (node (lf 117110136316053) (lf 711652306021744664) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564735) (lf 9297978767246163886132) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 1062950678538584106) (lf 14832804045) (lf 14832804045)) (lf 3375445)) (node (node (lf 8191210140077751713934) (lf 7822347312344609701912) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 5302198343) (lf 9298059838636526469184) (lf 5302198343) (lf 5302198343)) (lf 128108541542600) (lf 954870333050617872))) (node (node (node (lf 40133852274697) (lf 864793393975787578) (lf 40133852274697) (lf 40133852274697)) (node (lf 11611185293) (lf 7084369466302363254814) (lf 11611185293) (lf 11611185293)) (node (lf 5436465229) (lf 7231916387398939181068) (lf 5436465229) (lf 5436465229)) (lf 8389615675)) (node (node (lf 113810124955783) (lf 6346436645261274316816) (lf 113810124955783) (lf 113810124955783)) (node (lf 1396149973036613654) (lf 6862999537914772619308) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 6510288981) (lf 114361021104176) (lf 6510288981) (lf 6510288981)) (lf 3522845)) (node (node (lf 12282159251) (lf 6641584554839210524696) (lf 12282159251) (lf 12282159251)) (node (lf 4228341791) (lf 9298059832039456702516) (lf 4228341791) (lf 4228341791)) (node (lf 1892581) (lf 1062963873617641552) (lf 1892581) (lf 1892581)) (lf 3440993)) (node (node (lf 8412526040113757855906) (lf 954855485616750620) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 99135754527527676485877828) (lf 7822347340931912024140) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 68726792478797) (lf 1135014318682636312)))) (node (node (node (node (lf 1204359) (lf 878300893987373086) (lf 1204359) (lf 1204359)) (node (lf 57727649128485) (lf 864793387331960860) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893214411) (lf 91268592222216) (lf 13893214411) (lf 13893214411)) (lf 7315726385)) (node (node (lf 7379454313395251101828) (lf 927851487487967304) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 4362477609) (lf 7822347315643144585246) (lf 4362477609) (lf 4362477609)) (node (lf 114912858316945) (lf 12349243412) (lf 114912858316945) (lf 114912858316945)) (lf 16980549869)) (node (node (lf 114910844559503) (lf 8264952072126085890064) (lf 114910844559503) (lf 114910844559503)) (node (lf 101716973658265) (lf 8264979109117012951084) (lf 101716973658265) (lf 101716973658265)) (node (lf 1007699) (lf 129757942218856) (lf 1007699) (lf 1007699)) (lf 3391803)) (node (node (lf 972878684850667656) (lf 9297969744653746339864) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953575601) (lf 7822284278442500816950) (lf 12953575601) (lf 12953575601)) (lf 16443580645) (lf 3449251))) (node (node (node (lf 4630814725) (lf 878307491996762156) (lf 4630814725) (lf 4630814725)) (node (lf 128105521225897) (lf 1135019264605519900) (lf 128105521225897) (lf 128105521225897)) (node (lf 112713566560397) (lf 1044936277747367944) (lf 112713566560397) (lf 112713566560397)) (lf 8389566565)) (node (node (lf 24740957921293) (lf 1135023667417153620) (lf 24740957921293) (lf 24740957921293)) (node (lf 102816619602099) (lf 7379508369780556333096) (lf 102816619602099) (lf 102816619602099)) (node (lf 1728659) (lf 1062950677062189076) (lf 1728659) (lf 1728659)) (lf 3162371)) (node (node (lf 29139004497941) (lf 9298023783451228373008) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953542829) (lf 9298077842039919706156) (lf 12953542829) (lf 12953542829)) (node (lf 6510321741) (lf 1062950678135930916) (lf 6510321741) (lf 6510321741)) (lf 3457353)) (node (node (lf 1279072873654419468) (lf 7527136356769936703512) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 112713432342661) (lf 9298059835337991585850) (lf 112713432342661) (lf 112713432342661)) (lf 16040911015) (lf 3473791))) (node (node (node (lf 9597689991) (lf 918841538447507508) (lf 9597689991) (lf 9597689991)) (node (lf 1053944578863022218) (lf 8264916051025648255006) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1504246261309030414) (lf 129751768203276) (lf 1504246261309030414) (lf 1504246261309030414)) (lf 1135041811574325428)) (node (node (lf 1140973579) (lf 837748699420655632) (lf 1140973579) (lf 1140973579)) (node (lf 12416622741) (lf 9298023796645367906344) (lf 12416622741) (lf 12416622741)) (node (lf 581655) (lf 15973269542) (lf 581655) (lf 581655)) (lf 3293461)) (node (node (lf 954862087250813074) (lf 900803493189877784) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4362592315) (lf 7600896326860307644468) (lf 4362592315) (lf 4362592315)) (node (lf 1827023) (lf 1062950678941237296) (lf 1827023) (lf 1827023)) (lf 3490133)) (node (node (lf 417827) (lf 9298167903037351002136) (lf 417827) (lf 417827)) (node (lf 15503794375) (lf 9298077853035035983936) (lf 15503794375) (lf 15503794375)) (lf 128108407095464) (lf 878288798956634136))) (node (node (node (lf 84122371432583) (lf 927848738104918074) (lf 84122371432583) (lf 84122371432583)) (node (lf 2886000655) (lf 8264961087021922041886) (lf 2886000655) (lf 2886000655)) (node (lf 44535523123217) (lf 9002803818478277361676) (lf 44535523123217) (lf 44535523123217)) (lf 8255266875)) (node (node (lf 927828394321764486) (lf 6715389541134645952528) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 105015642742935) (lf 7600869300864496861228) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288969) (lf 12349489202) (lf 6510288969) (lf 6510288969)) (lf 3473695)) (node (node (lf 1253401) (lf 6862963498122637312024) (lf 1253401) (lf 1253401)) (node (lf 516127) (lf 9298077846437966217268) (lf 516127) (lf 516127)) (node (lf 1876131) (lf 1099005864776204392) (lf 1876131) (lf 1876131)) (lf 3539297)) (node (node (lf 1368103) (lf 837764092583575580) (lf 1368103) (lf 1368103)) (node (lf 114912455614661) (lf 9298113889528636407886) (lf 114912455614661) (lf 114912455614661)) (lf 68726792233005) (lf 107214866432028)))) (node (node (node (node (lf 1335435) (lf 900827138461597726) (lf 1335435) (lf 1335435)) (node (lf 101716168335525) (lf 1135009369000722460) (lf 101716168335525) (lf 101716168335525)) (node (lf 13893197963) (lf 114358336749576) (lf 13893197963) (lf 13893197963)) (lf 202317387923504)) (node (node (lf 1138699) (lf 927853686511222860) (lf 1138699) (lf 1138699)) (node (lf 97318390276241) (lf 9298167906335885885470) (lf 97318390276241) (lf 97318390276241)) (node (lf 123709085556937) (lf 15973122068) (lf 123709085556937) (lf 123709085556937)) (lf 16980549869)) (node (node (lf 114910844559497) (lf 7379517363785671557136) (lf 114910844559497) (lf 114910844559497)) (node (lf 864792845495894168) (lf 7600923344060025405484) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 12765696388744587329562) (lf 6494001601647080685604) (lf 12765696388744587329562) (lf 12765696388744587329562)) (lf 3408193)) (node (node (lf 3959660571) (lf 7600878297068635340824) (lf 3959660571) (lf 3959660571)) (node (lf 12953526449) (lf 9298077847537477845046) (lf 12953526449) (lf 12953526449)) (lf 15906676933) (lf 3187075))) (node (node (node (lf 13221568645) (lf 918841537910636588) (lf 13221568645) (lf 13221568645)) (node (lf 8560081976655523119240) (lf 1135023662652096540) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 130306155323533) (lf 81373255860236) (lf 130306155323533) (lf 130306155323533)) (lf 7852433461)) (node (node (lf 95117487743115) (lf 6641512492847125954576) (lf 95117487743115) (lf 95117487743115)) (node (lf 133602945163411) (lf 8264952085320225423400) (lf 133602945163411) (lf 133602945163411)) (node (lf 102762089264516544363790356) (lf 91270471270436) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3318163)) (node (node (lf 46732801187861) (lf 7600977371862391160848) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953493677) (lf 9298113870836938735660) (lf 12953493677) (lf 12953493677)) (node (lf 8389369941) (lf 8560081975002093977638) (lf 8389369941) (lf 8389369941)) (lf 3457357)) (node (node (lf 1288063580369010702) (lf 9298023787849274884120) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 117111747289221) (lf 7822347331036307374138) (lf 117111747289221) (lf 117111747289221)) (lf 860263) (lf 113262784528419))) (node (node (node (lf 11208351879) (lf 1008913530995081268) (lf 11208351879) (lf 11208351879)) (node (lf 59926672416811) (lf 7084360459103108497438) (lf 59926672416811) (lf 59926672416811)) (node (lf 131405666967695) (lf 6493992581253686394892) (lf 131405666967695) (lf 131405666967695)) (lf 206715971502168)) (node (node (lf 5301739535) (lf 954842291477118992) (lf 5301739535) (lf 5301739535)) (node (lf 12148056213) (lf 9298059825442386935848) (lf 12148056213) (lf 12148056213)) (node (lf 1777815) (lf 107763548586026) (lf 1777815) (lf 1777815)) (lf 3473689)) (node (node (lf 2080579607) (lf 6346391613663047041048) (lf 2080579607) (lf 2080579607)) (node (lf 4362592287) (lf 7379562419573154644020) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401323098192) (lf 1071961176730484784) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3490135)) (node (node (lf 1466531) (lf 837756396002066460) (lf 1466531) (lf 1466531)) (node (lf 8486430125394151096454) (lf 9298167925027583557696) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15906726059) (lf 864780748853870616))) (node (node (node (lf 110512261111943) (lf 1135014320964337722) (lf 110512261111943) (lf 110512261111943)) (node (lf 1450033) (lf 7822257243650597011486) (lf 1450033) (lf 1450033)) (node (lf 53331750395977) (lf 8707745985290935238668) (lf 53331750395977) (lf 53331750395977)) (lf 16846315707)) (node (node (lf 26939175854093) (lf 7527046280379342618640) (lf 26939175854093) (lf 26939175854093)) (node (lf 9076653869361651925142) (lf 6863008545114027376684) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973286937) (lf 13960151120) (lf 5973286937) (lf 5973286937)) (lf 3162407)) (node (node (lf 1261056275853262868) (lf 7600833261072361553944) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 105015911309471) (lf 8265096207105371308084) (lf 105015911309471) (lf 105015911309471)) (node (lf 1892515) (lf 1071971073274806334) (lf 1892515) (lf 1892515)) (lf 3342691)) (node (node (lf 1035927981128999074) (lf 927836086473162780) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 128107132035269) (lf 130851279626252) (lf 128107132035269) (lf 128107132035269)) (lf 139104127393965) (lf 107215269134364)))) (node (node (node (node (lf 7158066364012550996100) (lf 1008913529518686238) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104447402121) (lf 954868679756480540) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928820162629) (lf 1071946880394756104) (lf 59928820162629) (lf 59928820162629)) (lf 16577896691)) (node (node (lf 13624254603) (lf 1135019267223158860) (lf 13624254603) (lf 13624254603)) (node (lf 105564995944616) (lf 7084324435803647606824) (lf 105564995944616) (lf 105564995944616)) (node (lf 941365585509941392) (lf 828753600833699860) (lf 941365585509941392) (lf 941365585509941392)) (lf 3129406)) (node (node (lf 3422724115) (lf 7822257235954015617040) (lf 3422724115) (lf 3422724115)) (node (lf 11585104751532957843482) (lf 7527172396562072010796) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1810587) (lf 6494019616045590200356) (lf 1810587) (lf 1810587)) (lf 3547567)) (node (node (lf 12550660251) (lf 7084387477402337886232) (lf 12550660251) (lf 12550660251)) (node (lf 1630403) (lf 9298113876334496874550) (lf 1630403) (lf 1630403)) (lf 15369543845) (lf 3441021))) (node (node (node (lf 11074183301) (lf 1135001675037114412) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 9297915704756752678942) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 93467883945996) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 134706483601589)) (node (node (lf 112711552835717) (lf 7526956208386795044880) (lf 112711552835717) (lf 112711552835717)) (node (lf 1482805) (lf 8264961092519480180776) (lf 1482805) (lf 1482805)) (node (lf 8117540287063797563540) (lf 104464611000356) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3514795)) (node (node (lf 117108257235091) (lf 9298086833846011674640) (lf 117108257235091) (lf 117108257235091)) (node (lf 105565599989932) (lf 7379517383576880857140) (lf 105565599989932) (lf 105565599989932)) (node (lf 8389369885) (lf 1098979475289178150) (lf 8389369885) (lf 8389369885)) (lf 3440975)) (node (node (lf 999886538786652302) (lf 9298059816646293913624) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8412634141899923931268) (lf 9298167921729048674362) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 860201) (lf 864780748316999696))) (node (node (node (lf 13745036271623) (lf 927848737836482614) (lf 13745036271623) (lf 13745036271623)) (node (lf 26941055082509) (lf 7822230222052832739358) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092016033906830) (lf 828755799320117260) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 25233784920)) (node (node (lf 87420906365063) (lf 6715326490739862650896) (lf 87420906365063) (lf 87420906365063)) (node (lf 9002839869819446395028) (lf 8265096200508301541416) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1630359) (lf 134151828045866) (lf 1630359) (lf 1630359)) (lf 3391773)) (node (node (lf 10671562903) (lf 7379409281792660979736) (lf 10671562903) (lf 10671562903)) (node (lf 34638576148511) (lf 8265006135112823734324) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101305041) (lf 1062953978012991550) (lf 15101305041) (lf 15101305041)) (lf 3490139)) (node (node (lf 99517413531813) (lf 954849988058529820) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259986953) (lf 9298086864632337252424) (lf 57729259986953) (lf 57729259986953)) (lf 16846250155) (lf 954870333587488792))) (node (node (node (lf 92919001325701) (lf 927847081589604387) (lf 92919001325701) (lf 92919001325701)) (node (lf 3288670225) (lf 7600923336363444011038) (lf 3288670225) (lf 3288670225)) (node (lf 53331750395921) (lf 9003074034455920082956) (lf 53331750395921) (lf 53331750395921)) (lf 14020088513050675347548)) (node (node (lf 10035389090457605750796) (lf 9297933711458680799248) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 106115288719541) (lf 7822239236948668891180) (lf 106115288719541) (lf 106115288719541)) (node (lf 14564368537) (lf 129755123646526) (lf 14564368537) (lf 14564368537)) (lf 3277107)) (node (node (lf 84122774184073) (lf 6715425574329711493144) (lf 84122774184073) (lf 84122774184073)) (node (lf 175926223028272) (lf 7379535399074901999670) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990851) (lf 8707908145663846449220) (lf 1990851) (lf 1990851)) (lf 3408241)) (node (node (lf 1384489) (lf 837768490630152220) (lf 1384489) (lf 1384489)) (node (lf 7969930299079227113608) (lf 14161412144) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1135037413527748780) (lf 116559171977244))))))
set_option maxRecDepth 524288 in
private def p26154 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3a9627885330ab21d8c3d487a706d61a6c332866d15560cc454e428395362a7c1aa8e8d153a3b545548ea51d92239c1418ed7870a3aa438a4ea582be0c5c7524ed586aa3b1627885331d561562723c6a3155614fc3328ec5153a0d8434d87a70f521e6434186850c622a9c2ff849b1c8d3b162a886a3155619940cf8ead06e6057c0e18965019a038c552836b0d361e9c3d787a90f0a1e243a08d991d8a18c42a08aa69da70a9c6d14ed1828e1302767c5451b9a2a84766c4f51d9716f432f4ec98aa2067c0df80cd01c62a9434f87a70f5e1ea43c287990e823b1429585410a8a2a9c5558ec78c62380a762c5631b9a118404a8aa09d870dbc34e4e5986ce39622aac4ef09061552760c0e31b653afe25685289d7b19947224deb824e04c46f58aa69d7704bc0d44eb98b26079a6fec1950cca0d9c0d48dfd1cb13ab62a88eac9d6f15441ba8eb5009e071275ac55106ea398c6fc8eb38336007a758c6651d1f3a3c6c74eaf89de12142ab4ead86e63672755c7631d531ea43d3869e9d4f14cc71e4ea18cda3a82734c7150e361ea43b686e90ed639a40da4ea5953e0a7c1428ce09d4712a46f54ea1869e397274fce3d02ae1dbc0da86f38e3e1bca74ec5430936158a74dc3771b393a661b5869a8e131e3c3844e978a6613cc71e8e9582ee3a4e3b38e918f1e1b52747cda51c893a363368e389cff39fc5514e8b8a161562744c3c7081636d271cc3551c723922702ce050f4d3a1e38a837e9ccb39943744e858072052c741c015019139fe73f8aa69d03038c22d4e7f8952151c2604e7d8952130273dc3ab097939e620484429cef0a7c6704e75819a06ac05581189ce712a425e4e718eda1daa15cc125057139be0cb81a89cdb383c3694e01832a055c70081b49b5736ac0bb4095878e113a049c09300060252735c0d3037139a626485589ccf04c470bc4a51c2d39963d487629cc715441ba8e6182d6070272fc5591cbb1d8c72dc7a91cb31e9c34d4e578f4639563b686e50351394e0ce80db037d386e27684a51c351c3638f870c9ca338743a44e4f8ec639363d487a6855f0abc17b4e4b81ea069a724c3550d35391e2f48aa29c8b0db434d4e4386de06d2720c37702d6367271fc359070138b60d48e2d0dc938f627985589c771a6c71cc7a70f521c541c04e378cce056c153835f063a1c3c3ce86eb036938d614283829c670f342024e318f3a1e6a717c79f0e9612e2716c76d0f461a0a715c5e9189d38a61f68e278e921cae3ce872a8e971e3c3a54e25894a139c25c8dc91b25388e3328e031c431a6c70fc79b1c3b1e743d54e1b897205dc70cc7490f3a1b4a70bc4b90e961e3c37081a89b771a0c2ac8dbb0f3538560b1818a9c271db43784e119b7a06a2707c79d0dbd383602e81009c17196c704c76b0eda1e4a703c6e91c0b1ea438a4e038cca1a0a700c1a91bff1ba46fec7a90db937ee0af8d9c8bff15342ff4df9833a07020eec02f03b937de2a383ab097d16ce27c817a8b6316cc2d884e29bbf074c2d98dde9beb1e4c6f9c76d0db137c62c685c89bdf041c06040cb814a14a2063c0c7000a032a6f6c59b0c9137ae2a084c08e47028c125442f8a52027c21780c888731d843914431886210e42944de9885e14a26f3c3d1003d37962b9856b0b91378e1cd84b30751378627e84e29bbf016c0fd4ddd8f521e22357c6af00011de62ef85288eef074401f82d703d91bf627e84c08db71e5c37e46c18d821b6a37fc5650ef21e5c3b843c3873a0f0a37cc05b09c5099e0e8803b04ce079237bc05703f11aee3cb86f68d631ac437c45d58aca1aec3bb45d38ba6175429446b38d661bfa367c39d0086167c1df413982721ade35b86ce888b151c21d443f888a147421f4ddb8c460af26ecc1d10086167c0f44dd78bc2029c1264dd58bba092a2ffc54109f6158a2fec5fd0ad217fa49bc6c512671ea437440ef8a4e10f2076c0ed001a03ba498c933090e11e44984933926e24c42338932926f120423a8bd8926324dc23689309ba708ec11985930b8d1afe32f83850f1a1e3c38c46bd8f221e4c35e86bf0e5e1b641f584cf02f137463c88dcf8f0a1cba6e6c54d0a0212742b1495f8b7a257a2e7c5bd14b117362e785670b9930762a684a909f6138a33cc20904023072309c54d091a103c22d445d8a9e1172308c6790c2618446b546799a9a18346a745db8cf219dc2c14407833a007a200c40709a610022ecc5db0bb214a20c6c5050319372e282818e9b931d946e3c79d0e91371629c84b71b87069c6e0c74b0f1e1b826dfc533034e155c6dec6df1b771e743b24ce588161092660ccc1044233926dccc3b044231026dbc1d103a608e26dac7b108921d0e35f87429b67153c1e6840f0916116a6d8c54d092211761e6845c9b5f0f342a6849108b536b62a08545152918262ee824e8c0f18242b886069b571ba43d486d09b53066433681b71b4f1a6c6d2c6f10eda1ec26d1c197063906462f08528830f064426b81869b430c9c052824c9b3f05940cd81c68beb163c2e345f38be617d42c14d97832a365a6cec19f0381366e15382e49b3313e432d4d9786a6363a6cac189031602141894d9389ce14b42ac4d918382066c0a54d8f82b606d26c6c4891b1713cc2ae4d898a5e11fc6c3c4f30aa9027e04d809f0a5136162be8569007e07b26c1c0390185) (q (ReplayFast.packedGroup 6 0x5ea789c5511bf53c460f882e69e1f0d1c1418ea90e2a09f41c24f058f5e1bee3c286fa9dcf0d1c34f4ebb8cce396275ac13103511e6e2548ed085eb0bd43cd4e9b8a7e04bc75d8e6d02ed39661b38e608b6713e42d94e2d9dda196a555c7a90f4e2aaa6fac6651be9382e25281311d3505060a48141003d071e2a8816b033e071a6fac6331b752aae1b2869a955316f41f54aa7832e3aea26ec4df09ba0bda550c0b1034d2a763d3873b1537035454cc6990a22113251cc4cf02ed278e207852892cb18ec2c148e789e2364c31b8e0a904b14c43328e5e90471ba43d381b50de3145434d45b382ee37d432d4283955215342d98283104620944f18a9b153a065c54c86f11e0a2aac1a1853f0cce38b4773896515462a9c2ff85411542239c1ca8eb514720d9c72c8da919c61ea407b86dd03553ad6254816b038a3c3c31484c102920b2c75a805705e53c3e27c853f1e1b1a0c76fc79b0f3a3b7a773cf0515562aa44f18a9b153a065c716853f153216cc1418823104a058c773818b1472049c6fe4e2d89f6140c5538aa312c92a9609b85390c6e385a378ca9b153a065c55485b305060d1c1ba8a390cda39646d4869b0f52034c06c87b10dba239c552876d092a1bc42ff81b5154e05540ab853912ca140c778818a9533278c54d8a9d032e2aa42d98283060e0bfc4b28a9909f21a8c555853f1d7618cc7164a9b8b660a0c7208a39032a3c14555853f065a2a643198a9b0cca1a0c3d1876d0dca06a475d8127026e25947808aa69c5b196c36f82f58f3a1e2a179c2f309c20bd254dcaa90b663c3455384fb0506390451c8e2d12ca055c7828aab0a7e065417f8a9b15321e3c3708eba9e1b38b44b28f0515563c2e29f8f0982623bba716cf05155614fc1418e41147206542d98aa902c6140c183818b024e19947778aa7028e2a643198e2c9e0f1b943b687a29ddf199425284eb0c623bba782c5b30d462aa2781c6670c661a0a730cda703692aa64f18aa91cc23bf454e4f0182c63bfe27f818a9cb319b472c4efd89e214cc2ac8efb8ec63be63d487a71dcb19b434c4ec5894a3a6e31884b89ccf12a432184c09cc30a0c7208a3906de3b145544e418aa23902551c53f09f218c47334a9f869e38ea2d9ca9f1dfe259477289e3154628e40ca81571cc22a9c27d85b311ce0d6c1498e07836a381c1c24e6182ae065427c813102ee1b443d486e91df116ce2a685b3153e158c1ad8f0095473b942a6828302d63a6c54e8aa311ce3bf454f4aa39dca1534141816b1d362a7454f8eff12ca278c77d84fb154e14e40988e6f1cc21b7a550caab1b9a126c55085cd154617f42de85e91a1d3bfe77f8a391dca15342d985030ac62a7c1ad8f0111ce0a8c14988e71472034c6428ced08ae03b2780c4611b9a126c24a8aa115462a941e3840b1b6a1a7a77fcee50a9a140c1418163153e3a6c54e8efb1dfa239a730c79d0e2e398277ec34f0cda0a4c702c69b070738141c14efb9dca16cc2a685631b9a125455085cd0b7a181c6884ee593c62a7c5548e990ec61dac3d4876d0dd21c6c77289651cc228e40ca81571df30d5c0da4e61850615440b58e609dcb278c54f8aa91dca28e477c8e989de3049c0d44ee593c62a7c74c876b0eda1c6c2a8828302c6398674d8a9d06960e022d9c52b0506278c2d98ee50a82151451c8aa71556065427586311c2e399c093813712ca2a640b185030606062a2d9c9e3153e14ac1418aa91d321d943b587670f3a1db43c786df0e361b5473088e71df6259477885b3070e0e0407d8347035614640ca8a389ceb02c40d54e6193c62aa454f8e990ece1e3c36a876b0eda1c6c3b2879d0dbe1d8c3d486e90a560a0c77d89651de216cc02e8387070209dc1a385191472065473a81b28a33147c28c8e609de305540ab8ef114713bee4f18a9f15523a6414181631de228e477cc76b0eda1c6c1ab83809def384474c4ef58f3a1b7c0d44ef3810e372a778c51905063a6c7508a9c9ddf12e43a4879d0f561a62776cdc70f153bae03c806f003d3ba631b865a9dcf15440b58e9b0a060c1c351818f03160d0c0a18eb69dcb0a0c0b585510a3e14ac2a0854503822a9c55583470c62388a6ddc4f10a6236ea383c7071dc71e743874ee18f521c1276fc78b0cb53b7672687889db71ea43a984d09db31454722471d8e3e1c7270dc7af0e831e143a04deb826218c470d4d9780ce05ea54dc4f90f1a1b5432d81770c5218c46f584a9154d0a0e54d82831b2e28e276ac13102ed365e4f181951b2e2a7c76a8aa90d462aac758c36d1d613b564f18ecf832a13c429985590ec61ea43748ec986d2363a752c0b1189d391e319865a9b2f365c1a986e90de21ea43b687150f121ec47234e9989e2392629985589c8f3b547248385155219945558ecf0526239a141c9e315360a0c2728e471552140428184fb154225945538159094a14e409881770da61e743a484b7153625940ac81770db21db43c986d10f521d4c26883db0cbd391e54d84e509ae14cc7238ead153a39fe33683611cbd391e54d8ed5153d0a0e14189e286930d241c0428395360a0c7528aa90d46391c55588e70cca39fc3d487a71d3139fe3518aab0a7e1b743cc8ec9153a065c0d581a90d0602c409386290c6239fa764c6d10f12154475683731bf6055426d896509f236640bb86291bd5) (ReplayFast.packedGroup 6 0xaf215dc1d7057507162a881c4837f15440df4d9d8aa236720e0c5510381070e2a881c286ef140479941c786ee071a6ebc1d51bad367e2a88d9e9e9f05740c443cf879e138a7a6c3cd092610123a4c4710e923c7a7a5c4f302f63a4c6c34f49881e11027a3cedd0cb519060ac82e6876312a432083b09e8b153c1e684e29e87062c0c7813f1dd5394e2a88e529e83102405584409c5f18e47174f338a9a3cca79fc2910c3139be29f8e6e9e7b02ac21e4f3b832a3ac279cc7a30e731db439c4e2f894a14fc7174f378e9e1e8a1f4c3c719ca0fa4395c72b0e6938be34181371c5d389e71383e69ddb3bb432e40db81b6037c00f4e0b89f214fc7054f358b82197a799c543092e158a798c1951d913cbe3338dba9d77055c75d4f2d86de3982795c6d902f53ca60be86a69e1b150c246843a9bf715346fd4ed18cca14fc3198f0c9d731e2c32b4e878606051c7804e0582ae06d2613c539026239ba37ec4830c310d560e88eb882fb1bf40be828306aa309a35fc66d069e1afa613ca9f184d37760938e7c984f25bc14785bf184d0d5637e817d05063c741aa85030a0a3a1a1aac6fd153e0d5235fc28f1c090d5678e86fd02fa0a0c587828f0b7e15146ee8dcd05460cfc7688b0d09d61afc1aa8af7060633826eec54d050616fc1478b070b9a13d435f834706b629140af856319d2071408782a28e77377439d46738ce619c42c14f1d9e3a0a0a396c78f0e593b4e74981728dcf1c7c3734e879d0e2c92744c15f010e0622743ce87161d2a7e3368a9e9d0f170427a866d069e396e32f8e5b0f113a06704865e8f4f1ea43d38e798cda0d8434d4e1d993e3b94387ce1d0e1d397e299866d032e0d9c721ce5f1bef13247304c9f8cda0d847694c4b8162312a37ec17d160a0a0c37e897109f2300e2df8aab8cda197c55587888dfb05f4582819705061bf452385bf0cda0d9c34d87a70f521e2473084c90cbd2a7630a84490bc639e2411c4f10cda0d9c72f47538aa20f342498e808e93038c58b472f89fe3b4237ec55102fa2c1414186fd0a8a16fc281856308c21cbc47982911dca1e9c3d4877d0c311cbe2a885030ac611843368dcd06ca125424d8b130d362c5c7448b148dfb3bf458d44b7894a12da25ec78f0f1a197a0bec17d097a0a0c1ad828f0dfa132441187a91d0d1bf6141835b051e327a25ec17d050612f44b885bf09f21bf436cc6d90eda1e4c32f46df878e0faa260c3170d8912f60be86ab0a8a12f427a8b131b9a23cc2758b1905060a8c14886df1b9a23cc28181950e32130458a80c70dba02c424087a9153a31a236fc2830a8a373447985bf0c5219643c487a91c8512f625e833315d112f6141817d0d56140c2df8545032a1a4432f87890f161e443d4879d0f0a1d4c36f87490e5e37dc58c84a9097a0e8c2608b131806133c1f384610bfd130628184a90982049c38c8dcd162a23cc550c53d15413c9e30d8f258f1a1e3c3c04e438bfe2a762308491153a2c5a374c7a90dd2390a601c2831626173460188f305460a446744c038a0615342b18c03092a13441e38b169bef14e46fb4f238d1e10fa70bc1371c2d3c8609b81a89e3f11f42418471162a2c4c6d98b168ec30b0c0d446b580021d8435a4f178a66065474f4ed18c863b426eac1d51ba93c560ab81769e23055c787c12f02ed39ee47780b115f939de14086188dfb055c37e4313830e06240b183129bef129409b86370971307e2828087023a046c04c80c9007a00e41ff84df031109fe70786c682fb09fc0be8a4705060a3c2df8c1f12ae309e27c83590d7d307e13f817d050616fc523828f0a8a140c60f82a311b60a0c2df854d0ac633a42e684971496031c0588c40983f140c2a68dcd0ac6292423084f50c17197c30587908e9f1db43a746cd8e3e1b32382cc33183e081461343178f521cea0bec17d062e1c1264fc5bf0d7d0c5e7208317193d34fe01880c0993f0a0c13e8e7682fb1c142a2854d0506140c6fd8563068e118413e8c9e82e705f426481728e0b1c141414d3d86d63c42382c7051a7a25c427c854d1e361e4c3b686d90dfa05546ce47059a7a25c427c834706ee2be40ac81f105ce1c143d486d10df934f62a2854d0a0637ec2b1834708c234e61408c9f8b7e301e30c869f180b39343be427f84fe293c1418777148d1e0e28a8509035109fe720827e8ed7129427581370c6e14e425c4719895239ea36ac0b108d203fa1c3c4a91bed0df601e80c084ff09fc19982830f060df45728af312d613c429981591c7a1dac3b3876d0f1e1c6c3c986d51e2a0e1a1bec777160225ec27c812f02b205dc36a878f0e3209f41a8837c8f0709fc2a88f0f1bf51dde74c876b0eda1c6c78b427f9c8209fa305c61906431e143c1427f96360ccc5748af904fe3c4c305427f86662ba457c819f064209fc305c971025e056474b427f82be0a0c57c81f115d220b42a883130c1623cc14e827f180e34d447381f7163213fc2d8460b82be0a0c57c81f1105a15440df80e301be07d46028d391a7a1a4434a8d3f0bb20b0c160860b193e34642b387769e3b13c474c876b0eda1e4c78d43b1876212f278dc5bf0cbd1bf60bb817b024e04bc098806915d22c6458984a90a92190c37e4ed589da3b52768c4a90a923b4278cc15f0aa206fc0c7818b01b604f47754f1784fa0e1a78ac65f0426))) (q (q (ReplayFast.packedGroup 6 0x38a425b4fa781aa1c7a7d2cf370cfd3e8e0ac86b90f621a627d0cf770f5d3e7e2248e1b0d313e763d4823c9c33386425c4f9b8156110a7ccc0d303653e5e39b86e29ed306647b44f95809e02327c9c08d1f23003c0a54f8f8e821bba331c6630d313e361d185b508053e2e01b8031087d0df621d809906f93e2629e8e0f0e6a069c289842498d30a1c6344f878b8a0f0a7c2c0390181104620885829f071dac31b8e2c8be717cc7c0c41108750ac632882b10c4d3dfe2248ed98a221a62062c09f0189020e04183b307fd3b264998e4d1db23b227bec637026616ca7bdc7ab1c623d527bcc4f91da13dde3a0844c9eeb199434c4da781a60dbc6d381b88db31b646c84f6d802a052a7b5c03108793c8e2f186169e3f19b434e4ddd8c5237726c8c15902f51e5e01b83bc8cc318c433047498b2a17ea038c0710e923c7c58a87970a8a373423c8b12819302640644797963a1d2403884610bfe2c6478f8b151b2225c42fe847908ce17a45898b170a0202241e68f4d07fe17144f883c30262010464a416d82da1e5a78fc74900e225c474e84d306ee2c4c2368b170c2603340718a4702ae0dbc34f87b11c2606e275bc71907563c8a58dc36f1e2d1d264b88b1b09e601c478f8749019a291c0ab89f11d6714cc2ac81950ec624cc0d94e67834e37fc0d94e27874a12dc2118d8b8e6e1d326c3c52d0c6e3daa554c1ef046d1d0e22782319c361a720b8c535155101c6038823109362c5424e8b13092a2c5c4b884f70b7a1d0c0b8840b02ee13340ac815715f2291c7208b0513e214f40cb865f0cda145c3c94aa9874a389c25b4743878e102c70b86d08e57112430a85618e861e1a0b8c49d1626125458b83c709362c542058171024e15144f88131025e2c647338ae882e3049c58985bd09ee2c5458e853b0bd215842af89f102622c6425f83a307ce1cac211407192e22c6c6c587631c9a01c40ac815715f2291c720807b9dca2c12038c07112e22c6c6c584f31d2901c61188d9112e220b4417817100ba01c403d810d1d662c6c2798eb68d5b0f1c55441719b2225c44f8812f15d21ab40b881591eda3052356cb1b12e227c46c386ac9edf059400f4f5b8cca1a6a759c15502ae291c7298eb3037d34360df819f06f1324e3c186828dd317a430b42d58b360efa118cd9105aa08c2327c40f08b10b567b7805d1b223d6c4b885ff163213b467b8c9313e214e416a86e90a8a291c6e68b130b7a341c7ac865f045e1cfc3c5811b1b8e033407184b7162e0f7422742d596322c743188d0d05aa192e327856b0c953dce31885371ee338b425c4f6f9eb617fc58c8971026227c27b4c66d06be39827adcf5b1b2208c667b8c17046202247b48d069eb725c47b78b1900ba2c6c3568f5b13e13dbe58d897113e204c4296897109e6364467b85570eca1d9c6e38e91097205dc31b815915d23db61808af89ed7155c6e484b89cff049c0978e7d0c862ba26c3cd870ece3a4427c8ed502ee39fc58c4f698b7a2c4a7b3c6b50eb1399e27d8e669ecb38147b0ce130f621a7a374cf65163225c40ab819509f21ba4574812f1ec205da374c4fb12e2055c2a286431cfa049c37481769ecb25c47b1c1571daa3d860ca86e98dd21b427afc3df1db53d762c883be9eb7361c3b38e910eae1d8c18b84f91cfe05dc267865b0cbe18a42da85bd162613f438c8f4d162a389458b4e7f8a9213e4093812f1cfe2ba4589864309fa39f27acc7571eaf13e432f4f558a7e199c3414e199c3205d2796c6651e593d4e2de83ec9ea318c46cc4eb79d6e05ea7a1c0430b3e07b275bce911d6d3aee704855c8cc316f43304eb78ece157273fc7571d95389620584489b0f14cc6c34e17862e11226fec041077d37161b5869e9b53199476143bb8b220eea6c8cf2913e11ea60198037097d1e76314812709851e5e0b3801e8f1f13fc7a1478d8a72385a3c2c16b1d6d1dd629f8dfc8d7b13dc35e4773894a37123b8c5511b211db60cc8eba8ebf14b4712475d89e239fa38fc3671b5107762c581dc8cf314fc70142ab840e19e20e7c1cf05550ab60e782ac874f0e6c1d343a987360ea225dc4a5097512e625284b8896b129425a47118e3e1c4228bc76d0a2d1ae63b686b88dcb1db437247318eda1cc239bc7850e6d1b2e3c286ca8e4f1e3c39347578f1e1e323aac79d0ea91cd63ce87348e071e7438147138f521d5a1e5c71307951c9638987248eb71e5c3ad46af8f2e1aba2b2c7730ac91d6e3b885648eb31dd42b245178ebe145a3abc75b0a2d1d563ae851689a31d6426847278eaa134235cc75709a10f2e39383ca80031ae40004e598cda066472c41f38b4a072e0e581f28e3313f42a387189e67057c0e043b18a920ec274ec54d1d393a262828e889bf315446fc42b983ae0ae2391c1d50e451bde0e986f69bb7075c6ed460983aa18220f6c1d103d907ae0e881ea87770e741dd43c1873a0f02313c4ad0c4d36860ea8da083cf07440f341e983a207a20f2c1d103c907ee0e981fa83fb074c0fe424783aa091a2b1c54d0ac507e60e981f883ef074c0fb41f583a607d2262c4a9098912fe25484be898712a42614419874210621dec39d0779360e04d8d82877f0e741df445b8a9e116a1ebc39f07ad093e0ea824e84930754124424d83aa0932125c1d5049511662a7845888bf153c22f42bd83ae) (ReplayFast.packedGroup 6 0x3b7473c46b58c622d1a09dc159054e0d8464f870705c902b609d80ad0d693f960cb853f03553f8e244855a9b7f13c46df4fdf81160c240b18dca962f2c5c1fe4e218cca0d9c7108f5492e3056c4b84dc99b921daa0a9c06502e5053e0a98007029d3ed60988e969f1b18c432d4f878b5a07f27c1c157032a3cb27b2c36f1ec93da6002808c9c97034c38f4e1982ae065427681310a72386425c87470ea224cc3738e4b03653ca67988e130f620db434f4e6b825e3a5a000c7250001399e143861880ef01dc00f482586ca20922eac5d500be00026e8c6651c5d369e6de8ea6963b1d5c6cc4b199d921d8a58bc03707852c561d0852887b70f6c32e4b138a5a155a57cc157148f19946d349f1850e034c08046d980ce16f436c497186d239aa125c5e1014e092a157c4d709aa0dc415748f386c606da417c03b03d917162e185c50b050f2e1e5800088731d6421c83a6905b03544b8844c8deb03540d946638bd227d2209c7250de90fa600f80f5833a03940df407188262c5407a89f10d5617fc23083e916260fb458b849511e602c4063807118890fb62de84f508160f1c6e8844880e3198c0388b1907d301c435580f50cc627c40be8413162a17fc2308491162e102c1f48309105a2be42638db507d90fa603880f507d227c4331817d0116104c58a853d024e1aac2a085031cce3ed2416c413162a01c407a89f10d5615046e688f3016217fc2488b170a06198c0be853d08c20c2457c83ed0f561eb439a875719ca3e6432d466380e203d41f481470689104e03880f507d227c40a2813f0d5617fc23085410952140c2a6882d105e0ddc74e848d162623cc58b83c70d4e05f427a85bd163a389c523815f031e017403983eb003e1ca4209819d1c9a198c2944e2789ea0f1c06a844f1ba312f439f4b1d8d561a9c038837716332c4c2de84f513e205f4184865f15f22c643c44ae9819a166e1a381c487d301c4355850301ea150425f8e7d0c52166c1f489f115d205f458e8b13077e13d42de87a91f96061c0c486ed061205540af8af9148e0db40dac19503692c7603886ab0a0603d42a08ae907d227c40be8b150a7a12fc1d185ff08c2373424883f911e62c5c0c380b119ca0c243998af9163339341f64ae9868a0fa407a86ab0a8201c428184bf1cfa166c4f88f29061e061c3d4808b077d0fa635580f50a8201c42818e7d0c5212fc1d185ff08c20ddc2468b13162e0f1c27a85bd07ce374432b417187ae138a07acb190d563f8c58a8b1d0a8a13ac4f88e2715d2049c7948b1909d601c435585030ac6118429a83e9061e291c7338b13074a16f40b88e29078e017458b818f092a058c4798af906da03d2733c19500e21aac281856301163734248818f11e62c5c0aa80b101aa399a713cb191fc627c42758fe515d33e0c574447b82b63da21f4cf2900e2057c58c85350d56140c1878fdf031e394c0ce805d011623cc0df8b13016211ec07284e9074a0fa458b4b1d963a3f8c58a8b191fd2049c7138ae909d618e429a84b90e961e7c2f486889c4f2c647f18b1d1fd227c479481270d5601c40a1830f1c4e2c5c7c38b13077a2c5458e83a50bd217f46824f878a06124404583cd07fe3e1c2024e27962a102c7c684eb1c4d3e362338b149c4f14d47c68b130bd2389a7c6c53500e21aac281808b1b96137c2f4863109721d346e387370f16108c7c686569fd33fa41a24feb8e721ec27f4cfe31fc93f9e77684b49fcb2c5458c807113e23ca41878187010a022c03f88f3018e2c4c1de80b1074a31227f1cb1900e21aac281854306ee158c5898461091a13a458b8fe1878e16f425e873f0f5a3dfa7efc0710d56140c416882f027a050c4f8801f1e5201cc187818e8d731ae43c94fdd8746110a79ec6dd12660c5c3b9cf3d036503d629c8195096e1dcc3a380f5126606da7edc58f0bea3f662b986488e231c443d24fd78c4219227eac161011d3f4e04c80c09fa30f3422c4fcf82c6063a649ce0f1c62324a7e6c51108513f2e3ab86569f9339c42ad4fc7807a0ef27e2c4e103153f0e1e38e249f83038400f4fbf810a061a37fc6ff0be13ef6042818e9f77113c07c8618856b0ad43134fb98b3e0f0a7dbc7410ed13ed65238fab82be063a79ec4cf089539fe77684b8960b0d7c0cc8d8e9473113c22684cf12e3144c0d946d79c9a3dd21f6c0711cf21a7c582834706da3c4c523407b80a608d2038c6ab00e223cc03d848709022c4c1bb8b1480f71aac4b8807111e627c43538fab0a8a3cf427d8e7f14722c4c03385bd00f605d436b8df31b9e1e4c1f686571f330e8c3148e7294731aac27d854512e227c473f85ff1f5601c4479837709222c540638b170d2202c47398c53074628e47c486d29473102c3148e7307463e2439e8a3908913cf63538b191f6a2c4c7d589f112e204c403888f300ce1aac2de8e29162a14e42a286d915f201ec0ba86d10da61b5c4998e0f1b8e373c7cc84b707d62c141d183c7032e2c5c0d3848d081e3cf203dc97100e223cc0338fab0b7a1b6457c84cf02ae0fac52387291c82393403d4fb593e21aac353854500e223cc1bb8501162a031c2b180b11f6712447d8c60718a13e664b8807111e627c47208f989f1302c47c44faf81320ebc0604f99948e055c0ca8f989f5b056476a4fab89f225c27d4c7410f5e1a7a714c3a50a6a)) (q (ReplayFast.packedGroup 6 0x37ae29f8deaa18f0c1c0b19084a18b13ac6e85043a0861a72721c66506b6390a6f0c4a91bc140b6235902c87e33b7c70143d780aa0fc41eb50c3833e154433a854b0a5143060cf81bea0fb057c0c78e531dd53fae336907c90b3405c3b148559fd621543188858a17f15d42b685c89fd718dc31988ae9f4b1eac718867e9e1b119c7f54d418f5638c47014d1d873a0e84786470589f615047394459874215ec1cf8575092a1162108c39d073e15d42b68501093a0ff41ff80890b91080e10187050416084468e4d37893234da699c39d0afe15b427f84bf1ce6051c3244d1b8c623e92615c17f09c5309604590bc88b3180c22c4c198c06117a101cc331a82080c69942ab983230ac1558d1b041a309285ec39d073e141420150bb9552372a85cd0b71a8e09846a150b784a6096c6a750b58cea14a223bd0b508ca11dc44750b5912e11ac4464d37873a0e7c043850507fd349e6328c7504ae317a615cc191856349c1018d36852b077c14a823c882f037420b845a9f4b14dc7d284b88dd3120437450b38a8212fa858c0af0162292a857c00302951a2614690ae8d031a042848688a15f17ac30b50ad81b2034c47c4e9f8a12145474f43dd89f20f7213cc279050542ae0ea824d0af6007a854c52f1045027604e8246a14f164c01d81e88457164c115803503d1429650683611429428e1b3836114e142861b38b7ca13f187408f81cea13b1cb436f4f2b82ae3caa2d7c5af03ed426e02b81f4a13300cc047509780a607e284ac05303e9424e2988822a123012c0e5508f8cfa1a92846c303031d18260518608a11713c42ae4b1389ce2c4a6c7c5af0ded1bae1b2836f14891a1e333835f0a7e06546c786eb1c1e3b8c71881ab063e097434350898a063a72225c3c708d6112a843c47108994216281818a97b311f4238848317b141de028817f20ed0fee1fd8591006e0f02277c4ef08d6155a050c1230142007a841c4ef0ab942064d68719135d41fe0b58375038941f6238869908931ebc3d887411ce2112483dc4c70aad3ea67d48fc2a09b13fc03c81450311359627784831cb9345e6b38d4b0c1e3592689cd1319da183c68847f98b7a1fe2610c4f10aba41343b44c1b8b7e2b52557c5bd155d306660d820f0412084c60c4c1b983608441028c209837345c60d50798b7e0a0a83bc033012107c60f88282a0eb16f44495073912611b44524e7b9cf627b2838c6cd0edd41be0588102a0db16740f34f85813e3e12835c6d31c1e0692834ce110ab117766eb85dd1b4214a2833c07f00e6007a68bc20b1a2d3a0627885bf1d0215626d3cda7154d419611181e4a0c700540a85061813e0f7c0604aa589d62a9282fc03902a106be29e80b5035906960d2850b035d16a62d48654a0bb18cc4d5505b89e2156282cc52f0aad415e297847d0aad3a4e279848500ce15747498d90a0ab00fc2625053807e010c25f50518aea15ec302504f9d02155a7f9c62907a93fbe7728b3a9633056c278836d1fe62c642ac4ddd8eae3a446ee4ebb89e2120c75d8eca870f13f438c83870c52049c7f7504d8642185a2dcc5b90bd617a457645b996de17b457a40258b720092825c50d089141262988556a08f13e40bb46d989f21b626eec4f91bba36627ccc53b1f3141161e38f7ea08714442244b3f86ee2cfa820c7571d991cee7e1873b1d9940fe76686d70f1140f6246890a9bbb37740bb4f998cca17a427d85410bfe11842058f750f561cd471884231f3219fa7f5c40b08523fac34c4db58b2a192235bce730d6e39f2667c28d18811d6673e8e73024a1ade020814a8bcf128c25084a789fa0e1a203c26b199d0f7e01c803d097d05a61e3840b1b6a1a8206dd03701b602b681b81c5038605a42034061813203aa012c4770a6213cc7a58177004a0f7c03083e51db6143425384250846179c3ac86b701591496292843aa077067c0e14aa989ae137c20143d59b32382475340e187aa038422d45a385ce16d455443cb8b460f2a81cc5090d313fb673c870d1fd940de0cd8165038138de0cc8e36a06b0dcc0e1503382ca3ab2818c65b05ea1a22817c40b089916ce31485b29edf05a47b74fc388f23f0a816c3c7089130de0588c36a05718dc29c81371ee313ac7b8502989d613d44de46b98d72197a813c76b1b8e1e2c31b8d98a04b140424e84048e531ca41f54e7f89d639fa811c5e90d0940862f486670d09407e27c805d1b214076332901b8cb640663c490179c9a1a62716ce2d0969405620c85289e5f18cc79745178a2e1e8a0bcc63702f136ae0ad8dab1b1d404e078849501d1402e2f7868494cb18cc3188b768f2b00fc3a8c59d03d91c1e1b5836f06ca299232ec5bd180d0f6e278900a82f312941ed87470ea2371c76d86c10f1605e41ef865c89773b7432f43dd8e0e197a1edc4a509760f740bc86d10d823b6c3ca83da87bb0f741f28edb0f121972808c5090ab1403e34f900d9c9e155a805c4eb09f2272a2d5c5ab0b52138a804c4791c51362e29a84291b1612e272ece5d0aad401e2968f709d2b3a546c4500582b205da801cb9f06da2a52800c4eb1fff18dc29a8f709ffb0e9425b4ffb9e6e380a7fcc63712213fde3198f478cca3d1c34d4ff58cb638242ab4ff38a163fc62848e608e1b1c343d94f7389d63dca7f7c1590b653fb61b08d9a9fd318dc31989cc8e0f) (ReplayFast.packedGroup 6 0x21414b818f047a08cc0b08f8680ff01fc703c143030d0d4e1a9815b1c0d466e24d85fea33314f405a81aa926f24dc0db4139823e04e28cbc48502054436066910ca32b103c2478440a2eb45d43b24e158bd6343a380c3031c2904e609c8700a32702bc0d546818bd61a028b1c3df0185108e21191630cfd01161d987a907be414c0224fcd8bd214fc058848103563e5e37186e70e6e1e947e64e8b9f2e1092730c7631d1639828c5c4f123153b1629b8ec495a316fc2de8ad09cd302f408e4e359cd238d28c8c4ff21b1463e2468562a31b12742ff43b5876a1c128c5c5310ab13fd62788ff48ac318642b0844ea237126c88d51898992196a6f6c4bf1bda39f279ec0d508163cf40d551879fb2444c3024e9b832a055c27c8e9aa30b0dec353478d89d618dc0ca878ca3070fb45e8428f89ea0a3a60dc5bd183542861b690a0a28716fc2de8aca855b047c156474d8e8e1d34726873722861a6a1e7c653079d1bc6069836f0de13c1602e8186831b058c0458309031909ce7828272a3030eec4d9517f8bda313a8bec5bf0cb145ee2f0841899cb11a46724e0d8e5a0f9a1ddc3a5077536c66d88dab019a38328bcc5e90bda23fa751c4fb1d4545de28083cd09220ffa6f3c39f1bcd45d67188680a2e71b1408051718a6a3ff46e3878b1d9945be09390b2a2db13ec1ef9128a2d71e2476651698a2a1a6258bc491079a140458b8daa9a0716d46d54937926e03fa1ddcd030776341a265c4cb0ea9459e6d58b56a2cb03346d75163874618a43825161892a17fa147c5bd051d16362c685c6a1bf102c86f47118cce14ec3884f2b92663934795445d892611728afc5bd08f218628aec46701b240ba7c7c46701b206ec7c7902e9e4b19647928614a2b7102c18b871322b3132c71251578b7a0f1c2f6872aa2ab15bc2c08648a2a7093c1344fd98ace3f628a8c56d0afe19222fcc5670bf1453e2ba857f0caa43928a6c56f0aee171a8a5c56d0aea171a2d5c5ab0b8d30662ba839f0af60e8460c514988f20e946bd514782c207f28a2c56f0aee074c0e885c70469450e288842481d3013c07442fb85f60bcc32882bca2830d9c4d04739851a1ce289fc5bd22793ee60218fb8a27b19b41b38e5a83d700fc0f5461b8bda186a89dc089047544e634e91378b7e12ea89acd4f1a5e097c63a51338b7a3d72898c795225f1b3c382512d8c3e19242b38654a2570fdc7ed8704a25313ec75182d521650efe1fc87a9077d35be6b98d530c1e35ba893c5ed224b0a340598c6aa24739346e25121814e093a1e8c3d11bc1175e6eb8528849b175c126511f8cda10ae27c901a884f109c283842a8beb0d9c1b68b848b5b08f411985ad0be93d761438c069dbb3b747664aaf8b7e2aba1fbc3f71eb90b1e09282c705753b162758ec488ab115429445998b3207aa2fcc5710bf1447626a84d705ed446e24a8418a22715a42bc86489b6b444c6da51198c4219ec2b48fd69f4b19947d25117851a353a029c23500a608f288ac2891ab13e967d28f5aa22715ac2bc85f8a2230a1c670510f89d613d45f0446588161194224869ea21b017408d50eb88ca41620bbc36d02ed3f06875865a81bb03747e050f786de43da885c59d03d5442620e87aa963b2c743cf51078a9e0f346f04c6f8b8214d41d28c6ea0171e647268ebc80f701ec11e4b7f96fe019c489416d8ca216040b64711a0160904388510586ca3972805c667201501ee03d808c8e231c4418f510386ce3c7a880c1df04693a560ac8e94a1ff199472e4417879a105a20ece311b8e14ec2758631096a107486f416d879a3d1420b816ca1fb1674324441d883a19fa029c05303f943ee31b84b8a1f3090418f50f79d3e1a6a87ac52f1c7943ce3d4818885eb0bd432c50db8c62436a878c1571cb13c9e14283591dad36ae28084911c650a3e793865e84f30a3c13c417782b205dc6d586d10a2a39347224fcd9f9a1a123bfc77d0efe393439a869b1f9b14247e650ef8ca60f4c60e40778a0212441e683fd080a00dc03b50ed8c6617a43404f2b8d3a14547024383869e0e0c86446f19266393437881b68f0f13e47954739890202cc2f6842b0c361ce43c350eb85ea19fa874c40b21cf0f1c1bf50e5873e12ac2714fe78bda185a05cc52f0aa902de05b80b9003d3d3e27f813f1e9d31be2758fe6987331bc2598c388b9715a42b885ca9f8b13547e250bd810e42fc85e50e3880a0ffc2c883c29dd313ac77450e18f563b8c18e50df894a14d43aa4e178ffe200400f46b38c1618642638e170ef918d681785610c3115960a390d6855b18d431682ad0d661592846c163211938a623c85bd1c51437634f8e1b205d436e29a84eb0b7a0e947f350d982c60214184818e9a3713ac68d50d7861e3efa716c4f50a6a0e9431b8e2c86ff19b47cf428b85160dfa86ac5e90b7a11e420583c70e55434e28084910ac5434627c81331ffd433e0e281c309ae147c2b150cd892a158c26984d708b6149c0df50658a6a3ff268bc3a30e0918463088d16a04314ec8104e758a7a39d2787c1591e1d402627490089b0f13c46c34e2989d238a214ac30b052905960b281be810713f40414d9189f23642814c03520c90abe27c90288147028c12341dd85fe0aba0e4c1c903b9432e0af8eaca16713ec859479585ba1e521d8c4fd07614326336834f0d39)))) (q (q (ReplayFast.packedGroup 6 0x443e0af8dca87770c5c49983ba8e9b36cc06682930e991b56297847f0ab51306205846901ae113426086d4a1f7048c0a550cd86b21a7a686c15f1a1a438a26fc0e3219a147428f845b09be06fa87bc3071de5114634f8e1b08a106e60dc81b7099e144c28a823108a106ce2058469032a06ca871c15f0389008e01185850842435e1f283a6a10715cc0fe5065872a338274fce9f1b893c6678c819b20f941865828e65231502060b183071b9602043c25045818e3a926fbc1990cda37dc2ae5043862e24cc376500987260c527f0c467205d12d627384b4856b194415a4fc989e2443a7ddc4e920c905960cd81648bc317848904e2788de389a25ec4f509793ede23a8fba9f1f12a48304e438a62390a0b4c46302d13d4e37887629e4739348814ecb86de3aaa3a6c0ff01561d320d9c0d503661132242c485210525c64b88e650ab5398633286848a171b4474889330ece142a71ec36f1cc138167388e130a1738f42858e049d3f3f243d8418d824e0632510c4f11441398674f815709e23cac73044178926105a75fc3a51ea539de2988f02962b12ac58a4bcd89121572565c5bd0c2919362b6857f0c99288629690fa93c7055c82344b58a5a12d2479c667110317ac342487f8a9e278a1dbc3b7097d20b61b7869e8f030a1c37446ed81aa1bb230dc28d0c351dce1468fe6852b017414a474d881e122c79184408ddb20b4267844e86d306641b446b38b06176c75f43ed88160eee06a877286d3034c47940e1891e0382156d0f70f5501fe187807e82f305e415690890d550ab60bc8f270d4e46e435984f5055a2f342a285030ac6118424a8fe117910ab6359836902f23c9c35386ab0a8a140c2b18461092a1e040bc86ab0a061acc35385450ac6118424a8fb70a7a065479386ed09ea0da415683bb010a0fb45ad8bd1171a435c1d2815b06da049c83287470e9a24cc05580b5037601c40669174855b0fb45e8887f171a220415646ed8d660da40bc8f270d4e1aac2a285030ac6118424a86ed0f0338b48c146ed8b7a0fb45ad8bd1211a1c0402e812720111ace1b481791e4e1a9c35585450a0637342b18bc1178a12545e18a19032a1acc5c4815b06da3e3a359c53509d6436456585bf0d663b2c5ab46b3a1b22b2c23086b30efa39da359d15b0cda0ccc5d14369a3723c9c359904506d22f345c585ff08c212541b6904117921cfc3d683c720850da682286b31e4e0da42ff8461092a3b343c48e4d07da37145c643bb89ea2af40ad83ba86d346e482286b31e4e28845c8819520821bb43c084f50b7a197c3c48ee102b60da40dd82e704d6457a822c6b30d4e3c9c2a486ab1b9a17fc5e08b8908c212541b691b517851ace79391b90d66438c5e685ff08c212548208bc90e7e1eb482250e382f213fc35990d91e4e1aac2ff8461092a16f41f68acd06de3ffe1408c069f6f3c9c1f68a1c87a70f4c27146b382f213fc86c86a71e4e15243558dcd0bfe2f0423084951786102c56585bf05021aca6e4cdc91b253d966d281ba9ddb137c871804107fd119629784649d9704dc7ff49699f6e155a156c36d05591f5e27a812722e11cae0ae813d031105e679386a702f21cac2a58f65234e260c3eb8dcd233626b415789b30b7a1dac31b8eec8faf1a9c7b28f27234e260c3958179136a13c429985590eca1d9c6e387570ed626cc76587d70fb2106c4d690810b8a18a48be8968a34f469c19986a6a34f3d94793872b0d56267c74e84d30e3e033430980d91361460605581a4a1eb002400d814a8e573c9c35386ab0a8a37347b289af135a11e42de872b136212542ff91808e5716f423c840b078e43a4395899f0bda0cd40384f6582f218ee0ca8f648777143c56641799e4e1a9c4a6815709f20eec2a586ab1b9a126c74e8a190bfe134c50f84a50c76283c0bc8333140118ee0cc83670cda1a743d687b10e4e384c1e381bb234e28722f9c089052e39a22e2c54b0932022438c83ab0c7610042e185f30b890eee793894d09f2055c3538a1b21ea15146e68a190b7a11e42878a1d092a17fc1dd8a1e8a1f11e47e1840b078e1cfc7cf850f0e4d43d687a894ca29b39f426284fd0d9d038620780e0a1ef3b8c18f4db7a29a36da0bcc13302f143d651090f50ec6393487b51bf9d9a3aa43c451bd84ca33aa37ec5bd0df90b5625f82d51cf946ee0938fc4a373154c35551958a9602f42fb9194a36f00fc0f251b581b243728d9ce4d06b61a7a8d4c30f235138ee08c811d092603c2022c505028a011238bc1d703a60bf21c0c3811c761c5c8d8ce0f0f0540463218ea29ecf18a47514135826a3d9a38dc4f10e2a1c6c7268e71202146be284869c969f03346d94b4d969a36cc5a74e69893239a28d6c05d024e061a8d5c36f036d46a60ef919ca1db45f43c58e3121d9165e05581ac8b2b165c2ca8e72a34f03343094745807205320d9c7450de606ca78ace6d1e291ae627c86b88bdf14fc2f791991e0e1a128bac29702313ff62b885fa9ca33d6c7288ec498df17ac8ba85548b83178c693825d04c6350a1e4c5fd19f50ab629a84eb094a056c2e08c6f1e6a44f435c87890f160f247708e4d1b8e0b9434e8ffd0cd60ab27c6c4eb1f193cd627a8f34929f16f44a751a5816231128d1c15702b626728d0ca3714560e945175011a0221a728cfc08714552b062df8ac0a33b) (q (ReplayFast.packedGroup 6 0x94466c822f845e0a7a66cc5e31a1e098412d8cd10722099461f82510c1a336408a82a0813302646f74ec3997a096c66a459d84a241b42ce882f234e2a6c1108ec2a34f1bcc1108c449a1f336c12d8d0e92a3254405980b51165254645f80af12a13fe61108cd49d8733ec12e8cd49197232c31988d89b4b369461f82531875369612f82551971365e1668ce095372a6c131825d19a12a6e66e825519d51bce6208c4f04ae30fa1f4d1a71b2d01ce0af807f061e3fe40c7818b093e01cc09e83e88ddf3c1c737458b82b23772209c6f30f661bbc3a08a9a875346ac6d28ec28393162c1d48413039147d61e387428bab018c2ea5181824e460282ac04320a946be1ca8ce293e33dbc271490d8de21b144f8446f8536021408c446b878e11bc227444988e6243434f85090891112e278846b0a22112c18b87410ec61ebc8d785568a2313c428885071cb91c6e38d83849e8f13ac3c1c6311e8d19c63c1869a856319c415844ef89de1d8c18b8e4d1db33b6481651f3826212da8f8cefb20b53aae7558ea69e733ce43424d8b8a26362a672c53d016233928f7c5490a5147b61bd86aaa3d7102c48651c38a060c340a391d5030d46ae06991aaa33b19b477283650f563b8c87c4f3d82be394c8ce8eea88d3065405884691e7911961ac8464a32f019c8cb518f8a4e147c24c83af017610f222bc4570c0d443e0af91da83d716740f543f589c60fd40c750d783ae074c17945878b0e435a860c547075610ea7fec36f1d8636940da4ff9861e3e860458dca9da73b4c2ac4f3f8c6e3dc2251c5bf1e7d128625087190945182e23a860a86a706541a940178022005c0754f379f423cda2b0c0d70ac123a613c807105120a344744f379e6e298a7d0c6330c6e2a5279bc63114bd3b167628cba9a3f097468f4f218ace3ff2762ccd104b2310222ac455017d1766318863314bd114e2ec8453083111563188ff8837b06f422a4e778a0643624a1c0e320fd25063188f551e6e3b1249ec08b221d0d561128354927314e4790492b88ea410a48cc15f2181243606b8fa10d3123ee8e18f7491af199437490170ef9230e2a1918e910314fc44040bf9e4e24ac1c988fb121a02fc46188d7029e238e0978c8e817f23ec48689191286235c3198f27125602fc86588e3123f14fc6a08da892333c9c49580bf2196238c351894109e220b43d88e711c92235a47dcf2712560cb405f48f39dca193e70f9020817f3c9c495864f066e02fa412c3470d3902fe4128943017e250479386a31255209647d88d70a7e247c33388f30f8b405c3cc40bf904a250c48f83651dca02fc3d887c51185209648f84f110491f1e70287b11dc91f167388ea711ad193e3e288e3121a247c3e390f111860d9c88187ab1c6239dc32747c7921a2504793892b0d46250c3198e2111ad1f1648c8f2712561f1c3e2816b06ea24e44a0893d23d30c1c8ed493d91ae2434793892b11863de435189429273247c48688d7032e14cc49c88c3025e384475349399272250c48f8365017d24e648f8f2f12192466486891f1232387446b43c18cda0d841e0464f817e250a1e0c2a721c239e205fc91f23d219b434e87ab1dc6235c87c88fb1e4e24ac33686a3128213c42998e5d23d624e42a58471127a3c9c495866d0d46250427885331cba47ac49c85f708c2103c220843b01563c9c495866d0d3a1eac7078ee30d46250427885331cba47ac49c8461032e1eb43ab831d035a049c05f830d0cb60b0c48640bf817e057c0c584d30a0a193c20f83c0a1f3065c87c51eb9e4e24ac351847d128147a6793892b0d46250448f88e31cbe235a6d1c6671b45479e1c9838b072a35228f2cea72247448c3b151e38cca38e28f0c2850cb9477e16b8268a3b7140c8ed90e2a3bb1e0c34c405b80b607e28edd1c70381476654c876280eb058403a8dca9bef37dc79187629daf0d6c76b51d78f520b528eac5410f5244a221cc39b0871107e2b385690c050f8e20f83e3074d474e6408cbf04e232e26efc391053d01666ef81fb00b2138a203cced080e32228e8c0c1013606fa30ec00d000a023a0e7c61d039d365e27b8d96a35314146f3801f00ea0ffa7d4c36d1f51013e0278060a0fb057c0c7907d233b04340cd81bea1bb0dd40b58f33060e066c8e382fb09aa1bdc17b857305790fb618b8933032a0fb226fc49509bd037e0b080df037d3f560c58fd5030d38ee007801501d50f0e23390dc83c30e4c14c80871b9605741e1816103c242f405b910f030e474471d8005066e05420f0c087030e372c0b1815d23a214148d4919d03c205428e7c52d0a5e14cc51650bba042102c25285169cd3154c8e74aa98aa61a921e1d1d1010e0a6473485050ade15dc004801b23a60f0c85d830d155205440c44aa9810e172455450bb810e172485d51d383a2074c1888232a3a346348e7c33b0d4943b631990eca09f13c482751cd8daa472e83880fea243448465e4e0989e216f42aa8e090cad47263cf87571f19471e0c7818b009e00cc05051c5895e12a40a84fc58afe002c15e81511f8a0bda879c4ff028a43ca8e1ce1b089d470605d811c83d70b740f551b582823a8a8d3c4c9099e0faa3cdc4ff0f352b2e3d7832115952a6618b8e4d1531460e36e87991cde3d547b3c1271ecd45d66928d2d04123462890cce1041e33e20b8c5b102e1) (ReplayFast.packedGroup 6 0x15047cc90d311f1085e07b802706ee25d41bb86a3165e3dd428086a306ee2cbc3d587ad1c9a371c7058b2b0a82460c10b8b0881ef0ddc4fa89490d4627f42f486650a7613e4025854113f218c47e0404b8bd2199429d850121a6158c6e689f708c223247ba840b1e1a235c3d780f71eed009e02589d106ee27d44a486a313fa14ec11188c9231a27e43188f730bd23e940138367065a27ba111c3770d4627f42fe84810bd2342424889f701aa3dd420987af0e8228e2025c6a306ee012c4be897512ae088c10e88b484471a8c4be918d12f23dcc31881371c4225ac196896e8097012c31d86a311b629448c68f0b1499012e3518377009603b2110c1951d622bf410ec5fd043717a40f340ed81e6031c52890b1149617f4715404b81e61a8c1bb819501da086c597804b024e053c55085410bfe1b74869846107da2cca10dc19506ee14fc332821b1cea1b9c3d2902284373de457640ed8d4643c40ab80ed0436386419686311621086e3518a47166d03b6079854121a6181c85680ed191108564b986a3042a23d4593821b15f2292210dcb2713e6086c7858b2284372c9c7ba84fb0a8227cc3d68e4d23062c1c10bcead02aa377210ac9f3042a292426f8b210d462c9c7ba87ab1b8e382c5918f9923362c7a10ac63b13e505a605880c7189100ee1b58168804f00ec013420f89222cca035c06b0f2e061a0ffd0530ea107ee2de8a4883d314e475a41718df205c20f3c0f3208903160ca80d3018907366de8e74839719b464f870f0d4106460c8832a82eb39b40ba41158ae6194c15e82f6822300cc7c94107853644ea062c287016224da04cc5e91abd01b669d820f1a6901ae02083bc8097031c59789fd12fa2bd447f812f186d009e01389ea809307dc84d81f50aea000c056404789fa39cc73e83b30ee100ee097803a8087410c8b9403d8a7a11a201dc13115e1009e099812f13f1008e01e842e800300040138ec28003009c0008cf5004e008c12b8ce104a209740218cf700763112021c2511bb208943068cf88077045401d40278002008c12e825719b209440138043189236e46ec4043859a20bc133859f1981009e65d8027187500ee21a80c6804f009c1c882a0804f041c640826f196e086c6ef4021807a37a406240018046097412b8cd904a200040108027059a00ec6208c8319d100ee166822106aa099c62640279976330c1c8822e80433b0c0008cf90046097412b8c4504a2429c1128ce08003008c12e825719b2094400083e507c2009c01082cd0076099c0f28035181100ee11082271825008665d8c3b181a0e44010829c805b13fc739402799b2008c013800107c20f9412e8c3b04a2095c65d802103cd009e00083e507b2008c12e825704a230546708c45044600d430e40218222045460b40018046097412b8cd90086000465d8c411b2e099a000c0430046008412e8251005a00ec13381e905ae0b2416685671a1e090c2c4839b039a04440838115190e09bc66681f9008e305467b8c8f19de009c1f1811f000100b60168c4707120a7a016c26d04e230f46288d8f186900860118cd904a2010c12e8c3b004232dc0168cc7197a16bc17591d2805b041c6874021804609742e88257039a33642d2802100923034105826f048609b4016404999b2008c12e8c3b0222097461d803104a201aa010ccd90046097461d82510042009c03640438046097466c825100920084013804b0132010c61d806d981a0444035cfd304de3202021c04b0132097412b822304de010a025c25d04ae32ec609821900da09bc66540498046095c66c804b0b4a01ac02585a50091012e011825719b2012c035804b0093072c66c8049004609741288c3b1902041c0f340498046095c66c826f0b1209442f683a70e4a1b0c024806b9976332c10b8ce0809307fc04c804900d603cc0f3c3950541072e11082151999026604c8c0f042a303204cc21d044632da036c25119763104642803523f1012e0ff802304ba174412b81cd19b20944121826f04da00b4021860d0096088c61d8cbf02220e24150404b990a33b422b8ce6808709446068c131812302c01d8098805b012c2c4839b0c1a17b42c384390e421c9435d86af0d864244036806b02b20aa407f82e50e121b22011ccd50086335c0118cd91972178c12882cd0b3a00b4110822919a100b666f82cd0b120f640f2826703ce000c003803f006a30fc2b3856b0b26322c608842119b612cc01687210d761b6c0e58cdf04d6082c66481fb05c20ba484f8cd284d72ac438c8ab4805b00b46f1404399aa336465c804304a2167c16681ec8047336465c90291ff240a466c8cb904a2008c66d8def06a9008e66c8cb904a2008c01f81e505a63352011c26b1822336465c82511bb2335c1f28c8b23ee30fc21080230e421aec8d380071bde41b40f38cdf0ad612cc66a905503970b0c66982bb05c20ba4664804b0b4a082c0e5505596c62d842a39054a3ef00ec8d3502999b232e42f1825115361bcc01d91a719b232e4668822919a9320e2c9882e845308a43078cda84d7336465c85e304a200d48148a9b19a21bcc8fb8219199209ac64191f9820a3f4a8fbc251006a469e6f781e4a053336465c8251205237be1668cd48c3b044430e429d845a0a7230ec61d018133660ec8cd91d85343e1ca82a299b3098412d8cd10722))) (q (q (ReplayFast.packedGroup 6 0x72c15f83428397010c5818e4114a20dbc03f897d03962bd40218b031c82294427c8f2b0da23c444fe41cb9e4e0cb4038417b80fe05ec2a981ca82f7010c581817b1c822c420f1c00503d905ee4fe807f12fa03b677d8ea6808701fc0768043039503b60218a51004e017e764916a808701fc4be80ed1672056402f8af51efa2cdc27d85411bba1cfc01380430db223fa076c07f12fa017c57a815901d9018e386821a80bf27f402f807f12fa210c41f806301b60d1c1368eab1671018e10e8843107e000c002817b1672018c8da82d1180105ee03f897d044201c44fe815909e63a9c3b187670ede3b843ab8e910e3a05ec02e8351070a09dc13e82831eae078c2d14221843a27f403f897d04da2ce475382210ec509b610e805f00fe25f40ac84df004e466c59984f50a1e2cba110c14900fe25f475387670eae3a441108b2709fa0ecc7f984c2844301fc4be84f304420e4c600422182b23d5c7af8d90843b27f403f897d02b22cdc25280631f6a2ce2031c9fd00be137c0138b33078e088202fc07f12fa087459c84f311fe0564420883d1d262c9c1368b37070e13f4597852f1b1211fc74a87630eca413c7a58ff5024e1cd4031805f0c52130c1d189fd0162339409484250a1a10341e58eda84db01fc4be821d167205647da89fc844301fc4be84f902b2134476d86c10f123b548238d991ece2cda10ec07f12fa23fc36c8026843705646cd407f80fe1a9210ac5e31f3507360e686d4841f051c26141698c6e1d7a07bc3071f9d01fe03f86a711fe140c421883f004e085427a8af5061a16f424380f7165e150c2b1848d16660f1c7138a5102be476c0c7834700ba3aa439440f793fa009c10a8af507b2106c8e18b37074a0c34035816911fd01fe107802721122cbc4fe80f700e20f6410a8af523862cdc1d284790b7a0c340358503108620fc2af8d7b0e7617345998fbd053601fc042815d01ba046a107d089165e140c013820f0ac5085610d850313fa087459982210ac6150c10a422193fa009c2de88ff057e0f642af848d165e031c0588e2d189a2cdc7ed8e731d4601041fb421d843623fc01385bd1c4e29448658b110cda1a6425e87ac8437422459780271c5a2cdc2ff820f892a1cec59941cb94a22ce471e897c8367118448640f783660dec07b8b392112009c0bc8b2f14a2137c48c8dfb166603341a383c7081611420d9ca9f162103de74c87631c9a0dec0bc8a5101ee3b9c78940f79d321dbc38e8b110eee0a0c07b8349160503de07b9191166d03de7508d9281db39ac4fe404b8c2e19a433586fe8087137c74e802716663f0c5974027804e08741bb82270d46099c2fe804313ea27f446485e9090234242af804a80870ddc13380c70d4617f402188f711fe14f413691792196313c46d81951d62089473d88f9218e124409385ff1ee602fa021c37704ce031c351804301da057c86580f7036620dc41a8b2f1612020457e86d706c21b740e58e6f15da049c18690848367111c0588fb081ef0ddc35180ed219617f40d980b1189e083c24885e901ed083e2f48b3283670ddc5948b09092217fc137404386ee099c06386a30a0606540d9830702c63f7c863818f0506049c02e8043041e124486980f70a56199434c8ef50f55010e06a829108ea010a107c5fd04362ca20d9c37704422c0c59780f702b606cc10740f791fe03dc597421b84362cca13cc5e90cca1f1473042258cca119c2058f75044a3e7a138c2290d3109be1bb86a30bfa140c24890d30a36147c1378b2f14962cac0af8f3312823d141c691ba84df02c42408c790bd22944799838f18d109b613388f104da2322133d18d04cd09b63518377032e09b424885ff04ce23dc47f80bf0cda44247ba426d8d460ddc136918d11ee23fc7cc88f884db065c351837704ce23dc47f88f9017e14f433690ba84d7145c810426786ee140c24e8c1f010e0e5c0c78eed030d090e3cc902084530dfc112c4cb0f55087610e8071004e0894583866d070638e4149827915f639dc47a422584522c7c10e8027044a05e45248dfb1232137c1a380cd07862c82112cb1f044a27ca114c21d00e2009c28185432112158c47a848d052608a210ec0270d462c9c4f9883110660874524815f21962c1c12187991c9a3d6c73c834723d22bea121c53f1eaa3c0c81086290c622bac58f8b230a861e6a10ec0270d462c9c281821d1642090c23084670ac6150c58f421d93e6065401386a3164e099c47a8eb115f6431c0938f73164617fc246821d163d099e01386a3164e19944f9853f2112125458f85ff0bd22c8c68d8631024e3e94863836d15f5090e33289f3032a009c7ba87ab0f5e1ec43a08e130dda23d48448b1f083a3e6459141b9882603540dc4225883601c447a80c7044908be2758631206108a630382a119d9009e01382279e4e01c2112c0b10526088e1508c40842f00e4741814c842b2cbc06388ff01ef12046254027842a03dc01386a3042e088c1128dcd093a137c28f8b331cc6119c581860706d635a41c68d76844b1a8c1bb80c711fe02c42408fb31895088e07b82170a7a1a8c1bb85fd004e17a41118665044a031c45a80b109023c3463c849112ed08962f4849d09be25dc2338d0884471a8c1bb85fd044612748c684df0c0e17a47858b3108ce3602111c5e906ee031c7528f0b017e) (ReplayFast.packedGroup 6 0x11c47fa440d9cba14442968449017d100628290d921790fde318835487db057c77943e98dde3d52034ca9f00d10e061c08e7287c7056435c43e1873a002c00e90b30e0a0e06321814a84d7199c205826a852714fc333839d07423d5434286310bc6111445540f38a8e34ca034c06901e61f02034c0250526221c336838100d242f4844887910fa0f1c231840b1f3d01a614988870702209c005857b0aea15b400987d90422172430085bf10f202440348c32852700942388293079719b42789104871304c44a04381870215ec2ba838907b2452c3028d10876742cc3ca8704871303cc3e0887904221aaa1c0c0f30f8200941ce839f0b6a16f443c82110112221c201840109fa1264442887d0a5a102c7f543558d0638c475c40f3804a11d433686990f6239c4079908b110d03ce012866d0d321eb439687af0e820c8416188790f5615ec2ba860101e6002c00c87f7032e0d5443e80c3081602c429e8bf70ea90d561ce800b074200642a184970d4e10f421d85f701810b0e23a84f50b7a0f1c16142938a661fda107c6e30e6e3392012c381041e1f7401286d10526206c4f183550ff90a4e1d988a7070215141d7886f004a1b743c4820f0fba0e7427c865b0c521c14149402587020ecc4538545004a220c72683cb10360e241d7c675075d0f2e499820f0fba0094441815706b606d43fe43b38766228c8e483b3114614dc76343b3873a0e043828629041e1f743fe8b1d0cf10e0610787dd004a220c45287fd1d4e0d4e3b7871d1c7d0a4e4518c270ff9083e3fe820f10be0ecc40d8025110605e41a982930f85083e01288830766206c1ad820f114a140c0bc87c30ffa0e044288e870e024234451812700ba394445385450366158a1c0c02511060ecc40d835b041e22941ce878d070245bc45143b38766217c01288831c822a7c43743b3841e22942a6850302be0b848a7420f804a220c3fe8e990ec639341078389a19221ba107c7fd1d321d9c3ab84f1073a0e244538e4710a2196c7c6820e8713009444187fd1d321d8c33a8389075e46cc40d43af8aa2067c58a43898ffa3a643b28dc70a92228c3b5833310a1009601283890662229a1c4c3890ece1d5c01283af0c660cb442843898ffa0e2474c88a4875f0e24452839189e2196a1c4c7fd07121f74012839110be39047c1881a87230e243ee8355073a05641c885b30e090e461c487dd02b237ac45143898cfa0094865881b032a0e0c1c38eb110bd0e1e005801d218e0cb40a843838a8234ca012c86f070621441c3885f0712229c3fe853f004a206c1af9061114a0ebc3ee83b3024e051c1c843b390de0e2445387fd070e217c012881b20c222941c18851073a42cc45183370c621a1c41c43af86aa3802012c7fd0712229c1c1885110de00943ee830d02be0ac445184eb0c6225047aa81270f461e7c842818b1ce21d3c3ab88a50a0a2c4c25a865707c2223a012c389114e21bc3fe8667070e217c1c18851073a056478588a3004a3a5c452839ba1660b6c38240259e16228c27c87b7073a0e640938355114a36ec75386290c5e18ac3b187650ece131426187350eae3a442a384fd0cbe225c012888e87130e241c3885f10de1d7429987fc870f21bc1c388a51dfa1ff2107c8a30c5213fc10743878706214443783870d46431c3fe8e87114e049c1c8c94111450e1e3ee886f0ffa0e1c45183910d46229a1c8c35512810e1e3fe838310a221bc1ce87050c52190c4538f55070b3be43cc438390de15fc2b682bf0706228c1c28649070e0e2635188a4870f15fc2b682bf070a19242a48629073a0e1c3ee84ff097e1ff409381970a663bda1c3c4f10cb61e4c7388ea70ff90e1615f839d001600741c285491ce6131427f814a870b0e7438288a51e5e229a1c1c393057e12c43268637001600743fe8151026e32ca1bdc7a70db90d561ce8127026242cc451434998b2317c12d8c7485d7472c2ab42e987be3f4a172cf1503490b8e2a48e7285a70cc419785fc85970c447d042c989d21982161cfb70dbd0aee7ad86311ef50ac60a38efe855319b434e8e4f20b508ce3d68dc483fb08cc7c3823c83e307f46e940b982f6010c793807113f602e4070c36b13da39041b289ee817302e419889ee81733b943d787b10e8239c405c89ed20fe250c06689f708e2421c227850720f502e677287ad0eae0ac44a480b91d123b344f940b99dca1ec473882b11292057c15489eb1ca61eac6e381270172413451089f881730ac44a48ee50f6239c43d787410f5a1c2433687eb0fda3dbc15489eb054e02e44f98ef3062207c417140b98fd61fb42418d6501722c4c28389f513f240b409f89f701c2007a154c30d0e5e0aa2158cee50f5a1c243ab81591a7a0a0c1c98f570b6a16f417389f303de041a154c9f91de614b42aa89f280c70d840318e78853f16f472d40c58902031214ec40508020ebc6f34291899e411a13ec26d004d09be1e3846d1efd09b603385bd090e3b343c887931b9e37cc1f4421b8c7a0ac20e5c5bd1a2105ee79380430d4601c203fc35923c1010e03f897d00862c0c0bd8b391e4e01c40e58b1121e229440b58375038a146410d856308ae08861b28d0084373c9c03880431606086c57a82ff00fe25f40bd8b3903962c448788a5113fa0dd40b584d509f60bdc59b82cb026208761b28c908437)) (q (ReplayFast.packedGroup 6 0xa4e45891e3110d09e672080f2842303cc72080f3033e0064009821105da03cc0cf84430d4d0846149802501e6072c13c84d7033e110c74e821120a20e44445887d21aa21e21c8c57f0ada0bfc323832d07fa3452176c0eb20690a4e079819f0886461213cc0f3033e110c2a8914f09ca13ec13c8ead1b3a222c44283470f0509e60798551229e13ec28084e5033e110c0e580251b3a0d1c13c91e30f06218213cc7e7115e219444a84a502b20f1c39387ad0d3d072e079855102be072c13c85031c82453a13cc0f30396432c0af826b0aa200941d084ab110e3904789914f068e139427f8505219a22ac44987af0f061d044588fc30525072e079826b00d221d403481cb0a8a150c13c886c839701a42bd85750c02057c2a8850321ca15fc32a839d0ac60bb40e587ef21661c04439902b10910bb60af85510a06439400c8013038206fc17680eb021a3eaa0e5c39110d6452c0e543d58e7e1eb413743919b9a0ddc3de8d8307d23142135c0f30aa201a4012857f0aea13c4228826b2196057c1c8886b0a0a43943f785330caa0dd420081c50f7a0334239839fa3b2155a1c8c06904d6432c1cf802484d701a41c8802504d621ac1cfc7ef0a6613ba16ece7305ba12fa1c8c26b06e640ec06682ff15520e8425590c3239e111a17fcead09ae0ebc1cf426b85fe09ac1ea839107fb0cc442a4391875e13f41c843d5865a09aa17fc26b05fe0ebc27e839f865a0e461ce800b003a052c8a884c285ff009417f839107aa20021c8c52d08390bfe1358373073a0e7c2ba83911d5a40ec26b82ff0f7212641ff83fd020a02246f8843e85ff13c4012847305fe15721c8c4f1004a1f6c87582ff8ece1d5c1c8426b80d21f5417f826b089d11960989006889f21dc3f78ea707031b5c3b1426b8faa09ac1c0887284d713c4135900685ff01a43ea844f10e609ac03488731b261d9c748863710921f54278800b003a401442d82ff029a15ec2ba86011961113e31487d509e20e7427e8e730fde147c75387670eae3a442278e6310b51146079845100d221a423187ee88a3154c22886a9075f15241d744518aa61144354446386a63a62228c4f1004a0e8425590c308a221f43fb888521d61d946e3876b06662132228c3a10956430c22887fb11363a643b28dc70ed60ccc427445188ca0092223c4f1088e11dc4b4444f9b321e748024447804a11dc817844f078e2232079c7e901e6111c352444986223ef2223c02501e6207c23884f10a66155c3b28dc700d2204422384490b7a205c1c0881d0ed60ccc4074449804a03cc40f847109e214cc2ab87671eb21f3a223c02501e6207c23884f10a66155c3b18e4d062e3b6440b904f0b6a16fc612880881e703cc793881481e71124079881d0fd214fc012857b0aea180422884471032435440b44518cfa0e0c3e784f9073a1c143148541074219947ba87ab0f5a38c43ab867f0cae178c2de843b092e205a079c6a3104212c42bf856d01e511263518820888f20643f4800b003208443dd80c301623142222c0d91911110e2a683a10956151485a443988ea06e2217c0b318f10fa63f780b110d90a4e861889c84f321dc29d827884d704c43f74243833e40d2034c02500d211c477c82158ec6422a05ec505073a0e7c1fe83ff011642fa034c0bd00d20094005801d0032004c121829304d613e410a8e1707c2201c1ce87050c52150427d8f750f5a1d5c2b18f990cae1fec24b87f8842b01a4121821507d21a8c45743e9804a01a4121829304d613e41ce87050c5219b480d4215804a090c3338197073a08548598705024e18a41f442158a7e3dd411287ab1136150c10a42938d460e0c40088af032e14fc7ba82250f5a1ebc44d872d0e820c848448377017e0b0c448426b873a1f7c3e690b30e0a0f840cb81270c521f9c7aa853f1cad090e258857f0ada090c079c67d01e5090e00584b1003a090c0a6806904d60a4c3f38131071315ec2ba8601192d0a4e351806884d71a8c403424380d21a8c12185390a6e201a121c0690d4612940128243100e065c33686990f561eb43d787550e5a1d04190840b11420ddc844889505861f2a121c4b10afe15b403486a301e7191c318857b0aea180468a40bd90060e24458853f0cce02f40cb802504d622ac079889d08ce456c121426b90060e24458853f0cce02f40cb8069004a12942758631128238bc1358f55024e215c44e87990f461e841868933062e1cc4190829320ea41cc4498f050dbd0e2605e8803004a0e741c4866d0d3222ac3d687af09fe1cbc2a487570e5a1d041908e7310ae18a470e917d10c620a486c87c905863f7c4494389900601a433686990f56371c3b58388852734dc3e484750dda128c40f893d105102f640180690fc202f433686990f5a0a4c1c088ab204e0e2619c885685271d5c27c90750cbd02f6012842f0fc2200c1ce83a11162199c1c488ab0a8e02f414987a30dca3f9473780ab024e179c21e4293900614fc3338683052618a425040bd91620e741d0857b0ada10e421d843d017a17ea21cc53f08c212648a59075112610e405e84371c2a20ea21cc3c7073a0e8422185e30d0a1e643d0831706422a7210ac53f073a0e847078e3103560854342442f9006065c44e82718816119c29e866d04e1109670f8684870313f42a4839d001600741c084be883b) (ReplayFast.packedGroup 6 0x414c2c990b3046f1c142bc86210cc1076e8c684fb0d46466c2ff849509aa1c8c15f84a90a9a076c2248701053613840a2912b046e0cbc89841db8bfe1254351918d03b62b7439d8ad683b7463427d854123360afc0f585cd0d4617fc24a84d50e461c3c2df832f02f617b40ed8d3083d7414c0f5910b22991c962f6911489ab0c6c8c686a3233615042ff84950e4a1cc426a4725a3361a8c8c685ff092a0c6c230872509a91cc66e686a3233617fc23084950e46065c3988dcd09f617fc35184512336125439182bf071a16f427a913d0e7e0ad44e2841313910e362b79155074d0ad615a838d20f91cfe546841315211c960cb87250e632f745ef87298cda14f4114cee5081608a2392c5bd09f22aaa391cbaf17721c5e82083d48e1f13ec6da8595074d13565158a17145e104c51940bb9cc6149c1ba851902d6137c00c8e9d0936135438b80db017610f401b811d05360e5c31e470da012167e32585868313140c0af81888b33150c43f420180da080401a85988a1f18cc287458f8b3e163c4a64349a39e156212ec4f31da5096612e8d4706920964697418389fe060c8eb470186223efa054c51d0a3e02a237fce3d12a51b263648c9a8c4f12a48f742b78b02194400f82b70c4d1b6e004801b02a106be09b876b1b8206ba350c6db0d4106160c291c518551be60578c448ba3370c3b541e3851a419204ec39507261a4c198833b067202740f185d0813b02740008cfa8def04dc09789a68deb435c4a1801901b51a863508d248de713fc0ff46ef88f20e94213426380021bbc1318cea8ddf000466e426384a633120f1c1e3013a08261318209198a097c6274263997646f462040318062084c8e8425b84c6096a376c247014602940df42ad8cda09041b282ad1dc913460c98515104a3cca0ffc5491e8607fc1714265961a0d9c52641e38492091c2b481e284ab0954268425b8bce096c1328d1e84b7315c12d8c5c8dcf0d941b58b3a8db742e469082571a5d1b2634b825719391b0e8e285288d8324cc8d546bb802a001c06046b99e461b72358c00520c51abe6a48d5f04c234aa0f2c03503c91aa612d8ca88d4342dc6a14697994a32841308c988d0f329c657825719450b9609784f905c919de0288c1c8ccf0e4c11e46618b3a43ec80a436380860a3448841b789120d8c0db4205999a33e41028cbc8caf051c0c346558912308220fc607083e2c5a047c0d71fc1004e2de8ad68017443c2818013001600647d585630922023a327c36b19e5193637886498efa185a321c6330cca1a6429f8d40836f034c0cc81b71cca422a31ed03702d6071413581150ded18d61b2836b157518be6a6820d1a5918ae06b87428c3b193c73c438987123cc230dc13709711856791879888b7116c0668f650d4110a624085e9085118361889067030d18167ba8c050c2911168d684448bcf098c6948d4504b231aa153c2a7156d175e6d085d68ba32a6c379425d869209741328d208283050425345898a7e324a1d3c7051bfa3a8a015c58900560e9a2e4c001189e337412c8cc48a27151486944298a26145479c84288b83065c7e645b389f61ada030cfd3000601822d7ce91039116960018f9085eb0bd47aa45a38b9a344a2cfc137025e26ca2cec0051ed908de0428237047a06040b84593a1fa44ba2c8c5b105f9163e0998a1e8b0f04cc31b8cb28af716442c78e728aeb14cc6d341cf86c6031209cc16321ed047e2998eae8053047c0148139039d0a9e55f82a7159115ce27d8dec8ae313fc6f6456d8d2e1d222aec3f90f2d14be4f6836d13a1146e33e86a6846b08d403682828433086484b4517822e044c134450f8c622bc2277c041029909562e08d2704aa351a268c5c11a9d098e268825f04c6095469144d189a2316c1298c6089a3095c1308c5483d71b3c0f58e728997031454a44c5832a0ea633283a8898714140458e32897f2de41d28b66896b1ac43bd44b39872319a256cda51d8912ae29884f1201a3dd2250c3a518ed03ce14680f288ef0d8c3e3444588f211121a6c34d1bed11962738464839313e4802402f805e0722235c4ed23e511a627d91d488b3306400c445188b20062053c0a722f5113e68e8018888f1bdc2b8872282db12b40b6444589d63afa221c4750dd9107627591708827119c874440188ce18d21ffc4810ee50ff6240861a87d313e472343b78a8245b21d7c35b21410e8616b803f02950e4634c8e1b08d50e266ff8e7485ff11fc8e642ed832a464a15ac15f209a036a109c0311fa5082e33b82b4841309841318c3a840f151c1db42018402308c69a82131a7508061008207041230ba100cc2904163532036c06d040245d2036c06d1a31080610082051a990a4e2a8852909b6070213cc0a303860674123426b82d60bea0e5c49b219d03c60a8801f02c21e3a034c30702c613fc7de402581aa23ec20984cf0de900662bd85750c0201a40d880250032004c078844481e702bc07f4069839601a407987d50fde09ac43a827907c221cc098800b003a05341c4427981e601a40e587ef0faa21dc13c8f0b10e509e603480f3039609ac43a87d509f20e7438282118c524072079c26b039608443f080f3074212ac13c90c3075e2274455833321a2215a13cc21104d6200c0e587e1116209e478588aa84f30844135827910c60a4c0e582ff01e5))))) (q (q (q (ReplayFast.packedGroup 6 0x67c2a5855307b6254c299818283b7122474f418383860a4c066840f138e11c41cf417182e2060c8f28b1b14d9060e5068b1913bd05c64cc8b1912c1049677d8d8c816f13c42064059816e2ec402c8beb239e47c205bc05917d613c41a487631c9a20b45458e411b8a2e52054c28d015e3192051c5bd0906413a02cc059179602a4545812517da28b405189c31ef22dac05b8b951cc639040c98bb1055a0cdc59540b786d6028c4e1815900b22f2c0928bed1ef22dac27c86650d36396c3d587ad0b6a16fc718870915b22204173830b165607bc1ca9100814704945f6853f00b22f2c33280a91516226c44c85030146057c8658b951762065c73c83611c3a1eac5b58e0f1dc638c4186831f11021a14887818b047e2cac2f1838f024e165c8ef405981522a2c0928058815302a405f812517da131451640a9945a3c9c5e581711386140c0928bed016e2e5407b90c721b204e45ed84f51da22b445b584bd17ce12542b1812700f214fc0ca866511362264196813d17623bac06e83671e3e1eac7078ee3035a0c7c055823f015102de0ca8665113622640ad8e4506da1eac3d687b11c621d5c709888103762cac06681e117b613d479a8e4715b22dac224808508de1cac0b080b682e3055c0928bed0cca3ff451641258d463c9c5e5405980b22fb208cc2851dad04360bc80be814f16f455540a391362264720809117622f2c05183090d7e2b62051c899113602445e5850302c6443c1a3805917da15142b1846100fe0a146038bdb0b7e3e8456c40918a0603dc3c28033218d00a60cb8da30a7e3d547378fe50ec200a202cc6651c722e547208a9f176101560b780bf00ce121c60b8d071f2a0fec7b54053861a3c62003d18d09f615048cd8053000e08340f54007872a46342a0805323361a8c27d810d00aa00143d483df0232001c2a0839300b20cbc19b870f2226454a02cc5cd0bfa111c12d828320f218bc61740078a8213ec02a87a907be0464003810d231a014c2e68183024a17fc24a919b0d460e4c1c580910bfa08d412d80a3065a0c9402c409187160e4c351832f066e376c02cc2f300b10156086918d23361a8c894805505b6455202ad18d233644a4086805303061a8c0b880a720ee024402a8c1d05b644b2053c171231a466c894810d00a6060c09285ff092a1a8c16d80598b9a13ec254854d22263f64804912d0c0201641558ab9014e2aca0b8d18d233644a408681830a8211442ff84950d4612a42a68171046e092488981da849346348cd912905b6043211bc5ff092a159c2b48601021a19148c6919b2252014c0c1859d0296003c80981f9080d05c61ba80da821b13ec2ff84950a82466c8c683a70ace15a43008595231a014c2d140a79f322b446b640538a8211442ff8495233613ec8c6829b07264514053820d046e093c75183a70082159c2b4857b0c02199c089810d00a60cb419b87850d4617f4124825b02e21bac68040538536014a127c20d0c8a0efc2d642378736029a0b8c4fb09521534303840705de0bc40b8420d8d9e0b72053d18d0a820a6c1c981830bfe12548cd86a309f612a42a68423085644a4053823683b73f5c33040a7a31a466c27d8541024a0e4c14d86a3084610ac894870f030617fc24a84a90a9a044c106859d21f6076c1978517014e1de412741db8a821a8c38785ff08c20824576804303b62bba106c5ff231a466c27d854107260a6c3518423085644a40c18495095215341064237847a083636782370b25060e8cd86a309f646348e1842303060a6c1c990d908920214333816109a9060e27d85ff0a8211448c686a32336470c1c682b5024a12542868397060e060c21185410e1e08345318b6f16ce2dd47d48b46841b13ec2a081eb041a3e647ba8edd16c108365598b690bd20832286d18d233617fc24a8125238614345688b6116d212f625e83d48a1b4634351919b0a8217fc24a812523861c3c2118aaf0a7614345ba453b9f321cec5b3450d8bd235aa215d0531f390fa6720863c824b46348cd83e90af2049431985ff092a11842158ad11e4910ae31986650a76076c33f879f0eae41048be8ad287d315e409286330cca4634351919b0a820afc211870f0bfe1254230829b0a1a0c44215853b03b619fc3cf875720820fa44dd442b8c66199421585e68af346348cd85ff092a049431985e90cb20a6c2bc85bd0c1e407427c89b90622181c6a845e7938226e427a85bd0bcd19662f48ad10af1179e7e583d48af318cc33290190cb114366b791871ae108362df8d591862083469844d58476420c2c944238a8213ec7ed857b074d0ee633284251c890ede7cf850d1f45076e332853b0bd2102c80b87330f32108a092c5ff092a466c351918d024a2f7438b8be8824b15048c686a3233617fc24a84d50e460afc38781db024a17341db82990c0e344a1dbd18d0d4617fc24a84d50e46076c0bd85ed0d46466c15f85790a82463438784510bfe12541ca8541095215341db8e850bce0ca419380a70a510ede1c685410a9a42cc1db8ea322520ee42f391131fb20c9c05386b2824b1a8c8cd85790a82463438785ff092a0a6c197817b0bda049475184690c430e4c2d641258a8213ec254854d024a001c3d483930b5a16ca092ce85029643ec2f3812507160ca40c886608af317fc24a854109f64634254854d0d9e) (q (ReplayFast.packedGroup 6 0x2c2a181b103723ab412184d7019a3a742b180bf091a112c33281dd137a3de41968b6283bb0e444e386d9173106e61bb8a87207e2a520d8c02500aa0ddc00585431c822a1c54a81710b7a077474e8563017e118405dce67180a3dd2012c0550d4601541bb800b0a8602ec8448503017e158c230848d004a28dc5148a310cca03541c84025817e0abc0d88025200606e45f74025832a3cec0128b98855f0c1c1b8836f19e502ee02a8377055e254c51b80bb14510abe1578397055e002c196814f069a40244718b78855f01541bb82af001618ec4e689bd0cca16f41fd898b03ba3a7426280be87f714fc319835487370e4c6474397939a3cec4cc434d832a3ac44cc8e9b1685009623a8024801701542a1800b069a140c2b18377091a2eac38b8bb6869b0154351800b00aa269c5de8377175602ee2de84f909763dd202ac41b00fe002c16e8bba8017002c215854300aa422428180bf0726158c1c58377091a0fec1cb833700321a8c05d8e1d036e2e7c5f1840709ea16f489e8a94836f14fc22340bb80322d8c4298b710b7a443c7138a5e80ab10ac1bb805514520abc05340558856002c1bb86a300aa25e44de8337055e16f41cd898a80ab10ac3518393072a0e2c0058377055e0d3419b814f017643c40b888e3071640dc1c9842b06ee150c18d81b716c605ac731826b0b7a07146fc852700ae015424680ea8177053c47180bb036d0d361bb8543164605ec2de83dd15fe1db4526816b1cc607142938423017e121c02a848d0699108e0bd83771646126c26f8b310b7a0f541e3846d0e5a23ec88686de873719b44e6853f1fd20d521a6cb23166216f403381c3a13a0f520b8c17114bd002e21585430386422428180bf0726158c1c5839506ee0a34230848d00320e5c211800b228a443c1cd8ce2838710ac8ce895306ee070c1a6444b939a2f8c36c8b9e8857106c03f8a3508562cd419d8bf10a7e0cdc5bb8447870a3c0a215c41b00fe467451a4423851a02bc281840da18e03dc093805d034a09fe13f8102880f0c1c1ba90d701210fee01387171661070e0e18e6303260ab21efc6a3146d0efe29f88811e0e464a1cfc5bd05df0f1c1438560801702fc351816f1836002c177839b86c20d9c53642ef9e3e1eac3d687b11c1e3b8c71887571c260e6c798802905dd0e6e5438f351479002e281856308c2057c7d5818b2132004400583471eb90e5e514871714610dce183830d173a38745bb430b850e22ac4548ee506ca1ec47098369152602041858be086af0d947ff434d941a28a42de83dc8617121c32e42ab939643c4549428b890e44ca0e1c95321e2277a0dbc41b00fe2ddc5a18e790f5a1d5c1bb8ecd16c505c64ef89611ef22a5205dc31b083601fc5bb898b017643c452f407f80b205c4185807e816f12244b8407f863619b403f8a0d214a39e43d687b10f6639343ab8e710e3a02dc50f81b7017e13c478d8ecd0516279c51485f313f106de24482ab1fc62f345188507098e3e7a05bc07f141a39e43d68757063642940db834d12a6057c05b84f11e360e7c4f380cd01c60e4c7d08396816f01fc5068e790f5e0c8418d90a5069a254c33680bf0912399c05b81c3146101fe1a689530cda0d5c50f834f09e201fc5148fdf2272279a03fc48300fd0d5e0db834d12a61ffc400808106ae28a405f848306ca44ca1a6c34d024a02fa1a6c34d06ae2a7c50f4357836e05ac33687ff10020dd483f894301b607040668a31231e0d9423891f514510d36279831b141a429473c8e8d0f62287c7388d8d017e39e43d687090eae05641ee8ecd1e360b9c2da8a2913ce07bc044823b87260a6c11d41b793be06641b3839b077e06dc05f8357143e390c791834d146e1c54238828b06e50d5e09c8a2909060d5c09c8a2906ce3c7c3d787410cba025413d8372877f277c23b8952873f39e43d6875709e23c6c4f3829b010a046c2308499091e144451490e714610e6e4ef847b14190e5e514844b14610dce518919513f10d5e8498a3686a714cc7f14349824e1832185cefd02e10bc62be801e85df2e7c5828a94850b065c8c9417182e20a120e1c5b50b7a16fc51481c313cd0aae24486c50ec61df42428fe3145214ac3a64285942a08dc50f828505550b7619886a485570d6438d4171855614cc0b8805905ba29dc1788ba905de0d4c2ad42f185ba29dc43988710a6613c417785570ec61da418b8e4d064237145c18081175616f41378e67176e250c05f42ef8912120c23880bf17563b045db42dd8a66065416e8ba906ae38d216ec5331d9e0ad615a8b82812b036404a42b586de3aa43b1855b0aaa12245d58139017d0aae11b91b885273ca45c7424f8cca21648c542498dae1e62051c13901462a1a11bc3311551070e24584c2836b120c32e417182e206d450a8e410dfe277a0dac1c3036a118c5d441b582e239040e181b51e4e13cc54081571d6605e406980be841b11c454c41c3955206d40b883391d4e1d9470781c31c8214cc5a8812f03d706a40c98e6283870cc458d8a76836b05c44d38e4112c2060e1b78ea90ec639242648f61036905c655491b902e22e0c50a91e5134d05c60b8867500b2152c2a983db03060dcc0cf81c305260334204840f03d628c4238908715321d043b187af2072155a0f5c0cd1d4e1d8c18b91e5210e2e620c1c3730cea) (ReplayFast.packedGroup 6 0x28d2051c03b004a014c4ef90cb03b9014e01d80530d4628d411b803b142a00ec02986a3146a002c854805881230e54635405380a600ec51b800b00b217a4196832f05a6281432589f90c660e5413d8d5a80a700ec50a8a3700a602fc005805922061ebc190878080a700ec50a8053141a00ec51b8e37140a0d7c0cc800b00b20cdc38889f880a7009401d800b00b204e451484790b7a1a9473b835713cd00ee02980250076432c00580590a7a030c23e8091004a00ec061800b00b2014c05180bf21960d4c3b483210ec63934058847d050e1a64251915f0a2a28f4543818d1b7d028e02980250076432c061800b00b2028c53684f12246415a051c02500a600ec86580c30016016429e80a28187014c00580590a7a11f4765855a81233a7c536405380760cc41c980250076432c029800b00b206e404880c3017e086400580590bd200ec005832f03cd030e012803b2196041c0619003237e2f8a061c025020e002c02c80c305360a642e685fd0345030e01281070a06002c02c80c30bf2163408e8c1b03ee0804074411d810a11248a38dd28187002c02c85e9004a041c061811d1836173407482811ab1047628180851f7e112408e815d20bd086680184ca83cf016405f85fd03cd06e6196803a834717a460d8d6a81d317a456a84790c09030e24a86071ae10246325805917e229942f482d31ae5014e012803b2196002c02c830702c60dc486b832d0c96082c352854d0a06431c1c380f70d6200cc0a891c5001e0acc0d082f309ba16c402980bf018602c407481f904323f7c10f832f05a601ac2d085db0b060cac0c88dd50496157c22f893118f5014e183837105e6140c07b8e77212d00ee0d1800b00b214f4012805300761a8c0488bbb017e0d4c3b28e0f0ec6393402c80b10a7a13440d54091804a1a8c5dd800b00b211f40af84f120ae403c3b18347062e06e40e2403b801601640298bbd0bd221cc43881a3004a09940488b830cca00ec05f80b109020a1c1b5877f0dd100ee4398871004a02440058059020e137c01d4265977a2eec23e84aa837303340718fe1176d014e01281a30016016402980bf03721a8c240815f1dfa0dcc1858b9d06c239e43d78321050e128c32e8adf1f422f820dcc0530346002c02c80bf004a1a9405884810372057c4798b9f06c2387473c8b790f5e0c341908287094619745708fa117c506e68638407024e22bc0cb853d0bd23e5c0d6405380a6002c02c82250d4619b41b28ee50f563b8c87c833b1669014e01281a3001601640dc88f3115e22b45cf8ee51c3a1ec45bc8e7100a61394281905717e1090e2b585c6839f01e41868e0683730c1c1ba894321ae006488786a48347002c02c81b9017e068c53b81cf0d462eec7a986d4839f13145de41a3801601640dc80bf0346170454a86a315263bec36a41a38372002c0d18058837300940dc86a30016016429e81cf14ee2eec23e855b0ec63b2415a41cf83721a8c0058059039e2a4c112cee50f6239c42789056839f00940dc86a31cbe0d9c33691030f563b8c87c8b3503c22f847e4913e8373002c02c853d037229dc5de8665039d06e600580590a7a19b40dc8a950bd20e1434241b9804a002c02c8225020e0d9c33681b90b7a13d472d42259cbe19b429e8bf1039f36a42f48424837314f43368be30bd21854342410783c2099a012c107004a0f7c08380250372002c02c8225048639040668a0d1b8a0dac3d783c3064228c426f81ce844b041c0eec00b00b223cc50a41cf8f0202fa0dcc0250d46002c02c8107037202fc24089df146e17a4143864c8373041c4ef8025020e28dc005805912a606e4514849d1b9a14746d487ad0f5e1d5c3a0915d14623f447ab85b5083d06e600580590bd211e45658da8820f041c012800b00b20cbc169839319f617a42f6817a818b0dbc0624107804a1a8c08341a3839e02fa0b8c7ab0f5e1d543a0915880772e0c5d5803b176d041e0058059020e269c47989cc820f00940b8800b00b214f40dc81a3177a2e7c27c83dd02b2387473c83610b6a16fc2de8b790f561eb45708be31c1e1d5c748870907260b9c0f78107017e0a140ee41a38016016429e8665034602fc05885c1170617a42408f0d0db22edc5d58491072633da0d1c6650016016429e84df04ca2e0c5db85e90d32089478687ad034616ba132c00b00b2065c29e861d044a2e620dcc02502e20dd428c800b00b206e45de8265017e02c41578337029e2de4097839a855f17f4063917f02f5099626f8dcd17de104c5f141b982e2398c0c9800b00b219942f781b9161a3de419b8b508373002c479805882e305c44b089a7139a002c02c8615204105c6132800b02e20cdc1c581b882e305c43b68e9b16a106e602c85fd037109965de90f1152906e629e86650bd21a1467f87a304ca1b942f781b9032a29da155c0b105fd0a562f68c74804b0b740128a15052a053c5a886f707350a56847802506722ef2012c02507b6002c02c8efb20ad07760218b9f1eae3c6c6c885b5052a2b820dcc197233100968478bbb17e20ce41558365004906c673a813b9df21b7202ac1990cda0d9c22d4025939628d40a78b77027604bc5ce83751921002e02a854300160ddc01281b10a06432c2b18a87091a16f425e8a8e83630154351805506ee06c451b903f145106c6012805506ee))) (q (q (ReplayFast.packedGroup 6 0x26ac33683650d3a1eac6e3876b0016001c2ff88c508ae0a1c1ca8d56859718a42d9800a854f3c9c4cf81b7136d08fe7938e41047e0cbc52b423f865e3c9c72086431509075e321896281d308fc16582ff03ae03a45d08b45036e2e12074c0e907a6298429f8b531dca1eac7188e030c521b9c7718da30f5a1d5c0af8a6509fe0a9c487902105160e6c5b642a783c211245b28f35054d075e0eb899a85ff0b2c11f82ff2196298454b83d314dd0bfe4cd89cf07a62632165c23f1e4e2f5c5c88f2707a62d7a11fc3df0d4e0bfc11f8707061a29c41658a62861b0f8c2ec8007061a0fd2165ce1d083e29e211fc15f0a0615348a7823f04d22d1c59d86e71dca0aec3d5800b1c62001c810890116820a2c59f426982be190c5c38ee506ca1eac6e382690ed6002a134c0070bfe118448d82870cba301c5c982cb158108fe0af850308421b9c11f8b551cf21ebc1908269001613ac1e08ab9062211247d0891105162d9a134c0070bfe2444230828b09462d9c1658ab8847f057c29f866507c63d6c31486310f56002c7078ee31c62001c2ff8ea30d0a118409385e3070a065c18f81ad047e02ac1ca826903a20e4c1c5910e870b240c69c828b155a0c441c244219c3a40ac005800707a6248c143836b23cd0bfe1ef86a705fe26444bf81b71339107e31983e285ff107c4c086e7131e187420c83e3130e002c314837705fe0a2c4c2441f9c3a41744d5836b07c510664c082bb131d104e5338a731c3a295a186c50306ee230c16f836b11be29ac1868a6887eb14fc3328f5b07c61eac3198e312046296a16fc5030a860ddc461856308c20b7c54888e5061a2a2216fcf5b07c61ebc79b863306420b7c2e78e6687c714fc711423184623f82112c10904490f7e19786a687a714fc319836b1c450f0689b869e876703a45d043ad8032038c22c439f96022bcc1e08b0e87371c645b24397818e151c7c742458cde091418f43879c2646aa02cc5390a7a01621c2cb4b1f422ab21b9c46d04dd0d7e3ab83d484df16f41374357878e1c9c1ea434d868e438a186c475073d0c2e27d839d089e1a3c171426f8c321df418b8e4d04dd0bfe2ff84610a8213ec73983a30e323a7446188bd118213d42de83c71c1a0f5217cc40b08ce03b482384cf1c4a3e7c8d8873c8243194c2d8812085e7044423441d38a42074a0b6c57f02d900ae210802a8427041410942f18a7211aa100c00b143d01ce1008072803b00747e242efa1964372176c50507e908be29b822e837b153c0de41d38a3a114a0b6c49302d901260e98048826704cc79f42e78a7e0bb216fc6290c661e6c46e40138b7e004a105d0d31725027e04f91628343129c16d87188323150427d854d09521d642d9820b076a06840b381908453167411490af01d506460c886530b210b762bd85aa85a73d0c1d942b58bd22422159c64507690abe2168704829305241034299892e0a62022c541095215341d58045092e3adc04f91a88533129c8c08eb68527049c808420f841e39d2140c54f0ca60f4a0c8c5db0322160a090c5411d4616cc3ac812105f1099e23d8b5284cb3cec5a242299c76367a074c0e9177d08963678268843f02c42148fcc83af26a470e898c81bf057c7298551033e19d40eb80df0a520bc420c42198ba617ea081c4870205080618780851f5507de2fb808e83cf3cf42b141dd916e22f42748dd083af038c48c41b98a2a2a82037c16100de063a0d1cbb911862ed20b8c43f08820eb4208411d88ea3aa4324405b89c616c402d40ff89b2184a07ac66d032e39e470e87ab16de437c5ba40e99c3a2dea05fcffb097102562368094811f12347a4400983ae002400d81d1029a0b7a03fc0f501ce007a029c40b08ce14f40cb8ee50cda05c2012cf2700a6002c012807f0a06151407f80bf01d201640628a81023a1a7c14587af178a1d04289808f17a104761a383651bf62ea207fc5032112373402c8563178a125439d8bd080ff002c0298bd500fe13c482b87631c9a060c5408ee50d3e2ea41a38f1281d3150c1bb8563178a118424685bd05de2f42029cf270346002c0748b8f1366009407f8ba9023a02fc36c8bc500a6016424081dd17a2124419981b880a7002c0748b8f136600940d1811d017e1b6402941b98016053c18a8b5d0b1e32b208ec545052606e207fc00b1366065c07f853d023a02fc36c8481178a39e41ee818d0f5a16d45e88e91203e36aa0eec2870981047607f854521e2047454040ff8a8a01640ee80bf0db22f1428084971cf20f743d687af0b6a3a443a086cb0642364402e8e3301fe2f420eec54521e206e65408dcd09be2f1438b8bd08347002c4d980e9171e47945ea40e981d2002c4d98e410c762a02076c6d10da6393470791dc81d3002c0128ba901d215140058ba9032e26cc8788a8101da016429e811d017e12040c68bd11dca0d9414387af0516301c3658bc50b6a107c6d8418d8cda08a208ec4df1b9a2f442098bc481db002c4d990f11502151407680bf06ca0a2c02940ff850e030c01d8497178903b626f849b1b9a2f443038bc508da342a074c00b136603b45ea40c388ea035c30b844d01fe178c7a040a38b7a11b476683c70f120f8c18b904a80a70ddc5e2403b890e0f5439684f900ce1ab2012c6a7001700ec012805313be432c50a800b00b2028c51b86a3044a) (ReplayFast.packedGroup 6 0x409c01242338a8a15340b784a90466137c6e6919b0d221a343828ea3074e01042b48660846705bc1f084fb02d615142a68f270d221a3438285b31d46010400780150036066c15b86270812048411491630466249c48e853d0cda09160cb812f154e1b7437087131d221334823423382de0f8427d854d025e087c0b783e1045210240978f2704660ec42c1841501da46945e440ed88ea03b4148837e84673c9c13691a5178108a61da8410824313ec254854d0241087e2548f2704da2e8c1d883cf0e32160c5d2841505f22e9a10ec21d066a0bfa0ecce9103b108762a28f27066a087426f8dcd0452018c5c687171711087619a8f27043a018c48a8365043d08767938b7d06d60872114cb7d174e028c5d1421f80c6065c0978f27204e3c7c1368b8f0f562e24707829915422e2a10ec12f1e4e2df42d7804c80b7007435386a500b60874531853f061a14fc00388dd0452087c52d8719094e18a409385890f563dd2114c00711ba13ec29f8a59043e00ec52d88c314b9087602d812f1ef2409c0058dad043a0ddc8698a8d05f22a4210ec00711ca09b454441d986d6013202dc16f03b2016c02182330452002c098816f029e39045aa8375043908a67208b55000e08a44888b6706ca0a2a119c16f20122d1c1c5832f19e60d845aa405b83b205bc29f805b07b2009c1198229061908ce1198f0b001508ce2a090d302de0594197824482cb001c2a08ea30b6616742d280eb02c9016e1198e630326016c551800a80b7398c291819306ea40dc28c8e4102d605bc2d986291bb613ec29f854d0cf21e8c37281a9024e15cc32882f705fa0c1402d42338a7e0764162802715ca3c2c00586d90cca001c2ff8901120e1184119904112161e7c24682b50d090b1629f82c5061b3c2400542c582de0cbc1c58541206e16cc122c6290dce0f8a0ecc16f1ef2010c0ec82451cc6064c0fd822986ea14648698dcd02d637e40e2854d01d608a41e886510ae509160ec837704d215042ff90d308c20cbc122819700c62e5c3948b9a848b13e40978b8701da3c3a0ecc2451cc6064c0ec81fb06ea40dc28c8e4102de001c2d989230c52447a0ecc2451cc6064c0fd824506ea40dc28c816f0b6618a409784f90cb61e2c3c987031be60b140b9815303b2017403383950c422b5a122c269000e0cbc12282df92363874491426982de002c0a7870c848b0cbc1368baf00c62e4a119c4f7078e0eda074c0e91cf106de2c5823281d3162c3d6404d8dc21eb4338401d81d201340db8269003a020619d8a4e803b432c0af830d001614e416f8375060e435c00e808106762bcc1228b24861b057c27f854921e60b7c1ba830701ee435c3c2833b10750b7e865833b05972c3c0cb839e84eb3b74772426981d2013435541b781d201340db897a83f72a9400541b79e4e0cec4da404d8cfa05ec02681b6823b16f427a848707220f541e3826f0e5a03e41f54053971a144c5c4404d8d46151433e817b1e4e013452b833514e6065c77287ab0f5a383c6e387570ed62a047668a7b1b9a23847938e75053229f2026c67d02f60cd402680250d4615147938053023a0d9477287ab1b8e1dac5ad84df0a2607ea08ec5391e4e2d2408e8245826e08c631b81f38b7a39fa029c5030ac63c9c0f983651dca014c3d58dc70ed62d64844849703f724141458b5683e73c9c8158b48809b19f40bd83350a8a1a8c118815f0a8a43cc281856308c21a8c33e8f2703f6013408e819706ca3b9469c87ab1c1e07cc28988c3178244a429e8127035a137c058892483e72f0c7ef8acc823b2e9c2898ba2809b140c2b184611e4e01348448dcd1746014c5e0404d85c23c9c13481970cda0d9477280530f561ebc77186fb06420914026892506ee249a026cd39050e035c3158e67023a09d402685bb0be212d40f94269923a2e8c14380d706ee3f7c5d28ac30b7e10020fdc15f21e6140c1ec84f50b7a07ec4619129027e2aac26f815f10d2219c48e807f069a0a2a118c15f21e6140c2b1854d1e4e34341bc914f061a033422b903700fe07ec1188b5b171a38745d342319e4e08845be8ba306d60ddc1e18ba483f713d42de904115560f545d341b78d463c9c4c18335133e19b41b28ee50f561eb46e387570ed626cc76689ad0a2646341bb89b1117626bc06b823081d33c9c0748071008614fc0db897b149e432c0af8b0f032e0e7c1ba83071cc60fa481b8519038a37e416f41b781d2010c0fd81b704d22904375841e84d33c9c038802700860b2c134800b09d2374437382bb15cd09a679380710596009c003826911da1b9c14542699e4e01c41658043070a3874134438587a62bda0dbc96f036e25aa0fdcf2700e20e14865802714820f6427a866503f60fea1c2c95712d6107c720836b12d90d2627f81630ae239f4328862305ed0c7e27a85bd07f50c36793886710ba387442542ff9e4e104a11fd02b001503a6074823f0d490b7e18390d702c60a9c005801d06923bba153c4ff1a66471a11fc23f054e0bfc35390c70596049c52a8a6312820d94005800705be0fd217fc6a70596190c53c866d06ca1a6c3d58dc70ed6002c00385ff11ca11841458d3915123f7c51f42cb860e058c1ba840707060072153c23f1e4e0a9c4c189591302263c73183650a3e066c20c82cb07c50a9e11f82a703ae05ac1ba81c50c86)) (q (ReplayFast.packedGroup 6 0x107c040c331008500a6023801d002a00a40058081013e1e344c68b53060e0d9c15d910316f61eac3d687af0f62371c39687411c260da448781e116ca02545b9919516da11147dd409f8102011c014800b003a00543c680bc8053011c00e80150102027c0148307016100a604f80b1017e2d4c19d836722061eac7718e311c1e0b84258802916f502fe19d80b109fe02fc0f090d91e02049c0628f230eea1e245f28f3515c503165df80ed175902fe0ca80bf06ce440c20f87b1070e251205fc921177e14fc33286330d0604843d185470dca39d45d940bd84ce2d12058c33b0bea017c20f83b2813f26a41b3898d083e0cec4e74081865e011a02fc26516f5011e355801d802a0074351804680a70db474740478cfa05ec0298f2700be020404f80ab008e1e3408640ab82f22412023c047032a3c9c0bc891d124e440c33683670a7a1eac771831d22061eb43ab87ab1c1e065472c87612311011e25481630a06153479390890bee113c3df891d22061eb43ab8ecd008e249204fc545032a3c9c04f80d916922d7479185391f4e1b740d58b5b1cea02ac0fb8b58813f03d404f8167017d027e0b1809f016243bc79383b10922441c05e8651018a21ec5d285830e3e10548b240bf832a3c9c5e080bf1745059e79384f50b7a44f40628ba481eb140c07a88c31e4e2e9c79187890dba3b3414c8bc281eb3c9c7d3892b0f121b7414c8ecd174502c60ca8f27174e02fc5e4409f9e4e00f47d38ba4810319f419a817a80d712a404f405f9e4e017c0bc88ba80bf3c9c19a899f1f4e3c8c4d887890a263b344d640538a8a06547938053167a0db40bc890507123b247478b590dba14242fb81ab087202ac0478b5a80a70364793833502f2014c0588e1d1239014e1d78f2700be10e4040806b00a503663c68024817f1ae473a406b832a3c9c03540819e4e17dc0408b89171a125c11440819e4e38747648ba30dba0a6202fc4f50b7a44f402f8b7c80d738741c48ba4808f0ec40238045808a04fc253401d802a1a9c0b38015003a002c29c806b0086009c28784e90cf2374405f8799024e39348638ebd15c901ae005850300d6431c07b812700ba02040cd902b122242240838b6f1c522d9a040d0c7024e002c29c816c80d7002c28180d901020cbc8158911168e2d54844810706da03d45b784bf16ce125423c838b072601ac6ba41a38cca3bbc2758631024e0d543808aae8103020400540d980160654040832f154a0362040c19501023cec35a8e21065e2cea00ec015000e17fc230801d0086068c0d9832f1246440c1b38d390f5a23ac3ab8fdf1d9a24d20d9c503034603dc02e81b30bfd068e00381a312220cbc16f41a38a82140c19781a281b303645a341a381b22e1c7918fa70f122e6c766820a81b306541b6847b071210e40d1401d800e0054332801d004e3cec06c90c7036e0c7c47640d98cca0c7c572401d800e0364197801d01d2240a06cc0d9218e06de093853f02db065409d81a881b317fc00384c50cca14fc0ca816d02b60db475e87ab0f6238c470986850376107c15a80d9207905b600e890082cf1a9c0b3898f02da06c60058631123d05b64c78195000e0ea445b41678d4e059c00e804282cf059c0b6800b218a1dac3a3832f1c9a440c4d5419b8a723bba0b6c007003a23120b3c4c5065e392c4d5413b8de21b72090c53f083e18cc1a3867906921e8c0938e5481db13d476840e99e46460a058c1791229020631c893900b73c1c33c401d86de107a00ac05b002a1a8c00e833b15e5011e1e78672803b016c00a86a30102007402d80150d460cec058837502d605bc28c84f9204e002c1988b0f0d22011c0538b248163016c00a86a306760cc4165401580b600747938071002a2d7c52b85450162137c6e68b5b0e2e2d5a058cf2701622d740988539066a2d240cb813b035102c627d8f27120a15140908b49032e03a459e80b103622d62058c16b09f612a42a68f2702de02c45ad803b16ae0f3c076412189f615147938e41036e2cf2041c539094a371c3aa82f108123f7200ac01d00b61aac0978f2700e2087409080150336059c7938813102a15340b784fb0632087c1d885c5093a022453e853d05f229fc1e68f4d010616d42e1816d1eb2160c33986e1082a06a40c98626843f13ec2a28a7b1d9a1d5c1ea823314fd066e0978f2711c2409c54085ff04da29ec24b849114fa0be453f401582423c9c0388015043903b61d883e10a8a17dc253871901da43d44b240ed8756125c7c040b189f6230a00ac2911e4e01c40b78319066a15142a6816f0d261a4434687050b66066c31382250a9a05bc2a285b30336189c20483e1001e0054751870500820adc00d83a309f612a40b5812f1e4e087c0cb866d01da166414084150b060ec40588245124d02c679380b104da2f02076c1970e0a0e8c79380ed12523b943d69041124a1c641388926831b119c0c640ed832e3c9c07680b104da2f2438c8bc2843f3c9c10f891c844b05ac6e6919b052e17fc0df85e104490486793812100e108ce24a85628453103c8604121843a3c9c19a823314e604840b3d027150104863368f2702de204c40a85450a9a1a4434687050b663a8c020800f002a059c09182b70242189c204822914fa091629e824484670cd4119821c816314f40588e7509023a2a119c2330523) (ReplayFast.packedGroup 6 0xcfc7938e4115060b940bc80af1259006e1488251068a1a44382854d0952151419f86751d4605bc2d981230046006c27d8e4107c20b4c793804d05ca03642f68029032229f2026c251068a1a442a68545067e19d4751816f0b66048c31384fb0eb2390405a805f005304bc79383470052013453e87571d9a1c6453d405f84960caa02cc015003a016402f40618c4e092c030405f9e4e2e44097805e80c3094419f83450cea1a443498549095209440ff8e730046096202fc1d90391016e1b6802880b309441a286930d2205bc18a85450a9a0cfc33a9027004a12a427d82d31cfa39cc2d981230c4e008c1258258807b017c530401d803a00f404e8014803b0074352403d8d56007600a803d0d46018402d8251003a02ac040800b00b2024408385fd0b72068c5b78b67016a12fc23c873b16ea125463c8fc71af9024612880c70b7217f40488251018e192c4848455016a31fa055c01d0a060ddc461807716ce1c5c5ba401d803a1e34005401d803a0206128800705a6031c2fe8080803b140c4618377211202ac00e8053927e1c5c49a401d8a06150c2b18461118602bc029828d003a10345cd40ab86ee42240ca853f0cca17ac44083b90f461b9417380ab1de2431a055c665063e245a02dc05b131e19940d88195000e0efc45b405b80b602ac005814f0c96037a055c05b04a2150400380c70bfa02fc04880ab117e23148698f991181016e0ca81fb09f6001c2a1856306ee230c23080ab003a016c4e440ab918a03b445e40618d46018407a80ab021209442fe85b90016192c0908f3714c6296c05a90db18fe296408380c6821303d411f40ab81ea140c128908906ee230c0848377001614e409b90c501563cdc0f98a88815704dc28188c300320ddc29c90cb080e08c405540f584a2001c07a80c70bfa048403b813b91ca2a342f68091815e0a34048412184a2432c1a140f5800e140c1288377118603d4084c07706c62d9c1b98b7481eb140c461837700ee03d45448717152103d628188c306ee0e0c865840701561c5c5cd8e1d177102ae5c98e1d175d01de332824911010186030800b0a72053c128864b015617f406f898f0fa21f4c4ac89870b72199431884eb07c602d486d83551e1a0d1c63f89850b6a16fc4c49037018e105c03b896681bf09442fe81371fd232d405fc5eb0bda2712055c00b0a720ddc055898f130a199431884eb0b7a0d52055c00b06ee192c0a78251026e3fa41a1839519560a3405f8e9d09ae139475680aa817f077446240ab9ba2258a030c27b000e01841288951018e0e4c1ca8c6481030e541044061800e13ec030898f116e19941bb88c3130a04744c4406184a213ec0eb8377118605947ec91131fb61d2430083951a2500f600a80610d4e020405f8059004a05e40ca8f27018a037c0558b59051a17b401e8e7509022d6c37186cb0e6e0c8483786ef07fa01746818b5681bf03140ca81370ba102fe0bc80be81b31a44349875918fe316c1608c70817f065479380c5017e02ac5ac828d0bda00f473a848116b61b8c3658737064241bc21383fd00ba16d41f29166817f031412880c705a60cfc3488693016330ec62985c905820c9462140818102065401285391e4e036405580af027606aa040d19b0d4e13ec040825109f61534793833f0cea0e5c05880af051a088a058c09506161efc4948045124a13d42de846d07aa0f1c39683e70d22345a04ac5450d26023a029c1951d92014c36e85092325020679388bb051a020202dc63300b60b9a030c0151e4e025428180b101be15142b1802508c203d40308a5714fa04dc2758637016a06bc2f68d8a80c3005404a80f501be01840af8e530a8a140c2b1854d04a20cfc3468e411232067c6ca810f021202fc6c2803f22361b0a030c251018e0314030410d832e0632030c5450a06158c128833f0d1a1a4c789891906460a8403081bd17fa2fcc12b8bf4818b3c9c06240f581be140c79383771186027c844850311863c9c1bb80bd015e0186128833f0d263c4c48c83230c0e0a840308c7d18da095c63140df84a20d12062c0af016a249a058c50304a23c9c25485410d4e02c4844845122c2463404f815f21e60b5409f80df067d02c6353825105a617fc79380b1018e031452b88e114fa02bc29e85ed11c20a342a682510d221a4c751870518fe31ac62d83a305820a8c39c8c7118ea16f41848181058e29ec31283ef1bc1031612880c70d4e0b4c15080bf84a20cfc3498f130646096a058c5030d4e17fc1288f2706ee230c058809e817b24a438b8924816312a419f8691055e430a04fca7f0e2e29ea04acf2712ba260c04a902b1365025635385451e4e17fc230809509be466c6e689b1135e26b4205915681030ddc46180811359025679388bb051a02bc128809f067e1a343488693033e390404a8315052a26ba04fc4fb0a8a153435d83970d1616ca04ac4a908361664840808186e626c200ec19501aa03cc36286c70776383c2839192802b005431d801c808f0dbc014c157032a3fc4700401d808e007400a802915e625ec0408b0f0596440c0b187ab0f5a371c3ab876b001613fc72588fd027211245928f35050502065798095013e04e459284f51da2020204fc095060e2bcc0ca88fd154a002c1988af3008618cc33c81210f46151c3728e75165902565798b0106da)))) (q (q (q (ReplayFast.packedGroup 6 0x1a4c01782d1059e3a8c012805903020cf4199807105a20b3c7518025059a1534014830111d20a8c5ff820904c6031c2eb85dd06ee172c689402980e214e4014813100c900a60148bf90bba325a032c8bb13260dec142405980e214e4275806500b20ddc06381dd1ec604c44708c3714f90196181830f00ca44f423d85bf157901965338a3b0cda0d8489c402f814e00bc02fc2171e4e1a9c34a83331b9a017c5d184df1d9a0d7c5d3405989d601647b1913f1359016627581970636257453d81310cda0a7c20e8ecd021201643c5402f814e3c9c2a6810509f6150401786a70d1a0ccc19e8f8f123a1be4038402f863604142a084fb096206340538f270a9a195c01786930d1a0cf48088f8f00e20b5c12c8dd70c4e0294123402f832e0c6c4978341136e094460a806500ce2b3c5e381df06ee434c65e8bcf17a600bc1074105842e04120a1c19503561b743708933062e1d5c221865f1d9a2e9c2da8dab1745041601280a71e4e06cc349868d0d2a0ccc19e891d00e2050c4cf81310209085e0538f27036607de19e81f683bb22ec4ae81618d720a120a1c54d0a061cac0c3818f02860b5c26d81611f0a09646eb80cb215506ce05386a6831b029c28d416f82f22762053c38b06720cb419b83950726029c22880070016129427580fb02de201450b81b312aa06344f080db03ba082e04083c8831b055c89e91030b6a16f43d68a2b031a1c9a0b7c0fb08a2001c0058539066e05ec1968339041605bc0988f631ee218a400482170433467453c4217866e0cb419c80db03ba17f400282790d0d082e19b832d0672082c4d59089020e061c5da87d7175d082e8ce817a836705ec84481810366061c2fe82d721461aba07dc007015705b400540a7866e0e2c1ca8393015605ec19c80a703c62362053c33702f60cb419c80fb041613ec2a080a703f5082e19b832d0672002c098810503f74674491410582de02bc622801d191d03ee19b817b067203ec32b81e3118903ee1968339001613ac07d8923118a06040c388e505ae44f42da85bf0cce23aa07dc33701f3078c0bd40ab866e0cb419c810501f20cdc196833902da002c04880ab119e23242f583651abd02ae19c833702da002c048832d01f617ac88b40918bfa02ac16d809081f7150427d84a909f215344f7802707b216f403383dd227a30bc4f689d10af605ac2d540f99e1601dc00540a7a0ca305407d80f9188a0ba464340778bfe07ec03b84f9004e029c47841fb841609f2082c337067204140fd81ff929222cc2f5828d1a9e17f479083770b1a253c6a64105866e0cb419c81fb0a7e041400581ff00ee22d20ffc5ff041607fc4b7420b8bd60a340578d4f18ca10dc2fe41ff84ea009a074c1950cca03a445c83bf12dd07ee0c38127028e3dcc00541f7a33a01c20f9c2930049077624d91c083630a340d841d9890e019c61641d7826241ac76a41c9854631aa04bc097053906de18782a28367140c84641b180ce009a058c0b3016106be23a86888347284438b8a12833f12042f6842e83372f745b3900117c506461b3891c831b0f1481241818a0606241678faa82ef0094100416d8a6e041631884eb07e1013e082804e801b00347b441678aa227c20b2c165141e0d74505412386b2048a0b2c34b06a228220b1ca0f21e225320a6c14708d104ee1ad812386ca283a090c8d101aa2872084c10914ea0d3c53e410986b60d9c5d24081810205ec2f68a2e810317ac331404d84a2020402640c9976a0d9c5464005800e0cb412882d7000a073c87182790192096a002d03704a2053410b8005048e096a05ac0af016a24ea07ac251018e17f409d40ed85b20b5c8a640df92c626fc4e491a306ad03664b189ab032a440c336836721c1005e281801711860062048c0910e09005e281910f21c6230c00b40bf918a258c4d5828d06ce46ba055d0b3012310cc2ff40838bbe19ea040c32d04f1018633283f680bf05e4539405b82f22a1202cc1310a72383c2cb8082809b1b2434b82530d5100f65d18ba7051a09ba01cc525087e10ec2908f848053000464a40238cda437c3d59102803b1aec3a2401b8a06057c0c54015803a0054793801b004602745af8251013a0cfc79380291c8218ec52b4029813a3c9c3498251067e19d42a2816f167a0c540148025029e04c46578bfb00b617b452b8b59033e16645ad80a316ae373424b890508ea32b2014c09d02de0c543488251067e19d42a2854d09f63a8c2d9812300c1008e00e8015004609441a28395001604c40b7814f04f63232011c01504a20d0c0118e41003600740148a6102ae06547968b7a8047006c00a8023007a00a6128804d0689008e00a801b00462d14128834507160e4c327402384a20d141a18ead09ae0e2c81d8551072a150400382d305d200e200dc0150036027400d8393002a09441a18029003a006c011837119e609441a18e411ef20dbc54b402380b2002c0b78022807312a412884ad04120c9c2ca82188053005400d809d002a007400d8029025e00e47bc84f9174205dc54b4039802a09441a1801b003a04bc0b783932066419464783a1029632f401c825f188900a601486a300b30944026c34307260b4c254854d04a2419465e825304c2097c66a8cfb188a0ca419384310bf900a604e82688047053c2cf401b803a005402c801b04a2) (ReplayFast.packedGroup 6 0xcdc19680110d460e4c1c5801702f602fc832828d124643c44724017866e0cb400886a307260e540b6800b00ee0112008c6a307260e2c0148553002e004400a820b065e00640298f330036057c87190370a3e00cc0a890d3071a0a9a029c05313c228bc46c8a17220612041b387ad1aba1d5c2488ecd1455014e055854121a61c3c81f8a1113b628941b3809880330064029808300361b6c88740538a0615042ff87a9093e0fe41f9808b00ea014a041c00b015628cc4f08a2f142e008e0cc802280a7153438290b31fb206140bf813f225a07e417d401f810233ea008c0170d460e4c1ca838b00520cb419b85fd018e004402991c30016007c0af86ed04aa05b4021405387b2434c24880270a3a09547e886091b5d007e06386a30bfa470c3cb800b02da05ec02991a10102358a008c3930716006400f8f33221e438c0ce801101d5007e00b8337018e1a8c2fe832d07260e541c58029003e18442ff822b001605b40bd80530d5e285c1b389e0803f005c19b80c70d4617f41968393072a0e2c2af849f07b2009c00f8053010228bc46c80b318e9014e05480b501ea248c1b38c72803f0cdc06385fd01f203b405540178a061a8c1c9838b0aa6150c1bb88c3002e158c230801f002a014c041832f0346024450189db11a6289c1b380d51fee131c47d409189ea1c5c2de913d13b9020e281856308c2014c04185eb01222354513828d051d024638b8f7511a61ebc19081ae8107009c38b89f680a728ac38b8a32803f140c2a18563118600641ca839306ee1a8c014854d065a0cdc029800b09521ea43cd82b1028e02447ea862905b218fc028815d2166451400f8435085a03a40bd86a10106032a074c0e901f317ac89a40e9804e1c5c2de89f705ea2c2a029c3370a060e4c46183770d4605b40bd81e300a5011e0129011024e011a052c0a5035500262b785810c8e002206fc9c5135604344e4405592c626ac06f91a3081e0152052c1a50a7207ca051d19d133d018e19e854d09f640447c782d70542082200ec2a1003901160748957233a256a00ec28d015e323400e8c40807306444704029814a3c9c01c8045129a00a435386910d261a3434a8063066a03dc0bc8dcd13b2286472084df1416028c50e40f780e228042a688d1016213ec17185ff1d463e3c020859d21f6189c2168a1b03a602cc2f68c7c816325340bb80b10a1204ca031c94d09f2283c33680631b9a2864091829e80c725345008a0f00c6282c0b189d902d619b405884a909f60b8c2ff8ea30b66010487d8771037e06f471d40b181f205da022cf27007200a405280f70d221a4c34686950a0628042a6810711a204241008ea31e9e011450d806b020a0cd403882d30161041608385030ac6283c03f810513b104262818a010c6e3ba407c87890a123dc409383130312061c18489d91d92282a083c5030ac6373424a805880ff286c5008a0f0cda03e4100814508c2234403f851323d6287203fc15f0fe61fdc50c849f09ea01fc1a6829e808b140c3f987f7008a230c02c410582f2440c3d687af20821d0450c83770a26286c50e81211fc103e62758637203503de01c86a6814b00a402fc553002900e6014855307261a8c00a8039000e002c325805f012f053c033c16d140e161c4aa405f800e002c8448107030e049c7b98a07145e38b40cd403980521a8c1c98395071600e42a98015012e019c81b805f014a0cbc75680a709ae13e407c816d0016150410886b680bf2364465805f116502962a980150072025c0338cf3014a0d9450b40a5a06e154c00a816d001613ec2a086b70c52017c1b2894a80cf27844e98067128d025e04b832f014e13e405288d91196232476f8680814f07fc4aa40a5a0ca06c460a409799e60d9c50b89ff1296019e319805f89f2407201cc553002a140c7d580f7031e055401c832f00be27844e988c713a217ac319828d1aa6353c889856c80bf154c00a85031f5603dc0c7815500720cbc02f88d911962334464900b0d01017e67981e30a5d00e601c89d714120db46794039805e274c7f689d4805f0d9c67940299e4e029c0c6802914461a4c34a8333005e00e40b189d909be373402cca1d0e2e286201cc18102dd00be19e88d1005e0804808872f024e0b3c4a6805f00ca068450c402f867a01c44688333141e1294275802f129a00e402c83011806279202cca0f0cda282c0b281591cf20f7414f87ad0f5e16d450c8727064214041e2840507fe125c50d40398666058c4ec894d09d612c425288d1141e19b419e80710fe61fdc2a68059043605ac03280671432140424b80a5007204140958097012a45dc7d78db2812f13ac14687f30fe21fd450e84750c16406c6b38c2d0b6a16ec2db862d0bca025c2ea410580e2234414682a1194d00e62778038814b12bc35d83cf02e1019e0ec811d091a2872032c8d100e2286c06380b30529017e24385bd00ce1af47664059941e19b4505816502b239e41ee829f0f5a16d42df8a190e121c9c4f285010c820f140f78405080608e424b8fb8805f2344507866d0302276409d913d053e16d450c8dab08722872014c0a700be3c9c05381b3067a01c4199802f05a20b3c75180250a7213ac014891d015e01640c0899f026206940eb86e102b23a445be815306022b0a02cc91d028629ca014cf27014e06cc19e86950d1a)) (q (ReplayFast.packedGroup 6 0xdf47a44005800a1aaa00dc00500120ce4355401984a212b41268208802f09cc34e400184a20002009cecb1b25000637680008023394c1d68eea801b0dd418181cf0de9002635280059e4e006c00880050052017401a8013129a276451184f90d2a002426f8dcd143a007c50c40098026001401a8a230d2a1a34349869100222534014805d0a9a002400684fb05c63a8c09381110e320fe40358019066a05cc50786d11c9a048c78f400d81622802004c005002600d451186950d1a1a4c34880110052153419e800d09f60b8c8088397059e0b5c00481a107f20062004c2a1001100360098005006a288c1998a0f0cda0cf403888d10d2a1a4c00880290402003400b8a1b018e006405985ed0a6a12447868a1c802f00140098029006a288c34a88d106660cf4038828d141e19b43468693092e005c50e86990f5e1d04365832101850036100807111a2003450c8d3f023a28740478a1b0f2e02cc2f684a08027154c00a8005003a004c34a8333067a00846e684df00e246745d38ba304f60dca010c013000a006c19981f714e5007e2de846d0385007600e8013067a1a3434a800500e21a4c031401d800a004c19e8071066600748ce891c803b004c00f833d004a04c400280710022007200fc035002200144db8333067a028c038401b82320044002801b129a00a402e86a702c61a44349868d0d2a0ccc19a80f70f0e16fc2de89e50112286200dc00502f200143538553002a0cf40388333032a0044014805d003e055c00d8046803f154c00a81951176267c0578f230dba029200dc4ed03d204c40ba4017891a005a008cf27002200142a9801b003e1a5400a8106803f006c8448029010a0044002805f144628044f290ed1435006e00880050052154c00986910d261a5400a88d10036286c00f833500e2031c89382a3045a019200fca0f0cda286c50085030ac6007c2898a1909ea16f4716913d04022764751813f00fd007e4688a1b0902127c80b808b0efa128c4f2401b800a00442a980150a06230c1bb805880233c9c00840179f16153420780950876084c060809b01fe0082009c0050d4d004601a8503000a00a40088085010e05e48a1801314461fcc3fb89d90d2a079a009c0292112007c0438797010a140c002802500261a4c34a833d02fa158c22881170226125404f8f3d03a2075412d4013810e02142e6888b1112016c5e38bcf1e7a4522008c035000a00a40088a2311a21a4c199833d0e5e01c410080131436031c05985ed003244942ae82a318ee022c1d28a188027283c33688d10a061a643d783210e821eb439688c306ee28741618a188023140c002802900ba1a9c34886930d2a0ccc19e872f00e20094008815f0062158c2308013018a157400b89270f821efc2f680730065005e038853908c2004c062815f0a060a3400d8127002e01c44338869174a01cc2f682a32249005e0cb80170359006e00d81b70965005e36e86e31c9a1b2c78f8ae901f9004e28188c306ee02f41bb85031186467401e40118d4e00dc03880c50e5e00940098039124e005c4708f1f0bda008c3d589290e6a144c37780108027031c03880c50e5e009429c805d199e0a8c0458012806f1a9c39780250a7200dc0384013815e0a340098a7317460654243827f0149004e057828d050a1b743718f230d96040c00940378a06158c461837708c202f404f8161007900d6002851a806723a40e4401fa112021c0a64019943601c40cf88d0802f3c9c48e40139e4e29ea008cf27124900263d484a90126023403d805105b9001635183930052154c00880070016001400a800902da281c51790d11c5a467c4aa40098c96422404b4005866e0cb4008800700161144351838b00520014275801f100a285c0bd80090bfa0204009808900fa27a406d85bf227a2782009c79723423412004c805002e27840cc82ac800b0cdc1968011000e002c22886a307260e541c58029003217f400f817b002600148ce89ab1ec629e2002c00700120cdc0bd800b0a720cb426f80db000a037c01a81310099004e0428079010e17341de8013006600dc44f910f019100de2f687251afe0e9456b40339af235542f6828915b5007e07d80108033001c00584a508a2126c8448e9d06ee002400b801902f6007c7b18218803f139426980d900aa0a9488e401989ca14e4785863100c20f8c2de914112bd005e74e84d70936150c26f81cb01b60704027803701dd004635183930052154c0088017002a0064197801f0066002c32580968067153425482f309f615042ff87a921a60fe438290b322264464330401f86ee044400f83770a8613ec1038ea3216615cc461808d1fb20f5c30f86768033154c00b801500221a8c1c983950052082c1bb80930222006400fc00b0c96019a00cc4fb040e0b4c7518fdb00f5005e19b80190d4617f41c9801f066e006406386a30bfa0e4c1ca801702f602d40548c7522f224ea00bc017066e006406386a30bfa00441c98395071600a40b6800b09f6150407687a901f2009c1ec809300f63e548a2914b0159005e19b80190d4617f41c98017003d006619b832d00221a8c1c9839500520ddc00c800b06ee05b40bd8033014e2364515828d090e00ec6a5848d146500ce0068d3f015207ea00cc0930a9a12a427d82b30292023402885ab00f60b6416b8ea2802f) (ReplayFast.packedGroup 6 0x234a00fcaa90046002c2968003046e007c1e587ee803f2aa4011800b16261d8c7268375206e05ac6fc802121ae000c11b860d0036049c6c3801e802f0d943368241002d0086010837500360fa2011c16b0562008a010caa9046e0084004838b013a27bc01789d080430024554809d1e39007e77289fe80130cec004401989e2413c2848e5a80270dac244900e8023004c00584e70a661564554867d003600440ca80188023139c29985590eca371c3b584890ed20c8470787631c9a003c406880b00420a1c73380d1019e1a6437e85b70a2a19ac334801080331b043b140118c2e18642c2875b00221c8425b802b034d004e00580290032004c0078dc911b900660058013001640ac014802d003e0cc4007800b006214cc79b80251c1200640f08a410bd608ba018cdc9001e256401e8a52805b007c198802d0272007c19780290016139c00785331e6e00c409b84b91b8e1d946e88555151100c6007853314c629046378a58805b007c1988029003e002c0078f3708ca25644b180370e960cbc3cf868112ad00a600f855306661a92012d02b14c5007e00580131dfa002c007801b2056295200cd02b14b100460968134801f46e4001c003071e007c00783110021000e00f815f00060714066802504ee006402e80290d961da474c4019803e003c1888f3303260062012c01f02be37e481b800f06223e84001855300360094093818b09fe4514352800b0c1a0cec04e81371055009600f8f330326009200cc01f02be14cc0c7818709ca049c834400f8726003a008d1110005003e0078003071e4442007c011003e057c2a885531e66148c00d8019001e0e54352809d06760a0c0f29120801f003c2e640198036007c0af8df9206e432c2a9818f030e372c27f85cd02a2417c01f839500324484352833b050500a62448100804b14cc7088352801f37942d482ec8007007c86580110036000c554833b013a00944764003803e0eb40af8e5300362aa4008802906223e84042829b1f7e36dc00181fd007e07c42b3833b03d9000e001800f006100a67348393003e057c016802902160e3c0e24029803e057c0c784ff0036061c8db802d07da173400890cb0a6600a41a3803b00720a0a01dc04102a2003c01d4041800600ee0fa82048053057c0c3818f09fe1b6c86583ed0b9a0eb47999037038a012406d851f0a4e417c071810f008210f43038bd9008e080c014402d803e0fb42e6801b0022432c016909503ca01b411a8635007309ec8ce81b5158900b600f83ed0b9a006c5548011030e46dc1c58049013a08d2014c3cb157500964788e1d11dd004600f8011057e154c352804d0047057c1ba81c521960c1c81b826b00ae146486b8e631e0243cc050839d0d2200b2008c01f02be0dd40e280cd0a3240dc18390d71cc6432c29985530d4a19f400d826b00ae00440118f0121e602841cc87b50041008e299801f0036002c6c987651c1e008c09381ea8047057c1ba81c521960c1c81b8df921ae062c88e82bd0afe18341774011801a432c8f88902801b0dd481b830721ae432c0af83ed001a004401483e9022a063c0c3803f0536447411e82430579007e2a986ab046e00e4554801f09e600942998ea70eca1d9c3ab8e91004604bc2ba8f0f1226239c6cc800b04ba18a45bf871909fa2e0417183a308fe3e2201cc01f007214cc0978ea70eca383c0f540399c82008e011801f1552006c753876906421d9470787631c9a19f4244803b00723b944238845008900e601d84891d4e1da419087631c9a19f409482871dca399c42388450b6e16ec34c8021009619ac33480cf0baa00e201dc4891d4e1da4190876f0d9a1d947078533050a02bc14680f30076033406b8b4b1fce2d32011c01f15523a9c3b18e4d004a006c1988022808b1a640dc804a80473b94481401f808a0cc400f40219d321da4190876f0d9a1d8c7268489050e03cc155804a803f00840278df5003d008602880451d321da419087631c9a00940e380cd09e21f943f188c5004612241558021009501466fa804f8036263c1c08e98803f009400f40459dfa01140128e990ec6393445c9169009d012e73382870b7616dc0258698809f3a643b28e0f0a6607340d489a3024e3aec25389a0808b0114026cdc90015011600d8efd130100de299855300160f6c01b861a804b46e400d8aa900a60094198804501c63a9c3b18e4d009a39ac34f81550b3501163038ea70ece1d5c3b28e0f0ec639342798533009a04bc64b82b90cb61a6467885150ec1009655483310036014c1d68533009e038c0128ee5032e0d9433687ab1aca01143a983cd082e117428e85210812149c20a8755037e180c25284d709c215dc2d3800b02ce1ea47a6404f8036014c2998051004a3874027899680a7390483f8943019a014c3038ea70ec63934299820d1dca3a0467e8305158d014e4a18607155239041ba809d067608844b7405193022624027c4710795013675387631c9a37147f7404786d63582022c985132a38744d0403d9d4e1d9c7488fac8073362483880388077047c8389196807311fc837403789623fa201ac01b002900ce39786f2806303c40a5402986ea1bd2012c99109e20dac807847108fa120c4d289a31d822682011c2871189007e299801f1339008629980af09120baa00fc1db11890076207848b1b66))) (q (q (ReplayFast.packedGroup 4 0x27b4278800b002a2744006c0110016003405c401589e238142858d910f261c2c78d8f570c82017414185b503de08ea009d1b9000f27ec0038f4702f50046005847108fa120c4fb89f51d8227ca006c53121fd002e00889fb09e2232400589f508fe41643b18e4d001a01c40008dc513d9002e005800d802247b2005c01513e600444fd8013008614c4006848b1b6601c400089ed09e223243f687eb091241243b38769050e02dc3ab832113a2391c78d861901ca039c4f582830b6a0504261800b1ea22522009c01113f601c400089ed09e20034464854b003a1a3c38c800b0a5a004a00ac01113f601c400089ed11923a4c4a48b1913a2432c4f78361051500460bd8665000e009c80c82c8801b27dc46480d7001a27ec2398a99042900360bd8665004e04744644007800600340038226801b00342a9801b002a2322006c027090e16f405d817a8017002c03840038016089a000c3931552027400480010006274411b89ef0042208c296800b21e21c7c4a480d300d22322001c021000200442998009046e1bac1548a4520b63c5c3b1896f0de201a4478400195520dd40b58003046e093c00481c5019a003400f800113de252409288c8800309ec00b88cf0002195200bc27b002d007e004809d017100360108fdf001a000c00f84890906) (ReplayFast.packedGroup 2 0xc14185bf1e36396c00c87890a2a11c423e8483126606ec4fb89f5169e27ca001c013000200444a484f100160a6c1888701010a049c1278043002a27ac0b4800309fe00cc03781fc802b002c04280130e020a6c3f687eb039e159409e80030a5a403c2308471023603744fb400d89e20032008c0130002)) (q (ReplayFast.packedGroup 1 0x3c9c038800f0002001c5218a41001638741988a44801737d402140078306000e001800701c22742003c36f0007001c009800109e227b400689d102b6) (ReplayFast.packedGroup 0 0x2839320ca002413d8001006a000a000c01b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26154 : (runProg 6 (evenMask 217) (s26154,get4 s26154 0) p26154).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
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
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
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
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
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
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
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
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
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
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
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
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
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
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h28 h56 h60 h63 h64 h78 h80 h87 h94 h120 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u63 (R u56 (R u23 Z2796 23) 56) 63)
  have u59 := (R u63 (R u60 (R u43 Z3005 43) 60) 63)
  have good : Claims4 f s26154 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4168 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z990,(R Z5117 u78 78),Z990,Z990⟩,⟨Z1886,(R (R (R Z6253 u16 16) u28 28) u80 80),Z1886,Z1886⟩,(R (R Z2834 u120 120) u127 127)⟩,⟨⟨Z182,Z4563,Z182,Z182⟩,⟨(R u56 (R u23 Z1208 23) 56),Z5271,(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨(R u56 Z2065 56),(R (R Z7053 u16 16) u80 80),(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R Z378 u16 16),Z4826,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1441,Z5449,Z1441,Z1441⟩,⟨(R u107 Z2273 107),(R (R (R Z7374 u16 16) u55 55) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3560⟩,⟨⟨Z594,Z4980,Z594,Z594⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z5655,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2519 113),(R Z7837 u55 55),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3828⟩⟩,⟨⟨⟨Z35,Z4248,Z35,Z35⟩,⟨Z1026,(R Z5152 u78 78),Z1026,Z1026⟩,⟨Z1962,Z6794,Z1962,Z1962⟩,(R u113 Z2924 113)⟩,⟨⟨(R u65 Z231 65),Z4644,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1251 u87 87) u120 120),Z5318,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R Z2099 u120 120),Z7215,(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u63 (R (R (R Z3237 u47 47) u55 55) u59 59) 63)⟩,⟨⟨(R u65 Z434 65),Z4854,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 Z1493 94),Z5474,(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u109 Z2322 109),(R Z7413 u28 28),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3632⟩,⟨⟨(R u109 Z663 109),Z5003,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5700,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2574,Z3877⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4363,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 Z1044 23),Z5209,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1993,(R (R Z6920 u16 16) u80 80),Z1993,Z1993⟩,Z2989⟩,⟨⟨(R Z294 u78 78),Z4744,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1316,Z5361,Z1316,Z1316⟩,⟨Z2204,(R (R Z7300 u16 16) u80 80),Z2204,Z2204⟩,Z3339⟩,⟨⟨Z495,Z4889,Z495,Z495⟩,⟨(R u94 (R Z1569 u78 78) 94),Z5590,(R u94 (R Z1569 u78 78) 94),(R u94 (R Z1569 u78 78) 94)⟩,⟨(R u109 Z2356 109),(R Z7558 u55 55),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3684⟩,⟨⟨(R Z773 u80 80),Z5029,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1781,Z5753,Z1781,Z1781⟩,(R u60 Z2648 60),Z4012⟩⟩,⟨⟨⟨Z150,Z4492,Z150,Z150⟩,⟨Z1108,Z5242,Z1108,Z1108⟩,⟨Z2049,Z6967,Z2049,Z2049⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩,⟨⟨Z333,Z4774,Z333,Z333⟩,⟨Z1360,Z5406,Z1360,Z1360⟩,⟨(R u107 Z2240 107),(R (R (R Z7333 u16 16) u28 28) u80 80),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3454⟩,⟨⟨(R u107 Z547 107),Z4931,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u63 Z1585 63),Z5617,(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u128 Z2478 128),(R (R Z7745 u28 28) u55 55),(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3756⟩,⟨⟨Z921,(R Z5071 u78 78),Z921,Z921⟩,⟨Z1849,Z5802,Z1849,Z1849⟩,(R u113 Z2726 113),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4192,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z996,(R Z5127 u78 78),Z996,Z996⟩,⟨Z1890,(R (R Z6715 u16 16) u80 80),Z1890,Z1890⟩,(R (R (R Z2838 u87 87) u120 120) u127 127)⟩,⟨⟨Z186,Z4582,Z186,Z186⟩,⟨(R u56 Z1214 56),Z5283,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u56 Z2069 56),(R (R (R Z7065 u16 16) u55 55) u80 80),(R u56 Z2069 56),(R u56 Z2069 56)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z383,Z4830,Z383,Z383⟩,⟨Z1447,Z5456,Z1447,Z1447⟩,⟨(R u45 Z2300 45),(R (R Z7384 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3575⟩,⟨⟨(R Z613 u80 80),Z4984,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u94 Z1653 94),Z5663,(R u94 Z1653 94),(R u94 Z1653 94)⟩,(R u49 Z2528 49),Z3858⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4296,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1030,(R Z5159 u78 78),Z1030,Z1030⟩,⟨Z1967,(R Z6819 u28 28),Z1967,Z1967⟩,Z2946⟩,⟨⟨Z244,Z4674,Z244,Z244⟩,⟨Z1270,Z5322,Z1270,Z1270⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7234,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩,⟨⟨Z460,Z4861,Z460,Z460⟩,⟨(R u94 Z1501 94),Z5481,(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u109 Z2328 109),Z7430,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3652⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z5007,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1755,Z5711,Z1755,Z1755⟩,(R u113 Z2603 113),Z3881⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4428,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1090 u87 87),Z5213,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R (R Z2017 u47 47) u55 55),(R (R Z6925 u16 16) u80 80),(R (R Z2017 u47 47) u55 55),(R (R Z2017 u47 47) u55 55)⟩,(R Z2994 u124 124)⟩,⟨⟨(R Z298 u78 78),(R Z4753 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u94 Z1338 94),Z5368,(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨(R u43 Z2214 43),(R (R Z7307 u16 16) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3394⟩,⟨⟨Z505,(R Z4906 u78 78),Z505,Z505⟩,⟨Z1573,Z5598,Z1573,Z1573⟩,⟨(R u109 Z2361 109),(R Z7644 u28 28),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3708⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5040,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u43 Z1792 43),Z5761,(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R (R Z2676 u120 120) u124 124),Z4032⟩⟩,⟨⟨⟨Z161,Z4516,Z161,Z161⟩,⟨Z1144,Z5249,Z1144,Z1144⟩,⟨Z2053,Z6976,Z2053,Z2053⟩,(R u63 (R u45 Z3117 45) 63)⟩,⟨⟨(R Z347 u87 87),Z4789,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1388,Z5433,Z1388,Z1388⟩,⟨(R u43 Z2244 43),(R (R Z7338 u16 16) u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3460⟩,⟨⟨(R u107 Z556 107),Z4942,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u23 Z1589 23),Z5625,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u113 Z2507 113),(R (R Z7756 u28 28) u55 55),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3761⟩,⟨⟨Z932,(R Z5086 u78 78),Z932,Z932⟩,⟨Z1859,Z5821,Z1859,Z1859⟩,(R u56 Z2748 56),(R Z4124 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4212,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1005,(R Z5139 u78 78),Z1005,Z1005⟩,⟨(R u109 Z1924 109),(R (R Z6766 u16 16) u80 80),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u56 Z2856 56)⟩,⟨⟨Z191,Z4600,Z191,Z191⟩,⟨(R u56 Z1220 56),Z5296,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2080,(R (R Z7180 u16 16) u80 80),Z2080,Z2080⟩,(R u128 (R u94 Z3197 94) 128)⟩,⟨⟨Z391,Z4836,Z391,Z391⟩,⟨Z1456,Z5462,Z1456,Z1456⟩,⟨(R u45 Z2309 45),(R (R (R Z7389 u16 16) u55 55) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3596⟩,⟨⟨(R Z617 u80 80),Z4991,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u94 Z1662 94),Z5667,(R u94 Z1662 94),(R u94 Z1662 94)⟩,(R u113 Z2551 113),Z3862⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4334,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1035,(R Z5172 u78 78),Z1035,Z1035⟩,⟨Z1979,Z6874,Z1979,Z1979⟩,(R u60 Z2958 60)⟩,⟨⟨Z262,Z4704,Z262,Z262⟩,⟨Z1284,Z5344,Z1284,Z1284⟩,⟨Z2155,(R (R Z7254 u28 28) u55 55),Z2155,Z2155⟩,Z3322⟩,⟨⟨Z472,Z4868,Z472,Z472⟩,⟨(R u94 Z1549 94),Z5488,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u45 Z2332 45),Z7479,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3658⟩,⟨⟨Z724,Z5014,Z724,Z724⟩,⟨Z1771,Z5726,Z1771,Z1771⟩,(R u113 Z2616 113),Z3885⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4444,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1095,Z5220,Z1095,Z1095⟩,⟨(R (R Z2022 u47 47) u55 55),(R (R (R Z6929 u16 16) u55 55) u80 80),(R (R Z2022 u47 47) u55 55),(R (R Z2022 u47 47) u55 55)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u23 Z306 23),(R Z4758 u78 78),(R u23 Z306 23),(R u23 Z306 23)⟩,⟨(R u94 Z1346 94),Z5382,(R u94 Z1346 94),(R u94 Z1346 94)⟩,⟨(R (R (R u43 Z2225 43) u47 47) u59 59),(R (R Z7320 u16 16) u80 80),(R (R (R u43 Z2225 43) u47 47) u59 59),(R (R (R u43 Z2225 43) u47 47) u59 59)⟩,Z3432⟩,⟨⟨(R Z510 u78 78),(R Z4913 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u23 Z1577 23),Z5602,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7649 u28 28) u55 55),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3715⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5058 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1819 107),Z5768,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u49 Z2688 49),Z4070⟩⟩,⟨⟨⟨Z173,Z4530,Z173,Z173⟩,⟨(R u23 Z1162 23),Z5256,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u56 Z2057 56),Z6988,(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R u109 Z3137 109)⟩,⟨⟨(R Z352 u87 87),Z4802,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1404,Z5437,Z1404,Z1404⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R (R Z7350 u16 16) u55 55) u80 80),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3465⟩,⟨⟨Z567,Z4956,Z567,Z567⟩,⟨Z1599,Z5632,Z1599,Z1599⟩,⟨(R u113 Z2511 113),(R (R Z7763 u28 28) u55 55),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3765⟩,⟨⟨(R u23 Z941 23),(R Z5092 u78 78),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1867,Z5855,Z1867,Z1867⟩,Z2759,(R Z4149 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4224,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1018,(R Z5148 u78 78),Z1018,Z1018⟩,⟨Z1939,Z6779,Z1939,Z1939⟩,(R (R u56 (R Z2865 u55 55) 56) u64 64)⟩,⟨⟨(R u65 Z221 65),Z4626,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1241,Z5314,Z1241,Z1241⟩,⟨Z2088,Z7189,Z2088,Z2088⟩,(R (R u63 (R (R (R Z3232 u47 47) u55 55) u59 59) 63) u64 64)⟩,⟨⟨(R Z400 u80 80),Z4843,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1465 u124 124),Z5467,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2313 109),(R Z7401 u28 28),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3616⟩,⟨⟨(R u45 Z634 45),Z4996,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1678,Z5687,Z1678,Z1678⟩,(R u113 Z2555 113),Z3873⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4344,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1039,Z5193,Z1039,Z1039⟩,⟨Z1989,Z6905,Z1989,Z1989⟩,Z2965⟩,⟨⟨Z285,Z4740,Z285,Z285⟩,⟨Z1301,Z5350,Z1301,Z1301⟩,⟨Z2178,(R (R Z7294 u16 16) u80 80),Z2178,Z2178⟩,Z3327⟩,⟨⟨Z483,Z4877,Z483,Z483⟩,⟨(R u94 Z1558 94),Z5501,(R u94 Z1558 94),(R u94 Z1558 94)⟩,⟨(R u45 Z2336 45),(R Z7512 u28 28),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3677⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z5021,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1777,Z5736,Z1777,Z1777⟩,(R u60 Z2636 60),Z3976⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4464,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1101,Z5238,Z1101,Z1101⟩,⟨Z2043,(R Z6936 u28 28),Z2043,Z2043⟩,(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64)⟩,⟨⟨(R u23 Z320 23),(R Z4766 u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u94 Z1351 94),Z5391,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u107 Z2232 107),(R (R Z7326 u16 16) u80 80),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3437⟩,⟨⟨(R u43 Z522 43),Z4924,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u63 (R u23 Z1581 23) 63),Z5609,(R u63 (R u23 Z1581 23) 63),(R u63 (R u23 Z1581 23) 63)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z7678,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3724⟩,⟨⟨Z883,(R Z5063 u78 78),Z883,Z883⟩,⟨Z1837,Z5789,Z1837,Z1837⟩,(R u113 Z2718 113),Z4084⟩⟩,⟨⟨⟨Z178,Z4556,Z178,Z178⟩,⟨(R u23 Z1203 23),Z5266,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u56 Z2061 56),Z7023,(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u109 Z3151 109)⟩,⟨⟨Z359,Z4806,Z359,Z359⟩,⟨Z1410,Z5444,Z1410,Z1410⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R (R Z7357 u16 16) u28 28) u80 80),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3501⟩,⟨⟨(R Z589 u28 28),Z4960,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R (R Z1620 u87 87) u127 127),Z5641,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u113 Z2515 113),Z7808,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3810⟩,⟨⟨(R Z985 u87 87),(R Z5096 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1876,(R (R Z6170 u16 16) u80 80),Z1876,Z1876⟩,(R Z2781 u120 120),(R Z4156 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4172 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z992,(R Z5118 u78 78),Z992,Z992⟩,⟨Z1887,(R (R Z6273 u16 16) u80 80),Z1887,Z1887⟩,(R (R (R Z2835 u87 87) u120 120) u127 127)⟩,⟨⟨Z183,Z4564,Z183,Z183⟩,⟨(R u23 Z1209 23),Z5272,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u56 Z2066 56),(R (R Z7055 u16 16) u80 80),(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R Z379 u16 16),Z4827,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1442,Z5452,Z1442,Z1442⟩,⟨(R u107 Z2275 107),(R (R Z7377 u16 16) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3564⟩,⟨⟨Z605,Z4981,Z605,Z605⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5657,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u113 Z2521 113),Z3829⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4254,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1027,(R Z5155 u78 78),Z1027,Z1027⟩,⟨Z1964,(R Z6796 u28 28),Z1964,Z1964⟩,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z232 65),Z4652,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1253 u120 120),Z5319,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R Z2100 u120 120),(R Z7217 u28 28),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u128 Z3306 128)⟩,⟨⟨(R u65 Z437 65),Z4857,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 Z1494 94),Z5475,(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u109 Z2324 109),Z7419,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3639⟩,⟨⟨Z676,Z5004,Z676,Z676⟩,⟨Z1731,Z5708,Z1731,Z1731⟩,(R u49 Z2578 49),Z3878⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4364,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 Z1045 23),Z5210,(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨Z1994,(R (R Z6921 u16 16) u80 80),Z1994,Z1994⟩,Z2991⟩,⟨⟨(R Z295 u78 78),Z4745,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1317,Z5363,Z1317,Z1317⟩,⟨Z2205,(R (R Z7302 u16 16) u80 80),Z2205,Z2205⟩,Z3359⟩,⟨⟨Z499,Z4892,Z499,Z499⟩,⟨(R u94 (R Z1570 u78 78) 94),Z5592,(R u94 (R Z1570 u78 78) 94),(R u94 (R Z1570 u78 78) 94)⟩,⟨(R u109 Z2357 109),(R Z7568 u28 28),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3686⟩,⟨⟨(R Z774 u80 80),Z5030,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1782,Z5754,Z1782,Z1782⟩,Z2664,Z4024⟩⟩,⟨⟨⟨Z152,Z4496,Z152,Z152⟩,⟨Z1111,Z5245,Z1111,Z1111⟩,⟨Z2050,(R Z6968 u55 55),Z2050,Z2050⟩,Z3105⟩,⟨⟨Z335,Z4778,Z335,Z335⟩,⟨(R (R Z1382 u28 28) u59 59),Z5410,(R (R Z1382 u28 28) u59 59),(R (R Z1382 u28 28) u59 59)⟩,⟨(R u107 Z2241 107),(R (R Z7335 u16 16) u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3455⟩,⟨⟨(R u107 Z548 107),Z4935,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u23 Z1586 23),Z5619,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R Z2483 u80 80),(R Z7750 u28 28),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3758⟩,⟨⟨Z923,(R Z5073 u78 78),Z923,Z923⟩,⟨Z1850,Z5805,Z1850,Z1850⟩,Z2734,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4201,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z999,(R Z5128 u78 78),Z999,Z999⟩,⟨(R u45 Z1892 45),(R (R Z6732 u16 16) u80 80),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R (R Z2839 u87 87) u127 127)⟩,⟨⟨Z187,Z4584,Z187,Z187⟩,⟨(R u56 Z1216 56),Z5286,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2076,(R (R Z7175 u16 16) u80 80),Z2076,Z2076⟩,(R u128 Z3185 128)⟩,⟨⟨Z385,Z4831,Z385,Z385⟩,⟨Z1450,Z5457,Z1450,Z1450⟩,⟨(R u45 Z2301 45),(R (R (R Z7385 u16 16) u55 55) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3578⟩,⟨⟨(R Z614 u80 80),Z4985,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u128 (R u94 Z1655 94) 128),Z5664,(R u128 (R u94 Z1655 94) 128),(R u128 (R u94 Z1655 94) 128)⟩,(R u49 Z2532 49),Z3859⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4320,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1031,(R Z5163 u78 78),Z1031,Z1031⟩,⟨Z1969,Z6824,Z1969,Z1969⟩,(R u60 Z2947 60)⟩,⟨⟨Z247,Z4676,Z247,Z247⟩,⟨Z1278,Z5325,Z1278,Z1278⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7236,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u128 (R (R (R Z3315 u120 120) u124 124) u127 127) 128)⟩,⟨⟨Z463,Z4862,Z463,Z463⟩,⟨Z1518,Z5482,Z1518,Z1518⟩,⟨Z2329,(R Z7445 u28 28),Z2329,Z2329⟩,Z3653⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z5010,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1768,Z5719,Z1768,Z1768⟩,(R u113 Z2604 113),Z3882⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4430,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1091 u87 87),Z5214,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R Z2018 u47 47),(R (R Z6926 u16 16) u80 80),(R Z2018 u47 47),(R Z2018 u47 47)⟩,(R Z2995 u124 124)⟩,⟨⟨(R Z299 u78 78),(R Z4755 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u94 Z1339 94),Z5373,(R u94 Z1339 94),(R u94 Z1339 94)⟩,⟨(R u43 Z2216 43),(R (R Z7308 u16 16) u80 80),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3395⟩,⟨⟨(R Z506 u78 78),(R Z4910 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u23 Z1574 23),Z5599,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u109 Z2363 109),(R Z7646 u28 28),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3710⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5042,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1807,Z5762,Z1807,Z1807⟩,(R Z2678 u124 124),Z4044⟩⟩,⟨⟨⟨Z164,Z4520,Z164,Z164⟩,⟨(R u23 Z1154 23),Z5251,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2054,Z6978,Z2054,Z2054⟩,(R u63 (R u45 Z3119 45) 63)⟩,⟨⟨(R Z349 u87 87),Z4797,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1391,Z5434,Z1391,Z1391⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z7339 u16 16) u80 80),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3462⟩,⟨⟨(R u107 Z557 107),Z4953,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u63 (R u23 Z1590 23) 63),Z5626,(R u63 (R u23 Z1590 23) 63),(R u63 (R u23 Z1590 23) 63)⟩,⟨(R u113 Z2508 113),(R Z7759 u28 28),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3762⟩,⟨⟨Z933,(R Z5089 u78 78),Z933,Z933⟩,⟨Z1862,Z5823,Z1862,Z1862⟩,(R u56 Z2749 56),(R Z4130 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4214,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1008,(R Z5141 u78 78),Z1008,Z1008⟩,⟨(R u109 Z1925 109),(R (R Z6767 u16 16) u80 80),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u56 Z2859 56)⟩,⟨⟨Z192,Z4604,Z192,Z192⟩,⟨(R u56 Z1221 56),Z5298,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2082,(R (R Z7182 u16 16) u80 80),Z2082,Z2082⟩,(R u128 (R u94 Z3199 94) 128)⟩,⟨⟨Z392,Z4838,Z392,Z392⟩,⟨(R Z1461 u124 124),Z5464,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2310 45),(R (R (R Z7392 u16 16) u55 55) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3613⟩,⟨⟨Z618,Z4992,Z618,Z618⟩,⟨(R u128 (R u94 Z1664 94) 128),Z5678,(R u128 (R u94 Z1664 94) 128),(R u128 (R u94 Z1664 94) 128)⟩,(R u113 Z2552 113),Z3863⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4336,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1036,(R Z5176 u78 78),Z1036,Z1036⟩,⟨Z1981,(R Z6875 u55 55),Z1981,Z1981⟩,(R u60 Z2959 60)⟩,⟨⟨Z263,(R Z4733 u78 78),Z263,Z263⟩,⟨Z1292,Z5345,Z1292,Z1292⟩,⟨Z2175,(R Z7255 u28 28),Z2175,Z2175⟩,Z3324⟩,⟨⟨Z475,Z4869,Z475,Z475⟩,⟨(R u94 Z1552 94),Z5492,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u45 Z2333 45),(R Z7480 u55 55),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3671⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z5015,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1772,Z5727,Z1772,Z1772⟩,(R u113 Z2617 113),Z3886⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4446,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1096,Z5235,Z1096,Z1096⟩,⟨Z2025,(R (R Z6930 u16 16) u80 80),Z2025,Z2025⟩,(R u107 Z3045 107)⟩,⟨⟨(R u23 Z308 23),(R Z4759 u78 78),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1347,Z5383,Z1347,Z1347⟩,⟨(R u107 Z2228 107),(R (R Z7321 u16 16) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3433⟩,⟨⟨(R Z511 u78 78),(R Z4915 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1578,Z5603,Z1578,Z1578⟩,⟨Z2435,(R Z7650 u28 28),Z2435,Z2435⟩,Z3716⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5060 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1827 107),Z5772,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2712 113),Z4072⟩⟩,⟨⟨⟨Z175,Z4532,Z175,Z175⟩,⟨(R (R u23 Z1172 23) u55 55),Z5258,(R (R u23 Z1172 23) u55 55),(R (R u23 Z1172 23) u55 55)⟩,⟨Z2058,(R Z6993 u28 28),Z2058,Z2058⟩,(R u109 Z3139 109)⟩,⟨⟨Z353,Z4803,Z353,Z353⟩,⟨Z1407,Z5438,Z1407,Z1407⟩,⟨(R u43 Z2249 43),(R (R (R Z7354 u16 16) u28 28) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3467⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4957,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1601,Z5633,Z1601,Z1601⟩,⟨(R u113 Z2512 113),(R Z7764 u28 28),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3771⟩,⟨⟨Z960,(R Z5093 u78 78),Z960,Z960⟩,⟨Z1870,Z6054,Z1870,Z1870⟩,Z2768,(R Z4150 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4228,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1020,(R Z5149 u78 78),Z1020,Z1020⟩,⟨Z1943,Z6781,Z1943,Z1943⟩,(R (R u56 Z2866 56) u64 64)⟩,⟨⟨(R u65 Z225 65),Z4628,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1244,Z5315,Z1244,Z1244⟩,⟨Z2090,Z7190,Z2090,Z2090⟩,(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64)⟩,⟨⟨(R Z404 u80 80),Z4847,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1466,Z5468,Z1466,Z1466⟩,⟨(R u109 Z2314 109),Z7406,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3618⟩,⟨⟨(R u109 Z657 109),Z4997,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5691,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2556 113),Z3874⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4352,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1040,Z5198,Z1040,Z1040⟩,⟨Z1990,(R (R Z6917 u16 16) u80 80),Z1990,Z1990⟩,Z2978⟩,⟨⟨Z286,Z4741,Z286,Z286⟩,⟨Z1304,Z5352,Z1304,Z1304⟩,⟨Z2179,(R (R Z7295 u16 16) u80 80),Z2179,Z2179⟩,Z3328⟩,⟨⟨Z484,Z4881,Z484,Z484⟩,⟨(R u94 Z1560 94),Z5587,(R u94 Z1560 94),(R u94 Z1560 94)⟩,⟨(R u45 Z2337 45),(R Z7526 u28 28),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3680⟩,⟨⟨(R Z750 u47 47),Z5022,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1778,Z5738,Z1778,Z1778⟩,(R u60 (R u56 Z2639 56) 60),Z3984⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4472,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1102,Z5239,Z1102,Z1102⟩,⟨Z2044,Z6942,Z2044,Z2044⟩,(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64)⟩,⟨⟨Z328,Z4769,Z328,Z328⟩,⟨(R u94 Z1352 94),Z5395,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u107 Z2234 107),(R (R Z7327 u16 16) u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3439⟩,⟨⟨(R u43 Z531 43),Z4926,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u63 Z1582 63),Z5610,(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z7683,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,Z3733⟩,⟨⟨Z894,(R Z5064 u78 78),Z894,Z894⟩,⟨Z1840,Z5790,Z1840,Z1840⟩,(R u113 Z2719 113),Z4092⟩⟩,⟨⟨⟨Z179,Z4558,Z179,Z179⟩,⟨(R u56 (R u23 Z1205 23) 56),Z5268,(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨Z2062,(R Z7024 u55 55),Z2062,Z2062⟩,(R Z3153 u127 127)⟩,⟨⟨Z365,Z4807,Z365,Z365⟩,⟨Z1411,Z5445,Z1411,Z1411⟩,⟨(R u107 Z2269 107),(R (R (R Z7358 u16 16) u28 28) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3540⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4961,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1625,Z5645,Z1625,Z1625⟩,⟨(R u113 Z2516 113),Z7818,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3813⟩,⟨⟨Z986,(R Z5097 u78 78),Z986,Z986⟩,⟨Z1879,(R Z6194 u28 28),Z1879,Z1879⟩,(R Z2782 u120 120),(R Z4160 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4182 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z993,(R Z5121 u78 78),Z993,Z993⟩,⟨Z1888,(R Z6362 u28 28),Z1888,Z1888⟩,(R (R Z2836 u87 87) u120 120)⟩,⟨⟨Z184,Z4568,Z184,Z184⟩,⟨(R u56 (R u23 Z1210 23) 56),Z5275,(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨Z2067,(R (R Z7056 u16 16) u80 80),Z2067,Z2067⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z380,Z4828,Z380,Z380⟩,⟨Z1444,Z5454,Z1444,Z1444⟩,⟨(R u107 Z2277 107),(R (R Z7379 u16 16) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3572⟩,⟨⟨Z606,Z4982,Z606,Z606⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5658,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,(R u49 Z2523 49),Z3830⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4256,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1028,(R Z5157 u78 78),Z1028,Z1028⟩,⟨Z1965,Z6801,Z1965,Z1965⟩,(R u113 Z2934 113)⟩,⟨⟨(R u65 Z237 65),Z4656,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1254,Z5320,Z1254,Z1254⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7223,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u128 (R (R (R Z3311 u120 120) u124 124) u127 127) 128)⟩,⟨⟨(R u65 Z440 65),Z4859,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 Z1497 94),Z5476,(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u109 Z2325 109),(R Z7424 u28 28),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3641⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z5005,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1742,Z5709,Z1742,Z1742⟩,(R u49 Z2579 49),Z3879⟩⟩,⟨⟨⟨Z87,Z4425,Z87,Z87⟩,⟨(R u23 Z1057 23),Z5211,(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1995,(R (R (R Z6922 u16 16) u28 28) u80 80),Z1995,Z1995⟩,Z2992⟩,⟨⟨Z296,Z4749,Z296,Z296⟩,⟨(R (R Z1333 u28 28) u30 30),Z5364,(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨Z2206,(R (R Z7303 u16 16) u80 80),Z2206,Z2206⟩,Z3392⟩,⟨⟨Z500,Z4896,Z500,Z500⟩,⟨(R u94 (R Z1571 u78 78) 94),Z5593,(R u94 (R Z1571 u78 78) 94),(R u94 (R Z1571 u78 78) 94)⟩,⟨(R u109 Z2358 109),Z7574,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3688⟩,⟨⟨(R Z775 u80 80),Z5034,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1784,Z5755,Z1784,Z1784⟩,Z2670,Z4026⟩⟩,⟨⟨⟨Z158,Z4508,Z158,Z158⟩,⟨Z1114,Z5247,Z1114,Z1114⟩,⟨Z2051,(R Z6972 u28 28),Z2051,Z2051⟩,(R u63 (R u45 Z3108 45) 63)⟩,⟨⟨Z341,Z4782,Z341,Z341⟩,⟨(R (R Z1383 u28 28) u59 59),Z5431,(R (R Z1383 u28 28) u59 59),(R (R Z1383 u28 28) u59 59)⟩,⟨Z2242,(R (R Z7336 u16 16) u80 80),Z2242,Z2242⟩,Z3456⟩,⟨⟨(R u107 Z551 107),Z4937,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u63 (R u23 Z1587 23) 63),Z5620,(R u63 (R u23 Z1587 23) 63),(R u63 (R u23 Z1587 23) 63)⟩,⟨(R u49 Z2505 49),(R Z7754 u28 28),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3759⟩,⟨⟨Z930,(R Z5078 u78 78),Z930,Z930⟩,⟨Z1853,Z5809,Z1853,Z1853⟩,(R u56 Z2738 56),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4203,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1001,(R Z5132 u78 78),Z1001,Z1001⟩,⟨(R u45 Z1899 45),(R (R Z6764 u16 16) u80 80),(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R u56 Z2852 56)⟩,⟨⟨Z189,Z4592,Z189,Z189⟩,⟨(R u56 Z1217 56),Z5290,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2077,(R (R Z7176 u16 16) u80 80),Z2077,Z2077⟩,(R u128 (R u94 Z3188 94) 128)⟩,⟨⟨Z386,Z4832,Z386,Z386⟩,⟨Z1451,Z5458,Z1451,Z1451⟩,⟨(R u45 Z2306 45),(R (R Z7386 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3579⟩,⟨⟨Z615,Z4986,Z615,Z615⟩,⟨(R u128 Z1658 128),Z5665,(R u128 Z1658 128),(R u128 Z1658 128)⟩,(R u113 Z2549 113),Z3860⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4330,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1032,(R Z5166 u78 78),Z1032,Z1032⟩,⟨Z1970,(R Z6842 u28 28),Z1970,Z1970⟩,(R u60 Z2949 60)⟩,⟨⟨Z256,Z4686,Z256,Z256⟩,⟨Z1279,Z5341,Z1279,Z1279⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7251 u28 28),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩,⟨⟨Z466,Z4863,Z466,Z466⟩,⟨(R u94 Z1546 94),Z5483,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u45 Z2330 45),(R Z7448 u28 28),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3654⟩,⟨⟨(R Z696 u30 30),Z5012,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1769,Z5720,Z1769,Z1769⟩,(R u113 Z2605 113),Z3883⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4432,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1093,Z5216,Z1093,Z1093⟩,⟨(R (R Z2020 u47 47) u55 55),(R (R Z6927 u16 16) u80 80),(R (R Z2020 u47 47) u55 55),(R (R Z2020 u47 47) u55 55)⟩,(R Z2996 u124 124)⟩,⟨⟨Z300,(R Z4756 u78 78),Z300,Z300⟩,⟨(R u94 Z1344 94),Z5375,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u43 Z2218 43),(R (R (R Z7310 u16 16) u28 28) u80 80),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3399⟩,⟨⟨(R Z507 u78 78),(R Z4911 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1575,Z5600,Z1575,Z1575⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7647 u28 28),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3712⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5045,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1815 107),Z5763,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R (R Z2679 u120 120) u124 124),(R Z4052 u78 78)⟩⟩,⟨⟨⟨Z165,Z4524,Z165,Z165⟩,⟨(R u23 Z1159 23),Z5252,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u56 Z2055 56),(R Z6979 u55 55),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u63 (R u45 Z3121 45) 63)⟩,⟨⟨(R Z350 u87 87),Z4800,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1393,Z5435,Z1393,Z1393⟩,⟨(R u43 Z2246 43),(R (R (R Z7340 u16 16) u55 55) u80 80),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3463⟩,⟨⟨(R u107 Z558 107),Z4954,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u63 Z1591 63),Z5627,(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u113 Z2509 113),(R (R Z7760 u28 28) u55 55),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3763⟩,⟨⟨Z934,(R Z5090 u78 78),Z934,Z934⟩,⟨Z1863,Z5826,Z1863,Z1863⟩,(R u56 Z2750 56),(R Z4132 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4216,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1016,(R Z5142 u78 78),Z1016,Z1016⟩,⟨(R u109 Z1930 109),(R (R (R Z6769 u16 16) u28 28) u80 80),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R (R u56 (R Z2861 u55 55) 56) u64 64)⟩,⟨⟨Z193,Z4616,Z193,Z193⟩,⟨Z1238,Z5301,Z1238,Z1238⟩,⟨Z2084,(R (R Z7184 u16 16) u80 80),Z2084,Z2084⟩,(R u128 (R u94 Z3200 94) 128)⟩,⟨⟨Z395,Z4839,Z395,Z395⟩,⟨(R Z1462 u124 124),Z5465,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2311 45),(R (R (R Z7395 u16 16) u55 55) u80 80),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3614⟩,⟨⟨(R u45 Z622 45),Z4993,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u128 (R u94 Z1666 94) 128),Z5681,(R u128 (R u94 Z1666 94) 128),(R u128 (R u94 Z1666 94) 128)⟩,(R u113 Z2553 113),Z3864⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4338,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1037,(R Z5178 u78 78),Z1037,Z1037⟩,⟨Z1982,(R (R Z6885 u16 16) u80 80),Z1982,Z1982⟩,(R u60 Z2960 60)⟩,⟨⟨Z267,Z4736,Z267,Z267⟩,⟨Z1293,Z5346,Z1293,Z1293⟩,⟨Z2176,Z7288,Z2176,Z2176⟩,Z3325⟩,⟨⟨Z477,Z4874,Z477,Z477⟩,⟨(R u94 Z1554 94),Z5494,(R u94 Z1554 94),(R u94 Z1554 94)⟩,⟨(R u45 Z2334 45),(R Z7502 u28 28),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3672⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z5016,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1774,Z5730,Z1774,Z1774⟩,Z2628,Z3922⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4448,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1098,Z5236,Z1098,Z1098⟩,⟨Z2026,Z6933,Z2026,Z2026⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z309,(R Z4761 u78 78),Z309,Z309⟩,⟨Z1349,Z5384,Z1349,Z1349⟩,⟨(R u107 Z2229 107),(R (R (R Z7322 u16 16) u28 28) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3434⟩,⟨⟨Z512,(R Z4919 u78 78),Z512,Z512⟩,⟨(R u63 Z1579 63),Z5606,(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R (R Z2456 u47 47) u64 64),Z7662,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3719⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5061 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1828 107),Z5774,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2713 113),Z4080⟩⟩,⟨⟨⟨Z176,Z4536,Z176,Z176⟩,⟨(R (R u23 Z1173 23) u55 55),Z5260,(R (R u23 Z1173 23) u55 55),(R (R u23 Z1173 23) u55 55)⟩,⟨(R u56 Z2059 56),(R Z6997 u28 28),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R u109 Z3141 109)⟩,⟨⟨Z354,Z4804,Z354,Z354⟩,⟨Z1408,Z5441,Z1408,Z1408⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R (R Z7355 u16 16) u28 28) u80 80),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3496⟩,⟨⟨(R Z587 u16 16),Z4958,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1604,Z5636,Z1604,Z1604⟩,⟨(R u113 Z2513 113),Z7797,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3773⟩,⟨⟨(R Z983 u87 87),(R Z5094 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1873,Z6086,Z1873,Z1873⟩,Z2777,(R Z4151 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4232,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1021,(R Z5150 u78 78),Z1021,Z1021⟩,⟨Z1949,Z6788,Z1949,Z1949⟩,(R u49 Z2902 49)⟩,⟨⟨(R u65 Z226 65),Z4632,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1248 u87 87),Z5316,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2093,Z7198,Z2093,Z2093⟩,(R (R u63 (R (R Z3235 u47 47) u55 55) 63) u64 64)⟩,⟨⟨(R Z405 u80 80),Z4849,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R Z1489 u30 30),Z5471,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2315 109),(R Z7408 u55 55),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3619⟩,⟨⟨(R u109 Z659 109),Z5000,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5693,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2557 113),Z3875⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4361,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1041,Z5202,Z1041,Z1041⟩,⟨Z1991,(R (R Z6918 u16 16) u80 80),Z1991,Z1991⟩,Z2979⟩,⟨⟨Z289,Z4742,Z289,Z289⟩,⟨Z1305,Z5353,Z1305,Z1305⟩,⟨Z2202,(R (R (R Z7297 u16 16) u28 28) u80 80),Z2202,Z2202⟩,Z3335⟩,⟨⟨Z488,Z4883,Z488,Z488⟩,⟨(R u94 Z1563 94),Z5588,(R u94 Z1563 94),(R u94 Z1563 94)⟩,⟨(R u45 Z2338 45),(R (R Z7528 u28 28) u55 55),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3682⟩,⟨⟨Z764,Z5023,Z764,Z764⟩,⟨Z1779,Z5741,Z1779,Z1779⟩,(R u60 (R u56 Z2645 56) 60),Z4008⟩⟩,⟨⟨⟨Z141,Z4474,Z141,Z141⟩,⟨Z1105,Z5240,Z1105,Z1105⟩,⟨Z2047,Z6959,Z2047,Z2047⟩,(R u60 (R (R Z3076 u28 28) u59 59) 60)⟩,⟨⟨Z330,Z4771,Z330,Z330⟩,⟨Z1353,Z5401,Z1353,Z1353⟩,⟨(R u107 Z2238 107),(R (R Z7328 u16 16) u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3451⟩,⟨⟨(R u107 Z542 107),Z4927,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u23 Z1583 23),Z5611,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z7742 u28 28),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3735⟩,⟨⟨Z906,(R Z5066 u78 78),Z906,Z906⟩,⟨Z1841,Z5794,Z1841,Z1841⟩,(R u113 Z2720 113),Z4096⟩⟩,⟨⟨⟨Z180,Z4560,Z180,Z180⟩,⟨(R u23 Z1206 23),Z5269,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u56 Z2063 56),(R Z7031 u55 55),(R u56 Z2063 56),(R u56 Z2063 56)⟩,Z3158⟩,⟨⟨Z376,Z4808,Z376,Z376⟩,⟨Z1412,Z5446,Z1412,Z1412⟩,⟨(R u107 Z2270 107),(R (R (R (R Z7359 u16 16) u28 28) u55 55) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3553⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4964,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),Z5653,(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u113 Z2517 113),Z7819,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3826⟩,⟨⟨(R Z988 u87 87),(R Z5100 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1884,(R (R Z6242 u16 16) u80 80),Z1884,Z1884⟩,(R Z2784 u120 120),(R Z4164 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4184 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z995,(R Z5125 u78 78),Z995,Z995⟩,⟨Z1889,(R Z6454 u28 28),Z1889,Z1889⟩,(R (R (R Z2837 u87 87) u120 120) u127 127)⟩,⟨⟨Z185,Z4572,Z185,Z185⟩,⟨(R u56 (R u23 Z1211 23) 56),Z5279,(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨(R u56 Z2068 56),(R (R (R Z7058 u16 16) u28 28) u80 80),(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R Z3183 u30 30)⟩,⟨⟨Z382,Z4829,Z382,Z382⟩,⟨Z1445,Z5455,Z1445,Z1445⟩,⟨(R u45 Z2299 45),(R (R Z7383 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3574⟩,⟨⟨(R Z612 u80 80),Z4983,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),Z5661,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,(R u49 Z2525 49),Z3831⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4276,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1029,(R Z5158 u78 78),Z1029,Z1029⟩,⟨Z1966,(R Z6803 u55 55),Z1966,Z1966⟩,Z2942⟩,⟨⟨(R u65 Z239 65),Z4668,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1255,Z5321,Z1255,Z1255⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z7228 u28 28),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u128 (R (R (R Z3312 u120 120) u124 124) u127 127) 128)⟩,⟨⟨Z459,Z4860,Z459,Z459⟩,⟨(R u94 Z1500 94),Z5479,(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u109 Z2326 109),Z7429,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3651⟩,⟨⟨(R Z693 u16 16),Z5006,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1754,Z5710,Z1754,Z1754⟩,(R u113 Z2602 113),Z3880⟩⟩,⟨⟨⟨Z88,Z4427,Z88,Z88⟩,⟨(R Z1089 u87 87),Z5212,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1996,(R (R Z6924 u16 16) u80 80),Z1996,Z1996⟩,(R Z2993 u124 124)⟩,⟨⟨(R Z297 u78 78),(R Z4751 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1336,Z5366,Z1336,Z1336⟩,⟨(R u43 Z2212 43),(R (R (R Z7304 u16 16) u55 55) u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3393⟩,⟨⟨Z501,(R Z4904 u78 78),Z501,Z501⟩,⟨Z1572,Z5596,Z1572,Z1572⟩,⟨(R u109 Z2360 109),(R Z7593 u28 28),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3707⟩,⟨⟨Z776,Z5036,Z776,Z776⟩,⟨(R u43 Z1789 43),Z5759,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R (R Z2675 u120 120) u124 124),Z4028⟩⟩,⟨⟨⟨Z159,Z4514,Z159,Z159⟩,⟨(R u94 Z1138 94),Z5248,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u56 Z2052 56),Z6975,(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u45 Z3115 45)⟩,⟨⟨Z344,Z4784,Z344,Z344⟩,⟨(R (R Z1385 u28 28) u59 59),Z5432,(R (R Z1385 u28 28) u59 59),(R (R Z1385 u28 28) u59 59)⟩,⟨(R u43 Z2243 43),(R (R Z7337 u16 16) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3458⟩,⟨⟨(R u107 Z554 107),Z4939,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u63 Z1588 63),Z5623,(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u113 Z2506 113),(R Z7755 u28 28),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3760⟩,⟨⟨Z931,(R Z5082 u78 78),Z931,Z931⟩,⟨Z1858,Z5817,Z1858,Z1858⟩,Z2742,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4204,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1002,(R Z5138 u78 78),Z1002,Z1002⟩,⟨(R u109 Z1918 109),(R (R Z6765 u16 16) u80 80),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u56 Z2853 56)⟩,⟨⟨Z190,Z4596,Z190,Z190⟩,⟨(R u56 Z1219 56),Z5292,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2079,(R (R (R Z7178 u16 16) u28 28) u80 80),Z2079,Z2079⟩,(R u128 Z3195 128)⟩,⟨⟨Z389,Z4833,Z389,Z389⟩,⟨Z1453,Z5459,Z1453,Z1453⟩,⟨(R u45 Z2307 45),(R (R Z7388 u16 16) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3591⟩,⟨⟨(R Z616 u80 80),Z4989,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u128 Z1660 128),Z5666,(R u128 Z1660 128),(R u128 Z1660 128)⟩,(R u113 Z2550 113),Z3861⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4332,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1033,(R Z5170 u78 78),Z1033,Z1033⟩,⟨Z1976,(R Z6843 u28 28),Z1976,Z1976⟩,(R u60 Z2957 60)⟩,⟨⟨Z261,Z4688,Z261,Z261⟩,⟨Z1281,Z5343,Z1281,Z1281⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7253 u28 28),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3317⟩,⟨⟨Z471,Z4866,Z471,Z471⟩,⟨(R u94 Z1547 94),Z5486,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u45 Z2331 45),(R Z7449 u28 28),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3656⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z5013,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1770,Z5723,Z1770,Z1770⟩,(R u113 Z2614 113),Z3884⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4440,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1094 u87 87),Z5217,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R (R Z2021 u47 47) u55 55),(R (R Z6928 u16 16) u80 80),(R (R Z2021 u47 47) u55 55),(R (R Z2021 u47 47) u55 55)⟩,(R Z2998 u124 124)⟩,⟨⟨(R u23 Z303 23),(R Z4757 u78 78),(R u23 Z303 23),(R u23 Z303 23)⟩,⟨(R u94 Z1345 94),Z5380,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u43 Z2223 43),(R (R (R Z7317 u16 16) u55 55) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3418⟩,⟨⟨(R Z508 u78 78),(R Z4912 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u63 Z1576 63),Z5601,(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7648 u28 28),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3713⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5049,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1818 107),Z5766,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R (R Z2680 u120 120) u124 124),Z4056⟩⟩,⟨⟨⟨Z172,Z4528,Z172,Z172⟩,⟨(R u23 Z1160 23),Z5253,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2056,Z6980,Z2056,Z2056⟩,(R u45 Z3125 45)⟩,⟨⟨(R Z351 u87 87),Z4801,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1403,Z5436,Z1403,Z1403⟩,⟨(R u43 Z2247 43),(R (R (R Z7343 u16 16) u28 28) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3464⟩,⟨⟨Z565,Z4955,Z565,Z565⟩,⟨(R u63 (R u23 Z1592 23) 63),Z5630,(R u63 (R u23 Z1592 23) 63),(R u63 (R u23 Z1592 23) 63)⟩,⟨(R u113 Z2510 113),(R Z7761 u28 28),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3764⟩,⟨⟨Z936,(R Z5091 u78 78),Z936,Z936⟩,⟨Z1864,Z5841,Z1864,Z1864⟩,Z2754,(R Z4148 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4220,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1017,(R Z5146 u78 78),Z1017,Z1017⟩,⟨(R u109 Z1931 109),(R (R Z6773 u16 16) u80 80),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R (R u56 (R Z2864 u55 55) 56) u64 64)⟩,⟨⟨Z194,Z4624,Z194,Z194⟩,⟨Z1239,Z5305,Z1239,Z1239⟩,⟨Z2086,(R (R (R Z7185 u16 16) u55 55) u80 80),Z2086,Z2086⟩,(R u94 Z3202 94)⟩,⟨⟨Z398,Z4840,Z398,Z398⟩,⟨(R Z1464 u124 124),Z5466,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R (R u45 Z2312 45) u47 47),Z7399,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,Z3615⟩,⟨⟨(R u45 Z628 45),Z4995,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u128 Z1669 128),Z5685,(R u128 Z1669 128),(R u128 Z1669 128)⟩,(R u113 Z2554 113),Z3866⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4340,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1038,(R Z5181 u78 78),Z1038,Z1038⟩,⟨Z1985,(R (R Z6901 u16 16) u80 80),Z1985,Z1985⟩,(R u60 Z2962 60)⟩,⟨⟨Z276,Z4738,Z276,Z276⟩,⟨Z1296,Z5347,Z1296,Z1296⟩,⟨Z2177,(R (R Z7293 u16 16) u80 80),Z2177,Z2177⟩,Z3326⟩,⟨⟨Z478,Z4876,Z478,Z478⟩,⟨(R u94 Z1556 94),Z5497,(R u94 Z1556 94),(R u94 Z1556 94)⟩,⟨(R u45 Z2335 45),Z7507,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3675⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z5019,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1775,Z5732,Z1775,Z1775⟩,(R u60 (R u56 Z2633 56) 60),Z3946⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4452,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1099,Z5237,Z1099,Z1099⟩,⟨Z2032,Z6934,Z2032,Z2032⟩,(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩,⟨⟨(R u23 Z310 23),(R Z4762 u78 78),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u94 Z1350 94),Z5388,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u107 Z2230 107),(R (R Z7325 u16 16) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3436⟩,⟨⟨(R u43 Z519 43),Z4922,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u23 Z1580 23),Z5608,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R (R Z2457 u16 16) u47 47),(R Z7664 u55 55),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,Z3722⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5062 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1833,Z5781,Z1833,Z1833⟩,(R u113 Z2714 113),Z4082⟩⟩,⟨⟨⟨Z177,Z4548,Z177,Z177⟩,⟨Z1201,Z5262,Z1201,Z1201⟩,⟨Z2060,Z7018,Z2060,Z2060⟩,(R u109 Z3150 109)⟩,⟨⟨Z356,Z4805,Z356,Z356⟩,⟨Z1409,Z5443,Z1409,Z1409⟩,⟨(R u43 Z2251 43),(R (R (R Z7356 u16 16) u28 28) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3498⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4959,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1610,Z5638,Z1610,Z1610⟩,⟨(R u113 Z2514 113),(R Z7805 u55 55),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3774⟩,⟨⟨(R Z984 u87 87),(R Z5095 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1875,(R Z6089 u55 55),Z1875,Z1875⟩,Z2780,(R Z4152 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4236,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1025,(R Z5151 u78 78),Z1025,Z1025⟩,⟨Z1955,(R Z6790 u55 55),Z1955,Z1955⟩,(R u113 Z2921 113)⟩,⟨⟨(R u65 Z227 65),Z4642,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1249 u87 87) u120 120),Z5317,(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨(R Z2098 u120 120),(R Z7205 u28 28),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R (R u63 (R (R (R Z3236 u47 47) u55 55) u59 59) 63) u64 64)⟩,⟨⟨(R u1 Z414 1),Z4853,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1490 u30 30),Z5473,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2317 109),Z7411,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3620⟩,⟨⟨(R u109 Z660 109),Z5002,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5696,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2558 113),Z3876⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4362,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1042,Z5206,Z1042,Z1042⟩,⟨Z1992,(R (R Z6919 u16 16) u80 80),Z1992,Z1992⟩,Z2982⟩,⟨⟨Z292,Z4743,Z292,Z292⟩,⟨Z1307,Z5358,Z1307,Z1307⟩,⟨Z2203,(R (R Z7299 u16 16) u80 80),Z2203,Z2203⟩,Z3337⟩,⟨⟨Z489,Z4887,Z489,Z489⟩,⟨(R u94 (R Z1566 u78 78) 94),Z5589,(R u94 (R Z1566 u78 78) 94),(R u94 (R Z1566 u78 78) 94)⟩,⟨(R u45 Z2339 45),(R Z7529 u28 28),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3683⟩,⟨⟨(R Z772 u80 80),Z5027,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1780,Z5745,Z1780,Z1780⟩,(R u60 (R u56 Z2646 56) 60),Z4010⟩⟩,⟨⟨⟨Z146,Z4488,Z146,Z146⟩,⟨Z1107,Z5241,Z1107,Z1107⟩,⟨Z2048,(R Z6961 u28 28),Z2048,Z2048⟩,(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64)⟩,⟨⟨Z331,Z4772,Z331,Z331⟩,⟨Z1357,Z5403,Z1357,Z1357⟩,⟨(R u107 Z2239 107),(R (R Z7330 u16 16) u80 80),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3452⟩,⟨⟨(R u107 Z545 107),Z4928,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1584,Z5612,Z1584,Z1584⟩,⟨(R u128 Z2475 128),(R Z7744 u28 28),(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3739⟩,⟨⟨Z920,(R Z5067 u78 78),Z920,Z920⟩,⟨Z1847,Z5800,Z1847,Z1847⟩,(R u113 Z2725 113),Z4100⟩⟩,⟨⟨⟨Z181,Z4561,Z181,Z181⟩,⟨(R u23 Z1207 23),Z5270,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2064,Z7032,Z2064,Z2064⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z377 u16 16),Z4811,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1440,Z5448,Z1440,Z1440⟩,⟨(R u107 Z2272 107),(R (R Z7373 u16 16) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3559⟩,⟨⟨Z593,Z4979,Z593,Z593⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),Z5654,(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2518 113),Z7823,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3827⟩,⟨⟨Z989,(R Z5116 u78 78),Z989,Z989⟩,⟨Z1885,(R (R Z6246 u16 16) u80 80),Z1885,Z1885⟩,(R Z2786 u120 120),(R Z4166 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26154 ok26154)
