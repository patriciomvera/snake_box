import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s18740 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7600977385056530694184) (lf 57349) (lf 57349)) (node (lf 130304812884109) (lf 15839002732) (lf 130304812884109) (lf 130304812884109)) (lf 8389369933) (lf 3187075)) (node (node (lf 2885804043) (lf 1004396185324437524) (lf 2885804043) (lf 2885804043)) (node (lf 31339638497305) (lf 1062942977795948586) (lf 31339638497305) (lf 31339638497305)) (lf 16040911015) (lf 3195205)) (node (node (lf 253975) (lf 1044909887320424456) (lf 253975) (lf 253975)) (node (lf 99135754527527676485877768) (lf 1071961172301299768) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 139104396091565) (lf 1245208)) (node (node (lf 1026919682631049348) (lf 10738630676) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 14027432137) (lf 16712114357) (lf 2080894))) (node (node (node (lf 4630585349) (lf 139649520484396) (lf 4630585349) (lf 4630585349)) (node (lf 12081062034) (lf 801730896981262372) (lf 12081062034) (lf 12081062034)) (lf 12986944728738600517712) (lf 3162383)) (node (node (lf 9887797121270128132100) (lf 1062972118746890278) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 138551351550124) (lf 12617859114) (lf 138551351550124) (lf 138551351550124)) (lf 136904835915977) (lf 3375457)) (node (node (lf 7969714099905612644488) (lf 1062937482385784844) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1053955576194228362) (lf 134153170223166) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 132507192090831) (lf 9150359763266782461976)) (node (node (lf 57728185999399) (lf 801722100888240148) (lf 57728185999399) (lf 57728185999399)) (lf 729111) (lf 1144050661371822310) (lf 139650862661696))) (node (node (node (lf 1105927) (lf 9372062987713613070400) (lf 1105927) (lf 1105927)) (node (lf 103915996995733) (lf 1062939679261130788) (lf 103915996995733) (lf 103915996995733)) (lf 1990885) (lf 3227941)) (node (node (lf 927828394254614662) (lf 1826864) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 139650863194270) (lf 104457765847088) (lf 139650863194270) (lf 139650863194270)) (lf 9150634525732254580904) (lf 3309933)) (node (node (lf 88521357615255) (lf 8707628891700623392780) (lf 88521357615255) (lf 88521357615255)) (lf 8707854109071898132676) (lf 62129722695761) (lf 113260301500446)) (node (node (lf 92919873962120) (lf 9932570644) (lf 92919873962120) (lf 92919873962120)) (lf 6510288969) (lf 17114833147) (lf 136355548954736))) (node (node (node (lf 9740205152083657170950) (lf 1004410478438940684) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11437512784544570687510) (lf 91263223595046) (lf 11437512784544570687510) (lf 11437512784544570687510)) (lf 15638241477) (lf 3244337)) (node (node (lf 3422724115) (lf 15839518828) (lf 3422724115) (lf 3422724115)) (node (lf 1459221259950268420) (lf 15570108464) (lf 1459221259950268420) (lf 1459221259950268420)) (lf 1941613) (lf 3219847)) (node (node (lf 15101075617) (lf 8707718963693170966540) (lf 15101075617) (lf 15101075617)) (lf 53331750412365) (lf 16846315699) (lf 98967589650476)) (node (node (lf 24741897609229) (lf 103365502828586) (lf 24741897609229) (lf 24741897609229)) (lf 761939) (lf 1139548161054572732) (lf 138549069316126)))) (node (node (node (node (lf 1161938600137375748) (lf 9371864816135868874792) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1062952877763674252) (lf 747687701855387684) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 1810637) (lf 3350935)) (node (node (lf 13624254603) (lf 14966816928) (lf 13624254603) (lf 13624254603)) (node (lf 66524816023593) (lf 7010564482205951082538) (lf 66524816023593) (lf 66524816023593)) (lf 1908841) (lf 3342661)) (node (node (lf 10671546515) (lf 107761266884616) (lf 10671546515) (lf 10671546515)) (node (lf 128107132035209) (lf 1099005860212703288) (lf 128107132035209) (lf 128107132035209)) (lf 130307497500845) (lf 112160387203096)) (node (node (lf 15436415143) (lf 738671706507608084) (lf 15436415143) (lf 15436415143)) (lf 16174948553) (lf 9298276040563618513076) (lf 123157382692916))) (node (node (node (lf 4630683653) (lf 9150666019036560490540) (lf 4630683653) (lf 4630683653)) (node (lf 1482805) (lf 1044925280483147812) (lf 1482805) (lf 1482805)) (lf 1585320401457315920) (lf 3326229)) (node (node (lf 11610988677) (lf 1004417077522071594) (lf 11610988677) (lf 11610988677)) (node (lf 4362592287) (lf 127554758180906) (lf 4362592287) (lf 4362592287)) (lf 132506789388489) (lf 3490145)) (node (node (lf 972865490711117960) (lf 6567779557548658819084) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 59928820162573) (lf 127557308317776) (lf 59928820162573) (lf 59928820162573)) (lf 9372026984762366017742) (lf 8264952076524132401176)) (node (node (lf 57727649128485) (lf 1062930883168043028) (lf 57727649128485) (lf 57727649128485)) (lf 1827033) (lf 13872496543862660726840) (lf 138551887888456))) (node (node (node (lf 9597689991) (lf 122608164077576) (lf 9597689991) (lf 9597689991)) (node (lf 103915996881045) (lf 1062952877159186468) (lf 103915996881045) (lf 103915996881045)) (lf 1876069) (lf 3162407)) (node (node (lf 10805698697) (lf 129757338239032) (lf 10805698697) (lf 10805698697)) (node (lf 35738356228145) (lf 458800) (lf 35738356228145) (lf 35738356228145)) (lf 7449976939) (lf 3482023)) (node (node (lf 8191210140627843104918) (lf 103363488645132) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8707854107422429315212) (lf 132507192107241) (lf 138549069316126)) (node (node (lf 127554691563656) (lf 129752305074196) (lf 127554691563656) (lf 127554691563656)) (lf 5973286937) (lf 17114816747) (lf 139654620758136))) (node (node (node (lf 92919001325703) (lf 9395920908) (lf 92919001325703) (lf 92919001325703)) (node (lf 3825639465) (lf 11140464678) (lf 3825639465) (lf 3825639465)) (lf 15906676901) (lf 3424567)) (node (node (lf 801725406134829203) (lf 846766899026231304) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 5302198343) (lf 16375513136) (lf 5302198343) (lf 5302198343)) (lf 110016824881924623630630956) (lf 3506557)) (node (node (lf 10773348927599370633253) (lf 127552744914956) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 62128917192783) (lf 13724918087124272316468) (lf 131952938975276)) (node (node (lf 59926672416805) (lf 1062942981286101034) (lf 59926672416805) (lf 59926672416805)) (lf 1007643) (lf 2089087) (lf 9372026940224896368670)))) (node (node (node (node (lf 1138823) (lf 9371873823335123632168) (lf 1138823) (lf 1138823)) (node (lf 1369129474381414440) (lf 765702099828031524) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 778319) (lf 3227913)) (node (node (lf 11476885643) (lf 1004407181514620964) (lf 11476885643) (lf 11476885643)) (node (lf 1414197357364789274) (lf 855777391849963562) (lf 1414197357364789274) (lf 1414197357364789274)) (lf 66527500509225) (lf 3359055)) (node (node (lf 10330573028832560988180) (lf 666609713886167052) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 8560262142083443769480) (lf 12752224318) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 8855504637150434525356) (lf 138548666662936)) (node (node (lf 1384489) (lf 9002749779680795328532) (lf 1384489) (lf 1384489)) (lf 16443482261) (lf 8523800691) (lf 139650057355316))) (node (node (node (lf 11074084997) (lf 139651667968076) (lf 11074084997) (lf 11074084997)) (node (lf 29140480991253) (lf 801730897383931940) (lf 29140480991253) (lf 29140480991253)) (lf 1013431976714698912) (lf 3522841)) (node (node (lf 1171471) (lf 122607492284464) (lf 1171471) (lf 1171471)) (node (lf 69823350956063) (lf 134151828045866) (lf 69823350956063) (lf 69823350956063)) (lf 128108474212521) (lf 3178857)) (node (node (lf 10671579283) (lf 8707601870102859120652) (lf 10671579283) (lf 10671579283)) (node (lf 130305886871693) (lf 134155988795496) (lf 130305886871693) (lf 130305886871693)) (lf 1144046262788341966) (lf 9150449835259330035736)) (node (node (lf 31339370061833) (lf 7010564470111323176980) (lf 31339370061833) (lf 31339370061833)) (lf 1827015) (lf 136905708437720) (lf 136353133035596))) (node (node (node (lf 11208417415) (lf 1099000913752653832) (lf 11208417415) (lf 11208417415)) (node (lf 1098981675319574692) (lf 104464611000356) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 7852630117) (lf 3326247)) (node (node (lf 14026907785) (lf 130856850522222) (lf 14026907785) (lf 14026907785)) (node (lf 106115691421857) (lf 1540144) (lf 106115691421857) (lf 106115691421857)) (lf 16846266603) (lf 3252619)) (node (node (lf 10805829785) (lf 7010564465713276665868) (lf 10805829785) (lf 10805829785)) (lf 100949364644900102929465414) (lf 132507124990184) (lf 105564391079976)) (node (node (lf 15704883371) (lf 103365100175396) (lf 15704883371) (lf 15704883371)) (lf 2040025) (lf 139105067245757) (lf 7600815249972386922526))) (node (node (node (lf 13490004101) (lf 122605076348942) (lf 13490004101) (lf 13490004101)) (node (lf 4362543129) (lf 12617826342) (lf 4362543129) (lf 4362543129)) (lf 7449944167) (lf 3391803)) (node (node (lf 10268876947) (lf 8560036922513145774088) (lf 10268876947) (lf 10268876947)) (node (lf 15503843527) (lf 11945836594) (lf 15503843527) (lf 15503843527)) (lf 132507057873101) (lf 3408255)) (node (node (lf 95119098552453) (lf 765699907113009166) (lf 95119098552453) (lf 95119098552453)) (lf 62128917192777) (lf 136905641320629) (lf 1572928)) (node (node (lf 95119232770189) (lf 1310768) (lf 95119232770189) (lf 95119232770189)) (lf 1810587) (lf 14093884494345342271550) (lf 139649252048936)))) (node (node (node (node (lf 1089541) (lf 98967589650476) (lf 1089541) (lf 1089541)) (node (lf 11216124835161333661736) (lf 7010528450110397169700) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 1827023) (lf 3195149)) (node (node (lf 1206988890263601156) (lf 1004407181648838694) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 139101174472877) (lf 882808892466692138) (lf 139101174472877) (lf 139101174472877)) (lf 108807751488355205353373736) (lf 3359063)) (node (node (lf 88520954912905) (lf 738678309214519308) (lf 88520954912905) (lf 88520954912905)) (node (lf 13893214411) (lf 15839232108) (lf 13893214411) (lf 13893214411)) (lf 1957999) (lf 7084306412609045069848)) (node (node (lf 31339370061863) (lf 765693304271880212) (lf 31339370061863) (lf 31339370061863)) (lf 134155184308372) (lf 17114800375) (lf 123158187999296))) (node (node (node (lf 13221601413) (lf 9298077846437966217268) (lf 13221601413) (lf 13221601413)) (node (lf 64325255864357) (lf 97867541135396) (lf 64325255864357) (lf 64325255864357)) (lf 876647) (lf 3490079)) (node (node (lf 13892706443) (lf 122608700391472) (lf 13892706443) (lf 13892706443)) (node (lf 8523341855) (lf 1062947375842476080) (lf 8523341855) (lf 8523341855)) (lf 136904835670185) (lf 3342697)) (node (node (lf 10551960965571011592206) (lf 765688905688498188) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 130306155323533) (lf 62129856946257) (lf 98966650126366)) (node (node (lf 92919941079177) (lf 103364025581588) (lf 92919941079177) (lf 92919941079177)) (lf 1630359) (lf 2056315) (lf 139651802185806))) (node (node (node (lf 40134926082057) (lf 122606285062156) (lf 40134926082057) (lf 40134926082057)) (node (lf 3825623079) (lf 129753378816036) (lf 3825623079) (lf 3825623079)) (lf 7852564517) (lf 3309867)) (node (node (lf 114358739894408) (lf 1062972121565462608) (lf 114358739894408) (lf 114358739894408)) (node (lf 12953551008) (lf 12751192112) (lf 12953551008) (lf 12953551008)) (lf 16040943819) (lf 3449251)) (node (node (lf 123708011454623) (lf 1062926485121597452) (lf 123708011454623) (lf 123708011454623)) (lf 8781650092566125297806) (lf 132506990739664) (lf 136350717116456)) (node (node (lf 1417261) (lf 11141382182) (lf 1417261) (lf 1417261)) (lf 15101272217) (lf 139104664395965) (lf 98966650126366))) (node (node (node (lf 7379454317793297612932) (lf 1044957718626762766) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8120639513) (lf 129753513033766) (lf 8120639513) (lf 8120639513)) (lf 16577798375) (lf 3440961)) (node (node (lf 12147925125) (lf 855758700152225800) (lf 12147925125) (lf 12147925125)) (node (lf 44535120437257) (lf 129754318340146) (lf 44535120437257) (lf 44535120437257)) (lf 130307900154029) (lf 3539327)) (node (node (lf 810742502202318980) (lf 9529851918) (lf 810742502202318980) (lf 810742502202318980)) (lf 14027448525) (lf 16980582645) (lf 1835104)) (node (node (lf 130303739125901) (lf 1540256) (lf 130303739125901) (lf 130303739125901)) (lf 2056347) (lf 1148555359906676926) (lf 9371810772940340330536))))) (node (node (node (node (node (lf 90117) (lf 8265060171711282511912) (lf 90117) (lf 90117)) (node (lf 846771849111306380) (lf 15973220462) (lf 846771849111306380) (lf 846771849111306380)) (lf 1843421) (lf 3252619)) (node (node (lf 9597722763) (lf 1044957719029415956) (lf 9597722763) (lf 9597722763)) (node (lf 66524279119913) (lf 1098971775351783466) (lf 66524279119913) (lf 66524279119913)) (lf 16577781927) (lf 3227973)) (node (node (lf 10268893331) (lf 1098953083654176776) (lf 10268893331) (lf 10268893331)) (node (lf 128107132035269) (lf 1098982770468175928) (lf 128107132035269) (lf 128107132035269)) (lf 132507057627309) (lf 98966247473176)) (node (node (lf 1368103) (lf 6272631656766815633428) (lf 1368103) (lf 1368103)) (lf 15101206733) (lf 16980549861) (lf 109963242962996))) (node (node (node (lf 2483134469) (lf 9150395803058917769260) (lf 2483134469) (lf 2483134469)) (node (lf 16241819827) (lf 90163711967268) (lf 16241819827) (lf 16241819827)) (lf 12986944728738600517712) (lf 3293455)) (node (node (lf 1207006484530044932) (lf 122606955397162) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 138551150149804) (lf 104465013653546) (lf 138551150149804) (lf 138551150149804)) (lf 136904835915945) (lf 3408225)) (node (node (lf 972865490711134356) (lf 10738565132) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1679437) (lf 114362363281476) (lf 1679437) (lf 1679437)) (lf 140203907735783) (lf 98966247473176)) (node (node (lf 57727112241161) (lf 81367618945044) (lf 57727112241161) (lf 57727112241161)) (lf 974919) (lf 2039929) (lf 112163608428616))) (node (node (node (lf 1006706695) (lf 1004384089891045384) (lf 1006706695) (lf 1006706695)) (node (lf 99517816152213) (lf 1098968476816965668) (lf 99517816152213) (lf 99517816152213)) (lf 1925351) (lf 3260709)) (node (node (lf 9597722761) (lf 1062972119552196658) (lf 9597722761) (lf 9597722761)) (node (lf 139650863194270) (lf 127550328602672) (lf 139650863194270) (lf 139650863194270)) (lf 9150666052579047833768) (lf 3342701)) (node (node (lf 105014166282395) (lf 93467883945996) (lf 105014166282395) (lf 105014166282395)) (lf 8117504253868195217548) (lf 62129722695729) (lf 123155906297886)) (node (node (lf 127554691580068) (lf 1098981673104474132) (lf 127554691580068) (lf 127554691580068)) (lf 8120967257) (lf 16980599027) (lf 138554572243056))) (node (node (node (lf 9740205152083657170948) (lf 1044957718492545036) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11437512781245633052694) (lf 103365233475622) (lf 11437512781245633052694) (lf 11437512781245633052694)) (lf 15638241445) (lf 3309873)) (node (node (lf 10134659219) (lf 15973736558) (lf 10134659219) (lf 10134659219)) (node (lf 13758963909) (lf 1099008059235991600) (lf 13758963909) (lf 13758963909)) (lf 68727060930637) (lf 3375485)) (node (node (lf 1008911880453079192) (lf 104463000387596) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 62127843434573) (lf 1126035163149394098) (lf 109962706092076)) (node (node (lf 59926403964965) (lf 882798996190953514) (lf 59926403964965) (lf 59926403964965)) (lf 1007709) (lf 1139548160517701820) (lf 139648580960286)))) (node (node (node (node (lf 1106053) (lf 8265069178910537269288) (lf 1106053) (lf 1106053)) (node (lf 1062952877763625100) (lf 846768000416923684) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 2072797) (lf 3547567)) (node (node (lf 10403045515) (lf 127558315409512) (lf 10403045515) (lf 10403045515)) (node (lf 66524816023577) (lf 8707664936990316838954) (lf 66524816023577) (lf 66524816023577)) (lf 66528037642313) (lf 3424585)) (node (node (lf 10671546503) (lf 127552476479496) (lf 10671546503) (lf 10671546503)) (node (lf 7969930299079227113608) (lf 15570108472) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 139104127393965) (lf 123155503644696)) (node (node (lf 126455112851590) (lf 846766899831537684) (lf 126455112851590) (lf 126455112851590)) (lf 16175079633) (lf 2023543) (lf 131953475846196))) (node (node (node (lf 4630814725) (lf 136351522422836) (lf 4630814725) (lf 4630814725)) (node (lf 31339638579237) (lf 1062939679261065252) (lf 31339638579237) (lf 31339638579237)) (lf 1013431976714764496) (lf 3375385)) (node (node (lf 13758472325) (lf 1044957720505810986) (lf 13758472325) (lf 13758472325)) (node (lf 8523358271) (lf 9003074050948594499626) (lf 8523358271) (lf 8523358271)) (lf 132506789388457) (lf 3514795)) (node (node (lf 2080595987) (lf 738667308461096972) (lf 2080595987) (lf 2080595987)) (node (lf 59928551661581) (lf 129756331606096) (lf 59928551661581) (lf 59928551661581)) (lf 1144046262788374758) (lf 9150395792063801491480)) (node (node (lf 31338833158153) (lf 1098959680723877908) (lf 31338833158153) (lf 31338833158153)) (lf 1777863) (lf 13872496542763149099064) (lf 139651399532616))) (node (node (node (lf 10134560903) (lf 1004417075240370184) (lf 10134560903) (lf 10134560903)) (node (lf 134702859460773) (lf 1098981674178215972) (lf 134702859460773) (lf 134702859460773)) (lf 7315726437) (lf 3211559)) (node (node (lf 14026924169) (lf 1826872) (lf 14026924169) (lf 14026924169)) (node (lf 175926223028280) (lf 107764756545584) (lf 175926223028280) (lf 175926223028280)) (lf 7315742763) (lf 3277173)) (node (node (lf 8191210140627843104910) (lf 1062926485121531916) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 8707854109071898083468) (lf 132507192107217) (lf 139648580960286)) (node (node (lf 1400875) (lf 134150351650836) (lf 1400875) (lf 1400875)) (lf 8120901657) (lf 2072701) (lf 139654889193596))) (node (node (node (lf 110511187370119) (lf 9396019212) (lf 110511187370119) (lf 110511187370119)) (node (lf 3825639449) (lf 1044926379994841126) (lf 3825639449) (lf 3825639449)) (lf 16443547845) (lf 3506487)) (node (node (lf 1220629) (lf 90169080578056) (lf 1220629) (lf 1220629)) (node (lf 13893181639) (lf 103366038847538) (lf 13893181639) (lf 13893181639)) (lf 110016382146554406048989228) (lf 3539325)) (node (node (lf 10773348923201055662084) (lf 129751768203276) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 53331750395977) (lf 13724936101522781798452) (lf 136350985551916)) (node (node (lf 59926672416781) (lf 1098971778305130538) (lf 59926672416781) (lf 59926672416781)) (lf 104576584825608356753915930) (lf 14093884496544902529118) (lf 94569274638376)))) (node (node (node (node (lf 1204359) (lf 8855446054063609479208) (lf 1204359) (lf 1204359)) (node (lf 11216124835161333661736) (lf 6567806592340562624548) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 1040479) (lf 3293449)) (node (node (lf 13624500363) (lf 1062972118612672548) (lf 13624500363) (lf 13624500363)) (node (lf 1414197357364723738) (lf 1062942977796014122) (lf 1414197357364723738) (lf 1414197357364723738)) (lf 108807751488355205487820840) (lf 3457359)) (node (node (lf 10330573028832560988168) (lf 8707529812508821061644) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 8560262142083443753096) (lf 13154877508) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 9298240007368015970476) (lf 139648178307096)) (node (node (lf 26940786663461) (lf 90169885884436) (lf 26940786663461) (lf 26940786663461)) (lf 16443285653) (lf 8523800679) (lf 109964048269376))) (node (node (node (lf 13221568645) (lf 139654083887216) (lf 13221568645) (lf 13221568645)) (node (lf 64324987412517) (lf 7010564478907416199204) (lf 64324987412517) (lf 64324987412517)) (lf 1013431976446263456) (lf 3359007)) (node (node (lf 1215988393071165446) (lf 14965735472) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 516127) (lf 97860293378096) (lf 516127) (lf 516127)) (lf 136905372803273) (lf 3211625)) (node (node (lf 10671579275) (lf 9002749775282748817420) (lf 10671579275) (lf 10671579275)) (node (lf 130306155323589) (lf 130857722298476) (lf 130306155323589) (lf 130306155323589)) (lf 1144045712696983758) (lf 9371810764144247308312)) (node (node (lf 57728186064937) (lf 8707664924895688933396) (lf 57728186064937) (lf 57728186064937)) (lf 2023647) (lf 1121531563521933528) (lf 138552156323916))) (node (node (node (lf 13356032135) (lf 14966390792) (lf 13356032135) (lf 13356032135)) (node (lf 1098981675319574676) (lf 107763145932836) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 7315693637) (lf 3162411)) (node (node (lf 14027071629) (lf 1827004) (lf 14027071629) (lf 14027071629)) (node (lf 106115624304800) (lf 882809985133166640) (lf 106115624304800) (lf 106115624304800)) (lf 15906726091) (lf 3375481)) (node (node (lf 106113677910169) (lf 8707664920497642422284) (lf 106113677910169) (lf 106113677910169)) (lf 131405666967695) (lf 1085498367919587536) (lf 112161460944936)) (node (node (lf 128654404575370) (lf 1062939682751217700) (lf 128654404575370) (lf 128654404575370)) (lf 1777817) (lf 139105067180221) (lf 8264898036627138740254))) (node (node (node (lf 11342651529) (lf 122608164126734) (lf 11342651529) (lf 11342651529)) (node (lf 8120705081) (lf 107763280150566) (lf 8120705081) (lf 8120705081)) (lf 7047274535) (lf 3522875)) (node (node (lf 12147925139) (lf 846770197561163784) (lf 12147925139) (lf 12147925139)) (node (lf 13893165191) (lf 12617924658) (lf 13893165191) (lf 13893165191)) (lf 132507057873069) (lf 3441023)) (node (node (lf 125905692598437) (lf 10738581518) (lf 125905692598437) (lf 125905692598437)) (lf 12396716465226540220488) (lf 16980549875) (lf 1638472)) (node (node (lf 130303739125925) (lf 11946688562) (lf 130303739125925) (lf 130303739125925)) (lf 2056415) (lf 140204578824383) (lf 7084360464600666636328)))) (node (node (node (node (lf 872488965) (lf 123156845821996) (lf 872488965) (lf 872488965)) (node (lf 1466419) (lf 8707628904894762926116) (lf 1466419) (lf 1466419)) (lf 2089183) (lf 3244301)) (node (node (lf 1207006482449645572) (lf 1004410480183771174) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 139100905971885) (lf 936852087995236394) (lf 139100905971885) (lf 139100905971885)) (lf 136905372803303) (lf 3490135)) (node (node (lf 119307817394325) (lf 765699906978791436) (lf 119307817394325) (lf 119307817394325)) (node (lf 15772262603) (lf 15973449838) (lf 15772262603) (lf 15772262603)) (lf 69826572574799) (lf 7379454317788934766616)) (node (node (lf 26940786663433) (lf 8707628896098669903892) (lf 26940786663433) (lf 26940786663433)) (lf 134154915709076) (lf 16712130791) (lf 131954281152576))) (node (node (node (lf 11074183301) (lf 9150593965840568942644) (lf 11074183301) (lf 11074183301)) (node (lf 64325255864341) (lf 103365099323428) (lf 64325255864341) (lf 64325255864341)) (lf 1594336947366314084) (lf 3522847)) (node (node (lf 10671480967) (lf 122609505796144) (lf 10671480967) (lf 10671480967)) (node (lf 140200686117023) (lf 1098976173398310960) (lf 140200686117023) (lf 140200686117023)) (lf 9150666052579048063176) (lf 3178861)) (node (node (lf 10551960982613777399830) (lf 6567806579146423091212) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 121509793800333) (lf 62129856946225) (lf 105563719991326)) (node (node (lf 128104447402149) (lf 855765297222058004) (lf 128104447402149) (lf 128104447402149)) (lf 2023575) (lf 8523849851) (lf 136354475212896))) (node (node (node (lf 9740061028098481635332) (lf 1004392886252634124) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 4228325415) (lf 134151425392676) (lf 4228325415) (lf 4228325415)) (lf 6778560549) (lf 3326251)) (node (node (lf 114359947870348) (lf 1099005867393450088) (lf 114359947870348) (lf 114359947870348)) (node (lf 1613893) (lf 936856480001851440) (lf 1613893) (lf 1613893)) (lf 16040943787) (lf 3506553)) (node (node (lf 12953329817) (lf 9395699724) (lf 12953329817) (lf 12953329817)) (lf 8781650092566125265038) (lf 7852679219) (lf 138549740404776)) (node (node (lf 26941055131685) (lf 93469226172458) (lf 26941055131685) (lf 26941055131685)) (lf 16711885001) (lf 139104127525053) (lf 105563719991326))) (node (node (node (lf 1138699) (lf 1062972117136277518) (lf 1138699) (lf 1138699)) (node (lf 35737953542185) (lf 801734195516145706) (lf 35737953542185) (lf 35737953542185)) (lf 15638257863) (lf 3506497)) (node (node (lf 810731505810817156) (lf 1044909887320358920) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 57729259970569) (lf 134152364916786) (lf 57729259970569) (lf 57729259970569)) (lf 139104396091621) (lf 86871619387416)) (node (node (lf 1026919682631073957) (lf 12617629710) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 14027448521) (lf 139104933028021) (lf 1966192)) (node (node (lf 103915460010125) (lf 12751994942) (lf 103915460010125) (lf 103915460010125)) (lf 1126021967398912154) (lf 1148553160883421374) (lf 7527172394363048755240))))) (node (node (node (node (node (lf 90119) (lf 8855355982071061905448) (lf 90119) (lf 90119)) (node (lf 1062952877763674276) (lf 16375873652) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 15101305037) (lf 3285391)) (node (node (lf 10403029131) (lf 1062972117538930708) (lf 10403029131) (lf 10403029131)) (node (lf 66524279119897) (lf 11408900138) (lf 66524279119897) (lf 66524279119897)) (lf 15503777959) (lf 3260741)) (node (node (lf 10671562903) (lf 9127264264) (lf 10671562903) (lf 10671562903)) (node (lf 114912455598217) (lf 12751192120) (lf 114912455598217) (lf 114912455598217)) (lf 139104127590605) (lf 105563317338136)) (node (node (lf 1324114368224616454) (lf 738671705970737172) (lf 1324114368224616454) (lf 1324114368224616454)) (lf 16174948557) (lf 139104664461493) (lf 112162266251316))) (node (node (node (lf 4630618117) (lf 8855337969871575646252) (lf 4630618117) (lf 4630618117)) (node (lf 133052988022930) (lf 103365099257892) (lf 133052988022930) (lf 133052988022930)) (lf 1585320401457348696) (lf 3277077)) (node (node (lf 11610988683) (lf 122608164356138) (lf 11610988683) (lf 11610988683)) (node (lf 1564735) (lf 107763548586026) (lf 1564735) (lf 1564735)) (lf 128108608430249) (lf 3440993)) (node (node (lf 972861642219094152) (lf 6272631652368769122316) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 59928820162629) (lf 127556503011396) (lf 59928820162629) (lf 59928820162629)) (lf 132507192058063) (lf 105563317338136)) (node (node (lf 31339370061861) (lf 103364025516052) (lf 31339370061861) (lf 31339370061861)) (lf 974871) (lf 66528306077753) (lf 123158724870216))) (node (node (node (lf 2617319431) (lf 1004396184519131144) (lf 2617319431) (lf 2617319431)) (node (lf 134702322573477) (lf 11006312484) (lf 134702322573477) (lf 134702322573477)) (lf 1990891) (lf 3309861)) (node (node (lf 10805698701) (lf 14966734898) (lf 10805698701) (lf 10805698701)) (node (lf 17047216286) (lf 129749620293680) (lf 17047216286) (lf 17047216286)) (lf 9150666052578913616040) (lf 3285391)) (node (node (lf 105014166282383) (lf 801717702841729036) (lf 105014166282383) (lf 105014166282383)) (lf 8707800064226900869260) (lf 62129722499121) (lf 131951999451166)) (node (node (lf 1044928033423917192) (lf 12617678868) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 6510288921) (lf 16980599019) (lf 139654083887216))) (node (node (node (lf 10268778631) (lf 1071979316256817164) (lf 10268778631) (lf 10268778631)) (node (lf 11437512784544570589206) (lf 855775192826642470) (lf 11437512784544570589206) (lf 11437512784544570589206)) (lf 16443613413) (lf 3359031)) (node (node (lf 10403094675) (lf 765699906710355976) (lf 10403094675) (lf 10403094675)) (node (lf 15369609413) (lf 15838576688) (lf 15369609413) (lf 15369609413)) (lf 68727060930605) (lf 3391869)) (node (node (lf 1351717) (lf 107761535320076) (lf 1351717) (lf 1351717)) (lf 53331750412361) (lf 2007157) (lf 112161729380396)) (node (node (lf 59926403964941) (lf 936842191719497770) (lf 59926403964941) (lf 59926403964941)) (lf 761883) (lf 9335178535360133824700) (lf 9150395795362336374814)))) (node (node (node (node (lf 1138821) (lf 8855364989270316662824) (lf 1138821) (lf 1138821)) (node (lf 35737416605737) (lf 8560036937906308562980) (lf 35737416605737) (lf 35737416605737)) (lf 16980353229) (lf 3178761)) (node (node (lf 11476787339) (lf 130856850292846) (lf 11476787339) (lf 11476787339)) (node (lf 66524279021593) (lf 9002812842170206535722) (lf 66524279021593) (lf 66524279021593)) (lf 66528037642281) (lf 3457353)) (node (node (lf 1253401) (lf 6051198665889813790732) (lf 1253401) (lf 1253401)) (node (lf 8560226109437932765320) (lf 15838576696) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 9298240007368016167116) (lf 131951596797976)) (node (node (lf 126455112851590) (lf 7010501419716539875348) (lf 126455112851590) (lf 126455112851590)) (lf 8855446076609906966728) (lf 8523817079) (lf 136351522422836))) (node (node (node (lf 9463472261) (lf 136352327729216) (lf 9463472261) (lf 9463472261)) (node (lf 31339638579221) (lf 1098968476816900132) (lf 31339638579221) (lf 31339638579221)) (lf 8302034753247350751392) (lf 3424537)) (node (node (lf 13758734477) (lf 1099000916034355242) (lf 13758734477) (lf 13758734477)) (node (lf 4362592287) (lf 129753781469226) (lf 4362592287) (lf 4362592287)) (lf 136904835899593) (lf 3539297)) (node (node (lf 253979) (lf 846766899294666764) (lf 253979) (lf 253979)) (node (lf 130306155323595) (lf 129757942218856) (lf 130306155323595) (lf 130306155323595)) (lf 1080995317913796814) (lf 7379562404179991855128)) (node (node (lf 57728185999397) (lf 9932505108) (lf 57728185999397) (lf 57728185999397)) (lf 2023641) (lf 1121531563521933528) (lf 113263388508236))) (node (node (node (lf 11208302727) (lf 1044957718224109576) (lf 11208302727) (lf 11208302727)) (node (lf 134702859460757) (lf 12617809956) (lf 134702859460757) (lf 134702859460757)) (lf 7047258181) (lf 3227943)) (node (node (lf 14027071631) (lf 122608701374532) (lf 14027071631) (lf 14027071631)) (node (lf 175926223028272) (lf 127555966140464) (lf 175926223028272) (lf 175926223028272)) (lf 7449960491) (lf 3309941)) (node (node (lf 8191210140627843072142) (lf 9395634188) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1695823) (lf 132507192074449) (lf 1376296)) (node (node (lf 1342130966025822218) (lf 765702107344224292) (lf 1342130966025822218) (lf 1342130966025822218)) (lf 1843417) (lf 1711436586065756252) (lf 92369580261406))) (node (node (node (lf 10268778629) (lf 14966423564) (lf 10268778629) (lf 10268778629)) (node (lf 8120639541) (lf 1098969576328593446) (lf 8120639541) (lf 8120639541)) (lf 16443547813) (lf 3522871)) (node (node (lf 10182836929063844724740) (lf 747672308155727880) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 15503794375) (lf 1062947375842525234) (lf 15503794375) (lf 15503794375)) (lf 110016824868412175078228012) (lf 3359103)) (node (node (lf 10773348927599102173188) (lf 130851279847436) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 62127843418185) (lf 139104933028083) (lf 139649520484396)) (node (node (lf 59926403915789) (lf 11409817642) (lf 59926403915789) (lf 59926403915789)) (lf 1810635) (lf 14093884496544902398014) (lf 9150359772062875484200)))) (node (node (node (node (lf 1204363) (lf 9150593959243499175976) (lf 1204363) (lf 1204363)) (node (lf 1369155862660481064) (lf 765702100364902436) (lf 1369155862660481064) (lf 1369155862660481064)) (lf 778271) (lf 3326217)) (node (node (lf 7453250302387237781643) (lf 14966620196) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 106115557138605) (lf 1098971775351849002) (lf 106115557138605) (lf 106115557138605)) (lf 108807456308923179341512744) (lf 3539279)) (node (node (lf 88520954929301) (lf 9002677717688710758412) (lf 88520954929301) (lf 88520954929301)) (node (lf 5302231115) (lf 13960183888) (lf 5302231115) (lf 5302231115)) (lf 9298226494919463764140) (lf 9150296712871999160344)) (node (node (lf 31338833174565) (lf 765693303735009300) (lf 31338833174565) (lf 31338833174565)) (lf 134155184308420) (lf 1040503) (lf 112163071557696))) (node (node (node (lf 10000375941) (lf 138555109113976) (lf 10000375941) (lf 10000375941)) (node (lf 64324987412501) (lf 8707664933691781955620) (lf 64324987412501) (lf 64324987412501)) (lf 843877) (lf 3408159)) (node (node (lf 1216014781350232070) (lf 14966816816) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 1040447) (lf 103366038798384) (lf 1040447) (lf 1040447)) (lf 136905372803241) (lf 3228009)) (node (node (lf 86871821664394) (lf 90169349013516) (lf 86871821664394) (lf 86871821664394)) (node (lf 114912724033677) (lf 134156257230956) (lf 114912724033677) (lf 114912724033677)) (lf 1974385) (lf 92369580261406)) (node (node (lf 57727649128457) (lf 9002812830075578630164) (lf 57727649128457) (lf 57727649128457)) (lf 1826967) (lf 136905708339416) (lf 139651667968076))) (node (node (node (lf 7305658333200028598407) (lf 1004380791624548364) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1098981675319459988) (lf 127554355527716) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 7315693605) (lf 3195179)) (node (node (lf 14027071625) (lf 14966833214) (lf 14027071625) (lf 14027071625)) (node (lf 12953567420) (lf 1044939574134423600) (lf 12953567420) (lf 12953567420)) (lf 15906726059) (lf 3408249)) (node (node (lf 12953329823) (lf 97865930522636) (lf 12953329823) (lf 12953329823)) (lf 131405532717199) (lf 132507124990160) (lf 123156577386536)) (node (node (lf 128654404575370) (lf 11007164452) (lf 128654404575370) (lf 128654404575370)) (lf 15101272265) (lf 139104664527069) (lf 94568603549726))) (node (node (node (lf 13490135177) (lf 1004410478573158414) (lf 13490135177) (lf 13490135177)) (node (lf 3825541145) (lf 114360350015526) (lf 3825541145) (lf 3825541145)) (lf 7449927719) (lf 3350935)) (node (node (lf 10268876933) (lf 74770549178376) (lf 10268876933) (lf 10268876933)) (node (lf 1646665) (lf 8707718984583891894322) (lf 1646665) (lf 1646665)) (lf 139104127639757) (lf 3473791)) (node (node (lf 99517145063557) (lf 846770197963816974) (lf 99517145063557) (lf 99517145063557)) (lf 114912858317001) (lf 139104664576181) (lf 1671244)) (node (node (lf 103915460059277) (lf 1310776) (lf 103915460059277) (lf 103915460059277)) (lf 2056395) (lf 1148555360443678942) (lf 9150395800859894513704)))) (node (node (node (node (lf 1409359877) (lf 136350985551916) (lf 1409359877) (lf 1409359877)) (node (lf 434227) (lf 9002776810074652622884) (lf 434227) (lf 434227)) (lf 1826975) (lf 3293453)) (node (node (lf 9887797121270128132100) (lf 1004417077253636134) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 105565801316524) (lf 1044938479052324906) (lf 105565801316524) (lf 105565801316524)) (lf 132506789404873) (lf 3490139)) (node (node (lf 119307280490633) (lf 87970325856268) (lf 119307280490633) (lf 119307280490633)) (node (lf 13758980235) (lf 16376103028) (lf 13758980235) (lf 13758980235)) (lf 13503521126143666995278) (lf 9150341748868272947224)) (node (node (lf 57727649128487) (lf 9002776801278559600660) (lf 57727649128487) (lf 57727649128487)) (lf 134155184144532) (lf 17114783987) (lf 136352327729216))) (node (node (node (lf 13221666949) (lf 9371864829330008408128) (lf 13221666949) (lf 13221666949)) (node (lf 64324987297813) (lf 855774093315080228) (lf 64324987297813) (lf 64324987297813)) (lf 1892581) (lf 3178789)) (node (node (lf 13892706439) (lf 129757338239024) (lf 13892706439) (lf 13892706439)) (node (lf 12886466718) (lf 11945787440) (lf 12886466718) (lf 12886466718)) (lf 9150666052579048063144) (lf 3195245)) (node (node (lf 10551960982613777399822) (lf 765688906225369100) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 130305886822541) (lf 62129856913457) (lf 109961766567966)) (node (node (lf 128104447402121) (lf 1062930883168108564) (lf 128104447402121) (lf 128104447402121)) (lf 1108007568620961942) (lf 1024123) (lf 138553498501216))) (node (node (node (lf 9740205152082650513412) (lf 1004393985764278284) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11437260579666500304918) (lf 846770199574429734) (lf 11437260579666500304918) (lf 11437260579666500304918)) (lf 15906709733) (lf 3178801)) (node (node (lf 114359947870344) (lf 1071986468652433516) (lf 114359947870344) (lf 114359947870344)) (node (lf 11953940561512800755716) (lf 13153894448) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 16846250155) (lf 3539321)) (node (node (lf 15100813465) (lf 1062952875548573708) (lf 15100813465) (lf 15100813465)) (lf 1712209) (lf 16443662515) (lf 139649252048936)) (node (node (lf 26941055131661) (lf 801734202898137130) (lf 26941055131661) (lf 26941055131661)) (lf 14564270233) (lf 1139548161054703836) (lf 123155906297886))) (node (node (node (lf 1006739467) (lf 14966439950) (lf 1006739467) (lf 1006739467)) (node (lf 35737953542169) (lf 93462246850602) (lf 35737953542169) (lf 35737953542169)) (lf 15638257831) (lf 3522881)) (node (node (lf 2080579607) (lf 9127198728) (lf 2080579607) (lf 2080579607)) (node (lf 57729796874249) (lf 134153036005432) (lf 57729796874249) (lf 57729796874249)) (lf 132507057823949) (lf 92369177608216)) (node (node (lf 1026915284316102788) (lf 129751902421006) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 15101206735) (lf 16712114405) (lf 2031736)) (node (node (lf 130304812884133) (lf 13154648132) (lf 130304812884133) (lf 130304812884133)) (lf 6510321741) (lf 9408965512754617893054) (lf 7600959370658021179432))))) (node (node (node (node (node (lf 155659) (lf 9150503887250951602216) (lf 155659) (lf 155659)) (node (lf 1062944631225090188) (lf 747687701318516772) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 16980386013) (lf 3318163)) (node (node (lf 11476770955) (lf 14966587440) (lf 11476770955) (lf 11476770955)) (node (lf 35737953443865) (lf 801734195918815274) (lf 35737953443865) (lf 35737953443865)) (lf 9076870068535266164902) (lf 3293509)) (node (node (lf 10268893319) (lf 12617580552) (lf 10268893319) (lf 10268893319)) (node (lf 128106595131529) (lf 13153894456) (lf 128106595131529) (lf 128106595131529)) (lf 139104127590573) (lf 109961363914776)) (node (node (lf 11275657350) (lf 6567779561946705330196) (lf 11275657350) (lf 11275657350)) (lf 15101206729) (lf 16980549813) (lf 113261777895476))) (node (node (node (lf 2483200005) (lf 9150485875051465343020) (lf 2483200005) (lf 2483200005)) (node (lf 133052988022930) (lf 855774093315014692) (lf 133052988022930) (lf 133052988022930)) (lf 1585320401457348688) (lf 3293461)) (node (node (lf 13758472331) (lf 1004410480452206634) (lf 13758472331) (lf 13758472331)) (node (lf 532543) (lf 114360618450986) (lf 532543) (lf 532543)) (lf 136905372803301) (lf 3473761)) (node (node (lf 972865490711134344) (lf 738667307924226060) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 44535388872717) (lf 129755526299716) (lf 44535388872717) (lf 44535388872717)) (lf 140203907735759) (lf 7084360455804573614104)) (node (node (lf 26940786647049) (lf 855765297221992468) (lf 26940786647049) (lf 26940786647049)) (lf 103367511432038938879508502) (lf 13872496543863466033208) (lf 136352864600136))) (node (node (node (lf 2617368583) (lf 122604673695752) (lf 2617368583) (lf 2617368583)) (node (lf 134702322573461) (lf 1044938478649671716) (lf 134702322573461) (lf 134702322573461)) (lf 133056612319460) (lf 3326245)) (node (node (lf 14026924173) (lf 122608297689144) (lf 14026924173) (lf 14026924173)) (node (lf 1581121) (lf 134148203675696) (lf 1581121) (lf 1581121)) (lf 1925227) (lf 3342703)) (node (node (lf 8191075032088930599054) (lf 76969572433932) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 8707854109071898132620) (lf 62129454063665) (lf 136350046027806)) (node (node (lf 127554691580040) (lf 9003074038853966594068) (lf 127554691580040) (lf 127554691580040)) (lf 8120901705) (lf 17114816755) (lf 138555109113976))) (node (node (node (lf 11342520455) (lf 1099000914021089292) (lf 11342520455) (lf 11342520455)) (node (lf 4362543157) (lf 1044926379994775590) (lf 4362543157) (lf 4362543157)) (lf 15906676933) (lf 3408183)) (node (node (lf 12013707411) (lf 10738532360) (lf 12013707411) (lf 12013707411)) (node (lf 1026932878649892996) (lf 15972810800) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 68726792233005) (lf 3416479)) (node (node (lf 10773132750418941878276) (lf 114358605185036) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 62127843434569) (lf 68727597867061) (lf 113261241024556)) (node (node (lf 26941055082509) (lf 1044928582776586282) (lf 26941055082509) (lf 26941055082509)) (lf 680011) (lf 1139544861982818492) (lf 9371810767442782191646)))) (node (node (node (node (lf 1204357) (lf 9150512894450206359592) (lf 1204357) (lf 1204357)) (node (lf 62126769446957) (lf 91270471270436) (lf 62126769446957) (lf 62126769446957)) (lf 794719) (lf 3211529)) (node (node (lf 13624270987) (lf 122606552743972) (lf 13624270987) (lf 13624270987)) (node (lf 4228276267) (lf 97867943788586) (lf 4228276267) (lf 4228276267)) (lf 62129453998121) (lf 3539273)) (node (node (lf 31337759285257) (lf 6272559594774731063308) (lf 31337759285257) (lf 31337759285257)) (node (lf 8560262138234951729288) (lf 16375513144) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 9298240007368016167084) (lf 136349643374616)) (node (node (lf 15436406918) (lf 8707601874500905631764) (lf 15436406918) (lf 15436406918)) (lf 16443449493) (lf 991351) (lf 138550545711156))) (node (node (node (lf 10000343173) (lf 139650862661696) (lf 10000343173) (lf 10000343173)) (node (lf 64325255864371) (lf 11006246948) (lf 64325255864371) (lf 64325255864371)) (lf 1013431976714764448) (lf 3490073)) (node (node (lf 918828891447050372) (lf 14966669354) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8523358271) (lf 130853293113386) (lf 8523358271) (lf 8523358271)) (lf 136904835899561) (lf 3195235)) (node (node (lf 221195) (lf 7010501415318493364236) (lf 221195) (lf 221195)) (node (lf 130305886871749) (lf 130857453863016) (lf 130305886871749) (lf 130305886871749)) (lf 1144046262788374734) (lf 7527136356769936703512)) (node (node (lf 57727112224777) (lf 801722101290909716) (lf 57727112224777) (lf 57727112224777)) (lf 1777815) (lf 136905708437736) (lf 131955086458956))) (node (node (node (lf 11208351879) (lf 1071979315988381704) (lf 11208351879) (lf 11208351879)) (node (lf 134702322458773) (lf 8707718976887310499876) (lf 134702322458773) (lf 134702322458773)) (lf 7047258149) (lf 3309863)) (node (node (lf 10805682313) (lf 129757338894444) (lf 10805682313) (lf 10805682313)) (node (lf 175926222979120) (lf 129754989428784) (lf 175926222979120) (lf 175926222979120)) (lf 16040960235) (lf 3342709)) (node (node (lf 8191210140077751713934) (lf 801717703244398604) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 61028331806735) (lf 132507057856721) (lf 98967321215016)) (node (node (lf 11544125578) (lf 90170691289124) (lf 11544125578) (lf 11544125578)) (lf 1777865) (lf 1711436586065690716) (lf 7527028273677414498334))) (node (node (node (lf 11342520453) (lf 122606285078542) (lf 11342520453) (lf 11342520453)) (node (lf 4362543145) (lf 11140530214) (lf 4362543145) (lf 4362543145)) (lf 15369543845) (lf 3359035)) (node (node (lf 99516071190675) (lf 747672308692598792) (lf 99516071190675) (lf 99516071190675)) (node (lf 13490512007) (lf 1098976173398360114) (lf 13490512007) (lf 13490512007)) (lf 139104396091627) (lf 3383707)) (node (node (lf 99517413531813) (lf 134149814779916) (lf 99517413531813) (lf 99517413531813)) (lf 62128917192781) (lf 16712114419) (lf 1474612)) (node (node (lf 103915460059301) (lf 129753110380592) (lf 103915460059301) (lf 103915460059301)) (lf 2056413) (lf 14093884496544365527102) (lf 138549740404776)))) (node (node (node (node (lf 80273610948740) (lf 9371954888128416448552) (lf 80273610948740) (lf 80273610948740)) (node (lf 1369155863667154984) (lf 846770199440212004) (lf 1369155863667154984) (lf 1369155863667154984)) (lf 1843423) (lf 3178765)) (node (node (lf 1155085) (lf 122606686961702) (lf 1155085) (lf 1155085)) (node (lf 139101174472885) (lf 11408965674) (lf 139101174472885) (lf 139101174472885)) (lf 108807751488355205487591464) (lf 3293521)) (node (node (lf 84122774184073) (lf 81373255860236) (lf 84122774184073) (lf 84122774184073)) (node (lf 5167996939) (lf 15570796648) (lf 5167996939) (lf 5167996939)) (lf 9298240007367613317292) (lf 6641584554839210524696)) (node (node (lf 57727112241189) (lf 6567806583544469602324) (lf 57727112241189) (lf 57727112241189)) (lf 120960776175764) (lf 16712130803) (lf 113262583201856))) (node (node (node (lf 11074117765) (lf 9150449850652492824628) (lf 11074117765) (lf 11074117765)) (node (lf 31339638464533) (lf 9002812838871671652388) (lf 31339638464533) (lf 31339638464533)) (lf 876645) (lf 3440927)) (node (node (lf 10671480971) (lf 122608297689136) (lf 10671480971) (lf 10671480971)) (node (lf 8523341855) (lf 855781789896425520) (lf 8523341855) (lf 8523341855)) (lf 132506789159081) (lf 3309929)) (node (node (lf 1302559) (lf 91268860657676) (lf 1302559) (lf 1302559)) (lf 130306960662733) (lf 62129856946281) (lf 1294366)) (node (node (lf 57728185999369) (lf 97866467393556) (lf 57728185999369) (lf 57728185999369)) (lf 2023623) (lf 136905574121688) (lf 131955220676686))) (node (node (node (lf 1122313) (lf 1004384090159480844) (lf 1122313) (lf 1122313)) (node (lf 4228325427) (lf 9003074047650059616292) (lf 4228325427) (lf 4228325427)) (lf 7852564549) (lf 3244331)) (node (node (lf 87970460827784) (lf 1062972120760156228) (lf 87970460827784) (lf 87970460827784)) (node (lf 12953567392) (lf 1062953972912341040) (lf 12953567392) (lf 12953567392)) (lf 16846282987) (lf 3424633)) (node (node (lf 15100813471) (lf 855760899175546892) (lf 15100813471) (lf 15100813471)) (lf 8191291231262545068174) (lf 132507124957392) (lf 131952670539816)) (node (node (lf 15704875146) (lf 765703206855852070) (lf 15704875146) (lf 15704875146)) (lf 16711950553) (lf 139104664527037) (lf 9371720695450234617886))) (node (node (node (lf 13490266249) (lf 1004417075643023374) (lf 13490266249) (lf 13490266249)) (node (lf 8120639529) (lf 127554489745446) (lf 8120639529) (lf 8120639529)) (lf 16040927463) (lf 3375425)) (node (node (lf 12147957909) (lf 103363220209672) (lf 12147957909) (lf 12147957909)) (node (lf 57729796874309) (lf 104465550524466) (lf 57729796874309) (lf 57729796874309)) (lf 139104127639725) (lf 3506559)) (node (node (lf 125906229469349) (lf 93468018163726) (lf 125906229469349) (lf 125906229469349)) (lf 132505178595533) (lf 139104933028069) (lf 1687630)) (node (node (lf 130304812884139) (lf 129754989854828) (lf 130304812884139) (lf 130304812884139)) (lf 1663131) (lf 1148555360443547838) (lf 9150449844055423057960)))) (node (node (node (node (lf 2483101701) (lf 138550008840236) (lf 2483101701) (lf 2483101701)) (node (lf 133602810945683) (lf 93469494558756) (lf 133602810945683) (lf 133602810945683)) (lf 1843297) (lf 3326221)) (node (node (lf 1207006484530044938) (lf 1044957720237375526) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 138551351550132) (lf 1062952877561839658) (lf 138551351550132) (lf 138551351550132)) (lf 132506789404841) (lf 3318163)) (node (node (lf 720660063086346376) (lf 103364831576076) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 13893197963) (lf 129755123646526) (lf 13893197963) (lf 13893197963)) (lf 140203907735787) (lf 7527046284777389129752)) (node (node (lf 31338833174537) (lf 93468420816916) (lf 31338833174537) (lf 31338833174537)) (lf 974937) (lf 17114783975) (lf 138551351017536))) (node (node (node (lf 13221798021) (lf 9372026958916594040896) (lf 13221798021) (lf 13221798021)) (node (lf 103915996995749) (lf 1044925280483213348) (lf 103915996995749) (lf 103915996995749)) (lf 1925349) (lf 3195173)) (node (node (lf 13892837519) (lf 130856849883184) (lf 13892837519) (lf 13892837519)) (node (lf 17047224511) (lf 12616925232) (lf 17047224511) (lf 17047224511)) (lf 8855486620552901755048) (lf 3244397)) (node (node (lf 86441664369572064459407374) (lf 846770197829599244) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 130306960629901) (lf 62129856716849) (lf 112160789856286)) (node (node (lf 128104447385737) (lf 1098959680723943444) (lf 128104447385737) (lf 128104447385737)) (lf 1777753) (lf 1040507) (lf 139653010145376))) (node (node (node (lf 79791760605869319544422404) (lf 122604942131212) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11437512784544570687526) (lf 93469628776486) (lf 11437512784544570687526) (lf 11437512784544570687526)) (lf 16443580645) (lf 3211569)) (node (node (lf 114359947853960) (lf 1099008066416705644) (lf 114359947853960) (lf 114359947853960)) (node (lf 1459221259681832964) (lf 13959299120) (lf 1459221259681832964) (lf 1459221259681832964)) (lf 15772246187) (lf 3187075)) (node (node (lf 123708011454617) (lf 12617613324) (lf 123708011454617) (lf 123708011454617)) (lf 44535523156041) (lf 16577880243) (lf 1409068)) (node (node (lf 59926672416811) (lf 93469226237994) (lf 59926672416811) (lf 59926672416811)) (lf 16711884953) (lf 1139548161054703804) (lf 136350046027806))) (node (node (node (lf 2885787659) (lf 1004392886789505044) (lf 2885787659) (lf 2885787659)) (node (lf 66524816023605) (lf 103365501911082) (lf 66524816023605) (lf 66524816023605)) (lf 16577847527) (lf 3547567)) (node (node (lf 204823) (lf 103363220275208) (lf 204823) (lf 204823)) (node (lf 99135754527527676485877828) (lf 1540152) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 139104396091597) (lf 94568200896536)) (node (node (lf 1026919682362613892) (lf 765699907515662356) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 16174948559) (lf 136905641205941) (lf 2064508)) (node (node (lf 130303739076749) (lf 15570567272) (lf 130303739076749) (lf 130303739076749)) (lf 8389402717) (lf 3162371) (lf 8265042157312772997160))))))
set_option maxRecDepth 524288 in
private def p18740 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd418583b90241318620b83d902ba10ba348c6ef0d21317e5ab84770a513176316867898b70ebc1dd85b098b3103427f85dc98af166c24d85ac98ab106c2cc85f6985315e46144bfb8cca1a825f3c40b186903be082841d02a2051c0938123016e03ba476ca67036e23b2077c0ef188d1b9620a8bfa8dab169c36a86e497a30aa407e82cb17a22f9a629c2b71693104c5a4462f879618ba5fac41317e9314607c80f3002d313e20585e4987315cc22346e7881e0ffc2dd8c388c5f044431785a68dab1b9c36a45cd8b7a159c2e64b49969204ea626c3d3024530fe20d8c3e989716341558bf4989301d424c4431882e10c2623c06d00ca005a5eec40f07860ffc5ee46678522199c338c6e70ce11996377866497372e6c3324c4597fe1b4a34cc2e90dde1a641d34c438b3a167c2234c17855a2f4e5e98c1697f30fa45fc46c987a60e6233ec67f0cf91a4e3648692988313fc1c28346987f17042fb4ba58b0e2e92094c415057204a25a0c58f04da2d0261ec29705b130ee207858f0b7e0ad461cc5ed18021092218c38b086130de15382ca986b03dc1cc4c33878e122c2d4442187820dc42104c3186fe0d6a617c5bb17f130b627785c50bb930ae231817a825316ec09480889853102c1cc4bf797ee03f4356813b0c7719fc31d46698db219a2316c6d90c59309e2cd8597088d04a60948bf897f72f4c09d4bf3855e2fcc5fd4c2588360aec0a483f90bed308e1a9852c984317242e38446983f00d407d8015015d30162e385628c7318e460282cc983b02fc1ab4c1b88120e6260cc2e30729305e0808be6982b0ffc20786770d421b8c16684270a8a173a354c6ab0d512eee26785491775304e0738220982303f45f34bdb880e1782304c4a717b515fe23b845d0c1115c62b8857f088d303e2de85cc981b147c291844697c709ac13046338826109435086ef0c661bb45f14bcf88262f3a605c133016e051a336c67f0cd930261658c078d523016355867a98070f6c25985b498031a845ffc6ef0dd92ff620684ff0bc52fee2098595055e17b25fcc4130b2a0ae42f64bf7878a10925fac5ed17e71bb43778bf18cee0b2a5e7c3ff179e2f94372839f0dce1a8c2124bef825a16f420a8101043a0acc14886710dce18d409d4be1882e2f825f6c2eb06212fae5a985cc97d31b9c3724be7882a0aa4096813a97cb104c2dd8bcf0bda1b9437386f097c704ec1d285ec97c30f5c5eb4bdf88ee17d25eec5cd084a2d4e5a986e497b7166420d849b088e172428f85f497b31aac31c4bd7880e10ba5eac6a90d561b6a5e9c2cb17a318cc3778676979f16ec2e64bcd8b3216045e5c3d10b612f26015816a978f102417183968c93021c5b6448580ba192436f860c8907121424183bc8a57136c2954bc588862f0e026818a978300d4057462f8db61aac3174bbf88ba12f25dec45f09792eee22e851083ab021c0fa81d49773135404381f903a92ede23e8b9c976b175c2328514976702441fd4bb189aa07425d7c4cd175519560238655030a10d421c8bad82d22e8c5d546558c92192c36f86e10c7a19540b484371755091e0738247044d2eae04081cc9753100c1cc4ba7811a074a5d2c40b0bc12e8e1a5863c8d0f1a7c3434ba181ce00d407d44ed899613b2177c2ef002d2e7e03e80988d9f0f3c1de46098a9212fa2dbc6090d9d16be2d783ad0b6d1ad636886b4973b013c0c746198dc218625cdc6ef0da517fe32b860316d500262ff8008973313741fd42179702085a366c45705c118c601d82490301182e089860b0c61181e1fa83468bcf181c36645df8bbe0fbc2f34b9780a60ef25cac477097d1b2e23b84bc8d0b1a1436286ca97172e2c35e460581c2156c34286050c4a1b2c2b4827901d92e4e01b81fb02f12e462658b76971f013c0c54b8d8c322e2e370865e96ef01fc195860189d61aec3008b768d8718243614b898dbe19225c3c03f08de05fa5c2c451004a193619582e08c07180c32644d389a2134c1fd4b838592084a5c0c6490dbe19725bfc6e10ca92df626a81d28ca70d2c30b4627807e11bc17346078c0e189a1a5c6df0ca50636020818c868b0d2c1f6834496f71b0430ec69f0c392de630d86838da21a0a5bbc65303992dd601f846f02f92dce35f86418da219025b8c4df01260752113c55d044d2dbe236855d044e003c0c04b6d89b6074a28bc2210446003c22081808a27144c21f851696d7011c0c24b698dde18ca5b3c47709752d9623385dc96c70114413c47303091fb63f6848f104d2d860e381c108c612ea5afc09307f51a3624084cf0a651316364868c8987131421e84c296bb105c1eb842e96b7136c29648b991720ef25accb43029e0c4e0998016861b0c4c1d5830c96af136426b83fa89330f740934497893210d424b4b55826602525a9c6e70d452d4607b812486eb1064175831906ea0d5a5a7c31906812d362b0822691db23b447a81a111f514c626d81d68a5f14c4221852e96970f7c093413d882a04b42df813d169317b4094c6390d561bda08fc129075e047a5a3c09103a92d1626584e896870424098814e8a0f117c25d450584fe0b2a27ac4f50a0a111a27bc4f70a0e111a5a0c21d04c12cfe1e582790b4d2cf659e827104d620da59ec73104ce1caa044c10102750216042808907f52cee21f8b398076060259bc0e70449) (ReplayFast.packedGroup 6 0x32543774b9983a62dc45cc4c8999120c4e697814d0296042c1894d3f988617ea69ec06f00ce005a684c0371a1134ee1e284249a73125434d86469a6f12dc2ab4d3587ea0d02187c3af07720c3a699c34107ea316205ec2f3017a0d5a50cc1e91431346603b8d189a6316543734d2f826204240a44d2d99ce0b72695c38901bd03a609880e88ccf04b42de866697b30acc0808b41025a19ac5ec813e9a5300540e94d27892a017430986b69a4b04c41fd4d1d840a082c04381d68c5f15943174c978a02178a36bcb411a3a1bd21b6c10b192d0c561b6831505d21b5a333c21d0566199c5a04cbf997e10bc1d683af18490e9e1d385a8997f0fc41f782bb197e348e15d85f68d33104434c4d2189c616f42e74b4182022d0268fc4450a2134765ec866a990f159c6434b4185662d0236ac3ff0da9346e320861a9a3312dc1c4830c8dab159c36a4a17942e346c68c8a7e9a37076c0f3893e9a3307844a44a17944a285c0ee892c9a2f00ec68ac46d0301344e28082049a230f8c2124d0f88f611e41de4cf588be33d2686c1db0bd9342e579823314991bb637684229a1311a40ff81809a0f107420d82c49a0b03fc5a04c9981fe0442209c5670b7632642094d038d52108a2d3c5a717ab2f542114d01801a074a37cc3e507c62d22336c66d0df131166228c768dab1b542e64b7f96fe197a67fc58f193231da67ec5850bbd33ee36184ea86ef13fc1bb46ed8dda1a8267cc47d031d33de5f486348adb101c1eb856c99eb11742ef4ceb8aca1a7459f457781121a822b6c5c10b3231542fa82d118ca16d42f185770ada11dc6754cf3825a3212678cc210be933be159812d0d422da46524633825a0adc2df863299db00dc0c044b1894a12c42234ceb899e111a131cb7905b9044e352862d0d42199407f8111022603ac02b8253038e086c0c18262998704b46614ce9834e2b22673c6890c8d33961cc83950bba03d4375c46705cd1b6e0808c52874f0e9c36d4673852219cc3754ce3863a0d2236ec63b0db93386354842499bf302c35e44f589ea17142ee44158d52105264ac4fb1929337627f83850ab1336e1dd812299b30fdc1a34c75896a31d266bc2e90dc133561ef84b50b692d3e25a85ae86ef0ddc5a74cd380e6047a668c5990be90ede20e83b70bfa050c1fd4ccf87560ee40924ccd8b2a31ca665c4af088d33261ef8124998f0eec0934cc5820a049a37ac2b3025a3292349c4cf0a2117c634986f50be1330e15b8c84998300e41734cbf8776052265ec01301f532ee1d285a699730c3c1db85b497f313d418d834081132da45ff8bf901111b161e686c4996f005407d4cb5811a2db2659c5bf19631634209435596ae0d541904c6f84f231ba62bcc570b8a1782657c58d0dcd32b6232850e8107020c0574cab89c2154a654c3d7085530066008424992f042400b4c8f8b1a31ce2dd8412987711ac17340e9821203a2618c481031d09561ce862704a92f262e085f8972311841734b63807e11bc0c04b598b8217d2377cc970be91b8618a83508dbf00f417346d986320d5a196c32d07f51b5e28d83508da3191430e80a28d8f0b941ca46c5880610aa35ec3d3191d1ae66368c728c0b08bc30246af883a2d62355c3c3187519fe0f28b90827b0adc09e464d883230c22f6c45b179110a6229864c884f068c5b1440f881e10a220ac40f084d104e20985ec827f105409f4139882a04e22f7c4130bdd17ae20985ea86a310441a846738cfe19ca1f5c6ab07d50e9e35583a68c231b44308443b8dc210ea340c6e10d0118fe370863e8d3f1b8435e469d8db21b5a337c6ef0cdd19d633a86c68d3719d435c46898cea1a2234bc69f0d2d188e34f86228c271a7c30946258d8a1892004c6df0011188636f862088771abc21d43eb8d3a0faa1d3c69b074d329e2c68c538b7e04b46294421881e1082652c1010277105409d4ca3878a108e207842298330f3c2048c18994304140a445f1882617c259fc58f167d2f7e20d8bde8863058421846cd80521b325b7c24516dd327e2408b5a885f105c217442d882e10b2215c41708550d5e20c83568867105c219435988320d621adc41906b517f620d85fc8beb106c2fa45f9883617e20a6c41d0299051e20e8146829310740a4414b883a052a2fbc41b0bed17ee20d85fa98ab170462a4c058b3a30125a1c41d168532760818120829f10740a74c9b85da0ef264ccc450b4d2f7e2cf8bde992f160c2b98c0c992b13bc6214c93847608f451d4c918ce218d2647c123024e03c46234c0b883a302a646c463097d322e16d85650729322605b80bb002d10962078424990f16f45ee4c7f8b3231fa642c41501fa04ea641c365060132062b2811101d60e622e2c5c50b86111a345c6d90d1531f627d8c7c98ff15e42d84c7d89de111a625c4130b7e312a63dc5a90da61bb637784130dda17b25ebc41717ad31e65ea85a898ef16fc20982b50b2a17b2319c63307420e7c5a44c758af616ba639c41b0a4e0af42fc4c1d883a0bac1bd8c1c98e309dc637c58f0b512f9e1e98be698db107429380bf0bea0edc6184c6b8156005a412c417071610aa248c48d09222092180c2e9060131a60758c2987a230a2633c3df0b6131962cc85b097ef10545fb4be78b0e2f9a364c40b0d91022620a82b90111318e1ee807501be037404180af0072)) (q (ReplayFast.packedGroup 6 0x189602b83b107520bd418580d3018e0174021886e88e307644528baf10e6030c42442e7902213344534007803208a401c833d08ce0b9c17a881508e2001a00cc22902ce00640b4400788ce00e419e82e7104e13341148417083a18f4321834b0c4a07340018007101e03dc1088215058e14fc0b1888b148e0c0c425481584520bd42388827099a007c40a8ba302cd11c6227853d08e234e40b4481585ea08a400f81670c8a191c309869b102a113c422c53d108711c424a4815902a209e45583031152205e29f8214902b0bd40e68813800a0172408c419083a229c5d781cd10ea01ec00288031496226a003c039067a0b9c0038845060e22aa003c417083a073400380ed021a084416381631111006622c844f08b6112400c801f004e233419e82e7101e0e4c46d8a4710a1203e4218307110520360ec86610cba19041a585ed02ce05a40018027086e116422a880503f207344538881072622b2405c16702d21164433845b10c2009c1c988569013011c40148078836107416147f1883610743f882b70f99201644288df0726235a401c4750309200620c841b0a9214ba27cc4f9088d1ffe09e88948ffb011c41347fb8832106c26d8d928fa7106420d84db08ee14ca3e8c08d0a6104f609e81f110d904f609e886c8f9f04940b1413d83f622d442c816f16a21f4c3e787d10ff6163409e47fb82de07fc3fe80ad0ff51ff620c83b3101e034c05680c5100221ec43b854506d61ff23fdc3b10752033c06980c510f621dc2a2836506c21fec403880509660c423e8c4190836204406980ad018a1ffc40447cf883210743e880d3015a03143e787ff86c221da3e9cb5110b205bc20c83b10836105c1d488171016033c06980ad018a200c43b835f06c61ffc4098311096620542c6841d082e1f4c20d813d102d126e2da85b1093615c23fec80d18061ff25a8c859019e22bc04081ff10b2076420c841b16a20b1c6bb8211098e10e426584cd0cc223743018b6b1142364e240853296a3105c20e8163076a0ea45a84d779aee084242cc85903f622226c8c4190836363e29a852e9b1b12045c74d8b845223840ec8d789b13008c0b348e183b214ec470820103ee07f443688af112a008c266807f02ce2e8c0e64d87883210740468a4b809e03021d2c3df0b69097e11b8a4a84bb097c1d2825c9b0b009416e8b790135360e0ed8d81803e05aa6bfc4551af62dcc2754d7d88e235f26bcc07f1af135f62278d391af5308e26784810a96308a6bdc02302d50c1618286269af3133410a8d7796fe07326bac48116da171404880931ae7102c1fd4d6f808e35ba6b8c215171a02726b7c473170308545c081849adb10d421c84ea9ad701746b4c6890c29359e03f81cc87770eec61885f49acb08dc1168a2095db2bb411b822d14692bb6520823115d93586267850c9ab726044ea823713e935661e8840b0af20e526a5c2e50681315622e84650b5930fe072808b002d17c61e08d4c862b146c18a85950be104861e9806d01ea0482604cc0908492a761e083710dd92a264a48a2503da2b3a523c03308c20c1c1734a3789aa11a40f98510935f07c401b80ae92a307cc6aa446b88ce11ac2ef482995a229340f3895e8fdb2a7452381db159912463f584910fda20a24a7c40b0bc5169e1e1836f0b4d20ae234817c84af095c16a414982a60522411c277146d1f962458b1682bf057c5eb472188da05ea38ac03702f1095e62a8297135e20ac10e894f135e0a6414b8c551ab6095c411826b0e41095e6ad8257129e26bc6ac82971a960a6461f85c10bf231543f281550e291f962e0841b0fca25443248a888fcb076c0ef8a331ac22bd238ac7150fc9356e0ad8d5892a3254454481eb1ab6176c57a471584d60acc38a47e585661f920eac4db03a926be6ac815b135d358e10e8af0935f0a5c4d7894e9ac3133c2348c42929f253c5824a31947a076c548494f84ae0a5c6a582991ac2253c1478a96929f2a1c3af81db03be07745188aed1a12253a6b0c5c115de17e212bc2971a960a642e085f904ae2bbc6b04257852e352c56c825715792d9655e8ac9045e08b41158ae9135a345c51745838816160c5b283949ac32acc560828f14f9295e50e8a5703be28b26afca2f126a07ac52c4d599ab20a642e085f915de27ec14789ec9abb08ac4ea4d5b96e2136c63ccb4707f52f565518ad903b6077c0ee8a51163e34244b145a997aa16a2577c4db03a128de1e1848d18f21092509c21d0f1926d64da8a131572076c51a4a1383be078c51049b5951629ec0f48a12935f09e41368722930f26bc4da8a370476261a4dac239046e26d24d7caef135e08f45184d579aae24a40ed89449ab30a5c6a589f29aaf07840ee8a209aab11a40bd4b9d89022e7268dcd1b02d5354e20584fb0b061772211c3fd0845354615d8c889a9f0ff41b78422990300ec01f83968df304042c783c305721be42bbc57708491bbe2f186ef0bc120e61ff83fd10710f9e34e862d19010d461f383509a9b0ffc211442f879a100c2174c818796320459f4d47872a351c1cc4d4b844615842af85f69a930e641ca80e71a8f00f407d414f9686042c0a786af07ee0bcc1ab410b8772042c1ab8d45863e005a6a1c35b06b20ee41fb814e978f0f3c5e34d41879e0c42697c443097532266978c88992b17142f146ef8b82) (ReplayFast.packedGroup 6 0x26e2339c673181d120624081c68a1b10f428648d183822edc0e448cf80ea34aa466c1d7087e110c25e48c7807605fa45fc03b1151024e04981d6917b110468f48bb96e20fea45ccb3f0dba1bd212ac58704a922de1818b90916b11a40bf450d88861432457c43f088a1622456c1ff0a2522760e1889d039122ae11589b287530ea41fd48a18aba2282454c4690301104e236817e84c31634209425384f2163c34e8669167e09842b2821b04a5229e2e085e2912f163444b48a596a6303a44fc89f0dc5228e21e818e85d70bac05c48a188da162244fcbff191d09561cc83cf04a92276026818e8ddb0dac376489b87fa34ea44cc46d0bc9225e07e8c5287d332c41f48c84911b127c2558c209117074c21f8180911302940548016910f0f4c0788c9c910b2c1c586832b12b5220e52b888303d2076c555488395c6078c5414881875a336a031c6f10ce20a42030c0610002018a158c58d05622f92216c37d085a0eac1d7835710fb0fdc0a3487b83da35fa43cc19d1add208e2c7882290ef1004690487583ba359a439c1a71b05097e11d825e90e30f2c637457b852e15ea0a4c10502910eee02883ba90df021c4d7486d811a073a433c3d718c910a6012842882bf0f640af486582b232fa431c24f1a2d21862038ca88b3b16fc1558cb08adb15b45f0435b86b60d641798d4486ab167c2ce8c21181a17e2047c3fb011e0d5242fc151020a049c6058c468af715ec2ef485d80e612fa42ccd030dd1215e2ca8a9c90ab0f34201839490a70a5416c48518b320e92427c987137e08ac4c845a787fa169a187c30f0931213625a81c690970a6416c48498456211e4158a9303d229f2415c1db03c62b12413c94712b2077c49e481587a20e5a18fc3df18c909460b78250817302e418f83569023358428684d10be920362518cca901711dc26b8446900f0f8c1f48bf6900b0f2c6228c6e9003011c5c047ff806e20aa3f8c087039d1f8e231803702f91f4e45981eb11911f3e460886d03ba22ba36dc463037e00c40be468d837a07da33fc6130c89195631080b48c4b07746bc43b58c7a0d2c5d742c988a619fa161c4cb0399001e20e841b11a60a5416180070ee20ed4164452989020622238c51b0eed013e02781868833132427543b58836107415482ab0fc50b260c888b7118e06640d881b3059222621d8c7370c661e02173c47d088d0b260c4818708fa01344264201809a061a0fbc04d02d311f40c5413d81aa155a003c00711a502762ca86da80af187404c40198fb60adc4174007800e05bc3a64007912a027400c800702ca0a5404b820700ae05a4100405780ae105c1da841d0752228c23881f70f9e221a04ec019045207640038d890c8a184c31e8b890046059414a809d027a22fc14788970592361c43842c9882e1074021805b021a058c443428f808a200a09ec41b083a04f416188b6827b015c3f887d30ff6071204ec22903b2001c04e8d888033001c11481d91b12006404ec63f0cbe04f200cc007004608a40ec8d890c8a187400c8847051e027419488bb01aa221a147c07b00fa18944384041809a12040c54019803222f40038019008201fc11481d91b12191430e8023052a0ec41d98417076a10741d48847013a0c8c443816300da01d406a88bb064e1bac45c41f784820a3c4584041917a07dc4514019845207640038d8902d2080431f865f03b2006402088dc840307dc4574169845207640038d890c7e197c322861d0c7a0d2c01181650536025c0e5807f040e362c0e684c70832106c10a809d0a6a0c8c286843d0a52238a003c1d904521ffc003829505921a3410081f502d20b9a238c807116d0b9e20d841d05cd05a61148801115e08a40b4863d069611c4061885288e3195443e41698bda059c0b4802708b211c232ac2290caa106420d8bab175e131c21b84cb02d22374450863f0902197c29488c90a6a2e0a400c847117a228c061845509962eb4438468d83b2217c405863f0cbe076400c804110c900660ec80188c87197c10a42c991821ffc0ec8007052a106c20e82c905cf0b0c46a42c98452007c0b3863f0cbe084416488ca827b076420c841b042a14d4470852f11c500664708214800f07644608007003208a43ff801f02ce18fc32f813c84070bf424a413d842a36444714019800e23043ff813d04520064102820303b2234440082e71156213432180c310f1190e400841908361954346889e85cf113c0b4863f0cbe010620c841b1b1e085200cc0070ffe0764114801903f221944008863089e05a431e8b8900821fec42e40418832107423981850082011c42a808d0181006600388c10ffe04f40ec822904160b9c31f865f0031189620c841d00920302173c16908aa233a00cc1d9042a364442780cf1119001e0ec87ff118221b4114880d000e07e400c82e7109111c622a880485cf0344173401983f208a440681d900320b9e10a853f0a76236200cc22903b2007c0b386450c2607e4406801905ea031c10a805d0a76010c43d401983b202b4321400784521ffc460886d101a04f40ec8205003218f43228b8906961a1c309800705ce116c01584710c4a204417c88150672190a40ac419083a22a42668baf039a21dc03d80051006292c44e481185ba0c8c321821500ba14fc00288a9101f13340e646438832105c1c685350429))) (q (q (ReplayFast.packedGroup 6 0x3fc1f34cb987b632e26d3c45b05be339e67385ec992f0a6464b4c3780e6035a139c273186d36960ad8cd29b4705845ae42d382aa0b4a393c5810e4d311e0ae8be081df0f7c07747e1820a054460587e1188d368626c8320975b04b45d64d9f87b60c42463c46d118d217e226885e97572e241a58b6b08722eaa63ccb7109aa31e26cecd9d139d28460f28a109b3b276c0f0891c8fb70acc3ed4d9b82ba10ba67ec161085d324e57f8a4d032a29c257ecb1d0b4a2c5a4dcc9b919262bf2370c4fb19f90e961d2845f063d17ae22a81ed1af50e8e3488bff0dc20e8c2f54d99878a1b9a211cb5308450126024814c9b2f16fc15a8063843a018c63b4caf878632ba670c39f19c136562df8bf287bb0ffc1e28c6507b919ce2de821d0ce5364e1e18c010b39364607f827902212fce1388bf29b1f16341458bf49b172c6452681e315410fa613e83c507d20b2a6c3cc4316b1360e1458c4a8bff17fc5d545fb8b3217ea6bfc47d171d32662658baa8d0b0c9417c82dc8a730b7c342856886e714e41a7837297b3140c1a249b788ea064c400488783e61b6a32dc53b083105b629c8418804f116411e802702d916a601085a900b91946328865b030a00140e643dd84e230da1eac27119310e1e2938c4319e10c2e23084c085df0e1c1ea842a80d70f74177801700d60c2a41ac2bb04ad1f8606587df8262051a216c37d0859179e0fd87e28ad703842ad80ed0bce15aa3eec7dd046e08c457847dd938208ac4db47d9949a27141188af28dab241c17d8b128cff14f42a18b328ce3039409a450d8a1a2efa2d4c67f0bd904e60ad8075110e04e44448107189112661e185a8827335e403a815b01be0e1c06b80b1023e126407b86d502722f643b74139906a0acc2de812d027218d43388a1305211b563ef858f0fba1f843ec826d0da935e60ad884a9ad3056c03a811e984b113417d80611ad20b72091c153020a1664612404987be049c0918049005e30fa6bac0311adf118c0bf4d4599a601cc31881c0987315741114139825a040409c4c358816354c61c85dc918f093c4634a498086006c02e492d811a075a40dca4912591f561e98c3482b3056421744ad9036207425687d49a7700440c54589902a162269cc23f03de30541128015111534ae0f781ce951306a46bd4079809a06e403c4a3f944628fc0ce8a089313262411a8a429493292454481e712b929260f681e9129124b6524892d15112f6e2e08bda9a430b1c1398b3c89bb13740e84499820a054c24c4d1f881617042ee49cb93962c3c11b8a5a99cb039407d442d817e10b40ab83ed07e20d5c665c3b9028d3056007800d03de074c222822490bf0bec16e40ef81de04c442f481f89aa2e9a36ac3c30da912b636b86f9104220645fb881f052e17045d244a1895a12846104bd187fe332a363c57d07a21b1a26fc27d17a110b60ab842c8127137c04943e784f20f9a603c40b19c91fee3fd8d7496cb08a45b2410b8212042a452c3ff114a0f1a253c4a70b6513f627e855896932ffc60a492d83d624b2541c59b0b69201e2318b3885cb345417281808aef16ec2e742b9878a03f415c85950aee201c1f28b488e4f0f4460d4415882a1bda207c27904da1c9a1f4cc07081d0dee40380fd078616341f48a8285d70dec1754d1780ee0722688c3ff0b99025618e80949a07140c1a3831b01260822677c31906b1336e2de83ff078e335e5a985ce999716f427285ce8c5f2f1c60c80eb0c5d331e34086b2997f12dc5ba4cbb81a61562658c2f10c9931062068c40851b0a343784c05980a3032654c3ad198d31c62468c7097f3146c3cb47f38b822ff235ccb9d038d12c62e086b8894b01dc5254399881a0e0403b8c1905c615cc18684a517f212c21aac399073a0f3c313429386aa17da146c67105250a0e146871905061c9a146c285051a1fca64ec9d50326276225dcbdf0976141c2ee4c919112035a5cdcb41173630ca647c1ed13dd322e1b8840e98f7071c0e084ab030131be14587008ceb19d43284c3b872e30ec1cc443b8876190a632cce10cf531762c68c7a88671034056850b08650a2613f828905161c5a5c1c3c30cee19ec5ff86a91705314e2c3868a851f066c1474c4f8d4a226a525c381149531162c38c4e84ab102c12a46a78b823162262c4c50d4d305e281820a97ef0f0c67783c6874f0f2c13c858f074d1b661bc86d897032e043b84be585662eb25dbc4e1104e07940f58a7c975b0ffc5fb4ba999220a4a5d1c38501bd2e462458706970734446584b8184e627d25a8c073024e07240e0810719f12cfe1c2834485cb0b941ce443386320de41a343d987b210ca571c6ff02de1bf231ccc5d059d04ee31c813a86bf0d7c66b4a838d4226bc5a44a5787860f1a525c0ad01bd28ee1398c1693f70a2c39149af87ca10921e3c3ff08490bfe24583c70d3a0bfc1d18c3288670e2c2194585858227ea2bac401181d14162c28575088d0e8613f812d055214141d086e48a0b0aa4096827f0a0a1b944d78678937f180c30d49b384fe312a4d7c69d1975264667b86f491c7122c438468b879a2ea22d5c6190c1d0bfe34e868b0b56322c17f48e1981a17d246fc1db149912ee22e84ba890b109c022848491bb083416743e996d22ffc1f448db85e6015246cc0df06a6035a46bc28b17a1234e51d8aeb0462) (ReplayFast.packedGroup 6 0x79c0f581dd143524c6492893103b62502492c1df03d224923fac2870fe90c96192896516460ca45934325864a2cac193896a864b0c94195896684bf26e412f898b0472270a544c2f711e924f649e8a891446077450a4a8983ce078453e491b923636723edc2a70fb529ae0aa8d5094cf008461248f5805623d21e5c3cb1b2101c61c0807094c300ac6d34a3f82b630da342c4530d090e962cc83a49453079c544492b88b624aa506c1df1931222e11f888a85cb133c1724079806201e211fc23f18291ffe0ff87fe8d8f1024363425381fe094a504c3d3180d281e0568c1685130f04645428385120a0a495c02b05c10146683818f00a22e5a48cc1bd178512862cd84a3094124064fa89f10362240434688e6920327c44fa819913b104860828121191123ee1258da891eb116c69685ec91e30afc0ac82c491df00e419e8d410dd523b622a816a8d9b07a40f589188a1f29040f5892a833f067c28788ed036606c4478450f833e23bc53081b514d5067e0cf850f03360674480450f833e23d40d18ac2833f06640d0819f11f506b60d686cd147e06640d08a28835b281c28781a5035a299a503ca09140e06cc50646cd8326065c3664c83881a0a8a640c17b02f210fc6804c7388aa360262bc16b086a2daa1ecc15d07b1313600b81070d7918e61d68b58872f0e541278396891f090c122839c87ab09c431c83d486c710041b14301891e0c0240ac4091029052615d8148989305440828c4897c70a2c57f43a781fe0e9a5ecc157085d26265508ad103be2c624c3c385015a2f622bdc50b0af5213e15d856a882b213c4c3822f04662622202c41518ed0e0e202838308551c9e0a887268a3716041e9851a909f261c427822d0462290a5b9c1bf1ae92d2e0aa8c3c93d70f046414071815601c406f49e7899211542748b731b0127966408d6e93c7102c1ca49df807609240bc488b83de08fc44549dd8a8a08624edc4cb10e9275e2718774927b251c49581db127925c607b8c4c873f0f1c1cf8c728c0b31dc41041598c0a05643bc460592e21c044eb876f05761e04152860486270f4418949d792e20aec152897f052e1dfc38089bd0f0127361528d30937b0f14698497f82aa27e24b8c155123f041466f48ff8a061552472caed1379217e0d28a688fab070467c81c88e4f04145a540638b7e018a38dc2b50c091c5e25a85588c0b16543028c768ddf122c62e44bb8b8212ea366c195158519b61fb83408c5300340c046058cda03fc10e8be28a3703dc1cd43a381ee1c9a1b1c36309c616ec2bb851b07461b8a2f3c5650fa916de6408d148b4b12cc2bc85ae86ef10341bb424b84961c82187c40b1ab215e461485af1796118401e83b30b36165c67284470b8a0c3a2b5c15505ad15a602c88fe8ab7056c16c45398042217a27ec5871a3d12a625484fc89430f442da43db8b320f6c25085b48a1f29ac0d48a6088d7056c16b43139ab215e4205846b18ad013e027818700160c4a269cd550e42177a1c5c38b0d890cee20585c10ddd0c3e26985dc85cb11742a4850e836f0cd445b405f88c2330200ec10f003a017a076c3d307290386021805c805300a40ef89f08053277c19d89e308a6038417a8dbb139a13840ec80ed05ca27ac4f0802902f205ec01d803108c625fc472830f13ce08ec0db810f0e2d0b960ec8db908da00a40be8037123d03b64f08dbb139a0cec4f1845301c20bd4014819109c207646d689db1b5600dc6d789eb19da118c4f385430b4a125c359868101da01dc472402985ca0924014897e867736ec4e681d908de00fc5ba818113be14e447281b90676275a29cc9df1b76273401f81d90a7227ac6d789e08a7336ec4e681d908de2dd40c880e105ea14e44eb81bb13b6279c2a185a513c2125c31886b712fe184c08780608a7336ec4e6803f03b211bc0c0833b84b2277411f89e085cb09244bf82df049627ac11f89dd0c0a277a070c53911ca36ec4e684e103b236b44ed8dab006e278407085e716ea05e44f389e304920bec0da897f13be047c087871a81c307646dd89cd09c236b46d5803713b627846d789eb08a214e4472819101c218c4231846f13ce278c17d854301da1a1c35b8db5092d03b601082fb05bd03860ec8dbb139a13846d68dab006e27846d789eb08a214e4472897f003a15ac4f1862706760b94114823f13ba277c070855b021e03b431482590b6e275c2b481bb1b6115ae00e819103b236ec4e684e11b5a36ac01b89e11b5e27ac228856b0d1218544ef810f0c0a01844ee82fb047e279c2318cec8ad700740ec8dbb139a13846d68dab006e27846d789eb08a20b7c36682fb09ce279c231818113be08a411f810f0ad6277229ccdbb139a13840ec80310db6279c2258dad13b636ac2a189e11b5e27ac29c81910372275c4ef84730b4a124c3588b8916d6030c4b8453983b200c46d789eb1b5a36ac36d89e716ea05e44f18229047e09244ee897f13be156c01485a50a720bdc06889e49b77078c4f64db983b211b46768db39b5a36aa48fcdb3123d00ce01986ea9b6f175c45785149b6b16944ef4db393ee07944f04db18b4a279a48dcdb11236076c48c4db183ce07744e64b4d847e2d326d7c24b1a2936b66d681eb03ca276a6d6c9e903ba27ba6d5c91d1242077c48d4b4b80e62d2a5c0c15d170136a65ba839a87cf)) (q (ReplayFast.packedGroup 6 0x145e497872111562612222c5d303c624f40ec84450a2e211a222c23908890596118882b136a059411688aa92b31fac4f889d912b2067461589fe92b332744f84941950a07a45564939943e2324517493386fe0d5a498c38918c5211e4618a2c9057211c41549278b8a30d21ddc2970edd014612b85c10836096c14c8073141a32a41dd83d300a120ae4158a2280db05e44ef806c924300a4493892113dd249e01489e89243076c4e9491d84b60a6414b86290fe21b3648e86cd13a6079c490491d939e323c48e41e39262078a48ac091028d01260ac80488b6f102c5b185b713c5244e205839c922307ac53d490d921a266454a8235150d2436486899d045a2a32486c23b045e265a47cc23b12b5239647281dd03ca26a2472c91103be244a314c1d1039e10fc3144827904e250246acb6308160f4c2db83949193076c0ef8a588c5b076c0f3894283c3078451741e38c5a078c0f68a1083c7249c0f189389163078c5724847908e22c2461c93303ba2872459c247112122c650a81df148122ae49781df131d224659b85618ac2216e20585dc82cb076c42381e90472059455547d38fa6224442d47dd83d22bb445588e487f31f741fc8992912707a44a9822b12b1224644881e9118608ac4644891916608ac45847d38fa6224444981eb111d224611581ed118521fe68784c08907120c68781ac846321fc44889a304622aca448c2370456268243fca231aca26120f0ca8503c22532432cae503da2532043c0871781203649a8a2f03ba287a3f7c5d318f11d8608c802f01f51c860e581db12c1145e11c823b130a21fc4868c7903ba260a222c2371356079c0f481db122a271c5dc899c85a3272c16882390476264a168c9c1047a291212dc25b052e304c614829704b60a642228517182630e443282d10e421d843c682b5143228c456047218e4209b4135815b0e1d1c8615a8b03137608f451e425b90ca0ad44c685d70ba2176443285bf05a20a6414b8b0511aa203456b8ab70fde286412d8a1314ca1c8451381e3149e055439c47218e422d8c53e81b915a62b5465c88f905f61e0a3f7c7ef10c6224246ac761043a2bda406c98d0bae17442ec82d105320a5c5ea88d5163e20340f581e9087e258c6768a50949f04b45d486f4931b0a5c43282b5131a055404e8738943309e4381815f02a61e2437c8738934f118c318498d85a22c84582822f15ed22464d3822d156d1fbe4c68abb144e224452781eb14321fbc5b8808715260fea55dc22b156e07a457a4a9382aa19c250cc1df143128ce2368cec93632ecc0e7498d931a28cc4d8498d845608b44c64a8196ca2a5c0ed81df03ba29145868d0912b529f60dd8c2a888b088c11084451a5105960b28a93046e08ac4978247136925864158237132a078c4d4482b905629f2497c99b132a07a44c1486590ca1e023f7c96103d224ba3e6cd5f03d2079c4b544bd88c612f231cc63917ad04a609487ee8bef166408685f680db056c036811e8093054c0828049194104a609487cc94b70ad469841298eaa04a45fb875882531d54096812907fe16e437e82b3025a0c7c2b286730b021d3a094c1290eb928ae2048ce2941b056c0398d450382118c0e3455f844630e42af8c6693cb056416b456b82b215aa4a5c15717c118b64988a2b150207844a543cb859a19dc33d839f97fe1aa41cf42538c5a094c07583ca9177255451c81e1151d2296115822f14b521961688256901b2d1c45d47998f32203455d822b1459203611c822f14411e665638a2304662aca3a8cb57184d182642a86df0d15106629b8418890b114c01282dc84b7096c12c8ab68347068c24245fb881a0d1a242c01b090917260dd8d8c8b8f11a40fe86308b5b077c5068b7f042915a61fa83ef1a95159e2e385c9181a34fa215c00b1979108e28180ad068d0fe6522822d14710f6e1b7842310ed0b9e0068cb682930f445db857d0b59043660a8be517860fe43b7810d02920b9c21588510b8e18243bd42e787f22f9408681490ede30545e182e708560c7c2fd8565054a1de41ff8c0f0dd21aa42108673025a0f6c39e442b88561eec33387428857321c3be42e78be62f9416b876f05ce2fbc5e142e787f22f940868149182a2f0c2e385c907de1ce43a18c870e8e0c7c42883df101a117c5fa873505ce0b444f28c92821b1c0457588650ace1dbc2e0829f178610ac3cc83c50b3204342e385c907de22942b283d10b660e546a4880d170e342a215c5990b8e17241f78b5d07ae0f6c21585b50f2620343a880d5050215a2432c76f182e2f0c3bc886517de1cda60bcbc3078a159c45285650b322f2a2b3cc150ace1de260accfd17cb2bac3b845678ace1dba2dcc12d17c9159e5e1877d0ace16e45ee4c078dae1d225fac5c70bf621441d2880a978717043bf4bb788c2117c1ca4a33846e28ca575caeb0edd2e5e0b189f880a3120c0284b8d807635ba575c5c104ce171c11182c7053e08745754b238b7e0aac1658bf519c219ea567c5d719592b0e5c6821494ff14ec264832b09d5286e0ce87fc8013011c00449c3833a26fc3fe49b983b22bba4c5c1c3035a1faa4b3c44f032e11cc24a496588ba153c25f464f88ea202433a851c8c47193c31180b4921f07640ef893f0c62243a4a4cacf1292079453f4827976e209c0ee8a9292832edc56249319262) (q (ReplayFast.packedGroup 6 0x1b44d0816519ba269c27f801502b630f445989b507760e144c28555081a01e4415822f11060e4c1a083770636356402880ae80db059414c8079002a056c2e5818700da047449080870d9901b600a815b030e059414c8c3d134e18c40368b3b0ab2154421e837f00a30144299411d858e14d408b819100e6072425586df023a294c52c8a2f08a6086432f869f168a13a450f84c703a1047608e82190cc219042f6890918e62c9a08ecae511fa115463989e70c8e2b9c3618aef168a2a1208bc7eb1346019408b811d034606ac56488c1032a120c0c541ab8346268c0d28193035229bc3468b0a8347268c5228a2f036606644dd8a54830f174c2778299176a005403c8a08805700ac5788a3904722bea0b2c165002a01e414c84ff09de2ed42e98a0882cb00546d2829902b630f40c3855102ca075464085290751065e4948a2103d628d20b2c1870aa2059400a829902b630f46d2815b00da047c29480d103c6262a0c3c01502ca15340ad82d7023e22043f0880a82cb00546d2829900f2056c2ac8985132e061c2608441187a0a64615813d044605920c3cc3d053230ac2af813d02cb05941dd413d90be1faa057c40d09820c2c22f8d3280f300540ad88cf00f202b461e8389095233b44d084ff19ba12dc4c7892112b101e62d2801502b604e44984015802a0a640e78d130a02082403c89830bbe11b42e2840b192d01e64258015802a1d7a026c9d513e630e46098a05047a2602015c8a5148a08cc587401580560eec0268297039e00542eb8c3903c626d409e882b045a145a00ac07900560eec0268297039e00542058c2d015e307c1c284ff18b226142b48926815f304c6ab893d015e1e6200ac02b0776013414b81cf030e105400a8222830f078c2ed844480f300ac02681cf04b601e448d40af845608bc4614079805601e427784ff176a073c1dd8297183e1c84110890c80f301340158297039e078c03c89b5044630e400ac2210b8600540078c59015d01e6015804d039e078c1dd8079027a24bc116882a827b00ac2ec85d1052e307c1c98d53070a0d044c2831b124d01e6441822f105501360158297039e2d8c0268079185605e46aa89df19ba00c409e407980560a5c5b1804d04b6073c03c803100762e8c09e84ef176a244a09ec25b03462604500892311ce27d44fe832b021e1c7a03cc02b052e2d8c68c804d04b6073c0c088a908c615442ac813d00f2032c12d8535030e068c0cb89fe8347096c6d9419792e621e44ec418784b627c209ec0d7173a31ea026c02b052e00dc5c98ced1a12118c2a8855919ba03440578011186231ea015c25519ba061c0158037027a1b840be82d901a6033c026413d915234542ef404d806e155c05781c7002230c2015c04d00562892026c1cf04aa061c09e804d0fda00ac1638535034623a40cb8a0b0356034c4e841ab8a52155a0cbc1b5042e109a015c1cf04aa061c09e804d1b1613ec3f68cdd032e076c01582f519822a6417b82fb15360344479402b84aa061c09e804d032e076c0e787ed0a6a00ac1c48557062606a422789670d622e243fe8975018623cc00f81aa805709540e78187027a01343f681970352076c2278d8b09f6337429a8cc1153200ac0d785570a5225740d5896711e61ac40618b890ffa25d20d7c0d313c1065e0c38949039e09540c3813d009a068c47b801f0fda065c2278d8b09f6337429a8557035e06ac189c52912b906be17a82fd05f6330456d41ab808a11cc69341a3819e0b620cbc197035e257410088f6809b1fac0d181ab15c2065c0d78a69009a23f20d5c1a9034e064c485804d14ed068e52a8a2f036a06744758a0f009b03440268c310aad04f612a813d05b1061e12a81cf030e285c16c898b027a14a43f5855701aa06ac52a88eb036a28ba09ec1c303920134618813c830f073c0c388470ebd061e16c818708da068c0c080310baa10c45b78863039e055418984ad127e1c8c47b89a5021e2afa256c33b0959068e2c38187830e095466e85df034600fc375838900ee34dc35c80d88347177c48988bf05aa0b640aa8ba50b820b120c3c4d30dc205f4005818704aa134c370817d00622dd40d1819f0fd5068e0e7833b129a2b2c47b8a63159a0bec0d1480b96b20b122f1cad1067722ac5504255933233d42058961101609540bd833b093e31f42f1425599ea2e9412a80f90b8a127c0be4999839e26ac50b840b12c2217c4cc87ea90bf27040d5868d032a2b240c98a6e832b065442f49c1948a28bc0d8819911d626ee3468a0e9357073c16c80cf11be102c4b0899913531fac4d1c1ab148a28bc0d888ea835706ac48281a511f906ae0d58ce8933333d424f8c7d1929263e23e868d171e037246fcaa111be2b424a4c0d305b10cee4a4817a839f263c4cc833b0bae263c12d8997071217642e88b71052e073c4d0c38509fe2dc42aa8649188126764b0844687531b344ac41cf8752073a4ccc40b185a07424cbc555196a075406d43a9801a024417383a91875263e14c833b85b2055416a833b058926365d884dd0bc526162aa84770ab1260e0698cbb08ee15524b0c40b0b8615cc2f0495d94ba076c531480b97fa0e1466e84ff101615524a4c49f0b8924fe55f89a5045a2ad2455c1dd12bd211e4a48847115607744ae48ab953e211e0f581df127d1c8600a800f015d) (ReplayFast.packedGroup 6 0x359c55084d5146e07cc28a849d096e14144a84057804a07ac195842316f2028a002c95f15a200945268829034e17b42d48645000a015a023c07d1436011c3114631804a15a4318861b0c2e1a0c1a5864f162e113417b82dc8c9f15244438b1b0c9b2a8403f880e834b29342f681a515fd18d603f80250c6215f430b8b17069617544078b1a8c6315a4051460b81aa27e2020c1b90081175623b81bf1919170e4af801b15a2293441481a708b6346c05145b3962a006c0af841f03d6114c19580a30c36185c30f86830c421b0c29c8a7f162e2c6c2a6838d069a0d4c4bd804300fa02d217dc1b50c4a2a8426a82fb089a211435986b70c7e184c0db8a49149a25ec0f98ba68afb0bdc2be45a581462dec0b6457d864e11346c2457588ce330202fc2fd05f22c5c02f8b128adb25ec06289f88ad30ca41938b1900662c4a2b3c0cf13f1157e1a787b68a4b034c4fc452186521dd228ec0cb12f5146e3138b128a2f25ec5d58a708a130d4c5ad44fd90f229c20afc15f0ef2055c4fc44fb97f21e8227cc27115fd0a9e153877089eb1dc4258c2ab0f0111c658d840388e21e020afc15f07161de21cac79d0e0a225c3d0435191ae1c020eac4b10ef1057e0ea815f072a2e5c20183510806101c1778bdb0af2101c25d8b17096613d438688d70f8113d627788d70ef913be5c8870e89671d143a3848b0e79100e20382ef0e7612cc2038bdb0af21e4c3cd84030f3912ce16082b3162104ee096813a872b07543bc8395080e368a1cac39502be1cdc380878101fa329c3be439582be07543bc856d15fe1df413c870082bf057c3ed839482bf07540af877883ab07546cd877883ab27e425981d502c21d0a259c77f0ef61dd44c8887683ab1cdc4fc877103aa058c3ba870109de1f0c46b8c110f8218d4259886689df1dfc269c87719ee3042263c4010aed12ce5f485650ae912c60b089f883ab12c425987af0e8a1f0c0ea87c489671dd43bf87010e6e1e046618cf710ed12c62588745013a1f12258c9d70efd0756200808903a912b6329880e89532bfc1158af2894f00a44fb448583a600a212ec1d907760a8a128c22b1289041e05386bd0206041c0a7417185320b52037c00b02e201ba11ec1730479070e12881c30436060c12e42bf857e2c12241cc1b0c4d11d61c284ff0aa511860568ba2880712ec3f24395857a2c42085c5bd021507161e68403072a18243138461038904860a8812088cb07ac4ee444588ea1472174c15105d1045e16381168833112c20c443183d62492213c9df11f509061208c12810f07d4043442386561212208c24511410fb60108684836f113c5144039807206da1f5c4651b6d09365e3824d18310ea613f89fa874f0d3c3274383879a0e0a07cc58710aa314c07c840709fa0bbc37542a9820a05444b8413b855204ea1b3c5bf169231da1adc59906b616042b78599021a2382190c5810d1603e442a83d70d8a0e0c19040b987be160407b83a30a36047c44080b886b70f442be84a685270e14211407580ea12cc667829286271604189435185820a9c588431398b60c4a190c8b70b5d0c4e2c080f70a360e8c6648a470b5d02e652385b280f302e403c4301850e2372179c3d118fd0ba60398cc4855f1f7c03c429380ea0e246cf427b881a13d2037c06f0fa901960838065024d097e06b8b5500de34f41b687de84a30a6c12842558a1213e211ec43d09562272119c5310fa2245210bcbeb078d08161f8814683c702fc36c41db8822163c13c848b06ce30cc17486d3074e1a441a841d58dc615da0a5c14b00b2182c34741d18a5e2cca0e7c15b10a507262cc8c55102106be2b38292835701d452541a380ea21720cac40d0532142c453418b821a33420b2c82902b32ee446f414f814e31aa0a6c271055e0f14165814d17e5018e15b812d00c505361f18c6482970f2402c830082170fac37485cc815f339c495407986fe02fc0a58079015e342469e80d8815f01e405f8165029602bc69e81c90a921934179818e815f34f40e04079817e052c03c815502b202bc1bf818b032a1524294814d0216053c3a7419582aa06520a7c25f029e089c469419586fe02fc1ac83f51a8631b415f418b81f61d8401a80d88217042c45a41658a4a32c2085cd550062042a0a6c1ad033e00c445a414b80f202bc0a5814d06fe15540c580bf06fe03640ca85211a3a05944d44195806e35ba0c5c0cf0ec22dcc40d820b10321f64113825e829b34f405f837f01b2052c255814d0376042c676414d817e0dfc06c80af029a05960ec8d8b16e219241ac414d817e0dfc06c80af0ebe0814054853106b5052e1bf8558822f05940364079817e05341dc893307ea0fdc08b814b06320fb4290841d00f1053605f81170a4e02bc0a682d9057d056605f8151020a045c0a681590a4e0afa0c3cd3d01b9053e133826b0e31042e05f80d90152222408588da823b217c0d640af815e02fc1bf829d053e140408e814f1a8602a429880d90062081a08ec0af023a0afa0b2c28304fa09ec38e411d89620a7a057c0bf06fe055406e80db005a02ba08bc0bf06fe0d6432683f7199502be05f8017021621f405e407987f60c8429388f080db0a0c39587f5106d01466028d86802b00542ad801502b60a640b2806d070a337427f8555134e014408b8073141a2e7406e40518532))))) (q (q (q (ReplayFast.packedGroup 6 0x6ec5388445069e017e436897a80af001419a83b500732c4c2298907000a0c8c01c8b17036a1b5429c8cc70d1d00e60108453000a0c8c3f181bb14e20a3c325868105c100ce3af80ad0009007e4838ad1000a0c8c526801f034e00cc01c895f1052170c58980a30666119c30d86170c3a2c5432086030696198c0db8d811b122c5c21a843708b22c7402b881716360b943118cb50ff625ec5b58a7080af0ccc58a8ad1007220a452681a7102e2c6c23b82550aba12a201ccad1149a069c00f832306720cf458a8b1308b60be447a82dd03b2237c344861501c21af2019c90715a229340d3801f000a0c8c58c81e911da191430e80330146257a019cad1163229340f48907003e069c476863f0cbe00cc58a8545042900ce483800506462b4458c8a4d03d2007c0d388ed0c8a1a1c19a892b162500160028057006611a40188159007201dc0be40398066020402f805702b20bd44af8ad100722c5c58a854703b207cc550807f0d721a2a0acc08112be017c58a8039162e00cc00286270ad22c4c17b87a280bf182c00240398066001402b88870db6291c55081d903fe2c4c4af8039162a193c17a86310c6900e602b8033000a1b6c0ff895f148e2c4c0128309007100ce568800500ae293402f8b150102257c414802302b22c4c5238033162e0bd42a381b7035235f432286471636187434d8b9f12ce25ec5ce8a7082b3293401183270146020e30d8641034902062b3800480bf2934568800501a2257c414802300be0c2425b8b1680bf2934002805701a2257c011882915a200cc589849d0349009e06489f8800b241c02b815f15a20014013895f02b22c540b38083162e06d42a383cf17da0c4417681f90102017c26a833a83f3059c17a81d90ca607e2041c02702b2015c56880d901060b6c40f833a85b7056458a8ad100ae020c5dd8b1b0a7e241c002802712be059c16d8769197e2c4a041c907000a009c4af801b00ae11a40ec81f301062a8430b807f0696203c58d854908ee35844b084f682cf189c589832705f21e8a0acc90715a2009c4af801b000a015c0ac82f502ce2c5c0da8389146e178c2d942b197620cea0b3c2f512be015c2a78303146e2c4c55085e300fe026430d86170d060d2c6b3843705bd05664838ad1004e257c00d8057000a11a43138b1300722c5c36a844d0846186c04186931636031e29e82fa810707640f9809900fe2a8201cc95f00ae057c20f854f146e0e3455085e300fe026430b834b101e2c6c2bf8353032206ec28b4027800a2b44483805710de07fc01b8d090ffe2a84041897b004e149458a8039061a23bc1768081099e13442ab8ba511590206234899d0a29017e3b283610ecd00e65dd81bb163629c429f84cd069e1112013c9070a4a017c58a400595a2241c52681a7004e0bd401c895f105200143298b130c8a35ec0408d888073241c0138ad100ae056417a8a4d034e007c2888b13007236040b3808188b22c741c98080807319143098690804f241c5688a4d034e00e458a80c712be20a406c8027162e0bf40db86530c89009e414895f15a229340d3815f004e1e8c329836f03f3198c10a402780ae11740d3801f02be0dac1b2837105f21d4c05187650f5a1ebc589861b0c3a13cc28080bf093e12d436f86410cc60e1c3d9873f0f62271401382190f6a0ffc15840c780722c54483805f80be1dca01cc90715a2293400f805702be107c01c895f1052031c58b85ad036d031e0af841f00ae00e4414895f120e2b4452681a7003e11742d685ed02ce2c4c36f8081938a08dc57f4039920e2b4452681a70aea031c589897b008600e458b86d5089e07642d44039808615d45898ad1149a069c2a78039071a07640fc834d0bda2a8431e80810ca9015e1f6895f1632015c2908b1480af015c30589068a3715342ea405786ba0fb44af8b1915a207ac2f5851b05ea015c5898303162e06d42d9c0cd0d0a25ea28dc3ed12be2c642d9851a8bd7257c00d8b1915a207ac52681a70bd616b6322861d0adb2e7c4bd80cd819a27e21f6c56715a22c64483869f10de2a842928b150a8a0fb458b81b50b5a15b21f6cad1120e0fb40d88afe87db2c6456889070d3e21bc55089890a4a2c542a285ad12f61b842e48a71008a0fb410a82f50cc21974308834b00ba000c16146e196322b4458a85450aaa1dea34fc90715a22c64526801f034e07a463986450c26149434f82f50d211b66686863d06962ebc366c0c312f51a4e2a586928a23069c2d480430ad9113e526844f120e010c56881a7003e2c4c36a80e10b52185446f869b108a0ed63248b1a80732934568845d0a9e00e428886931626135458d845b1542237c1da88728d7b207c4bd46b983662bfa1f6c62700be2c4c0108d6b07d919d623984950d361942222c28f0cea111234fcb1500be1a46070856c8d1f14dc421468b842a198432e86b50696073421b84390929194e00d861d0ca51a1600d8b9f0b560382329c61310260262327c95f162a098c0ec85e30db628dc58b85570afa32d403e897a84c70c9c0128263014610dc2268617162e0d2c44386239ace2a8225bc1b7093b191430e8b9f0a39098e012832704c6028a211c1b50d6a1844422805d01c22c6c022897b184629c216dc2f500ae2c64234802505b62c5418683270146186c30b868306960b7421b8457163a) (ReplayFast.packedGroup 6 0x740ec8165006211a40be8191037229c401c8aa10bc61334030403988d200c40be81b914e21b6c58b8bb912be207c4bd834f008d00760138b1515a22c6c29f801f00120014191801d00822c5c02d8aa1099a00e419e87ff162606440dc82f7089a19d4538405b804e2c6c00e80410aae007c58a8ad10a7e07cc3b44041803e00240028323110e1b6c55081ff007313344af80339ace01fc01c8658803b009c58a801f15a200141918a4d003a2c5c0d480218066257c19e8a89162500765268027162a2b4458d853f004225ec00e89b714e100860138b1515a22c6c29f801f00120014191802114e2064c020895f067a2ee458986d9154101060118ac3014500860108008804f007c0048ad1000a0c8c19983391626257c0128027006211a402081d906761b6c0be8b17037229c402e8b1b196a25ec03e805b143501760048027003e11a4018804103b205f40dc8a710322001419c895f06662c4c0128323019a25ec03e880900b726fc04d4041803e009c00480050672257c1998b13004a2b44191805d1636016c58b805f154201fc050861b0c0601045388a1b0a39017e004802700ba2c6c02d8b17003e11a401880050672257c1998b13004a2b440f980cb02fa25ec0dc8b9f138629c202ec01f004e11a40048031000a0ce44af833316260094568832300ae2a8426a888703e62c5c0be853d0322074c03d8d7080af01fc25680a0804f007c002833906662c4c56888290106007c00283391052257c1998b13004a15b2010c1bd1afd007e0048ad1000a0c8c58c801f00ae2c5c2a1805f162a00844af81eb00ba2c6c0208a7110f2009c4bd405d889610642d286c1000600e630e809e8043017c58a8b1900ae2c5c2258ad10a86007c0048005064600840208a71033a11cc02e8039008a25ec55081f1196901861d386cc80432c6402f80570ab22b4458b85430012030c010405f9632015c58b8ad10a86007c00480d112be07ac02f8b1b008229c4065887912f5017e58c80050012015c068895f15a207ac58b832308321b0430e80050646032c4bd807d013d01760ec86491311015e004801f037e2b440fb8a7100ae002400f81bf0e99016e184851a80af066457f403380461b440db401f95a200cc00f855916322c542a2877a808b132c021ccfb0ca100ce58c8ad1003e2c542a28005149a07a422a8323003a29c40c98033163600e44bd87d11542132c27586bb0d7e0d2c32082c3000623b201cc545100208545c58d6c8067064c0f4845502da1aec35f8b890c82200c00088ec80432c6c58a800512f633bc2af401f96322b4452681e9000a0c8c292895f0416008c00f8a71003a2c5c2a181a9036e21ec32284c90996187458d8aa1014201ec5b6401f80462b440f4800903261274476401d8d1a002200dc193015d002656880050646241c00f801d001207640218b150042257c19d84d500662c5c0da82fd00362e9c4bd401b803601f452485ab013500ce483800515a2007c00e800903b2010c58a8021067600cc538803900ae2c6a01cc0050042257c00d832300710086191833d0ffe2c4c0c882f900422c5c2a3853914ce1a1c35b849715fe2bf4087886313890086010819103762bfc538804500ba183c34082dd08ae2c7412c8b6f15e5010e0ec800506460ccc19c8b1312be0cec01084d500b62c6c2a58cb512f6010c03e809b0c36185c34186210a722c5c23b80b5069a14b202dc0050672257c1998b1300420c8c0638b17006629c401cc28f0c96186404d807b16f900ce23e81bb1a762df2004c01d003e241c56880050646002458a803312be006c051861b0c3a1ad4308866300722c5c0da82fd0a8e125c10c8be300c100e6002801f003a2b4448380090066257c00d83230146186c3018617069600e402d8aa11ace10e402f8a71008a066c0c2405f8a9211dc26785c9037615fc1ba852c80b70074002801f15a2241c004803312be006c19180a30c2e0d2c01c81f300af32d406c403992be2c6c32681f3103e0362019c90700122c540028323067a07fc3ff8b1305f200cc1868762806700840c881bb14e2011402e860d0c1e2e2434082dd086a0612004c00506460ccc19c8b1312be0084051861b0c2e187430186830c220d2c3318539162e00cc538804503360a3c58d80091542359c21c81848067153c19c895f06662c4c191847d037625945df82f505ba10dc22b8d67163a2a8426a857112a1007600f890715a200141918b190066257c00d81eb0146186c30b861f0c3a1ad4301861106961b0c33189db154200e458a83450a8a11bc6b6801d00ae2c5c22581b50405015e4af81eb0036001419180a30c3e1b0c30b861b0c06184430e86630696276c5508039162a015c53880450336119427c805a80af136c23b81bb1a76075a00ecb1516322b4458d855502da0a3c20c845114e22c5c58e847d0376231c25f8aff138a0bd40d8818d003900e619181eb00722c6c0048b170a8606d410a40098c42006c2a684770a1225ec021807d00ae29c40cd800900b6084405980ff025609c415686e480af11dc2318c9f03760dd425f40398cb60a3c20c845308a229c458b8b13163a11f40dd803f06060c2c2c0841280672c6400f8ad1006607644c48649120e015c58a8545000a0c8c58d84c900722dd40c88081162e112c17e868f0d6e1a5c1b9805e8103)) (q (ReplayFast.packedGroup 6 0x2b8c38384b51a2d044609e81110e4904f6063813d052a03e4410413d8032031c09e829507fe1aac3b5413d852a16041e88b4f0b5e109c09e40c783b20a84063815b02d505b60c4811c82d703e416b89e5058905963e688651abd05660f0862d1019054e1b289eb098a328a063c0c7029703e43c040c783b2031c15041498dc60e7c37440c78ad6031c088c3c514b5031e1ff86330df5006609b80190efd02e66c9877c803303e400c87810172059406383130f81031e1ff8d928173006407c878105560d9a00cc019018e02e40888313056a26f4386411186260a542ca8c77056a1bc45f48bd11b321bfa05cc0f901720c4c3a585b90e2502e607c87c50222054c05c4111852a0ffc07c876d0e262f441e286e907b6056435487b50f72108418c8c1d0f55031e07c879b0f4216f41ff84f5199a16543788a9d17d21e4c43b824d0f29006606380f907fe006414a81110d561dac63b86f117d22f443e041118f9204445fb87e882230a542de83ff02222fdc3eb401981f2031c00c8149195e1e720a4c84117ee1f9a063c56b07fe03e40b5814b029216f407c83ff02da0ad42ca8c77153a1bc45f488770552031a0b6c3ff1082208c3fc414b87fe03e40a5816b8f821aac41f414b829203e40a582b51a620efc1e182e90e61052e420873307860f6c41e83c30b7a052c0b54167891a20120a4c0f902920f141e386a10d462ffc5f48c7717a220ca0a4c0f902920f141e386a117fe18120a4c295078a0f1c3508bff18ee20ba07cc13702920c4c07c416587ba1c3207cc77f01f20f74380414982ca1df207cc16701f20c4c0a4816682d70ffc10b4167979a20b40b2c0890ef21dfc52b86ad0cfa09cc2d180f90ee105761c288fe82b30ffc5e8836910b103e60a480f9052a207414a815902b605743f589f513e224040d989fe82b3056c14a80f71ad2334c3f584c30922056207cc0f90efd05760ad82951b4a01cc12488d10faa037406b8011070a2f0207cc77d029204dc07b83ff0b7a2f7407c856509ce0f4c60d877482b309dc585414b8812179a0a4c149109e1cda0a4c7010efe16e409bc0890ef1044627280f999ae295a057c029140102864ad8ac903d62c3204dc1d90541022667e80f901360bcc044409b8ee202241c580f9080e0bbc25d8c61014204341c180af026e0444156814b0292026c387414b8dae1f02057c40705de3184057810d082e055c2168bd70c720ebc28c8c0b1b420fec09882211ac61e343c587030f06076c3c34149880e0bbc63083a9059619e436283cd0b0618241ae856505fe059a09bc78d0e72235c38141118e8e043c2598b0a81fb1f1c5f7874681f3028414f40d38dae1d12050c42f01120e0c07c80a08167083c3bd40a1864205740b0838b0142034c09b816b0ee202cc3e084d30e1d034e3e3879f11ae1c42050c42f02ae1cda044c42f02c205941eb83830142101c623894b17c22184177882506ba0df406a80890f421c4c3a587ab0f8a1ee407e83c901a61e44634827d029604443ae862b0af218240e28665055a05240c1858b04c902260b280a110c20df41eb894b188e101c41282ef070602243ca87050e761e4c0ac879706be1a5431d8cc281130594050886106fa0f5c4a58c47080e2094177838301a602bc155808917e102be13882670e050226155816d011202ba0b6c0890e7d034e0b280a117c22184069894b05360b0427a875f080e105c4b18ad903d6077458f87ef154502be3a2873d062a1d02050c7810ee202bc050815d02d902861ec838301421dfa057cbd91b2a02ba0b6c2ab0b0905ae1c1877482cb1df467e8b8117b205941ca873a82cb059438988d70e9505966c1816482cf0e843c141658e0a28ec37d415f88062b9a0acc4fb0f3504ee0a783448257103c59e410f84da1ce2070c43f1a5d03462df828c819b1b7463840c78e5e093439640b5841e1d7a059c2c717020d4439b40af813a1bea051cbf30e0102863c0877b0eea10b41b18776813f138c263409b81fa137c09d878d041e0a6c3b54083989620c2040c43d0886145203ec1090fbd01ee0ec81d280c320ec13c872880bf00c4209405d87e219b202dc3ef0c0d011e1f88cd880830a0c08b82810e6100e62398492804f136c5ad82eb03ad008e2b78bca804311dc23f85b4803f118c3654003813e000c051401d87560eb42438cf08013132c0f285fe800b157459b4001800a0c8c5688009003e009c58a8021006211a40118b17003a07640be8191037229c40008b13067a0ac2000c4730a8e113417b8000803b2b440138b1500462c5c2a38021003a007c0048005064600e44af8041154201fc04f861d0cc61ae410a404188d200c40f98cb502fa25ec0dc84fc80732b442a38323067a1ffc58981910372113417b8a7108e6000624a86b10d662e24340818500020b72011c021003a009c58a801f00121b6c0df81d903fe15fc4af82f5060e098c5894021803e05945268ad100462c5c0d48027162a007c00283230041008e526801f02ca2b440028009003e007401c8a7103260c8c0208aa1008e257c01180a30c36185c320834b02d610dc43a404795a200e45388193067a2c4c2f6863d17561b32020c01d003e0024568800506462ee44af80230146186c32086030fa225ec01c8a710326315a01cc477123100760138b15003e00245688b1b0a7e) (ReplayFast.packedGroup 6 0x6f40f8821910ae1f02011c023003e018400c80890429008e00f80610032008c3e5874900c61e3a011c061003e00641ff804702b6008c3c887390f160ad42de8c2f03521bc43c18be9035621dc3c2404782ba0782011c01f0045009e15a82b30e95008e3c080630e6d007e00f877e804304dc030401f8042018400c810d0112007c2cc85f71a460a94013870b0f1209ac10e8022804f038c10e802704d6008e0118af0804f0ffc37d812d021219ca00fc01f004e01bc535402780c2006404481d300c2006404480fd00c200640448046803f018400c810d0112009c0aa82bb009e01c40818a6b0eaa02a400f8031033d040e15d8155009e018400c810d020602a400f819f0062322200fc01f097a11e42fe40a9835a1434535800d01522334103407182aa0184044811f14d601c4261811d0ea9047e0aa8061003229ac03884c302060476106819e8207082c3ac40278042018400c8089004d030608e82011345009e38080fd041e1ce2010c061003204340ad81b519a20f7c1d2831f10a2048c03280210346047c0938103072603045ca81a71496009c0e48889040d03061ef8065011212e45a881fd03f6236406f80d7071a28ac06041b582b6018400c81b51b4a01cc12e81fb014a06343ea41b58272018400c8089098611ac15d812904a608845648b0b033a06d4124425380c20064044877d04a6011a12ec13902b600640868073147e32a42fa8b9d16c22f7c0e341d5878a3532030c97f00c106a642b878a80c307540d4877f00c22f3416a82a505b2056c13183c5078e1a845b4825c84c71bec5f7870284c30acc075425d827e33cc39b41a983520ec212cc6fb0c661c4a075c713175a1d2a030c06101d6058442940eb8efa1de4075877e84ab0f0c05a86370d4a26bc652413f8dea1bea075c55b0ef6295c03083ff0786208c38080eb0e99018609f82d902c2056c023806115fd04fe16c816101f9011e3c7878d0f161ce41ff8101025a163c15985b90e06056c09c8783084202cc350827716d204a409f83d3008d094e136858f190e1f0c3a48b9b0f51070e0b78c770de619a42df82b519fe31742b28489038509362c683c309320f8c62e424994de08044824243939a0b52110c27704d220ea10dc4a31505086644f8d1083631df4643876e821f1d1c08781b0842f0d6c5a740eb8b1e1a9467580ea842b1d0c3df80630f11083e2dc81d28047008c111405f8b5e067c02f81ac841b00c40d6420b8eb6321c3a74203809204a20d3c3df034e16bc2d88b73195103f60e980fd190e301a0ffc70f0e361f220f9c1f303f317042f085650dae163c39f85a70e8907de387870d0e121bec1e18d4f17f62d020f9c6d70e361d2a0f8c7a5190e1e9a0f4c6fd112e1cd2066c0cd05721d140b38746819b1f143a587c9025a0acc0668c8482bb07a41ff863303e1038e38185b90e7100f614c83d1081615e46ac8c2912c217842ef8d47007a13dc1f9850b0dd6038c0ae41f18e962fbc3c841e98e961c6c39c41e18e261bec031870283b71f2c3c7871b0e2101d61e2807483af0ad43c041d38e861ef43c486670f7507161ab835905e214aa0dec791190e1f220dbc7370f020ae438041b1878609820d4c3ff0efd02c612184830735011e6d28073016201940788c90800f0e1400c8007140e140c4c3804702de15644c282e30615069e463805f023d06961b585f0833335744f9418d8016004c063418981260fea0aec59b193504262b28bca80f30dfc0ae83b9021201e20aec0bf18160aba059c37109161262023c3d1008e0574363840901662d5c24d41138b82044a075c6a50d3a09e4438848901d501060c8804080af077402b40a383d6028a095cd210255061600c825c830700641f5416b80320b520a6cbe711a9008e2cb802282970064622413d8032320a089c0191749044600c82a281f3006414e40f780320a7a077c019172503ae00c8112818f313407d40b983b22a02026c229009902d600c825281670ecc3a840a3921e10c200cc08900321de2028c0911ae5006600c8297018e028c05982a7016a1df41e185c104e619dc33d866f0d5210942c3840b1aa60f941f18c2d0522086c02840b5979a02ce00c8be7018e02d405980eb0d421ab45ff867d0b3a02e416540eb8786031c21283e30e02363c3c040b381661df205cc28b0e2502ce00c80c7014631d414d8be7016602e410686ff029a1db205cc6fd029a1d72059c0b30cee2ffc61480eb18ee03ba05ac4b1018d028e05c80a281670b34155876d0e260c043ae40a380320a5c06382a7053602cc05182cd179a1df42058679016a0f3c1f38700816b02cc05a867b0d521dec1448772816b31bc16740a380320a6c06380b3016a1df461480eb014603be38983c507a9028e2df80a2816b12c41668b830f0102ce05980b50ed1031e00c82970ee102e65f3801880eb300463b401980321dfa023c503015a0e140234019826e052c1ff80f9055618cc05c8019195e1d1a00cc0b9018e0ffc319801901ee0e8c03a873f080a0dac39e40b981de03e41ff80b881f304f41ff80f90c661cea07cc13d01f205ac077c0ef018f052c06383ff017204420b5c79d09ea32ba063c0c70b7a0ffc00c853502220aac5918bcf079605242bb845102d60f1414383c70dce1a842c8859317fe17bc264843a82d734c413783c10dfa))) (q (q (ReplayFast.packedGroup 6 0x764454411783b22ec2089c1d90db504460ec8cb4821f07645b2410d83b23552084c1d910c5041e0ec8b74820707645b8410183b22dba07fc1fd0ebd03f60ec818081f307ec3af40eb83ea1d7a071c1ef0ebd034e0b7875e81a307640be40cd8a061d7a060c1d90a2502d6103875e816305cc3af40ad83b20442054c1d901f10296052875e80eb142c3af4063815a1d7a026c01904b6018c12d83bb043a0132031c01f0ebe355438a8c811b65018600a802880b304b402c40118022056c00f875f030a0b62008c2290022056c4fc80a902b602c45f38063003e053403a8107016a175c03040b597ce1b24059cc13005502c600a80a9803e04442ad40a380e203da04fcb370055027614181170fed02365178ac904562af203cc8cb112a08ac4624075803e023400c807902f200340bd843f00ea12143af402980f2007c00c8629011a007c3af802900e9023e047809d045a028c4ca409d922224ea047c8e503be07941168944810f209c047822d010d023e55c895303ba2a2a03ac08d00ea2802046c25b00e1021e472899a80f301e400f83bb022101e6043807900ea006400f81110e4208941138560810f01d4030407980ea01e400f875f136a212449c407980f2007c03a875f022217642e8808f013a021c3f8801f0ebe065c0468992810f007c3af8b71010e1f4c4d8409d803e2dc444789b0811f023c043809d013e07b41288946813f2ae41158ac4813b079c449408f8fba08c2046c22d0a1d01e600f80750222102c26e85dc80eb007c28983bb0bae22f400c8075044a2cdc00788a905a101d600f85130776175c2ed802b0b8e0d52039c3c504fa3022038c01f022101be1f78d3480cb2b2454b81df1619018e1e98063003e1d7c1dd85b711bd018e00f84dd0776253c00f8bb08023056c00f8da500e6004403187d511462ce2008c0110319018e0e388070381018600f81650ebd017e42382090ebd016615b80d1196500e60d08038809f029c18e85fa809302345cc404796c60e1459f8559095633b201ec1e51509008e12280b08043118c5b3401f8092008400c897f003e00543bf83ff004200640b582a50ab6008c12c803d01d5008e0108bcd004500f61e28242804700f400f80150f8e1d2401082b300460954388403d8046008400c82d5054a00f4023870e807b295c35086a516d202d409f4023839e0086024876f003e00543bf804f007a007c01184b50942008402c815500f20b6444e81ef03fa07ec38b85510a66136412f80cb173a213202cc15d0df6018c130404f807a007c10b80238042008c0de81ff03ae0862011c01f002a33f442780fc8043056c00f803d00e6118400a8023107232a466a8139009e00843c78059054a0adc090873880b31e343c187910f0a0f0c2c685bb0dd9008e00f8015007a056c0398ca919aa118409c804f00b2075c00f8015007a056c0398ca919aa013c48f802280b3018c010404f803e00f40ad8073195211846d2841b021a0b642fa823d00de09046028391071e03c40328c91187e023a01ec03d009333f43bc403d8ad6013c0db801f002a1dfc01e8cfd003e213c00a8129031614a402f84890b32300c293804f07fe012438187830f0e01640a94049803e00f40c58cfd109e005409485290b320424134801f06b60122027c01f007a33f400a815b034e0304101403d99fa00f43bc404994da2b1c0c9819b033a290c4818b731611011e5d68746807b007c00a81b10efd009e1648b0680471d2439c810f0e9500863e587910f921eac3da83ff0b9a2d4c0d2401f8042007c3bc8161109500860108023007a007c02380270af62d2c39f86fb07fa01d2013c047004e007c14c897f0e8d011e04e8020807b007c0ad8c3c8043008400f803d008e013c5a5874a808f1e4441a8738807b009c00f803d008e013c3898171054a33cc5b486a111361f242bd87b4807b008400f8047007a0a943818cf316d21a8444d8791032a1e1201ec2570f21009e0308047007a007c14c897f004e01c415b837b009101c601383c30b461bec13c80cd038607a2013c7130e96009c12a4061807a013e089801e807b008401e8047003e0f0c3c8878b0e0616fc0b38c77056a09e4377874f0dee1e0c1cc86a91a9e1e1201ec047003e102c0108299106a17042f085650e7222e438140238ede0086114801f008e00f401085e9008e07fc00f829912fe0084023804f00c20ad40114061808e00842c6801f0532012407f82850c5e102c0f9404f8df21d12011c04f050a0dec25980230e79013e277870704da008a024c6f90df5008600f80210f821f1441a80d28043011c00f8299004220d416987130f920a941e28d050cd6199435486d31a9e238c63887b50f560e643ae4021808e007c14c8021032a07dc3be8285081607e2010c047003e1c4c3e4802101fe09ac2c7862f08160f3c3da83e7189d011e6bc801e80470dc412640218f8a1d2c3e487ab0202163c1e1826d016630cc1f083fd0da61ed434c84330f71007e0108023003e018400c80470f961f0c3c781db0b7e0ad46cb859518920f9454e87a8808f018400f802302aa00641ff80470f221e2c2dd82b518ee06a437886f70f062fa43548c490b9e027c381878503aa12942a2874f04ea2b22023c04700921c6c3804049803e1e02023c061003e022401180191892075c02485bd07fe) (ReplayFast.packedGroup 6 0x34261847b08f2232c3674047803230e402340598f421e7402c873a80ab021403680b4807701543ce82850e09008e133826d0f39002e3e6803b0046257c00c8013001625bc03a80fd088234e4037403b83d6077458c8aad0026002c59a8077007608fc030407783d62c6400c800b166a004c0ee8aad01fa110469c8af9045e2c3203ac013007608fc0b5406f92b608bc4aa406d81222d7a033c6830851018e1ef821a80c32be411a89c880bf000403080ad007d01760a8891e808b077c022405b833a19d202bc19102d90036020806c801702b40058137001a00640ae80130212175c0808d2b010d002e02b84e1001600640ae8013021211b4080808e80af04dc006888b001600640ae81090026016c0f5805680b7043c009405792aa08b448b40239286077c4b5400b8032057405081090032049c02b81370062002c096805b0045015e2eb8057102a030202dc13d0bae04a4040818f1099008e00c85d7021204dc236812700460034009813f0171015e00c85d7115e053202ac27f04fa1c3a020c22900820272027c45f10fd012e0cc89f4809315e407b404787f2004a01fc0a301fe004c00c85d7006f02cc1684033866e0cb2011c55d0b1100860788016803b0ab4009826717a5004e00c876e800f004c00380f70001001e003877b003a10342e5803700ea054c0118021170e00fa010c037003a008c0a9806300ea001c3bd8323004200cc297815e806700cc4b5800300fe185c1a5880f03a100ce29d84cb0a5e00cc4b64021800e2a1455685450a8614ec5538aa9155e0e040108727061d00fe031841d06460d241fb8047007e2a1455685430a762aa462f8aae807f000c30b834b00fe00fc1618b26808f0fdc4a6896b0a8614ec4b48c5f12d900fe00180250c3e1b0c01f8ae500ae074201fc45309d900de00980a90001008e00c80750b0e177a00ec007003a054c071877b0a5e11c200ec40d02c200640ad4013800e004c29781550ef6100c501401382aa001c1bc80bf0632078c05e81c500fa012c0b783b90409001e1c2803f0026033403180d9003a004c09c8007170d00760df855880270e1400984ff003a2cfc02d814b024d0076009838509fe013c01f803706da00740678023009211bc02a80470b8901560098049024e13fc0a54049870a004c27f803f006e008c027836d003a033c2068377068201bc18d80490bca1a9c00c80fd087a118c2998474809305742828047893e02c423a4023881a041c06880ef00de2262009c03f070a004c0aa807d01b60374023801d870a00fc00e40138efe0e1401f809b004600dc00984f513721e04025836d003a055c02487788097029c0998094803b036c00e81470ffe041c02e404987fe05242bb84e11311011e025814e80470e1401f8037004600740aa8046803b0e1406d80a70039011e1c2803f006e008c0098047014e00740ab81510ef21dfc1ff87710e021e046c983c50efa336c25a8caa808f0e1401f80d90226155a01bc03700620362011c04901a2118c2a9401d80fa061a009c385003a004c2aa801d002602ac53580a70a3e01ec04d8988802702ac053803f070a1074234833f00920cc40118523035e30840b883fb0026050c0c3402380920db41c28023008e22342ab4047807e0e140b8801300ce01541db818680470e140dd8556803b0e1400e81030812045c1a3401d870a00fc06d815501360364089803100be11a4024811d037201dc03380470286025400b8409003a0cbc628848f01d1007600b8171004617cc00e404780ce2d0c3578d3d0282025201fc409008e00fc0078049016e059c09c806306362e1c00c892d00bd02de023803f001e01241c280d108c61562024c46901a2033201fc385008e02ec0a780b7002e00fc09c8345021a006405b817a808f02dc05d838501e6011c00b803f0275011e0798385008e154c231804902e606fc0be8191001e03f4031816502a2051408f801f0a6a2f24049812b09ea2a445808ac10c4a255a024c0bb016e03cc0698175002e04c420e804901a6006402f80c5094d011e0be80f3017e02dc05d83850242011c00c80d302ee05d4088801700be030c0588533088e310c61087f3043e05e42b140b1893e1202023c38501e6261407983850242011c05880bf0a6615640d78b73028a059208fc11f003e03da0bec0f3070a1c5a0b9c38502ce049c1a04121816e02ec26c84d702e103ce09083d1016e033409f84ff070a03cc684811d006205ca079c4ff016e02ec0ba801702f205f419e80f3073905f605b8019019a05ee09f85e282f3093c20880e8824302dc066813f08d202ec1c2812102e20cc40bc803101fa00642f141798176048405b80cd09e201ec1c284ff02f205c4198817282f302dc06684f100f60e1427f833f02e7037c0aa809b0bc505c620e8d2502df005c0a7817082430334234838502e603f400c812102de178a0b9c3f507de00dc0b8c03f0685008e628802301d105be19e833f072d05ae4aa8917046a25ba024c1d90091011e0ec804682cf0a4c3af4007800e1d7a00fc01f0ebd02060ec808082cb11843af416183b226320aec1d91465056e0ec862882a710cc3af414d83b22b3a09fc1d916f904f60ec813c8273261c3af413783b236ba096c1d9049504a60ec8182824f07645b1412383b233b2090c1d909b9047e681875e823b)) (q (ReplayFast.packedGroup 6 0xc008801901f23424032800301f20064684815d004e2dcc0088013047600ac00b800d03be2aa200bc0190006342407c815d000a004c4d68017021d00ae009800301f20064684815d004e08ec117800513922be400bc09b01ce2d3442d400d8026000c07c80191a120574013823b045e048c21f843d000a00440ef8543133e2a3c04d80e7169a30d43bd4003800a000c0088013003221a4435894312b6005c0188b73129a011c4b4803f12d6013c01589370372104c4b785af006a003408c89228057112c26581b308e60104328804505861b0c34d8317025e13a401c84010215005e001895b0026006449a82370456245c4aa80e70ec2248a002c00300220064009801f002e256c0158935047208dc115896f122e001445d402b802e007c0188046802f005c00f80191a12004406780ae804f00445588b3503be2ba200bc0170012007a00bc05f067e0cf400b802580260b44017802a802f175c0384009802224e400b89408007000c04b801102b2000c04b801100f5000e04b801900622dcc023803f001205fc2098b870892009c03f803b004a000c01b8324807701fc5968b270afa2cac01bc0d5007500960128adc8007132c01f80030c36187c34186c309d600dc026403b93e228044ff89fd0996150c5bb40378a862e145984027806200640048b87012e011c01f8011155a009c552800300ce186a004c0970062011c01f801916e600440dc800915522ab45428a5f0a8621e44bb80c913d9009e00880970062011c01f8aad06460ca41958aa7060a2a92004c097004e06e40c88031008e00fc00c8b73007a00245708a6915ca11cc2658037089600ec0214047803204740054009837200f4534801916e62b842398191007e2b94004854112f2032c56f403d812e009c0c8801916e6077401f803d008e014402985430a8e2cac108865d17560122029c1dd007e01fc59684cb1aed014613380128093032c4be4047807a077401f807f012e009c0c8801916e6004c0238b2d0082073421b82670426198413686b50071011e0ee8097004e064400989db00830d2c32e8267042500f60ee803f00fe025c01381b900322dcc53b8a790a86112c26580370c0200ee26581e506460ca4313830505ea2ca453a805b15bd00de00c8b7303ca004c0c881b905922b745928a730896276c32b834b0d6a197401c827f0425009e008801915922a5c0ee803f016a2c345b98b0b0a8600dc5c38026806f2c342258543099606440dc8a6f08e6016c02282f50646189c4424035802623e448b4017802224e446488b0801700440058ae5007a2532008c035002201240718017006a00dc082805302a208ca01bc03b006e00d40088049003e072c02c403b806e00d40088040806f028c01b85c10836024c0288530806f028c2e080490bea167c01a801101c600fc00b80570aa2011c44e8756806b0124051801f006a170401b8cd1003500de0248019006e038c009853105ce0fe201ac049003e00840098089012600ec27a80550ef21c0402480a3004200fc075801300e60fa41fe835d0bf600d202ac049003e1dc2029c049007e1544023877a806f01240718019187200da023c047165e2cb429d8ae0804b00942148b79013101260548117123a028a01bc013003200da023c67f15ca14dc2a18ae68043004400c830f014500460088049008d00460088020809f25ac2a18968809b2c9c2a18b24808f00441ef80190026319c2d78c5b0b2e011c5c6809e808f004c00c812516e6088c20a401187be004c02380110b5e316c09281bf05a100460088048808f028c2bc80a3008e165c03185af097212bc2e2827b1411011e05183df0b620e4c6ac4041803a004c3a589b30e8d00d604187b0805f00640768ba080430134051401b803602a401f8d1f0145006e00c8c39002600ec6b140178026022400f804700ee091c03c801700da0084017801b022a046c1c980f101ea343c0278bbd071201aa00dc013008e006c03b402f814601dc2e8803f0026011c12380790bb20152010c013008e028c03b824700f217442ec803f00aa0224009801f0146011c03b8247002e01b40178119038211f408d811500f217442ec845f0ce215cc010844700a62d5c15e83bd0bf21682017c0130037091c02540178026011c0518077048e01e42e885d9003e005c01a8085011a0db400d8191005e00ec1c9838f00ea01bc68782f50a0d006e02e8019008e005c00980a300ee091c03c85d90ba2021401a836d011a007c22f842b008201842b98393071e29140478d0f1346064c2238bc514dd005e0238077048e00fc00f8013011a01f400b802f00820e4c5228a6f110a006c583402f8032011c05180770026091c03c80810ba2176401f80550041005e03d807d0026011c0518077048e01e42e885d9007e00640e0802f00aa021c00b806901f5021e2e885d901ca062203ec013008e028c03b8247003e01e42e885d908be00fc23e807d0322021c2b9839300aa111c047802101c200ec17a806e811f004c02380a300ee091c04680790ba2176401f801f00aa008401d8074810f0064023808180ba10aa03ec47d08be00642608169189210aa03dc03f016901de0518047007e004c00c88910055008607a802080eb14d45228b070bda18fc321406f948a2984583406d82c6012a023c013008e0b42030c019177a) (q (ReplayFast.packedGroup 2 0x1dc2001c0a90006004400c80a304b60054014800500161f3c06b80df02b2174c019811d0116003c09a8835000d001605180150052103400280090bae0cf401240058146096c00880191a1202ba001c003002e033c002800d005a004c00c80a5018e039c0254017801a000c00980cf1ab5001600280a8801b) (ReplayFast.packedGroup 1 0x10042000c00f801300460014001801f09ea0afa002c003003e001402e801a800b1cdc001801f003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18740 : (runProg 6 (evenMask 217) (s18740,get4 s18740 0) p18740).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h23 h27 h29 h30 h64 h72 h78 h87 h88 h92 h93 h106 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u91 := (R u27 Z1360 27)
  have u42 := (R u106 Z2155 106)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4133 u14 14) u23 23) u78 78) u87 87)
  have u81 := (R (R (R (R Z4134 u14 14) u23 23) u78 78) u87 87)
  have u33 := (R (R (R (R Z4135 u14 14) u23 23) u78 78) u87 87)
  have u97 := (R (R (R (R Z4136 u14 14) u23 23) u78 78) u87 87)
  have u105 := (R u109 (R u107 (R u106 Z2129 106) 107) 109)
  have good : Claims4 f s18740 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5390,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1141,(R (R (R Z7394 u16 16) u64 64) u128 128),Z1141,Z1141⟩,(R u45 Z2337 45),Z3318⟩,⟨⟨(R u1 Z206 1),Z6184,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1427,(R Z7574 u88 88),Z1427,Z1427⟩,(R u113 Z2614 113),Z3633⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z6843 u92 92),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1862,(R Z7745 u92 92),Z1862,Z1862⟩,Z2775,(R (R (R (R Z4907 u14 14) u23 23) u78 78) u87 87)⟩,⟨⟨(R Z934 u81 81),(R (R (R Z7187 u16 16) u64 64) u128 128),(R Z934 u81 81),(R Z934 u81 81)⟩,(R u72 Z2088 72),(R u106 Z2988 106),(R (R (R (R Z5114 u14 14) u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5430 u23 23) u87 87),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1301 u81 81) u91 91) u93 93),(R Z7423 u88 88),(R (R (R Z1301 u81 81) u91 91) u93 93),(R (R (R Z1301 u81 81) u91 91) u93 93)⟩,(R Z2456 u64 64),Z3382⟩,⟨⟨(R Z272 u14 14),Z6388,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R (R Z1569 u78 78) u93 93),(R (R (R Z7604 u30 30) u64 64) u128 128),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,Z2662,Z3758⟩,⟨⟨Z613,(R Z6928 u16 16),Z613,Z613⟩,⟨(R Z1939 u97 97),(R (R Z7817 u64 64) u128 128),(R Z1939 u97 97),(R Z1939 u97 97)⟩,Z2816,Z4963⟩,⟨⟨Z998,(R Z7227 u88 88),Z998,Z998⟩,(R u43 Z2214 43),(R Z3047 u91 91),(R (R Z5156 u14 14) u78 78)⟩⟩,⟨⟨⟨Z88,Z5787,Z88,Z88⟩,⟨Z1339,(R Z7449 u92 92),Z1339,Z1339⟩,(R u113 Z2508 113),Z3491⟩,⟨⟨(R Z352 u87 87),(R (R (R Z6492 u64 64) u88 88) u128 128),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R (R Z1621 u91 91) u93 93),(R (R Z7644 u88 88) u92 92),(R (R Z1621 u91 91) u93 93),(R (R Z1621 u91 91) u93 93)⟩,Z2678,Z3816⟩,⟨⟨Z751,Z6967,Z751,Z751⟩,Z1990,Z2852,(R (R Z5066 u14 14) u78 78)⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R (R (R Z7256 u64 64) u92 92) u128 128),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,(R u43 Z2247 43),(R u109 Z3134 109),(R (R Z5187 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z6076,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u27 Z1383 27),(R (R Z7502 u88 88) u92 92),(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u113 Z2551 113),Z3547⟩,⟨⟨(R u1 Z414 1),(R (R Z6700 u64 64) u128 128),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1756 u33 33) u42 42),(R (R (R Z7681 u64 64) u88 88) u128 128),(R (R Z1756 u33 33) u42 42),(R (R Z1756 u33 33) u42 42)⟩,Z2734,Z3868⟩,⟨⟨(R u72 Z823 72),Z7012,(R u72 Z823 72),(R u72 Z823 72)⟩,Z2051,(R u113 Z2937 113),(R (R Z5089 u14 14) u78 78)⟩,⟨⟨Z1101,(R (R Z7323 u16 16) u30 30),Z1101,Z1101⟩,(R u45 Z2298 45),(R Z3207 u128 128),(R (R Z5233 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5396,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z1145 u88 88),(R Z7401 u92 92),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u109 (R u106 Z2360 106) 109),Z3328⟩,⟨⟨(R u65 Z227 65),(R (R Z6260 u16 16) u30 30),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1431,Z7580,Z1431,Z1431⟩,Z2628,Z3641⟩,⟨⟨(R u107 Z551 107),(R (R Z6868 u64 64) u128 128),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1882,(R Z7761 u92 92),Z1882,Z1882⟩,Z2779,(R (R Z4913 u14 14) u78 78)⟩,⟨⟨(R (R (R Z984 u81 81) u87 87) u91 91),(R Z7192 u92 92),(R (R (R Z984 u81 81) u87 87) u91 91),(R (R (R Z984 u81 81) u87 87) u91 91)⟩,(R u72 Z2094 72),Z2994,(R (R Z5122 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5503,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1307,(R Z7429 u88 88),Z1307,Z1307⟩,(R (R Z2460 u16 16) u64 64),Z3420⟩,⟨⟨(R u72 Z285 72),Z6428,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u29 Z1575 29),(R (R Z7626 u64 64) u128 128),(R u29 Z1575 29),(R u29 Z1575 29)⟩,Z2666,Z3762⟩,⟨⟨(R Z617 u92 92),Z6935,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1959,(R (R Z7836 u64 64) u128 128),Z1959,Z1959⟩,Z2834,Z4986⟩,⟨⟨Z1002,(R Z7234 u88 88),Z1002,Z1002⟩,(R u107 Z2227 107),(R Z3077 u64 64),(R (R Z5163 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5996 u30 30),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1350,(R Z7457 u30 30),Z1350,Z1350⟩,Z2522,Z3498⟩,⟨⟨(R u72 Z384 72),(R Z6556 u92 92),(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1630,(R (R (R (R Z7651 u64 64) u88 88) u92 92) u128 128),Z1630,Z1630⟩,(R u49 Z2682 49),Z3830⟩,⟨⟨Z773,(R (R Z6973 u30 30) u88 88),Z773,Z773⟩,Z1994,Z2867,(R (R Z5071 u14 14) u78 78)⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R (R Z7289 u64 64) u128 128),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,(R u43 Z2251 43),(R u109 Z3145 109),(R (R Z5191 u14 14) u78 78)⟩⟩,⟨⟨⟨Z175,(R (R Z6097 u64 64) u128 128),Z175,Z175⟩,⟨(R u27 Z1415 27),(R (R (R Z7511 u64 64) u88 88) u128 128),(R u27 Z1415 27),(R u27 Z1415 27)⟩,(R u113 Z2555 113),Z3575⟩,⟨⟨(R Z455 u105 105),(R Z6784 u30 30),(R Z455 u105 105),(R Z455 u105 105)⟩,⟨(R u43 Z1789 43),(R (R (R Z7687 u64 64) u88 88) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2756,Z3878⟩,⟨⟨(R Z905 u17 17),(R (R Z7030 u64 64) u128 128),(R Z905 u17 17),(R Z905 u17 17)⟩,Z2057,(R Z2970 u42 42),(R (R Z5098 u14 14) u78 78)⟩,⟨⟨Z1108,(R Z7328 u16 16),Z1108,Z1108⟩,(R u45 Z2311 45),Z3211,Z5309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5402,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1222 u8 8) u23 23),(R Z7411 u88 88),(R (R Z1222 u8 8) u23 23),(R (R Z1222 u8 8) u23 23)⟩,(R u45 (R u43 Z2393 43) 45),Z3353⟩,⟨⟨(R u65 Z237 65),Z6320,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u29 Z1489 29) u30 30),(R Z7589 u92 92),(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,Z2648,Z3680⟩,⟨⟨(R Z588 u16 16),(R Z6905 u88 88),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1888,(R (R (R Z7775 u30 30) u64 64) u128 128),Z1888,Z1888⟩,Z2783,(R (R Z4919 u14 14) u78 78)⟩,⟨⟨Z989,Z7200,Z989,Z989⟩,(R u106 Z2200 106),(R u43 Z3011 43),(R (R Z5126 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5565 u23 23) u87 87),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1315,(R Z7434 u92 92),Z1315,Z1315⟩,(R Z2485 u128 128),Z3439⟩,⟨⟨Z300,(R Z6452 u88 88),Z300,Z300⟩,⟨Z1582,(R (R Z7632 u64 64) u128 128),Z1582,Z1582⟩,Z2670,Z3793⟩,⟨⟨(R u109 Z657 109),Z6942,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1979,(R (R Z7848 u64 64) u128 128),Z1979,Z1979⟩,(R Z2838 u87 87),Z5018⟩,⟨⟨Z1006,Z7240,Z1006,Z1006⟩,(R u107 Z2235 107),(R (R Z3101 u92 92) u128 128),(R (R Z5169 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6024,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1355 u92 92),(R (R Z7467 u64 64) u128 128),(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u49 Z2527 49),Z3506⟩,⟨⟨(R u72 Z392 72),(R Z6592 u30 30),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1654,(R (R (R (R Z7659 u30 30) u64 64) u88 88) u128 128),Z1654,Z1654⟩,(R u113 Z2712 113),Z3854⟩,⟨⟨(R u72 Z808 72),Z6984,(R u72 Z808 72),(R u72 Z808 72)⟩,Z2017,(R (R Z2888 u88 88) u128 128),(R (R Z5078 u14 14) u78 78)⟩,⟨⟨(R (R (R Z1090 u81 81) u87 87) u93 93),(R (R Z7298 u16 16) u30 30),(R (R (R Z1090 u81 81) u87 87) u93 93),(R (R (R Z1090 u81 81) u87 87) u93 93)⟩,(R u107 (R u106 Z2271 106) 107),Z3191,Z5201⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z6124 u88 88),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u27 Z1419 27),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u27 Z1419 27),(R u27 Z1419 27)⟩,(R u49 Z2576 49),Z3591⟩,⟨⟨(R u106 Z489 106),Z6801,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u107 Z1827 107),(R (R (R Z7696 u64 64) u92 92) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2763,Z3882⟩,⟨⟨Z921,(R Z7055 u16 16),Z921,Z921⟩,Z2066,Z2976,(R (R (R (R Z5105 u14 14) u23 23) u78 78) u87 87)⟩,⟨⟨Z1127,(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),Z1127,Z1127⟩,(R u109 Z2317 109),(R Z3236 u64 64),(R (R Z5339 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5418 u23 23) u87 87),Z35,Z35⟩,⟨(R Z1227 u8 8),Z7415,(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R u109 (R u107 Z2419 107) 109),Z3373⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z6372,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1560,(R Z7598 u30 30),Z1560,Z1560⟩,Z2654,Z3716⟩,⟨⟨Z602,(R Z6917 u16 16),Z602,Z602⟩,⟨(R u109 Z1918 109),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2787,Z4942⟩,⟨⟨Z994,(R Z7217 u92 92),Z994,Z994⟩,(R u106 (R Z2204 u105 105) 106),(R u107 Z3031 107),(R (R Z5152 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5630,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1322,(R (R Z7443 u64 64) u128 128),Z1322,Z1322⟩,(R u49 Z2495 49),Z3465⟩,⟨⟨(R u72 Z330 72),(R Z6468 u88 88),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R u27 Z1591 27),(R Z7639 u88 88),(R u27 Z1591 27),(R u27 Z1591 27)⟩,Z2674,Z3800⟩,⟨⟨(R Z746 u16 16),(R Z6959 u88 88),(R Z746 u16 16),(R Z746 u16 16)⟩,Z1985,Z2843,(R (R Z5060 u14 14) u78 78)⟩,⟨⟨Z1018,(R (R Z7248 u30 30) u92 92),Z1018,Z1018⟩,(R u107 Z2239 107),Z3105,(R (R Z5177 u14 14) u78 78)⟩⟩,⟨⟨⟨Z161,(R Z6040 u16 16),Z161,Z161⟩,⟨(R u27 Z1362 27),(R (R Z7485 u64 64) u128 128),(R u27 Z1362 27),(R u27 Z1362 27)⟩,(R u49 Z2531 49),Z3524⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z6660,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z7666 u64 64) u88 88) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,(R u113 Z2719 113),Z3861⟩,⟨⟨Z813,(R Z6997 u92 92),Z813,Z813⟩,Z2046,(R (R Z2892 u88 88) u128 128),(R (R Z5085 u14 14) u78 78)⟩,⟨⟨Z1095,(R (R (R Z7319 u16 16) u64 64) u128 128),Z1095,Z1095⟩,(R u107 Z2275 107),Z3203,(R (R Z5222 u23 23) u87 87)⟩⟩,⟨⟨⟨Z191,Z6152,Z191,Z191⟩,⟨(R u27 Z1423 27),(R (R Z7563 u64 64) u128 128),(R u27 Z1423 27),(R u27 Z1423 27)⟩,(R u113 Z2603 113),Z3616⟩,⟨⟨(R u106 Z505 106),(R Z6821 u88 88),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1850,(R (R Z7729 u64 64) u128 128),Z1850,Z1850⟩,Z2770,Z3886⟩,⟨⟨(R Z930 u81 81),(R (R (R Z7117 u64 64) u88 88) u128 128),(R Z930 u81 81),(R Z930 u81 81)⟩,(R u72 Z2079 72),(R u106 Z2984 106),(R (R (R (R Z5110 u14 14) u23 23) u78 78) u87 87)⟩,⟨⟨Z1131,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z1131,Z1131⟩,(R u109 Z2327 109),(R Z3261 u128 128),Z5381⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5392,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1142 u88 88),(R (R (R Z7396 u16 16) u64 64) u128 128),(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u109 (R u106 Z2356 106) 109),Z3322⟩,⟨⟨(R u65 Z221 65),Z6216,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1428,(R Z7576 u88 88),Z1428,Z1428⟩,(R u113 Z2616 113),Z3635⟩,⟨⟨(R u107 Z542 107),(R Z6846 u92 92),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1875,(R Z7746 u92 92),Z1875,Z1875⟩,Z2776,(R (R Z4908 u14 14) u78 78)⟩,⟨⟨Z936,Z7189,Z936,Z936⟩,(R u72 Z2090 72),(R u106 Z2989 106),(R (R Z5118 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5440,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1302 u81 81) u91 91) u93 93),(R (R Z7424 u88 88) u92 92),(R (R (R Z1302 u81 81) u91 91) u93 93),(R (R (R Z1302 u81 81) u91 91) u93 93)⟩,(R Z2457 u16 16),Z3388⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R Z6404 u88 88),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R (R Z1570 u78 78) u93 93),(R (R Z7611 u64 64) u128 128),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,Z2663,Z3759⟩,⟨⟨(R Z614 u92 92),(R (R (R Z6931 u16 16) u64 64) u128 128),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1943,(R (R Z7822 u64 64) u128 128),Z1943,Z1943⟩,Z2818,(R (R Z4966 u23 23) u87 87)⟩,⟨⟨Z999,(R (R Z7228 u88 88) u92 92),Z999,Z999⟩,(R u43 Z2222 43),Z3052,(R (R Z5157 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5964,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1341,(R Z7451 u92 92),Z1341,Z1341⟩,(R u113 Z2511 113),Z3493⟩,⟨⟨(R u72 Z380 72),Z6520,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R (R Z1622 u87 87) u93 93),(R (R Z7647 u88 88) u92 92),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,Z2679,Z3817⟩,⟨⟨Z753,(R (R Z6970 u64 64) u128 128),Z753,Z753⟩,Z1991,Z2853,(R (R Z5068 u14 14) u78 78)⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R Z7263 u30 30),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,(R u43 Z2248 43),(R u109 Z3137 109),(R (R Z5188 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z6084,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u27 Z1384 27),(R (R Z7503 u30 30) u88 88),(R u27 Z1384 27),(R u27 Z1384 27)⟩,(R u113 Z2552 113),Z3550⟩,⟨⟨(R u65 Z434 65),(R (R Z6708 u64 64) u128 128),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u106 Z1768 106),(R Z7683 u88 88),(R u106 Z1768 106),(R u106 Z1768 106)⟩,Z2748,Z3873⟩,⟨⟨(R Z826 u78 78),(R (R Z7015 u64 64) u128 128),(R Z826 u78 78),(R Z826 u78 78)⟩,Z2052,(R Z2942 u105 105),(R (R Z5093 u14 14) u78 78)⟩,⟨⟨Z1102,(R Z7325 u16 16),Z1102,Z1102⟩,(R u45 Z2300 45),(R Z3208 u128 128),(R (R Z5234 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5398,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1147 u88 88),(R Z7402 u30 30),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u109 (R u106 Z2361 106) 109),Z3339⟩,⟨⟨(R u65 Z231 65),(R Z6276 u16 16),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1432,Z7584,Z1432,Z1432⟩,Z2645,Z3654⟩,⟨⟨(R u107 Z556 107),(R (R Z6877 u64 64) u128 128),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1885,(R (R (R Z7762 u64 64) u92 92) u128 128),Z1885,Z1885⟩,Z2780,(R (R Z4916 u14 14) u78 78)⟩,⟨⟨(R (R Z985 u81 81) u87 87),(R Z7193 u30 30),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,(R u72 Z2095 72),Z2999,(R (R Z5123 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5518 u23 23) u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1309,(R Z7430 u88 88),Z1309,Z1309⟩,(R Z2482 u128 128),Z3432⟩,⟨⟨(R u72 Z286 72),Z6432,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u29 Z1576 29),Z7628,(R u29 Z1576 29),(R u29 Z1576 29)⟩,Z2667,Z3763⟩,⟨⟨(R u45 Z631 45),(R Z6936 u92 92),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1962,(R (R Z7839 u64 64) u128 128),Z1962,Z1962⟩,(R Z2835 u87 87),Z4988⟩,⟨⟨Z1003,(R Z7236 u88 88),Z1003,Z1003⟩,(R u107 Z2228 107),(R Z3078 u64 64),(R (R Z5164 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6008,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1351,(R Z7459 u30 30),Z1351,Z1351⟩,(R u49 Z2523 49),Z3500⟩,⟨⟨(R u72 Z386 72),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z7653 u30 30) u88 88),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u49 Z2688 49),Z3847⟩,⟨⟨Z774,(R Z6978 u88 88),Z774,Z774⟩,Z1995,Z2869,(R (R Z5072 u14 14) u78 78)⟩,⟨⟨Z1042,(R (R Z7292 u64 64) u128 128),Z1042,Z1042⟩,(R u43 Z2252 43),Z3158,(R (R Z5192 u14 14) u78 78)⟩⟩,⟨⟨⟨Z176,(R (R Z6099 u64 64) u128 128),Z176,Z176⟩,⟨(R u27 Z1416 27),(R Z7526 u92 92),(R u27 Z1416 27),(R u27 Z1416 27)⟩,(R u113 Z2556 113),Z3578⟩,⟨⟨Z459,(R (R Z6792 u64 64) u128 128),Z459,Z459⟩,⟨(R u107 Z1815 107),(R (R Z7688 u30 30) u92 92),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2757,Z3879⟩,⟨⟨(R Z906 u17 17),(R (R Z7033 u64 64) u128 128),(R Z906 u17 17),(R Z906 u17 17)⟩,Z2060,(R Z2971 u42 42),(R (R Z5099 u14 14) u78 78)⟩,⟨⟨Z1111,(R Z7330 u16 16),Z1111,Z1111⟩,(R u45 Z2312 45),(R Z3232 u64 64),(R (R Z5313 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5408,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1223 u23 23),Z7412,(R Z1223 u23 23),(R Z1223 u23 23)⟩,(R u45 (R u43 Z2394 43) 45),Z3357⟩,⟨⟨(R u65 Z239 65),Z6336,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u29 Z1490 29) u30 30),(R Z7593 u92 92),(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,Z2650,Z3684⟩,⟨⟨(R Z590 u16 16),Z6913,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1889,(R (R (R Z7781 u30 30) u64 64) u128 128),Z1889,Z1889⟩,Z2784,(R (R Z4920 u14 14) u78 78)⟩,⟨⟨Z990,(R (R Z7201 u64 64) u128 128),Z990,Z990⟩,(R u106 Z2201 106),(R u43 Z3016 43),(R (R Z5148 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5583 u23 23) u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1316,Z7436,Z1316,Z1316⟩,(R Z2486 u128 128),Z3460⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R (R Z6456 u88 88) u92 92),(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨(R u29 (R u27 Z1584 27) 29),(R (R Z7633 u88 88) u92 92),(R u29 (R u27 Z1584 27) 29),(R u29 (R u27 Z1584 27) 29)⟩,Z2671,Z3794⟩,⟨⟨(R u109 Z659 109),Z6944,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1981,(R (R Z7850 u64 64) u128 128),Z1981,Z1981⟩,(R Z2839 u87 87),Z5020⟩,⟨⟨Z1007,Z7244,Z1007,Z1007⟩,(R u107 Z2236 107),(R Z3102 u92 92),(R (R Z5170 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6028 u64 64) u128 128),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1356 u92 92),(R (R Z7473 u64 64) u128 128),(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u49 Z2528 49),Z3517⟩,⟨⟨(R u72 Z394 72),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R (R Z1672 u88 88) u92 92),(R Z7660 u88 88),(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,(R u113 Z2713 113),Z3858⟩,⟨⟨Z809,Z6988,Z809,Z809⟩,Z2032,(R Z2889 u88 88),(R (R Z5080 u14 14) u78 78)⟩,⟨⟨(R (R Z1091 u81 81) u87 87),(R Z7303 u16 16),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,(R u107 (R u106 Z2272 106) 107),Z3193,Z5203⟩⟩,⟨⟨⟨(R u72 Z184 72),(R Z6136 u30 30),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u27 Z1420 27),(R (R Z7551 u64 64) u128 128),(R u27 Z1420 27),(R u27 Z1420 27)⟩,(R u49 Z2579 49),Z3596⟩,⟨⟨(R u106 Z495 106),(R Z6809 u30 30),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u107 Z1828 107),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2764,Z3883⟩,⟨⟨Z922,(R (R (R Z7067 u16 16) u64 64) u128 128),Z922,Z922⟩,(R Z2072 u8 8),(R u106 Z2978 106),(R (R (R (R Z5106 u14 14) u23 23) u78 78) u87 87)⟩,⟨⟨Z1128,(R (R (R Z7352 u16 16) u64 64) u128 128),Z1128,Z1128⟩,(R u109 Z2320 109),Z3252,Z5342⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5426 u23 23) u87 87),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1254,Z7419,Z1254,Z1254⟩,(R u109 (R u107 Z2420 107) 109),Z3375⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z6376,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1563,(R Z7599 u30 30),Z1563,Z1563⟩,Z2659,Z3722⟩,⟨⟨Z604,(R Z6919 u16 16),Z604,Z604⟩,⟨(R u109 Z1924 109),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2795,Z4943⟩,⟨⟨Z995,Z7223,Z995,Z995⟩,(R u106 (R Z2205 u105 105) 106),(R u107 Z3033 107),(R (R Z5153 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5644,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1323,(R (R Z7444 u30 30) u92 92),Z1323,Z1323⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3467⟩,⟨⟨(R u72 Z331 72),(R Z6472 u88 88),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1608,(R Z7641 u88 88),Z1608,Z1608⟩,Z2675,Z3810⟩,⟨⟨(R Z747 u16 16),Z6960,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1987,Z2844,(R (R Z5063 u14 14) u78 78)⟩,⟨⟨Z1019,(R Z7249 u92 92),Z1019,Z1019⟩,(R u107 Z2240 107),(R u45 Z3108 45),(R (R Z5184 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z6044,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u27 Z1365 27),(R (R Z7488 u64 64) u128 128),(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u49 Z2532 49),Z3525⟩,⟨⟨(R (R u72 Z403 72) u88 88),Z6684,(R (R u72 Z403 72) u88 88),(R (R u72 Z403 72) u88 88)⟩,⟨Z1731,(R Z7667 u88 88),Z1731,Z1731⟩,(R u113 Z2720 113),Z3863⟩,⟨⟨(R u72 Z820 72),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u72 Z820 72),(R u72 Z820 72)⟩,Z2047,(R u49 Z2902 49),(R (R Z5086 u14 14) u78 78)⟩,⟨⟨Z1096,(R (R Z7320 u16 16) u88 88),Z1096,Z1096⟩,(R u107 Z2276 107),Z3204,(R (R Z5225 u23 23) u87 87)⟩⟩,⟨⟨⟨Z194,Z6156,Z194,Z194⟩,⟨Z1424,(R Z7567 u88 88),Z1424,Z1424⟩,(R u113 Z2604 113),Z3618⟩,⟨⟨(R Z506 u78 78),(R Z6824 u88 88),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1853,(R (R Z7732 u64 64) u128 128),Z1853,Z1853⟩,Z2771,(R (R Z4904 u14 14) u78 78)⟩,⟨⟨(R Z931 u81 81),(R (R (R Z7144 u30 30) u64 64) u128 128),(R Z931 u81 81),(R Z931 u81 81)⟩,(R u72 Z2082 72),Z2985,(R (R (R (R Z5111 u14 14) u23 23) u78 78) u87 87)⟩,⟨⟨Z1138,(R (R (R Z7376 u16 16) u64 64) u128 128),Z1138,Z1138⟩,(R u109 (R Z2328 u105 105) 109),(R Z3262 u128 128),Z5382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5393,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1143 u88 88),(R (R (R Z7397 u16 16) u64 64) u128 128),(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u109 Z2357 109),Z3324⟩,⟨⟨(R u65 Z225 65),Z6220,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1429,(R (R (R Z7577 u64 64) u88 88) u128 128),Z1429,Z1429⟩,(R u113 Z2617 113),Z3637⟩,⟨⟨(R u107 Z545 107),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1876,(R (R (R Z7747 u64 64) u92 92) u128 128),Z1876,Z1876⟩,Z2777,(R (R Z4911 u14 14) u78 78)⟩,⟨⟨(R (R Z959 u17 17) u23 23),(R Z7190 u88 88),(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,(R u72 Z2091 72),Z2990,(R (R Z5119 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5477,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1304 u81 81) u91 91),(R (R Z7425 u30 30) u88 88),(R (R Z1304 u81 81) u91 91),(R (R Z1304 u81 81) u91 91)⟩,(R (R Z2458 u16 16) u64 64),Z3417⟩,⟨⟨(R u72 Z276 72),(R Z6416 u30 30),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1572,(R (R Z7617 u64 64) u128 128),Z1572,Z1572⟩,Z2664,Z3760⟩,⟨⟨(R Z615 u92 92),Z6933,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1955,(R (R Z7826 u64 64) u128 128),Z1955,Z1955⟩,Z2819,(R (R Z4969 u23 23) u87 87)⟩,⟨⟨Z1000,(R (R Z7229 u30 30) u88 88),Z1000,Z1000⟩,(R u43 Z2224 43),Z3067,(R (R Z5160 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5980,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1342,(R (R (R Z7452 u64 64) u92 92) u128 128),Z1342,Z1342⟩,(R u113 Z2515 113),Z3495⟩,⟨⟨(R u72 Z381 72),(R (R Z6532 u64 64) u128 128),(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R (R (R Z1624 u87 87) u91 91) u93 93),(R (R Z7648 u88 88) u92 92),(R (R (R Z1624 u87 87) u91 91) u93 93),(R (R (R Z1624 u87 87) u91 91) u93 93)⟩,Z2680,Z3823⟩,⟨⟨Z758,(R Z6971 u88 88),Z758,Z758⟩,Z1992,Z2856,(R (R Z5069 u14 14) u78 78)⟩,⟨⟨(R Z1038 u88 88),(R (R (R Z7264 u30 30) u64 64) u128 128),(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u43 Z2249 43),(R u109 Z3139 109),(R (R Z5189 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u72 Z172 72),Z6092,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u27 Z1385 27),(R Z7504 u88 88),(R u27 Z1385 27),(R u27 Z1385 27)⟩,(R u113 Z2553 113),Z3572⟩,⟨⟨(R u65 Z437 65),(R Z6766 u16 16),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u106 Z1774 106),(R (R (R Z7684 u64 64) u88 88) u128 128),(R u106 Z1774 106),(R u106 Z1774 106)⟩,Z2749,Z3874⟩,⟨⟨Z883,(R (R Z7021 u64 64) u128 128),Z883,Z883⟩,Z2054,Z2946,(R (R Z5094 u14 14) u78 78)⟩,⟨⟨Z1105,(R Z7326 u16 16),Z1105,Z1105⟩,(R u45 Z2301 45),Z3209,Z5244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5399,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1212,Z7406,Z1212,Z1212⟩,(R u109 Z2363 109),Z3351⟩,⟨⟨(R u65 Z232 65),(R Z6284 u16 16),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1433,Z7586,Z1433,Z1433⟩,Z2646,Z3656⟩,⟨⟨Z565,Z6902,Z565,Z565⟩,⟨Z1886,(R (R (R Z7765 u64 64) u92 92) u128 128),Z1886,Z1886⟩,Z2781,(R (R Z4917 u14 14) u78 78)⟩,⟨⟨(R (R Z986 u81 81) u91 91),Z7194,(R (R Z986 u81 81) u91 91),(R (R Z986 u81 81) u91 91)⟩,Z2096,(R u43 Z3005 43),(R (R Z5124 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5548 u23 23) u87 87),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1310,(R Z7432 u88 88),Z1310,Z1310⟩,Z2483,Z3434⟩,⟨⟨(R u72 Z289 72),Z6444,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u27 Z1578 27),(R (R Z7629 u64 64) u128 128),(R u27 Z1578 27),(R u27 Z1578 27)⟩,Z2668,Z3764⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z6937 u30 30),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1972,(R (R Z7845 u64 64) u128 128),Z1972,Z1972⟩,(R Z2836 u87 87),Z5012⟩,⟨⟨Z1004,(R (R (R Z7237 u64 64) u88 88) u128 128),Z1004,Z1004⟩,(R u107 Z2229 107),(R Z3099 u128 128),(R (R Z5165 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6012,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1352,(R (R (R Z7460 u30 30) u64 64) u128 128),Z1352,Z1352⟩,(R u49 Z2525 49),Z3501⟩,⟨⟨(R u72 Z388 72),(R Z6576 u30 30),(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z7655 u30 30) u88 88),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u49 Z2694 49),Z3848⟩,⟨⟨Z775,(R (R (R Z6981 u64 64) u88 88) u128 128),Z775,Z775⟩,Z1996,Z2872,(R (R (R (R Z5074 u14 14) u23 23) u78 78) u87 87)⟩,⟨⟨(R (R Z1065 u17 17) u23 23),(R Z7294 u16 16),(R (R Z1065 u17 17) u23 23),(R (R Z1065 u17 17) u23 23)⟩,(R u107 (R u106 Z2269 106) 107),(R (R Z3181 u30 30) u64 64),(R (R Z5194 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u72 Z178 72),(R (R Z6100 u64 64) u128 128),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u27 Z1417 27),(R Z7529 u92 92),(R u27 Z1417 27),(R u27 Z1417 27)⟩,(R u113 Z2557 113),Z3579⟩,⟨⟨(R Z483 u42 42),(R Z6794 u88 88),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u107 Z1818 107),(R Z7693 u92 92),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2759,Z3880⟩,⟨⟨(R Z907 u17 17),(R (R Z7035 u64 64) u128 128),(R Z907 u17 17),(R Z907 u17 17)⟩,Z2061,Z2973,(R (R Z5101 u14 14) u78 78)⟩,⟨⟨Z1114,(R (R (R Z7331 u16 16) u64 64) u128 128),Z1114,Z1114⟩,(R u109 Z2315 109),(R Z3234 u64 64),Z5324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5409,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1224 u8 8) u23 23),(R Z7413 u92 92),(R (R Z1224 u8 8) u23 23),(R (R Z1224 u8 8) u23 23)⟩,(R u45 (R u43 Z2395 43) 45),Z3359⟩,⟨⟨Z244,(R (R Z6348 u64 64) u128 128),Z244,Z244⟩,⟨Z1556,(R Z7595 u92 92),Z1556,Z1556⟩,Z2651,Z3688⟩,⟨⟨Z592,Z6915,Z592,Z592⟩,⟨(R u45 Z1892 45),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2785,Z4934⟩,⟨⟨Z991,(R Z7215 u88 88),Z991,Z991⟩,(R u106 (R Z2202 u105 105) 106),(R u43 (R u27 Z3018 27) 43),(R (R Z5149 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5584 u23 23) u87 87),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1317,Z7440,Z1317,Z1317⟩,(R u49 Z2490 49),Z3462⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R (R Z6460 u30 30) u88 88),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R u29 (R u27 Z1585 27) 29),(R (R Z7634 u30 30) u88 88),(R u29 (R u27 Z1585 27) 29),(R u29 (R u27 Z1585 27) 29)⟩,Z2672,Z3795⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z6945 u64 64) u128 128),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1982,(R (R Z7851 u64 64) u128 128),Z1982,Z1982⟩,Z2840,(R (R Z5057 u14 14) u78 78)⟩,⟨⟨Z1008,Z7246,Z1008,Z1008⟩,(R u107 Z2237 107),(R (R Z3103 u92 92) u128 128),(R (R Z5171 u14 14) u78 78)⟩⟩,⟨⟨⟨Z139,Z6032,Z139,Z139⟩,⟨(R Z1359 u92 92),(R (R Z7482 u64 64) u128 128),(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u49 Z2529 49),Z3519⟩,⟨⟨(R u72 Z397 72),(R (R Z6628 u64 64) u128 128),(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R Z7662 u88 88),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,(R u113 Z2714 113),Z3859⟩,⟨⟨(R u72 Z811 72),(R (R Z6991 u64 64) u128 128),(R u72 Z811 72),(R u72 Z811 72)⟩,Z2038,(R (R Z2890 u88 88) u128 128),(R (R Z5083 u14 14) u78 78)⟩,⟨⟨(R (R Z1093 u81 81) u93 93),(R (R (R Z7306 u16 16) u64 64) u128 128),(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,(R u107 Z2273 107),Z3201,(R (R Z5208 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u72 Z185 72),Z6144,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u27 Z1421 27),(R (R Z7556 u64 64) u128 128),(R u27 Z1421 27),(R u27 Z1421 27)⟩,(R u49 Z2588 49),Z3613⟩,⟨⟨(R u106 Z500 106),(R (R Z6819 u88 88) u92 92),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1837,Z7708,Z1837,Z1837⟩,Z2768,Z3884⟩,⟨⟨Z923,(R Z7098 u30 30),Z923,Z923⟩,Z2076,Z2979,(R (R (R (R Z5107 u14 14) u23 23) u78 78) u87 87)⟩,⟨⟨Z1129,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z1129,Z1129⟩,(R u109 Z2325 109),(R Z3258 u128 128),Z5349⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5428 u23 23) u87 87),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 (R u27 Z1255 27) 29),Z7421,(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,(R u109 (R u107 Z2421 107) 109),Z3378⟩,⟨⟨(R Z270 u8 8),Z6380,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R Z1566 u78 78) u93 93),(R Z7600 u30 30),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,Z2660,Z3739⟩,⟨⟨Z606,(R (R Z6920 u16 16) u88 88),Z606,Z606⟩,⟨(R u109 Z1925 109),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R Z2810 u23 23),Z4949⟩,⟨⟨Z996,Z7225,Z996,Z996⟩,(R u106 (R Z2206 u105 105) 106),(R u107 Z3037 107),(R (R Z5154 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5767,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1327,(R Z7445 u92 92),Z1327,Z1327⟩,(R u113 Z2506 113),Z3488⟩,⟨⟨(R u72 Z333 72),(R Z6480 u88 88),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R (R (R Z1619 u87 87) u91 91) u93 93),(R (R (R Z7642 u64 64) u88 88) u128 128),(R (R (R Z1619 u87 87) u91 91) u93 93),(R (R (R Z1619 u87 87) u91 91) u93 93)⟩,Z2676,Z3811⟩,⟨⟨(R Z748 u16 16),(R Z6961 u92 92),(R Z748 u16 16),(R Z748 u16 16)⟩,Z1988,Z2847,(R (R Z5064 u14 14) u78 78)⟩,⟨⟨Z1025,(R Z7253 u92 92),Z1025,Z1025⟩,(R u107 (R Z2241 u105 105) 107),(R u45 (R u29 Z3115 29) 45),(R (R Z5185 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z6048,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u27 Z1381 27),(R Z7492 u30 30),(R u27 Z1381 27),(R u27 Z1381 27)⟩,(R u113 Z2549 113),Z3545⟩,⟨⟨(R (R u72 Z404 72) u88 88),Z6692,(R (R u72 Z404 72) u88 88),(R (R u72 Z404 72) u88 88)⟩,⟨(R Z1754 u33 33),(R (R (R Z7672 u64 64) u88 88) u128 128),(R Z1754 u33 33),(R Z1754 u33 33)⟩,(R u113 Z2725 113),Z3864⟩,⟨⟨(R u72 Z821 72),(R Z7005 u30 30),(R u72 Z821 72),(R u72 Z821 72)⟩,Z2049,(R u113 Z2928 113),(R (R Z5087 u14 14) u78 78)⟩,⟨⟨Z1098,(R Z7321 u16 16),Z1098,Z1098⟩,(R u107 Z2277 107),(R Z3205 u128 128),(R (R Z5230 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z6168 u64 64) u128 128),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1425,(R (R Z7568 u88 88) u92 92),Z1425,Z1425⟩,(R u113 Z2605 113),Z3619⟩,⟨⟨(R u43 Z519 43),(R (R (R Z6828 u64 64) u88 88) u128 128),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1856,(R (R Z7739 u30 30) u92 92),Z1856,Z1856⟩,Z2772,(R (R Z4905 u14 14) u78 78)⟩,⟨⟨(R Z932 u81 81),(R (R Z7169 u64 64) u128 128),(R Z932 u81 81),(R Z932 u81 81)⟩,(R u72 Z2084 72),(R u106 Z2986 106),(R (R (R (R Z5112 u14 14) u23 23) u78 78) u87 87)⟩,⟨⟨Z1139,(R (R (R Z7382 u16 16) u64 64) u128 128),Z1139,Z1139⟩,(R u45 Z2331 45),Z3263,Z5383⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5394,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1144 u88 88),(R Z7399 u88 88),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u109 Z2358 109),Z3326⟩,⟨⟨(R u65 Z226 65),(R (R Z6248 u16 16) u88 88),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1430,(R Z7578 u92 92),Z1430,Z1430⟩,Z2626,Z3639⟩,⟨⟨(R u107 Z547 107),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1879,(R (R (R Z7753 u64 64) u92 92) u128 128),Z1879,Z1879⟩,Z2778,(R (R Z4912 u14 14) u78 78)⟩,⟨⟨(R (R (R Z983 u81 81) u87 87) u91 91),Z7191,(R (R (R Z983 u81 81) u87 87) u91 91),(R (R (R Z983 u81 81) u87 87) u91 91)⟩,(R u72 Z2093 72),(R u106 Z2991 106),(R (R Z5120 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5478,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1305 u81 81) u93 93),(R Z7426 u88 88),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,(R (R Z2459 u16 16) u64 64),Z3418⟩,⟨⟨(R u72 Z277 72),Z6424,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u29 (R u27 Z1573 27) 29),(R (R Z7622 u64 64) u128 128),(R u29 (R u27 Z1573 27) 29),(R u29 (R u27 Z1573 27) 29)⟩,Z2665,Z3761⟩,⟨⟨(R Z616 u92 92),(R Z6934 u88 88),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1956,(R (R Z7829 u64 64) u128 128),Z1956,Z1956⟩,Z2821,Z4981⟩,⟨⟨Z1001,(R Z7230 u88 88),Z1001,Z1001⟩,(R u43 Z2225 43),(R Z3075 u64 64),(R (R Z5162 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5984 u88 88),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1343,(R Z7456 u30 30),Z1343,Z1343⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3496⟩,⟨⟨(R u72 Z383 72),(R Z6540 u92 92),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1625,(R (R Z7650 u88 88) u92 92),Z1625,Z1625⟩,Z2681,Z3825⟩,⟨⟨Z772,(R (R Z6972 u88 88) u92 92),Z772,Z772⟩,Z1993,Z2859,(R (R Z5070 u14 14) u78 78)⟩,⟨⟨(R (R Z1040 u88 88) u92 92),Z7288,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,(R u43 Z2250 43),(R u109 Z3143 109),(R (R Z5190 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u72 Z173 72),Z6096,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u27 Z1414 27),(R Z7507 u88 88),(R u27 Z1414 27),(R u27 Z1414 27)⟩,(R u113 Z2554 113),Z3574⟩,⟨⟨(R u65 Z440 65),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1780 u97 97),(R (R (R Z7686 u64 64) u88 88) u128 128),(R Z1780 u97 97),(R Z1780 u97 97)⟩,Z2754,Z3875⟩,⟨⟨(R Z904 u17 17),(R (R Z7026 u64 64) u128 128),(R Z904 u17 17),(R Z904 u17 17)⟩,Z2055,Z2959,(R (R Z5095 u14 14) u78 78)⟩,⟨⟨Z1107,(R Z7327 u16 16),Z1107,Z1107⟩,(R u45 Z2306 45),(R Z3210 u128 128),Z5276⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5400,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1216,(R (R Z7410 u64 64) u128 128),Z1216,Z1216⟩,(R u45 (R u43 Z2383 43) 45),Z3352⟩,⟨⟨(R u65 Z233 65),(R Z6304 u88 88),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1477 29),(R (R Z7587 u64 64) u128 128),(R u29 Z1477 29),(R u29 Z1477 29)⟩,Z2647,Z3660⟩,⟨⟨Z579,Z6904,Z579,Z579⟩,⟨Z1887,(R (R (R Z7768 u64 64) u92 92) u128 128),Z1887,Z1887⟩,Z2782,(R (R Z4918 u14 14) u78 78)⟩,⟨⟨(R (R (R Z988 u81 81) u87 87) u91 91),Z7198,(R (R (R Z988 u81 81) u87 87) u91 91),(R (R (R Z988 u81 81) u87 87) u91 91)⟩,(R u106 Z2197 106),(R u43 (R u27 Z3009 27) 43),(R (R Z5125 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5550 u23 23) u87 87),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1311,(R (R (R Z7433 u64 64) u88 88) u128 128),Z1311,Z1311⟩,(R Z2484 u128 128),Z3437⟩,⟨⟨(R Z298 u78 78),(R (R Z6448 u64 64) u128 128),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u27 Z1579 27),(R (R Z7631 u64 64) u128 128),(R u27 Z1579 27),(R u27 Z1579 27)⟩,Z2669,Z3767⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z6938,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1975,(R (R Z7847 u64 64) u128 128),Z1975,Z1975⟩,(R Z2837 u87 87),Z5013⟩,⟨⟨Z1005,(R Z7238 u92 92),Z1005,Z1005⟩,(R u107 Z2230 107),(R (R Z3100 u92 92) u128 128),(R (R Z5168 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6020,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1353,Z7464,Z1353,Z1353⟩,(R u49 Z2526 49),Z3505⟩,⟨⟨(R u72 Z390 72),(R Z6588 u30 30),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z7656 u30 30) u88 88),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u113 Z2708 113),Z3849⟩,⟨⟨Z776,(R Z6982 u92 92),Z776,Z776⟩,Z2006,Z2878,(R (R Z5075 u14 14) u78 78)⟩,⟨⟨(R (R (R Z1089 u81 81) u87 87) u93 93),(R (R Z7295 u16 16) u88 88),(R (R (R Z1089 u81 81) u87 87) u93 93),(R (R (R Z1089 u81 81) u87 87) u93 93)⟩,(R u107 (R u106 Z2270 106) 107),(R (R Z3182 u30 30) u64 64),Z5200⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z6108 u16 16),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u27 Z1418 27),(R (R (R Z7530 u64 64) u92 92) u128 128),(R u27 Z1418 27),(R u27 Z1418 27)⟩,(R u113 Z2558 113),Z3589⟩,⟨⟨Z488,(R Z6796 u92 92),Z488,Z488⟩,⟨(R u107 Z1819 107),(R Z7695 u92 92),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2762,Z3881⟩,⟨⟨Z920,(R (R Z7036 u64 64) u128 128),Z920,Z920⟩,Z2063,(R u106 Z2975 106),(R (R (R (R Z5102 u14 14) u23 23) u78 78) u87 87)⟩,⟨⟨Z1126,(R (R Z7339 u16 16) u88 88),Z1126,Z1126⟩,(R u109 Z2316 109),(R Z3235 u64 64),(R (R Z5338 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5411,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z1226 u8 8) u23 23),(R Z7414 u30 30),(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,(R u109 (R u107 Z2409 107) 109),Z3372⟩,⟨⟨Z247,(R Z6356 u88 88),Z247,Z247⟩,⟨Z1558,(R (R (R Z7596 u64 64) u92 92) u128 128),Z1558,Z1558⟩,Z2653,Z3694⟩,⟨⟨Z593,(R (R Z6916 u64 64) u128 128),Z593,Z593⟩,⟨(R u45 Z1899 45),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u45 Z1899 45),(R u45 Z1899 45)⟩,Z2786,Z4939⟩,⟨⟨Z993,Z7216,Z993,Z993⟩,(R u106 (R Z2203 u105 105) 106),(R u107 Z3028 107),(R (R Z5150 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5614,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1321,Z7442,Z1321,Z1321⟩,(R u49 Z2491 49),Z3463⟩,⟨⟨(R u72 Z328 72),(R Z6464 u88 88),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u29 Z1588 29),(R Z7635 u88 88),(R u29 Z1588 29),(R u29 Z1588 29)⟩,Z2673,Z3799⟩,⟨⟨Z724,(R (R Z6958 u64 64) u128 128),Z724,Z724⟩,Z1983,Z2841,(R (R (R (R Z5059 u14 14) u23 23) u78 78) u87 87)⟩,⟨⟨Z1009,(R (R Z7247 u64 64) u128 128),Z1009,Z1009⟩,(R u107 Z2238 107),(R (R Z3104 u92 92) u128 128),(R (R Z5174 u14 14) u78 78)⟩⟩,⟨⟨⟨Z141,Z6036,Z141,Z141⟩,⟨(R u27 Z1361 27),Z7484,(R u27 Z1361 27),(R u27 Z1361 27)⟩,(R u49 Z2530 49),Z3521⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z6640,(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(R Z7663 u88 88),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,(R u113 Z2718 113),Z3860⟩,⟨⟨(R u72 Z812 72),(R Z6993 u92 92),(R u72 Z812 72),(R u72 Z812 72)⟩,Z2044,(R (R Z2891 u88 88) u128 128),(R (R Z5084 u14 14) u78 78)⟩,⟨⟨(R (R (R Z1094 u81 81) u87 87) u93 93),(R Z7307 u16 16),(R (R (R Z1094 u81 81) u87 87) u93 93),(R (R (R Z1094 u81 81) u87 87) u93 93)⟩,(R u107 Z2274 107),Z3202,Z5221⟩⟩,⟨⟨⟨(R u72 Z186 72),Z6148,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u27 Z1422 27),(R (R Z7560 u64 64) u128 128),(R u27 Z1422 27),(R u27 Z1422 27)⟩,(R u113 Z2602 113),Z3614⟩,⟨⟨(R u106 Z501 106),(R (R Z6820 u30 30) u88 88),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1849,(R (R Z7711 u64 64) u128 128),Z1849,Z1849⟩,Z2769,Z3885⟩,⟨⟨Z924,(R (R Z7106 u64 64) u128 128),Z924,Z924⟩,Z2078,Z2983,(R (R (R (R Z5108 u14 14) u23 23) u78 78) u87 87)⟩,⟨⟨Z1130,(R (R Z7366 u16 16) u30 30),Z1130,Z1130⟩,(R u109 Z2326 109),(R Z3260 u128 128),Z5379⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5429 u23 23) u87 87),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1290,(R (R Z7422 u64 64) u128 128),Z1290,Z1290⟩,Z2435,Z3380⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z6384,(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨(R (R Z1568 u78 78) u93 93),(R Z7601 u30 30),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,Z2661,Z3756⟩,⟨⟨(R Z612 u92 92),(R (R Z6923 u16 16) u30 30),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u109 Z1931 109),(R (R Z7814 u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2815,Z4958⟩,⟨⟨Z997,(R (R Z7226 u64 64) u128 128),Z997,Z997⟩,(R u43 Z2213 43),(R u107 Z3042 107),(R (R Z5155 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5785,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1338,(R Z7448 u92 92),Z1338,Z1338⟩,(R u113 Z2507 113),Z3489⟩,⟨⟨(R u72 Z335 72),(R Z6484 u88 88),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R (R (R Z1620 u87 87) u91 91) u93 93),(R (R (R Z7643 u30 30) u88 88) u92 92),(R (R (R Z1620 u87 87) u91 91) u93 93),(R (R (R Z1620 u87 87) u91 91) u93 93)⟩,Z2677,Z3813⟩,⟨⟨Z750,(R Z6962 u30 30),Z750,Z750⟩,Z1989,Z2850,(R (R Z5065 u14 14) u78 78)⟩,⟨⟨Z1031,(R Z7255 u92 92),Z1031,Z1031⟩,Z2242,(R u45 (R u29 Z3121 29) 45),(R (R Z5186 u14 14) u78 78)⟩⟩,⟨⟨⟨Z165,(R Z6056 u88 88),Z165,Z165⟩,⟨(R u27 Z1382 27),(R (R Z7500 u64 64) u128 128),(R u27 Z1382 27),(R u27 Z1382 27)⟩,(R u113 Z2550 113),Z3546⟩,⟨⟨(R (R u72 Z405 72) u88 88),Z6696,(R (R u72 Z405 72) u88 88),(R (R u72 Z405 72) u88 88)⟩,⟨(R (R Z1755 u33 33) u42 42),(R (R (R Z7677 u64 64) u88 88) u128 128),(R (R Z1755 u33 33) u42 42),(R (R Z1755 u33 33) u42 42)⟩,(R u113 Z2726 113),Z3866⟩,⟨⟨Z822,(R (R (R Z7008 u30 30) u64 64) u128 128),Z822,Z822⟩,Z2050,(R u113 Z2934 113),(R (R (R (R Z5088 u14 14) u23 23) u78 78) u87 87)⟩,⟨⟨Z1099,(R (R Z7322 u16 16) u92 92),Z1099,Z1099⟩,(R u107 Z2278 107),(R Z3206 u128 128),(R (R Z5232 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6176,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1426,(R (R Z7569 u30 30) u88 88),Z1426,Z1426⟩,(R u113 Z2612 113),Z3620⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R (R Z6839 u30 30) u92 92),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1858,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z1858,Z1858⟩,Z2774,(R (R Z4906 u14 14) u78 78)⟩,⟨⟨(R Z933 u81 81),(R Z7175 u16 16),(R Z933 u81 81),(R Z933 u81 81)⟩,(R u72 Z2085 72),Z2987,(R (R (R (R Z5113 u14 14) u23 23) u78 78) u87 87)⟩,⟨⟨Z1140,(R (R (R Z7391 u16 16) u64 64) u128 128),Z1140,Z1140⟩,(R u45 Z2332 45),Z3317,Z5385⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18740 ok18740)
