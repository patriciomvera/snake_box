import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s26640 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13691805772) (lf 57349) (lf 57349)) (node (lf 1062946280693907620) (lf 7822320290746845429784) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912858300559) (lf 9002812830075578630164) (lf 114912858300559) (lf 114912858300559)) (lf 62129722499121)) (node (node (lf 92919001325703) (lf 864791194952532022) (lf 92919001325703) (lf 92919001325703)) (node (lf 101717107957911) (lf 864791188308672558) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728711) (lf 140749837828144) (lf 1728711) (lf 1728711)) (lf 2056379)) (node (node (lf 10268893319) (lf 12214255646) (lf 10268893319) (lf 10268893319)) (node (lf 69823216672815) (lf 8265060184905422045248) (lf 69823216672815) (lf 69823216672815)) (lf 17248821457) (lf 3473689)) (node (node (lf 88859811120682653817520134) (lf 116561118134336) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729796874249) (lf 140751649767472) (lf 57729796874249) (lf 57729796874249)) (lf 108807751488355205487591464) (lf 3539285))) (node (node (node (lf 1597579) (lf 107212584632344) (lf 1597579) (lf 1597579)) (node (lf 61026049810471) (lf 102258474074142) (lf 61026049810471) (lf 61026049810471)) (node (lf 53331750412361) (lf 828759099465662500) (lf 53331750412361) (lf 53331750412361)) (lf 136905641320661)) (node (node (lf 10403029131) (lf 1144016570873266234) (lf 10403029131) (lf 10403029131)) (node (lf 9076653868811560468630) (lf 1144027563506122798) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901705) (lf 114361557975100) (lf 8120901705) (lf 8120901705)) (lf 14093884496544902529118)) (node (node (lf 101715094446217) (lf 112161460944936) (lf 101715094446217) (lf 101715094446217)) (node (lf 175926223028272) (lf 1117002666804641864) (lf 175926223028272) (lf 175926223028272)) (lf 1892515) (lf 3309863)) (node (node (lf 26940786647049) (lf 136353133035596) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107668906121) (lf 140751649931332) (lf 128107668906121) (lf 128107668906121)) (lf 7449960491) (lf 3178857))) (node (node (node (lf 13221568645) (lf 13086605342) (lf 13221568645) (lf 13221568645)) (node (lf 106114751766697) (lf 1008908577555300382) (lf 106114751766697) (lf 106114751766697)) (node (lf 123159329734856) (lf 1153025969217847332) (lf 123159329734856) (lf 123159329734856)) (lf 17114783987)) (node (node (lf 11610988677) (lf 112163273179212) (lf 11610988677) (lf 11610988677)) (node (lf 34638710399019) (lf 9371810780636921724982) (lf 34638710399019) (lf 34638710399019)) (node (lf 680011) (lf 1062977067757174888) (lf 680011) (lf 680011)) (lf 9408965512754617893054)) (node (node (lf 1220749) (lf 17047060606) (lf 1220749) (lf 1220749)) (node (lf 1613893) (lf 9372062998708729348180) (lf 1613893) (lf 1613893)) (lf 15906709733) (lf 3424567)) (node (node (lf 128105521160357) (lf 139654620758136) (lf 128105521160357) (lf 128105521160357)) (node (lf 59928820162629) (lf 8560081958509419560968) (lf 59928820162629) (lf 59928820162629)) (lf 1639370194860933196) (lf 3506545))) (node (node (node (lf 4765048839) (lf 92369915854888) (lf 4765048839) (lf 4765048839)) (node (lf 4094058517) (lf 1144030862041055262) (lf 4094058517) (lf 4094058517)) (node (lf 972894631594852500) (lf 6567833617236861780010) (lf 972894631594852500) (lf 972894631594852500)) (lf 136905641238713)) (node (node (lf 12013756563) (lf 11543969816) (lf 12013756563) (lf 12013756563)) (node (lf 35738356244527) (lf 918836586081779770) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510321741) (lf 1153052359242137662) (lf 6510321741) (lf 6510321741)) (lf 3178761)) (node (node (lf 1368227) (lf 116560447045686) (lf 1368227) (lf 1368227)) (node (lf 8412670172895966150788) (lf 1071979316391034894) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 6912794663) (lf 3342661)) (node (node (lf 129205167038635) (lf 900803493190025240) (lf 129205167038635) (lf 129205167038635)) (node (lf 130306155323533) (lf 1153049057351761932) (lf 130306155323533) (lf 130306155323533)) (lf 140203773485263) (lf 3506559)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15033720928) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941189349415) (lf 927825093638864920) (lf 26941189349415) (lf 26941189349415)) (node (lf 113813078204559) (lf 140749837598740) (lf 113813078204559) (lf 113813078204559)) (lf 111225344864161882050265136)) (node (node (lf 110512261243017) (lf 1116999922186387510) (lf 110512261243017) (lf 110512261243017)) (node (lf 135802505339063) (lf 864793387331960878) (lf 135802505339063) (lf 135802505339063)) (node (lf 1826967) (lf 1153052358302613552) (lf 1826967) (lf 1826967)) (lf 16846315707)) (node (node (lf 819738705199775878) (lf 13690830878) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 140200686117051) (lf 9371900858127027437632) (lf 140200686117051) (lf 140200686117051)) (lf 876647) (lf 3440927)) (node (node (lf 819747502366670982) (lf 139650862661696) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 128106595147973) (lf 116011228921918) (lf 128106595147973) (lf 128106595147973)) (lf 128108608430249) (lf 3359067))) (node (node (node (lf 872488965) (lf 918841536568459288) (lf 872488965) (lf 872488965)) (node (lf 34637770711055) (lf 7516569630) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843418185) (lf 801730897652367396) (lf 62127843418185) (lf 62127843418185)) (lf 16443547861)) (node (node (lf 11476787339) (lf 1008913531800387648) (lf 11476787339) (lf 11476787339)) (node (lf 101717107875993) (lf 1144037459110920238) (lf 101717107875993) (lf 101717107875993)) (node (lf 14564368585) (lf 17181376572) (lf 14564368585) (lf 14564368585)) (lf 115457101795695841518534718)) (node (node (lf 119309428007049) (lf 139649252048936) (lf 119309428007049) (lf 119309428007049)) (node (lf 141300197744825) (lf 9371900864724097204300) (lf 141300197744825) (lf 141300197744825)) (lf 1990851) (lf 3244331)) (node (node (lf 97318121824421) (lf 13825343566) (lf 97318121824421) (lf 97318121824421)) (node (lf 8560262138234951729288) (lf 140753327874156) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16846266603) (lf 3342697))) (node (node (node (lf 11074183301) (lf 107214866432030) (lf 11074183301) (lf 11074183301)) (node (lf 12886352040) (lf 105560632983582) (lf 12886352040) (lf 12886352040)) (node (lf 1990867) (lf 6567833615037838524454) (lf 1990867) (lf 1990867)) (lf 16577781943)) (node (node (lf 1171471) (lf 116561319690324) (lf 1171471) (lf 1171471)) (node (lf 105015911276715) (lf 9371900852629469298742) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584825608356753915930) (lf 140753864425588) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 141304358969569)) (node (node (lf 10551960982613777399822) (lf 13422362670) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681115943859833552900) (lf 1071972718918615048) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16443613413) (lf 3391803)) (node (node (lf 128104984289417) (lf 900803493189894168) (lf 128104984289417) (lf 128104984289417)) (node (lf 100344827939109294114947140) (lf 1071931485487333384) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 130307900154029) (lf 3424633))) (node (node (node (lf 13355786375) (lf 100067102187574) (lf 13355786375) (lf 13355786375)) (node (lf 7852154901) (lf 139646433361950) (lf 7852154901) (lf 7852154901)) (node (lf 974937) (lf 882798990016872490) (lf 974937) (lf 974937)) (lf 9445854497302812360920)) (node (node (lf 10268876947) (lf 105563317338136) (lf 10268876947) (lf 10268876947)) (node (lf 35738356211743) (lf 954865383100809274) (lf 35738356211743) (lf 35738356211743)) (node (lf 1040479) (lf 8781695128555888640080) (lf 1040479) (lf 1040479)) (lf 3326217)) (node (node (lf 10773348921001831055364) (lf 139650191573046) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13490512007) (lf 950356289404665892) (lf 13490512007) (lf 13490512007)) (lf 15638257831) (lf 3375437)) (node (node (lf 1053944578863022218) (lf 819738702581776408) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1062963875027697804) (lf 6272631656766815633428) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 131407344877774) (lf 1335326)))) (node (node (node (node (lf 1335429) (lf 16644333688) (lf 1335429) (lf 1335429)) (node (lf 34637904994343) (lf 1008889886931681304) (lf 34637904994343) (lf 34637904994343)) (node (lf 8191291231262545068174) (lf 140747420958740) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16443662515)) (node (node (lf 7379454317793297612932) (lf 918841538850160698) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 105015642841239) (lf 1008908577555300398) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777753) (lf 140749837844530) (lf 1777753) (lf 1777753)) (lf 16846332141)) (node (node (lf 1261056275853262856) (lf 917534) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1144019871287689398) (lf 1144019866925006912) (lf 1144019871287689398) (lf 1144019871287689398)) (lf 1892581) (lf 3178789)) (node (node (lf 1035927981061849222) (lf 123158724870216) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595147913) (lf 17181696184) (lf 128106595147913) (lf 128106595147913)) (lf 1117020816129425608) (lf 3408225))) (node (node (node (lf 2483134469) (lf 89620399128600) (lf 2483134469) (lf 2483134469)) (node (lf 1450033) (lf 954863182198259742) (lf 1450033) (lf 1450033)) (node (lf 123709085573325) (lf 101166076100644) (lf 123709085573325) (lf 123709085573325)) (lf 8121147447)) (node (node (lf 1155085) (lf 1144019869408149568) (lf 1155085) (lf 1155085)) (node (lf 136902151184553) (lf 7379535399074901999670) (lf 136902151184553) (lf 136902151184553)) (node (lf 16711950553) (lf 1098982775032021054) (lf 16711950553) (lf 16711950553)) (lf 141304358887615)) (node (node (lf 3959676955) (lf 12886310976) (lf 3959676955) (lf 3959676955)) (node (lf 12953526449) (lf 954876378217087054) (lf 12953526449) (lf 12953526449)) (lf 7047258181) (lf 3211569)) (node (node (lf 101716705222823) (lf 14227996756) (lf 101716705222823) (lf 101716705222823)) (node (lf 5302231115) (lf 6125057697579801018376) (lf 5302231115) (lf 5302231115)) (lf 16040943819) (lf 3309933))) (node (node (node (lf 1105927) (lf 116561319460894) (lf 1105927) (lf 1105927)) (node (lf 92487031319406406267060242) (lf 1008916274136809502) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 102762974726248130400632900) (lf 7010564480006927826982) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1693419988264583256)) (node (node (lf 9597698182) (lf 123158389456992) (lf 9597698182) (lf 9597698182)) (node (lf 855786745484361882) (lf 9372062982216054931510) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1728715) (lf 140750642249788) (lf 1728715) (lf 1728715)) (lf 17248821441)) (node (node (lf 1843353) (lf 15033172014) (lf 1843353) (lf 1843353)) (node (lf 125908377215173) (lf 1071972719187050508) (lf 125908377215173) (lf 125908377215173)) (lf 16443547813) (lf 3440961)) (node (node (lf 8560081976655523119240) (lf 83570400149528) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 100344827939107644646129676) (lf 747674507984289804) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1067481769849749676) (lf 3539321))) (node (node (node (lf 11208417415) (lf 105564055535662) (lf 11208417415) (lf 11208417415)) (node (lf 7852040213) (lf 7822284270745919422504) (lf 7852040213) (lf 7852040213)) (node (lf 581655) (lf 140748897353770) (lf 581655) (lf 581655)) (lf 9445854497302006923448)) (node (node (lf 117108257235077) (lf 116558433779736) (lf 117108257235077) (lf 117108257235077)) (node (lf 69823350956063) (lf 9150593969139103825978) (lf 69823350956063) (lf 69823350956063)) (lf 2089183) (lf 3293453)) (node (node (lf 1026915284316102818) (lf 116560715481146) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 8486430125394151096454) (lf 116009617293350) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15503777959) (lf 3440975)) (node (node (lf 95119232770189) (lf 7527109335172172431384) (lf 95119232770189) (lf 95119232770189)) (node (lf 61028331806735) (lf 738671706776043540) (lf 61028331806735) (lf 61028331806735)) (lf 62129856946281) (lf 12215148598)))) (node (node (node (node (lf 1335431) (lf 89620398456856) (lf 1335431) (lf 1335431)) (node (lf 61027123601455) (lf 9372062965723380514840) (lf 61027123601455) (lf 61027123601455)) (node (lf 1712209) (lf 6567788577942053109796) (lf 1712209) (lf 1712209)) (lf 66528306159701)) (node (node (lf 1006739467) (lf 102265521045562) (lf 1006739467) (lf 1006739467)) (node (lf 9076653869361651925158) (lf 954873077803057198) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973385241) (lf 8560145031993947045938) (lf 5973385241) (lf 5973385241)) (lf 17181917420)) (node (node (lf 101715094462601) (lf 11274666024) (lf 101715094462601) (lf 101715094462601)) (node (lf 1581121) (lf 8265069196502723313736) (lf 1581121) (lf 1581121)) (lf 1876131) (lf 3326245)) (node (node (lf 57727112241189) (lf 113263388508236) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595131529) (lf 17180647484) (lf 128106595131529) (lf 128106595131529)) (lf 1117020816129196200) (lf 3514795))) (node (node (node (lf 4630814725) (lf 1144003925751349272) (lf 4630814725) (lf 4630814725)) (node (lf 62126769446953) (lf 1144014369366392862) (lf 62126769446953) (lf 62126769446953)) (node (lf 1008921229322191048) (lf 855774093315112996) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 16712130803)) (node (node (lf 1207006482449645572) (lf 109964249923656) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1116998273120780440) (lf 9150422830154240180278) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 16711884953) (lf 1044949475108126800) (lf 16711884953) (lf 16711884953)) (lf 9445881521099734106334)) (node (node (lf 12550627475) (lf 14228488276) (lf 12550627475) (lf 12550627475)) (node (lf 565315) (lf 1008922872280514644) (lf 565315) (lf 565315)) (lf 7315693605) (lf 3162419)) (node (node (lf 101716705222821) (lf 136354475212896) (lf 101716705222821) (lf 101716705222821)) (node (lf 15772278987) (lf 6567788562548890320904) (lf 15772278987) (lf 15772278987)) (lf 9224444023324234301610) (lf 3342703))) (node (node (node (lf 4764803079) (lf 136350381572126) (lf 4764803079) (lf 4764803079)) (node (lf 1089973376620322978) (lf 112157702848542) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 102762974726246480931749908) (lf 1062940778772791334) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 136905775456441)) (node (node (lf 113259295359110) (lf 1144037463741677664) (lf 113259295359110) (lf 113259295359110)) (node (lf 1126002723126591642) (lf 7600959380553625829434) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1663131) (lf 1071986461069115452) (lf 1663131) (lf 1663131)) (lf 3252619)) (node (node (lf 319523) (lf 102266795671606) (lf 319523) (lf 319523)) (node (lf 8412670172896167502018) (lf 950356287928270862) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7986815079) (lf 3547567)) (node (node (lf 10994736881380318601250) (lf 819749700382408728) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 112713566560397) (lf 882782497342455820) (lf 112713566560397) (lf 112713566560397)) (lf 62129856700463) (lf 3359103))) (node (node (node (lf 40134926082057) (lf 123156241842222) (lf 40134926082057) (lf 40134926082057)) (node (lf 34638307581975) (lf 102266125025338) (lf 34638307581975) (lf 34638307581975)) (node (lf 1827033) (lf 936849889374634032) (lf 1827033) (lf 1827033)) (lf 8523833403)) (node (node (lf 2080579607) (lf 139648178307096) (lf 2080579607) (lf 2080579607)) (node (lf 34638576082975) (lf 9372062984415078187066) (lf 34638576082975) (lf 34638576082975)) (lf 1585320401457348688) (lf 3326223)) (node (node (lf 30239724216359) (lf 139650460008506) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729796874309) (lf 950357389721616432) (lf 57729796874309) (lf 57729796874309)) (lf 66527500509225) (lf 3375445)) (node (node (lf 130304007577765) (lf 9150422813661565763608) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364644900102929432590) (lf 6567788569145960087572) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 62129856913457) (lf 12886237248))))) (node (node (node (node (node (lf 90117) (lf 13826023502) (lf 90117) (lf 90117)) (node (lf 1062946280693907596) (lf 900803495874592792) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 131405666967751) (lf 1153019371074240532) (lf 131405666967751) (lf 131405666967751)) (lf 62129454063665)) (node (node (lf 110511187370119) (lf 1008906383028650038) (lf 110511187370119) (lf 110511187370119)) (node (lf 135802102669491) (lf 1008906378532012078) (lf 135802102669491) (lf 135802102669491)) (node (lf 2023635) (lf 140749300006960) (lf 2023635) (lf 2023635)) (lf 17114816755)) (node (node (lf 12282175639) (lf 12482723870) (lf 12282175639) (lf 12282175639)) (node (lf 69823216672799) (lf 918839884616663104) (lf 69823216672799) (lf 69823216672799)) (lf 1153045214564909264) (lf 3490073)) (node (node (lf 100616656707719) (lf 123158187999296) (lf 100616656707719) (lf 100616656707719)) (node (lf 99135754527527676485877828) (lf 140752455073840) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 108807751488355205353373736) (lf 3359063))) (node (node (node (lf 1335443) (lf 837759151089598488) (lf 1335443) (lf 1335443)) (node (lf 34637770743823) (lf 105557411610654) (lf 34637770743823) (lf 34637770743823)) (node (lf 62127843434569) (lf 792723698397610020) (lf 62127843434569) (lf 62127843434569)) (lf 16443662549)) (node (node (lf 11476770955) (lf 918841539252813888) (lf 11476770955) (lf 11476770955)) (node (lf 106115288719529) (lf 116555749425198) (lf 106115288719529) (lf 106115288719529)) (node (lf 5973286937) (lf 129754720993340) (lf 5973286937) (lf 5973286937)) (lf 14093884496544902398014)) (node (node (lf 12416393353) (lf 123156577386536) (lf 12416393353) (lf 12416393353)) (node (lf 175926223011888) (lf 1144024264971518024) (lf 175926223011888) (lf 175926223011888)) (lf 1990891) (lf 3326247)) (node (node (lf 57727649128485) (lf 139651667968076) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560262142083443769540) (lf 140751650029648) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 8255266859) (lf 3211625))) (node (node (node (lf 10000375941) (lf 100066497314846) (lf 10000375941) (lf 10000375941)) (node (lf 105564995944616) (lf 102262098051102) (lf 105564995944616) (lf 105564995944616)) (node (lf 696403) (lf 1153035864822644772) (lf 696403) (lf 696403)) (lf 16577880247)) (node (node (lf 13758472325) (lf 1008919579315667022) (lf 13758472325) (lf 13758472325)) (node (lf 34638576115755) (lf 8265060179407863906358) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007691) (lf 140753059119208) (lf 1007691) (lf 1007691)) (lf 17249067257)) (node (node (lf 10335977612) (lf 12214255662) (lf 10335977612) (lf 10335977612)) (node (lf 46734412161093) (lf 1144037459111051360) (lf 46734412161093) (lf 46734412161093)) (lf 16443580645) (lf 3506487)) (node (node (lf 128104447385737) (lf 94568200781848) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535388872717) (lf 8560090965708674318344) (lf 44535388872717) (lf 44535388872717)) (lf 1639371844329701452) (lf 3252619))) (node (node (node (lf 9597689991) (lf 819747502097350696) (lf 9597689991) (lf 9597689991)) (node (lf 7852236851) (lf 123152819290142) (lf 7852236851) (lf 7852236851)) (node (lf 1098997070630109332) (lf 7010564482205951082538) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 141303956185305)) (node (node (lf 7748434236364146507923) (lf 10200924184) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738356244511) (lf 9371864826031473524794) (lf 35738356244511) (lf 35738356244511)) (node (lf 6241820749) (lf 1153055657777070142) (lf 6241820749) (lf 6241820749)) (lf 3211529)) (node (node (lf 1400995) (lf 123157516910646) (lf 1400995) (lf 1400995)) (node (lf 5302198343) (lf 140752454795278) (lf 5302198343) (lf 5302198343)) (lf 16040927463) (lf 3375433)) (node (node (lf 837764100167843978) (lf 6863008534118911098904) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130305886822541) (lf 666610814203101198) (lf 130305886822541) (lf 130305886822541)) (lf 140203773452495) (lf 3539327)))) (node (node (node (node (lf 1106053) (lf 15033983072) (lf 1106053) (lf 1106053)) (node (lf 34637904994347) (lf 8265096191712208519192) (lf 34637904994347) (lf 34637904994347)) (node (lf 131405532717199) (lf 855765297222090772) (lf 131405532717199) (lf 131405532717199)) (lf 13577312605488510795824)) (node (node (lf 756688309476966532) (lf 864793393975787578) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 101717107859607) (lf 900822184887795758) (lf 101717107859607) (lf 101717107859607)) (node (lf 1630359) (lf 101167015624754) (lf 1630359) (lf 1630359)) (lf 16846250171)) (node (node (lf 1253401) (lf 13825064990) (lf 1253401) (lf 1253401)) (node (lf 140200686117047) (lf 9150593972437638709312) (lf 140200686117047) (lf 140200686117047)) (lf 942183) (lf 3473695)) (node (node (lf 1035927981128999074) (lf 112163608428616) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 110514274869385) (lf 122608298688574) (lf 110514274869385) (lf 110514274869385)) (lf 136904835899561) (lf 3391835))) (node (node (node (lf 2483101701) (lf 954870333587488792) (lf 2483101701) (lf 2483101701)) (node (lf 61027123585063) (lf 139646432821278) (lf 61027123585063) (lf 61027123585063)) (node (lf 62128917192781) (lf 7010564478907416199204) (lf 62128917192781) (lf 62128917192781)) (lf 1117027414004498644)) (node (node (lf 13624270987) (lf 105564055928896) (lf 13624270987) (lf 13624270987)) (node (lf 136901614297257) (lf 139646433361966) (lf 136901614297257) (lf 136901614297257)) (node (lf 16711885013) (lf 936853188446388286) (lf 16711885013) (lf 16711885013)) (lf 141304358985967)) (node (node (lf 7969822186296669536392) (lf 1409070) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953575601) (lf 1008918474234003532) (lf 12953575601) (lf 12953575601)) (lf 1990819) (lf 3309867)) (node (node (lf 101716168335525) (lf 136353267253326) (lf 101716168335525) (lf 101716168335525)) (node (lf 8560262142083443769480) (lf 140753461993582) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15906726091) (lf 3178861))) (node (node (node (lf 13221666949) (lf 105564055535646) (lf 13221666949) (lf 13221666949)) (node (lf 105564995944616) (lf 1144019866924613662) (lf 105564995944616) (lf 105564995944616)) (node (lf 1728659) (lf 8560081975002093977638) (lf 1728659) (lf 1728659)) (lf 2039929)) (node (node (lf 43433863667727) (lf 1117009266760155220) (lf 43433863667727) (lf 43433863667727)) (node (lf 138001528610995) (lf 1008906379606097974) (lf 138001528610995) (lf 138001528610995)) (node (lf 1827019) (lf 140750239547452) (lf 1827019) (lf 1827019)) (lf 141304358969537)) (node (node (lf 10551960982613777367054) (lf 13690830894) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 117111747322053) (lf 140751649439752) (lf 117111747322053) (lf 117111747322053)) (lf 15906676933) (lf 3350935)) (node (node (lf 128105521160329) (lf 918817891967811608) (lf 128105521160329) (lf 128105521160329)) (node (lf 100344237589254090412032012) (lf 140746615652360) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 15906676941) (lf 3449251))) (node (node (node (lf 10134610055) (lf 102266125443130) (lf 10134610055) (lf 10134610055)) (node (lf 4093943829) (lf 1144050653250650142) (lf 4093943829) (lf 4093943829)) (node (lf 729111) (lf 936842186350624810) (lf 729111) (lf 729111)) (lf 9445854497302812360888)) (node (node (lf 14295408787) (lf 109961363914776) (lf 14295408787) (lf 14295408787)) (node (lf 69823350956087) (lf 9150539925943575281722) (lf 69823350956087) (lf 69823350956087)) (node (lf 778271) (lf 1153049061915164752) (lf 778271) (lf 778271)) (lf 3178765)) (node (node (lf 95119098552453) (lf 105565599039546) (lf 95119098552453) (lf 95119098552453)) (node (lf 15503843527) (lf 116010826104868) (lf 15503843527) (lf 15503843527)) (lf 16040911047) (lf 3391821)) (node (node (lf 97318390292645) (lf 9150404799263056248856) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062962225558880396) (lf 6493992585651732906004) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 139654017663182) (lf 1597470)))) (node (node (node (node (lf 1597573) (lf 16644595832) (lf 1597573) (lf 1597573)) (node (lf 26941189316623) (lf 9150593950447406153752) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092566125297806) (lf 1153025968144105492) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16846315699)) (node (node (lf 900812294652502150) (lf 954865386523361338) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 135802505322675) (lf 102262098051118) (lf 135802505322675) (lf 135802505322675)) (node (lf 6510288981) (lf 1044932977064640562) (lf 6510288981) (lf 6510288981)) (lf 17248985325)) (node (node (lf 1261056275853246472) (lf 16643981342) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 139650863194298) (lf 7600977402648716738632) (lf 139650863194298) (lf 139650863194298)) (lf 1925349) (lf 3195173)) (node (node (lf 1384489) (lf 13422690376) (lf 1384489) (lf 1384489)) (node (lf 128107132035269) (lf 130856044576828) (lf 128107132035269) (lf 128107132035269)) (lf 1117020816129425576) (lf 3440993))) (node (node (node (lf 4630618117) (lf 107212585173016) (lf 4630618117) (lf 4630618117)) (node (lf 35737416622121) (lf 1008906378532012062) (lf 35737416622121) (lf 35737416622121)) (node (lf 123709085573321) (lf 1071957877390688292) (lf 123709085573321) (lf 123709085573321)) (lf 8523800691)) (node (node (lf 147335430619140) (lf 918844288233209928) (lf 147335430619140) (lf 147335430619140)) (node (lf 136901614182553) (lf 7822257256844736544822) (lf 136901614182553) (lf 136901614182553)) (node (lf 15101272217) (lf 140750240546878) (lf 15101272217) (lf 15101272217)) (lf 140204578889919)) (node (node (lf 1269907) (lf 13423181896) (lf 1269907) (lf 1269907)) (node (lf 17248559289) (lf 9371900865823608832078) (lf 17248559289) (lf 17248559289)) (lf 7047258149) (lf 3244337)) (node (node (lf 97318121824393) (lf 136353669906516) (lf 97318121824393) (lf 97318121824393)) (node (lf 5167996939) (lf 6493992579054663139336) (lf 5167996939) (lf 5167996939)) (lf 16040943787) (lf 3342701))) (node (node (node (lf 1006706695) (lf 123158389325854) (lf 1006706695) (lf 1006706695)) (node (lf 102816619585683) (lf 109958679560222) (lf 102816619585683) (lf 102816619585683)) (node (lf 102762089264516544363790356) (lf 8560090982201348735014) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 13872496543863466164312)) (node (node (lf 113259295359110) (lf 1117015863829921888) (lf 113259295359110) (lf 113259295359110)) (node (lf 1126004372998078634) (lf 7527136375461634375738) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2056403) (lf 1071971067906097212) (lf 2056403) (lf 2056403)) (lf 1157564758855778496)) (node (node (lf 1843393) (lf 917550) (lf 1843393) (lf 1843393)) (node (lf 117111478853765) (lf 140751649472524) (lf 117111478853765) (lf 117111478853765)) (lf 15369543845) (lf 3473729)) (node (node (lf 8560118005452542083208) (lf 1116976278524903448) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 100344827939109294114897932) (lf 765688906493804556) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1957999) (lf 3187075))) (node (node (node (lf 13356032135) (lf 109964249595950) (lf 13356032135) (lf 13356032135)) (node (lf 1387172460260261908) (lf 864783494948585512) (lf 1387172460260261908) (lf 1387172460260261908)) (node (lf 974871) (lf 7010564485504485965872) (lf 974871) (lf 974871)) (lf 9445854496202495295672)) (node (node (lf 14295408773) (lf 123155503644696) (lf 14295408773) (lf 14295408773)) (node (lf 34638576148527) (lf 9371954898024021098554) (lf 34638576148527) (lf 34638576148527)) (lf 1843297) (lf 3326221)) (node (node (lf 8412490009117514285188) (lf 123157785346106) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646665) (lf 140751649685542) (lf 1646665) (lf 1646665)) (lf 1908841) (lf 3457359)) (node (node (lf 130303739125925) (lf 7822257240352062128152) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929465414) (lf 7010501419716539875348) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 62129856946257) (lf 13087719478)))) (node (node (node (node (lf 1597575) (lf 107212584501272) (lf 1597575) (lf 1597575)) (node (lf 61026184060943) (lf 92362064068638) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535523156041) (lf 747687702123823140) (lf 44535523156041) (lf 44535523156041)) (lf 7852679253)) (node (node (lf 2885787659) (lf 107214866874426) (lf 2885787659) (lf 2885787659)) (node (lf 9076653869361651925142) (lf 109958679560238) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288969) (lf 1153025970157371442) (lf 6510288969) (lf 6510288969)) (lf 16779215084)) (node (node (lf 10268876937) (lf 102265856147496) (lf 10268876937) (lf 10268876937)) (node (lf 1441187619047702576) (lf 927851481917931592) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1925351) (lf 3162407)) (node (node (lf 26940786663433) (lf 116561923440716) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107668971721) (lf 17181696060) (lf 128107668971721) (lf 128107668971721)) (lf 1117020815994978472) (lf 3539297))) (node (node (node (lf 9463472261) (lf 1144021517937393688) (lf 9463472261) (lf 9463472261)) (node (lf 1369129474381430824) (lf 864793387331960862) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 114912791199944) (lf 882795691481989156) (lf 114912791199944) (lf 114912791199944)) (lf 17114800375)) (node (node (lf 147339658502148) (lf 1117002671837872200) (lf 147339658502148) (lf 147339658502148)) (node (lf 1116994424628641944) (lf 9371783759039157452854) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 761931) (lf 1062963873617641552) (lf 761931) (lf 761931)) (lf 9445881521099733975230)) (node (node (lf 12550627467) (lf 15033794656) (lf 12550627467) (lf 12550627467)) (node (lf 1614019) (lf 9150593983432754987092) (lf 1614019) (lf 1614019)) (lf 7852564549) (lf 3391797)) (node (node (lf 97318121808009) (lf 139653010145376) (lf 97318121808009) (lf 97318121808009)) (node (lf 13893197963) (lf 747672308961034248) (lf 13893197963) (lf 13893197963)) (lf 1941613) (lf 3375473))) (node (node (node (lf 2617368583) (lf 136352529055774) (lf 2617368583) (lf 2617368583)) (node (lf 1089971177395601554) (lf 1008922871206674462) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134704738771093) (lf 1071947978161750054) (lf 134704738771093) (lf 134704738771093)) (lf 141303956283625)) (node (node (lf 10134659219) (lf 136352529055856) (lf 10134659219) (lf 10134659219)) (node (lf 4362575931) (lf 7822320309438543102010) (lf 4362575931) (lf 4362575931)) (node (lf 2056347) (lf 140753326932028) (lf 2056347) (lf 2056347)) (lf 3350935)) (node (node (lf 352291) (lf 105565330604086) (lf 352291) (lf 352291)) (node (lf 7822338331541218279556) (lf 950357387439915022) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7047274535) (lf 3195205)) (node (node (lf 10994736874783047434250) (lf 837764098891923480) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 130305886871693) (lf 1071933684510588940) (lf 130305886871693) (lf 130305886871693)) (lf 69826438094895) (lf 3383707))) (node (node (node (lf 9740061028098481635332) (lf 123158389325870) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11437512784544503578646) (lf 1008922876307046484) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1777863) (lf 1044936280431722544) (lf 1777863) (lf 1777863)) (lf 2089211)) (node (node (lf 3691192343) (lf 11274616862) (lf 3691192343) (lf 3691192343)) (node (lf 69823216705583) (lf 7822320312737077985344) (lf 69823216705583) (lf 69823216705583)) (lf 1585320401457315920) (lf 3375385)) (node (node (lf 88858040197222780681601030) (lf 109964048269376) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120437257) (lf 116010826203184) (lf 44535120437257) (lf 44535120437257)) (lf 108807751488355205487820872) (lf 3391829)) (node (node (lf 130304007577741) (lf 7527136356769936703512) (lf 130304007577741) (lf 130304007577741)) (node (lf 100949364644899552838074382) (lf 792714902304587796) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 62129856716849) (lf 13087801408))))) (node (node (node (node (node (lf 90119) (lf 14228414548) (lf 90119) (lf 90119)) (node (lf 1062944631225090188) (lf 9150485864056349065240) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912858267791) (lf 101165002358804) (lf 114912858267791) (lf 114912858267791)) (lf 13577312605488510992464)) (node (node (lf 110512261111943) (lf 1008913531129298998) (lf 110512261111943) (lf 110512261111943)) (node (lf 105015777091751) (lf 100063074762798) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728663) (lf 1153025970023153712) (lf 1728663) (lf 1728663)) (lf 17114816747)) (node (node (lf 12282159251) (lf 12885426206) (lf 12282159251) (lf 12282159251)) (node (lf 69823216607263) (lf 9371864829330008408128) (lf 69823216607263) (lf 69823216607263)) (lf 843877) (lf 3522841)) (node (node (lf 127005875314855) (lf 12885819456) (lf 127005875314855) (lf 127005875314855)) (node (lf 99135754527527676485877768) (lf 14161477692) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 136904835915977) (lf 3424599))) (node (node (node (lf 1597587) (lf 864780748853870616) (lf 1597587) (lf 1597587)) (node (lf 61027123585067) (lf 109955994992670) (lf 61027123585067) (lf 61027123585067)) (node (lf 62128917192783) (lf 8560081973902582349860) (lf 62128917192783) (lf 62128917192783)) (lf 16712114405)) (node (node (lf 13624254603) (lf 954868685058244672) (lf 13624254603) (lf 13624254603)) (node (lf 106115288719513) (lf 1144030862041055278) (lf 106115288719513) (lf 106115288719513)) (node (lf 8120901657) (lf 130854232637500) (lf 8120901657) (lf 8120901657)) (lf 14093884496544365527102)) (node (node (lf 14563877001) (lf 11275206696) (lf 14563877001) (lf 14563877001)) (node (lf 106115691389105) (lf 8265069198701746569292) (lf 106115691389105) (lf 106115691389105)) (lf 1925315) (lf 3162411)) (node (node (lf 57727112224777) (lf 116562057658446) (lf 57727112224777) (lf 57727112224777)) (node (lf 7969930299079227113608) (lf 140752455336016) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7181262891) (lf 3228009))) (node (node (node (lf 11074117765) (lf 107214597963806) (lf 11074117765) (lf 11074117765)) (node (lf 11879678120) (lf 1116994970222805022) (lf 11879678120) (lf 11879678120)) (node (lf 1745107) (lf 1153055656032239652) (lf 1745107) (lf 1745107)) (lf 17114783975)) (node (node (lf 13758734477) (lf 1008922875703066708) (lf 13758734477) (lf 13758734477)) (node (lf 94905178124558541550665754) (lf 8265096208204882935862) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 614427) (lf 140753327554668) (lf 614427) (lf 614427)) (lf 17249067233)) (node (node (lf 10551960965571011592206) (lf 12482723886) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 97926681079912863791333380) (lf 9372063005305799114848) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638241477) (lf 3522871)) (node (node (lf 101716705222793) (lf 819738698689265688) (lf 101716705222793) (lf 101716705222793)) (node (lf 59928820162573) (lf 882780298319200264) (lf 59928820162573) (lf 59928820162573)) (lf 15906726093) (lf 3375481))) (node (node (node (lf 10134560903) (lf 837761900606865448) (lf 10134560903) (lf 10134560903)) (node (lf 3422855189) (lf 1117015860944044062) (lf 3422855189) (lf 3422855189)) (node (lf 1098995421161226388) (lf 8560090984400371990570) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 141303956185273)) (node (node (lf 1220629) (lf 100065759117336) (lf 1220629) (lf 1220629)) (node (lf 69823350956091) (lf 927843785336537146) (lf 69823350956091) (lf 69823350956091)) (node (lf 794719) (lf 8560226106682844512324) (lf 794719) (lf 794719)) (lf 3227913)) (node (node (lf 1466531) (lf 12214730806) (lf 1466531) (lf 1466531)) (node (lf 13893181639) (lf 140751649538068) (lf 13893181639) (lf 13893181639)) (lf 16577798375) (lf 3424585)) (node (node (lf 1053944578930204834) (lf 7822239225953552613400) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1062963875027697860) (lf 101164599705614) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 1144045712696983758) (lf 10939990040)))) (node (node (node (node (lf 1138821) (lf 1335408) (lf 1138821) (lf 1138821)) (node (lf 26941189349391) (lf 9150539907251877609496) (lf 26941189349391) (lf 26941189349391)) (node (lf 131405532684431) (lf 882786895388966932) (lf 131405532684431) (lf 131405532684431)) (lf 13577312605488242360368)) (node (node (lf 900803497552822404) (lf 900822190994817082) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 135802102669479) (lf 918836583665713198) (lf 135802102669479) (lf 135802102669479)) (node (lf 2023575) (lf 1071957878330212402) (lf 2023575) (lf 2023575)) (lf 17249034485)) (node (node (lf 1261021641035644936) (lf 14227767326) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 140200551866551) (lf 9371954901322555981888) (lf 140200551866551) (lf 140200551866551)) (lf 843843) (lf 3490079)) (node (node (lf 1035920284480454790) (lf 113263120072776) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128107132035271) (lf 130856850489454) (lf 128107132035271) (lf 128107132035271)) (lf 128108474212521) (lf 3318163))) (node (node (node (lf 4630585349) (lf 1008895936929988632) (lf 4630585349) (lf 4630585349)) (node (lf 61026049777679) (lf 837769590141796382) (lf 61026049777679) (lf 61026049777679)) (node (lf 62128917192777) (lf 9002812838871671652388) (lf 62128917192777) (lf 62128917192777)) (lf 2023543)) (node (node (lf 11476885643) (lf 1116998271643877440) (lf 11476885643) (lf 11476885643)) (node (lf 136901614297241) (lf 1144050653250650158) (lf 136901614297241) (lf 136901614297241)) (node (lf 14564368537) (lf 1062953978012991550) (lf 14564368537) (lf 14564368537)) (lf 141304358985919)) (node (node (lf 1269787) (lf 12215222326) (lf 1269787) (lf 1269787)) (node (lf 141300197744817) (lf 9371954907919625748556) (lf 141300197744817) (lf 141300197744817)) (lf 8929278100447367282850) (lf 3326251)) (node (node (lf 92919941079177) (lf 139651802185806) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262142083443753096) (lf 140753462091886) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 15906726059) (lf 3195245))) (node (node (node (lf 13221798021) (lf 107215269134366) (lf 13221798021) (lf 13221798021)) (node (lf 1466419) (lf 918844280247222302) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 828760199111524390) (lf 1744981) (lf 1744981)) (lf 13872496543863466164312)) (node (node (lf 9961448981879698046982) (lf 1117009268907638868) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 105015911211163) (lf 9150593966940080570422) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056415) (lf 1062957271447273532) (lf 2056415) (lf 2056415)) (lf 17249018081)) (node (node (lf 86441664369572064459407374) (lf 13825065006) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 125907840344261) (lf 116007872462860) (lf 125907840344261) (lf 125907840344261)) (lf 15906676901) (lf 3375425)) (node (node (lf 6789194545579406164104) (lf 954846689523646488) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 100344827885064449117683724) (lf 1153029265873731592) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 15906676909) (lf 3473785))) (node (node (node (lf 11208351879) (lf 100066497314862) (lf 11208351879) (lf 11208351879)) (node (lf 7852236837) (lf 1008898681950552104) (lf 7852236837) (lf 7852236837)) (node (lf 778263) (lf 1062942977796046890) (lf 778263) (lf 778263)) (lf 9445854497302812229816)) (node (node (lf 10268876933) (lf 112160387203096) (lf 10268876933) (lf 10268876933)) (node (lf 35738356146207) (lf 9371900854828492554298) (lf 35738356146207) (lf 35738356146207)) (lf 1843423) (lf 3195149)) (node (node (lf 125905692598437) (lf 109963645616186) (lf 125905692598437) (lf 125905692598437)) (node (lf 13893165191) (lf 140751649669156) (lf 13893165191) (lf 13893165191)) (lf 16040911015) (lf 3457357)) (node (node (lf 97318390292621) (lf 9371765728147973521432) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062963875027648652) (lf 6567779561946705330196) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 139654017630414) (lf 1597612)))) (node (node (node (node (lf 1138823) (lf 17046986878) (lf 1138823) (lf 1138823)) (node (lf 61026184060967) (lf 9371954879332323426328) (lf 61026184060967) (lf 61026184060967)) (node (lf 8781650092566125265038) (lf 1153035863748902932) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 9224480056519836713138)) (node (node (lf 900812294652502148) (lf 1008908582051905594) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 105015642742935) (lf 1008911876090232878) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973385289) (lf 1098976173398392882) (lf 5973385289) (lf 5973385289)) (lf 140754267570412)) (node (node (lf 10268893333) (lf 17046683678) (lf 10268893333) (lf 10268893333)) (node (lf 139650863194294) (lf 8265060189303468556360) (lf 139650863194294) (lf 139650863194294)) (lf 1990885) (lf 3227941)) (node (node (lf 26940786663461) (lf 136352864600136) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912455598217) (lf 17180549180) (lf 114912455598217) (lf 114912455598217)) (lf 1049465172316979368) (lf 3473761))) (node (node (node (lf 2483200005) (lf 1116982327987077144) (lf 2483200005) (lf 2483200005)) (node (lf 62125695688745) (lf 100063074762782) (lf 62125695688745) (lf 62125695688745)) (node (lf 123709085556937) (lf 1098979475154960420) (lf 123709085556937) (lf 123709085556937)) (lf 7986896951)) (node (node (lf 1207006482449645572) (lf 954873085252239432) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 864792845495894168) (lf 8264979114614571089974) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 16711885001) (lf 936856486981271620) (lf 16711885001) (lf 16711885001)) (lf 140204578824383)) (node (node (lf 1269899) (lf 13691617356) (lf 1269899) (lf 1269899)) (node (lf 17248559281) (lf 1008919573745631310) (lf 17248559281) (lf 17248559281)) (lf 7852630117) (lf 3309873)) (node (node (lf 128104984289447) (lf 139652204838996) (lf 128104984289447) (lf 128104984289447)) (node (lf 13893214411) (lf 8560027915313891016712) (lf 13893214411) (lf 13893214411)) (lf 16846250155) (lf 3162479))) (node (node (node (lf 1543577607) (lf 10939662366) (lf 1543577607) (lf 1543577607)) (node (lf 133603213631667) (lf 1117002666804314142) (lf 133603213631667) (lf 133603213631667)) (node (lf 102762974726248130400632852) (lf 101166210318374) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1693419988264484952)) (node (node (lf 13825597578) (lf 1117015865977405536) (lf 13825597578) (lf 13825597578)) (node (lf 1126004372998078618) (lf 7822284280641524072506) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1728667) (lf 140751447654460) (lf 1728667) (lf 1728667)) (lf 3162371)) (node (node (lf 15033958552) (lf 16643981358) (lf 15033958552) (lf 15033958552)) (node (lf 117111747289221) (lf 140752454778892) (lf 117111747289221) (lf 117111747289221)) (lf 1892455) (lf 3506497)) (node (node (lf 8560118009301034107016) (lf 1143997876691779608) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912724082885) (lf 101164465487884) (lf 114912724082885) (lf 114912724082885)) (lf 69826572574799) (lf 3219847))) (node (node (node (lf 7305658333200028598407) (lf 112163272884270) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1499191) (lf 9371954888128416448552) (lf 1499191) (lf 1499191)) (node (lf 103367511432038938879508502) (lf 101166881407024) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 2056315)) (node (node (lf 954846693886673028) (lf 10201464856) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638576148511) (lf 1116994970223247418) (lf 34638576148511) (lf 34638576148511)) (lf 12986944728738600517712) (lf 3162383)) (node (node (lf 1026913085091496068) (lf 12483166266) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 57729259987013) (lf 116009885728810) (lf 57729259987013) (lf 57729259987013)) (lf 66528037642313) (lf 3490127)) (node (node (lf 130303739125901) (lf 8264979098121896673304) (lf 130303739125901) (lf 130303739125901)) (node (lf 100948774286038799349235726) (lf 9002749779680795328532) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 62129856946225) (lf 12483584058)))) (node (node (node (node (lf 1204363) (lf 94568939978776) (lf 1204363) (lf 1204363)) (node (lf 34637770743847) (lf 1008898681950502942) (lf 34637770743847) (lf 34637770743847)) (node (lf 53331750412365) (lf 8560036937906308562980) (lf 53331750412365) (lf 53331750412365)) (lf 8121131093)) (node (node (lf 2885804043) (lf 1116994973108994106) (lf 2885804043) (lf 2885804043)) (node (lf 9076626847213796245654) (lf 954876376337989678) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120967257) (lf 1153055656971763762) (lf 8120967257) (lf 8120967257)) (lf 17181868268)) (node (node (lf 12416393365) (lf 105564391079976) (lf 12416393365) (lf 12416393365)) (node (lf 175926223028284) (lf 1008916275210747976) (lf 175926223028284) (lf 175926223028284)) (lf 1990887) (lf 3211559)) (node (node (lf 57727649128487) (lf 123158993305676) (lf 57727649128487) (lf 57727649128487)) (node (lf 119311039013001) (lf 950373883738456132) (lf 119311039013001) (lf 119311039013001)) (lf 7449976939) (lf 3162467))) (node (node (node (lf 10000343173) (lf 92369915805726) (lf 10000343173) (lf 10000343173)) (node (lf 11216124835161333678120) (lf 900822184887795742) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 123159329751244) (lf 1098968476816998436) (lf 123159329751244) (lf 123159329751244)) (lf 16712130791)) (node (node (lf 11610988683) (lf 1144024269602144328) (lf 11610988683) (lf 11610988683)) (node (lf 1116998273120665752) (lf 7527136373262611120182) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 1007709) (lf 1098992670636671056) (lf 1007709) (lf 1007709)) (lf 9445881521099197104318)) (node (node (lf 1269909) (lf 1409136) (lf 1269909) (lf 1269909)) (node (lf 1630403) (lf 9371954912317672259668) (lf 1630403) (lf 1630403)) (lf 7852564517) (lf 3359031)) (node (node (lf 128104984289445) (lf 16643981424) (lf 128104984289445) (lf 128104984289445)) (node (lf 8634004080183119200394) (lf 8560036922513145774088) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1639371844329750628) (lf 3457393))) (node (node (node (lf 4764852231) (lf 139648916504606) (lf 4764852231) (lf 4764852231)) (node (lf 1089973376418857106) (lf 116555749425182) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 134704470204565) (lf 140748628918310) (lf 134704470204565) (lf 134704470204565)) (lf 141303956283609)) (node (node (lf 12013707411) (lf 10200793112) (lf 12013707411) (lf 12013707411)) (node (lf 1564735) (lf 900822187572265018) (lf 1564735) (lf 1564735)) (node (lf 1126021966727823514) (lf 140753461166140) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 3514795)) (node (node (lf 417827) (lf 109963377180726) (lf 417827) (lf 417827)) (node (lf 8412634141899923931268) (lf 116008006680590) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7449927719) (lf 3227973)) (node (node (lf 10994736881380117200906) (lf 954857689203769368) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 130306155323589) (lf 1098955282677465100) (lf 130306155323589) (lf 130306155323589)) (lf 110621361578709332567834670) (lf 3441023))) (node (node (node (lf 9740205152082650513412) (lf 136350381572142) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 105015777091763) (lf 1117015864433901664) (lf 105015777091763) (lf 105015777091763)) (node (lf 2023641) (lf 1062950678941237296) (lf 2023641) (lf 2023641)) (lf 2056435)) (node (node (lf 3691241495) (lf 1409054) (lf 3691241495) (lf 3691241495)) (node (lf 69823216705567) (lf 9371846814931498893376) (lf 69823216705567) (lf 69823216705567)) (lf 15101272273) (lf 3408153)) (node (node (lf 88859811120685952419553314) (lf 112163071557696) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57730333745221) (lf 122607895969840) (lf 57730333745221) (lf 57730333745221)) (lf 108807751488355205487820840) (lf 3473749)) (node (node (lf 130303739076749) (lf 9150449835259330035736) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912858300615) (lf 828760197903564820) (lf 114912858300615) (lf 114912858300615)) (lf 62129722695761) (lf 13423370312))))) (node (node (node (node (node (lf 155655) (lf 14228676692) (lf 155655) (lf 155655)) (node (lf 1062946280693858444) (lf 8265060162915189489688) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 131405666967695) (lf 1098979474081218580) (lf 131405666967695) (lf 131405666967695)) (lf 13577312605488510992432)) (node (node (lf 110511187370117) (lf 1116992774085738550) (lf 110511187370117) (lf 110511187370117)) (node (lf 105015777091735) (lf 1144014369366392878) (lf 105015777091735) (lf 105015777091735)) (node (lf 1827015) (lf 1153035865627951152) (lf 1827015) (lf 1827015)) (lf 17114816699)) (node (node (lf 12282159239) (lf 13422362654) (lf 12282159239) (lf 12282159239)) (node (lf 106115691405495) (lf 954868681635692608) (lf 106115691405495) (lf 106115691405495)) (lf 876645) (lf 3359007)) (node (node (lf 127005875298439) (lf 136352327729216) (lf 127005875298439) (lf 127005875298439)) (node (lf 114912455614661) (lf 104465953349694) (lf 114912455614661) (lf 114912455614661)) (lf 136904835915945) (lf 3490135))) (node (node (node (lf 7158066364012550996100) (lf 900827138058944536) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026049810447) (lf 123151745138718) (lf 61026049810447) (lf 61026049810447)) (node (lf 53331750395977) (lf 828760198977306660) (lf 53331750395977) (lf 53331750395977)) (lf 16712114389)) (node (node (lf 10403045515) (lf 1008911880586788928) (lf 10403045515) (lf 10403045515)) (node (lf 136902151184567) (lf 123152819290158) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101272277) (lf 134152767569980) (lf 15101272277) (lf 15101272277)) (lf 14093884494345342271550)) (node (node (lf 14564139161) (lf 136350717116456) (lf 14564139161) (lf 14564139161)) (node (lf 12953575609) (lf 927853680941187148) (lf 12953575609) (lf 12953575609)) (lf 1925283) (lf 3195179)) (node (node (lf 57727649128457) (lf 123159127523406) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560226109437932765320) (lf 140753059340392) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16040960235) (lf 3309929))) (node (node (node (lf 13221601413) (lf 102265520603166) (lf 13221601413) (lf 13221601413)) (node (lf 12886352044) (lf 1008911876090232862) (lf 12886352044) (lf 12886352044)) (node (lf 1728707) (lf 6567806593440074252326) (lf 1728707) (lf 1728707)) (lf 17114783927)) (node (node (lf 918828891447050372) (lf 116559172206676) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 94905178124557991190806554) (lf 9150539923744552026166) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1007643) (lf 140753461772398) (lf 1007643) (lf 1007643)) (lf 17249067201)) (node (node (lf 10551960982613777399830) (lf 12885426222) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926681115941660810297348) (lf 116007604027400) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15638241445) (lf 3359035)) (node (node (lf 128105521225897) (lf 837753097467183128) (lf 128105521225897) (lf 128105521225897)) (node (lf 59928551661581) (lf 1062924286098374664) (lf 59928551661581) (lf 59928551661581)) (lf 15906726061) (lf 3408249))) (node (node (node (lf 11208302727) (lf 11544059950) (lf 11208302727) (lf 11208302727)) (node (lf 7852154917) (lf 1144037459110920222) (lf 7852154917) (lf 7852154917)) (node (lf 729159) (lf 101166478753834) (lf 729159) (lf 729159)) (lf 136904835801273)) (node (node (lf 5704458261) (lf 102264782405656) (lf 5704458261) (lf 5704458261)) (node (lf 35738356211759) (lf 8265096210403906191418) (lf 35738356211759) (lf 35738356211759)) (node (lf 778319) (lf 1153049061109858372) (lf 778319) (lf 778319)) (lf 3293449)) (node (node (lf 1351717) (lf 136351656640566) (lf 1351717) (lf 1351717)) (node (lf 15503794375) (lf 140752454844436) (lf 15503794375) (lf 15503794375)) (lf 15638257863) (lf 3457353)) (node (node (lf 1053936882281627786) (lf 8264961083723387158552) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 936861435992506508) (lf 140747018305550) (lf 936861435992506508) (lf 936861435992506508)) (lf 139654017663206) (lf 13087473688)))) (node (node (node (node (lf 1204357) (lf 1597552) (lf 1204357) (lf 1204357)) (node (lf 61026184060971) (lf 9371900836136794882072) (lf 61026184060971) (lf 61026184060971)) (node (lf 8781650092566125297862) (lf 1098959680723976212) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16577896691)) (node (node (lf 900812293645844612) (lf 918836589504331834) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 105015642841255) (lf 954865381221548078) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076798002143725928598) (lf 1098979476094484530) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 17249034477)) (node (node (lf 1261056275853262868) (lf 15033171998) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 105565935583414) (lf 1116998268758130752) (lf 105565935583414) (lf 105565935583414)) (lf 106994141370981130044981282) (lf 3522847)) (node (node (lf 8486322021408760414342) (lf 116561655005256) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912455614601) (lf 17181597880) (lf 114912455614601) (lf 114912455614601)) (lf 136904835670185) (lf 3375457))) (node (node (node (lf 1409392645) (lf 1008913529116033048) (lf 1409392645) (lf 1409392645)) (node (lf 61027123585039) (lf 864791188308672542) (lf 61027123585039) (lf 61027123585039)) (node (lf 114912858317001) (lf 1153019372147982372) (lf 114912858317001) (lf 114912858317001)) (lf 8523817079)) (node (node (lf 13624500363) (lf 1116999922857476160) (lf 13624500363) (lf 13624500363)) (node (lf 106115288604825) (lf 7084387493895012302902) (lf 106115288604825) (lf 106115288604825)) (node (lf 15101272265) (lf 1071961177267748926) (lf 15101272265) (lf 15101272265)) (lf 141304358953151)) (node (node (lf 2080595987) (lf 12483657786) (lf 2080595987) (lf 2080595987)) (node (lf 17248559295) (lf 1144026463994773580) (lf 17248559295) (lf 17248559295)) (lf 7315726437) (lf 3178801)) (node (node (lf 128104447402149) (lf 123159530176596) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663051) (lf 630578718649188360) (lf 1663051) (lf 1663051)) (lf 16846282987) (lf 3244397))) (node (node (node (lf 7231862348606289805445) (lf 109964249595934) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3959873587) (lf 954873077803057182) (lf 3959873587) (lf 3959873587)) (node (lf 64327135043605) (lf 801731997163995174) (lf 64327135043605) (lf 64327135043605)) (lf 1693419988264583272)) (node (node (lf 9961593105863866925062) (lf 1144030866671910996) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 138001528610987) (lf 9371954895824997842998) (lf 138001528610987) (lf 138001528610987)) (node (lf 1826971) (lf 1071964470836232252) (lf 1826971) (lf 1826971)) (lf 17249018049)) (node (node (lf 1581209) (lf 14227767342) (lf 1581209) (lf 1581209)) (node (lf 112713432342661) (lf 950367282910494732) (lf 112713432342661) (lf 112713432342661)) (lf 16443547845) (lf 3408193)) (node (node (lf 8560118009301034123428) (lf 1008889885857398808) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 100344827939109294114947084) (lf 1153049057083326472) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 15906480301) (lf 3506553))) (node (node (node (lf 13355835527) (lf 102265520603182) (lf 13355835527) (lf 13355835527)) (node (lf 7852236821) (lf 8264961092519480180776) (lf 7852236821) (lf 7852236821)) (node (lf 974919) (lf 1071950177185005610) (lf 974919) (lf 974919)) (lf 9187586568371679461560)) (node (node (lf 14295441557) (lf 113259898847256) (lf 14295441557) (lf 14295441557)) (node (lf 69823350956079) (lf 1008908578629353530) (lf 69823350956079) (lf 69823350956079)) (lf 1827023) (lf 3244301)) (node (node (lf 774711505958748292) (lf 112162668904506) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 15503777927) (lf 140752454975524) (lf 15503777927) (lf 15503777927)) (lf 16577781927) (lf 3359055)) (node (node (lf 130304007577771) (lf 7379535382582227583000) (lf 130304007577771) (lf 130304007577771)) (node (lf 1695823) (lf 828752501322055700) (lf 1695823) (lf 1695823)) (lf 1144045712696983758) (lf 1597486)))) (node (node (node (node (lf 1204359) (lf 17047249022) (lf 1204359) (lf 1204359)) (node (lf 34637904994319) (lf 1143997876692451352) (lf 34637904994319) (lf 34637904994319)) (node (lf 8781650092016033906830) (lf 6494001601647080685604) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2007157)) (node (node (lf 1138699) (lf 1008913531397734458) (lf 1138699) (lf 1138699)) (node (lf 7010591510958326464662) (lf 1144019866924613678) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120901717) (lf 140749434224690) (lf 8120901717) (lf 8120901717)) (lf 17181917428)) (node (node (lf 12416393367) (lf 11544100904) (lf 12416393367) (lf 12416393367)) (node (lf 139650796044470) (lf 918844282663174216) (lf 139650796044470) (lf 139650796044470)) (lf 1876163) (lf 3309861)) (node (node (lf 22542605918217) (lf 139651399532616) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906181) (lf 17181597756) (lf 128107668906181) (lf 128107668906181)) (lf 9150634525732254580904) (lf 3490145))) (node (node (node (lf 4630683653) (lf 1116999920173121560) (lf 4630683653) (lf 4630683653)) (node (lf 62126769446959) (lf 1116992771199516702) (lf 62126769446959) (lf 62126769446959)) (node (lf 1008921229322191048) (lf 140749837729828) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 8523800631)) (node (node (lf 147339658502154) (lf 1008916280780783688) (lf 147339658502154) (lf 147339658502154)) (node (lf 1116998273120780456) (lf 837769593765707830) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 14564270233) (lf 140750643200068) (lf 14564270233) (lf 14564270233)) (lf 140204310388927)) (node (node (lf 1532059) (lf 13825835086) (lf 1532059) (lf 1532059)) (node (lf 1153027620231119024) (lf 9371954909019137376334) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 7315693637) (lf 3326257)) (node (node (lf 128104447402121) (lf 15033303136) (lf 128104447402121) (lf 128104447402121)) (node (lf 13758980235) (lf 6494001586253917896712) (lf 13758980235) (lf 13758980235)) (lf 15772246187) (lf 3244399))) (node (node (node (lf 2617319431) (lf 13087146014) (lf 2617319431) (lf 2617319431)) (node (lf 837769598262853778) (lf 1008918473160097822) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 102762974708232082422267924) (lf 936839987327369254) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1693419988130267224)) (node (node (lf 13825597574) (lf 1144037461594194016) (lf 13825597574) (lf 13825597574)) (node (lf 1126004372998013082) (lf 864793390553235514) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2056395) (lf 140753058463804) (lf 2056395) (lf 2056395)) (lf 3187075)) (node (node (lf 303139) (lf 17046683694) (lf 303139) (lf 303139)) (node (lf 125908377182341) (lf 950349690858405902) (lf 125908377182341) (lf 125908377182341)) (lf 7449944167) (lf 3522881)) (node (node (lf 10994520702000933650442) (lf 94568200912920) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 130305886871749) (lf 140749837533196) (lf 130305886871749) (lf 130305886871749)) (lf 69826572574767) (lf 3416479))) (node (node (node (lf 1122313) (lf 116561319460910) (lf 1122313) (lf 1122313)) (node (lf 30239992635415) (lf 1008908582655885370) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777875) (lf 855785096081817648) (lf 1777875) (lf 1777875)) (lf 8523833459)) (node (node (lf 1237015) (lf 136349643374616) (lf 1237015) (lf 1237015)) (node (lf 69823216705591) (lf 1144016568390123578) (lf 69823216705591) (lf 69823216705591)) (lf 1585320401457348696) (lf 3293455)) (node (node (lf 1026915284114751620) (lf 136351925076026) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259986953) (lf 140751649718314) (lf 57729259986953) (lf 57729259986953)) (lf 66528037642281) (lf 3539279)) (node (node (lf 97318390243469) (lf 837753101091291160) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929465358) (lf 1153011674492731412) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 62129856913489) (lf 13087752250)))) (node (node (node (node (lf 1335435) (lf 107213927677976) (lf 1335435) (lf 1335435)) (node (lf 25841409253391) (lf 100059182383134) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843434573) (lf 6567806592340562624548) (lf 62127843434573) (lf 62127843434573)) (lf 16712114419)) (node (node (lf 9597722763) (lf 1116999922454822970) (lf 9597722763) (lf 9597722763)) (node (lf 9076653869361651826838) (lf 1008919572671741998) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288921) (lf 104465953177660) (lf 6510288921) (lf 6510288921)) (lf 2089087)) (node (node (lf 14563877013) (lf 109962437656616) (lf 14563877013) (lf 14563877013)) (node (lf 1441187619047702576) (lf 9150593976835685220424) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1892547) (lf 3227943)) (node (node (lf 57727112241161) (lf 13691125836) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035209) (lf 1062965523690389572) (lf 128107132035209) (lf 128107132035209)) (lf 7315742763) (lf 3228003))) (node (node (node (lf 11074084997) (lf 10939121694) (lf 11074084997) (lf 11074084997)) (node (lf 1369155862660497448) (lf 954865381221548062) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 123159329751240) (lf 140748494700580) (lf 123159329751240) (lf 123159329751240)) (lf 16712130743)) (node (node (lf 13758472331) (lf 1008918479804039244) (lf 13758472331) (lf 13758472331)) (node (lf 1531963) (lf 7822284278442500816950) (lf 1531963) (lf 1531963)) (node (lf 761883) (lf 140751448506448) (lf 761883) (lf 761883)) (lf 9445881518900173848766)) (node (node (lf 1269901) (lf 16644407416) (lf 1269901) (lf 1269901)) (node (lf 1663171) (lf 1144030862041284692) (lf 1663171) (lf 1663171)) (lf 6778560549) (lf 3408183)) (node (node (lf 101716168319113) (lf 17046683760) (lf 101716168319113) (lf 101716168319113)) (node (lf 1679437) (lf 765686707470549000) (lf 1679437) (lf 1679437)) (lf 13429734148749317144652) (lf 3482023))) (node (node (node (lf 2617434119) (lf 139651063988254) (lf 2617434119) (lf 2617434119)) (node (lf 4094058533) (lf 1117009263874179102) (lf 4094058533) (lf 4094058533)) (node (lf 1098997070630109380) (lf 8560145025396877279270) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 141303956283577)) (node (node (lf 12013723795) (lf 92369177608216) (lf 12013723795) (lf 12013723795)) (node (lf 35738356244535) (lf 8265060181606887161914) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321749) (lf 140753863868476) (lf 6510321749) (lf 6510321749)) (lf 3547567)) (node (node (lf 1351843) (lf 112162400469046) (lf 1351843) (lf 1351843)) (node (lf 8412670170696942895236) (lf 1071972719321268238) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7986798631) (lf 3293509)) (node (node (lf 102815948431499) (lf 1008900884732313624) (lf 102815948431499) (lf 102815948431499)) (node (lf 114912724033677) (lf 140746884087820) (lf 114912724033677) (lf 114912724033677)) (lf 110620845065368920025317422) (lf 3473791))) (node (node (node (lf 79791760605869319544422404) (lf 136352529055790) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 101717107957927) (lf 1144037462198173792) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777815) (lf 1098979475960266800) (lf 1777815) (lf 1777815)) (lf 2056427)) (node (node (lf 10268893331) (lf 376862) (lf 10268893331) (lf 10268893331)) (node (lf 34638307647519) (lf 7822338327135587500096) (lf 34638307647519) (lf 34638307647519)) (lf 17248821465) (lf 3424537)) (node (node (lf 88859811084653856798556166) (lf 113262583201856) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259970569) (lf 116010288382000) (lf 57729259970569) (lf 57729259970569)) (lf 108807456308923179341512744) (lf 3490133)) (node (node (lf 792728653582860428) (lf 7600959361861928157208) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 131405666967755) (lf 801722101559345172) (lf 131405666967755) (lf 131405666967755)) (lf 62129722695729) (lf 13691543628))))))
set_option maxRecDepth 524288 in
private def p26640 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x397627286310cf20bdc3518e1109ed396e2508e598aea195272bc4f302a9395622484dc9ca715a42ca4e2d888a38b2728c0a1004d393e225844501e9388631f866c8e0f1d343aa87db0f321c1c3cb8e21028d393670380f90f36051c387c7590e1d392e1368c2e9c9309ec3a0c7cb0e81391e0878e458f26390e3e586fe8c7318f431c852c9bcf379c0a34e418d021a5a71fc24d05a938f63a687550fb61e643838797028e12fc27b4e0385d6380c7064de39bc61f6271dc0fb05ea38e270cc4e5026213d43c787db01f20be470c4e1b9c361c1a71cc49f09ca04c471381469c6f101c2f4477b8d0a1a0c296470d8e1a1dec18f4e35888a118a719c34b08bd38c6222845e9c5f1e643cb4e2d81de118a715c0dd04ad38a633d86969c4f343c087409581f237e2049c09300160252712c5631c4715042ca4e2188d613da70fc2370641387633d86ba9be313a46f84e1b8fb61e3a70cc707028d37c627b878f0fb61c1c3ec8df09be712642218df28e8b1d643a24e1799e60c7470ac7970ef71e643aa46fd8886126407c80e7021e1bec37e87db0fae1c1c3bd8147097e1152709c6171bf938463c78e0f8fb61f62706c4e90c6e0bac3514e0b8f1e33ca704c4e90c6e0c0c3514e07893e13da702c6a31c071f643ed874d0639380607680e9004d37fe1b283aa9bfb12646fac44309be37d26fdcd1b08a937e627582e30262051a6fac0e71be937de22184931beb115468d8cf29be71154087877b0fae1bf26f8c14708e61a8a365c6870c7613c436583090d7537be2b186b89bdb187c312852c9bd71e643864de98f2e1e643e74de7863a37963838de38fb61d320b4c03902d1378625484609bbf0d2c2304ddd894a04422b8c0a31aa915be2b8856f091d376e2d985e69a4f1a1c32386ba8a4f05842b88d2681c3148c29380e104b93766293851b00ce06326ebc7cf0e071e643814dd58a82164a6e9c5410ba1374622e862a9b3b15a46ce4dcf815a13726e6c4b5091d372e2d681e49b9315042b481b50b251ece0b287b29b8f169c1024dc58b42089c04e81da9b8715a40da8d889b8302ac2048dbf81a201ac2474d3388f611f46994dbd8ac6179a6ddc09d043e076a196c32d049136e631f8db7896a163c3374db58152079a378c78d0de202ca6d9cd710e2136c60b2861104b51d7e3c6875e9b5f1c6c3884dad8a2a17421edc3db09b936ae04d80b287b30f6426e4da98aca14b2192c3250491369e1b480269b4b02640594da38952123a693c073031d19ce0258d268cd719ac23e86729b431ccc3d2c7c30f49367e09d8139004d367603681909b371ad42f346ed8faa1bb26ccc7db0f891b5639486d91aa5002636a80089b1b158c6c64d978f861eba1b0c33b07c60d8229dc3390a76113c1a4473987ae1372382c7d30e711b7e36f87049b2b135c1f4417582be151c0ba4d938a9a36460af81749b1f0cec1b04d8d8d62179a6c5c5630b2536166c287ac9b1301b40c64d878dda36163ea873082e3057c0b847b381ba35722e1c5c30db71b6c3d9471b8fa61c6a38fc15f009a154c0ba46d78e361b5c3d585bc8db31b6438f45a98b52360e2d584dc9b031c6c3e9872e9aff0cfc26e41878a5a009c0c3852d004e19246bec107053d1c9639286d70e5e08fa6bdc09b03ad35be38e87278faa1c9a289c1a902be35ec0b985110a2635ba6bdc00b001a063428d81e69af316b40f3417782be05da6bbcd710dd535d619d804d0aa60d726b9c15f0a8e05c26b8c7d30e4935be0c6801503cd35b668e81429ad702e46b4c7b11acf1e343784d658952118a6b1c6ef1ac31f0c3ae4d5f802e00740684d5d8c2209726adc09b017105be0af816e9ab3057c026855302e5355e3d787158f861c523cfc6d90f3e143a6aac5b303cd354e0ad805b043e05fa6a8c7db0e0d035e2a5869481ab035400a80d69a9f18443154d4d84fa0ae26a4cd4d1a9210a420d89a89a9b35244c9841f1319352e0b28133026e09726a4c999133e108c4c54d4780ae156c0bf4d458b2206f42a082049a8711e423b8d41826a34fe05784dc9a7b11e423b80a70156137269dc5a7067e0f6c29685e3077934e605485ad03d134de1908d358f921f2c3a84d3389da13fc27e86b909ae103a3b3c7bf0ecd166e00d800b0a9e0d7a2ccc59b0a221662698c4ed088a129c2474bb5833a06545da4d2f89da10c41da84109a2f13bc68b4d2d872e0e242474cc18b6617a263ec5b503cd31ee63d86030c02330263dcc7b0bfa31f2695c5af0bc934a616c83ad8d161a2429643a7875a11ec1d34d27867611742a783609a4b057c2a981769a471abc36945af8b6216bc26e4d21877213742d784169a3f12dc0954d1d826604d40134d1b8f22160e3eb877a8b03160c28285808eeb13c424786b309b91b7636e877488db11cc23686a29a3313bc1b283b5085e104268bc3650829345634386bc9a2713b421a85029a231a0434d45ed8b6607a22f5c5ed0a3617aa687c7070fb61bea686c6470625342e27581310cf20524684c6a31a0f1c343cc87e09a0b078c0f381370b6a0b4e2db84dc85a30b4c26d82d09a07155c2d085de9a03150c2c84cff85b60c7267ec5c50b9614b267dc5c70b9a14b267cc24f04f533de252865099eb0ba46784cf389ca124c26f84f699e303f40a340a18142029426e4cef81ba096a676c15702d1) (q (ReplayFast.packedGroup 6 0x137c77d4f078d720ffc26e4f0588a6160c3c884f48dbb1b743e04f038a9e0d7273fce7f08a13c061da840e9dff19e417a8d089dfb0ec41fa4efb89ea1e442c18dba9df313d468d84549def19ec35e4ef38d8a3bca71ec54506b935f60c18d7c9c0f1e347038e3d0682185c2324ef581f23b9a692c04d1a493bce3238ebd8cf61aea72ecde904a1194e329846f070538f62ba86569c331a0416a4e078eca1e342ba838308de19526fbc67b0d71372e1d883f29b77187422a4d7b875e0f2e05883ca9a8f175c18086a69a8b189c7184d3b8e2e359c05d4d218c7e19ba685c3650745341601e804108c101a6034848e820b041401343c987920fcc6bc8768976b35142cc4351888a0d42272c4e51c791c1e27287068fb7029469d47d782c634123eac1311d791f4e24f8e188f97137c6fb46fd89d61bf23e4c49d1cb91f0e2778d208f7f0bf468547b984de381a0b4c53f02d11ed60b08dca8f5b058c6e547a982b236ea3ccc19b17691a8e0cf8d4689f7056c6bd414989d605220bdc15902f5094627284fa82bb0574128417f82b205fa0bec15902f9076e0ad81da83af056c0eb41dd82b607720ecc15b03b10d1619c8344868f0ce41a3434986720d2222bc44308ad0fd627383f488ab110c22a44518886114222cc44308b113e627284f889d313a4351414d89d605320a2c4eb0289052e275814a8d4b13a435246a189d21a82354c4e90d510fee27383fa87f3139c1fc43f389ce0fca1fbc4e707ed1e1e3cc87868dcb1f0c372475b8faa1d6a389c7d50e251e763ea87ac8edb1efc3b644758f9611d23c6c7cb0f911e163eb87848ed71f5c3b5473b8fae1cea264c7db09911d1e3ed87468e971d2c3dc478b8e961ea23b0c74b0ec11bde3c686f68dcf1e34373450f8fa6143a004c7d300111e263e987b48deb1f4c37a450f8f3a143a264c78909911e163c584c888eb1e1423a47878f0e11d2778c62f1d2319e40988e90830305640c04eef81fa051e275814689eb139427a4eed8c22037c140825a9c6712a471946a789d21a9a67bc63119ed33d62758cf49bdf13c46f74ebf89723afa715c1651c5537862228de08a7700dc29d4d9d82c236726e2c15b1b8936d60b18db49b730aac6dc4d8982c236222b8c1630ae134e60b18d389dd715446a74d5d82ca3572774c56d198131f60b18c7c9a2b13c468a45ed82c617b21acc33b06b10d7e19d835e8c2b112430a40e38896038a0b9c15f02e5063e0b0818e832305840c841e382c6078a281c4ed0a0506360b0818c831705840c5418982c20622232c44508c911862228460877b0cfc1de435b86760d6a1aec33b06b91046277841086e30cf41b841e982c607a20f2c16303c9079e0b181e6882713bc209440f89de103a20ac4ef0829105e27784168d8313c436046b989e21ae235ec4f10d7909760b2825c84b7059412d425782ca095a12cc16504b133be0b28cee8d7713c435d46bf89e21afa74bc67b1d2d370e0b08dc28a2707ac2894d13895e344a773c0e7021d3b961da83e89c7303e471c4ee38cf61b0c34b4ee19cee194276fc03b01153a6622286291d3137be3228dee9dbb039c75d4edb8c5e399275bc4ef06ca123a703c2711861365e1c8848e8ebb365c3ae47978a8e165237fc4e51c0e1e5c3c987990f961f3c37f8eb69db339fc3294eb7894a01e42bc8eb689ef139427b4ed7894a01e42bc81111bae195276ac43107c93b4e27580f9028d34d669a831a9da310b43064ecf9bc60c826ccc0e51c691dbe6cc876e9d9b1d3418f4ecb8cfe19f42964ec989b61a6a3b2c7cb0ec93ade75b81109d0f13a433c8e869d8f19543e287d98fb613a43ec86a29d8b37a432a4ec38cf213a417b86370d4537c66f88ec188d611a46844ebf8c7e0ab43384ebd893a19e417e8df088bf18c432a44538886114a1a8c45f1c660d442e84ebb8c3a37ca742c4eb1d093ae6268848e9d6f11cc32a4eb58b4e39d2759c0e508c712ac2314eb184720c82757c6710ace123a756c6c30c7619b2745c4f10d863a2a726c4eb1c9935560b18d549d5703e40874e6b888a39aa678c4eb060633c2754c4f11d153a9e27582ff19e13a6e74d87cc8eff1e643bf4d798fb61dba089c1631af10436089846b02193a9639e874c9d47043c750ce430ea1118e22284629c6711147194ddf888a377a74fc75706453a76119892a9d3718343dec7bf0f793a661a8845e9d2f13c4361863b0d75118e31384629d2b1d341904de789d6379a749c2e301f20c746f28df89a4f13b418686c51a4d3a4617e8d0989d2342214cc4a505313a3673f86509c0b13a4702430b86163a32747c3b509b939c673886509ccb12747324299821e375c3284297852e123414c4d099a12051a746c6471c3b13c43638e1c9d170c346934e898fb21f6c3a68cfe9d0f18bc1728e049d0b051c6f283209d07101c06a4e819bc60c7a73fc5830f8d39f60988e7c9acb11146b24e7d84f60b1439f87498fae1d2273dc4430686114273cce7904f51cf63ed873c9bf7110c26f8cf30c3a37ea73ccd990e7939de70787c48f071f6c3c184749ceb1904322852c9ce7169c2a485d09ce309bc0874e6f898e3822736c44501de39ae25684629cd3185c3284e678bf219523acc4df0c3a37da3abc7590ead399667987970f321f3c731c61d0ca139863ef87738f7e1dca72fc63119f1) (ReplayFast.packedGroup 6 0x2be417b83031489282e505900715762b244f68a39159e137c07c8eba941718c45a28e3b1cca282a71dd00915e52d1631882f7060639dc7328a3e957718bc7f78aba95a33e9c2c8851d0c552ae62a8817694af003400e80f4946f38a433d8e1d0d32183c7cd4273968a283c1398fc2941f2ae45688a3705fa3fd2139c4930e7609cc50789f884e709cc17b8a56968b2b345788b45049e1cec7e24abb957618bc8024a0f9f62043a505cac915da298471d8a0e82cf39dc7ee8a0b0ca21f1470781670cf23fda0b3cacf02ce402617a8a669fef13a47618fef85fa3fba73bcfdd14162ad44fa8ae714822bcc30e8ff71ced401e24e8a0a9fdf28cc7f78a30a00b2ad47f78ab2a00718c47ef8fdd0c5e2aec71c8a38a00303e47138ed29fff012c6c74e499a2a18dc57ccb4504e62be268acff5159927ce7ff89f31462279471c8ab293e73ffc4f98e49141e273476180fd1a2a1f72724c0fb1c72397c53087410fba3b0a4f9cfff15da39244f94fff893a3fba724c49d01f639243ee879309d23f3625e84f69c9312747e64a578e76093c13986370cf2392239dc0fd01f6274a139ca6b1c7628620b3ca0b14ce2cf457980fd049e397c39f873b0b0609cc7fd8a7f02ce295c0628ffd8b9e081a505c497094a282a7fdc4e308a90e361cd838d091d159e2b38565091d3fe626f84549fdb3fcc34c869d0cfa2cb62a8862a94af3fb45968adf14ae281c33c8e769fef12f47a24fed959a3fb455a4ff5957228dc71c89ea9f4f150c7d34e4b849e258a64ec15b02d131166228c9d1c96325a64ec26304ce30fa622cc45193a337a7f7c61d1fdd3ed67da84f49fe715340fe81769fd7282c2528ac515ce3fac07d8fc69fe318bc31889689fdf137c7a24fed9fba19443e2873d1c1e3fac7a284bd09c613a45964feb94162b1407d8e5e9fd303ec0874fd985460c9c1998fd89fcf125c7f2c61d09c63d127f1cee109d13f863178631159137a63288de909e93f7e317863113d93f763178631159d3f6e252878d1c861954239810e9fb304dc720868105aa3f5e3088cee98fb0b5463e82d09fab1a0434c8fd305b1075e04e820d03ad3f4e0fa81129fa31a0416c4fcf897e12f46844c9d84be3272724ce4909d11d163a287e29f9b390c0874fcb81f60a627e4c2f71cbd3f1e3a18703021d3f0e5758fc314193f16761863705ee39227e1cac716823f0676182f71f7f03ec12786371c9339243ee4fbd8e4e1cc27ddc2e901fa139418e4f93826e3e4a7dcc35301e637827dbc6db0b7d3ed63ec878e9f670ec40658f349f63390c3c98cf29f5f0c142eb8df51da538861538e209f5b175c3534fab810a009a7d4c307066d3e9e2a0869c9f4b3ccc1fc4fa38cf20bec2744d4f9c821a6416a85491a9d3e8605181e69f3f3c843c74f9d84f61cf437d4edf80ce3b7a007ccef04b6050c00e800f018d34563a08e5e861338a4363867b0d32152427881370612345416b8e1d0b4e058c2418d7f1ce93e6626f84f49e57386c679481d9262054c40e4df59a0e1a9a40ec81d127537c66a88f5094f7158c3bd49dd85f63caa4edc5b7015e079a40fc7430e8237ac3ee8e6e903b24c440e8a7b103e23824ecc13105fa19e46f8481f903e37d24ebc62f0ca1207e40f8930938716242c6852c903f185c49c8cf30f1e35447cc8e410d9e187449f481d94f624ec1858f9d103a207c4ee89d91d6a33cc184878f1386275c7cf89da9f3b3e746facdf512713e7e6a881311d4d3ad6714867b0d8e1a642a48e1d1d6a1af27cec6171c531b1c7144f9b8a9218aa7ccc8fd12823d0c4974f978a923e562d3852c869b16341a683a29f271a1c16a4f919ac60d127c7c58f0ce13d0e0988f4294f73e3c4ee849f14f53e3e24c849313bd3e363b087189f17178c2f0852c9f13152c1ae47778d721aec2e982dd0eee0fe277fc0fd1dfd3b6676c84508eef1ddc38781489f0f11d43ee4f8586820faa7c1c70f0fa13e063e78f7f9c5e13da360c6870d813df67a081429ef70d942074f798aee195a329ce3508c2185c1a086529eef1e343b286529eeb38bc27c4f73810204047ac4f7189b20fa26e5c3631b953dbe26f8493084e0d0c7824f6d86be152c1f44f6b80da06427b4c30d0d813d9e31d86709ecb386c27a4f638d8619ec7b0c63b0d713d7e12a86149ebb11ec245812a9eb7162c2964f5989720acc0954f578aa6363a7aac6311cc93d4e3b9879487970d041e54f5185ea04c477741458baa0fe41fb8471098a05127a7c36508793d3617a8e5e9e97169c2e841cf80ce073a7a4c3410c2e38c27a3c4d70d353d1674684549e870bf47694f41808e0d7279fc4d707d53cf6020808c9e77163c2c5835c9e5b04dc3408f2c9dff04c477f4f3980c6023279bc6870d753c1e09b86871e0d3cd635d86b905ba174c0a583f71e671dcc3854f3181ce37ca797cecb09b93cb634c869709ba15242d585d09e57175c3524f29821e3c9e23986508d43130c3504f25898e13a2791c0a1018d3c866a88e0f1cdf39bc6784f1f8c3a039c14c4f1d894e140a3cec59d0a5e15fc2df879d0f453c6e31786a09cef382473b8cf69e331a1c26e4f0d817e3c3278bc0a91aa93c5633c8f138c5e13a26ccc6171b313c462d7840b07793c3e1b284109e1b0edc1f34105820e0412785c4b10d9a140a784c6170d35346e68d84509df7))) (q (q (ReplayFast.packedGroup 6 0xd146b180b4993300ac6764c9380e601b42084c658b5a07bc6da4c638a72314c6ab85be9113155c4444c6181363132444c5331112314a62fc5a70ada38da629c03119d9313e1ca8d74989b1684107823f1f7a076a624c56d0676058c6aa8ecb1a81311e02d855b1873084c11f8d8102fd30ae28285090b7d307e03e87610dd1306604d820903b52ff660c8bfd04d6309a60cc26104be2fba5fcc5db0d492c9e24686b90d7615b414a8190962f2fe458b8421164d305e06f829104b52c4e2158b12962b107c2118b14962710942168b1297f310742138b1a97e712ac6a24bb98a8215243344bb7893609424eec67913b928de062814290fb12842ba8f7690db07940f480a3040d21a62c5866e90cf01042a2839906b9219665d8c790bfe32e2431c5ad0a9a07cc2e8486183e605c2160c0ef08c105e63638e9702f228da10ec1e903fd05e627881791d6a0cfc70e84830cf6137419d847d17e505e616081791d2e0874430886310f9087670e86450d8e3a5c1208ddf0439218e0b1816505a205e4185886110de21b471d883e90c3058c0b081651892318c623821118c10b060b281790d8e326c0b1816505a221ac185886905e6219a10ec17902c60594168815f02c221841608c1f185230ac60c821d184621ba430c16302ca0b44185886310ca21840b281790d8e326a430c2f310c10b06160801102c2059400c81991772313c0458c4d02422fe2160c16302ca0b440b08c531926326463282c1043a21ba5d9c54b0a9e1a725d8cbb3034606740d38bb097672ecc0d28199176d2ece60b8bb297f309ac5fc4bc38b961a625dccbc3034a06645dc4bc398a6065c5e14c2398560b0460f4c1b893a10ac6f44c0b814e03425fdc67b0d312fa60a7881c97c70f8421e48c38a9a05ca44dc89b118622e421588b2918710b421388c09137234445b842311851fc62498ef882f33874241847d0d8e19ec74b84f1146e05e40b18bfb1d6905e6278830b1d2e1b1c33d8e1d08fa120c51b8bfb1d6a1fc4363867b0d320c2c12682d109e23a5c70e847d090628dc5fd8eb517d2173c0af801f02c2191435e824f1136211c0bc81ff027e05046788be310dd05e644e8161048221bc6ea886502f20bfc2bb8c5e97f70cfc19d84dd17e704f42304beb89c231ca5f4c869049e21aa5f1cbe304c2097c5f58be904162fca5f1cbe304ca30e460d821118452f8e5f18c0b042e2fea6f9c4310a05226e44c889b1d69377e7d385928577059c15d40d78c52035c7184d158b66079260bc19f182d31ce24e85771d8a13da628c1bb02dd3126628820b043a3122628cc7304123142678cf1109b905c62a68170968b15b47b54b4184e633b259dc8f5085623b257cc49d09ed2bb61fb84bb09e92bae27084f495931384563c42b09e913062608474958b012402684609577147c29285e8956703f4318849d06063f3c532cf9f09ed298620c825094331e347218a1894bf12742168e5d1cb128fe3de860a946312940874a19894a286467b43f389860fca50ccd99021d283e3188fca941b33ec34c49f9887e27ac21e49ed8776009a4f5c4a91bbd279625483aa93c7038c01349d58086011c23049d3808a3fca4e2c09f01a5232e24f84f6911315fc39dc78b0e310ca633c8fb4855f3cac77741678e760ca41578153200e059c444861d09be039c22a85830f8e1e0436f8f289113059c39d861d055e054c80382a31fd6274c36388e7119622244f682fd1389274e1938167055e1cec19482b1054628dc7ef8e6491973f7c30e86510f8a1cf47078ebb1d862752444cfdf13da278c33c8fe282cf0c9c0b3474581fa1d120b3c2a30e760abc0a9832902ce0ac444447459d861d147e4488993a6353c465900713ca39a444449e58f8a1f3c6a88e0f1c5e13dc25f89eb13ca2acc5648f43146127ae4f58a3f19e22bb24f5ce3b1d8629824e9c6c7146d232e3168e1d1fc122266a783330d2e136c33e814304b231140228fec910f13dc3c9878d1c8639c239dc2b1055e0a8c39d8a0d158e03ec46588cd1a9e2bac52f824f1ea20bd4384874104f618dc5a083271d691cee1588d4f0652054c0b382b1055e0a8c44389eb13f2093c39d89d305ea0c9c1998f51146e1c2450c87410c6e09ea443c0e714ca221c4448d15141e0b7475a4a6581f6039c26f8493064e0ccc6f9810f146e1bec55d8e490e7a302c131827a8653054c15882af05460ca45668a131676039c24c8a651a9e2d145784a0b9f1a0d12194c15305620abc151832913ce273c71d8d4f13e90ca60a982b1055e0a8c5628d4f14b6282c7e383289417039c8038af91f8e043c37d873d146629045058e5e9f8f03ec5194af981ce28dc16e8a33148203ec7e38e5e958b0abc0a9900705620a8c07c8feb158a18740738df3021e12fc37d83291aa23b4c16e8a3715f10ca61948f1f0c5a38747ee4ac5958a38ec5734feb8562353e1938333026e1a046a74fd98b9e1a627e2c57f00fa1b9c3d34fc3880e10f27d8c3b107ed3e9630b82989c773aec71d8f509f3704e412d4b33966617645524f4d8ba61ae2746ce8d08a13aee07e8f4c9cef148c2e84e3b9bd61d0a713cfa502992d1609882f513e703f47138eee84e71c5437741679fb20abc07282b105460cc4193833302a628dc57c8273200627cc1398af91fd618740b34af994162aec5078acc9577) (ReplayFast.packedGroup 6 0x2976209841706ca110251ac0e51d5528a627886871a7e0b5a508c1851a0127a6220840e93a335d42324281829e0a023eac42713251f2630b8e6c850707ec06342818502298c27089d1094a2bbc1df84f70f1e1e4c707878d1c860a0c52187c9146a0c2c534862f14511f2625284f70f261e3467b87c90c2e38a45344283894a215c42a81370d020c24534862f050628d418382d705aa094c12a8edb0ca2297430b8fb91d32390434d85ad0ba2077c199818685071a0409b80fb19ee28c430b80e51c821a6c0a1832f20350a06140828314221384508849d13d241fc27b83090f1e37c44fb428385022adc184828321022d0a141cab70d0204dc07c84a50c5e0a0c565881f060609ec4f9824d01ca0b6416a8143065e404a141c62f21122acc3c78e0f09d20c145424281850223d407c830b20fa0c2c27090890f1e354470782830c5e1f54274830515250a0e57b900b05f22aaa140caef11ea1a0409b830705aa095412982d706163e8c5a19071167211147dc8e99095241ec14082831d6e2cd455385eb060a176c1998ce0a0f723440b18aa7060a2e2c26e85b7015e061a7d1c30b137e42243c98e430f1a12943408137060e0b5c1df862f1d56194430b8e410d360ccc43187b886a312a41a84aef95de2442514cfa3145113a672684e895df41ec8419085156f421c71481790c2e0b7455b908915de38ec565508989c2232a55bc78f0f2635443c6900b19ee2ada843c0f921023f745a18e9115dd42164fb8e3b13d1420e83d83092105148e6778db10a2a148c2e8869aa10726dc840c9bf1566259283fca11142e2acc4f4507d96863bc45774e459c8a232a83dc99320f6109c4db507b877e110418584a1136e23d44df84e10dfe03e43178925110e0a8c6505079898e052236ec0cb0db941de16d8e86a0eb03e474850738c3a39fa36ec5d91f621b7430550719fca11cc76e5015846e18bc2eb82ef20293ec62ec8fb0a0df002c00680d0a0db12bc2198dfe9e9b1d443a9878d0f7a1944305862d1e9941ae11c89169d4b0c84752827aa0d30b6c7494e7181f218bc1788e7120c7354470790629c130bc46f384c71c0927ce07d810f13e61bec2638e0f1c11419e09882e31d0939c63a68e7106393b762718edca0cb03ac07980269ce312943e286fb1ce11f6631782f106423a143a684c70fb13eae4e184af08660d941d183ab00823eaa831c2f120c33c4c2638ed29d9f3b3c820505f85c603e48058d0f1bb9417625286549d7b1b1475e4cb7867a111c2474845892e21125ebc2c1095a3c0c7164521996e33141e38bd681c703fc071437189aa3474247852106e1416e65b8bd7078632fa82cc16502c20a7282bc4830892097414e505586d201d2829c3ab074a15146c7505180c600ec0474e63892e398a827c42b083e269a3c2c44309c61e12327c64f08d2195a73fc4e3092e39fa74dc61d092e08e42bb8e9b1ef139fe2ba8343108b39fc32b484390862114013504d85c60ba44ac4e8d8942138c1a1861d1d19412e323864104b53f9625280e71fc94126824897905d62562824c2df05ca25a263dc3411df5311e0ce8c4690cb31ec4324e5989363962646c5ad19193f261828fc8962f2c4c58b4b15884a2c526a3c6371a8d1fc626f87f0a07b13c481e50258a9e409276fc1b31dbd37562b18dd4964f01c45934c51807e3142823c0a903c505a60ab81688f6b07bc3da50459aa23b4a782c49309be3c12821c4a708c13a662548e98a08319e41728f129ccf1bec72186df1c1e1d443e886a71cce0c824f6c41508260db44f64da3888a368a81fc4dd1e2302ac78843c987620f2281ec447067a12e431d848e9dab0cec19f8ed49df7129c7184c1d89de40ba60dc49d1df52f062f38416977b06ec0b94bb189c2306a3cccbb117821e6460e81a1177940ee17e903989d240de2398146859b0b3426e503590da0802819c6810d3140c62788447067a40a63239028a05f0cfc2238c4b826e309634084dc858312b4160476d8eda1e525e0cbb1178230940cb8c4aa05b06f4807502b8972111c19e863f2053040c2474c8d83de1742619cc8d1866097c652502782ee09046c8502588ba0d7a811c6271c813d6e2c38f5aa04313bc47e901f926e032c495501d9c223b0a726c4bd098e39325f1c00b002a031a1b0c0470a960d825d4c97905ea25a25aac4ef09da2e945d48be316a92d8606585db16c1406e7e982d6a03305940b182d89fa7028c7e950178b7214b261cc05b18711a8e0ac86a2a02b0c846f186a6a027028c7ea501189c22762461c0451185403e2a3804502e540362b4818aa01704c476950078a8e070c01f81729fd706dc7f550058dce1c5a28dc51b0ba1400e2b48dd49fef15b40c74ff5873e023a7f9c6d30d2d3fbe48a8fed85c625e27f5c56900ce063a7f1c59f03b53f862b6818a9fbf01b40c44fcb8b3a16fa7e4c2f106062a027e3c06703193ef603381889f3f019c2b4818c9dff18dc77f4f9989be27627bbc0571c393dae0d98f6580ce3cae2b6818c9df31cc411f4223844602740ed4eef80ae0602762c3810afd3ad62d081da9cd317e472ec5570afd392602d822d1c3938de1108e1d8aba05fa6a2c4ef09e216cc6a24e1b815217b26efc4931f31360670d814a9ac713847b24d458ada17ba6a0c78b0e4533c62b68d88997712e43384cb98066)) (q (ReplayFast.packedGroup 6 0x50a079c0e1026e0c64140800f0c2e0efc4ef80e501e603ac71486811c820ccc19a832f05ae0b540b18863043a060c29181df20ca23cc7ee84a501f2043c37d86df1aa2383c3e889bb0caa39bc2b98577039e29ba0c1c21d0d0203cc0c182550b5a17340ef8a10843b0cec81784791c61060e2d685d103ce152c6a18e3081c3003c30b80e1066a1a741df800f0c2e038419883350d2e136c33e886d13be037412e40e1801e185c1df80e11c521a7410e8617066627443dc818281c3003c30b83bf01c20ccc714869709b619f44ef80e501e603ac3a2825d10c9277e2328d6521263df2432cc450546364a070c00f0c2e2194070486d9952098c64848659c5208760728183a02623cc25280f9021e1bec6a8900b12e503860078617077e38a471a84651aca2744849847d08fe0d747a0800d0286136c34b832f01c21ee43a240e1877e0a6c070821d03051d163a28fdd01f22194848909690cb343c56747b38c92190c67d41cf839e02140ea4745942a27d43a289e6801f054c007418b8312062c038856e8a43129c71a8f0320850a660c680710535003e007829901ca0c244dd862f214623ca14cc521001e0394185886d01f20a6431889628a43003c07980e513be148415190130f660ccc1938ce28f671ecc8428333064e31044328cca8a43003c07289df01e6148455a833519912ad63d98629066a409c6488ca904be30da4efcfdd21462ad466289f48a43003c1df89df15de1a740a086730a412bbe19789df001e0c64140813d17162bba4efc00f01e611141df89df0b9a171c60b8141027a2e4466486730f66188c34884dd067e30d40ff815f1b2233ec0c28649053a04141dd843d20b530d605781e8982f1a4c1978aee96ab0da46d14aefa02632c228ac5151ced219612f8c9a8d8f057c0b181fe8d1b097c61a418381c236b46a5400f83060c240c1813702860c641408445077e192c34686810d361a64314862306660cbc19a82d505ae028c363800f15de305c7dc80c703c228444dd81cd860a0c0c541400f826e050c05181650c96003c06081f103c228446d88017039a02346f089c3072a21920e6c1d513860732508c16504a6061a363c33b205e11e4230400f801e4234022803b1f722842346c13702860efc849868116aa17440fa82d7064e41fa0c1c68d030612ee193817887a71b1c34c43cd879a12ec1e9468d830632bc346901306661a6434e84db0c52050c19389df195603046c8468d85462ad4199868c998b3f7466286791e261f743c687410ca23aec25289e6998b38ec567468d8d3219f412c83270d1a304a65ece0f1e252ad655a82fd05ea2b3a55acaf306062ad2657c18306660c9c8098ce31826188c3468cab1a96274c0a14cab9996304c1358c408d1b332c1308c9a852733dc7c18f5083070a4c0c142d38d8e2fea149c6c7061638a43118259215d060e18c8281077e060c65e82930c52277c1698699181232a426d81430182364482a42d38c960cbc19a868d05a61c7c6f08c178882166443242d3888a0804103813f05a50a4e31183bf13be1a4c6548c0920fe050c6a590ac83070efc18c82812156277c12082930286081c26d816b02da1a6419789d1028604cc6ae818310da2ea4822486d93ea38ec4f3418382be0a5c85481831bc20cec6b6429384820efc18c8281088a04fc43689d10c4632ac19b8cc50d32133464090af0c0217fc12c8c17052632fc661838d088132ae18c8281065e2e2e3468445077e404c577ccad171631dc26e86010bea32ac5778cae90db030409f8241040241f443684651aca38f40e7507da0fa1a62436c24104021114197868d05a7404c4368b8b05a542ae18c828113be42ac0a184db026642c43498cbd9aca32f2858c6971aba42be6048ca9215b098464850ab877e41fe4e980c120fe3024654905584d630da4efca7713be41d453f4b558b5619fc2dd8445016204fc26e847909de38d4827869316a9411609690551fba411284bce91156941560af8135025a42a46f0833b1a3a04140c18085053a415431680c9212d42a6220835d10ca11840d7847d08fe0a72822c4a50ca241143e241cd83aa07342b48d00a0ff1a4c849907ea14f0e4c71e50838aee195484187cea1373e4c5148165004d32f61df8441213632f2508c1cd1422075280dc47f08fa0a7482c901aa14b0da404283a8a14703e414c4ba997520bf41818958a143018c045509f994e09ac61a509d83da423284dc429132142662a780471b1d425e25280f90ca23e0c0a6429185260a44247509588f21372849c5490a961192575c41d15d5343e07e8af31ea2343c5185091894a27ca847c54d02ed27ce18189f2a11b028c063508b8f26390c755508783be0b5a842c5511b21404e80982fd060a2a42809d01315e5420e3818eaa93a335944e8507f9aca0d74232507d8cfe21b283dc97320eb18bc83a4fe59fca26ba59ed0711679406e0c18026a0270be45544fa389c23e027a7c26b1885073e0e781d499c312742708ce09e2b0be480541cf839e02326bdcd7b12f13b6e340814320361a626f8c2fd1e2935ee80582f912ad346e3e9895699c318745424b43893a13dc3c9878d1c863ca2140c28113092ce61d48f4f074d2bbe1ff843c959719ec2788137028635ec26e4ab78a963ffa555c36520a52a9e3188650950b109c1a18d1b09e9) (ReplayFast.packedGroup 6 0x12fc3b5878d15960f442fe864e8e8b003c4c186dd077e264467189231b4e1d144d74da7895a03bc5eb89d519222afc4b94ce3801e260c36e83bf19c6369a6d6c6311d19369e4c889af20e626da671c991094212b40778e2d17ae185c4ea8d051a1e258c31882e901fa19443e2873d1cbe338a687c103055204aa655c57105ad31066be909a97172e2c36e800f137618bc6878cab135e398c6208950995726ec83b89730d0204dc25b862f01de38b430b8da712c603f46554da78c5e34dc4918951188208cc328846b0fb134de08180890552347a687c9bb0c5e0efc4c88e8d135e12b40778bd713aa41dc671c973192304dc0a14b8b801e260a55fc4ad1c5a185c1acc13105c60b6c1ac846b1bcd0d66171813105b633fc6f383590ea11dbe24b8ed88dbb003c5c580d7157e1dbc4778c9111ea107c362867b0d32238c2dd86dc9937032c4714c7b8db21bba36ec2370db91dbe06b83bf0fca1f9c47a8c7b11ce1a0464886c51a4e1dbc720869911c623942e3854905da08dc3188e7506421ae43a88f8b0f1a188c64d4c9181ae324447c4c9b9cc623c2648c0d711ea40544714c7b98f623e43628c9111e241cc54b88ea99230b8c09884a71e3a106421982db19fe23ac6f38751094215d42388d3e98f70b8c7449040957f003c5c580d711d12a5e25784330a05277e2bb864e8d5734dc32846578d0e28a416b86158b6e0ef22d5c3ad09b90d663c68f2681af13b41df80d7026e16ac30a868706b212bc693902f0d8a1dbc80c8e410d32140c30b85bb0a92171c20c84331cea3af416e80f9094a1aac4ef82370cad277e7a683208d57254c7d989a886b3035c30a86c51c821a1c09b901909da40bc69385ab077e1aac3b786c50d3215242e38e751d7a0b7435c85bb0c2e129427683bf0c960ae432b8b8f046e137464083211a1e07ec7a683590832416a355c0d70c2a1aac2d5476f8d8a390434386990a9213b42e88f2d0b4e120c35c46ab9a4e1aaa3b4ca5702851d9e28885e88d5732444b246579922250a30ac3bf01ae16ac32b8767137e03e430a895705da08dc35583210c2e1d4464d8d648d5703e4176823706421d343a88d790f1a390c5c8864f1bba1aac4d647678d0204dc07c862f05e2038483189df0c2e1f1437d8e410d3641746ee8a310a0215cc03b80e5074e0d840a14701867a369a32bc76f01ae1a042d5813701f212941df86570c5e0bc43ec80e120c6399c4ef86170f8a1da4518869b1cb6417407285bb131e180c0a1844f01620f3232bc6150ede035c09b80f9094a0efc67180e514621c0436f87670fa2265c2ba84291cb6195c237861718f60e0a3b7c5ab1ce226fa30ad071136916ae06b85ab095e18543628e410a06185c20c8433130a03e46d6894712fe33dc3b78b908c2b18542d58fb9088a035c09b84ed077e192c340902f1d32406426e898913be0b7416b82d5015e16dc1de8fc904aa094c5088fab0579274617f8a968e0716ec1e645ab81ae04dc3818687203213b41df864b1a4e40bc36282b91c821a645c78ca90a9213742d58e751d7a1ae416e8d0f20e2274455f4d0f8d8a3c741ff843a8e072614381897b20e62602381c3bf01ae04dc67180e5130a03e44c4897b0c5e396c38187ce99c7050c25389d50a413326182894681af129406b8e3d12ea33242578d0f0d8a19ec28186970d32106430b85bb1cee3d3467183209cef08dc4a24d0f92f240544a24cc999921b1433d86970d32152433d86c5077e343c78e862308761fd43fb8f8b19221ae432389589cdf18bc7044e3f8c2e0a4a71ed06901ad1aae2b9807720d9035e4b580d70d5536b633d86c512b625fc32383b11b59035e06b8615a0e2260206bce3d12fe1b1433d84a701ae3c7422284ed0ff21fec71d895b0c8e3af435c84031f160a4431186149c7b1b1478e84190cf603e41d88e3b12b6191c6d6cf350196251a355c0f90d55350e37686e29a7f1e343b286571e920e0a070c4a50c5e0bc40704d0fa0e225c2671c2ed128933267388978998b191c35c46ab92d63bc44c441078c8e13b475b83650866041c08285031a3a0eec26e86ab081d32c669f87d6995f15042c8478587621e1261bc2f1186d1c0e3818a3099570c5471f821c99230ba46484c9b81ca390c5184c9181f22f0418e89d18c6203e44e8826f04c63e7451849d18c6203e467b89d121452a0e17682e915053106178862f0f8a1f446a88e0f0eae1a9c7898321043641e261bc2ed1551305e31485cd0d35277e31780f9094a2ff43e286fb0ca2043c30b80e513be1a6a5fecd511c1e418254acb0d060a2a525e0c631094a1d343a8873d0f1a390c13d8cf704d2043a5c8c41f01963ec25c5c00f02a92cf620f80cb029a3ccc7d84aef89b6050a573cbfd1862322c1328c04956b15bc0c74a6f8a2e147c2c84a158a3e0cf4292833f1781003e0a7800e93eb125c7a249e7813e21924e8c2611cf121b60fb8c5090cb018c068400f82a6003a40fc04d1ead0d665d983588e8b138c1a185790c3a2112291c62f0cf20bf4763447980923642007c00f11e5087640f830304f5038632887c51aa2383c7928ed2801f03840078309167a18bc7f241cf84f6093416c40e181c20c2c714861712e60a4c4b140e1801e0382079c39f0b31038659e862f01f241c47488ae6801f054c007861701c203cc6884183808e)))) (q (q (q (ReplayFast.packedGroup 6 0x1934140881501f23bc4317849d09d625d44cf8307168626c470389931dae2494151895309d20c143ee8b871eda390c23a83770221205632683d3137d1efe1da842f20b519360a783d3102a1efc47c849d110e23ac7c0842d0f261e543de878d0aea1a04317814f0c9a185c34d85bb0c0a175c4714887829e0f4c40a888711f218bc24e88e3060a175c35387e11c5e094420c84251676416c1da88ee8f7f23e4317849d11ce424433c82fd0f7e148c78980c90aea1f844758e2f1a32094421288ee910f23e431788f119e61e3c70788e3060a3eb240ac3d3102a221c07c8ff11a9e425c2548e0712d22acc508894292d303e44b489a314321e4c50b4887902a0f4c5a19092902b0f4c52b8d1b01f2127427988150c5e28446a78a61146a11044c584e10856221c66a8333194128d624e8a351295298607c8e071291061e74c8fb9030d2846317849d09d23ebc79987e0902b0c1c09b849d102e1a0416b82d51a9e095412989971d323ee440a89a3142e1e4c7218eab01ca32440518fd3211a1a640f08333142120566a789971f72205c40a80f9093a375c70389eb069624a431680e5054635f475580271c863c343c98a609a37359468d4dd7893a27ac71980e50c2e3aac6eb89de9acb03e424e862f1de2353c4b68e07210628d650b8bb10f26185c7218a351ac9381e4f58e3301ca3e9268dc0f9093a25e46a789971c0e420c270842b1a35381e4f580e51d56391437d82f91aa23f9a6a7c49d0aea3e0421687931cf2381a52bd07307a6127452b8b43136a18bc32887c51c1e13a44a74a57826e0c1c34082d70c96053c6a7849d0c2e1a6c5a18a5710c6266c3dc908b142d295e30b86810d3604dc18382d70b9e16b47e981e714ae3242839c3d301f22d0c839509792ba2acc4cb509392c22acc4da5091a0fe1384476508392de3bc44d1507f91f227644734ec98b9e3b2451b4f8589b204fc1f54f058b9e28dc07281411f0a3c1283ecc1f068941ce4da8ef112e13f9e4ab8f431289358e3ad87a287a70c240a783d311ce0c2c71d88e487a741cc1e9830b1ac625bc4ac8e290c623f9a6b1c49d1c5205e430b82dd0526402c4af842b1ac541ce4ba830b1c5238fc4b243d3a0e60c2c33d8e2907a6185c2e78293125941ce33d83d30b9e24ba838c3b5085e3dea835c3b50bc63952831c3b50b9e031434c869d07d210bc830c4db09ae3e740a144f58d721aec2e982dd15da052425f84c509ea3d4c1fb4e558a5a0eb472a505d897e13d282dc34b13d605041f34aed8e1635443b9878f15d92af655e8e3b15a537864e98c9087970f2c6f05055893a420a728c48502023942822c36b091d3d5655e8f5515fd409e30b8aa69d8f19e4763445f8aee117a7f3c61717612d0e26f80e70c3a2d0a7f2c54b1b1d3f761408b029f6304dc80c4fab9bde32bc68086949ed3191c7b44f9d87d63e0e0259024942f422400749f7942e41dc4fb4f81885a09427bfc6511d131f1474487ce9c8b400475584bf1c893c0e3a587229da315d47684e3588c23c0c71a4f7d9efe1d527b6c62f1d8e195425e8f809d8f18bc7634f57809205ba65ec7c5097a32f27a4c49d1e913d3670a8cf2809f12dc078804e9e931d343aa8e899c1e38bc74442a182ca05841504f4584660c82799c4bf1efd3c9e3118f5e9e3f066c7bb4d35847215dc69a4efda0ca35926f4c79b0eae21126eec49d05d23eec6f482631bb918362bb82390c193b660b2816305a13aee024908494f329e4752c2ed1c3d3a7e11b89e09d23278406589fe8edf18bc3b74ae581f23c7a539c42306c6032c74844e98c5e0c1427445798aea15e45394ad995b210b42108ae495b32b642128adc960f29c44ef8b069d3b39d42474e9185f217647134e8d95a63bc45824e899f9a3c4a742cf6d07cd39e60728fda9cef3a748358924954b0bb4552435380da0342027c3531a0a2754562804e8e1b1c340a34dcb8836372a733c8e3046e23d26d3c49d05e218bc07c90631c9a1e3c6d38d089cc70d2c1604e5f8902137272dc6d91c3934d669a864e9c7b1c1c11b831e9c5b04dc26e4ddd8c6203f413d87431c5e37ac6ee4de9954e1f143e78d511c5e377667a8da7897e13da69fc74b0e31338e24e8de8988318741ac4b8b8c3a193a5c4c9df04723a7c3e84b5588d63c9a565c57509421e3469f846f1cb521161718cfe8dbb107477e400f8dba054400747cd894215d4291474f846e253a3a2c65709b9060e1608bd701de060a360c1f12119181e25680ef17ae275464843d19a0a04aa15bc647061a1b02007c3d112c603f4007898305d218c415b89af1cc63f9c3e287d10e7a1d5c13d826106390f465c586470dba0adc4d784e3092e1d1400789830c3a0f44491874f12e60c344db86c1047215dc7bc85d3108a1f3474d87bd0782181a3a7c2b7135e1874007835913050f46323880b1a6e0aa407480ed027a25441ac82ed12e60c345c48c40856f1b743a2800f13062e2c32582c101de0f44491871f0e9e258c15b863105d203f457389b7049a08e4752474f896e38b431186171d323ee4222867b1016202427881030c8e368c5aa83671a3a0d6429684dd12e616dc18682d687a3003c4c186dd0e8a12dc716861705820d040778445171619ec2788d3712c60ba407e8e3b12e604dc64884dd136e02c41d78951046e0c84742874f0ea2) (ReplayFast.packedGroup 6 0x111426e9019205e0c343238f6905ae28a432b8f271f16305c3eb40e98266127407483cd0a2a286430784e109ee1e6c3ab884512f1183e57183590c2e18747368b288b973854128451581d2044424e864b09e618bc17885c50ca2185c28a84e109ee1e3c7078f130cea3fca28ac13301d20f3428a862f093a0bc42e286510c2e39b42e5451585e23d243178da7093a14547b6832109c213dc3c78e0f0d4e17e44fb451599fe27c21e6c0e90266044424e864b09e604dc3408a190da6390434c85bb0a92183c1e689a30c561384308851509ee0b643c881f50b0615e44da43cd893a0b040778341192202c44d184e109ee1e443b583cd085626fa307c49d0c9613cc3698e410c2e194a2e2c49d1d110f66058870281d304cc088849d143203a41ec85c509c213dc3c787931c1e1e34559861d0c1d0f6624e8e6d0c2e0f6427084f70f261e34307c9f90ca10f6624e8ad3160a18bc7708df081d3286409981110c9613cc09b868120323f743698e410d3216ec2a483d9096e28d431584490c1e184428a82d505b2077c0fa83151922040c08d80ed01d23ffc75b8701087a0e9251ac49d058203bc1a08c91016225f4270842b09ee1db41e643d98c9613cc3698e410c2e3f74303897d07b218bc5d849f98c5e26224c7c98119c225ea1ecc3d915f921ae17682e31519172e4d1899b09be27644b7437189c213dc3c78d5106e117165698b051f322bfa22fc2ed02950be617c8aae87b33384584437192b63d444b5435581f21c32099c45f10fa191c2788133022212742798155020619ec4358355028203bc076811d027a047c82c90311bd233cc128841906e20ed426e83e91d0a11242e58f8b20e10dc64a780d505b62f9406589a486ab127451a825119e621ac22f84f302220554081887d0c8e04cc1ec814309aa0d5455f89b11f022bec4c743558832050c26c83e90b9e17141f381030c8e13cc49c833b09b2135433d84f1095a398c1aa89f9091e0dc435c836f0bd10f6651a8cf310fa19ec279811102aa13c409f80c507b224e251ac1331bd221ae22f84f302220554081887d14f233cc435814101de047409e811f206229c44b8486b88be21f4279811102aa29e4679849d04a2191c51a8a8f0832050c26c83e907ce25c419d85cf0b9619ec7368e630c461a4c56c86b910d63e2a547c45f10fa13cc088815514f233cc51a867b09e204fc1ec897094f321f433d845f09e604440aa8103026612743c8879b0b061d5c64d80e5028203bc08e813d023e40c45388a790b9e1a6c30b8ff9151d29c632390590cf60c347b482d505ae095414f85b314e1326e22f813310fa1e6c3ab8a3518832514752897494f329e44a24a35946a32424fcce6d13f21a4c1f44b878b9e081257dc4b71d6d2a3e5748ea5151d2a9e2238d7e94af03e4833487d8266044432584f310fa295c3698aa7136a31044bc4a5790fa04cc088864b09e618bc1788f490da62a9c67f8a56954f04dc3408e410d322f0c2e285cf0c56112430882d903ce32c405484ef203e2d8a52bce6512e121f650c8133093a398c52b899710fa3e044df487d9cc639b430b8a57132e0b041a0879310fa26fa530c3d9192121f6216887c94af39b430b88ab893a194e31782f11efd15e66488e4101ca114630b8ff886970bc418e4133822212740998cf304a2286412e8e63130109761a5897a82672e1c553825d14321e4c22f8111093a0d2c0998afb093a044422f8793143209745538b87069604cc3c88583130211447fc834101ca050c52b8f84826712b416080ef06aa194c81881430aea15e409a8133115629825c3c111018a24c2583c4770896298653080268a530fac1f683b5087d145e28b85290c5529860408d0e869710b44c2425d94321e4c3c687910b06117c088834b04ba25ec5308afb8c3a2602530c49d14c22c1c7fc80e5093a298424e814309b22c1c228834114ae0faa530cd3701ca3fe44c0425d954e19ec22f864709e229840888a1902061e4c3c6864b028204fc4bd84b71a6e2bec30b869b07c60f841ed8481089611241d183a504ba400c091829c95f712744c28ad59ef22472553c1110f1e29845534ab3961237c456a4aa79c1e25ac6f8898894c3117c50c8103026e1a0480c8a6109e2191c1868f69205e3e4c16b82550b6628d4648811d053e29c62b68ee919fa14b41da869b0a9e0faa51ac6811ed20c3451a4a618d02044432584f30da61a6452bc5cf1261038e12980e286970b041a5897a946b04dc0628caa9433044472b4a1792d23242329c7650f1a12b432947bf8106347a274c3b50825117e2748ddd08bd11d62e7869a88bf285c088849d08be33cc1288f81084a25ec4c087bf12fd117e279811102aa285c274849d0f261e3422f80ef1462260222fc63114be12743c9878d08ea117c3c78d511ea22864518c61d154d28663188ad514e22bec55386811922022432a86170ae61a6c1f183e1074d285e08889849423137c6dd496987da0fa422e8f4691d703e451844e982221274279815509d224b447580e501de37ec4b048eb818a3b24648861706b22562443c5cf1e0a1fc426b8f0888a3137c2284815876a397c20b464d8d020f6c3498247170113a6088895a88eb409c73643d9888a0f641604461993623ba1e9c4ef1d1d0dde1aa84608223053c32688f50c9a0f4c84084f30632)) (q (ReplayFast.packedGroup 6 0x1f237bc09d1b8a033c37b872a8e471c8c3968cab82fe00140ed4ca7819603f40a54c9b895e140a10ec637043930be13e82569807392c4b94bf79936300c5fb8261185d300e135825f1805326e61f8c1104ca325a647cbcb06fe334263ec367075131260108013018d310600f8011018d30d62a78f40983712d42588440982f254c11c8946980f180c1c08992980b40140b44bef8e3e36442a383a884b3184412c414d826203f417a814c97cb014c5e1c02900f92f06297855b070217f42bf4bb78a621a8c1a28b6f8eb61c725b6c1c50f83048c045468d991e1a34653477f8efe1f025b3cb651c2241025b2c49d04a10fde6bc8e0f07ed104e258850286db103c209836d01a12d5625c866c965300fc0ba4b098346314a582c05b042605fa57fc67b0d8a1a5a57ecaef0d311a862178d0a87f30b9c70f43f787f20fdc23786a0898b052c0a4847108e6131426383fb1cc21aa257dc6870d712bb61bf834495c70b242f64ad983e6423a1d7c3af1a8d2b566028c0704da2fba569c5ad1b69147607d8bc106390a6614b851d0c860a6205fc137017e031463e4acb82620b8c0a44a1185e2284255fc1030c7e2afa560c30f1d2d2afe1569058957b04c433c8ec104a128467078d51142111ae0a5814908d64172559c70b15da1dcc23383f8954b006400f80d085770aec15c4a8789b23c4209cc4931ff1038e09c80e2946b190c7af45b78b6e30d24d6c4ef1e0d221e2528f2890d73514624464d8b0a19a2306c4ab0d9e189c71041458262383c6a886792075030e061814509e2298481781370d0240640a7860d0c763a2c74b86c30c9a256c16e8e4117861ae44c2898101fa251c30f8f8b092610444bf460d818603a430689ad127d1836061814509e2298407489b3137a26ac2128887127d051607480c3029e18345388681026e051443589ad1272137c679878f1282383c6a884ef05e21a9c2e98815146a032483c846c935b0ed434080c50b9e27e41f483eb0d3603b4217902490d726244c28981128e33cc182886a828b03a4061814f0c1a29c45528ab3028a26b44d28a87129a33cc435c5d710d5051606180e9029e18345388aa5156610940a28cf3110e1e3c4a08a8d85e217543534145936a2a340a2894e956726fc4d489b112a62abe1788cf30bb621aa443c13713f203944434aa594e226244c2898112fe1754679878f19921a9a306c681026e13cc30689ab09de0f4c53084490da639045e1862a8c1b27044c382f10c1a1e3c35385db12a9183667989b301de398c3068bb713292a86278906a8c9b13c481781370d0240640a7863b0d86390434c861f0b9e33f46f78cbb0566047473b864d19212986340813701de2982547c0c50b9e0fa2546c2f115492a1e17882ed154129e6054835294e303bc2314a3587a6120440a8f01019210646c084f89453032c4aa45799e4215e250bc46b08d23f3a508c1490296131c23649f9826e28da4fbc2e905da2a1a4e8cfc913a22b024f8c0cb09e91fc607387f0931f09547ad40c389e6030c18c815490d71e3c353cd511c1e1a9435384c7206d1396178874d0eaa13947078e2f108b3f34236476d855619ba061c4f302aa030c3b6886b1089232e31e867090d71c0c3b6c0e911ed15e63c784f8818713cc0aa80c30eda15e4422c81d0fbf1a043678fd88af3030c3b684f302aa050424f813701d21f7c3c885830d0215e4197833505aa037407a80491ffa20722bcc57913651db63b6814101ca127c07c810f1c861e4c12884190b9e285a3b6c4f302aa194c381c6cf20450f6e2c2867082ef039c72340c3826e03a42798155028628dc06187030eda21140bb86810d9e1a64435826b17362e5c1ed486b96de2db41ed417782de2ae40bb82b10b161b3c33548458d021b3c5b38b6507b61a623b6c49f01f21f7c3c98e430eda043a3efccf313651db607389b28e07118c09b8a370ca703a449f460f867e0cec1f5460d884226cc4f5899484b7112c224825a8a2b3d3c66a41458bae032c21285150fbe1f843b98deb0289145635286a7098e11cc2378e2688bf032c22f43f59ea60fd2228c481082d104621280cb0bb22bb40a543cd860a175c72686a50fc20f2e7178deb119612fc7694303893e03e4181863714ca393425f8d08875f3dd43f043718926114212ec30517f104ce00d8021067a034420840e9893a04cc12e8a1901d20dc427084f70f361d5c4228c4086e321ac1e540e9826603a412e8a19075e19ec24e8f69079a174c28a84e109ee1e443cd87950b061d5c3de860d05da3a947a289b1124a33841b8860f132518364a9894f085618346708c1b12322524307c0e51a6d145628a8cf3133514563cd875712963a944cf43cb893a0f2c3a8875509ca1e347178b5519e6185c736899a879721144b743af9bba12744af84e109ee1e6c3ab89431d4a25921b8c49d142109760998111093a13cc50c83710a2a12742798e6d01de185c4be84e109ee1e4c3c6825d1a6e2b547ee425d895a13cc4bd8fdd04ba2b2a1b8c111026603a450c83af093a0dc455e43af893a13cc1d783cb0a2b3f744be84e1085613dc3c9878d131e260430e8c1b1ef2039469b891c879712747aa84e109ee1e4c3c689811462256a1d7c1370cf613c424e84f3088a181c07784dd1fba0ebc4be84e1085613dc3b683cb19210f3627881370cf6) (ReplayFast.packedGroup 6 0x125c5184e11a10a19a2644c6791911330e7178af899133c4c7088af8990b31747f08cdc970308dc7254845893e0c743a687510eaa383c7218e2f108a043a4b0cfbf1d850fe60a988fd12c2054449e893107f213cc3258931190a1b147268d13170224cc2ba82b9198532164708e7112810fe649f892d11c21b3417483f8970319ec7d54961970225040a8830b1262349c47e892f20d223821f9c363084617541f98f1a87f341a449790231c8225841fc4b81970205444704b819cee2e0473888fc970339dc4958b81046e24f25c0c31912560bbc49f86cd1e1624f434f84ed0bae091c6448c85170217ac18984311e5939de0a9893099f303ec67c429b8c86095414d4d4b9a96050a730cd971c15172e07d849f04a2172c72fc78f0f261cf4721827b04c23fa2729c2eb1e423a52728c1451d99393649a800f127d392e74086a48ecf169c3b38f4a95732b1455c4e47926a109c4994e45873e1102719c09f06d929ee0db8f9e8eef29ec39f441f967a107c238877695db00b45764ca785fe329a53dc58302711afe31d86bf14f61aea713c2851fc100f601e80f49c430d9c7108c91024642641d44e21824219cc1d44dfb80ee417a6f8c24f1cf9342e6858312814f029c1b680d49bd30f7c8534d2b89ba19ec6954dd78a8a3d026a0c55b1a8137362ab857f0f421c6c11086a29a8315fc6a08d528df317cc2ae83f1019e177c3a586f882331e242ef406580ca0464045408d872a0d6c0464dbb836a394a6dbc4ed09e21b4a5dec03f177936d60208f8882e306e40b84daf8786262a050c5d10cfe02820bbc49901f605dc6794da78d863d9a6cbc2f10d4d0d6e5eb835a9b0712d431f82ab1f1d360629f83471aff3e340b44d7d85e21a9c74a4d6580da034a6a2c63b1d5a19ec7b186c30c3e19c434c85a71eb5346e07784ad02550fde2ed83f71bbd0ca631b832899fb173c8194cab8c763cda086cea1021905261828148992b159c2ca4c8b826e360c81946419e9a0b6c3204c2781ce40023ecc0f90fb116c62d883bc852f05940b0829695db14c45764ad58aba16841108caa8f531c6c6b88d530a121ea2243c48708f6122c240856703920e442ca4ac7838e1652544c5d71a8a3a92540c0e9001d28fe66e8c710442317240ac4ef102928b63178a2c89831c2c3b9870909d60d8c06584c107f5184e12d8cef0c261372516c61d13e9288635684dc9147213400788a2943308dc4aa49b59cee24c24d9c905001e25f24d8d04d136228b41708a1e93630b7c1738a20935f0dfc65c499b89e240a2034c10100d126065448a2305ea2a024b8c103061d03fe07f8e5092c3185c37e45938b2a164c31f8dcc8f732b543dc909e929f09b4613490d84c61a32133cc3104ce322a478c1bd1ae5021e041808710fb009c6cf9086824f12e41598f8e822f049c08b848e900b0484402480780563bbc6d78cec900b00f40e290a08e9f14e462944f98e9e036c4d9866b1302243450c887c879710ac27c40db8cd6260440383cb12c220144d7866b1302036c36589b5060624321e5c90d0cd6260406d83070796039409b86cf1db50f2e1e587931c8603e440289af093e043a1e5cd1b100a42244d740db8e9e036c4b8866b13020c2c4d8894f0cd626044da887d05f623c41e589dc900f053c47840db8e9e25c4486896105ea04c44788805135e3b4c24f8d510f1e036c4cd84e1158e26c2402c66b02a626023a7c66b029e2602335c9b10cd61e6c3ab894f1d4a2432335c66b07f226bc4d884f90856346a335c3f9135e138468d46459efa0c7a320c2e506390fe61fc890d02a232521fcc9710cd626d469389610d8a26c427690330b7619046fb894f0ba608dc486831901b605444cd88f101ae26cc1fc8f0b0ea6106451f4641900e201424186410c8a33ec67e8f2c8cd726c43a789b1121a0bc4190866b0e993516353874c9a37036c4cd4d0980e6063261ec4491f1526961598db687ef0fdc3c744e58e9a13943838e0f127311a4792466b8d4e175c4a740db81b624e22b2c6970cd619b42b28eca90fb054c4d743cb8fc20f2c48640db9a3626d44d880db136621f44d7815302a23424478487d9a3626c406d89b310fa243206dc0c50b9e346c4da8807100a036c36786cd130226bc61e8d45083210941f483b513493516402880701b61b344d78d1b136a35144b880c3121935164868abd957a05143c745cb893e172c18e40db818a173c34e869915fa189426984cd09ae418476583eb07d212d41c9834f070e18f4338848f023a036c07a4d1b8cf6346c4d986c31fb224e268dc9390cf6173c34c86c5135e03a44864d0b8cf637dc35e8647061d34264c08e711219325683488f0987b0bbc4a74c2d8a8219aa614c2fb1d8d1b5636a87a88d7f18ec35f4c0f8ad23622600c44708921344269901697ff15141af42238b3e088a293c3c106f60d12038c47f051601c20c7c3a11b2d01c6293818f00e2123a5fac3f112992fc62ae819518712fb600a800d011d09a60f9900684cb09a41328bff04da097c600426997da2fc461e826918512fc6130826f18592fb65f68bf104c62fd25ffc26517fe099c607426584e209ac1328c9499930054006808a996317d47e54c3b8be63f2a606cc3b006a00e46064c3b97e200dc61d4667851a3faa2ccc1290742024a1cdc66707361662602c02d180a))) (q (q (ReplayFast.packedGroup 6 0x13f45cb82cd091e22f6686830e9177042c0a8844106e622ec015807f0dc61c4c0b486a5199922ee5e28bc7175e0f1c38448b989de102c45bc2cd1c3522d61958249037a071c61845af89de0db42b184dd0b5e366a44dc5a10442226a459c63f0c760c5244dcf771ade076a37cd0a717fe10c468d8154859b0b3c166422d80b608b404c86f88cb71b4c32d869a8c87190c6d4488592a208dc4db487f86f21c2243dc2f1151121de7c58f629067006c01080d1106521d660e809490e71fec40782370fdd217e04f84071ac9139617884e480e3123403846f7844e1bda42dc9b11301215e10d8bf490a300b45db484f85c62af2384c0390e1121162528fe8908302a4432482180723602293c5370a4d1e6627088208cd3112c3cc43498a7e0d222ccc63b0cd1072e0e5859882670cfc0994833942a0252413c4d1150d205e01f8e76900707dc816461583fa230a057c0af0c290a5e76a8094830f0a5c0c348018bc22a82083c4af020d1fb62238b06843b03f410e4799890a415a099c1330129126e24d8f80869300e41a44771836e3f1a344c68914691d960e090848e1314fc50581688da3011c1b083e313ca3e22352c53919d919ae106809d1fc5179620e89a8887f2cec47943f38a7232621a7c3e9087e0d3c1f5411199da141458240d98f32245a04ac66b086e0fcc3358681012a3a8446840958a4a147c2f283f3012a19ac06c88030222175474a88d882231a943258db7205d025606c809502221b44292851f0cd60c242f287650e12054c46c476582a62342384c66b0e12200a368c09501b21b44088880a87e70364074809481b71dc43ee83f2812b036c40188570a4a0254424851f086e217c2f287098baa1a9206dc0951092200c06d885701b2192c384843710be1b4c2ea902f06662e32384c525012a212428f84370bc9036e04a8e951091036606c80951d2a1fda06cc0db012a225c06c843711b1036634f80db10a6025444b88030a4a008428f801b205e21ec06c85ef16c11a965d6902e87ef126c6e58d7910a1036e40987ef06762fcc06d87eb0cd6200c06587090ff61b2c40b86a507ed1c263f5880306762fcc06d8709155e205a384c4370cd702543fb41498196052221bc13709e21a1c5534095812a10da1c1c67905ee3ed204ac66b07061fac04a80e9105e0a4e07c8ef111b238a4185861705262212335c15301290e0e0a78095812a10dc1c187fb0fd60cec19e800f101612bc400843502a20e946fd87e6812b10dc401849d012a1a94128878f0fd635447a887f2812b10dc1c187fb1006025425b90310d4a2d9c40b40958fce10dc24e87fb10061a94128878f1aa2025433546a5884a203a335c857086e12743fd8803084a09443cd875710820b8470f444f896e266a157c2df055d10de3528812884741a442d43e585ca21121c1c7fb0d4a200c1c183e5084610dc46a88bb09363a6441b8f810f1e354404a885a886f0f9474c87fb07060f9421b844e8947214c00788be886f200c3528423093a109412888030d4a108c3c787931aa21e3421b8827094611cc72c44a39bf2206a21bc0951a9e213a211c8b911b6234425084211d3220cc128878f1aa2025442b43e587060f943fd8423086e22e446888c919c2230221bc38307ca226c21b87fb08461a94537880309461764439833b0aea339443a834310ed128e352889b086e29bc2518575157633a2251c89b116e22d44598ddf0f1e35e440188731722213a1f2c38306760cfc21f83e50b9e1fb2227c3831015108e352880311aa236c46684251bbe1e3c6a8885b1596032c43f4383901e1a9440987eb0ff60e0c21184a10aea148c40b4423917a41043f08deb1e86054441343838ff605441c1882720d2213a1c1c7fb02a21a9440184ed067e111c33d84dd025a1f9c1b1833b09461fac17180950e121e343b28813101e40042ba842301ca0e0c3279043089e19aa467c13114e52136074884c9043124c54246a590421a943f388030fd6202c24f880f084a09443c78d511e2a1fba428c78f15d520ee346894f04cd1a960a786a50ff520ae19d8bf310a1208635281530ff51a964b087e702a21a9446886a512c220bc410813105c620ac44280fd05b6379a415c4b910061494223833d0a3e266c81582ad11b217942ea8b8c90431a94429896102a2206a352c803067620845f9885119e61e3c70788570d4a217c74b82dd10551a9617286a490432084467883b207a03dc6fc8d510f1e33cc19d82c109f1233e1718803157a276421284df17f120ee17188cf10570b6c70b482192c2206c17188030676304c5f98abd105620ec249863b0d8619ec4f888209d330cec1604c13900610944194bf986762fcc46449619d5a0b9433c906910060cec5f9885112c2214c679878f1c1e2fe4420496185ca004c01280210036304c4b0884298271b3419d8bf310a2042c00980251d3203d40738c13050e3022756d0691d5a217a352c6790baa1a92467c33b17e6233a157c131055d3ab6292851f0bd23d8a750c4ed026e2a9a74cc63f196d3a56276902e996f13b42588cb69653070c5944e8f89a613342474d578b3a14e42de8d5719313a261718af68b27150c2c94e818c7e191c36946f98b3a1be273ec1eb048d19a625886c90cd139e60f58bbc9cef06fc8424e4d8b3e3062725c1f911e10dc607283709463) (ReplayFast.packedGroup 6 0x5c09e8141065609240de81c7048e13bc1878313117a386c39086b5040a416426e85411879005e1958249038e072406a801708ee121424084d109a604ac0aa82cb061e076418942cb802e13541958247028607b483781dd01a2006423b8249038e0724242812b02aa07ec16585870b1630047418f0a859711242228d110a8618aa00bc32b049206f40e3824720de16440aa82cb002e0c4c18a86d313f234dc5eb8ad10f710b2e1958249039205547b98f5901a20b2c4b84017865616440aa8249038e072400b8d1f12e201ac06882cb813e324200bc32b048e0b2c09b8687002e0b640f68c90802f0b2c343832b048e27e409b859101aa13bc81f832b048e27e42208155061a09240e381c91eba035420783bb192203440fd80171b623442165c5af20de0cac12481c70b2205540e489711a362ffc1878d0f0922035406481dd0be6136409f80a7059614a422045f3848e28dc0a1844103f60db426b869b0c2e17cc4ce890901d226822f9c5f309c213dc27c878f0f3235444b68907159625ea2f9c9b91502294452d8e7f14c516be195824701aa13bc2b18e1b0d6a2ed4062813f207d16461958249038e091c6e1906f01aa0774068806b0b2211f427e84b1095e16bc1878313053a34cc571840b0ac617cc5da45af8b2213fc27e906f03ba0cac12380d5026e32442d781fb09ae1a622c8d06f03ba0344035806f003600641958249037a091c06a84ef091e159c45e8137192207b421b8315052234a42a18264886f13bc24786af0eea100428141dd802a007c010809f1ad907660c08e830d1d060620785011989041e32384ef13363adc2b3806f195e034404f80a9040901fe0ee818101aa076403f8e330b2101fe0ee832b00fe0afc189818101aa13bc2b186b509ba0cac12481c700fe0afc18783130c8e03540c081d90e42416409981dd0df206f40e48247181604fc053813d001601bc10286b1086e32bc68f810702a91c8623f848b0206103c0aa868f8d62140a0ecc1dd00fe0afc0c0832b048e03542778e83080a164404f80c5027e034403581d883bb0cac03f82bf061e09240e38dc30cd101fe37c832b049207240c98dc300fe07745b88b7511722d1a0eec07f0ba607742c8462189ba1a0433d83128b231be41958249037a091c102818101aa13bc16584dd0d1e1a0468542cb8656091c06a84ef09b6302c053813700d60c3c1898647198a0e3428085cf0881077603f85d303020cac12380d509de027c068836d00de01ac062813f09ba1a040ecc30f0626191c3ba838d09fa110203fc1d900fe0cac187827506261be445a8249037a07240c982471b860354102854105963a0c20685630d6207745a384370b22113c0aa84af0e4110de20981550972266a0eecc71005609d40ee85070a123264403871717a2359c6d541dd8056191c13a84370a0a14fc29e86210e4e077438e872b1dde359c0598bd08c433a0c099856309de025c04d80d1169a2f645ee801900d634b42cd8d010c423e2a21bcc990e2235c40ee809b17bd0b2e6378bc918b62f6c04d87270e3a3bbc2828509193236cc0ee407f865609240e4807f168e2f2474181810df20cac12481bd048e035427781370596081404f85ae859704dc2b185a71e32179a03fc1810df20cac12481bd038e091c06a84ef03b208142a08137118201fc2e482cb0bce10dc3438fb1100101fe19582470df2076412481bd040a03542778193038e22d40c0802b1176055445f810b0392370c461837306ca23246378c5b17b6026c02b87270dc601fa464ce830b4e0e946c68e410ce63242461c32b0492091c0e381bd040a04dc4608155117e2ed422081331186169c2f386811f623512461c13709de0b2a460c4ef0ac60b2a45fc11f192122ee09b82cb0ac6169c39085e708ee3c62165cb9309ba0b2c61947219d06169c6c685028be704fc2d741d98656092404f8181038e035409f8ca51d062e142d741818df222d41958249037a071c0e48193048e370c06a84ef09a2135c26c83b508020eec204840b01a2002c028806b0e4216ec102814103020afc652859d0be62eec5df81d90442396c39445f38a723264388871b1ae2315456a8c66830316ec1958249037a071c0e48193061e0c4c13a8647198a123c27f866302aa346c68f869b17fe340460685550d4a1c4438d818118b6315c5dd85f31aad1c861958249037a071c0e48193048e1c8415f830f062609d43238cc5091e13fc0aa8d1b023e347c5ff814303f631645e38cd9199a157429f88068e431c840fd8c6d18b22f1c66c88b98b4208840ec8d6f1eed1c861028721117622e437188bf177638dc5df48bf917e2f445e982211eed22fe45f8c6b17860dcc1bd8f8918d122fe04d889b18a922ee6698c6f17922f6c04d87270dc62f0c1b9837b1f12333a393c7130e4e326428381dc8e431c7439087130dce05a445c8bc917b6333c5e183731f1122e639388b917762efc2d081d891731c4c3938c990a0e319c0ee81d901362f420ecc22103b11be645a832b049206f40e38193048e03540f781ed0df222e42db840b0592328c5ea88bb078a328245dc5390e9e1c6436d8ca1187630ca45cc0a906da2e1445c46f981520344035806f00a20cac12381ed20de07bc45a8249038e07240c980d509de100445d842f0df20faa45dd0a7117e22ec0aa48bf8a02)) (q (ReplayFast.packedGroup 6 0xfac202854f1f060d7c4fc8445095a25c4247428981aa0ed4195843103bb2a3c123413d81aa0ed40928017065622cc09e843109fe1b241898315048e09244fc80c505560f9c7c1866e827b0cac092813d06261ac47b1413d8656055425c88b3002e04f4156866f065603541da8247018a173c7ce89f8827b04dc1958155097222cc06a83b5024a005c18a86ad048e09244fc80c50566163433782d91f063194294407f824a0354277832b03ba0c5418786af0d621ab409b859100fe055409e89b90972110420784d1077636fa09ec32b03ba0c54187813700fe04f4325899d06b62a045198dad14b501fe06a81250d5a16443588501081e134403f41dd83ba0b3c83781511e72049427f8137002e357c19580d505220924340859106a6324414480f51f121a4c77d4353a0de027c84e835309fa0b62144cd5f20de03542778c9103b203d41438289088a123a148c1dd059e054409284ff1abe41bc19580d5026e13bc1238e7d03ee1a04648859105b203d4222829086b7162c58f42cf81aa077409b86810b220cac0aa810320de0d6c5eb830d024a005c27782491d02110436982a9097219bc167848f0d2605044ce836d173a2d3c1e28b9e86db26441a184f883bb049414180171abe41bc19580d5062622f435886ad027a07740aa8103048e092422082a90156416414e8d5d0d3607e40fd81d300c610da09ec1250d5a1ac483780d509de0cac2228bd702aa148409e807f08190776092832b06261ab435888bd002e357c83780d51a6614040a88247049202ac79c85af03a607dc07a81dd028613641b645af9abe41bc277828701ea0774068836d00de3ae2055c06d06a6302c0558591081d162e5408a5089fb09f40e9440d888a1372141c01b00420342092c1251d060a0c6fb828301aa049420084ef0656120c45e86b31c590b2624a8e7a85070cac189813701aa049420084ef05061114612428386560c541898125002e41bc12382490506055427e840d192207744f381f706a603440e9806b04fa0a24164440d9abe41bc07a41d986560764123428386560c4c1238315024a05441418cfd08810a0e19582490552091c06a84051d06005c8379071011234dc25b83a90282207c7f281d9840a29e42c541819ef637fc1dd8864824b0cac0ec8d5f024a22f48258180824b07646fb81d9002e0cac06a86b704920a0c0aa825b024a0acc65d425b896e02246ff412586560a0c0aa80d503b2091c206906f024a11145eb80ef095a27e44cd830e824b0764092830d01aa1ad420584ef04b5162e1958249048e005c102884103a5096e09b84dd04b60602092c32b0506055406a81d904921adc35a840d0816005c83784ef061e25c4154905904ce3a141ad8125197d099e04f8141027e1fb426e41258b1616bc5d38be11336049413345af87020de45d08bcd024a266a2c5c28f163a2c840748a52851f262c215899085070cac06a81d90492091c35a840b0266005c6af906f09de3c740a8841301ea140c69e847710ca0d4c26e8137061e0a0c0e9901b1dd607e434a4283985e06e45fb41d98656035418981d902aa3c742818d5f20de03d423b81370d0240cc6488d3d07a60a0a133cbcf19ce33ac1bd8dae83b30cac18a8103002e3afc133831303b20594147858b1a3609240e98eeb1c8116462778481081213722c5c13320de018c4f38437823635b20ecc32b03b10b3e837812b03ba2192164c9f9026e41bc64881dd213a034416c806f1d1d099e195831504fa07661898181826e1a048198c6505b1041e1878cc5062503762c882670d1901fe21b83bb01a1005e1958249037a071c1238dc301aa005c0a081d900fe0c3c18980dd040a060426884d70776331406886c51ec601ac0aa811f020d06062a088bd06260c3c09e84ef059205542f0848109a60602164c13d023e0454334903120b213742b3877a81bb04f427780a903d216dc2da866909b901fe00b813d00fe0cac12481c7048e370c06a84ef0b160c5406e816301520b3c16481e101a22a9c035829d0b5e190a06ec32b0b160c540ec8017027a050412481bd038e07241238dc320de035427782050a8203742f98155022a18842418481088e112482c840f0c261a3c2c78f5b0b921102347c6d316ee026c5a946138326173c220858f0da62d2c5d58b7711362dca2f9c13d02a2393c19585e189de188206ec32b062a04f483780d509de134419f84d707760ee42048fb105b2041432180dd0522047c0aa8d3101e9162e00b813d02820cac12481bd048e0354277830d0d0e2a9c7d8858b040a0b642a08fd70b1a13441dd83b90812034473a8e410d8a01ac2f0848e8b1b04f427786128b171a1c0ec8017027a05041958249048e41bc06a81ef01520344037858d0b1237bc2f9844509a22ffc2c5840e8be701ac06a84ef0656159c21b85e1823e05522c6c0a901a201ac037832b048e078416481ef0d0e3ec406a84ef002e04f455381d9028201fc124858d09a210dc0aa811f1d3a16be0de81c70a861646486883a886f01ac0378d33086d16362778687154e103c26e8e55090615142c68afb0b170fac248c5010881076600b813d028201fc1958249037a071c12380d509de3a0c20585630266076416586b50bc213747d88e550a82150c10280a915c620ec12f8b6a8597179c6ed8dc683b33a0c09980d50816) (ReplayFast.packedGroup 6 0x824106820f086525c66e781e889670c2c71482591806325a201c1510806053c53c4403829e19ec4b884b30a061a645cb82f3198a266c2b5840285e70bcc52d4971829e2acc25c8f631d2e18ec33d8b9717361a6434b8bb90c3e3d2c4b8830f207a123c55f856b19f52ace4878aaf93722a9e540899c95470b9450944038b4e100a550c44119a92a7e17088fe953b352421d8cd4951f0bc47f64a7381262f2c53988e8951306d462e4a8795122a1c7448b109513292453482e514852a1e17882fd15ad284e1898cca940f35dc19649cf940e273c0078a1294f30c4c53c45d58baa2a7a542c3050292176c6fa4a6f950a0c9c5374a8599520cbc64f4a798df2332a53ac577185129ce48e807912f529be1998cca8c932ca45e541858c920612533c8ff046e24424b0cc3712c2299a219ccdd08662f9a536c16d040d298e83b89728807100c2f44a5b861e332a528c5c719f6270c63e4a45a02a23fa51cc1ef05ad28d68198ed919f528ae46d89be94430bbc1728944846708cc60b4a1f85ba3bcc8264297894e0cec04a82971c621a4c6f94a1d917e261a403c197100d195e26c865693db103c4f645e18a5e1782038c48500e1286e0cf8bc08b5f00ac2d745c9878e17220b8c1f902e1149e0168526943314cc5844377895a0dda413c0471bd1132e2658826942b12dc71040879db2021a17ac2f51be1028605e80a09417067c6e644898932309a07fc48901fd035e08580d68caf134432b4a038d16322a2dbc5570b6d04ee09d83b71ca927c6277864920891e9e19e833f0f4d27a617788fe8437086c50848c191820bac1738a2a86ef03c41bb49e585a23e6c16b447385da38f2234ce05063a11cc2348ea2875f10ac1d749b185ca0bc4522498185e2394214fc90d053d258617782f1144d253e177894e8437086c6cb494f86320bac7e48a1e92430ee452e490d891e15bc68448db846e255a46cd01d19e523461a18b2291930b8432248c38a8236ea460ca3905de287a35dc5d705de2e0220fc6bb05ba107a45fca19137922f66fb85c71ce91a565dc86250d2922ee11b8239143522e62108a02916b0e04392441f8196107a1a6d07106ca0d347c5489b916a226c59885d7153922d65998b3e9137176c2ea8aa29107158c3384865855a18fc5aa485b9bc63832428c62f18e520ee17d8c889003173c16947ed9c2a2d923e0c5470aa219ba3dfc26f13ad1e9e20b80948f0b0bac24f831d0f0a380a3cec3050bae1a9a3c2c4bd1ef91dee05782cc869335fc1a4477583fe245a0d2cbcb187e069466b474b82be05941324727812a13bc553472580ae156c7e2440f867a0cfc20780948e43070480742c989c60b22383c67d0c461a5a37cc6f92026289c17d8a6689cf139c3c246f9a0262902376cd25157238c235ac5a71b791ace2b385968d6304dc16b44db89b63f62357c68108e91ab65368a1d060a29d2347c92508562482346c1010f7d19a626b86b5082d14a62e785288c4310940658ab285f319ec361869883cf1d742e041e583ce276c0f2813b09b90bce4d8885b05f20bcc17f8a3a85f30be4517461382620b8c383831c8be7018c20380d28bc317c47e545c98a6e00cc1a245b78be21e72069c0a901a516d637186ed016916be29981a519d9164602b819700f908862d0822103b5146e288851a8b1b026c0cb889a8b171ef4304455d850e123a2a7c197180914860d78cf08a1b0834392866a89ff156c36a42c39996325c1618c7089fb2afc4414185830a0a7a21bc0dd023a0992219cb4518b9103602481748817087c1138c5a8813048c049417d842a05f2202c21b047d0f9e6c3823e83bb06740ee400980b6056438d80090a1a2c121ddc1ab1c4d0dfe0ce8c7b03b90db629785be86bf11242238f9686b706b47e3417d8aba05f21a9c5a1065a17e42ab872d0e961772196c20f1d690b3e01f81bf0f810a463b086f301750a263af87b10f4e30ac2bf42679ac615fa03fc445089600fc03f425b838205d2123cebb028507762ad8b0483b30cc412441818a6606642ad857e827b085478f411f8ac6047a01ec121007904961bf8850823f112422385411f29046e2d385e88157014c03e40a783663e7a03fc11b01e901be23b909480d715747248f030bbd005e06a832b00d6005c1da842f03b9005e06a806b06ca049400b906f09de0cac0378155086641b427f83a30302018c4f38b6d214206ec20586b118160c4c64881d9156e1114310406f81aa01ac1b28125002e41bc277832b02a212dc0378401049202ac04483a900fe368c7478d8f1fca153c34d407f9166348a037c25b065901ae092832b00d61ab4340831280d7049409e807f09e60cac06a84ef02aa01ac45984b9014e02ac837806f0902135408f8313062a0cb4123901904cd091e092832b00d622cc00b813d00fe13cc0aa84b901aa029c27780ab00de120408f8315055a19bc189861720de2f5c64880e503a71f2c27c411f8d6227a2037c48f09ba01bc60540ab890a040c4b88315026e2882053c4ef09a23702035c13d065601fc27981250da6049435686b10d5e0cac09e807f09e6055400b80d509de091c12484410156029c26884d90776102408b886501a2074c03581f7091e047c0a140a7881e029c2c8413d824a41bc06a84ef06560ed409e828902aa1b4c35786ad048e031423a85cf07d2))))) (q (q (q (ReplayFast.packedGroup 6 0x6bc6c48be6878f00cc1e345c997be320c0198c3f034205a46028717000a1bc21c6c38d02e317240b88ca88b932f7c019840306e6336c1e3c3c705230a442e4438d97962f7c019840306e630fc29f86bd19b60a3c386838d19a91d1679687ac871b0a3c06b84f3071a335c2d787110e2e35c46b38da517ce3f0c6328cdd18e2005c2d08ccb044a076a1c6c28f172e2e6c05986ef0e2a32640c9819718ba32a46e4856900e219641c6470d878632e235ecc3f179600cc1e385c90e121d840d281970de631746d28dc317cd1ab61bc83448d1731c404d832c8cdb34e41668cca8b2f30fc0b48a190326065466b8ca918ba15047f585690b2e09fc3308c448caf035c2d8c4f3088116ae0d68f648b33158c0e1879688032f7c0148c83187e068429f8b4101750bce20082f28ac307146544409881232a228ec0bb1ad230ea23ec5311971102e29783c7135d0a3e04d8099051e31c2201c0d7075b13cc55080d7075a100621587d4875b035c179c99f085a262a16cc38106f6335c6eb8cd0857f0f141e38cd505730e54668424797ce370c62e41d7979630fc0d281970a8236ec62e412799ba17cc5f340d7824e035c17981d7048a320c0a989b483af054409b82bf172e2e6c16c8c83057231c481985a908060eb40498a9d17961a0443a8e410b9a3f447d886110a5a15540eb8711048e30fc0d08400848f18541234401987e1dd40b48c3519a1075e5cb8b9b09ba0fbc6b8878903ae2f9c81f840119ba335410785a10bf6177a201c1510466100c54b80d517ce083448c44038466399c0498403179508ce18c823285730b6464181512066218c61f815305720eb453942b982a2399c15c809317960684201c925046e1c321d6c1530d790ae609b8b9717362a5c3bd8a6719960ae41788a2a85b3054c12442b98d0e1d1206bc12702a60ae464182f3024e05441d68a9701aa2f9c2ae8e6714ce035c7548d830fc622fa06bca9701aa2f9c2ae8a6702a2399c09b8b971736221434384dd015e195c16c82dd0b3222fc06b851d12bd0eb615c8c8310e60bcc0938151026e2e5c5cd8a9d080611f42058ed9120a1584258863f055619b433885430b0e0eb426e82d50772263a205cea9153a21cc0a88137172e2e6c40384b1082618fc155866d0ce2150c2c3840b17ce2a9420085aa8817150c09b8b97173616c426e82cd0d160eb463885e702c2102c43845b189ae0ee47d88dec88fb3aa464181511cce28ac5338e7119520aac50e4403953a0ae464182f3024e054409b8b971736100c2d8868709ba11f43568807920a158650e89fb01ae25f2201ca9d05e6049c0a88137172e2e6c442868709ba201c23e42b9824e054c15c827508050ae617981270ac216c415c86bd952e03542ae8be68b630c5466589d1145e288c1808a4a85732a74179812702a204dc5cb8b9b0d0e137415c847d8d0e11f215cc6ad057115860a88137172e2e6c442868709ba1af454b86570ef60b642b085999ec2163c2cc85b1003a36c235ecb97173604dc442868709ba2a74459847d8d7a3cdc1ff847d0a0522ce54e8885063205445cb8806910b0c6418a8ccb129e27dc46048078ac21ab620988b31359158618c82b8880732a40e281b9038e06c45e58c3f19ae3174299855b100d0b9e24c8ef480c31584030817e851f31945f3422f83e6044a0e6c4071981049e17981cd024e320c4428982824f07340938ccb045e0a3c754896115290a3e5418fc9080632ac586422f944e291c4b082e71d5228ca093c1cd049205544878aaf136e22cc0938441051e33520e6c14f045e243c55781cd056232a20e6c6cb190607345f3906f21422f2c4fe8ccb066e1ab4153819b1fbe31720e6c6cb13fa332c19b82a7039927f616e8a6e845f0cc465441cd839a08bc1148c84839b289c0e68aa89363311c62e473b962a2c642148b24851f2674214828e8bb3064c0e381c5037206c466b8bcb187e31742998c990e7606022eac5d90bae17522eccb370bb22aa23fdcaf320122b3a03cc96d00f2246a3f1c0f9001e39bc4d1470d929201e448c455d920a251c065897e89672b0c0078acc88072c040078b0a85e7100c25981550e1a0bcc2ae87e3151e284a3f1c7e311ea41a44ba47e395fe189c30f86171d2e0b7427c86fd0c7612c433d86951ec623b43f387e511ce3e2c09888ef083e238a2aec2f30aba26244b582fd1425157617984b10cf618ec57f86950c3e23a407c89851d2e0b744be87f912d61fec4a3887702622cf44bf42f3920a0bcc48a8aa312050bce7b182f90b4e2bfc74b863b09622e5c5cd87e90fd637b4179856b0aba32a2386c40309661c343f189b113fa29e4834897693fb003c4d1862f14f203e470449b193f603e44c3800f1d191f8e3f189fd14d626c450949fd922a3a1c48147e3949628ec1898a2305f6332a386c403096605543f189fd01f22ae450f8abb12ee04c445f870c95773a4c540896e9573100c25981550fc6261c540897c85730ae465449fd82aa29e43f149fb93f6003c4fe4a7991ee003c47647e3920a19ec1798ef3198a174c48882dd0cf61a642dd8aff0c2e0c743a887530f1a1ef44898a670c9e182c3f1841919351f8e48389130aea2442387c0e709323fea259c1530966100c37cc6f9121e26dc47989bb12e6402c38787e313ba254252dcf6b18b912ce0a984b28867) (q (ReplayFast.packedGroup 6 0xdcc0558be70152335c2ff8e690afe16040c08cdd0a1630ac62e8cf1168a075413a827f050a0a0464b8ccb00fa08fc170800702b902a601581a107e61c5c373837301562f9c04f875f173602a466a852700fa334402b833b008e15141c48c5d1b3a363c0b081051b460a3465440a9805606841f987170dce0dcc0558be709e63f0c66e85f50342355a038cbcb01ae01b402a806d187e320c0d08cdb07e61c5c3af86571906336c66a852719a2375c6038cd680ab336c61f8539179613cc5cb8b9b0152335403883f300aa1c4438c8827008e35c43c58cd7213a31c40598373070e016466e8fc3087a2f9c1ff87a904463174665856d027e1f0c26e86690bcd02ce2d88cd480e330fc5e58b971736064c0d2819718ba32a421e84410ad20e6c038836502ae123a02cc5f11cb901566688cd509e62f2c29c81690e321e2c22083731042377c3c78493172a2e640598cd7180a0154029805917ce1e0c7e1855919ba17c42bf40b3980a014c02b8246815330fc5e58b97173610640548cd1008e02cc0c981a5032e375c1cb838918ba32a4829856900e2368c0abc28d031502ce20c8bcb00560fcc38b87190dce1e2c05985110a8a335c1c085fd143601f462e8ca900a217640c640b3808e2f2c7a08d8f06e612a403e805100a6015c5f38c5d1b8637fc4e240a9987e2f2c5cb8b9b06f60f043848193034a065c62e8073995215a4038900d031a09fc0398593188901b65ef840306e6055c668806d0a9602a41ca804110ce335466b80b315b231c404d82951906180c0c48c4d19ba05c411f87330e5e1e946b881db0a0e14242bf4171841a08245f38c5d035a33c2059cc3f02ae3344054886719ae14cc5ef803108060e5466a806d0082152c19d8373173605c464181a30c06286444487170e3233746b3878b0b4e369405981810afe2f9c04b809b18ba155403184cb18e205842f68d1d1ca905c62998bdf00620a3c05986ef0e2a33b40cc8ca918ba019c5b640a980da2f2c054815719a201340c48bdf080600a41b981710dde1b945e18d9300ae32a40d58c5c8313064c6c941718166025c04d822f18e102a65ef8bcb0052055c668806d08060dcc61f80a9190606840b88c3f19da14f466f867317ee18446a5415b805236946a180aa81532f2c2a5833b06e62f7c1478c3f005202cc37786eb0e2a1b946b885af19ae02a45f38dc30b223172054cc8d18e230fc5ef8be51b8a064c0cb8cdd18ba32a46c585631e96058471386bf059501b60ab8cd108062f7c66d806d072a219c15f8cd519ae17f44cf402f8136167c60885bf005e35aa036ccdb02ae334419d840306e62f7c5e5802902b6057c026881f0312320c1a38be706a633541c98cd7034e17fc297872518ba01b46b690650152080c692435397962f7c201815719a2336c0ad8189068e2f9c2a9804d103e057c014833b06e60f1405d86ef0dca3644692819304062f0c054805120ca35b20c4c15719a22f7c201815b17960dcc06b84f3172e2e6c0c48cd50726335c297834717ce3f0c66e85f106a631c45058c5d03521c7a1a9c1eb01521f5a1a3c15719a2154c0268bdf0052100c1b98da50dde1b945f281931b2106260ab8cd117be100c0ad8553009a2f2c0148373078a02ec37786e51b22064c0d48bc300ae31720b8c7171ace1b9c059800500f9056e61f8bcb00520dcc06b84f302b633541c98cd7034a16bc38b8d671b4a2f9c7e18cdd0be222220adcc3f0a722f2c0148b9717360f1428e80bb19ba1bbc38a8ced032606940cb8ca90a8a362c2b18c5d00e21964696415788060e341b9815702e22f7c64183c719b606241cf8cd70a621064019833901ae13cc1e18c7102b6026c65c84e108aa2f9c7e18cdd0bf2083c2d08557065a0d4c39487a51ac21e7c2bd83470c6618646714455813600cc6d286ef0dd61b646b881dd065a31742d58cdc878700fc56c418999062f7c66a83c30066062405d85070a621bac66b8d7104d21af463843c786e60f1a0b8c17102ad0e762a6829583f22ef20abc38d17be00cc201837301ae13cc61f853f02ae320c0c48cd5073e335c50c81a30e2e1c646b3878b1b4a0a467348be71f8633720c4c03307863e4405d415797be100c1c6829119b60a3c61f853f06e6035c2798b97173632e41e18cd5071e0e7c1ce843d19ae115463884c919ba155c0ab8b971736018c14a8193033232a462e8d8903120a2c2b742958b422e5c5cd81690e221c6c6b88ad503b6317411281b31b123f7c66582950add055e66e85a10a7e055c5ef803306722f9c20b8dc509b21ca40a18d610f3e03941a3861b0f9513267e18f6b17ce31740cc87a90e2205a222ac1ef0e890a460198373057e0a421c6cbdf08060dcc1c68c8317960f1c66d85c900661bc422a8cd7034e14c426486ef1b4a02cc5f38005013601f463886e903e63c5c3c58e6919b913260d387a50dca39a403e80ab19ba015c5f38c5f18b911565ef8403071a320c1b98bcb0b921bc420c83c719b615340af803301ae2e545cc857310c631c404d80b30dde1bac6b08d710d7a0cb428385a30b4a33741a283470ac613842498ddf0f1e1e443ca84c90b061ef409686050286039422a86170d2e203c76546f186e60f1c66d8033068233541d383c301761bbc3758d611ae20d1428386bd10c631c235ec09b1832076c62e820d0ad2) (ReplayFast.packedGroup 6 0xac0d086a50e321b6c6588cdd0086335430085bf0b3e31c40628570808700141df8c8319b630fc29c8bcb0056068435287190db632c466e87111ae2001c0218be70cd615c4638404399063c5c42f8c7118ba08244954007818a001606b806d000e00140238043187e06ec30a404397362e5c02381fb000a00ec063805919ae029404f8135213a31c40218cd500d60bcc28d8f0f1a5501ae2998cd517ce33742fb83f10b42089c68187b70f4a01ac0c98cc9024632a2035c55700d615fc62e837303662fb202cc5410141010e0218047800a011c0fe854d00762e5c5cd8058808f00140238cd5015624d4215893c815700140238cd5187e320c0fa80bd18e202ac66b8603034602cc2d382f306e602c4668833b06c2152c0b78c5d02c2019c2b68efd0c4614b20b7c1a3041214cc2ad81810f421e8c38d871302fe000467640b1990602c4106812993ce2f9a059ccd70a66320c0d18cd519ba0bcc1b98e690f421e8c6b88713065a000c67640ab83ea31c401d8b971736219c66880ab19ba0bcc1c883a10252064c6ea8ca90cb202ca094c2f306e6219c66887090d1e10ac0db80b104123172055c03b172e2e6c2fd820f01560e441d080b1032606546548c5d0cce02ce032848e816332743898ef8815700ec0428193032a023c0338c5c810b3274388871b1ae22b546e28c5d17ce06dc8284047987e320c01d85bb016213cc20c8e4519ae068c055908d018e31c404b809f008e2f9c66e820d1e9611045d98373010902ae2798e4519ae068c20c85bb016207d4638804719ba3f0c2208be706e60e54106809d010b334464e88210e121c4426f8ddf1ae21e440ed876b0b4a0f3a023ce4519ae14cc0d1804706e60e547348cd10f461c4c64e4047841e391466b85f9034610e46da83ef19a2340c69f8c9c800b2e5c5cd8005008e01142a681fb00b30284063404780b2021466a800503f62e5c5cd8c4918820bcc1d380470a961b4479183671d95016600281fb172e2e6c02c8dd2810b30fc002804383f613cc21e851b0086169c7a585490d2e19ec2f3404383f602142a48cdf0d2e135c52e809f018e010c048c271182102160fd8b971736174402cc13f0b5100164e98bcb190630fc0d0802b172e2e6c02c8cd5000a335c30183810a661c9462e8161010a0e9c19d804706c2152c368836706d234742d487070a59021666b8c831796335461f802b0c06068429983810e4a317448f81d51fa625246388433041601c61428cca800b320c61f807106e6150466a81a10d1e16240028f4b01820214668833b1b1e1c1c67d87ff08562032042cb9717361c24602842b00a2014c406880f1a3a2f9c765903e800b33540d0868f0b1e0dcc2a0857319ba103c2fd880d02ae267c49e89bd1ef613840fa84d7077231c44e18c4d117a1a5c3838005137e185c27c8c050edd01665e58c83187e13cc02c8cd708820dcc2d78533034200ac38b87190dce1e2c055829080b330fc641882719a214fc279844106e610640d0802b0b7602c464c88210e121c4438b84df1bbe35c4373879101561dac5f383cf1f860ecc66e832d1fa631c2003c06d01ae001c042886d0076336c5cb8b9b187e01640c9809119ae06646548c5d00ca3b7c033812102522ad413f8bf6812313cc61f809119aa00ec84e8c710a72167c4338cd100720f04179837303ce0d12048c19300762e5c5cd8e4519ae06646548c5d00ca3b7c0338129011e2ad41c7828d091d016666d84f300b233542b0868e80b300ec84e8c710a72391466b844106e60e5466884c902d2337438c878b00b10216036800701ae320c04280911652335c0ce8c5d1952019c1674037868a00dc608409199b6320c279809119aa180401d86c118e2167c059837302de335c29780a90d1e06b462e416f99aa070c34740b389e601c4048cc830076336c6278cd10a6e1b04638844106e60e7c0598cd717ce17fc3358d410e5231743d2857f0aaa0d6a042cc83000e01b45cb8b9b187e02140c981a3032a32a466b8c5d00ce3fac333827f0516063c01d809102422fda0aec03b1fe9021666d8c83187e001c03680d7075a057466a8601127a336c61f8c83075a0dcc66a816f19a2219c347808519ae180410089e717ce311c0ab8c5d1a2e15b40c885b31bb63aa481a416f87821c220aec3730a720e541cf8cd119ae05a42ff87190db61e2c2bf85090b7901c61798cd480ab170c38c400780da001c022805503ee01c408cc19302dd01c666d880319ae07dc022909d018e31c404f859f17ce245c0d484ff18b901560368007008a2f2c06b8c8300aa064c0d3817519ad01566418bcb19b613cc02a8cd70bfe046466a8071074e207c2548dff02af17944cf411999b6335c2978c830bfe11041b980b317ce143463880a303e2355466e8e691b421012059ccdb19ae14bc64185ff008a027c06381f118e2167c0548c5d10be33747348557041e10f43d083ef023102a6104855b0afe1e2c391405599b6015466a868f038232a2038cd7505b233441e0898a80ab320c0228bcb09e6209c668802d08820dcc02a8be701561b846b8866b00e101562798bcb104e334429b8fc319ba01542ce85f50dae04f2038c6c118e1015662e8569035e3622003cbcb19b601b406b84f3187e00ac29c8055190606841f987110e2e1c6438987050dce1b6c3c5873100e2))) (q (q (ReplayFast.packedGroup 6 0x317202dc03719aa320c66e85fb0006002400283bf00b631740ca821501422f7c1f18fd319a231c438483730109028601883e70175016e003800880ab3924023cc7b016900de0018037001200141f08bdf07ba33440198c83077e015466e804719ae016c638809b01721bbc36c85ab18ba0774035ce8317cd016e004803700aa33740238cd70006153401f800507c22f7c1ee8cd10066320c0f985f302e62f9c0d68da506fe317202ac003006e1534004803f000a0f845ef83dd19a200cc64183bf00aa31c40f98173037e32a202ac09b140e02e201bc003000a0f8461f8bdf07ba33440198c83077e00dc02d8cd6806f000c00283e117be0f7466880330012320c1df839f0b2e1c5c6b38da501722f9c04d884118e1001e0db8c0e800700246418005077e336c00380a119ae17fc297803719aa01ac5ef800319ba16ac62e819d0ab6311c02a8be718e2018c77280d2800714bc2f0851d0f62000c045cd67016d01ae66d80a11906335c2ff806a80db1c7c668403799b6028466b852f190617fc0038009000a0efc01b8cdd0b5631740ce855b00aa31c42f98c4717cd00de66d80050012001c050803717be022c6418cd70bfe0efc2f087b10db6359c39b806d18ba067410a823e80db00fc00283bf035a01b45f38099016d022e00483c7057100de66d8cd7077e0f7c01b852f190617fc1df85ab18ba06742ad805518e2017e0f88570806f334466d8cd719062e545cc8cdd006e317410a819d02b2155c2ce83390a5e17fc2db85e106fa0dd43d587af0db61c6c3c4850f0f4a1cdc0be817f0bba18d433b857d047a0bac02f8f871e2500de01f8cdb00ce06b4047808b06e614bc2f087af1952358409080368143001c03dcb29001101b6031808e808f0e7c2cc4007990600141df8c3f000e335c0238bdf00c300c402dcd3b143101562cf82091f6e1c8a023c04719b601b4641400799b6320c0238cd50c0230fc29c8005077e001c5ef8207006202ec28e86f319ba0fa436d83b70b7e167c6aa8c70800f336c641804719aa18040028c3f0a720efc02c8c5d032a015466e805b17ce001c638859f041216fc3d587af1ae21c547f180030d49001e0038f1680b718041098c39047e36146154055832a14e461d82150f561ebc38d87151c3a0004352404799b6320c61f8005077e011c5ef82070062015462e805919ae17fc0d18a1918c61c5c2ce859f1ace337463880b9012e355202ac031190614e40048005077e065435287110e2e1c646b88d670db6393402a405994f6002202acda51962049c638404799b6320c61f8539001200141df83df19a200e40238cd70bfe068c02a86a4808f30fc01c8cdb190614e42b9805918ba0654352870906921c4438c84950e361b6c6588cdd00b6011c638405b883201dc5ca8b99014617cc5f3821300b62c14030817b0abe0e143b1878304f209dc6658ae3192d016603381b702b9010e01480990b6a2f92004c05900862f2c6418005077e002466a807b17be00a405d86ef0dd61b946b880a10156335c0d383811786056c02b8be7195231740d58cf081570014021805919062f2c004807b17be00a41df80bb0dde1b643758d71014202ac63886bd0a1202cc62e8057033608240bf40b38ac6169c29081af1c4a02c668c85e881570164002804319062f2c004807b17be00a41df8cd501761bac6b880a10dea07cc78b8be70156014c04c8c5d07f2066c109893b02b6108406740a197be320c66e868b19ba33540f98ad317ce13a41f8893680f72f2c0048cd5000a0efc1f181fd0c2a33441bd807b074e24ca03dc02d032606bc62e805700fa1b84371871b0eb604f41a28cdd0a0a15c40bf820918e1002600283bf07ba0f846688bdf005a02ec37786eb1ace1b646b086e51ae21cd45768cd700f6317402b819b027a33740048c710d7a0824284817e80f70f845ef83dd19a20efc2b481af1c460dcc1a285070d7a2184638405980862f2c6418005077e336c02c8bdf005202ec37786eb0de6359c3d286d91ac21b946b886db0e6a0284638807b19aa0fb43008c2b0162335c29781a71d8902c6026825b195102862cf86bd19ae17fc1b6407b877e028466e8b971736002466b85ff034e2bb4615823f19a20f5403d8c5d160a08445f388b7199501ee03d8be7042e332c1dd8ca880f715b42d984071c362d1475485ee80131bd40148563039a2f9c0298099015631740cd821302f6002403d823b019a03ec09782e91bcd02ae2b185471dd206bc68c8594814332c409e85e10a6e14d462e8cd719a2337c0d7804d2109027e166904680b3336c641805900db3354300806b800e24f202cccdb00862f2c6418005077e0f7c6688537000e016466b85ff034e323c1448aec80b31c8465440478b3e14dc38c86db0b81010e5e58c83000a0efc5cb8b9b187e00ac0d08043008e2f7c2008cd101760cec1ee83d70a961bbc3758d6719aa1c5436c8d710e6a286464c8cd70a0a141c29e8cdf0b9e016466e85a70ac61a440358c71013630640ed8c5d0866058435a86431bda2c9c6968cae80d72e5c78b886b17ce2c1462e40598bf631846388b97173617ec202823f17ce08643364047990630fc0d083bf07c20f8c66a8cd106f61c22021cbcb190630fc0d0802b000a0efc66d86a50e2e359c02180bb17bd010e00283bf1906336c61f85391796) (ReplayFast.packedGroup 6 0xb3468a40519d06000a023c0050002000c66d800919ae001c5ef8035035233c42898be718e20274205806c806b002466b8003000230fc01a81a50332296a01ac0050002000c66d800919ae001c5ef8031077e34ec3a74007806a30fc02281f7023200d461f81f7000e31445e54007806a30fc0fb83bf005a3174003804719a9001e0038c71077e0f7c6688125043e01aa023ca1b0f461d6c5768d2519a100b603b856d035206346ac805119a2323c576802d183d00d60038c710b3e0efc0238bcb1ed631740cc8f6b18ba156c0038c710b3e14bc36a8be700c627142038cd50bfa16fc3d787150d4a00d460888051951011e29783bf0b5e1c5c38c875f0db62bb42df8cd10bfa0f7c66a4009800232a40e381d8800f16cc0044003800200141df8cdd000e000c1ce8bcb00b6335c0308c5d033e019c5ef828f005201545f38c65147e011c7bb405580520152033c55717960efc1f083e319aa334464785f70a62099c576406180b6335c000800700060e740fc8005077e06a430a8d5900bf2f7c6688c8f051e11f202dc001000e392c00140538a660efc1f083e319aa334401c86ac802f335c00283bf179606940218381191e0f7466a4003987e001c00283bf0006335c299801718e2014c62e819900b62f7c02c827318a5016e1df83e107c6016c66a4053800e00dc5e58cdd0b42000400283bf036632a40298bdf051e01643758d711b8a076c5f3822500e23f7a029c06700762db201bc005077e16bc38b8d670ebe01645768052802f30fc0018017006e001a029ccd107c62f7a01bcc3f19ae14cc0008005077e3f4c0898bdf002a003404b803101721bbc38a8ced034a2db46544003987e005c0038001000a000c01b8193048900de6388cdd122e07240da8bcb18ba28fc2c68f7717be1c741f1871302d23342001c001187e005c00181c919520cc41254003800a001c61f8017000216b46328be702c6150466e8b9b179600ac0018bdf1b4a1bbc36c8037032e075c62e90710f6a15a404a813b022500de48b8e491511000e000800718ca2f9c029800507c20f8c0018cd519a231741bd854e802f001c66e8001000a0efc0fd81ef17be31c414785a100b21bbc37587151ae2076c6e28a3f044a2f9c6658dc319ae14cc6298193064a32a2003ccdd19b616740008005077e001c66b85570be217843d587af1ae21e246b08017006e2f2c02f8c5d00c231c451f8dc50442177c5f3809b07de018c4e28bde80c306ec73c81eb0aa2154c66f8cd10a763d5c608405f807e06ec5cb8b9b0a26019c6388dc517ce3624850808f1f7a040c25b856e806f005c66e8005077e17843d88d670f5e35843d287ab0e3600045cb8b9b15da334401b8c5d033e286c3518e4919aa28fc1158be707aa07ac04f8cca806f000400283bf0352144c6ac8c7103ee2f7c04d80290171005e66e8005077e17843d88d670f5e1c543d58d710e36000461f85af1796005c6388dc517ce01645ef803718ba066456a40598062356a01bc1b300c627148389050802f00141df85e10f5e1c5461f85af17961ec46b387a50f561c6c2f88163002e31740cc81810e9e1a94724816906e62f7c01a8be719a2028c60880630676380479e4017987e16bc5e58001000a0efc0d98dd91f7a00245ef8031017202646548be704fe20145fb400983da3e82003ccdb000e1924000880317be337400283bf005200dc0de81eb1ae5001e66d8cdd000200141df8c3f000e2f2c0048bdf0062005c01bcc71013602e43758d711b8a3f8c5f38dc3147d005e61f80050002337466d8007179600245ef81c9014e31744208be7045a33541cf80f3012632a433081210122337a004c1c9187e14e41df8b9717360024638801717ce37143968ca90db6072c61d8cd5073e057407980930cb201a200bc53900c641440ae8373073233546688c3b00721d741a24009972e2e6c0f680a30fad001e61f853919ba00240038c5c801300040cb8c990e221c6c7bb8e4904562f9c00b8cca800f00045cb8b9b036a01ca001c0a3000207b400281b503c64034654828504fe02fa000cc83006e33540308cd70c06001c02c8003001200141df800117be017c6388171013602dc3758d671ae21cd427d823f0326067462e8ca900ce3fdc1dd827f0585017e2a6803f03e63c5c0b98be7035a26c2000cc830c060efc1f1861519a2064c0d6853106f2317402f855b18e215fc0b887a10f461c6c3ad817f00020d12030c07b000f30fc641800719ae068c01b8cd5000600141df8060800f30fc64180050012000c02c808518ba06541df800718e2022c5ef803101761bbc37587151ae233b42838c188117320c0428c5d032a0f8c66881690e221ea4094400780b2000c0048c83000a0efc7e98bdf006202ec37787150db2001c5f3808518ba065408840858ac61dc2003c163172e2e6c0318e1b000e1ad462e8687032a05a4668833b0082367c39c4059806e33546418cdd0bf6000c0048005077e01640458cd7014231c42d080a917be026c042832c81530f8c30a8cd1032606b41bc853101523172050c05900060f0c004408b800600246418005077e09a48038c7103fa16845ef86bd01360216045872a80b300dc66a8003190600141df8c3f00b2335c0d1806180c22f7c1f1805b90fe334202ccc3f006e33546418cdd0bf6016c5f3805917e2)) (q (ReplayFast.packedGroup 6 0x24540458902816f268c3cc89968167037471587b8815f161c46540a994de42b4604409794da025a04fc63d096a0f6a04ec3051965026e3fd809d05ee2a4202ec4df09f100760a7809b097602bc15382b102a61b3c00e805d013e1134255862717e6118c383882b0d3a2ecc025835d0fd2024204fc90f1206245405c89c7139610fc4e688e509c2124c31b838280bb02bc158801d0d9e054c15384bb029e026c02e862717e6118c38f8e2b188902462e38cfb0c72193202ec4eb09f22ea422180a9133a25cc4dd88f312c604c433c80f9093218dc04f8cf90e7e1d0c3a084e71bd61e1c3ee814d00ba0242054cba90926137c0548131091223e421f832911c902a647380a912b102be25d814f013602cc0b382a3016e054c0578903122a237405ccfc1120102be05789c112ee3bfc4b340af81d2029c71d80ae816f03142e783331fb22bf434e845d1e7d02ce0a984bb003a02cc487891511f6244c48889090c5e2faa00ec153003902ce0a980b2816b003c4cf40b38976053c04d8319003a2acc05980b9016a02dc494907511bd02e64e09011134102de24e85770a4623e44d180f91dba138484484f90dfe1e4c4cb878d1fb612a46cc89de816b0a044cf401d818a173c19983311fb2418c00e84d7069d02ce4bc897712ea239c48d89730c5e2d0c4288a5f20aa13e4270896d01ca27ac4b740b18b9a26dc487880b101226744a8813101fa00c459e8f8b134d028647b89a1137a244c0508954815f12cc51940ad954e243a055cec31229029e57880a71481027e33c824f0c6e027c67c40a992060c0c4bc40a7801e2b7a050c4e108561f4a003c6790c6e001a04fc73f0e920b1a04ec3010ff5026e193833101361a0409b8fb110ea0c2400682d705aa1844776833319fa40cc51a85cd03ea054c6488cef054e1ecc315844520ca116c1b789f1091e03542f5843d16c62e0c5d688571749026e1998e40802b00544a8409386ce0dac21d401d8d3a42141034015846a26da006c021002a003400e80928133095414c40979db2080c10381df03c205ac29681050309024e76c887c81231bdc354408f854e3ea2046c96514ca26fa045c83b11fd02163ce894480fb11141e9407b80f6109445c407b941210b44ff40778cbe2fda031c33518ed0156510805480830104046403f8836018a01bc037007d01b6366806c80d718a40354073885e0d32038c63d1d5d01b6258869480d70d5c232406985e21d342728d511c1e12fc25e903880cf0b7c18e4065838a19c2031c34309c60d8c1e440619a5e41bc742405f9366261a02dc98900ab015448240599d4a379422f4057a0d225e202ac2fd12d5014e215897c80a302f468e814113c5011e0ab89b6807f2c5c58e8b2b08362cd201cc0df04ad00de589873a806b004401180f48067152461640318b9a22f2017c9531352176c4df402d8cf63f62015c03f210900a6057877b12e1005e49282331309002e022804d07d5002624184d30d71001e07e82f4800b23ec49180e9124d000e09f84dc80030004001800700120e740fc854d179623c466b80050326067c0b98c5d00163caa002c0010006001c00481f911e2335c1ce8bcb000a0efc00b8bdf051e00a40168c5d00ae00ac1ee8cd5070202d46a1807c805700141df8001000e00240fc839d11e2335c02f80178c2a06e46544009800600040038005077e2e5c5cd8c3f0012064c654801717963dac62e819919ae15042438e251baa0dcc1d083990cb23344247802f007214fc1a28c710ec21bcc015805917bd00ae01d8064802f30fc2d38077032e06940eb8c5d0ac6370c0584009987e001c0018001000a0efc0048bcb005e31c400b8bdf00620164377871519da05a42998cd119ae07241cc8e24802f3dac62e8c3f03f6279c5f3801719ae156c0298b6f1aa5005e0e48244801330fc0018001000e00141df80770012317402b803319aa005c638802b17be016401b86ef19ae1b942a0856317860dcc5638ca88057015c01583bf07c6334429f837b20f9005e003800300022e5c5cd816303de31947e9811313b62f9c5ef8021015a005c2a085631e5d00ce61f8007000a0efc1ee83e119a22f7c29f802f18e201641398c98805f001c00185a700022e5c5cd81ef0f5a1a040f2400980ee000c0038001000a15b408d83b50012324c0c681b1195100260008007000615b408d800507c2317c2178bdf17ce230c00b40078006000400283bf19b6002466b852f000e2f7c01a8047032601545e5803319aa0fb42fe85531cf211e40178c708067000c000805517963dac62e8035008e064c0028cdb0012335c0038bdf077e3a0c0288be718e2026410f8fe30e56359c6ad80330572102202ac047032600d400280010006336c0048cd7000e2f7c1df8029033e31746548cf10a260eec5f38c711996356c6bb8222808f00d400280010006336c0048cd7000e14bc1df804717963dac0dd803f18ba156c02a8cd507da17f42a98e7918e2167c36a85bf17ce1ebc03187a5011e0dcc2bf40559ed631740dd8e8317ce0144638859f0da901460f58244808f0014000800319b6002466b800717be14bc014804718ba014466a85fd116901460048cd7008e31742ad80050002000c66d800717be00a401a83bf172e2e6c0288be70132102c05a8cd10dde0f5436c86a31aa608a46388ccb03d6) (ReplayFast.packedGroup 6 0x254063d0690fd5025643a80950037008400d833b10ea0b0444f8837001a108c45740bf85e201a41904021804220ca04ac0e91091008633d809509de111c19f84dd025a21d406380a5017e008406640bf812a0cfc19e87eb0fde02fc09982830832105c06785d30f1e1e546a887bd1d4e1fcc3fb801b088e0cf478a8813101e1f9c768844f0ff9033e00d8b651bbe2332066c01b09462352063c01b0a2e2bfa012c01b105220dc007881a8043173c066401b80421f9c0108095067e009419e801b018e12c440788330c761b2465b841301ee042420c80bf0506105c2e982f91d2e19ec2dd82dd050e1c9c6d3812d0ae618243dd8d51028e1faa066c0c50c1d031e19d880b018e33cc3c98e4305ce1faa063cbf309f100860a78875012a13bc815833f0a4a0cf4010851f0036034418784171d2e179a05fc873001b003405240b187c2140a053c2050149025e24e806785be019c127874d0eaa1d1c717809709ed029605880a5014e23f44a080e9018624fc3618f6305f239cc72040b181620294053894111c224bc47e8131029e03a4498893f017613e416d893d09be11cc49540bb8c4e3b8a058c0a709e602c405cc10b02a902ce07d8ee6816302c40858319103a029449f89410c4e38a2058c0a701d223f2055c0690695029647e80a701d224fc05284f9014e13cc255846314e2189c37680eb02aa1834367870304ae3112052c0ab1262029c24984df09ee1e3c05880b3014a23f40748e6113b228442e9893f0c7e0ab455f84b90cde24bc06487a7014e13cc06186891a22146c2a0852d1242407a052c8fd014e124c26f84f70f22160c30b813901ca02c405981030f1e02ac4988e6113b228442e980b9055a2afc25c812b125e03243d380a70186038c6488be30076009c052901f2042114462540b98ca6029a05bcc9107b23442059c0a70926137c4968a6511f902c605384f302aa02ae226831917d102a6622837117ed029e1fc893a814319e416d8e02813b185c04dc6fd09f102665fe86fb11d5025e25f84bd0589023e12e8d07098901ae7dc87011b45013e0348cfe806f03145c34013820612b422280f106ee013c5628e6b012e01ac00989f1011e029c3498503000200dc621826b1829004e00880f11cd6188c0098097095a33ec053808f8206023c15482a5049101ae04b80f11cd6188c035804f06ee004c00880990922018a04cc445095a040c027837713e210ea04bc0f100d6118c0278445020612b404782a9012e1acc73582a5158a27546828377002600440a88c911262026c04c8e4714ee29fc83b8a7c8137027404d409985520a943698441013102762228e81121a090c06c409b8c4619ec32386b91f161d9c34c4099849626d46434097899e013c1bb8182811f12b407883d0811b198c64a408b8c7a220a042c0c50b9e3f6426d8a371e7e1a7433e8bb31ba1007626984cd0ace3b2a006c1530116003400e860d061613e40a786f919e61e3c7078085120623fc48889dd12290216679878f1aa2137c05c80bb1af50076045800d0d9e007404b8317066e0904046808509f2189c5f9871f016502360478962810b33cc3c78e0f010a240c0558900810b33cc3c78d5109be124c04680b9010a35ea04bc08b001a1b3c00e8179100238a416982dd0c2e187c313825909f2025c4b980b112c5025e0bc82dd0d9e1f2c07280a8811f026c659408b82a6003436587df0e06022c047890f122a23fc4848911120201741d7408b8d02022c09b9019001a1c0c27c86cb0fbe1b3c00e808f1c8240cc43a86170c3e02fc67d82dd013e025c04c8f210d4e25942eb894281331de43c78cf30e1e267204bc0b71375022e0a9808f0116031a047c681001a1b3c0478307206604dc51c408b801a1c0c36587df029e239447988f9087e01742bc400d82a60032031cecb1419003600689b9001a244c050830b001a018c4e08955079a26f2031c14f11ed0036006814f01420c2c03180991375018e00680630482028400e8681060e04dc16a8255156621d406285cf012d0036050830b001a0c1c19780e9003a022c48888ff122a13842eb8909198e418c2f5400d80c60904050830b001a1274074801d0116244447f89151206138417d8909185231dc2e785ff19590036050830b1066053c074801d0d0204dc00682d505ae094c12a81e11222033c48a409991e641ec487406381320074031832b065e320400ac0151245018e050830b013226ec487801d12a2248c04e8305002a018a04cc09901d20334488849d11fe240c53a88fa8133053c07480a1003a1a04183813710ea003404c82d505ae094c0f080cd1222033e31788dd168613e452f8187120d033607480a10616245204ec951013a243a053cac513aa081a050c0a701422402053c1530142244c05080a7019a243c47f89150602171453780cf0fba1e4c78984bd15f1033e2528e430f7e2112066c0a1018f053c46e40a782a620040508e290c2e244c4878911121218c45d840a1814e02840a98962814f029c05081531371029e050814f014e031c0a989731dfe26ea063c15311e602b44dd84a513f203944f940a78142053c40081530612273c7148e3f014d02860748967029e03a40638309100202844bb40c781d223dc18189c0817f007419b81ef13c902ee04289d912e902167058145010902e60a7907e8117)))) (q (q (q (ReplayFast.packedGroup 6 0x25944c28a7105b60b7c0388e17167d01c64c280a112c9018e4db801100e229c402e806310ca259407980a110ca259457484930277299452140f392ca2cfc57b82af14d1018e4db801100e2018c0528af680c726dc0088a7100ba018c52c89d915c1018e0088617136e29c402e800701e62ba452184930f322b74532806312c903ce00889b700e2029616d800080e329c402e8b1115ae276452440119c82187c81989b7000e12e40998035002202941798441174603cc60a8115023a01c2079d03301ca378428a40a59c82187c8198007006a04cc53880f281231b34048406380c6029200ec01d0149021604280a480a30144052402d805a0292078c0f1014900c601880a482733f6405241358a520292099ccfd0149021e04380a4825f27e4052412d9d920292094ca370149049e2e380a4824b07c4052412183f60292062c0c50149030606080a4817b02f40524119840e0292088c5cd014904260ff80a481ff173c0524063855a3afc432809f0a86187c03140919e3a129c231862717e61c1c07f86970d3a012c33f83dd1f1202441a8410580c6029207fcbb30c523bea07bc0ff136e04140a88109137e04444b280f7122104464c288f512220bc4088802501ca039c089c46309f104464c2891105e218fc40684b10642029436686811c8201b400b861f00c60aac0574109930a25d40a888f520d22442082c0ff130a26fc4de89b702a2244473888f481ff054c4db40f7826e1a7c13a821d049a0c5470c40f3813e161450a407788b2285c22b402f8d8629c436686cf122201dc27c84b902062afc15689bf05e201a407b8cf30f1e28440648e610ba6050406180e3025600ec0798d37088227b401740f7992203943e586171a421a2468880f30b0e00d601a80a481e7005c1904037806e029203bc6cf130900763dc816b02da01dc0fe869b0cfe19f406880eb0cdd006e00d801c80c7006c031409180360242028c01b00a103c600d8a508063006c0184073803601ca075c01b0c71036600d887681af006c6a240878036021a069c01b01fd034600d8f5a819f006c4e140cd80363e2a054c01b1d95029e00d8dec8137006c73a4077803635b2023c01b1a39010600d8d28806b006c67d4027803614b2011c01b004d007e63a8c7f04da308200cc4b90cdd0046277843d174a011c8278011084a2672008d04f1331001e00680111096004400680951116010400c88ad006a001c4528a710045001e4458881000e01dc44080fd1116007c127816302be059456088b1062218dc611826d0eee09ea03bc8811116093c0b1815f02ca01dc135830f184501de4458881000f2b0400388b0808300340088041012a222a020c011001a212c01a8011001a00644568abf0047209400f81311c7212240728076803f0b7417e8e97116100660068011109603a401a40118032004401a800d003e0b8c172885c803f13cc16d815f02ca007c0118bf701a6197c369402382c6057c0a080a70d26000200fc2db02be05943a5843701ca034411880410cf226042348818803302543fa4011813602a4066801110aa41a41ac87c91061004601a800d1cae026c05480cd05b605840b28e6d0c2e0d64008864702060a7415082a905ba34d441e4011806a026c066861706b20b6c24e80230022007c00c80671085033601a80cd013502a604d80a9006a033604a80e9108d02a601a809b0152231c16d84df0c262152054c03500ba02a2063c475014902a601a82db0c26127441f82371191026e40880350d86026c04a80bb1132224c249809502be05945fd80a9014a173c2c1888f0f222b2204dc2db0d860002020c85d14ae20e201ac809006a2bfc362861717f6035c0a880c70a5614643f4809b0c563c7406c80410462295c3fa4041801a057c00881610032033406880cf07c2410c15e90a70082074206cc82306b220d204dc7e9006a2bfc30b81511d2e02ec16e809b0fc9035e3438fb081a7057c0b28ae6818f00343fc4035801a00d43fc407788c6229201ac0c701a6035c06c8077006a054440c40358462057c0b2810b012a211c76788590d9a2fdc6228627006901de06c80d7018e08c4075809514ae39c444e815f02ca0c8401280e504ca01dc57340eb818e034c06c81510462025441180df85b6260206cc00d01ae034c063816302ca217406c88a1026e3f4206cc8b104620b6c098835502a220e206bc00d02c6059416e82d101ae22c445082e310b9035e0b1816505ba0b4400680d711160bec43840d782c6059416e82d105de0b9443740d3801a229c46b80d305de21e2069c00d114e235c063823101ae0364069885b0635034e00688a7018e08c446b80d301b30b6c04a889481a7035c18d874d1c1e034a06bc6750cf23ec444a40d39e26234c27e882d08d203940738463118903460a080cc818f03340a0815f02c6031c06886930e9503460af816517ed033e0af80cd02ca050457340cd8d8e0292063c201014902563408fb080671abc05240258ea2390c3a68e0f1aa23b4c49c8eaa8043006c34e80330962159200dc00d00420094426801a80430094010833b058221d400d8095105e225c429829311510256012801b00420a5c0a988a2804b21d400d8021012a009444b82971122003c4244025818e0254010833b058220bc14b8024812b008419d82c100360254074881a812b) (ReplayFast.packedGroup 6 0x3f4c01e4069827e01ba029c05309f1008e05480c680431b3415580231f4e0082011c2ab00450156255876c803b205400e814480330ab400c405381ce01fa010c4b1015e008430f8104807700ec4c3805512b600cc0a8806d00fd010e2d3809a8077256c0198003130602ec27c8493130a2b040198e9705ba000c4c18f630d861fe47208905128e189430f80fd082203344bf403380a6010c019803a80a7014c27c84630075014e021898319e61e3c4c480531209010e3fc803b02a20244021405b860a023a01dc05b007625f202dc9851312261c317805b00d201fc27c890501f2381c03e897a8087010c27c407d93121f344b58575094218bc09b86550f1a036c4bf868100f901e65fd85a7014d01b631880fb15fe00f430b806d01ca241403c87c519ed01e633d8d510e7a3d444b581371922251c7e982ff039d01b657f8617141d01a64c48043130e18bc03f8ae5120901964c3805b82a2015648280e91305010e03f804312d60554001890500b604c4244404380fe12640aa890501ce010c3c086df1d55014e4c2879d128d010e34086cd0d2e185c7fd813912f900ce01984f901de0552019c0e51306050424987cb0c2e251c021896b00663904361898880872614072804309f21f2c67986170f1e383c4ee8ee31311010e05d898913ba1f84717811704a225f420c80ff12d100ce4c285d7089a137c3e58cf30c2e1e3c3c887950066344470785830f7a014c2dd8d4708a6182c4ad8069046a36e448e403d8d8a2fea01dc9051502261a014c0551fde016a011c63f096219c2001c153000600f417c400381761b2420984b100062bfc003863b0cf601b474b8f6317f6187c0168105049237bc045856b024210ec01182ab07520c3c55b8c9080470724032400380060be200bc07911cd000e0a98aff000e1b2431d84b109e22ee4281803d0052274c058843b0cf6024474b8f630c3e041484c80d50fb637bc0458093075200ec0918003089602f401190a5056a09f4021801701a21574041404380862dfa068c233046e2462021cb7904be2da201ec6c9096218ec5dc8aff000e187c06c4029807a010c08480ff0b5a13c433d80291d2d010e36484b10c762bfc00380430ce203d4341868501a23aec57740f5808612c431d86c90ce204ac6f7811a808702ec36484b10a062bfc003804281e301fc07c80fb1201010e40b8661005a3d8c30f8035103e10ec2b583a8807b1b24258863b17722bfc00384490012140c066803d008600b421d403d8d9200242588aff000e0d7c045856d0b4e047c26a84450896042407881d1007a050a078c4d5088a054c0a882b51d161da40f440d78ee60fea067c0c507d5020e5ae8b5b04be2d5a03fc00d11d201fc47c88e311ea399c2eb8d7d11b901fe00688f502aa19ec3f284f315fe1b1446e86990272049c08888ed0136003c75e88f70826187c20c88e301b223bc23083b1083e3cd409880fd11ce0c34472407581ca044a026c0eb09f101263ac84f880871114024881f086a10bc1ca83df00ea185c1df804d0aa60dcc0af8449089611dc38f862b0326035c03f80e501ea00042f580d50106010c5a840838baa1f2c44d40439692010c5af407f8092111440f84d5025101d6024804d088a207c2698449090211dc40b8b2d0eca0eac32f83dd0d31012603a84d50286057c2698449088a120423b804900fe0ea45f785470b1e18ac078869a80eb00344e9804502be134c2688449090211dc04183a9074a2fbc06781af024a16e474180bd00e9020e240847716520e8c0af80450896120c05e8023010642940aa85011c220af45c74145902a297209ec90b084a243a03ac4850902112c03a406f80de140a038c3b1083a0bb40658071029611ac23883f482771b0c016412b8d923d8208bc4e107950436086832080431b3401040b3893202ca013c1650c22009a079ca1f151d023e06585db011d03ae172867901ce0b6c23440dd85e227a2061c9ab1452244a03ac0750045022600789a280cf0b6c03340198c7e0062038cd510f1e1c2c3b98aeb08ce1b72034c4f912f60d0c4be405180a22612031c11702a901464c1842512fd00be3e484f880571a04358401d89a20ff460d848e803713cc07b40119f3225d2000c14f130a0544003801100020b6c4ba400180021b4c4db802f12ca29c4488801b01da030c02e802b1a2200747f2812702220acc07589a508820bcc2bc8cb5167e2344597402b81ca185c0e9401d8002244436989b700360474017896501da34446c9801d01b9006e00086d3136e00bc4b28681026e12e453889110286030c02e80c101a6006c015865f0cca048c6888fe516720bcc2bc89be805704dc0a1802f09722444095802b1a22274c3dc402b92ca00ac573801d849a08744df401b818212e453882b31ee63d640288089003a093410e8617167e2cbc3cc8b22802300043698a71122226dc00d802f12ca0ba4008401b937e000448889b70da62a1c5388069063e006c5748cf30f1e086c549401b94e201744ec4011863a385c0348b3e800305440008011136e021400d80631c8226f403880e914d101c624e86171156275c52c87cf09c2330a031c06305b62bd2031c0e905b6290a00dcb0305022c3a008c9b70972001c008806300e221940818ebf0c4a006c09c407194e225940388ae915ee124c26f813a80e3)) (q (ReplayFast.packedGroup 6 0x13c4b14019805e010401980a1120625cc10e80ab0606098c130807f0f96036a008c041003e13e400c8010803f29c4057401980520134017804100661134016823900320ab403f805301d60c840128902803318fc05781030032219406b84b916fa007c5bd87c11652103468f808c802300bc02089b700222442026c04d00fe0ab4000862709f200bc0208033005200b411c8057120602fc4b9405780de029a026c10b0c4e13e430b804100a601343e58972809b189c27c802f01d600ca017c915008225e44dd8033151e017c03f804d004e0b6c1ac8e17005d0136020897900be01fc0198a8f137629c427c89bf09be124c16d88db0c890106019815100fe0104026805680c3031407f811880bf41a4019404d8082054403f84f301ee00cc026805f00c2009c007809901c225bc07286170259018602f87f502a201fc07980910042014c48d80251d61017e0a8906900fd01360a8807f008200cc834803302a201fc0208e71004e25643fa8f2101221bec05984f88083240c3f4891502a201fc0198041004e02440264041922a13cc07b8a45006500f65108fee8063244409e8e9a805b248c48d89291f3223ea004c00909e600b402f40098012299c004802709e600c401680b4806313cc11b800f005a252a004caff007a15242dd86170d8a0b740a8807f09da009c00485d3006202a4058806901f20104068806d00f62a5c0668061002e188c05c857509f210a404782c880db04c405488cf167a005c68980b88083349c01d40098cf61ae400481051406026a018c15100fe0b74018891101f2254c33d86c50d6e01042578a971a26140c4d4899f08323eca020c2dd0062254c488815100fe009c0208a5712e9010600b85d302a201fc48880f915fe00f42a484a51a4e25943188041135203340308623133e3b7427c40418982117a018c15100fe009c252803d0b762bfc30b86c50d560c8431687510ea637dc3c687bd0ba6193c30585750832326c00b4027808204240a8807f004e25dc48980e714ad009e08689c1004e349c0844027821a2704084815100ca13b44088093026e039c016804315fe00f436289a10222049c018809b004e32447eb8fd1191a01b454b80cd002e11243118429135a0aec63c406d81aa030c5ac877a804f00f43628031024e044457f8043005a04dc0a884ed017a01b40908fd5004e037c2f18b7b020d024e084810d138220440498042821b244c084804100ca21ec4aa4109821226f207dc0fb1cbd04260578913137204243cd87570082043417689548213126c6798108821b039c1908040821313e400b81171cc62682083c3bd1895010e01e8aff0a921b1475e80431ded019627980f7000626f2006c00d00c900a600680288077003401d4051801a0142031c00d00c5017e006805e820b003408340f5801a196a073c00d1439037e0068d4c81af003412440d1801a25aa065c00d130502e6006897c8163003448240a9801a261203dc00d12fd01e600686d280df00341894069801a251a02dc05b098e032c02d8149150a130c385846f01ad016600d80a8802f264c483806f12ba01a402c8ddd132a016400b808b1ec626344a485d30c42329a02cc0171322000c03480fd129201644c68995001e01844c54017802e265a037c017132e003405880b9016201e403d806e8163349c48380d9129201a411b8a5712d901be4c889c901d201bc74840798c8e264403c807b920e2644074801b132901e64e480e90cf6281403780bb0d86263403d8a01092613d2037c08b1409006e15686c300f1005e034801b002e294c11b8a248037006c03482f101a201bc058809d800e1a043668091013a1a5a058c00d0172006a037c069003641a44b6401b80d2006c037899101be02ac16d8adc803701a406c899101560b6c00d80b112d9006e0348e9f002f006c512801b002e03d44f08069000e034417880bf06422644012809101ce2a6207ac06902a202c206fc069016223d206cc15100fd006e03480d90036264405f8a5280371a7c00d40d980d221ec483401780d2005c0a88991017e005c0a88991147a03645278cf30f1e294c70789dd1449036653880d0802f005c51e89c900d20b9433c80d105b603ac2348eb3149d005e06f8add13de005c06c8990802f03440348e5315620bc44f7888d00d202440108adb002e039c08640df81be01a206cc3cd15150346034899501a2054448380691ce201fa034c00d12f501861da84310d8a37cc78e806908f60182016c6c5005902c606c80b101b729c427c40b181a202c452a40d993221a7c0008cf30f1e241c3ce894881a326440749077001a18bc4c8864b0d3e28f406886810da61a5c30b8bb1010a2932068c00d0d3e1b4c4c8849d1c82185c4eb85c505de2a6a058c00d0d3e26443698e410c2e22ac4ca409985e20262019c00d006501060068986804f009c02040af801a0552045c6c3011502a60068ac0814f0b6c64f409f85da0bc455680e9186d00de0af8163006d00d6006902320661a047d88e410c3e00d42c2809f142a0552044c115028501c60448b1b153601c4529408987ee0224598408b9ec619ec5fd86970a92187c00380cc80f3001c33d86971ec612e4045807881270034187408f8b161df2044c79904de3dba034c67b0d8a01a2041c30d053501f64e08089122901be0a888f480db) (ReplayFast.packedGroup 5 0x14007800b0c0e242467084f8801f03940778048801704bc0024007884e1e641a18617016d001600d807f0032003400d807f003e002c0078019004e004400382db015a127401184f9088a0b0473684ad01d2185c033891112022e24009899b000a38d41c58d0e80470064013800f0016004416d80ad09be184c54f8e16803f006c03f80ef09f20394005800f0032009c3ac80ac8017006c03f800f0032009c008800d0016039407784f90c3a1d641ac890e8017001c33d8019001604a409f801b00fe00340088027001e0b6c07f80c700c23dc430b823108320d6419187ed121d002e00f812909b2006400d807f001a0044013800f05b6001c33d80ff018e002c30b908506b20aa448780971201007e00d807f006e007c003867b0252136407f80c7019e002c842804701021a3468d859a800b003c00c8004803f007c00d807f020612342458485001e001c278811500c600e4573401f800e006c03f867b02be007c07680450286136401180ff0015008e00c802708fe001c33d801b00fe057c00f8ac509f2125c006800f0206004405680e900ce240200fc101008e034c044401b821602bc007c019004e001c27980090fd200dc00787fe8033001c33d86c30176022c001869709f2185c00c8051019600ec00d87f100fd006600386c3014a0046003867b002201fc00c80270d8602ec001869709f2384c4b94019800e1fd43258009002202ba004c009008500460a88973002200a4013401180b2001e0128027000e000453884f9003201044b9802f0066240c73085d71289001e00c804112e600940138011005e00cc03f849f003e001c27c805319e637f426f878f0f221e4c30b8e0f0b06390c6dc8453021e005c01e834308da25bc33a80c6800f00440128027003e0aac31f800717e6189c23184ab00aa012c434858700463cea00fc019006601044b9849f004a009c017904912b218dc3c285cb01f610640bb84f709f21384313896f018e031407f8d9480330094013802f008200cc016801900fe0b6c7e0804d12c500660168025004e00bc0208a7109f2007c00c402d804a009c0178041006600b400082db00fe26dc026c64100ea0f92016c025004e0044016804d002e36e430b862709f21f2c0728d3700a50136016802f0066126c216878f109e383c4ee88fe805b00bc33c804100660b6c35d8950805303a44814025804a00cc0178945202a25d2012c025005d00460178041006600440138a630022009c019802f0c5e010483b891b00f225d463984e1010a25ba012d0770065007e77f88d9121d00660178041120225647cc8962802300cc0089049005e010400c890112b2))) (q (q (ReplayFast.packedGroup 4 0x344dd86c31ec60be404580350ba616ec4d3803f002d0036487887b12a1002e0048027000a1a0409b813b026603fc09480c700661b3407a80e50c2e189c32e84f90f9626ec07b890f05e225440028681018e185c09b812901ca1f2c062879d0bae1de402d8077134e0d0435081348013001434081370016054403f84a5001204cc06280ff0252031c28083ed01ca25a430b834109f2115c3c085830dbe1f1c44340098016192c0028095001213cc07b815100fe00cc03e800d202a299c540894a801b1f64522400b801e192c056890f015e0034002800b002e0044325868100f204e2008c00509e229844db84f90aea2e2c3e887571d4a2542005c64b015e0034007890f015a398c27c861d0016258c31880fd05d228c43e287d11aa21cf43ab8cf504f60c7425f826113e9002e057800f015a398c27c84b70c9600344878005012a040c00580e5023a004c18682b701060044015818500e63302009c61d092e192c4dd809f145a32f44eb4011800a13c4323830d01ae00545bd829e801f192c057800d000a1a0404a813701d2004425b800f1922004c31686310c5e240448a8103061a0adc0718d3709e200ac2e9891111f6028c03584f900623a6c09480c1010e10645554013893a399427c8e6d13d6185c4848fa30ca1004600b80e9015e) (ReplayFast.packedGroup 3 0x3a944a5400799e61e443b58f6f01ca001a006c00309e602ba000c00b0012009c002899f000613cc057891114e2000427c8e8b0d863d8c045849312ca00d42e980711f75000e004800300ca26da001c00b0012009c0028095001a000c06c86cd0122390427c8617001e24544d180f909c63cc2007c009004e03640028011001e03742eb809d11fd0046004802701b2001404a809109f212643668e410c2e054400580f100a63cc408784e30df6257c7908908801f001400480270d9a40cc2dd8e410c2e025404884f91e16106406c800b0042037437e890911761c3c3bf860a801b002c4ce8009004e00140578a7109f2)) (q (ReplayFast.packedGroup 2 0x1e6c3ab800b00ba00040078007002e004c00880151d4a245200ac23719e61e6c3ab80dd06410046004802714e213e424988ff0022255c532894280271b0c01a401189e600240138a7109f233cc3c780050d0204dc31f8e8b0206255c5088a8d1b2e03244a685d309de0d9400e8414801f33cc3cd87571212) (ReplayFast.packedGroup 1 0x12009c000800500663a2c01d40018012009c002800309e6003453884f919e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26640 : (runProg 6 (evenMask 217) (s26640,get4 s26640 0) p26640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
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
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h26 h28 h64 h72 h78 h79 h80 h87 h90 h94 h120 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s26640 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4020 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1143 u94 94),Z5023,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2026,Z7246,Z2026,Z2026⟩,Z2856⟩,⟨⟨Z175,Z4474,Z175,Z175⟩,⟨Z1389,(R Z5522 u87 87),Z1389,Z1389⟩,⟨(R u107 Z2232 107),(R (R Z7651 u28 28) u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨(R u107 Z547 107),(R (R (R Z4772 u8 8) u72 72) u79 79),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1590,Z5763,Z1590,Z1590⟩,(R u80 Z2481 80),Z3436⟩,⟨⟨Z960,(R (R Z4862 u8 8) u72 72),Z960,Z960⟩,⟨Z1856,(R Z6490 u64 64),Z1856,Z1856⟩,Z2653,Z3715⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4068 u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1161,(R (R Z5224 u79 79) u87 87),Z1161,Z1161⟩,⟨Z2054,(R Z7424 u28 28),Z2054,Z2054⟩,Z2975⟩,⟨⟨(R u65 Z225 65),Z4550,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1412,(R Z5571 u87 87),Z1412,Z1412⟩,⟨(R u43 Z2250 43),(R (R Z7735 u28 28) u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z3232 u64 64)⟩,⟨⟨Z605,(R (R Z4791 u8 8) u72 72),Z605,Z605⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z5811 u120 120),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,(R u113 Z2514 113),Z3505⟩,⟨⟨Z1001,(R (R Z4880 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1883,(R Z6650 u64 64),Z1883,Z1883⟩,(R u49 Z2694 49),Z3793⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4200 u79 79) u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1238,(R Z5263 u79 79),Z1238,Z1238⟩,⟨(R (R Z2101 u72 72) u120 120),(R Z7467 u64 64),(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u78 Z290 78),(R Z4636 u120 120),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1468,Z5671,Z1468,Z1468⟩,⟨(R u45 Z2306 45),(R Z7759 u28 28),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3263⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R (R Z4812 u8 8) u22 22) u72 72),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1731,Z5861,Z1731,Z1731⟩,(R u113 Z2549 113),Z3575⟩,⟨⟨Z1030,(R (R Z4902 u8 8) u72 72),Z1030,Z1030⟩,⟨Z1955,Z6824,Z1955,Z1955⟩,(R (R Z2759 u22 22) u62 62),Z3831⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4258 u87 87),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u26 Z1313 26),(R Z5302 u79 79),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R Z2203 u110 110),Z7567,(R Z2203 u110 110),(R Z2203 u110 110)⟩,Z3093⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4736 u8 8) u22 22) u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1574,(R Z5728 u120 120),Z1574,Z1574⟩,⟨(R u45 Z2331 45),(R Z7816 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3351⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4843 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1782,Z6160,Z1782,Z1782⟩,(R u49 Z2591 49),Z3641⟩,⟨⟨Z1077,(R Z4970 u87 87),Z1077,Z1077⟩,⟨Z1985,(R Z7030 u64 64),Z1985,Z1985⟩,Z2827,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4030 u8 8) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1149,(R Z5038 u120 120),Z1149,Z1149⟩,⟨Z2035,(R (R Z7256 u28 28) u64 64),Z2035,Z2035⟩,Z2863⟩,⟨⟨Z187,Z4504,Z187,Z187⟩,⟨Z1393,(R Z5532 u87 87),Z1393,Z1393⟩,⟨(R u107 Z2237 107),(R Z7686 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z559 u79 79),(R (R (R Z4776 u8 8) u72 72) u79 79),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1602,Z5778,Z1602,Z1602⟩,(R u49 Z2495 49),Z3463⟩,⟨⟨(R Z983 u87 87),(R (R Z4867 u8 8) u72 72),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1866,(R Z6538 u28 28),Z1866,Z1866⟩,Z2664,Z3733⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4092,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1165,(R (R (R Z5231 u79 79) u87 87) u120 120),Z1165,Z1165⟩,⟨Z2061,(R Z7435 u94 94),Z2061,Z2061⟩,(R u126 Z2989 126)⟩,⟨⟨(R u65 Z232 65),Z4572,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1447,(R Z5580 u87 87),Z1447,Z1447⟩,⟨(R u107 Z2270 107),(R (R (R Z7740 u28 28) u64 64) u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3237⟩,⟨⟨Z611,(R (R Z4798 u8 8) u72 72),Z611,Z611⟩,⟨Z1658,Z5827,Z1658,Z1658⟩,(R u113 Z2518 113),Z3521⟩,⟨⟨Z1016,(R (R (R Z4885 u8 8) u72 72) u120 120),Z1016,Z1016⟩,⟨Z1887,(R Z6700 u64 64),Z1887,Z1887⟩,(R u113 Z2712 113),Z3800⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4212 u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1252 u72 72) u87 87) u120 120),(R (R Z5273 u79 79) u120 120),(R (R (R Z1252 u72 72) u87 87) u120 120),(R (R (R Z1252 u72 72) u87 87) u120 120)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7501,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u107 Z3045 107)⟩,⟨⟨Z300,(R Z4680 u120 120),Z300,Z300⟩,⟨Z1503,Z5697,Z1503,Z1503⟩,⟨(R u45 Z2312 45),(R (R Z7768 u28 28) u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3296⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4817 u8 8) u72 72) u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1756,Z6018,Z1756,Z1756⟩,(R u113 Z2553 113),Z3591⟩,⟨⟨Z1034,(R Z4928 u79 79),Z1034,Z1034⟩,⟨Z1964,(R Z6853 u94 94),Z1964,Z1964⟩,Z2770,Z3860⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4322 u22 22),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 Z1317 26),(R (R Z5309 u79 79) u120 120),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2213 43),(R Z7598 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3099⟩,⟨⟨(R u78 Z486 78),(R (R Z4741 u8 8) u72 72),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1578,(R Z5739 u120 120),Z1578,Z1578⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7834,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3359⟩,⟨⟨(R Z906 u22 22),(R (R Z4848 u8 8) u72 72),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u107 Z1819 107),Z6302,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2605 113),Z3671⟩,⟨⟨(R Z1094 u87 87),(R Z4998 u120 120),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R Z1993 u110 110),Z7189,(R Z1993 u110 110),(R Z1993 u110 110)⟩,(R (R Z2836 u87 87) u120 120),(R (R (R Z3982 u8 8) u72 72) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4038 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1153,(R Z5047 u120 120),Z1153,Z1153⟩,⟨Z2044,(R (R Z7264 u64 64) u94 94),Z2044,Z2044⟩,(R u113 Z2928 113)⟩,⟨⟨Z191,Z4524,Z191,Z191⟩,⟨Z1398,(R Z5537 u87 87),Z1398,Z1398⟩,⟨Z2242,(R (R Z7696 u28 28) u64 64),Z2242,Z2242⟩,(R u126 Z3189 126)⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R (R (R Z4780 u8 8) u72 72) u79 79) u120 120),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R Z1621 u79 79),(R Z5785 u120 120),(R Z1621 u79 79),(R Z1621 u79 79)⟩,(R u113 Z2506 113),Z3488⟩,⟨⟨(R Z988 u87 87),(R (R Z4871 u8 8) u72 72),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1873,(R (R Z6568 u28 28) u64 64),Z1873,Z1873⟩,(R Z2675 u120 120),Z3759⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4106 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1201,(R Z5252 u79 79),Z1201,Z1201⟩,⟨Z2077,(R (R Z7444 u28 28) u94 94),Z2077,Z2077⟩,(R u43 Z3009 43)⟩,⟨⟨Z247,Z4586,Z247,Z247⟩,⟨Z1457,Z5654,Z1457,Z1457⟩,⟨(R u107 Z2274 107),(R Z7746 u28 28),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3246⟩,⟨⟨(R u45 Z634 45),(R (R (R Z4803 u8 8) u22 22) u72 72),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u80 Z1668 80),(R Z5839 u120 120),(R u80 Z1668 80),(R u80 Z1668 80)⟩,(R u49 Z2525 49),Z3546⟩,⟨⟨Z1020,(R (R (R Z4890 u8 8) u72 72) u120 120),Z1020,Z1020⟩,⟨(R u45 Z1892 45),Z6779,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2719 113),Z3816⟩⟩,⟨⟨⟨Z88,(R Z4232 u79 79),Z88,Z88⟩,⟨Z1280,(R Z5280 u79 79),Z1280,Z1280⟩,⟨Z2176,Z7514,Z2176,Z2176⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),(R Z4696 u120 120),(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨(R Z1513 u94 94),Z5706,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2322 109),(R (R Z7781 u64 64) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R (R (R Z4821 u8 8) u72 72) u87 87),(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1771,Z6090,Z1771,Z1771⟩,(R u113 Z2557 113),Z3616⟩,⟨⟨Z1038,(R (R Z4933 u79 79) u120 120),Z1038,Z1038⟩,⟨Z1968,(R Z6950 u94 94),Z1968,Z1968⟩,(R Z2783 u120 120),Z3864⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4382 u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1327 26),Z5376,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2223 43),(R (R Z7604 u64 64) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3103⟩,⟨⟨Z500,(R (R Z4745 u8 8) u72 72),Z500,Z500⟩,⟨Z1582,Z5744,Z1582,Z1582⟩,(R u109 (R u107 Z2420 107) 109),Z3378⟩,⟨⟨(R Z931 u90 90),(R (R Z4853 u8 8) u72 72),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1833,(R Z6366 u94 94),Z1833,Z1833⟩,(R u113 Z2617 113),Z3683⟩,⟨⟨Z1127,Z5004,Z1127,Z1127⟩,⟨Z2006,(R Z7193 u94 94),Z2006,Z2006⟩,Z2841,(R (R Z4002 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4054 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1157,Z5055,Z1157,Z1157⟩,⟨Z2049,Z7400,Z2049,Z2049⟩,Z2949⟩,⟨⟨(R u1 Z195 1),(R Z4538 u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1408,(R Z5553 u87 87),Z1408,Z1408⟩,⟨(R u43 Z2246 43),Z7707,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩,⟨⟨Z599,(R (R (R Z4785 u8 8) u72 72) u87 87),Z599,Z599⟩,⟨Z1625,Z5797,Z1625,Z1625⟩,(R u113 Z2510 113),Z3496⟩,⟨⟨Z993,(R (R Z4876 u8 8) u72 72),Z993,Z993⟩,⟨Z1879,(R (R Z6599 u64 64) u94 94),Z1879,Z1879⟩,(R Z2679 u120 120),Z3763⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4118,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1219,(R Z5257 u79 79),Z1219,Z1219⟩,⟨(R Z2097 u72 72),(R Z7453 u94 94),(R Z2097 u72 72),(R Z2097 u72 72)⟩,(R u107 Z3028 107)⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R Z4608 u120 120),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R Z1462 u90 90),Z5660,(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨(R u107 Z2278 107),(R Z7754 u28 28),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3258⟩,⟨⟨(R u109 Z663 109),(R (R (R Z4807 u8 8) u22 22) u72 72),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5853 u120 120),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2529 49),Z3553⟩,⟨⟨Z1026,(R (R Z4895 u8 8) u72 72),Z1026,Z1026⟩,⟨(R u109 Z1930 109),Z6795,(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2731,Z3825⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4242 u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1302 u90 90),(R (R Z5288 u79 79) u120 120),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2180,(R Z7535 u94 94),Z2180,Z2180⟩,Z3087⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z4708,(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨(R Z1517 u94 94),Z5718,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2326 109),(R Z7791 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3322⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4838 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1778,Z6122,Z1778,Z1778⟩,(R u49 Z2577 49),Z3620⟩,⟨⟨(R Z1064 u22 22),(R Z4954 u22 22),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1976,(R Z7002 u94 94),Z1976,Z1976⟩,Z2797,Z3880⟩⟩,⟨⟨⟨Z161,(R Z4402 u87 87),Z161,Z161⟩,⟨Z1377,(R (R Z5460 u22 22) u120 120),Z1377,Z1377⟩,⟨(R u107 Z2227 107),(R Z7646 u28 28),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u43 Z519 43),(R (R Z4750 u8 8) u72 72),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1586,Z5751,Z1586,Z1586⟩,(R (R Z2459 u16 16) u64 64),Z3390⟩,⟨⟨Z941,(R (R Z4858 u8 8) u72 72),Z941,Z941⟩,⟨Z1849,Z6450,Z1849,Z1849⟩,Z2648,Z3707⟩,⟨⟨Z1134,Z5009,Z1134,Z1134⟩,⟨Z2021,Z7204,Z2021,Z2021⟩,Z2847,(R (R Z4010 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4024 u8 8) u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1145 u94 94),(R Z5025 u120 120),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2028,(R Z7247 u64 64),Z2028,Z2028⟩,Z2859⟩,⟨⟨Z176,Z4494,Z176,Z176⟩,⟨Z1390,(R Z5527 u87 87),Z1390,Z1390⟩,⟨(R u107 Z2233 107),(R (R Z7659 u64 64) u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u107 Z548 107),(R (R (R Z4773 u8 8) u72 72) u79 79),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1591,(R Z5764 u120 120),Z1591,Z1591⟩,(R Z2482 u110 110),Z3437⟩,⟨⟨Z970,(R (R Z4863 u8 8) u72 72),Z970,Z970⟩,⟨Z1858,(R Z6492 u64 64),Z1858,Z1858⟩,Z2654,Z3716⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4078,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1162,(R (R Z5225 u79 79) u87 87),Z1162,Z1162⟩,⟨Z2055,(R Z7425 u94 94),Z2055,Z2055⟩,(R u126 Z2978 126)⟩,⟨⟨(R u65 Z226 65),Z4560,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1444,(R (R Z5573 u87 87) u120 120),Z1444,Z1444⟩,⟨(R u43 Z2251 43),(R (R Z7737 u28 28) u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u80 Z608 80),(R (R Z4794 u8 8) u72 72),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R Z5813 u120 120),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,(R u113 Z2515 113),Z3506⟩,⟨⟨Z1002,(R (R Z4882 u8 8) u72 72),Z1002,Z1002⟩,⟨Z1884,(R Z6670 u64 64),Z1884,Z1884⟩,(R u49 Z2699 49),Z3794⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4206 u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1249 u87 87) u120 120),(R (R Z5264 u79 79) u120 120),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7478 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u78 Z291 78),Z4656,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1477,Z5682,Z1477,Z1477⟩,⟨(R u45 Z2309 45),(R (R Z7762 u28 28) u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u126 Z3291 126)⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R Z4814 u8 8) u72 72) u87 87),(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨Z1742,(R Z5865 u120 120),Z1742,Z1742⟩,(R u113 Z2550 113),Z3578⟩,⟨⟨Z1031,(R (R Z4922 u22 22) u79 79),Z1031,Z1031⟩,⟨Z1956,Z6834,Z1956,Z1956⟩,(R (R Z2760 u22 22) u62 62),Z3854⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4266,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u26 Z1314 26),(R (R Z5303 u79 79) u120 120),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R Z2204 u110 110),Z7580,(R Z2204 u110 110),(R Z2204 u110 110)⟩,Z3095⟩,⟨⟨Z455,(R (R (R Z4737 u8 8) u72 72) u87 87),Z455,Z455⟩,⟨Z1575,Z5731,Z1575,Z1575⟩,⟨(R u45 Z2334 45),(R Z7817 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3352⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4844 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u43 Z1789 43),(R Z6168 u64 64),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2602 113),Z3652⟩,⟨⟨(R Z1089 u87 87),Z4991,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1988,(R Z7044 u94 94),Z1988,Z1988⟩,Z2830,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4032 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1150,Z5042,Z1150,Z1150⟩,⟨Z2038,(R Z7257 u94 94),Z2038,Z2038⟩,(R Z2864 u64 64)⟩,⟨⟨(R Z188 u72 72),Z4514,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1394,(R Z5533 u87 87),Z1394,Z1394⟩,⟨(R u107 Z2239 107),(R (R Z7688 u28 28) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u109 Z3151 109)⟩,⟨⟨Z565,(R (R (R Z4777 u8 8) u72 72) u79 79),Z565,Z565⟩,⟨Z1605,Z5780,Z1605,Z1605⟩,(R u49 Z2496 49),Z3464⟩,⟨⟨(R Z984 u87 87),(R (R Z4868 u8 8) u72 72),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1867,(R Z6540 u28 28),Z1867,Z1867⟩,Z2669,Z3735⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4100,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1166,(R (R Z5234 u79 79) u87 87),Z1166,Z1166⟩,⟨Z2063,Z7436,Z2063,Z2063⟩,(R Z2996 u90 90)⟩,⟨⟨(R u65 Z233 65),(R Z4574 u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1448,(R (R Z5583 u87 87) u120 120),Z1448,Z1448⟩,⟨(R u107 Z2271 107),(R Z7742 u28 28),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3239⟩,⟨⟨Z615,(R (R (R (R Z4799 u8 8) u22 22) u72 72) u87 87),Z615,Z615⟩,⟨(R u80 Z1659 80),(R Z5828 u120 120),(R u80 Z1659 80),(R u80 Z1659 80)⟩,(R u113 Z2519 113),Z3524⟩,⟨⟨Z1017,(R (R Z4886 u8 8) u72 72),Z1017,Z1017⟩,⟨Z1888,(R Z6706 u64 64),Z1888,Z1888⟩,(R u113 Z2713 113),Z3810⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4214 u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z5276 u79 79),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7507,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3052⟩,⟨⟨Z320,Z4682,Z320,Z320⟩,⟨Z1505,(R Z5698 u120 120),Z1505,Z1505⟩,⟨(R u109 Z2319 109),(R (R Z7775 u64 64) u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3297⟩,⟨⟨(R Z749 u16 16),(R (R (R Z4818 u8 8) u72 72) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1768,(R Z6026 u64 64),Z1768,Z1768⟩,(R u113 Z2554 113),Z3613⟩,⟨⟨Z1035,(R Z4929 u79 79),Z1035,Z1035⟩,⟨Z1965,(R (R Z6855 u64 64) u94 94),Z1965,Z1965⟩,(R u126 Z2777 126),Z3861⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4326 u22 22),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u26 Z1324 26),(R Z5311 u79 79),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u43 Z2214 43),(R Z7599 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3100⟩,⟨⟨(R u78 Z492 78),(R (R Z4742 u8 8) u72 72),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1579,Z5740,Z1579,Z1579⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7836 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3372⟩,⟨⟨Z921,(R (R Z4849 u8 8) u72 72),Z921,Z921⟩,⟨(R u107 Z1827 107),(R Z6310 u28 28),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2613 113),Z3672⟩,⟨⟨Z1122,Z4999,Z1122,Z1122⟩,⟨(R Z1994 u110 110),Z7190,(R Z1994 u110 110),(R Z1994 u110 110)⟩,(R (R Z2837 u87 87) u120 120),(R (R (R Z3984 u8 8) u72 72) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4040 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1154,Z5048,Z1154,Z1154⟩,⟨Z2046,(R Z7271 u64 64),Z2046,Z2046⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z192 u72 72),Z4530,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1399,(R (R Z5538 u87 87) u120 120),Z1399,Z1399⟩,⟨(R u43 Z2243 43),(R Z7700 u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u126 Z3195 126)⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R (R Z4781 u8 8) u72 72) u79 79),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R (R Z1622 u79 79) u87 87),Z5789,(R (R Z1622 u79 79) u87 87),(R (R Z1622 u79 79) u87 87)⟩,(R u113 Z2507 113),Z3489⟩,⟨⟨Z989,(R (R (R Z4872 u8 8) u72 72) u120 120),Z989,Z989⟩,⟨Z1875,(R Z6590 u94 94),Z1875,Z1875⟩,(R Z2676 u120 120),Z3760⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4108 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1206,(R Z5253 u79 79),Z1206,Z1206⟩,⟨Z2080,(R Z7450 u28 28),Z2080,Z2080⟩,(R u43 Z3011 43)⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),Z4592,(R (R (R Z268 u8 8) u14 14) u22 22),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨Z1459,Z5657,Z1459,Z1459⟩,⟨(R u107 Z2275 107),(R (R Z7747 u28 28) u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3250⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (R Z4804 u8 8) u22 22) u72 72),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u80 Z1670 80),Z5842,(R u80 Z1670 80),(R u80 Z1670 80)⟩,(R u49 Z2526 49),Z3547⟩,⟨⟨Z1021,(R (R Z4891 u8 8) u72 72),Z1021,Z1021⟩,⟨(R u45 Z1899 45),Z6781,(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R u113 Z2720 113),Z3817⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4236 u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1292,(R (R Z5281 u79 79) u120 120),Z1292,Z1292⟩,⟨Z2177,Z7517,Z2177,Z2177⟩,(R Z3076 u28 28)⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4698,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R Z1514 u94 94),Z5709,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2323 109),(R Z7784 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3315 u120 120)⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R (R (R (R Z4822 u8 8) u72 72) u87 87) u120 120),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1772,(R Z6098 u64 64),Z1772,Z1772⟩,(R u113 Z2558 113),Z3617⟩,⟨⟨Z1039,(R Z4934 u79 79),Z1039,Z1039⟩,⟨Z1969,(R Z6962 u94 94),Z1969,Z1969⟩,Z2787,Z3866⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4388 u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u26 Z1331 26) u28 28),(R Z5378 u120 120),(R (R u26 Z1331 26) u28 28),(R (R u26 Z1331 26) u28 28)⟩,⟨(R u43 Z2224 43),Z7635,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3104⟩,⟨⟨(R u78 Z503 78),(R (R Z4746 u8 8) u72 72),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1583,Z5746,Z1583,Z1583⟩,Z2435,Z3380⟩,⟨⟨Z932,(R (R Z4854 u8 8) u72 72),Z932,Z932⟩,⟨Z1837,(R Z6398 u64 64),Z1837,Z1837⟩,Z2628,Z3684⟩,⟨⟨Z1128,Z5006,Z1128,Z1128⟩,⟨Z2017,Z7194,Z2017,Z2017⟩,Z2843,(R (R Z4004 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4056 u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1158,(R (R Z5194 u79 79) u87 87),Z1158,Z1158⟩,⟨Z2050,(R Z7402 u94 94),Z2050,Z2050⟩,(R u26 Z2956 26)⟩,⟨⟨(R u1 Z200 1),(R Z4540 u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1409,(R (R Z5555 u87 87) u120 120),Z1409,Z1409⟩,⟨(R u43 Z2247 43),(R Z7711 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩,⟨⟨(R u80 Z602 80),(R (R Z4788 u8 8) u72 72),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R (R Z1647 u28 28) u64 64),(R Z5798 u120 120),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,(R u113 Z2511 113),Z3498⟩,⟨⟨Z995,(R (R Z4877 u8 8) u72 72),Z995,Z995⟩,⟨Z1880,(R (R Z6600 u64 64) u94 94),Z1880,Z1880⟩,(R Z2680 u120 120),Z3764⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4120,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1222 u8 8) u22 22),(R Z5258 u79 79),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R (R Z2098 u72 72) u120 120),(R Z7454 u94 94),(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,(R u107 Z3031 107)⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),Z4612,(R (R (R Z273 u8 8) u14 14) u22 22),(R (R (R Z273 u8 8) u14 14) u22 22)⟩,⟨(R Z1463 u90 90),Z5662,(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨(R u45 Z2299 45),(R Z7755 u28 28),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3260⟩,⟨⟨(R u109 Z664 109),(R (R (R Z4808 u8 8) u22 22) u72 72),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5854,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2530 49),Z3564⟩,⟨⟨Z1027,(R (R Z4897 u8 8) u72 72),Z1027,Z1027⟩,⟨(R u109 Z1931 109),(R Z6797 u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2734,Z3826⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4244 u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1304 u90 90),(R Z5298 u79 79),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2197,(R Z7536 u94 94),Z2197,Z2197⟩,Z3089⟩,⟨⟨(R u65 Z434 65),(R Z4712 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1520 26),Z5719,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u109 Z2327 109),(R (R Z7793 u64 64) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3328⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4839 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1779,Z6126,Z1779,Z1779⟩,(R u49 Z2579 49),Z3633⟩,⟨⟨(R Z1065 u22 22),(R Z4955 u22 22),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1979,(R Z7006 u94 94),Z1979,Z1979⟩,Z2807,Z3881⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4404 u87 87),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1383 u28 28),(R Z5494 u22 22),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2228 107),(R Z7647 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨(R u43 Z522 43),(R (R (R Z4768 u8 8) u72 72) u79 79),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1587,Z5755,Z1587,Z1587⟩,(R (R Z2460 u16 16) u64 64),Z3432⟩,⟨⟨Z957,(R (R Z4859 u8 8) u72 72),Z957,Z957⟩,⟨Z1850,(R Z6454 u28 28),Z1850,Z1850⟩,Z2649,Z3708⟩,⟨⟨Z1137,Z5013,Z1137,Z1137⟩,⟨Z2022,(R Z7229 u94 94),Z2022,Z2022⟩,Z2850,(R (R Z4012 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4026 u8 8) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1146 u94 94),Z5026,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2029,(R (R Z7248 u28 28) u94 94),Z2029,Z2029⟩,(R Z2861 u64 64)⟩,⟨⟨Z177,Z4496,Z177,Z177⟩,⟨Z1391,(R (R Z5528 u87 87) u120 120),Z1391,Z1391⟩,⟨(R u107 Z2234 107),(R Z7666 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u107 Z554 107),(R (R (R Z4774 u8 8) u72 72) u79 79),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1592,Z5767,Z1592,Z1592⟩,(R u49 Z2490 49),Z3439⟩,⟨⟨Z971,(R (R (R Z4864 u8 8) u72 72) u120 120),Z971,Z971⟩,⟨Z1862,(R (R Z6534 u28 28) u94 94),Z1862,Z1862⟩,Z2662,Z3719⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4082,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1163,(R (R Z5226 u79 79) u87 87),Z1163,Z1163⟩,⟨Z2057,Z7429,Z2057,Z2057⟩,(R u126 Z2983 126)⟩,⟨⟨(R u65 Z227 65),Z4566,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1445,(R Z5576 u87 87),Z1445,Z1445⟩,⟨(R u43 Z2252 43),(R (R Z7738 u28 28) u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u80 Z609 80),(R (R (R Z4795 u8 8) u72 72) u120 120),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1656,Z5818,Z1656,Z1656⟩,(R u113 Z2516 113),Z3517⟩,⟨⟨Z1005,(R (R Z4883 u8 8) u72 72),Z1005,Z1005⟩,⟨Z1885,(R Z6672 u64 64),Z1885,Z1885⟩,(R u49 Z2700 49),Z3795⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4208 u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1250 u72 72) u87 87) u120 120),(R Z5265 u79 79),(R (R (R Z1250 u72 72) u87 87) u120 120),(R (R (R Z1250 u72 72) u87 87) u120 120)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7488 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u78 Z293 78),Z4674,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1489,Z5693,Z1489,Z1489⟩,⟨(R u45 Z2310 45),(R (R Z7765 u28 28) u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u126 Z3293 126)⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4815 u8 8) u72 72) u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1754,Z5867,Z1754,Z1754⟩,(R u113 Z2551 113),Z3579⟩,⟨⟨Z1032,(R Z4925 u79 79),Z1032,Z1032⟩,⟨Z1959,(R Z6849 u94 94),Z1959,Z1959⟩,(R u126 Z2768 126),Z3858⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4270,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u26 Z1315 26),(R Z5304 u79 79),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R Z2206 u110 110),Z7583,(R Z2206 u110 110),(R Z2206 u110 110)⟩,Z3096⟩,⟨⟨Z459,(R (R Z4739 u8 8) u72 72),Z459,Z459⟩,⟨Z1576,(R Z5734 u120 120),Z1576,Z1576⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7818,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3353⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4845 u8 8) u72 72) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1815 107),(R Z6230 u64 64),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2603 113),Z3654⟩,⟨⟨(R Z1090 u87 87),Z4996,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R Z1990 u110 110),(R (R Z7128 u28 28) u94 94),(R Z1990 u110 110),(R Z1990 u110 110)⟩,(R Z2834 u120 120),(R (R Z3974 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4034 u8 8) u72 72) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1151,Z5044,Z1151,Z1151⟩,⟨Z2041,(R Z7258 u94 94),Z2041,Z2041⟩,(R Z2865 u64 64)⟩,⟨⟨(R Z189 u72 72),Z4518,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1395,(R Z5534 u87 87),Z1395,Z1395⟩,⟨(R u107 Z2240 107),(R Z7694 u28 28),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u126 Z3185 126)⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R (R Z4778 u8 8) u72 72) u79 79),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1611,Z5782,Z1611,Z1611⟩,(R u49 Z2497 49),Z3465⟩,⟨⟨(R Z985 u87 87),(R (R Z4869 u8 8) u72 72),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1869,(R Z6560 u28 28),Z1869,Z1869⟩,Z2670,Z3756⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4102,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1167,(R Z5247 u79 79),Z1167,Z1167⟩,⟨Z2066,Z7442,Z2066,Z2066⟩,Z2999⟩,⟨⟨(R u65 Z237 65),Z4578,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1449,(R Z5585 u87 87),Z1449,Z1449⟩,⟨(R u107 Z2272 107),(R Z7744 u28 28),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3241⟩,⟨⟨Z618,(R (R (R Z4801 u8 8) u22 22) u72 72),Z618,Z618⟩,⟨Z1660,Z5831,Z1660,Z1660⟩,(R u113 Z2521 113),Z3525⟩,⟨⟨Z1018,(R (R Z4888 u8 8) u72 72),Z1018,Z1018⟩,⟨Z1889,(R Z6708 u64 64),Z1889,Z1889⟩,(R u113 Z2714 113),Z3811⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4216 u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1254,(R Z5277 u79 79),Z1254,Z1254⟩,⟨Z2155,(R Z7512 u28 28),Z2155,Z2155⟩,(R Z3073 u64 64)⟩,⟨⟨(R Z321 u8 8),Z4684,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1506,Z5699,Z1506,Z1506⟩,⟨(R u109 Z2320 109),(R Z7778 u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u126 Z3302 126)⟩,⟨⟨Z750,(R (R (R Z4819 u8 8) u72 72) u87 87),Z750,Z750⟩,⟨Z1769,(R Z6066 u94 94),Z1769,Z1769⟩,(R u113 Z2555 113),Z3614⟩,⟨⟨Z1036,(R Z4931 u79 79),Z1036,Z1036⟩,⟨Z1966,(R Z6868 u64 64),Z1966,Z1966⟩,(R u126 Z2778 126),Z3862⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4374 u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1325 26),(R Z5335 u87 87),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u43 Z2221 43),(R Z7601 u94 94),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3101⟩,⟨⟨(R u78 Z496 78),(R (R Z4743 u8 8) u72 72),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1580,Z5742,Z1580,Z1580⟩,(R u109 (R u107 Z2409 107) 109),Z3373⟩,⟨⟨Z922,(R (R Z4850 u8 8) u72 72),Z922,Z922⟩,⟨(R u107 Z1828 107),(R Z6346 u64 64),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2614 113),Z3675⟩,⟨⟨Z1124,Z5001,Z1124,Z1124⟩,⟨(R Z1995 u110 110),Z7191,(R Z1995 u110 110),(R Z1995 u110 110)⟩,(R (R Z2838 u87 87) u120 120),(R (R (R Z3992 u8 8) u22 22) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4046 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1155,Z5050,Z1155,Z1155⟩,⟨Z2047,(R Z7282 u64 64),Z2047,Z2047⟩,Z2942⟩,⟨⟨(R Z193 u72 72),Z4534,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1403,(R Z5546 u87 87),Z1403,Z1403⟩,⟨(R u43 Z2244 43),(R Z7703 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u126 (R Z3205 u110 110) 126)⟩,⟨⟨(R u80 Z592 80),(R (R (R Z4783 u8 8) u72 72) u79 79),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R (R Z1623 u79 79) u87 87),Z5791,(R (R Z1623 u79 79) u87 87),(R (R Z1623 u79 79) u87 87)⟩,(R u113 Z2508 113),Z3491⟩,⟨⟨Z990,(R (R Z4873 u8 8) u72 72),Z990,Z990⟩,⟨Z1876,(R (R Z6597 u64 64) u94 94),Z1876,Z1876⟩,(R Z2677 u120 120),Z3761⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4110,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1208,(R (R Z5254 u79 79) u120 120),Z1208,Z1208⟩,⟨Z2086,(R Z7451 u28 28),Z2086,Z2086⟩,(R u43 Z3015 43)⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z4600,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R Z1460 u90 90),Z5658,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2276 107),(R Z7748 u28 28),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3252⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (R Z4805 u8 8) u22 22) u72 72),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u80 Z1671 80),(R Z5843 u120 120),(R u80 Z1671 80),(R u80 Z1671 80)⟩,(R u49 Z2527 49),Z3550⟩,⟨⟨Z1022,(R (R Z4893 u8 8) u72 72),Z1022,Z1022⟩,⟨(R u109 Z1918 109),Z6788,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2725 113),Z3818⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4238 u79 79) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1293,(R Z5282 u79 79),Z1293,Z1293⟩,⟨Z2178,(R (R Z7522 u28 28) u94 94),Z2178,Z2178⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),Z4700,(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨(R Z1515 u94 94),Z5711,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2324 109),(R (R Z7786 u64 64) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3317⟩,⟨⟨(R u80 (R (R Z828 u72 72) u79 79) 80),(R (R (R Z4823 u8 8) u72 72) u87 87),(R u80 (R (R Z828 u72 72) u79 79) 80),(R u80 (R (R Z828 u72 72) u79 79) 80)⟩,⟨Z1775,(R Z6100 u64 64),Z1775,Z1775⟩,Z2575,Z3618⟩,⟨⟨Z1041,(R Z4936 u79 79),Z1041,Z1041⟩,⟨Z1970,(R (R Z6992 u28 28) u94 94),Z1970,Z1970⟩,Z2795,Z3868⟩⟩,⟨⟨⟨Z139,(R Z4392 u87 87),Z139,Z139⟩,⟨Z1360,Z5411,Z1360,Z1360⟩,⟨(R u43 Z2225 43),(R (R Z7643 u28 28) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3105⟩,⟨⟨(R Z509 u90 90),(R (R (R Z4747 u8 8) u72 72) u120 120),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1584,(R Z5747 u120 120),Z1584,Z1584⟩,(R Z2457 u16 16),Z3382⟩,⟨⟨(R Z933 u90 90),(R (R (R Z4855 u8 8) u72 72) u120 120),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1840,(R Z6414 u94 94),Z1840,Z1840⟩,Z2645,Z3686⟩,⟨⟨Z1131,Z5007,Z1131,Z1131⟩,⟨Z2018,Z7200,Z2018,Z2018⟩,Z2844,(R (R Z4006 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4062 u22 22),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1159,(R Z5203 u79 79),Z1159,Z1159⟩,⟨Z2051,Z7406,Z2051,Z2051⟩,(R u26 Z2962 26)⟩,⟨⟨(R u1 Z206 1),Z4542,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1410,(R Z5566 u87 87),Z1410,Z1410⟩,⟨(R u43 Z2248 43),(R Z7732 u64 64),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,⟨⟨(R u80 Z603 80),(R (R Z4789 u8 8) u72 72),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R Z5807 u120 120),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,(R u113 Z2512 113),Z3500⟩,⟨⟨Z996,(R (R Z4878 u8 8) u72 72),Z996,Z996⟩,⟨Z1881,Z6630,Z1881,Z1881⟩,(R u49 Z2682 49),Z3765⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4190 u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1223 u22 22),(R Z5259 u79 79),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R (R Z2099 u72 72) u120 120),(R Z7459 u94 94),(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u78 Z281 78),Z4620,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R Z1465 u90 90),Z5664,(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨(R u45 Z2300 45),(R Z7757 u28 28),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3261⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R (R (R (R Z4809 u8 8) u22 22) u72 72) u120 120),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5856,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2531 49),Z3572⟩,⟨⟨Z1028,(R (R (R Z4898 u8 8) u72 72) u120 120),Z1028,Z1028⟩,⟨Z1939,Z6801,Z1939,Z1939⟩,(R (R Z2756 u22 22) u62 62),Z3829⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4250 u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1305 u90 90),(R (R Z5299 u79 79) u120 120),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2201,(R (R Z7538 u64 64) u94 94),Z2201,Z2201⟩,Z3090⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4734 u8 8) u72 72) u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1572,(R Z5721 u120 120),Z1572,Z1572⟩,⟨(R (R u109 Z2328 109) u110 110),(R (R Z7795 u64 64) u94 94),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3337⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4840 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1780,(R Z6134 u94 94),Z1780,Z1780⟩,(R u49 Z2588 49),Z3635⟩,⟨⟨(R Z1067 u22 22),(R Z4960 u22 22),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1981,(R Z7007 u94 94),Z1981,Z1981⟩,Z2809,Z3883⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4410 u87 87),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1387,(R Z5500 u22 22),Z1387,Z1387⟩,⟨(R u107 Z2229 107),(R Z7648 u28 28),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨(R u43 Z531 43),(R (R (R (R Z4769 u8 8) u22 22) u72 72) u79 79),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1588,Z5760,Z1588,Z1588⟩,(R u80 Z2479 80),Z3433⟩,⟨⟨Z958,(R (R Z4860 u8 8) u72 72),Z958,Z958⟩,⟨Z1851,(R Z6456 u28 28),Z1851,Z1851⟩,Z2650,Z3712⟩,⟨⟨Z1140,Z5018,Z1140,Z1140⟩,⟨Z2023,(R Z7238 u28 28),Z2023,Z2023⟩,Z2852,(R (R Z4016 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4028 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1147 u94 94),Z5031,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2032,(R Z7255 u28 28),Z2032,Z2032⟩,(R Z2862 u64 64)⟩,⟨⟨Z182,Z4502,Z182,Z182⟩,⟨Z1392,(R Z5531 u87 87),Z1392,Z1392⟩,⟨(R u107 Z2235 107),(R Z7677 u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u107 Z558 107),(R (R (R Z4775 u8 8) u72 72) u79 79),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1599,(R Z5775 u120 120),Z1599,Z1599⟩,(R u49 Z2491 49),Z3460⟩,⟨⟨Z982,(R (R Z4865 u8 8) u72 72),Z982,Z982⟩,⟨Z1864,(R Z6537 u28 28),Z1864,Z1864⟩,Z2663,Z3722⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4088,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1164,(R (R Z5230 u79 79) u87 87),Z1164,Z1164⟩,⟨Z2060,(R Z7434 u28 28),Z2060,Z2060⟩,(R u126 Z2984 126)⟩,⟨⟨(R u65 Z231 65),Z4570,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1446,(R (R Z5577 u87 87) u120 120),Z1446,Z1446⟩,⟨(R u107 Z2269 107),(R (R Z7739 u28 28) u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u80 Z610 80),(R (R Z4796 u8 8) u72 72),(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R u80 Z1657 80),(R Z5819 u120 120),(R u80 Z1657 80),(R u80 Z1657 80)⟩,(R u113 Z2517 113),Z3519⟩,⟨⟨Z1008,(R (R Z4884 u8 8) u72 72),Z1008,Z1008⟩,⟨Z1886,(R Z6686 u64 64),Z1886,Z1886⟩,(R u113 Z2708 113),Z3799⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4210 u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1251 u72 72) u87 87) u120 120),(R Z5272 u79 79),(R (R (R Z1251 u72 72) u87 87) u120 120),(R (R (R Z1251 u72 72) u87 87) u120 120)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7490,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u107 Z3044 107)⟩,⟨⟨(R Z296 u72 72),(R Z4678 u120 120),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1492,Z5695,Z1492,Z1492⟩,⟨(R u45 Z2311 45),(R (R Z7767 u28 28) u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u126 Z3294 126)⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4816 u8 8) u72 72) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1755,(R Z5994 u94 94),Z1755,Z1755⟩,(R u113 Z2552 113),Z3589⟩,⟨⟨Z1033,(R Z4926 u79 79),Z1033,Z1033⟩,⟨Z1962,(R Z6852 u94 94),Z1962,Z1962⟩,(R u126 Z2769 126),Z3859⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4314 u22 22) u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u26 Z1316 26),(R Z5306 u79 79),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2212 43),(R (R Z7588 u28 28) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3098⟩,⟨⟨(R u26 Z475 26),(R (R Z4740 u8 8) u72 72),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1577,Z5738,Z1577,Z1577⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7826 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3357⟩,⟨⟨Z883,(R (R Z4846 u8 8) u72 72),Z883,Z883⟩,⟨(R u107 Z1818 107),(R Z6232 u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2604 113),Z3656⟩,⟨⟨(R Z1091 u87 87),Z4997,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R Z1991 u110 110),(R (R Z7144 u64 64) u94 94),(R Z1991 u110 110),(R Z1991 u110 110)⟩,(R (R Z2835 u87 87) u120 120),(R (R Z3976 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4036 u8 8) u72 72) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1152,Z5046,Z1152,Z1152⟩,⟨Z2043,(R Z7263 u94 94),Z2043,Z2043⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z190 u72 72),Z4522,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1397,(R Z5536 u87 87),Z1397,Z1397⟩,⟨(R u107 Z2241 107),(R Z7695 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u126 Z3186 126)⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R (R Z4779 u8 8) u72 72) u79 79),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R (R Z1619 u79 79) u87 87),(R Z5783 u120 120),(R (R Z1619 u79 79) u87 87),(R (R Z1619 u79 79) u87 87)⟩,(R u49 Z2505 49),Z3467⟩,⟨⟨Z986,(R (R Z4870 u8 8) u72 72),Z986,Z986⟩,⟨Z1870,(R (R Z6566 u28 28) u64 64),Z1870,Z1870⟩,Z2674,Z3758⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4104,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1168,(R Z5248 u79 79),Z1168,Z1168⟩,⟨Z2076,(R Z7443 u64 64),Z2076,Z2076⟩,(R u43 Z3005 43)⟩,⟨⟨(R u65 Z239 65),Z4580,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1456,Z5653,Z1456,Z1456⟩,⟨(R u107 Z2273 107),(R Z7745 u28 28),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3244⟩,⟨⟨(R u45 Z631 45),(R (R (R Z4802 u8 8) u22 22) u72 72),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u80 Z1661 80),(R Z5834 u120 120),(R u80 Z1661 80),(R u80 Z1661 80)⟩,(R u49 Z2523 49),Z3545⟩,⟨⟨Z1019,(R (R Z4889 u8 8) u72 72),Z1019,Z1019⟩,⟨Z1890,(R Z6722 u94 94),Z1890,Z1890⟩,(R u113 Z2718 113),Z3813⟩⟩,⟨⟨⟨Z87,(R Z4220 u79 79),Z87,Z87⟩,⟨(R u26 Z1255 26),(R Z5279 u79 79),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2175,(R Z7513 u94 94),Z2175,Z2175⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R Z323 u8 8),Z4692,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1507,Z5701,Z1507,Z1507⟩,⟨(R u109 Z2321 109),(R Z7779 u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R (R (R Z4820 u8 8) u72 72) u87 87),(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1770,Z6074,Z1770,Z1770⟩,(R u113 Z2556 113),Z3615⟩,⟨⟨Z1037,(R Z4932 u79 79),Z1037,Z1037⟩,⟨Z1967,(R Z6877 u64 64),Z1967,Z1967⟩,(R u126 Z2780 126),Z3863⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4378 u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u26 Z1326 26),Z5358,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u43 Z2222 43),(R Z7602 u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3102⟩,⟨⟨(R u78 Z498 78),(R (R Z4744 u8 8) u72 72),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1581,(R Z5743 u120 120),Z1581,Z1581⟩,(R u109 (R u107 Z2419 107) 109),Z3375⟩,⟨⟨(R Z930 u90 90),(R (R Z4851 u8 8) u72 72),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u107 Z1830 107),(R Z6348 u64 64),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u113 Z2616 113),Z3680⟩,⟨⟨Z1125,Z5003,Z1125,Z1125⟩,⟨Z1996,(R Z7192 u28 28),Z1996,Z1996⟩,(R Z2839 u87 87),(R (R (R Z3996 u8 8) u72 72) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4048 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1156,(R Z5053 u120 120),Z1156,Z1156⟩,⟨Z2048,Z7399,Z2048,Z2048⟩,Z2946⟩,⟨⟨Z194,Z4536,Z194,Z194⟩,⟨Z1407,(R Z5550 u87 87),Z1407,Z1407⟩,⟨(R u43 Z2245 43),(R (R Z7704 u64 64) u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩,⟨⟨(R u80 Z597 80),(R (R (R Z4784 u8 8) u22 22) u72 72),(R u80 Z597 80),(R u80 Z597 80)⟩,⟨(R (R Z1624 u79 79) u87 87),(R Z5792 u120 120),(R (R Z1624 u79 79) u87 87),(R (R Z1624 u79 79) u87 87)⟩,(R u113 Z2509 113),Z3495⟩,⟨⟨Z992,(R (R Z4875 u8 8) u72 72),Z992,Z992⟩,⟨Z1877,(R (R Z6598 u64 64) u94 94),Z1877,Z1877⟩,Z2678,Z3762⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4112,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1210,(R Z5255 u79 79),Z1210,Z1210⟩,⟨(R Z2096 u120 120),(R (R Z7452 u28 28) u64 64),(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R u43 Z3018 43)⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),Z4604,(R (R (R Z271 u8 8) u14 14) u22 22),(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨(R Z1461 u90 90),(R Z5659 u120 120),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u107 Z2277 107),(R (R Z7753 u28 28) u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3255⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (R Z4806 u8 8) u22 22) u72 72),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R Z1673 u94 94),Z5846,(R Z1673 u94 94),(R Z1673 u94 94)⟩,(R u49 Z2528 49),Z3551⟩,⟨⟨Z1025,(R (R (R Z4894 u8 8) u72 72) u120 120),Z1025,Z1025⟩,⟨(R u109 Z1925 109),Z6794,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2726 113),Z3821⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4240 u79 79) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1301 u90 90),(R Z5287 u79 79),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2179,(R Z7533 u94 94),Z2179,Z2179⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),Z4706,(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨(R Z1516 u94 94),(R Z5713 u120 120),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2325 109),(R (R Z7790 u64 64) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3318⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4825 u8 8) u72 72) u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1777,Z6110,Z1777,Z1777⟩,(R u49 Z2576 49),Z3619⟩,⟨⟨(R Z1063 u22 22),(R (R Z4952 u22 22) u87 87),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1975,(R (R Z7000 u28 28) u64 64),Z1975,Z1975⟩,Z2796,Z3875⟩⟩,⟨⟨⟨Z141,(R Z4400 u87 87),Z141,Z141⟩,⟨Z1374,(R Z5459 u22 22),Z1374,Z1374⟩,⟨(R u107 Z2226 107),(R Z7644 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u45 Z3117 45)⟩,⟨⟨Z512,(R (R Z4748 u8 8) u72 72),Z512,Z512⟩,⟨Z1585,(R Z5749 u120 120),Z1585,Z1585⟩,(R (R Z2458 u16 16) u64 64),Z3388⟩,⟨⟨(R Z934 u90 90),(R (R Z4856 u8 8) u72 72),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1847,(R Z6446 u64 64),Z1847,Z1847⟩,Z2646,Z3688⟩,⟨⟨Z1133,(R Z5008 u120 120),Z1133,Z1133⟩,⟨Z2020,(R Z7201 u64 64),Z2020,Z2020⟩,Z2846,(R (R Z4008 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4064 u22 22),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1160,(R (R Z5223 u79 79) u87 87),Z1160,Z1160⟩,⟨Z2052,Z7412,Z2052,Z2052⟩,(R u126 Z2973 126)⟩,⟨⟨(R u65 Z221 65),Z4544,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1411,(R Z5567 u87 87),Z1411,Z1411⟩,⟨(R u43 Z2249 43),(R (R Z7733 u28 28) u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3211⟩,⟨⟨(R u80 Z604 80),(R (R Z4790 u8 8) u72 72),(R u80 Z604 80),(R u80 Z604 80)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5808,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,(R u113 Z2513 113),Z3501⟩,⟨⟨Z999,(R (R (R Z4879 u8 8) u72 72) u120 120),Z999,Z999⟩,⟨Z1882,Z6638,Z1882,Z1882⟩,(R u49 Z2688 49),Z3769⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4198 u79 79) u87 87),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1224 u8 8) u22 22),(R Z5262 u79 79),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R (R Z2100 u72 72) u120 120),(R (R Z7460 u64 64) u94 94),(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u78 Z282 78),Z4632,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1466,Z5666,Z1466,Z1466⟩,⟨(R u45 Z2301 45),(R (R Z7758 u28 28) u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3262⟩,⟨⟨(R u80 (R u78 Z699 78) 80),(R (R (R Z4810 u8 8) u22 22) u72 72),(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5859 u120 120),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2532 49),Z3574⟩,⟨⟨Z1029,(R (R (R Z4900 u8 8) u72 72) u120 120),Z1029,Z1029⟩,⟨Z1943,(R Z6809 u94 94),Z1943,Z1943⟩,(R Z2757 u22 22),Z3830⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4252 u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u26 Z1312 26),(R Z5300 u79 79),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R Z2202 u110 110),Z7541,(R Z2202 u110 110),(R Z2202 u110 110)⟩,Z3091⟩,⟨⟨(R u65 Z446 65),(R (R Z4735 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1573,Z5727,Z1573,Z1573⟩,⟨(R u45 Z2330 45),(R (R Z7796 u64 64) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3339⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4841 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1781,Z6158,Z1781,Z1781⟩,(R u49 Z2590 49),Z3639⟩,⟨⟨Z1076,(R Z4961 u22 22),Z1076,Z1076⟩,⟨Z1982,(R (R Z7008 u64 64) u94 94),Z1982,Z1982⟩,Z2810,Z3884⟩⟩,⟨⟨⟨Z165,(R Z4412 u87 87),Z165,Z165⟩,⟨Z1388,(R Z5502 u22 22),Z1388,Z1388⟩,⟨(R u107 Z2230 107),(R Z7650 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨(R u107 Z542 107),(R (R (R (R Z4770 u8 8) u72 72) u79 79) u87 87),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1589,Z5762,Z1589,Z1589⟩,(R u80 Z2480 80),Z3434⟩,⟨⟨Z959,(R (R Z4861 u8 8) u72 72),Z959,Z959⟩,⟨Z1853,(R Z6458 u94 94),Z1853,Z1853⟩,Z2651,Z3713⟩,⟨⟨(R Z1142 u94 94),Z5022,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2025,(R Z7239 u94 94),Z2025,Z2025⟩,Z2853,(R (R Z4018 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26640 ok26640)
