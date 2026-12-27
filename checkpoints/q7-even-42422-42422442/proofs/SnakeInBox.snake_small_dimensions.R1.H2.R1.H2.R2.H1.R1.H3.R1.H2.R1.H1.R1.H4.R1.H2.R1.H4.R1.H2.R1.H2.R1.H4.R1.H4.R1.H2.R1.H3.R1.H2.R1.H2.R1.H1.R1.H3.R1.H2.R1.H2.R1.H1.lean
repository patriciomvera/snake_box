import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s38746 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309861) (lf 666607517010395144) (lf 57349)) (node (lf 10551960982613777367054) (lf 1144021519816441908) (lf 9002803831672416895012) (lf 10551960982613777367054)) (node (lf 103916399665325) (lf 900818886352863260) (lf 103916399665325) (lf 103916399665325)) (node (lf 15101305045) (lf 954863182198341686) (lf 15101305045) (lf 15101305045))) (node (node (lf 79791760605864921497911300) (lf 3490127) (lf 6493893502061884063756) (lf 79791760605864921497911300)) (node (lf 26940786663433) (lf 79167521783824) (lf 9002812845468741419056) (lf 26940786663433)) (node (lf 13893181639) (lf 900806791724908574) (lf 13893181639) (lf 13893181639)) (node (lf 9003074085041038983332) (lf 122606285029384) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 87420906365067) (lf 89619861569552) (lf 6567788565847425204238) (lf 87420906365067)) (node (lf 61026184060971) (lf 7822320286348798918672) (lf 61026184060971) (lf 61026184060971)) (node (lf 8707854107422429315212) (lf 1008905279020367912) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911055) (lf 122606553661476) (lf 16040911055) (lf 16040911055))) (node (node (lf 117108257235077) (lf 109964249595932) (lf 1044925284241702948) (lf 117108257235077)) (node (lf 1387172460461588500) (lf 837753097870065688) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1827033) (lf 98960341893166) (lf 1827033) (lf 1827033)) (node (lf 140204578824383) (lf 122607358312496) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1597579) (lf 3522863) (lf 6567779555349635563528) (lf 1597579)) (node (lf 123705863905425) (lf 918841538850160698) (lf 9003074047650059616292) (lf 123705863905425)) (node (lf 69823350956079) (lf 918836583665713180) (lf 69823350956079) (lf 69823350956079)) (node (lf 123709958095064) (lf 954865381221597242) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 1006739467) (lf 3440987) (lf 87970326118412) (lf 1006739467)) (node (lf 102815948431499) (lf 711647910256951312) (lf 1098975073886928944) (lf 102815948431499)) (node (lf 110514274869385) (lf 9371765731446508404766) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870068535266164902) (lf 1044957718224109576) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 44531361898509) (lf 954852740864573456) (lf 8560145012202737745934) (lf 44531361898509)) (node (lf 61027123585039) (lf 83567178907672) (lf 61027123585039) (lf 61027123585039)) (node (lf 1071978770998018190) (lf 927851479636181032) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16443662515) (lf 134155385176180) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282175639) (lf 878304192522305566) (lf 103365502828586) (lf 12282175639)) (node (lf 134702859460773) (lf 7822347312344609701912) (lf 134702859460773) (lf 134702859460773)) (node (lf 5973385289) (lf 116553870213166) (lf 5973385289) (lf 5973385289)) (node (lf 3318163) (lf 129756533588076) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 3391803) (lf 6494019600652427411464) (lf 10000343173)) (node (lf 29140078370853) (lf 139648916504640) (lf 1062952877293404198) (lf 29140078370853)) (node (lf 105015844192414) (lf 927853678659469340) (lf 105015844192414) (lf 105015844192414)) (node (lf 1925351) (lf 927853678659469376) (lf 1925351) (lf 1925351))) (node (node (lf 15944059559947) (lf 3342697) (lf 8707628891700623392780) (lf 15944059559947)) (node (lf 59926672416781) (lf 6715389541134645952528) (lf 107764756643908) (lf 59926672416781)) (node (lf 15772262603) (lf 7822338308443889827870) (lf 15772262603) (lf 15772262603)) (node (lf 7449960491) (lf 950363984375562252) (lf 7449960491) (lf 7449960491))) (node (node (lf 88520417992841) (lf 878301993096364056) (lf 7231862348601457147924) (lf 88520417992841)) (node (lf 11215908654132681343016) (lf 8264852997332330070040) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 942163) (lf 954857684640055340) (lf 942163) (lf 942163)) (node (lf 2023667) (lf 116011094556710) (lf 2023667) (lf 2023667))) (node (node (lf 10805780631) (lf 109962102112296) (lf 107764757299268) (lf 10805780631)) (node (lf 12282290327) (lf 954849988058529820) (lf 12282290327) (lf 12282290327)) (node (lf 1007709) (lf 6863008549512073887796) (lf 1007709) (lf 1007709)) (node (lf 3293455) (lf 1099005866588143720) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11208302727) (lf 3342661) (lf 103363220471816) (lf 11208302727)) (node (lf 1368103) (lf 1008922875703066708) (lf 8560090984400371990570) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 918821190502776862) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 9371954905720602493000) (lf 7852630117) (lf 7852630117))) (node (node (lf 774698310208405636) (lf 3219847) (lf 882782498147827724) (lf 774698310208405636)) (node (lf 103915728511117) (lf 9371756716550672252944) (lf 9003083092232709718120) (lf 103915728511117)) (node (lf 100344827939109294114947140) (lf 954857684640038952) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726061) (lf 1004407180038225934) (lf 15906726061) (lf 15906726061))) (node (node (lf 12013723795) (lf 89620801110044) (lf 855787293226024980) (lf 12013723795)) (node (lf 133602810945683) (lf 83567179055128) (lf 133602810945683) (lf 133602810945683)) (node (lf 134704470204565) (lf 900814488306450476) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056315) (lf 116009885892650) (lf 2056315) (lf 2056315))) (node (node (lf 10671579275) (lf 102265520603182) (lf 7010510435711887654948) (lf 10671579275)) (node (lf 105016045559979) (lf 94562295316508) (lf 105016045559979) (lf 105016045559979)) (node (lf 1728667) (lf 9371846808334429126708) (lf 1728667) (lf 1728667)) (node (lf 3375389) (lf 6272532570977943535624) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326247) (lf 747685508200841224) (lf 77978150488493595035746308)) (node (lf 88521357582479) (lf 900827140072210486) (lf 855787294299766820) (lf 88521357582479)) (node (lf 12685099180) (lf 1008905279020367900) (lf 12685099180) (lf 12685099180)) (node (lf 1826911) (lf 9371846809433940754486) (lf 1826911) (lf 1826911))) (node (node (lf 84122371432583) (lf 3342673) (lf 720657313635139596) (lf 84122371432583)) (node (lf 57727649128485) (lf 837748699420655632) (lf 1044938479454978096) (lf 57727649128485)) (node (lf 13893165191) (lf 6715425577628246376478) (lf 13893165191) (lf 13893165191)) (node (lf 7047274535) (lf 950352988990685192) (lf 7047274535) (lf 7047274535))) (node (node (lf 113810124972175) (lf 89619861667856) (lf 846770197963816974) (lf 113810124972175)) (node (lf 34637904994319) (lf 7822338300747308433424) (lf 34637904994319) (lf 34637904994319)) (node (lf 61028331806735) (lf 1008906378532012072) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040960177) (lf 116010289201200) (lf 16040960177) (lf 16040960177))) (node (node (lf 954846693886673028) (lf 113262784528412) (lf 765703206855852070) (lf 954846693886673028)) (node (lf 16443154611) (lf 900803493190172696) (lf 16443154611) (lf 16443154611)) (node (lf 1728711) (lf 837769590141796398) (lf 1728711) (lf 1728711)) (node (lf 1148555359906676926) (lf 122608164421682) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1089541) (lf 3309873) (lf 8560027915313891016712) (lf 1089541)) (node (lf 123156108132496) (lf 1008913531397734458) (lf 7010555472807673069606) (lf 123156108132496)) (node (lf 69823216705591) (lf 1144016568389681180) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709958062240) (lf 7822338323837052616762) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 5033517067) (lf 3375457) (lf 6272631652368769122316) (lf 5033517067)) (node (lf 1053936882281627786) (lf 9371657637358869921808) (lf 1044938479589195826) (lf 1053936882281627786)) (node (lf 128106595131529) (lf 7600896314765679738910) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282128667113555558440) (lf 1004380791624548364) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 26939175837705) (lf 1144021517400522768) (lf 792721505279934484) (lf 26939175837705)) (node (lf 1450033) (lf 954846689523630104) (lf 1450033) (lf 1450033)) (node (lf 44535523155985) (lf 1008918473160097832) (lf 44535523155985) (lf 44535523155985)) (node (lf 2007157) (lf 1004399484933111844) (lf 2007157) (lf 2007157))) (node (node (lf 12282224791) (lf 918841536971112478) (lf 801737501433020464) (lf 12282224791)) (node (lf 1499191) (lf 9371900836136794882072) (lf 1499191) (lf 1499191)) (node (lf 5973286937) (lf 927851479636181038) (lf 5973286937) (lf 5973286937)) (node (lf 3547567) (lf 134155385405556) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074117765) (lf 3375425) (lf 8781415865796572561416) (lf 11074117765)) (node (lf 88255274378863047984037892) (lf 954873085252239432) (lf 8707718977986822127654) (lf 88255274378863047984037892)) (node (lf 139650796011678) (lf 954876376337989660) (lf 139650796011678) (lf 139650796011678)) (node (lf 1990891) (lf 954876376337989696) (lf 1990891) (lf 1990891))) (node (node (lf 42334217707533) (lf 3342701) (lf 8560081960708442816524) (lf 42334217707533)) (node (lf 103915728511147) (lf 79169132544016) (lf 127555966140496) (lf 103915728511147)) (node (lf 8634004080183119200394) (lf 9371873817837565493278) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726091) (lf 1062972117002059788) (lf 15906726091) (lf 15906726091))) (node (node (lf 97316510998665) (lf 83567380529176) (lf 846767999343181844) (lf 97316510998665)) (node (lf 11879678096) (lf 954846689523728408) (lf 11879678096) (lf 11879678096)) (node (lf 1990867) (lf 810742495222071340) (lf 1990867) (lf 1990867)) (node (lf 17114783987) (lf 1044951123167608870) (lf 17114783987) (lf 17114783987))) (node (node (lf 10268876937) (lf 123158389325864) (lf 130854501482606) (lf 10268876937)) (node (lf 135802505322663) (lf 3087335452) (lf 135802505322663) (lf 135802505322663)) (node (lf 614427) (lf 8264961099116549947444) (lf 614427) (lf 614427)) (node (lf 3457297) (lf 5239505895649074839560) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355835527) (lf 3424585) (lf 1098981672299167752) (lf 13355835527)) (node (lf 88859811120685952419553314) (lf 1144037461594194016) (lf 1044938479052324906) (lf 88859811120685952419553314)) (node (lf 125907840344261) (lf 1144001175226744862) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564517) (lf 9371900864724097204300) (lf 7852564517) (lf 7852564517))) (node (node (lf 918828891447050372) (lf 3441021) (lf 846758103335731214) (lf 918828891447050372)) (node (lf 130304812884133) (lf 9371765723749927010320) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114897932) (lf 100059182383144) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906480301) (lf 122606285127700) (lf 15906480301) (lf 15906480301))) (node (node (lf 46730922074131) (lf 107213926793244) (lf 1062952876085444628) (lf 46730922074131)) (node (lf 6863008549520194945170) (lf 1143997876691910680) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9002984002601856041108) (lf 1008900880973955116) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114816755) (lf 1062965521945559082) (lf 17114816755) (lf 17114816755))) (node (node (lf 837756402512576650) (lf 13086752814) (lf 9002758795676143108132) (lf 837756402512576650)) (node (lf 103916399648923) (lf 100059182383132) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956932425629850) (lf 7822347327737772490804) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3490077) (lf 7010402333927667777544) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335429) (lf 3244331) (lf 103364831543304) (lf 1335429)) (node (lf 8191075032088930599054) (lf 954863187500105782) (lf 1062952877159186468) (lf 8191075032088930599054)) (node (lf 35738356244535) (lf 900819985864507420) (lf 35738356244535) (lf 35738356244535)) (node (lf 778271) (lf 7822347328837284118582) (lf 778271) (lf 778271))) (node (node (lf 110511187435657) (lf 3473749) (lf 666609716033650700) (lf 110511187435657)) (node (lf 1400875) (lf 927820693310242832) (lf 7231979457584931782704) (lf 1400875)) (node (lf 44535120437257) (lf 7527082316872943042590) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577798375) (lf 1004400582565707784) (lf 16577798375) (lf 16577798375))) (node (node (lf 7600770206283894702214) (lf 878301992559493136) (lf 846774596010393614) (lf 7600770206283894702214)) (node (lf 25841409253391) (lf 9371900831738748370960) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644900102929432590) (lf 1144016568389681192) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 130857723297968) (lf 14966816928) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 954862087250813060) (lf 123156241842204) (lf 855775199403425830) (lf 954862087250813060)) (node (lf 134702322573461) (lf 1008889885857677336) (lf 134702322573461) (lf 134702322573461)) (node (lf 2023647) (lf 1144014369366392878) (lf 2023647) (lf 2023647)) (node (lf 8523620417) (lf 1062972119552196658) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 4630585349) (lf 3424565) (lf 6567788562548890320904) (lf 4630585349)) (node (lf 319523) (lf 112161125400640) (lf 846774597621006374) (lf 319523)) (node (lf 34638307647519) (lf 116553870213148) (lf 34638307647519) (lf 34638307647519)) (node (lf 876647) (lf 8265096210403906191418) (lf 876647) (lf 876647))) (node (node (lf 13624254603) (lf 3490145) (lf 8707601870102859120652) (lf 13624254603)) (node (lf 26941055131685) (lf 79169132494864) (lf 8560172053591711318066) (lf 26941055131685)) (node (lf 1044945627757707400) (lf 900806791725056030) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15638257865) (lf 950349690724188172) (lf 15638257865) (lf 15638257865))) (node (node (lf 10035244958226898321416) (lf 878288798956634136) (lf 882793497827508244) (lf 10035244958226898321416)) (node (lf 35737416622121) (lf 6346391613663047041048) (lf 35737416622121) (lf 35737416622121)) (node (lf 53331750395977) (lf 1008922871206674472) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443662517) (lf 122606553006116) (lf 16443662517) (lf 16443662517))) (node (node (lf 1261021641035644936) (lf 1008895937332641822) (lf 96767761317936) (lf 1261021641035644936)) (node (lf 11437512784544503578646) (lf 86864505847836) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14564368537) (lf 954875276826345518) (lf 14564368537) (lf 14564368537)) (node (lf 3326217) (lf 1071979319612260414) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221798021) (lf 3506497) (lf 8560081958509419560968) (lf 13221798021)) (node (lf 125906229502117) (lf 927853686511222860) (lf 1098969576328790054) (lf 125906229502117)) (node (lf 565315) (lf 1144030862041055260) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 1144030862041055296) (lf 1990819) (lf 1990819))) (node (node (lf 81000834017446539126980612) (lf 3342703) (lf 855787292689154060) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 1008885487811018768) (lf 1071984267280367720) (lf 95119232770189)) (node (lf 59928551710789) (lf 94561087356968) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943787) (lf 1004392886386851854) (lf 16040943787) (lf 16040943787))) (node (node (lf 792713258540826760) (lf 918823944382414872) (lf 9002758786880050085908) (lf 792713258540826760)) (node (lf 92484965266054652776169490) (lf 6641602569237720039448) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 102762974726248130400632900) (lf 6863008545114027376684) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577781943) (lf 1004399485335765034) (lf 16577781943) (lf 16577781943))) (node (node (lf 14563942553) (lf 878301994438541356) (lf 127554087092304) (lf 14563942553)) (node (lf 1499289) (lf 112155286634524) (lf 1499289) (lf 1499289)) (node (lf 1810643) (lf 900818886352961588) (lf 1810643) (lf 1810643)) (node (lf 3277077) (lf 6493884492663606050824) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1122313) (lf 3375437) (lf 882780299124572168) (lf 1122313)) (node (lf 100066766635142) (lf 684626311284719632) (lf 9002866885365735079978) (lf 100066766635142)) (node (lf 8412670172896167502018) (lf 774706001621647390) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241477) (lf 9371954909019137376334) (lf 15638241477) (lf 15638241477))) (node (node (lf 25840603766799) (lf 3408255) (lf 792721504877281294) (lf 25840603766799)) (node (lf 8707709976289488486564) (lf 9371783738148436525072) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306960629957) (lf 116553870065704) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826438094895) (lf 122608164175892) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 46730922074117) (lf 107214597963804) (lf 9003074038853966594068) (lf 46730922074117)) (node (lf 8929061901273685835922) (lf 7600869289869380583448) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 729111) (lf 8265042159511796252716) (lf 729111) (lf 729111)) (node (lf 16846250171) (lf 1098994318964588586) (lf 16846250171) (lf 16846250171))) (node (node (lf 1279072873654468628) (lf 123156241842222) (lf 8707628904894762926116) (lf 1279072873654468628)) (node (lf 105015911211163) (lf 112155286683676) (lf 105015911211163) (lf 105015911211163)) (node (lf 794717) (lf 9371954894725486215220) (lf 794717) (lf 794717)) (node (lf 3440927) (lf 6051198663690790535176) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335431) (lf 3359023) (lf 1062937482117349384) (lf 1335431)) (node (lf 8191210140077751713934) (lf 1144021519950659638) (lf 8560172045895129923620) (lf 8191210140077751713934)) (node (lf 35738356211759) (lf 1008906378532012060) (lf 35738356211759) (lf 35738356211759)) (node (lf 1826975) (lf 9371954895824997842998) (lf 1826975) (lf 1826975))) (node (node (lf 900803497552822404) (lf 3424599) (lf 792721504743063564) (lf 900803497552822404)) (node (lf 90068884532267570048622626) (lf 711647908646338576) (lf 882802289357127728) (lf 90068884532267570048622626)) (node (lf 99135164195684672269221896) (lf 9371756724247253647390) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911047) (lf 1004407179635572744) (lf 16040911047) (lf 16040911047))) (node (node (lf 927828394254614662) (lf 107212047908880) (lf 1044938477173276686) (lf 927828394254614662)) (node (lf 61026049810447) (lf 774702701744455704) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405532684431) (lf 116553870213160) (lf 131405532684431) (lf 131405532684431)) (node (lf 15839592624) (lf 127558315409512) (lf 15839592624) (lf 15839592624))) (node (node (lf 3691241495) (lf 107212987236382) (lf 1071947981517602854) (lf 3691241495)) (node (lf 12148056213) (lf 9371846792941266337816) (lf 12148056213) (lf 12148056213)) (node (lf 2023575) (lf 1144016568389681198) (lf 2023575) (lf 2023575)) (node (lf 3187075) (lf 14161510480) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483200005) (lf 3408183) (lf 747672310303211528) (lf 2483200005)) (node (lf 1368227) (lf 116559171977280) (lf 855787294433984550) (lf 1368227)) (node (lf 105015911309471) (lf 927851479636181020) (lf 105015911309471) (lf 105015911309471)) (node (lf 1925349) (lf 927851479636181056) (lf 1925349) (lf 1925349))) (node (node (lf 11476885643) (lf 3178857) (lf 8560036924712169029644) (lf 11476885643)) (node (lf 59926403964965) (lf 954842291477217296) (lf 1044939579771912254) (lf 59926403964965)) (node (lf 1663051) (lf 1008893184392560670) (lf 1663051) (lf 1663051)) (node (lf 1908937) (lf 1004396184787566604) (lf 1908937) (lf 1908937))) (node (node (lf 10035389090457605734408) (lf 89620398587928) (lf 1098966279941685268) (lf 10035389090457605734408)) (node (lf 26941055115281) (lf 711652308303462424) (lf 26941055115281) (lf 26941055115281)) (node (lf 12396576851988690042896) (lf 819749693805674540) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1103514964915290292) (lf 950352991003951142) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1261056275853246472) (lf 107213926793256) (lf 103366039699506) (lf 1261056275853246472)) (node (lf 12282388631) (lf 86865713807388) (lf 12282388631) (lf 12282388631)) (node (lf 1777865) (lf 1144027563506122798) (lf 1777865) (lf 1777865)) (node (lf 3293453) (lf 1062972120760156228) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2617319431) (lf 3195205) (lf 8560090965708674318344) (lf 2617319431)) (node (lf 1026919682631049378) (lf 1144026468625399884) (lf 8560081977201117233194) (lf 1026919682631049378)) (node (lf 1630403) (lf 810734797835272222) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 9371864833728054919240) (lf 7315726437) (lf 7315726437))) (node (node (lf 95117487743115) (lf 3309941) (lf 1062952875548573708) (lf 95117487743115)) (node (lf 130303739125901) (lf 7527082309176361648144) (lf 9003083069142965534782) (lf 130303739125901)) (node (lf 44535388872717) (lf 94562295316520) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 1004399483456716814) (lf 1941613) (lf 1941613))) (node (node (lf 3422724115) (lf 954870333587488792) (lf 7231916391796985692180) (lf 3422724115)) (node (lf 102816619602099) (lf 8264916047727113371672) (lf 102816619602099) (lf 102816619602099)) (node (lf 134704738771093) (lf 9371765739143089799212) (lf 134704738771093) (lf 134704738771093)) (node (lf 2007273) (lf 950363986388828202) (lf 2007273) (lf 2007273))) (node (node (lf 1946378259) (lf 1008900885470511148) (lf 6272640672762163413028) (lf 1946378259)) (node (lf 34638576115755) (lf 139646432772124) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056415) (lf 1008905279020466228) (lf 2056415) (lf 2056415)) (node (lf 3424537) (lf 5460875831733246869512) (lf 3424537) (lf 3424537)))) (node (node (node (lf 40134926016521) (lf 3359055) (lf 1098953083654373384) (lf 40134926016521)) (node (lf 1035927981061849222) (lf 7822104113566684741648) (lf 9003083058147849257002) (lf 1035927981061849222)) (node (lf 8412670172895966150788) (lf 810734797835321374) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676901) (lf 1004380791356112904) (lf 15906676901) (lf 15906676901))) (node (node (lf 43433863536647) (lf 3539327) (lf 1044923084010487822) (lf 43433863536647)) (node (lf 8707709976289488437388) (lf 954842291477413904) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062970472097464516) (lf 900818886352863272) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13503584176538181550126) (lf 1062972117538930708) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 83418980840614172431630340) (lf 10939269148) (lf 801730904363253796) (lf 83418980840614172431630340)) (node (lf 64324987412501) (lf 819738699360550936) (lf 64324987412501) (lf 64324987412501)) (node (lf 581655) (lf 8265096202707324796972) (lf 581655) (lf 581655)) (node (lf 1711434936395595868) (lf 122608164405296) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 34636696838159) (lf 107214463828020) (lf 792723699739787300) (lf 34636696838159)) (node (lf 9224227824150620029082) (lf 139646432821276) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6241820701) (lf 9371783759039157452854) (lf 6241820701) (lf 6241820701)) (node (lf 3178789) (lf 6567707497755597504520) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 90117) (lf 3326245) (lf 8707529810309797806088) (lf 90117)) (node (lf 86441664369572064459407374) (lf 878304194132918326) (lf 846774597486788644) (lf 86441664369572064459407374)) (node (lf 103916332548268) (lf 918833285130780700) (lf 103916332548268) (lf 103916332548268)) (node (lf 15101305037) (lf 1008906378532094006) (lf 15101305037) (lf 15101305037))) (node (node (lf 79791760605869319544422404) (lf 3539279) (lf 846754804666581004) (lf 79791760605869319544422404)) (node (lf 57727649128487) (lf 79167924437008) (lf 855787295105073200) (lf 57727649128487)) (node (lf 15503794375) (lf 954849988058660894) (lf 15503794375) (lf 15503794375)) (node (lf 1892455) (lf 950349690455752712) (lf 1892455) (lf 1892455))) (node (node (lf 113809185431691) (lf 79169333723152) (lf 846767998940528654) (lf 113809185431691)) (node (lf 34637904994343) (lf 8265042144118633463824) (lf 34637904994343) (lf 34637904994343)) (node (lf 1062970472097415308) (lf 1144013269854748712) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 17114718415) (lf 122606687879206) (lf 17114718415) (lf 17114718415))) (node (node (lf 117110136316053) (lf 112161125400604) (lf 1062939682751217700) (lf 117110136316053)) (node (lf 12685058227) (lf 7822257240352062128152) (lf 12685058227) (lf 12685058227)) (node (lf 1777863) (lf 918833285130780718) (lf 1777863) (lf 1777863)) (node (lf 140204310388927) (lf 1044957720908464176) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1335443) (lf 3178801) (lf 846766899026231304) (lf 1335443)) (node (lf 88521290481808) (lf 927848738104918074) (lf 846770199574429734) (lf 88521290481808)) (node (lf 69823350956063) (lf 927843783054671900) (lf 69823350956063) (lf 69823350956063)) (node (lf 1013431976714764448) (lf 1008908577555349562) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 2885787659) (lf 3490139) (lf 1044923083876270092) (lf 2885787659)) (node (lf 129205167038635) (lf 7379409277394614468624) (lf 9003056039848619868208) (lf 129205167038635)) (node (lf 128106595147913) (lf 837756396404949022) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 1062972116733624328) (lf 1908841) (lf 1908841))) (node (node (lf 26939175854089) (lf 954870333050617872) (lf 8781505941087655018510) (lf 26939175854089)) (node (lf 91277957943850287122169894) (lf 900803493189877784) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8781650092016033906830) (lf 954873077803057192) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880243) (lf 1004393987374891044) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671546515) (lf 89620801388574) (lf 882798996190953514) (lf 10671546515)) (node (lf 134702859460757) (lf 8265069170114444247064) (lf 134702859460757) (lf 134702859460757)) (node (lf 5973385241) (lf 123151745286190) (lf 5973385241) (lf 5973385241)) (node (lf 3326211) (lf 129757338894444) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074084997) (lf 3440955) (lf 846770197561163784) (lf 11074084997)) (node (lf 55528894308389) (lf 139651063988288) (lf 1071960076548161574) (lf 55528894308389)) (node (lf 139650796044470) (lf 954875276826345500) (lf 139650796044470) (lf 139650796044470)) (node (lf 1990887) (lf 954875276826345536) (lf 1990887) (lf 1990887))) (node (node (lf 15944059559941) (lf 3178861) (lf 846773496364531724) (lf 15944059559941)) (node (lf 59926403915789) (lf 774698305040252944) (lf 1044942878306795588) (lf 59926403915789)) (node (lf 13758980235) (lf 9371864810638310735902) (lf 13758980235) (lf 13758980235)) (node (lf 7181262891) (lf 1004407179904008204) (lf 7181262891) (lf 7181262891))) (node (node (lf 97316511015049) (lf 878304192119652376) (lf 8560027921910960783380) (lf 97316511015049)) (node (lf 11215841098488869093392) (lf 9371657641756916432920) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 679955) (lf 1008900880973807660) (lf 679955) (lf 679955)) (node (lf 2089207) (lf 122608164323366) (lf 2089207) (lf 2089207))) (node (node (lf 10268893321) (lf 109964249595944) (lf 12617777232) (lf 10268893321)) (node (lf 16577388711) (lf 1008893184392282140) (lf 16577388711) (lf 16577388711)) (node (lf 761883) (lf 819754092523339828) (lf 761883) (lf 761883)) (node (lf 3326223) (lf 1099005867393450088) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13355786375) (lf 3293511) (lf 1044938476770623496) (lf 13355786375)) (node (lf 30239724216359) (lf 1008922877850550356) (lf 855787294702420010) (lf 30239724216359)) (node (lf 97926681115941660810297348) (lf 927828389891735582) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 7822347340931912024140) (lf 7315693637) (lf 7315693637))) (node (node (lf 918813498284261508) (lf 3375485) (lf 9003056020057410568204) (lf 918813498284261508)) (node (lf 130304812916909) (lf 819734301314039824) (lf 130304812916909) (lf 130304812916909)) (node (lf 100344237589254090412032012) (lf 1008900880973791272) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307900154029) (lf 122605076611086) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12013756563) (lf 107212987154460) (lf 882808890990297108) (lf 12013756563)) (node (lf 102816619585683) (lf 927825091356901400) (lf 102816619585683) (lf 102816619585683)) (node (lf 9003002018649834406084) (lf 918828887084367916) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1040507) (lf 122606955659306) (lf 1040507) (lf 1040507))) (node (node (lf 12550660251) (lf 102259078152238) (lf 747687703466000420) (lf 12550660251)) (node (lf 105016045559963) (lf 1008900880973791260) (lf 105016045559963) (lf 105016045559963)) (node (lf 2056395) (lf 7822338320538517733428) (lf 2056395) (lf 2056395)) (node (lf 3391773) (lf 6493893499862860808200) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1106053) (lf 3457321) (lf 765699906710355976) (lf 1106053)) (node (lf 105014166282391) (lf 918841538581725238) (lf 882808892064038948) (lf 105014166282391)) (node (lf 103916332548268) (lf 1144013269854748700) (lf 103916332548268) (lf 103916332548268)) (node (lf 794719) (lf 7822338321638029361206) (lf 794719) (lf 794719))) (node (node (lf 110511187370119) (lf 3375445) (lf 6124985642184786214924) (lf 110511187370119)) (node (lf 57727112224777) (lf 79169132396560) (lf 1062952877964492848) (lf 57727112224777)) (node (lf 8486430125394151096454) (lf 6862999530218191224862) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927751) (lf 1004396184519131144) (lf 7449927751) (lf 7449927751))) (node (node (lf 113810124955787) (lf 107212047712272) (lf 8560054940210190172174) (lf 113810124955787)) (node (lf 61027123601455) (lf 9371864802941729341456) (lf 61027123601455) (lf 61027123601455)) (node (lf 100949364644900102929465414) (lf 1144014369366392872) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040927409) (lf 122607358967856) (lf 16040927409) (lf 16040927409))) (node (node (lf 954862087250813074) (lf 116559171977244) (lf 792724804620124198) (lf 954862087250813074)) (node (lf 134702859460787) (lf 918817891968090136) (lf 134702859460787) (lf 134702859460787)) (node (lf 2023635) (lf 100059853537326) (lf 2023635) (lf 2023635)) (node (lf 1148553160883421374) (lf 1004407182454145074) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 872488965) (lf 3162419) (lf 9002749773083725561864) (lf 872488965)) (node (lf 1008894837821472912) (lf 1144021520219095098) (lf 7231916401692590342182) (lf 1008894837821472912)) (node (lf 34638576082975) (lf 109955995140124) (lf 34638576082975) (lf 34638576082975)) (node (lf 843877) (lf 9371864826031473524794) (lf 843877) (lf 843877))) (node (node (lf 9597722763) (lf 3408225) (lf 6493992581253686394892) (lf 9597722763)) (node (lf 8633913990596238000266) (lf 774698303698042896) (lf 1062952878098710578) (lf 8633913990596238000266)) (node (lf 128107668906121) (lf 7822257243650597011486) (lf 128107668906121) (lf 128107668906121)) (node (lf 1621353597059530792) (lf 1004384090159480844) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 44531361882121) (lf 89620398440472) (lf 801728704534691860) (lf 44531361882121)) (node (lf 26941189365801) (lf 1008889885857382424) (lf 26941189365801) (lf 26941189365801)) (node (lf 53331750412361) (lf 1144026463994478632) (lf 53331750412361) (lf 53331750412361)) (node (lf 7852433461) (lf 116011094540324) (lf 7852433461) (lf 7852433461))) (node (node (lf 12282159239) (lf 927848736225869854) (lf 103365905481776) (lf 12282159239)) (node (lf 34638307680295) (lf 9371954879332323426328) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101272277) (lf 1008916274136809518) (lf 15101272277) (lf 15101272277)) (node (lf 3178761) (lf 122608297836606) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221601413) (lf 3408193) (lf 846773496096096264) (lf 13221601413)) (node (lf 88255274414891845003001860) (lf 1008916278633300040) (lf 9002866883166711824422) (lf 88255274414891845003001860)) (node (lf 1144019321196298398) (lf 1008919572671741980) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1925315) (lf 1008919572671742016) (lf 1925315) (lf 1925315))) (node (node (lf 42334217805837) (lf 3162479) (lf 8707655913298387664908) (lf 42334217805837)) (node (lf 97318390292621) (lf 918813493921431568) (lf 129754989428816) (lf 97318390292621)) (node (lf 1679437) (lf 8265096195010743402526) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 1071979316256817164) (lf 15906726059) (lf 15906726059))) (node (node (lf 97317584773261) (lf 107212584779800) (lf 7231871355800711905300) (lf 97317584773261)) (node (lf 1466419) (lf 1008889885857480728) (lf 1466419) (lf 1466419)) (node (lf 1728659) (lf 7527082324569524437036) (lf 1728659) (lf 1728659)) (node (lf 16577880247) (lf 1044957720237375526) (lf 16577880247) (lf 16577880247))) (node (node (lf 14563877013) (lf 139651063988264) (lf 134153036365940) (lf 14563877013)) (node (lf 9076653868811560468630) (lf 98959536488476) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007643) (lf 9371765743541136310324) (lf 1007643) (lf 1007643)) (node (lf 3490065) (lf 5460866824533992112136) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208417415) (lf 3457353) (lf 855758701360300040) (lf 11208417415)) (node (lf 88859811084653856798556166) (lf 1144037463741677664) (lf 1062952877561839658) (lf 88859811084653856798556166)) (node (lf 125908377215173) (lf 774706000413687838) (lf 125908377215173) (lf 125908377215173)) (node (lf 6778560549) (lf 9371954907919625748556) (lf 6778560549) (lf 6778560549))) (node (node (lf 918828891648401540) (lf 3506557) (lf 666610815545278478) (lf 918828891648401540)) (node (lf 130303739076749) (lf 837748699823554576) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871749) (lf 102258474074152) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307497500845) (lf 950352989795991572) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 46731190509587) (lf 13086605340) (lf 1071960075340202004) (lf 46731190509587)) (node (lf 8929061901273753084066) (lf 6862999526919656341528) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9003002017000365523092) (lf 1144008871808335916) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114816747) (lf 1062972119015325738) (lf 17114816747) (lf 17114816747))) (node (node (lf 15944730714125) (lf 109964249595950) (lf 6494019616045590200356) (lf 15944730714125)) (node (lf 138001394393267) (lf 102258474074140) (lf 138001394393267) (lf 138001394393267)) (node (lf 1810525) (lf 8265069185507607035956) (lf 1810525) (lf 1810525)) (node (lf 3522845) (lf 7231763262812585050120) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597573) (lf 3309867) (lf 882793497022201864) (lf 1597573)) (node (lf 8191210140627843104918) (lf 954870335600754742) (lf 1071960076413943844) (lf 8191210140627843104918)) (node (lf 35738356244527) (lf 918834384642424860) (lf 35738356244527) (lf 35738356244527)) (node (lf 1843423) (lf 8265069186607118663734) (lf 1843423) (lf 1843423))) (node (node (lf 684626317392527492) (lf 3490133) (lf 738678309214519308) (lf 684626317392527492)) (node (lf 32438747504683) (lf 954842291477118992) (lf 855780691592855600) (lf 32438747504683)) (node (lf 57729259970569) (lf 7600869293167915466782) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 103363220496392) (lf 15638257863) (lf 15638257863))) (node (node (lf 927820697673220230) (lf 878304191582781456) (lf 855787292823371790) (lf 927820697673220230)) (node (lf 61026049810471) (lf 9371954874934276915216) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644899552838074382) (lf 109955995140136) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 130857723297968) (lf 122608298491966) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 1237015) (lf 123151745310748) (lf 91270203179046) (lf 1237015)) (node (lf 12685058213) (lf 1143997876692058136) (lf 12685058213) (lf 12685058213)) (node (lf 1826967) (lf 102258876825646) (lf 1826967) (lf 1826967)) (node (lf 794689) (lf 122608298721342) (lf 794689) (lf 794689)))) (node (node (node (lf 1409392645) (lf 3506485) (lf 846767998537875464) (lf 1409392645)) (node (lf 352291) (lf 112163272884288) (lf 801731998506172454) (lf 352291)) (node (lf 69823216672815) (lf 123151745286172) (lf 69823216672815) (lf 69823216672815)) (node (lf 942183) (lf 9371900854828492554298) (lf 942183) (lf 942183))) (node (node (lf 10403045515) (lf 3514795) (lf 6494001588452941152268) (lf 10403045515)) (node (lf 26941055131661) (lf 900799095143464976) (lf 1044932977064804402) (lf 26941055131661)) (node (lf 8560262138234951729288) (lf 918821190502973470) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257865) (lf 1004392886252634124) (lf 15638257865) (lf 15638257865))) (node (node (lf 10035389073414974177288) (lf 89620398538776) (lf 87970862989332) (lf 10035389073414974177288)) (node (lf 26941189333009) (lf 711652307095502872) (lf 26941189333009) (lf 26941189333009)) (node (lf 44535388905489) (lf 1144030862041055272) (lf 44535388905489) (lf 44535388905489)) (node (lf 16443547861) (lf 1044951123033391140) (lf 16443547861) (lf 16443547861))) (node (node (lf 10330573011789929414664) (lf 1008913529518686238) (lf 1044931881311469616) (lf 10330573011789929414664)) (node (lf 11437512784544503480342) (lf 810734797835190300) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15101272265) (lf 1008918473160097838) (lf 15101272265) (lf 15101272265)) (node (lf 3178765) (lf 1098994320306765886) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7231862348606289805445) (lf 3522881) (lf 8781442887394336833544) (lf 7231862348606289805445)) (node (lf 125905692565637) (lf 954875282128011340) (lf 9003056034351061729318) (lf 125905692565637)) (node (lf 581699) (lf 1144037459110920220) (lf 581699) (lf 581699)) (node (lf 1597603) (lf 1144037459110920256) (lf 1597603) (lf 1597603))) (node (node (lf 81000834017453136398098442) (lf 3482023) (lf 882808890453426188) (lf 81000834017453136398098442)) (node (lf 130303739125925) (lf 1143993478645399568) (lf 1071986466303623276) (lf 130303739125925)) (node (lf 42336231399437) (lf 810742494416699432) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846250155) (lf 1004393985898496014) (lf 16846250155) (lf 16846250155))) (node (node (lf 792721505079378060) (lf 918841536568459288) (lf 846770198366470164) (lf 792721505079378060)) (node (lf 92487031301390908245950482) (lf 6862963498122637312024) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102762089264516544363790356) (lf 819749694476828716) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2023669) (lf 950357389318963242) (lf 2023669) (lf 2023669))) (node (node (lf 14563877001) (lf 94568939257900) (lf 129753110380624) (lf 14563877001)) (node (lf 1482905) (lf 113254932480028) (lf 1482905) (lf 1482905)) (node (lf 1810635) (lf 918833285130879028) (lf 1810635) (lf 1810635)) (node (lf 3293461) (lf 846753704886501384) (lf 3293461) (lf 3293461)))) (node (node (node (lf 22541129293831) (lf 3391821) (lf 1044909887320621064) (lf 22541129293831)) (node (lf 126456052375714) (lf 6715299469142098378768) (lf 8560172049193664806954) (lf 126456052375714)) (node (lf 7822338331541218279556) (lf 7822194193255813709854) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241445) (lf 9371954912317672259668) (lf 15638241445) (lf 15638241445))) (node (node (lf 43432789811215) (lf 3441023) (lf 801728704132038670) (lf 43432789811215)) (node (lf 8707655931444491223180) (lf 900799095143661584) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121509793800333) (lf 123151745138728) (lf 121509793800333) (lf 121509793800333)) (node (lf 13503584176538450182190) (lf 1004407180440879124) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 46732801155093) (lf 102265520603164) (lf 747687708834709540) (lf 46732801155093)) (node (lf 1482805) (lf 8264952076524132401176) (lf 1482805) (lf 1482805)) (node (lf 680007) (lf 9371846803936382615596) (lf 680007) (lf 680007)) (node (lf 1144052310303654074) (lf 1099000916034355242) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 1279072873654468620) (lf 123158389325870) (lf 6567833613938326896676) (lf 1279072873654468620)) (node (lf 138001528610987) (lf 113254932529180) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510321693) (lf 837769590544482358) (lf 6510321693) (lf 6510321693)) (node (lf 3473695) (lf 6124985639985762959368) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597575) (lf 3440943) (lf 1098966279136378888) (lf 1597575)) (node (lf 88521357598865) (lf 102265520652346) (lf 1044925280483409956) (lf 88521357598865)) (node (lf 35738356211743) (lf 1144014369366392860) (lf 35738356211743) (lf 35738356211743)) (node (lf 1843297) (lf 900822184887844922) (lf 1843297) (lf 1843297))) (node (node (lf 900803498022609030) (lf 3473751) (lf 103364831576076) (lf 900803498022609030)) (node (lf 90068884478223274941366282) (lf 711647909048991760) (lf 8560172052492199690288) (lf 90068884478223274941366282)) (node (lf 99135754527527676485877768) (lf 6863008537417445982238) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040911015) (lf 116007604191240) (lf 16040911015) (lf 16040911015))) (node (node (lf 1187857) (lf 900827137522073616) (lf 1062952875682791438) (lf 1187857)) (node (lf 34637770711055) (lf 83565970948120) (lf 34637770711055) (lf 34637770711055)) (node (lf 1071978770998051014) (lf 123151745286184) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7852679219) (lf 129756533358700) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268893331) (lf 107212987285534) (lf 1098969579281874982) (lf 10268893331)) (node (lf 16443154597) (lf 7822338305145354944536) (lf 16443154597) (lf 16443154597)) (node (lf 9076798002143725928598) (lf 109955995140142) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3195139) (lf 14966816848) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630683653) (lf 3424567) (lf 8560036922513145774088) (lf 4630683653)) (node (lf 1400995) (lf 116561319460928) (lf 882808892198256678) (lf 1400995)) (node (lf 140200551866551) (lf 954873077803057180) (lf 140200551866551) (lf 140200551866551)) (node (lf 1990885) (lf 954873077803057216) (lf 1990885) (lf 1990885))) (node (node (lf 13624500363) (lf 3211625) (lf 6494019602851450667020) (lf 13624500363)) (node (lf 59926403964941) (lf 1008885487810969616) (lf 1062953978281427006) (lf 59926403964941)) (node (lf 5302231115) (lf 1144001175226941470) (lf 5302231115) (lf 5302231115)) (node (lf 1925227) (lf 1004399483322499084) (lf 1925227) (lf 1925227))) (node (node (lf 79724190736521) (lf 107212584632344) (lf 6125057704176870785044) (lf 79724190736521)) (node (lf 35737416605713) (lf 7526983234382605828120) (lf 35737416605713) (lf 35737416605713)) (node (lf 12396644407632502259728) (lf 837764092583591980) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023543) (lf 1004396186532397094) (lf 2023543) (lf 2023543))) (node (node (lf 88520954929301) (lf 107214866432040) (lf 855781796473192498) (lf 88520954929301)) (node (lf 16577388723) (lf 900806791724777500) (lf 16577388723) (lf 16577388723)) (node (lf 14564270233) (lf 1008922871206674478) (lf 14564270233) (lf 14564270233)) (node (lf 3326221) (lf 127558314950736) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2617368583) (lf 3227973) (lf 9002812823478508863496) (lf 2617368583)) (node (lf 1026915284114751620) (lf 954876383787122766) (lf 8707655929791062081578) (lf 1026915284114751620)) (node (lf 1663171) (lf 837756396002148382) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 8265069196502723313736) (lf 7852597349) (lf 7852597349))) (node (node (lf 95117487743109) (lf 3252619) (lf 1071960074803331084) (lf 95117487743109)) (node (lf 103915728511141) (lf 7600869285471334072336) (lf 8707908145663846449220) (lf 103915728511141)) (node (lf 59929625501773) (lf 900814488306286632) (lf 59929625501773) (lf 59929625501773)) (node (lf 7315497005) (lf 1004400582968360974) (lf 7315497005) (lf 7315497005))) (node (node (lf 82814444134824463330082835) (lf 1008895936929988632) (lf 9002803822876323872788) (lf 82814444134824463330082835)) (node (lf 133602945179827) (lf 9371720692151699734552) (lf 133602945179827) (lf 133602945179827)) (node (lf 134705007206597) (lf 837764092986343468) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007257) (lf 1004407181917274154) (lf 2007257) (lf 2007257))) (node (node (lf 3959660571) (lf 1008913530458210348) (lf 6494001601647080685604) (lf 3959660571)) (node (lf 11585104751532957909018) (lf 94561087356956) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1826971) (lf 1144013269854847028) (lf 1826971) (lf 1826971)) (node (lf 3473689) (lf 720654014831771656) (lf 3473689) (lf 3473689)))) (node (node (node (lf 40134926082057) (lf 3408207) (lf 9003056017858387312648) (lf 40134926082057)) (node (lf 26940786663461) (lf 8264825971336519286800) (lf 7231925414389403238448) (lf 26940786663461)) (node (lf 1630279) (lf 819741997224280094) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 950340894362599432) (lf 16443547845) (lf 16443547845))) (node (node (lf 43433863667727) (lf 3244417) (lf 1071944681774759950) (lf 43433863667727)) (node (lf 26941189349415) (lf 1008885487811166224) (lf 26941189349415) (lf 26941189349415)) (node (lf 990904631520952460) (lf 918833285130780712) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114718443) (lf 90170691575844) (lf 17114718443) (lf 17114718443))) (node (node (lf 83418980840616371656237060) (lf 4496818204) (lf 103365100175396) (lf 83418980840616371656237060)) (node (lf 64324987297813) (lf 7379517368183718068248) (lf 64324987297813) (lf 64324987297813)) (node (lf 974871) (lf 9371900847131911159852) (lf 974871) (lf 974871)) (node (lf 2089087) (lf 1004407182319927344) (lf 2089087) (lf 2089087))) (node (node (lf 10551960965571011592206) (lf 927848737702264884) (lf 8560081973902582349860) (lf 10551960965571011592206)) (node (lf 9224227824150619963546) (lf 819754091852234780) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 761933) (lf 900819985864589366) (lf 761933) (lf 761933)) (node (lf 3195173) (lf 846758102933078024) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 155653) (lf 3162407) (lf 9002677715489687502856) (lf 155653)) (node (lf 88521357615247) (lf 100066497396790) (lf 8560090981101837107236) (lf 88521357615247)) (node (lf 103916332548268) (lf 927840484519739420) (lf 103916332548268) (lf 103916332548268)) (node (lf 14832804045) (lf 1144014369366474806) (lf 14832804045) (lf 14832804045))) (node (node (lf 79791760605869320014209030) (lf 3211601) (lf 639588118269378572) (lf 79791760605869320014209030)) (node (lf 57727112241161) (lf 810727101253779472) (lf 882808892869345328) (lf 57727112241161)) (node (lf 13490512007) (lf 1008893184392413214) (lf 13490512007) (lf 13490512007)) (node (lf 7449944167) (lf 1004392885984198664) (lf 7449944167) (lf 7449944167))) (node (node (lf 87420906365063) (lf 107212047613968) (lf 7010510423617259749390) (lf 87420906365063)) (node (lf 26941189316623) (lf 9371846788543219826704) (lf 26941189316623) (lf 26941189316623)) (node (lf 1695823) (lf 837769590141796392) (lf 1695823) (lf 1695823)) (node (lf 1144045712696983758) (lf 116009886548010) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 117110136283269) (lf 112163272884252) (lf 1071946882005975076) (lf 117110136283269)) (node (lf 12148170917) (lf 8264979098121896673304) (lf 12148170917) (lf 12148170917)) (node (lf 2023641) (lf 954862082686615598) (lf 2023641) (lf 2023641)) (node (lf 1148555360443678942) (lf 1062972119417978928) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1597587) (lf 3211569) (lf 7010501413119470108680) (lf 1597587)) (node (lf 1008894837821472912) (lf 954870335869190202) (lf 8560054953404329705510) (lf 1008894837821472912)) (node (lf 34638576148527) (lf 954865381221548060) (lf 34638576148527) (lf 34638576148527)) (node (lf 1013431976714764448) (lf 1144016568389730362) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 2885804043) (lf 3539291) (lf 1071944681640542220) (lf 2885804043)) (node (lf 837764100167843978) (lf 7822131135164449013776) (lf 9003083061446384140336) (lf 837764100167843978)) (node (lf 128107668906181) (lf 7379535385880762466334) (lf 128107668906181) (lf 128107668906181)) (node (lf 1621353597059760200) (lf 1071979315988381704) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 44531361898505) (lf 1008895936393117712) (lf 738678309751390228) (lf 44531361898505)) (node (lf 91277957943850287122169870) (lf 918817891967795224) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523156041) (lf 1008916274136809512) (lf 44535523156041) (lf 44535523156041)) (node (lf 16846315699) (lf 950352990869733412) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282159251) (lf 107212987432990) (lf 1044928582776586282) (lf 12282159251)) (node (lf 134702322458773) (lf 9371873814539030609944) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288969) (lf 139646432968750) (lf 6510288969) (lf 6510288969)) (node (lf 3350935) (lf 130856850522222) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3506491) (lf 7010528434717234380808) (lf 13221568645)) (node (lf 88253503491431971867082756) (lf 918844288233209928) (lf 1098981674312433702) (lf 88253503491431971867082756)) (node (lf 1144019321196298398) (lf 1008918473160097820) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1892547) (lf 1008918473160097856) (lf 1892547) (lf 1892547))) (node (node (lf 24740957921293) (lf 3244397) (lf 7010555458514021908492) (lf 24740957921293)) (node (lf 11068532859376786292748) (lf 9371720687753653223440) (lf 1062957276816310340) (lf 11068532859376786292748)) (node (lf 15772278987) (lf 7822347315643144585246) (lf 15772278987) (lf 15772278987)) (node (lf 16040960235) (lf 1004410478438940684) (lf 16040960235) (lf 16040960235))) (node (node (lf 97317584773263) (lf 83567178965016) (lf 8707601874500905631764) (lf 97317584773263)) (node (lf 11215908654132547092496) (lf 774702701744554008) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1745107) (lf 1144008871808188460) (lf 1745107) (lf 1745107)) (node (lf 2023655) (lf 1004407181648838694) (lf 2023655) (lf 2023655))) (node (node (lf 88520954912905) (lf 112163272884264) (lf 127555966599272) (lf 88520954912905)) (node (lf 105015642841255) (lf 1144001175226662940) (lf 105015642841255) (lf 105015642841255)) (node (lf 778267) (lf 7527091336166825705524) (lf 778267) (lf 778267)) (node (lf 3375377) (lf 1071986468652433516) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10134610055) (lf 3375433) (lf 1062952875280138248) (lf 10134610055)) (node (lf 30239724199943) (lf 1144030866671910996) (lf 882808892466692138) (lf 30239724199943)) (node (lf 97926681115943859833552900) (lf 954849988058611742) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 8265069198701746569292) (lf 7315693605) (lf 7315693605))) (node (node (lf 7527046280383705464964) (lf 3391869) (lf 720657313769357326) (lf 7527046280383705464964)) (node (lf 130304007577741) (lf 7822239221555506102288) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827885064449117683724) (lf 1144008871808172072) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906676941) (lf 1062972117136277518) (lf 15906676941) (lf 15906676941))) (node (node (lf 7748434236364146507923) (lf 10939072540) (lf 103364025778196) (lf 7748434236364146507923)) (node (lf 133603213631667) (lf 954846689523777560) (lf 133603213631667) (lf 133603213631667)) (node (lf 8117540287063797563540) (lf 927836086473326636) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1007675) (lf 1044951123436044330) (lf 1007675) (lf 1007675))) (node (node (lf 12550627475) (lf 107214866432046) (lf 8560036937906308562980) (lf 12550627475)) (node (lf 138001528627387) (lf 1144008871808172060) (lf 138001528627387) (lf 138001528627387)) (node (lf 1663131) (lf 8265060178308352278580) (lf 1663131) (lf 1663131)) (node (lf 3440925) (lf 6567680476157833232392) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1138821) (lf 3162411) (lf 792721504474628104) (lf 1138821)) (node (lf 105014166282383) (lf 927841589735833654) (lf 103365099520036) (lf 105014166282383)) (node (lf 12685050028) (lf 837769590141796380) (lf 12685050028) (lf 12685050028)) (node (lf 778319) (lf 8265060179407863906358) (lf 778319) (lf 778319))) (node (node (lf 84122371432581) (lf 3391829) (lf 846758103201513484) (lf 84122371432581)) (node (lf 57727649128457) (lf 900799095143366672) (lf 1071960077219250224) (lf 57727649128457)) (node (lf 1646665) (lf 810734798640676894) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 792708306778325000) (lf 7449927719) (lf 7449927719))) (node (node (lf 113810124955783) (lf 107212047761424) (lf 846773496498749454) (lf 113810124955783)) (node (lf 61026184060943) (lf 7822347307946563190800) (lf 61026184060943) (lf 61026184060943)) (node (lf 100948774286038799349235726) (lf 102258876825640) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906709681) (lf 122607493185586) (lf 15906709681) (lf 15906709681))) (node (node (lf 7822230218758660702340) (lf 116561319460892) (lf 801732003874881574) (lf 7822230218758660702340)) (node (lf 99517816152213) (lf 927825091357048856) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728663) (lf 954863182198259758) (lf 1728663) (lf 1728663)) (node (lf 1040481) (lf 1044951123972915250) (lf 1040481) (lf 1040481)))) (node (node (node (lf 1409359877) (lf 3227955) (lf 6272640657369000624136) (lf 1409359877)) (node (lf 123156108083344) (lf 109962102112320) (lf 792724799251415078) (lf 123156108083344)) (node (lf 69823216705583) (lf 112155286831132) (lf 69823216705583) (lf 69823216705583)) (node (lf 876645) (lf 7822347331036307374138) (lf 876645) (lf 876645))) (node (node (lf 10403029131) (lf 3440993) (lf 846766899294666764) (lf 10403029131)) (node (lf 1053944578863022218) (lf 79167924535312) (lf 1071960077353467954) (lf 1053944578863022218)) (node (lf 1044953874296258756) (lf 8264979101420431556638) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1621353596925313064) (lf 87970326142988) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 44533509398541) (lf 107212584484888) (lf 103364831641620) (lf 44533509398541)) (node (lf 35737416622125) (lf 1143997876691763224) (lf 35737416622125) (lf 35737416622125)) (node (lf 44535523123217) (lf 1008919572671741992) (lf 44535523123217) (lf 44535523123217)) (node (lf 13724904574675183108148) (lf 122608164306980) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 6715326495144419672198) (lf 954852741804097566) (lf 855780696961564720) (lf 6715326495144419672198)) (node (lf 11437260579116744491030) (lf 86864103194652) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14564368585) (lf 1144024264971190318) (lf 14564368585) (lf 14564368585)) (node (lf 3227913) (lf 1044957721847988286) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074183301) (lf 3440961) (lf 7010555456314998652936) (lf 11074183301)) (node (lf 88255274414894044026257412) (lf 1008916280780783688) (lf 8560172046994641551398) (lf 88255274414894044026257412)) (node (lf 4362592305) (lf 1144027563506122780) (lf 4362592305) (lf 4362592305)) (node (lf 1925283) (lf 1144027563506122816) (lf 1925283) (lf 1925283))) (node (node (lf 80999653353768227677749252) (lf 3211631) (lf 846774595876175884) (lf 80999653353768227677749252)) (node (lf 130304007577771) (lf 927820693310390288) (lf 130854501072976) (lf 130304007577771)) (node (lf 59928820162635) (lf 9371900839435329765406) (lf 59928820162635) (lf 59928820162635)) (node (lf 16846282987) (lf 1099000914021089292) (lf 16846282987) (lf 16846282987))) (node (node (lf 97317584773257) (lf 900809545872900120) (lf 747678907372978196) (lf 97317584773257)) (node (lf 32439284441139) (lf 1143997876691861528) (lf 32439284441139) (lf 32439284441139)) (node (lf 1744981) (lf 8264952087519248678956) (lf 1744981) (lf 1744981)) (node (lf 17114783975) (lf 1062972118746890278) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805780617) (lf 810742501865848876) (lf 1098982773421408318) (lf 10805780617)) (node (lf 12282405017) (lf 4295295004) (lf 12282405017) (lf 12282405017)) (node (lf 104576584825608356753915930) (lf 837768491032854580) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3522833) (lf 720652915320127496) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13356032135) (lf 3539273) (lf 8560145008904202862600) (lf 13356032135)) (node (lf 88859811120682653817520134) (lf 684626310076760080) (lf 1071960076816597034) (lf 88859811120682653817520134)) (node (lf 125908377247941) (lf 6641602572536254922782) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906709733) (lf 8265096221399022469198) (lf 15906709733) (lf 15906709733))) (node (node (lf 1171471) (lf 3359103) (lf 738678309348737038) (lf 1171471)) (node (lf 130304812884109) (lf 7822257235954015617040) (lf 130304812884109) (lf 130304812884109)) (node (lf 112713566560397) (lf 4295344168) (lf 112713566560397) (lf 112713566560397)) (node (lf 1067481769849749676) (lf 1004396185324437524) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 29139004497941) (lf 98966985670684) (lf 1098981673104474132) (lf 29139004497941)) (node (lf 8929043885775664726162) (lf 810731500105793560) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 729159) (lf 7527172396562072010796) (lf 729159) (lf 729159)) (node (lf 17114816699) (lf 1071972721200316458) (lf 17114816699) (lf 17114816699))) (node (node (lf 1279038238836817932) (lf 112163272884270) (lf 846770199440212004) (lf 1279038238836817932)) (node (lf 105015911276715) (lf 4295344156) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510321749) (lf 8265096207105371308084) (lf 6510321749) (lf 6510321749)) (node (lf 3359007) (lf 639585919246123016) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138823) (lf 3326251) (lf 87970057682952) (lf 1138823)) (node (lf 8191210140627843104910) (lf 1008906383028650038) (lf 1098981674178215972) (lf 8191210140627843104910)) (node (lf 35738356244511) (lf 927841584031383580) (lf 35738356244511) (lf 35738356244511)) (node (lf 1827023) (lf 8265096208204882935862) (lf 1827023) (lf 1827023))) (node (node (lf 7379382255801213173892) (lf 3539285) (lf 747685508469276684) (lf 7379382255801213173892)) (node (lf 25841543503883) (lf 1008885487810871312) (lf 8560145030894435418160) (lf 25841543503883)) (node (lf 57729796874249) (lf 7822230222052832739358) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 116011094310920) (lf 15638257831) (lf 15638257831))) (node (node (lf 927828394321764490) (lf 89619861864464) (lf 882808890587643918) (lf 927828394321764490)) (node (lf 34637770743823) (lf 711652306021744664) (lf 34637770743823) (lf 34637770743823)) (node (lf 113813078204559) (lf 112155286831144) (lf 113813078204559) (lf 113813078204559)) (node (lf 15973843120) (lf 14161281104) (lf 15973843120) (lf 15973843120))) (node (node (lf 2080579607) (lf 123158389325852) (lf 1044926383753330726) (lf 2080579607)) (node (lf 12685058197) (lf 7822320290746845429784) (lf 12685058197) (lf 12685058197)) (node (lf 2023623) (lf 954865381221548078) (lf 2023623) (lf 2023623)) (node (lf 211114689036352) (lf 116011631607876) (lf 211114689036352) (lf 211114689036352)))) (node (node (node (lf 2483134469) (lf 3522869) (lf 7010510420318724866056) (lf 2483134469)) (node (lf 417827) (lf 113260637044800) (lf 8560090982201348735014) (lf 417827)) (node (lf 69823216672799) (lf 139646432968732) (lf 69823216672799) (lf 69823216672799)) (node (lf 106994141370981130044981282) (lf 9371954898024021098554) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476787339) (lf 3539297) (lf 6567788564747913576460) (lf 11476787339)) (node (lf 59926672416811) (lf 918813493921382416) (lf 9003074055346641010738) (lf 59926672416811)) (node (lf 1044953874296258696) (lf 927828389891932190) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1908965) (lf 1004393985764278284) (lf 1908965) (lf 1908965))) (node (node (lf 10035389090457605750796) (lf 774708756306296856) (lf 1044923084413141012) (lf 10035389090457605750796)) (node (lf 35737416622097) (lf 6641539518842936737816) (lf 35737416622097) (lf 35737416622097)) (node (lf 53331750395921) (lf 1144037459110920232) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443547829) (lf 1044957720103157796) (lf 16443547829) (lf 16443547829))) (node (node (lf 1261056275853262868) (lf 1144021518340046878) (lf 1071953479075741744) (lf 1261056275853262868)) (node (lf 12819292339) (lf 819741997224149020) (lf 12819292339) (lf 12819292339)) (node (lf 1843417) (lf 1144026463994478638) (lf 1843417) (lf 1843417)) (node (lf 3195149) (lf 1099000917376532542) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1105927) (lf 3547567) (lf 846774595607740424) (lf 1105927)) (node (lf 125906229436549) (lf 954875284275494988) (lf 846773498377797674) (lf 125906229436549)) (node (lf 614467) (lf 774706000279437342) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 7822338331533634011208) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 81000834017453136196747268) (lf 3178869) (lf 103363488907276) (lf 81000834017453136196747268)) (node (lf 103915460059277) (lf 6715425569931664982032) (lf 1099008064067895404) (lf 103915460059277)) (node (lf 59928551710733) (lf 819749693805658152) (lf 59928551710733) (lf 59928551710733)) (node (lf 15772246187) (lf 950352989393338382) (lf 15772246187) (lf 15772246187))) (node (node (lf 792721505079378056) (lf 927831143637172248) (lf 6567833605142233874452) (lf 792721505079378056)) (node (lf 92487031319405306755432466) (lf 774702703086764056) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 102762974726248130400632852) (lf 7527091331768779194412) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023657) (lf 116011094589482) (lf 2023657) (lf 2023657))) (node (node (lf 7969714099905612644488) (lf 107213926957100) (lf 134151156957264) (lf 7969714099905612644488)) (node (lf 12215287960) (lf 116553870016540) (lf 12215287960) (lf 12215287960)) (node (lf 2056413) (lf 927840484519837748) (lf 2056413) (lf 2056413)) (node (lf 3375385) (lf 7231754255613330292744) (lf 3375385) (lf 3375385)))) (node (node (node (lf 22541666230281) (lf 3457357) (lf 1062924286098538504) (lf 22541666230281)) (node (lf 126455045701766) (lf 6862873421732043227152) (lf 1044928579018293290) (lf 126455045701766)) (node (lf 8412634141899923931268) (lf 8264916051025648255006) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443613413) (lf 122605076635662) (lf 16443613413) (lf 16443613413))) (node (node (lf 43433863553039) (lf 3473791) (lf 103364831592462) (lf 43433863553039)) (node (lf 8707709976289488486540) (lf 918813493921579024) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886822541) (lf 139646432821288) (lf 130305886822541) (lf 130305886822541)) (node (lf 13503516619794991923246) (lf 950367283447365652) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 46731190509573) (lf 107214866432028) (lf 765702107344224292) (lf 46731190509573)) (node (lf 29140480991253) (lf 9371756720948718764056) (lf 29140480991253) (lf 29140480991253)) (node (lf 679959) (lf 9371864818334892130348) (lf 679959) (lf 679959)) (node (lf 1007725) (lf 1004400585250062384) (lf 1007725) (lf 1007725))) (node (node (lf 1279072873654419468) (lf 139651063988270) (lf 846773497975144484) (lf 1279072873654419468)) (node (lf 7010609527555859234970) (lf 116553870065692) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6241820749) (lf 7822257256844736544822) (lf 6241820749) (lf 6241820749)) (node (lf 3490079) (lf 6272559592575707807752) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204363) (lf 3457327) (lf 6125057697579801018376) (lf 1204363)) (node (lf 123705863954585) (lf 107214866481210) (lf 8781695104366632828964) (lf 123705863954585)) (node (lf 69823350956087) (lf 102258876825628) (lf 69823350956087) (lf 69823350956087)) (node (lf 12986944728738600517712) (lf 918836583665762362) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 900803498022609028) (lf 3359067) (lf 855771899526365196) (lf 900803498022609028)) (node (lf 90068884532266470469812234) (lf 6641539514444890226704) (lf 9002893910262034235440) (lf 90068884532266470469812234)) (node (lf 99135754527527676485861384) (lf 819741997895434270) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577781927) (lf 122604673957896) (lf 16577781927) (lf 16577781927))) (node (node (lf 9346855575561) (lf 918841536031588368) (lf 1071960074937548814) (lf 9346855575561)) (node (lf 61027123585063) (lf 810731499300290584) (lf 61027123585063) (lf 61027123585063)) (node (lf 999912930287337614) (lf 139646432968744) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577896691) (lf 129757338665068) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671562903) (lf 819744752982736926) (lf 792727003643379754) (lf 10671562903)) (node (lf 16443154581) (lf 8265060162915189489688) (lf 16443154581) (lf 16443154581)) (node (lf 1777753) (lf 112155286831150) (lf 1777753) (lf 1777753)) (node (lf 3227907) (lf 127557510332520) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630814725) (lf 3506487) (lf 8707610875103090622472) (lf 4630814725)) (node (lf 1466531) (lf 123156241842240) (lf 103365233737766) (lf 1466531)) (node (lf 140200551866527) (lf 1008916274136809500) (lf 140200551866527) (lf 140200551866527)) (node (lf 1876163) (lf 1008916274136809536) (lf 1876163) (lf 1876163))) (node (node (lf 7453250302387237781643) (lf 3228009) (lf 846770197829599244) (lf 7453250302387237781643)) (node (lf 26941055082509) (lf 1143993478645350416) (lf 1071961177536184382) (lf 26941055082509)) (node (lf 99740291179273090748661770) (lf 7527172388865490616350) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449976939) (lf 1004400582834143244) (lf 7449976939) (lf 7449976939))) (node (node (lf 88520417992845) (lf 878300893584719896) (lf 6493992585651732906004) (lf 88520417992845)) (node (lf 35737416572945) (lf 7600770210677578252312) (lf 35737416572945) (lf 35737416572945)) (node (lf 12396644407632368042000) (lf 94562295332908) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7986896951) (lf 1004399485067329574) (lf 7986896951) (lf 7986896951))) (node (node (lf 10268893333) (lf 10939269160) (lf 1098976176351641650) (lf 10268893333)) (node (lf 12819292327) (lf 918821190502694940) (lf 12819292327) (lf 12819292327)) (node (lf 1777817) (lf 1144030862041055278) (lf 1777817) (lf 1777817)) (node (lf 3211535) (lf 130856849883216) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9597689991) (lf 3260741) (lf 855787292420718600) (lf 9597689991)) (node (lf 1026919682161262724) (lf 1008919579315667022) (lf 9002803834970951778346) (lf 1026919682161262724)) (node (lf 1613893) (lf 86865713889310) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 8265096218100487585864) (lf 7047258181) (lf 7047258181))) (node (node (lf 112711552868493) (lf 3449251) (lf 1098981672567603212) (lf 112711552868493)) (node (lf 97318390243469) (lf 7822230214356251344912) (lf 9003056050843736145988) (lf 97318390243469)) (node (lf 59928820162573) (lf 918828887084204072) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429720636300764741676) (lf 116011094360078) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10134659219) (lf 1008913529116033048) (lf 846774596413046804) (lf 10134659219)) (node (lf 102816485367955) (lf 810731499300438040) (lf 102816485367955) (lf 102816485367955)) (node (lf 121510330671253) (lf 8264979109117012951084) (lf 121510330671253) (lf 121510330671253)) (node (lf 1908953) (lf 950367284923760682) (lf 1908953) (lf 1908953))) (node (node (lf 3959676955) (lf 100066497314862) (lf 6567788577942053109796) (lf 3959676955)) (node (lf 11585104751532957843482) (lf 819749693805658140) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1728715) (lf 7527172400960118521908) (lf 1728715) (lf 1728715)) (node (lf 3490073) (lf 6051171642093026263048) (lf 3490073) (lf 3490073)))) (node (node (node (lf 79790579942186610048679940) (lf 3440975) (lf 5460875833932270125068) (lf 79790579942186610048679940)) (node (lf 22542605918217) (lf 9371630615761105649680) (lf 801737496064311344) (lf 22542605918217)) (node (lf 5302198343) (lf 837756396002197534) (lf 5302198343) (lf 5302198343)) (node (lf 16443547813) (lf 1004384089891045384) (lf 16443547813) (lf 16443547813))) (node (node (lf 81604190059559036492267526) (lf 734170311808974864) (lf 6125057700878335901710) (lf 81604190059559036492267526)) (node (lf 34637904994347) (lf 1143993478645547024) (lf 34637904994347) (lf 34637904994347)) (node (lf 1062962225558880396) (lf 927840484519739432) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040943823) (lf 116009483894820) (lf 16040943823) (lf 16040943823))) (node (node (lf 99516071190675) (lf 13086752796) (lf 855774099891798052) (lf 99516071190675)) (node (lf 1387172460461703204) (lf 8264961083723387158552) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 103367511432038938879508502) (lf 9371954890327439704108) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8523735103) (lf 950367285326413872) (lf 8523735103) (lf 8523735103))) (node (node (lf 10551960982613777399830) (lf 954870335466537012) (lf 8707655926492527198244) (lf 10551960982613777399830)) (node (lf 9224218816401005428890) (lf 837768490630152220) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6241755165) (lf 918834384642506806) (lf 6241755165) (lf 6241755165)) (node (lf 3227941) (lf 7010429355525432049672) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 90119) (lf 3211559) (lf 738678308946083848) (lf 90119)) (node (lf 105014166282395) (lf 107214598045750) (lf 8707664933691781955620) (lf 105014166282395)) (node (lf 12685099188) (lf 954862082686615580) (lf 12685099188) (lf 12685099188)) (node (lf 123160135106764) (lf 8265042165009354391606) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 79791760605869320014209028) (lf 3244369) (lf 8707502790911056789516) (lf 79791760605869320014209028)) (node (lf 26940786647049) (lf 819734300642738192) (lf 103365904826416) (lf 26940786647049)) (node (lf 15503843527) (lf 1144001175226794014) (lf 15503843527) (lf 15503843527)) (node (lf 7986815079) (lf 1004393985495842824) (lf 7986815079) (lf 7986815079))) (node (node (lf 113809185431687) (lf 878288798419763216) (lf 747675608838094862) (lf 113809185431687)) (node (lf 61026184060967) (lf 7600977371862391160848) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535523106831) (lf 100059853537320) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040960233) (lf 122606956314666) (lf 16040960233) (lf 16040960233))) (node (node (lf 810731505810817156) (lf 113260637044764) (lf 1098968479770247204) (lf 810731505810817156)) (node (lf 12148170901) (lf 9371783742546483036184) (lf 12148170901) (lf 12148170901)) (node (lf 1777815) (lf 1008905279020367918) (lf 1777815) (lf 1777815)) (node (lf 1148555360443547838) (lf 1071979318672736304) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 7158066364012550996100) (lf 3244337) (lf 738665111048454152) (lf 7158066364012550996100)) (node (lf 123156108132504) (lf 1008908582051905594) (lf 846773498109362214) (lf 123156108132504)) (node (lf 34638576148511) (lf 1008908577555300380) (lf 34638576148511) (lf 34638576148511)) (node (lf 123709958095008) (lf 8265042167208377647162) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 2885902347) (lf 3318163) (lf 6125057699778824273932) (lf 2885902347)) (node (lf 1053944578930204834) (lf 8264852992934283558928) (lf 855787295239290930) (lf 1053944578930204834)) (node (lf 119310502109321) (lf 7527109338470707314718) (lf 119310502109321) (lf 119310502109321)) (node (lf 1621353597059760168) (lf 1099000913752653832) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 44533509398543) (lf 1008913528579162128) (lf 765699907515662356) (lf 44533509398543)) (node (lf 91277957943850287122137102) (lf 927825091356753944) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 53331750412365) (lf 954875276826345512) (lf 53331750412365) (lf 53331750412365)) (node (lf 9224480056519836713138) (lf 950356289404665892) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671546503) (lf 900827138461597726) (lf 1098971778305130538) (lf 10671546503)) (node (lf 9002857884217955877012) (lf 8265096191712208519192) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510288921) (lf 918844280247222318) (lf 6510288921) (lf 6510288921)) (node (lf 3514795) (lf 134154580099188) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000375941) (lf 3350935) (lf 765686708812726280) (lf 10000375941)) (node (lf 88255274414894044227608610) (lf 927851487487967304) (lf 8560145025396877279270) (lf 88255274414894044227608610)) (node (lf 139650796044446) (lf 1144026463994478620) (lf 139650796044446) (lf 139650796044446)) (node (lf 1892515) (lf 1144026463994478656) (lf 1892515) (lf 1892515))) (node (node (lf 42333143965709) (lf 3309933) (lf 792710505600253964) (lf 42333143965709)) (node (lf 97318390292645) (lf 837748699420803088) (lf 1071964476071067716) (lf 97318390292645)) (node (lf 13893197963) (lf 8265069173412979130398) (lf 13893197963) (lf 13893197963)) (node (lf 16846266603) (lf 1044957718492545036) (lf 16846266603) (lf 16846266603))) (node (node (lf 88520417976457) (lf 89620398735384) (lf 6567788569145960087572) (lf 88520417976457)) (node (lf 11879686289) (lf 83567179005976) (lf 11879686289) (lf 11879686289)) (node (lf 1728707) (lf 6862999537914772619308) (lf 1728707) (lf 1728707)) (node (lf 2023607) (lf 122606687223846) (lf 2023607) (lf 2023607))) (node (node (lf 10805780629) (lf 123156241842216) (lf 129754989854828) (lf 10805780629)) (node (lf 105015642742935) (lf 94560953106460) (lf 105015642742935) (lf 105015642742935)) (node (lf 679963) (lf 7600878312461798129716) (lf 679963) (lf 679963)) (node (lf 3440913) (lf 1099008066416705644) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11208351879) (lf 3408201) (lf 1071960074534895624) (lf 11208351879)) (node (lf 88858040197222780681601030) (lf 1144037459110920227) (lf 103365502173226) (lf 88858040197222780681601030)) (node (lf 117111747322053) (lf 1008893184392364062) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564549) (lf 8265096220299510841420) (lf 7852564549) (lf 7852564549))) (node (node (lf 918828891648401546) (lf 3416479) (lf 6124985643284297842702) (lf 918828891648401546)) (node (lf 103915460010125) (lf 8264961079325340647440) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114947084) (lf 98959536537640) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906676909) (lf 1071979316391034894) (lf 15906676909) (lf 15906676909))) (node (node (lf 1220629) (lf 94568939094044) (lf 1044938477575929876) (lf 1220629)) (node (lf 133603213598867) (lf 1008889885857529880) (lf 133603213598867) (lf 133603213598867)) (node (lf 9003002018649834406036) (lf 954857684640202796) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523833403) (lf 1044957720505810986) (lf 8523833403) (lf 8523833403))) (node (node (lf 12550627467) (lf 10939269166) (lf 8781397866791225835556) (lf 12550627467)) (node (lf 103916399648939) (lf 98959536537628) (lf 103916399648939) (lf 103916399648939)) (node (lf 2056347) (lf 9371864822732938641460) (lf 2056347) (lf 2056347)) (node (lf 3473693) (lf 846754804398145544) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204357) (lf 3195179) (lf 801728703729385480) (lf 1204357)) (node (lf 105014032031887) (lf 927848737836482614) (lf 1044938478649671716) (lf 105014032031887)) (node (lf 1564735) (lf 100059853537308) (lf 1564735) (lf 1564735)) (node (lf 1040479) (lf 9371864823832450269238) (lf 1040479) (lf 1040479))) (node (node (lf 110511187370117) (lf 3424597) (lf 7231790286609372577804) (lf 110511187370117)) (node (lf 10920940892388331929608) (lf 918813493921284112) (lf 1098981674983522352) (lf 10920940892388331929608)) (node (lf 57729796874309) (lf 7379508364282998194206) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927463) (lf 1004399483054063624) (lf 16040927463) (lf 16040927463))) (node (node (lf 711647915559436422) (lf 810737552788455440) (lf 792711605111881742) (lf 711647915559436422)) (node (lf 34637770743847) (lf 8265096187314162008080) (lf 34637770743847) (lf 34637770743847)) (node (lf 100949364644900102929465358) (lf 1008908577555300392) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15973843176) (lf 14161510560) (lf 15973843176) (lf 15973843176))) (node (node (lf 954862087049461892) (lf 123151745048604) (lf 103365234393126) (lf 954862087049461892)) (node (lf 134702322573477) (lf 954846689523925016) (lf 134702322573477) (lf 134702322573477)) (node (lf 1827015) (lf 1008906378532012078) (lf 1827015) (lf 1827015)) (node (lf 1040449) (lf 1044957721042681906) (lf 1040449) (lf 1040449)))) (node (node (node (lf 2483101701) (lf 3391797) (lf 6494001586253917896712) (lf 2483101701)) (node (lf 303139) (lf 109964249595968) (lf 8560081975002093977638) (lf 303139)) (node (lf 69823216705567) (lf 113254932676636) (lf 69823216705567) (lf 69823216705567)) (node (lf 827427) (lf 8265069188806141919290) (lf 827427) (lf 827427))) (node (node (lf 11476770955) (lf 3473761) (lf 8560027917512914272268) (lf 11476770955)) (node (lf 1417261) (lf 810727101253877776) (lf 1098981675117740082) (lf 1417261)) (node (lf 972888033719779464) (lf 9371783745845017919518) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1908967) (lf 122606285062156) (lf 1908967) (lf 1908967))) (node (node (lf 44533509398537) (lf 734173610880778264) (lf 855771900063236116) (lf 44533509398537)) (node (lf 26941189365777) (lf 711652306692849688) (lf 26941189365777) (lf 26941189365777)) (node (lf 53331750412305) (lf 1144027563506122792) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443662549) (lf 1004407181514620964) (lf 16443662549) (lf 16443662549))) (node (node (lf 1253401) (lf 954870333990141982) (lf 882802294725836848) (lf 1253401)) (node (lf 11437512784544503578662) (lf 774706000279355420) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1777877) (lf 927853678659469358) (lf 1777877) (lf 1777877)) (node (lf 3293449) (lf 1062972120357503038) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221666949) (lf 3473729) (lf 792708306576998408) (lf 13221666949)) (node (lf 99517413499013) (lf 1144024269602144328) (lf 1044926379995037734) (lf 99517413499013)) (node (lf 175926223028272) (lf 1008922871206674460) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990851) (lf 1008922871206674496) (lf 1990851) (lf 1990851))) (node (node (lf 81000833945388945089052676) (lf 3285391) (lf 8560090967907697573900) (lf 81000833945388945089052676)) (node (lf 103915460059301) (lf 954842291477266448) (lf 1062977068025610344) (lf 103915460059301)) (node (lf 44535388921869) (lf 9371954882630858309662) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943819) (lf 122606285078542) (lf 16040943819) (lf 16040943819))) (node (node (lf 720655664502898824) (lf 900827138058944536) (lf 8560036929110215540756) (lf 720655664502898824)) (node (lf 63225610002451) (lf 774702701878804504) (lf 63225610002451) (lf 63225610002451)) (node (lf 64327135043605) (lf 9371756731943835041836) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783927) (lf 950356289807319082) (lf 17114783927) (lf 17114783927))) (node (node (lf 119307817394313) (lf 819749701120606252) (lf 107762877595716) (lf 119307817394313)) (node (lf 1499317) (lf 109955994943516) (lf 1499317) (lf 1499317)) (node (lf 1827037) (lf 8264979113515059462196) (lf 1827037) (lf 1827037)) (node (lf 3358995) (lf 6124949611188743929864) (lf 3358995) (lf 3358995)))) (node (node (node (lf 7305658333200028598407) (lf 3162443) (lf 8781505937789120135176) (lf 7305658333200028598407)) (node (lf 127005875298439) (lf 684626310882066448) (lf 8560145027595900534826) (lf 127005875298439)) (node (lf 117111747289221) (lf 6862963501421172195358) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443580645) (lf 9371900865823608832078) (lf 16443580645) (lf 16443580645))) (node (node (lf 43431850270727) (lf 3383707) (lf 747685508603494414) (lf 43431850270727)) (node (lf 6936768500368374268044) (lf 8264979093723850162192) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886871693) (lf 113254932529192) (lf 130305886871693) (lf 130305886871693)) (node (lf 1957999) (lf 116011094409236) (lf 1957999) (lf 1957999))) (node (node (lf 46731190542357) (lf 100066497314844) (lf 882786896194338836) (lf 46731190542357)) (node (lf 8929061900174174208146) (lf 7527082313574408159256) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 974937) (lf 7822320301741961707564) (lf 974937) (lf 974937)) (node (lf 16846315707) (lf 1071979318270083114) (lf 16846315707) (lf 16846315707))) (node (node (lf 10478164980977407000588) (lf 113262784528430) (lf 8560054952304818077732) (lf 10478164980977407000588)) (node (lf 105015911276699) (lf 109955994992668) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510321741) (lf 9371900851529957670964) (lf 6510321741) (lf 6510321741)) (node (lf 3408159) (lf 720657313366704136) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204359) (lf 3457325) (lf 1044923083607834632) (lf 1204359)) (node (lf 8191210140627843072142) (lf 1008913531129298998) (lf 8560145024297365651492) (lf 8191210140627843072142)) (node (lf 69823350956091) (lf 954863182198259740) (lf 69823350956091) (lf 69823350956091)) (node (lf 2089183) (lf 9371900852629469298742) (lf 2089183) (lf 2089183))) (node (node (lf 900799099506311300) (lf 3359063) (lf 765699906978791436) (lf 900799099506311300)) (node (lf 90067113590792198824411146) (lf 1143993478645252112) (lf 9002866888664269963312) (lf 90067113590792198824411146)) (node (lf 99135754527527676485877828) (lf 8264952079822667284510) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577847527) (lf 122608164077576) (lf 16577847527) (lf 16577847527))) (node (node (lf 927828394321764486) (lf 79169334018064) (lf 103363623125006) (lf 927828394321764486)) (node (lf 61027123585067) (lf 83565568294936) (lf 61027123585067) (lf 61027123585067)) (node (lf 131405532717199) (lf 113254932676648) (lf 131405532717199) (lf 131405532717199)) (node (lf 15973810352) (lf 14966587472) (lf 15973810352) (lf 15973810352))) (node (node (lf 3691192343) (lf 139651063988252) (lf 1062940782262845478) (lf 3691192343)) (node (lf 16443220149) (lf 8265042148516679974936) (lf 16443220149) (lf 16443220149)) (node (lf 1630359) (lf 1008908577555300398) (lf 1630359) (lf 1630359)) (node (lf 3162371) (lf 122608701374532) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630618117) (lf 3359031) (lf 7231871349203642138632) (lf 4630618117)) (node (lf 1351843) (lf 113262784528448) (lf 9002812839971183280166) (lf 1351843)) (node (lf 69823216607263) (lf 918844280247222300) (lf 69823216607263) (lf 69823216607263)) (node (lf 1892581) (lf 918844280247222336) (lf 1892581) (lf 1892581))) (node (node (lf 13624270987) (lf 3162467) (lf 846767998806310924) (lf 13624270987)) (node (lf 24741897609229) (lf 927820693310341136) (lf 882809993186279486) (lf 24741897609229)) (node (lf 1044953874296242312) (lf 954849988058808350) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15638241481) (lf 950352989259120652) (lf 15638241481) (lf 15638241481))) (node (node (lf 10035389090457605750792) (lf 878296495538143256) (lf 1062937482922655764) (lf 10035389090457605750792)) (node (lf 35737416605737) (lf 6862900447727854010392) (lf 35737416605737) (lf 35737416605737)) (node (lf 53331750363153) (lf 810742494416715820) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443416757) (lf 1071972720797663268) (lf 16443416757) (lf 16443416757))) (node (node (lf 1261056275853262856) (lf 94568939094056) (lf 1098975076840013872) (lf 1261056275853262856)) (node (lf 12282388647) (lf 837756396002066460) (lf 12282388647) (lf 12282388647)) (node (lf 15101272217) (lf 1008919572671741998) (lf 15101272217) (lf 15101272217)) (node (lf 3244301) (lf 122608700489796) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1006706695) (lf 3178821) (lf 801715505831755784) (lf 1006706695)) (node (lf 810742502000967812) (lf 1008918479804039244) (lf 792726998274670634) (lf 810742502000967812)) (node (lf 1614019) (lf 86864505929758) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 8265060189303468556360) (lf 1876069) (lf 1876069))) (node (node (lf 81000834017453136398098436) (lf 3277173) (lf 1044938477039058956) (lf 81000834017453136398098436)) (node (lf 130304812884139) (lf 810727102059282448) (lf 882809985938522174) (lf 130304812884139)) (node (lf 59928820162629) (lf 837764092583575592) (lf 59928820162629) (lf 59928820162629)) (node (lf 9224444023324234301610) (lf 1004396184921784334) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 792721505079361672) (lf 927848735823216664) (lf 846773496901402644) (lf 792721505079361672)) (node (lf 92487031319406406267060242) (lf 7822194189957278826520) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 102762974726246480931749908) (lf 8264961094718503436332) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443580633) (lf 122608164356138) (lf 16443580633) (lf 16443580633))) (node (node (lf 2080612379) (lf 918828892922937388) (lf 1099008062188847212) (lf 2080612379)) (node (lf 1531963) (lf 123151745089564) (lf 1531963) (lf 1531963)) (node (lf 1810587) (lf 954862082686713908) (lf 1810587) (lf 1810587)) (node (lf 3408153) (lf 630578719991365640) (lf 3408153) (lf 3408153)))) (node (node (node (lf 40133852274697) (lf 3490125) (lf 1071931485487497224) (lf 40133852274697)) (node (lf 1035927981061849222) (lf 684626312492679184) (lf 9003056036550084984874) (lf 1035927981061849222)) (node (lf 8412670170696942895236) (lf 9371720695450234617886) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676933) (lf 1004379691844468744) (lf 15906676933) (lf 15906676933))) (node (node (lf 43433863536651) (lf 3506559) (lf 87970460336142) (lf 43433863536651)) (node (lf 8707709974640019669132) (lf 927820693310537744) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960629901) (lf 98960341893160) (lf 130306960629901) (lf 130306960629901)) (node (lf 13503584176538449985582) (lf 1044957719029415956) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 46732801187861) (lf 4295254044) (lf 792723705108496420) (lf 46732801187861)) (node (lf 64324987412517) (lf 6863008534118911098904) (lf 64324987412517) (lf 64324987412517)) (node (lf 974919) (lf 8265069181109560524844) (lf 974919) (lf 974919)) (node (lf 958573) (lf 116011094638640) (lf 958573) (lf 958573))) (node (node (lf 1302559) (lf 98966985769012) (lf 7010555471708161441828) (lf 1302559)) (node (lf 9224227824150620029098) (lf 123151745138716) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 761941) (lf 8264979114614571089974) (lf 761941) (lf 761941)) (node (lf 3522847) (lf 6493920521460625080328) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335435) (lf 3506479) (lf 6493992579054663139336) (lf 1335435)) (node (lf 123705863954577) (lf 900827140340645946) (lf 9003056033251550101540) (lf 123705863954577)) (node (lf 35738356146207) (lf 900822184887795740) (lf 35738356146207) (lf 35738356146207)) (node (lf 123709890961569) (lf 927843783054721082) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1138699) (lf 3391835) (lf 882793497290637324) (lf 1138699)) (node (lf 90068884532267569981440010) (lf 6862900443329807499280) (lf 1044931877553176624) (lf 90068884532267569981440010)) (node (lf 128106595147973) (lf 8264961087021922041886) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 1044951121154342920) (lf 15503777959) (lf 15503777959))) (node (node (lf 26939175854093) (lf 927848735286345744) (lf 855761999895183374) (lf 26939175854093)) (node (lf 61026049777679) (lf 837753097467166744) (lf 61026049777679) (lf 61026049777679)) (node (lf 1071978770998050958) (lf 918844280247222312) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846332147) (lf 134154579869812) (lf 16846332147) (lf 16846332147))) (node (node (lf 10268893319) (lf 878301993499017246) (lf 801734202898137130) (lf 10268893319)) (node (lf 103915996881045) (lf 9371864807339775852568) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510288981) (lf 113254932676654) (lf 6510288981) (lf 6510288981)) (node (lf 3252619) (lf 127558315638888) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9463472261) (lf 3359035) (lf 9002758780282980319240) (lf 9463472261)) (node (lf 1351717) (lf 123158389325888) (lf 1044938478783889446) (lf 1351717)) (node (lf 140200551833759) (lf 1144024264971190300) (lf 140200551833759) (lf 140200551833759)) (node (lf 1876131) (lf 1144024264971190336) (lf 1876131) (lf 1876131))) (node (node (lf 1155085) (lf 3309929) (lf 8560054939110678544396) (lf 1155085)) (node (lf 59926672416805) (lf 774698303832293392) (lf 1098982775300456510) (lf 59926672416805)) (node (lf 13893214411) (lf 9371846796239801221150) (lf 13893214411) (lf 13893214411)) (node (lf 7315742763) (lf 122608164110348) (lf 7315742763) (lf 7315742763))) (node (node (lf 97316511015053) (lf 819744752580083736) (lf 846766899831537684) (lf 97316511015053)) (node (lf 91880723694654925561987088) (lf 7822131139562495524888) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 696403) (lf 918828887084220460) (lf 696403) (lf 696403)) (node (lf 8523800631) (lf 103365233762342) (lf 8523800631) (lf 8523800631))) (node (node (lf 88520954929289) (lf 13086752808) (lf 104466222415934) (lf 88520954929289)) (node (lf 12819292311) (lf 927828389891653660) (lf 12819292311) (lf 12819292311)) (node (lf 761931) (lf 1144037459110920238) (lf 761931) (lf 761931)) (node (lf 3244303) (lf 1062977070374420584) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10134560903) (lf 3293509) (lf 882808890184990728) (lf 10134560903)) (node (lf 8412526040113556504708) (lf 1144027568137027662) (lf 846774597889441834) (lf 8412526040113556504708)) (node (lf 46734412161093) (lf 900806791724859422) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 9371900862525073948744) (lf 7047258149) (lf 7047258149))) (node (node (lf 112711552835717) (lf 3187075) (lf 855760900383555596) (lf 112711552835717)) (node (lf 130304007577765) (lf 8264952072126085890064) (lf 1099005860212703312) (lf 130304007577765)) (node (lf 59928551661581) (lf 927836086473162792) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726093) (lf 122608164126734) (lf 15906726093) (lf 15906726093))) (node (node (lf 12013707411) (lf 1144021517937393688) (lf 8707664924895688933396) (lf 12013707411)) (node (lf 133603213615283) (lf 837753097467314200) (lf 133603213615283) (lf 133603213615283)) (node (lf 134705007206549) (lf 9371783753541599313964) (lf 134705007206549) (lf 134705007206549)) (node (lf 135256306680024) (lf 1004410480452206634) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 10671579283) (lf 107214597963822) (lf 846768000416923684) (lf 10671579283)) (node (lf 105016045559987) (lf 837764092583575580) (lf 105016045559987) (lf 105016045559987)) (node (lf 2056403) (lf 7822320306140008218676) (lf 2056403) (lf 2056403)) (node (lf 3522841) (lf 6124958618387998687240) (lf 3522841) (lf 3522841)))) (node (node (node (lf 79791760533807327459983364) (lf 3457359) (lf 720654015100207116) (lf 79791760533807327459983364)) (node (lf 57727112241189) (lf 711647907975233552) (lf 8560090987698906873904) (lf 57727112241189)) (node (lf 98531217785703672605851654) (lf 86865713938462) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369543845) (lf 116009215262728) (lf 15369543845) (lf 15369543845))) (node (node (lf 81605370723237347941498886) (lf 878285499884830736) (lf 846766899428884494) (lf 81605370723237347941498886)) (node (lf 26941189349391) (lf 7527172381168909221904) (lf 26941189349391) (lf 26941189349391)) (node (lf 1062970472097464460) (lf 954862082686615592) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17114718439) (lf 90170691674148) (lf 17114718439) (lf 17114718439))) (node (node (lf 117108257235091) (lf 109962102112284) (lf 90170691551268) (lf 117108257235091)) (node (lf 1387172460461703188) (lf 9371765728147973521432) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1777875) (lf 837768490630152238) (lf 1777875) (lf 1777875)) (node (lf 115457101795695841518534718) (lf 1004410480854859824) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10551960982613777399822) (lf 1008913530995081268) (lf 8781442902787499622436) (lf 10551960982613777399822)) (node (lf 9224227823600260169882) (lf 98960341893148) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 761885) (lf 927841584031465526) (lf 761885) (lf 761885)) (node (lf 3260709) (lf 7231790284410349322248) (lf 3260709) (lf 3260709)))))))
set_option maxRecDepth 524288 in
private def p38746 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4de49bdc2b126cd4de61eb8253204e08bc14c9366a6e7094c813880d100a40e4827822f0c6209ac003937307ae4d9c9bbc22f05620a5a9b9c253204e057c800823d06d61c8483c837b19cd4dc61299027045e0ea41db903904f609a29afc5ad0b354d763708654a69301b413b5335876e08e4390875306da005c0b0827726371a7c2cd4d4b809e4c6a45ec8db1179079e0f381e5004d1ed647087b48f2f1e5c00448d783ca0fe23cdc79b00110956024823704a911e622b84f508f1232622886670a9e119212ac39304bd094e11b8253055e0952462c39310b5094e12990609057237c41547df836e1ea63d487de8f7301a42cd466188ae11e2205c06d0b350f1642e88cf11ad094e1c9840b20f2094c4eb90710cce1ee433c907510b63f5c27e84df1a960b3c82383c50cc1216e11b804905ce095a330c6bf0466028c26f86608f73102c83c89d720e2199c228823704b2097416782e705d200a40269047078a3f5c83a90010466028c35f84df0a9e0a6c232880d11be215a205c2370cfa102c83083a1059e09623d0c06704e91e7e47088248f3309c413980150c820ab235dc67d046e1aea205c67d046e102c35dc39b04b1102e33e840b046e4d2435d82f500920e6c12e46bba08e4d2483a86bf078a08cc1d082e713ae3f5c83880a309be198c330d06f05350f16823840b209e4c9417f83c500ce3fb21e2d0470816413c11b9325060209d434d907684a71ee4157825320f24d243d0425386e608dc129825d009a40040248fd70052003c3dc82af13ae41c4228935d0cc20f5c205866706f2415c8308369059e0ba41e2904720ea1aec05184df05364d2c99a42538f724dc43dc82af0cf24d7c823840b20ea19f483c86bb04a6195c31b837313ae41c4228935d046e00dc05184df0dba230c46287990f3e203442d829b08ca4c942a6854f04ea400400b818e8f730dcc205904f046e096412b8679009241d49b987b88f4b1e94464537591be20129aec233208e0dcc11b935d26be19e41698258a6bb08d482b8233208e08dc157935d04ad4d7e9af87b88cc30dcc205904f046e1984157825904ae19e4024907526e70b047eb466186e608dc330867926920962330c7a120f21ee49af90470d7641d4330837313ae41c49b793719fae0b9c830536f8146137c837829c93af08dc028867f04b91ee63d0907920ea0dcc205904f046e4cfc12c825720e218dc0058049009a3f5c27e900109be0de44eb9057076e09e235dd07506e608dc35d86bf208e4d7c12b800d05511e8683a8373046e19f412c825d00520124028804d1fae41c480087a10d7e4dba3d0d0750cc6137c22886dd118a231c3cf87a110b61ee4232817701aa028c9b7d35f208d4db63ac8718a6b74d6c402536b838e40529b4c45900d2146434c848aa6cf4cdc82353658d7e0a629b1c65b0d4d0f16823904f264a0bf41e2906aa6c3201446f8822a6bf0b3c830535d80923f5c006840b209e08dc160906120ea4d3e1f3934ea6b71e6445c86a6a6930ba4830440ba692102a9acc80726af23844074503846e4d5412d86370c72140a9aac00b001a09d432082a891ab1cb441588df11a90d460ac8350a6a7115c028867f08e94d4622b80510cfe11da9a7c6cb05554d362d785688fa71e843e9534b91be2032281c275002a0aa227ec5030ba613f29a4c2db20c14d1e4639345914e1ee29a1c7b72683236c42d53338e420dba205c23704ab4cfc838934104aa4ccc12c4255809a40040248fd70052003422882370c72195c33c867d04aa41d483c84df0a9e119442b8799101a0aa482382330d7e028c15d829d07ae102c8305341846e4ccc12b533f846e014433f825aa67b231499dc8db0ff94ce6332803904994cde1f39060a66b1ecc42b80d502ee1192999c39320c1275e81c89d7065234fc9928305060e3fb483b80b526631b44154506f8dba203446f88c2a0a718042d58622a09308cc02d831104d5411647787ec822f15f43f888dd1131045608a8015022d410602c868904d53fa67f49041209a0c5c829504186020bf48374fe9a082412418590449fc34cc47f0904505fe3fa27f0c30905fa3f82998d04d1fc60c54820532f816a1b2c156532d8d364cae3628704a653184c3c285e30a354c9e469886aa64b40e482782fb208d4c8e30985450b56166a814c28304f640a2990c6130b6a1892815d321200a0dd4815532186f20ddc7f8530b8c2a4c2a7bfc231045e08cc8ec44a5815e0b2c070449f894a127c2cd4f7d9efe3df42cd4ec19d823b0c2cd531f8c2e1124797531d8ee21dbc32a44b783c2009a258c4b70b0612c298dc4570ac219ec23c531981e24c62366c6cf0d9a17a298ccb3301ea2cf298bc8ab0d5b239c44646ab8d5a18ac35553158bf2154c0f79313911e23743f253118fc6239c45548818976138a3d3c7a711014c3e2d986132612174c310530d8c2a120425f851ca617120429053098902184c28e53078eda1e22982c6130c061882981c4bf09f14c063b6872506dd4bfe36882aca5fb1fb447787d491ef1fd445988f6a5f7076c1ed52f98922118429e83f790b2238444243f587ee179c1fa52f78d0a1b0437a52f58346077c10c52f38c22075c97652f183c6084a977c41107630d341d852ed88364bae0cc81fca5d302b405885e8a5cf057c1b652e5845e0922971c04701c5) (ReplayFast.packedGroup 6 0x33441a4811501e60cd488653e1a79a1c0c67253dfa79a339430b93c119c616d49ef8ce10c0218829efd3df02de2f1a9efd3cd19ca4f0467185b50e86185c9ef87850baa18829efc5f70e52168c29f8555112622cc41993cd19ca4f0467185b50e86185c4db89b90dfe1bec9ee8cd327560dfc0c98195032e0d2c62a8cd5087e1e1c1e585df1fd94f7639887350ca94f6e0b793a58a7e4e929ecc66f0e711fd6975834d0fea4bec4598844a7af4f3467293c119c6185c2da8628a7ab0d3495353d386b20fe29e8c6fb0dfe19529e7c8ef11514f363c78cd8a79707840808210a757168c29f93aaa7931b2c15448ed91de23b29e3c6b90e314f1621c81a925e14f0e35c8716a7831e4c66c53a7a74e338439b840ca71710ec9c553bf83ba1d943088199069a109c1ed884111ce1fbc0fe53bd887a4e429ddc4810969239647388e4a773184420a81dd03f94ede06380771f994ed644693b391ce219a9d8c8dd111d4e9e66c93a7275f1e3c67253ad872e1032478c8e511ce23c29d5c555036a4ea644688e70fad4e9e5e385f90c2e1d0c204876d19b21e1c21e843b18aa33549cb8177072e334a9d2c5552747223c46e87e503e14e863a186170d5e19543b586fb0f094e7e2a287330d9a19529cec8b30fe94e6e47387e2a7331fb44778848a72f075c979939583e24e4e3f688ef0fc14e460ce92f0a0a7184c829538f8b4e1872124c03d04914e3630284670ac94cc62639308900b02bc99847ab8102201446f87aaa7171db49c2c74f0f0d4dfe9bd8721004a19529a4c2390d3e4d227f6c23926fe0f0c2cd869f1fd94dfe11c827326371d1498d537d8c9a190403082748fbb22cc3ee5373815e03821a0c44d06814dc641587f8a6d71fec470882506854d9e11783d905724d923cfc79f0ff503ae05c85e881cf039c00680eaa6531b2c1534ce98d820c64052829a901f1a543d0480780b60c44117880704d618ac3188247271241d2403c22f100a201c46f88e10ff2203c123862d20e9339e6748ce706b233aa83cc10f00ca166a83bc5830b0a4ca283ac0a506220a6a823c22d0c06038a81cc6010acd3fb60368274919b02d4154426784ce4182406c6310db91ff622884df08c9099e40683b7076a4dc41ac83d704ce4dcc1f390471fda4dfc83a87fd1fae0b8420647fd84a6409c117906b20720c3c9b2880f11c2233440888db0ffa00d4124827f20ee41ca7f6c80d26e20d6474dc2af081920369b88253204e4e1483a880d05724d9a406c253204e3a6c9bd90790cd24dc41eb8267047a20347eb803520c20e0c1f383df208e41ac7f6937d06f640049b583d4901b099c40682e120c120361299027101a00e48009061070e1032406c80d06e61034830480d84a6409c74d937b20f219a49b8822f049a4d9c3fc88df101a4e1483a8253204e4dc41eb823d045e4d947f6906b07be41829c4d34b0ff14e1e005810ea6f708f41c4872106d93fb618a830f26f63fb40339038a70b099c830838326fd217e453885ea66b18ec32486ec9d374dc412990271d363a7400e800f02c64cd4157906107ce0fac82382b705723f5c83a80e909df13bc27b85e8a66b4cd48305383890612d299ac253204e057c800803926e20d7400b83d704ce08f41178e9b1d3a4dcc1f383df208e41ac9bd937d06f641e49bf907526ca204446d87fd04921d643ad9073266a4e0613f9038a6ff0b8c206537d84a6409c117824d0ff2237c406936520ea0b8c69b537b861e09c481c5371a6e2101c830537982be011c0c350778e161c3483b90750d1a1af418e93778efa1bca99bc4f30bd1413e34886548abb121401340d58146035213bc4510a9e118a133d04f04a6409c133827b20720edc11e828920e61a5413b806b00da005c74d8e9d26ee1c8c3ae859a84cf413c133855d076e08f499b8271076e08f400b9377a6e20db29a7c2ff014a4dda99bc3d7076e08f474d8e9d0c860d9c391872106be09e483c800b00da01ac033859b1fda4d9c12990270cd208bc17f82b1014a0a5c40888db0ffa091c1bd90010396061a2aec267076e08f499b86430aba09e299bc23d076e4cda2aec0170ab94cde9b8836aa64b10542088c888abb4dc41b44267a09e08f481c8267060a4c9418383031fda41dc83580b50da20fb41564267a072413c11e8253204e08bc74d8e9d266e237c3fc906107064d3c9b9824900520004001803d007200d483890011fae115c0af8187031e072c0de81c70aba099c31d87250e464ba42cd8027090a01a423a84ed0bd20fa40f48369076a085a133c15f047a094c813822f25ce0dbc1d483d707ce099c823880726ae0a5a9b9c253204e19a49b99078a69f08f41299027055e0af415882bf1fae411c83a80af269d4dce12990270cbe1d648395337a072413c99b937326e30e0c8305337901a201411e8253204e08bc1d4937104ce18c4346800700b641dc7f693790536411c36880b5266e0ab29bcc23d04a6409c15782bd05623f5c8309047015e0f9c1525373a072413c11e8253204e4dcc1b4937b04a6409c1eb822f26ce20344028299052e18c4003826aa6e72034827823d003a057c800937326f20dac324872120f24df49c082ab20c20b5c9bf538184a6409c117837b101a411c14d80a31fae34dc83082ed26ff1ddc83a537d84a6409c15782b10556411a9bcc253204e)) (q (ReplayFast.packedGroup 6 0x5bc2ff948d08be4c146b1486b90d6234c3ed81b0a91b01ec2d0853f0aa6522e44688e70fae06c2a44c72b28f121de4598876a90f224c475547f9ac2359c9d285a10a7e521410e822118e22b0c0eb93051ac6117c063931502ee51faa42c6130c514ece23e888109324ecc43953a59ac235a49d283ef00f605bc2d085ff0f1a35ac3a19459a90651646ad53a596aa35a46b085ff0f1a35ac3a1948107a635242d09483274a076c6ad54838c2e182c3b6938b0f0a1e1c6a98d3d0e0610f46b28c710a5603ec0eb81990c3a33440fd54818e5651fe1e98d48a8fb4ed424b547b8202041401354798bfe4e92a3bc19d207151d604881d50b2e12d2a39d3e9036151c610e93c4a8df0e541ea546d8c2206540fe546b8bf205bc9f74ce1846e3382a34c1670361519e3ec81b690d32374434546587a21102a31c44f284e06daa30c0c72185517e9cc941ca8bb511422748b18662183445847eb90aa1faaa2dc07b0bf205bca2cc1b127ce4fba9e0c7ed06624f02a2bc19d043602440ea48b181f622c2416c8db105951569fe816d28a71f943ec81b0a86750cc56146278c26087c31354518c2e1c0c3c287890e9e11024dcc619090226e29c2c619087e4e12a27c6190e0604243c285950a41219643c8864a89b14fc2a9544b818e07ca9f5c5a927d518863098620a89317e4a23c16f275551169cd884a916322c4227481d91a62074193544390f21f129fdc5fd27f551060e684b4a74b05dc9d2543f82ee07c2a1ec66d0ca950ee0ca81b4a87301d40db54378c2210d497554358c2e4e2aa19cd6301ce031c29a90a0a863184421892eaa85f165c0ea54198bfa5062449c8b311251f3642a87cca7931f643e3487991de21e20dcc23b279106c60dc8571036150b621994088c4b184c10e8624a8571d7c5e393d6a85320dc42445c18b9617040f854278fb22132a12c52f0be6182c25d94210f8a1f2447788d310f222bc286856d0c39508e2b8856f0765158e2a28562a843031c2948134a83f15149c6541d8662506e20c844ea833031c0fa54178e8a1abc3af54158b361d7c35c848aa827185ca08c7430f0d503e826922904fa47daa06c5a32699502e92084dd216d208642a8820a813098c1d9540791ea5016469881ca80717fc0b68ce328034f9c0da53ff8c3206a40f18218a7fb076c67153fb818e07ba9fcc7e103e54fde2fc816f032a4eaa9fac5d50bae0fe29e2c61927894fce309862490730234044802687b70f6c41c884191ce21029f8c53f08be154241bc8ef106d18962db8624912f23bc44b857ca7db1d243a68654a79f184c2d9862090a7215442953bd91ea4ebe469887ea74301dc0db534d82de06d2978c34d25f540e630c843d25e133962a485e899c705b40f84ce18ce6096266fc5a50a6e187266ec54520711fde42a87f699b7180c311483b91ba20ea66cc8ad0fb323743ec4cd78e564eaa66ac7450e8219521f7ccd907de4eba669c4bf0e06146a1f7c3ef19b133469e787ec98ab1dac3b48654978f15243b48726968b15149a64aab86324a324dcc1090a39159e2a286050acd26de2a285668ac7119c2b148b190a24e740ff47e38a8a158a201c8b311610fbe672874327da1d7c4db89b9178e100c62a87e319c215149f983ef137226dc672874327da1d7c5e3840318aa1f8c67093f10a8a185c3c2868f0e861bec35a865508820ed439343ef937226dc672874327da1d7c5e3840318aa1f8c67093f10a8a075c30886170eda10ec3c28cd519a21bbc34792ed0fe6234c43f86b90df61c0c35a8cdb0caa337c393847d01f6144c1f784b9097617a43028cdc8fc72aac2fc81d7272e07c466a87e307a2239c5a287d7032a168c0da4aab82de05dc5a283d319a5100e5e38aab0c2e338c5a283d307a2086c66993a119c205dc9de8cd519a626dc66b8403069a44b48dc93df82be0da29d0cce50e864fb46718b4507a6334c1e88cd51556086c0ce875f0c2e26dc4dc854527e24fd42cd843d0f0a1a4c66b8403069a46e41b486b90e06005c2454ce3978e33943a193ed0ebe26dc4dc81af27be33849f8843f07aa4fd49d0860119c54e864dc89b719ca1d0c9f6875f0a8a159c2b183870ce21c9c9d053f5937226dc672874327da1d7c2a293f38baa1da42b1867127414fc62a286170f0e1e2c2ea876b0ed21a3c2b186710ca94f7e3a1853f0b4617e40b793df0fc61f9447388dd0fae223c0da8555032e33541e7872b19a54f7e2fc93dea7df076c0f853ed8b6a338a9f5c1b527d307c49f3d39b0fad4e560eb8195272a07f29f2d2fd03694f860ca93b8a7bf185c0b781f103ae076c62a8cd7274f1db421e878699c71e4c6714aab95561d0c30b8ce5136e26e49d388ef10f233449f093df0f094f863a18ce50dde1c0c66f860d01ea4f943af86b919b614b49f053e58c1a16d42dc8ce319b614dc9f0c47d0a2102760d384850b35026e04d800b01394e9e3a18aab274e185c67289b71372212445493e10ebe113c20787870f161dac3b4868f27c71ad432a53e18b7a16bc2da85b9168a33846718cdb0c1617b429b938ea7bf1da43c98ce30b6a1d7c9ebc6b527414f363f693c191de212422753a7866a3342672d3cd19ca185c9ef8b450b7a4e9c2ea93c10c42338a9d3d3df168a33649eb93cd19ca1d0c30b93a70f0a4f049f08ce319be08741108c551556) (q (ReplayFast.packedGroup 6 0x1ae4242814d0e2e1c6436293150dda119c2b184ad0e5e120c32a53158cea19dc97cc75f0b2a12b2242c6b90b5e41d46b4854513aa12d425893bb0b2e1654241848508ce3594a0a8d630a4e352c39b8d49081a05b48b250758c0218820d2c1a5004d4106270850b10f221c2814c72f273d338e30693a499bf198c9b748ef88a24be2473d44f28a12386308939491bf17e49ed48dd8a7e4c5246dc5bb28e9234e39f942c91a317fc67148cf847a4dfa465c619263d23063058cde849319ac124409d8c32027245bc23926511e6611d8798916708ec99448a7846241d23fec6630ff90d461409028846b08d41a848a5850a4102451c23326c9228611d9354854f08e4153489f845e4ce242ac21d177107fe30881fe86af08d41ab4353846a0d4a1aac23506a909ae118826a84d308c4134429b84660a6a14bc233052d0a76119829c853308cc14c429f84660a7a230c45108c1118e228846288cb11442324247845e091a126c22f04991436306850c8aab14fc2aa45518a7e15422abc53f0aad080e308820283f718440fd42018c2208023bfc60f0efd144e30685128a231834288450b8c1a142a287c60d0a1d092e117824a848b08bc122483590aa20d2437c8b310dd1f2e45987ca8fd322cc3f4479d91b61e723d6c8db0f591e6e470879a90b3238442c47fb91c21fea43ac8d310e9205e46988168f93234c3e4480b91a6202a3d1c8dd0f4520c646e88308f9f239c3e7487391ce21ca417c8e7105d218e477886282b723bc0ad483f91de20fa40cc8ef1031211e42388d0913b211c4604889908e2222430c84710c111fe453847e8f83229c3e047af914e1eba3e8c8cf0fa118d646f8634897b237c25e479791be1e5a44dc8df119518d645b86348b9b22942e6489991421732437c8a30b99218e44e85cc8f9f227c2e6457d913615f23d1c8990af912f643784bc88ff218c23f415b8f9e056a004c7a300111e763ce800884db08c41365499833207f630881fca92f169c30ec60b0c3952561f6948f0c920a9400e836e87730e24390816107720db22b1c5ad0c0a158aa49c19d04254bb630892eca8af16eca2b53df847a4f7a9c8c6192721232601d88c899d308cc67448cd847623323d0c2390f41201611d8804a65f08ec9975333847a4cca983c617260d4c0611e9300a5ff08ec97f425f846e097a12ec23704b911c622b847088ef115c23b47278a921c9a0b2c54b02c9096611b825884b708dc12d4257846e095a13cc23904f10a9611d82a48c47184c3114275847209d2139c23904e509c611c82708ad715142b545658a8a15922b4c5450ad1132622d84c888e7115c2395491815a4b8a23ac45708e9147630a851c8917116424542ad84760ab2a47c23b054d0aae11d82aa855308ec154451f8c2a147a28dc6150a35148630a85208a47185429147858c2e1e123c4c6170f11409e1299026a0af099c82b436f847a0dba1b8c23d06e10db611e836c86d308f41b4436b847a0daa973c23d25cd085e30c82168423186410842138c32084a10ac61904291e1e30b87868f17185c3c553ff88724ffa5e3c749178d203e11c880e8a070b1c281548d8b664c1297ac61925e9520e0cd81d48433186410c54818e861ae43af86170a8a1cdc399872f07aa4f443c58785077e3154a2cc4830b35504622f8498a74f1b6438753a583f61724286418d802e06329c7c197271b169c30581b719b24e3a669c5310a56358c6698d64a71712fc27f52eb8d721d7a6adc03f012534f630093ce98e31854240859a8feb35a43fa874310ff1e346b547f587a635241e88d53081a35a430589d307de21fc2c9819d038231c43fa878d1ab635ac3b687850dfe34f4139938a90ff0f4c6a483d11aa61034a088d690c1622342d78545274e31c40eb87f50f1a356c6b5876d0c2e1e142cd92eb0dde34f49d2847b09021fcc0e38d6511a64e3407d887f1ac6149c28853a787a610341e89411111a16bc2a283ef0c324e9c2cd81c7039a086c9a4938d1586039c6b180c70d723f4c85b828521ad50466b48d6128220f4c6a483d11aa61034305888d0b5e15142ff945918e21fd46ad878d1ad64fe62d293f8a8b307040e683d11aa60fbc30c821b158601e469e8fed04c640caa08c3d31a920f446a9840d0c1622342d78545274e31c43fa8d5b0b4a17fc3c68d6b27f31d0ca4147f583ae1d9421387f4a79721043f753a787a2354c0ce93a59e220fbc69e8fed2717098c8c7534d8c324f2a6b3c34d2461223e251859a911b4e9444785b91ace1ae498293cf0c5217449c58b551ac6184c2dc85ff111a064c0ca819718e2354c10f8747079e2b0c073859b081a031c2408d650a524352446c16f0aa7168c2dc853f27564d3439487d70ebe239c2ca888d095a11742a9538ba79e17542dc93051ac618a430985ff07a208741108d5318e22b0c0eb80c725d61fb63f688ef27f14bae308943725d635ac207941099b7184c66d46298c2616e4314488fa74a359c6b493a716aa1ae42dc816f0b3e14fc2ff878d1ad6185c3a1875f0e524eac2aa8197111e354c46e938b0fca51fc6ad53a79ace35a42cf878d1ad6185c3a183d329023524a3c81d703b631c49d38d5aa74b359c1f78d61274a16142de85b516aa51646b4547f8bfe4fbaa2cc07b02de16842ff878d28b235aa9d2cd671ac20fbc9d2947f16aa) (ReplayFast.packedGroup 6 0x568644e8802ab3f178c27c559d83c60852acdc489020e1472acccc910a4e324a9aad1b9225a0dd48bd41a383be068c109449d893a1182061c1df26a900260618008ab2f197c3cf55958d520204ac9c7af117d56460b685f328024ff2ac7c03f01c5563625d850ea75705cc9d553f9834e4fe2ac5c0c7211120ce0b785a303ae20caa85c45f018e542aac4c6f121f5561e0cb81951769561617c932f05dd560e3019320ab0316cc25a54478bf2065ca23557f83ae51b266bc17319ad55f69ce883caaf703eca9fd53f04054f9607d910ca75717dc9d5483383324f94a4c437f8aaa20cc1bf5579a6761edaabbc5d50f0d55c6ab895792aee4952abcc2b1057a42f2abbc2b7218555c68fa957123d955d615882bf24d555ce15c928aaae30acc856418d80160632ab7c04d0cfa097aab6d56d2ade10dc2168c9aaadf31ec2178d88aadb55ac214843518f955ae2188425086632baab4c19527ca51b2ab3c04f0cc14e3603b938c8d2717d42aa46918d261a442cd55658bda1552ab1c59f0b4616845cb5561869a2b9aaafc67905d6097a225c6190c2e112aaaec1970369556e22f944caab310d421b8d8c99af17dc66b555785b206e2aaac2a30ca920ce4498832a6af4d5c412555383b655462ff81f29fb741fc7ed812921e154cea9984acaa9f05b40da554d8e064e7aaa5d3e9036506463f4884483170644007818aaa9316e435c84ac99af065c66b554786ca0d6439c54518b425142060cb5525fa50da004c0c7018211844308008aa8b01240705543816a009aaa0c6d1055154fea5b8510aa7b174c310553b815e0aa2a9cc8370fa954de0308d5aaa6b4f443c25533808a1982a98c079026d54be2f6861caa5b1c0c28d552b8b06146aa94c45f2581549e3478c54aa4b10c40788200aa4731543c25521885607faa8fc6752a3b1b1432a551ba6861182a69c0f329a6143aa8cc0f303f5545e03a938e893b21844014485893a1212a8ac67708e9544e22f817711b9541e3c287870dde103ca838510a86f075ca1b551183ae07f2a87c48b0b355436079949aaa1717d444094330aa154263b28862aa0f220c3fb81feaa0b1cac0bb916caa071f84822887929af535c0fd5501a08a07faa7fc67b08e153f605580e0a9f7120428d54f983ae07c2a7bc4bb10c553d63a08726a9e716142cc81d4a9e3012c23954ef8bca13fa3fac67b08ed12163fa8484a9db11f46b154eb820e009aa74c4770cee13faa73c06704f1539609e851c97c3334430e47f58fea2f82a71c7430f0953861b28726a9bf19fc33051d1a3a2464c13f917e915f4ebc45754dba9b61552a6ed44d29b71ab4a6cc8ab0c39535e2bc850ca9ab109c0ee9498a9a717240fd54d1a73607baa67c43f042553360258474a9431f64a5054cb9ad61552a64c8690931531e2fb81730e561552a33d4672941531622e81670ac9527ea4f8498a98716b4399846b0fc553060b781b0a97f10f4a5d54bd802e061aa5dc76d0f0d52e63c38785081e1bbc100850f296f4ebc3f954b582e64eaaa59c045007e13f2a58c1ef295f172427154ad808e0382a55c4c10ca90d6e3a5835b0e4d52a632a94a7898a1bf428d54a583c60862a51c01d030d4ed69da8550a9431fc443e8ce2a93f15e40db46cd88ba13f228bc6cd0a2e1322a4ec4810a39526e23e850ca903011423941ab898217a20d2c1ab034951f62da8620a8eb160c3105469832a075c0fd450ba77a142aa28c45f289a1384a19c875112150b62fa845f28fa51329fcc1a3004d4f6e10881e308854e9605e8026a73f12fc28d53958b6a52123cfd2e50f3e0d129bfc4bb0a194dbe2e4850ca6cb197c97253558346059298ac40f043135262fe816f1a9141d69b883529ad74ea40d94d698b5618826b2c0510cfe097a6b1c4bb0a1535862f99496830b1f8c4db818508e9354e02784749a93117ca2688950f525032669c5b526092d560cb940c958717e4a4b88ad111b1f64a06487f8ce211c2275c79d0f6d12165f0888d0b5e121456184eb10fe414c6b48537286614bc6b084671aca275635c89d3890212b243fc4eb07de2d542428ac300ea2f842ff888d20a640546b4809b292e50cc66c931489d71214116849d97c2223424dc5af20e9121624d83ef16aa12146b0807b17c217fc44685af20a635a424e852b0a6235946b18605097e13ac27d93650aca02fc3eb8167273607d2275c49b17c222348298d69090a358424e852b1aca14c46b186150bfe274c4ea846d0f1a35ac9fc8cd311ce121c62a449d89362f8444690531ad20fbc5aa84851ac201ec2ff85450b5e3c5c80a938f1aa61d1c99c8099008201146a49132893712146b08be1111a16bc24d90751ad2089c29585311aca358c08484bf0a3e1c0c43f449b96aa12146b085a907de01ec5f085ff111a16bc9aa8141029a41d46b49497115a21a43ec84eb0d46126c24e847b08fa11746b293650ba61472275cd610b5201ec2d787190e2e1b1427593650c0a1bb433a94690ad14d962d794690ac913ae6b0845d008a19dc24c847508f611f4275851d1ac935260b685690e6e35229aac07b0bfe16bc83a8d690f1a35ac9fc840920c14ce60d5932980c6166a98fc46d0fc512162428be1111a414c6b48be1111a16bc4e989d50f1a52046b553158b5e51a4a0f448597c222342d78b5513a6275483a82270c32)))) (q (q (ReplayFast.packedGroup 6 0x39f632b8373009613d433b8475091a3efc73e465786e6091432b82469cfb3d9c33b804b09ea11d473e86c10ff24d2c14d809f01c63a9e08d83429cfb3a9c73e4fbf8cbe1a14ad182469ee71a143544f678c2a18641808307061a3d7e79d8ed71def019c05581189d4f3d8c09783429cfb3a2c2548f668caf19a432f866b0cae00a401780391f2e13d423a8e7d1a963f0caf48ea69cfb39f42548ef69ddb08bc157882710464cec9a58249048a091c001802f0072195c316865f0cd2199476682d91dda0c0414d4eed9ebe3bb47b984f51df31584ab34ecd9df23efa755c2451d56091a762c307061a3ad492e8ea89d5719a4766865f1d8e19ac762802f007239dc94b8eaaaadb3de4ab682cb1d7d588e1a38114aadb55b47c98d0b8c2e18646858448aadb176c2ec840f2a5e0fe41ac86172ada588cb128437083e3812b12d6230c2e186465084211939588e30b86192c4310cc2188419197555b630b86192ada5884643841d18fd588621a960588363692ab6c6170c32364463d84231b1554be30b952f2ada58146cc841f1c495816ab6952f084610dc6c9556daa5e185c30c8caf18fa55462108ca2aa5f185c30c952f2aa210b420b8c7eaaa3185ca978619190e104c65d552f885e10547e3c42b1b493ee62138d9899d7185c30c8ceb19ea10bc62b4f31845e0abc1248245048e00bc01c865f0cd219947988ef905ca3b1473b8eab252e3b32688c4231a213be67518ef91f8e3ee494bc5612be93cc67df82e51d8d3b4608a8ede9d671a3413548cb814a4d5a167c24f1d66232c1674d0b9a16111a465c24f1da23cc41e685db0bb2185c30c88cb0892348420083fa9a43185c30c956c8dc71b8c32a4d1f9a4a34842938d1e9e63184c30c82271e013b461278eb305aa3cb273ac3cd044d34be30a86170da21a6c38244db8c2a185c368868f0e090b3e30a86170c2618646348d351a5e33d407d8ed1022a037469585271e61093e12782cf05a23afa266c0b525fd0e3630a86131a5a14a4694424f87263afc94b824f071a13343c684da9a17176c2ec960489b7185430b8d2f157a037409e8d2b0a4e3b8a266c38d049e0bac94b86090c2e184c30c8d3518ce2aec06e813d1a522f5c7728e751dc6133426d81d7079e342421a94990fde1d8c3e7438d849e588c1c681dd1a1610bc0ff87ef27361e34309955117ad342e30b952f079e342aa97c6170c2634d4a6a9045115254bc2d383d3169954be30b86131a6a1854697852f0be21872668c59f2a5d0e3617386150bb6176430b86130b9e1604b108d351a5e344429783fd07f60d641c6838f081e342c4db819919a234cab10c2e70bb61764309878d1a1e0e141fe560586b20ff2668c59f2a5e3344100424fa52e093c0a396052c42588e30c861318ce185c3c68c68ac43185430b861301e634bc3c68d2cac0b185c3098f9a849f093c94b4f9b957a1e3455d424f8c26186411482e705d6094412785cf0b02046c06e839b073226dc3308fa31d2e3e6c7d48f971de2015c26b9604ac3f346c68b85271a295876354961b913a2022b0cc05d0221585e30a861315762adc55ac52715694b663098619044d4a962c785910c2e164c30c85811d83111c76052979d5e0b9c78852798d361e82938c0350489497630a8619016a019c08c43af875e4a5c92e831725490ebe1d792d9060249c21d7c2fd061649e21d6c3af0af60eb2b0ac5b90b7a0262b09c03708c24d0c0675611805e4b92b07c06d00ce1472b06c6cb059a2332b04c6852c11582e0519356ac13197cad19607806a4b929abc6c106020d0c9ab829aa6c3016c344880d860a0d0c9b0826a8c5718ac4065605805a124446480812c0721843d8560181460bec14d55ff88fa14ac28655fd94aa294c01355fb8b321e143c3869b078e09e2afcc72106d956e601f813b2b7157de38084870a3511b630284bf0dca11b427c55f5895219c40228476abe719b433a875eabe315b42bc861d19a207f2af7c5b1011a06040ea55eda18647d4161928aabd7523c15680af05f157a60228671095211d2af3c2d1009203a28edc2d32b81407e80f828905060a3480e501fa03e0a2c13f902ea03f476c80f55e5815e4e1e9c380e2a32b405c8ca827d230140c6af2828b04fe40c2af2d23504fa4162af1c0410131578690682b721a9574eaf095d3217a0ae485655d38576574aaf0d0d924220adc93555df8016005c0c4420584fe0a0c8fa40b3840a02cc08755dd838a024aaedc01900364fb2aecc67904b5536e2cf94daabaf031c09c55d58cfa0962ae9c2c323d957460248256a95b4ba4a5655cf8fae4e6c0f654d9a7365362ae6c895106a0e02ae5cd870526373aae4c6d1291d44de15c9136a3b70a148ed55c7832e56462d39590ab8b00740c755c38be605b4a3955c18cf20962a73c047031d07d634d94e683db07b42e181f4ab7f143cadec5bf0c390436086810b004d56ee02595b98156038aadbc0af01c556d645f86a8ab6701342b555b1809a01442b254d18fde031c2fe94d0ab5f1f8c4db804f030d56b62ea85d707f556ae00580e2ab53131c013541f8b5a507a364c6c90991569e2d684b4a8f70aa436886cb0e29466618291988a17011c0258564896f1bc423e84bb0a161dfa0d3c1a328f6068c10b8215034e12daaafc0492abd56960558112a71b14dc9c655a38d52) (q (ReplayFast.packedGroup 6 0x201eb0492ff1f791826053803506e60abc9388801268a0b3c200829d06823a3c30482d509ba3e0216ac6130c320b540684609813e028474e8ed886830b2474583411e0d0a7636c82af24e21fe49a5823f017e185c30c82910d7e028c179829b053a111c3048e5b085610b465d46099d321824770880706323d147d8889b80c2195e34d82748c13185430c814302290b3e14c82cf1f0a3a8c78e83418c2618640a68228859f029c14c82cf01460dcc157927110024d1401a858f0b22184c2c986190b020b8c747833f01a2132c7858227045202340488f8109b254547be433f8c26186416ac11b04523c2a167c2cf05ae0b8c7a842cf9f0a0b247b5429986e60abc05392710ff6209411f8401017e184c30c8329048e093c1798299023608a478e42998ff6209415782991f8a0d0c30b8619088e34bc7d783031e990a6615786170c320d0c1858656849f0abc30b861905ae093c14c8f6f06860c2c2238f5a85330d0c30a86170c32111c9968f5b06063cea127c6130c323992123c373055e029c93887fb104a091c12782fd0681093e05f823f06520a4417980a3055e49c43fd8825049e4d5c30a86171f620d0c17d932d1e89093e30986191d85091e200838c814f0abc1b986170c320b3c0538401067e093c17082ed05aa0a6430482470caf111c7d74609871a3dea123c2af05da091c3fd882510061e943fc934b05aa226c30486bf0536029404f866506861b7408d84cb01c6002c01f8eb51cf1182630986191ced0a661b982470ff6209430986190c12195c14c8e778686399608d82291e0d0a661b982470ff24d2c73282991d464d9c1c18e909ccb39dc772936707063b6a123c22f0492091412380390cbe19a47324e778d164d3c35f83d907063e4232bce8f1f0a3d4414c86650d7e3b6412393890d15182644d8e8f1ea20a6418a8ed8849f0abc73b8ea91d763aac3fd88250c123ae432b8ec5049e3b2a32bc2af0c26186432b46099d760abc2c785910c2e164c30c85810c113ad630a8619013e000c088824502364daa754c2af0c2a18641648f3105c63ae43fc8ec926961afc952868b1d523ad402e81430536027c088468b862a029414d433f814e100434592a50d16029c19f8ebb05c63b241648eb9059e0abc75e83151d6a3aa275ec373005e09143fc934b26ce0e0c75e4eb5861e0c5c75a92791d951a2e19f82cf055e029c20086150c320b8417682d51f0a3d441c68f7b0d160c541878ed91dee3cf2345c373005e09143fc934b26ce0e0c7ba438d8c2e1864223433f86e60b3c157802f048a1fec41287f926ea029c20086170c320e3434582ed11360cfc22386130c320d0c761c11b04523c4a19fc373005e09143fd88250ff24d2c19f86130c32046c1148f1d1e0e4d9c1c18f0c9d830abc19fc44d067d226e30a86170c32111c44d82fd06120c0c7af4e5b8c2e1864210841f082632ba44dc6150c323d6c17f82fb1dc23bdc7a2468b855e163c2c886170b2618642c08eb90c1318241a182fd1d81182630986190c110e3615786130c320b541c68ecb1d8a195e1a18609823608a4757438d849e226c26d8ec6849f185c30c8d2f088e3ad41818ec2814f55b432b86150c320e34157956d014e195c1b982cf005e09143fc93750ff62094127868b0c12185430b86191cb61b4469787050d060d1473e8f9308920ea47a18ebf80b209b2753c4950d5139f630b86190842107c6344e5b814e3e921c6c11b07191a2e19482f105de1a2c15786088d17185430c8e5b0156046408a8067027a3c0c17d8f068caf029cab68329059e093c1b986150c32195c17882ef0d16396c055829902323a2c03382fb1d0d396e30a86171cb64cb473e8ed705f63b4a73ec2ff060a3cea72dcf6f05fe3b9a345c2af0d163e9214cc6150c320a62345c68b0e0e3e7a345ce970c2a1864345829981560a62345c65f048e1fec41283430236396a32bc0a72ada0b3c15783730cae0b647658e770e0e3b1c32f82470ff24dd4345889b913634bc75a489b8c2a1864344826b00aa016c75480b502311a2e30a86170c324cb475a83051d5202d444d4657814e55b419482cf049e0abc1b982f9015e1a2c3fd88251cfa195a74ec6150c32226a73ec6150c323e9474b8d2f1e860c1476f889b80ba0462345c2470cca3e8a32bc2af1135029e1b982cf2ada3afc77682af014e195c345889b9d4e184c30c8e9711363c42732c6651d99396e30986191cb6049c44d8ece9cb7184c30c8f1711370734115468b860e0c3476f86150c32045492e813b1d0d195e32b8307061a0c2c30b86190d163b4c77086f3877a1122345c6150c32045409e925d1e05195e1b982af1dda182675386150c320d0c1c6c1231da1029e1b982cf2ada3afc7768329049e0abc17886570ff220049ba934b1136217c73e80a71ece185430c83430236048c0978ee30156044402a80671d663d1a053c2af1f2e00f433586d91dda029c157838d08c20abc1c68f670c2a184c1a1811b0c1214b429b86e91cc9182630a86190c110e367b386150c320d0c08d838d0c133d8c74e86c119d20a6c771809f2c310e3630a86130a6a14a42998e5a853304ecb0c40a79f2e123423184610a7e17d42658f671f7e1b046748299053602a4053860906860e34273887110f2218c3b386f70de61a2c2864fbf9ec60d0c1c6c5350719) (ReplayFast.packedGroup 6 0x105c6374edb828a045276cc3bd1daf1a541394ed38e360d522c0c5810c2618641e9822685331e4c14c4ed183ba51b2766c6731d93010c12d4ec581021ebc40045819d5e3b342c885811d8a3c441c983971e020b0c7648f1c9d8b3c441b986170c320e4c1ca8383072e3c047748f0d1e4200d4334824d02b21c6c3fc882b06a60d541d483d708223b12766ceaf06e6185c30c8f0b089a3c447898393072a0e0c1cb8f011dd23c347908035057a19a412681590e361fe4415835306aa0ea41eb84449d970accb054ec98e1a1d7a6b6c4df1ad93a8674b82871e593a167428ea1050e3cd2742c2891d093b1e3c68996846b3c0413d82891e0608d478c4ec5888a3c4a761ca431d831e3451f4ebd9d020a1c7804e8f9e523a3c1458f829d731a5413c4eb3996e117c6584ea381e63b3a73cc6170c3239e4751833f068b0d1465d4ea39cf2185c30c8c9d1c0a396e2178df29a431c6c0ac8352846b1a54030827880fb08d4200807d055e0dcc1c9839507060e5c69086170c263a947514d218c32185c2238d210752396c7978fb51de63e2c33480390e36056483a824c9cb7186472d8eb3086e10b46514eb38c2e186465d842b1c49348630c8617088e3accab58d211cb63812759cf2f1f6a3bcc7c5866900721c6c0ac824d0ff220ac1a982631e8a0b3c13887991f62019c7ad83191dc13a161468e849d5700d41264e9da5b23c2a181cf031e0209f474042cf8d3609ca11aceb9046a3b7c7bc82cf079e0c0a743c06704e10c0e03e85db0bb23e4c1818eab07f20fec150838524ba3a74743430386060bf47a1925d1ead396e72d8eb29a1710dc71242cf9d7201f430b8619088e342c150925d1d3a0b3c7438f3d1d1e09f47944e879d0e09ec1408e849d0f3a1c1438f229d772bf43c68afa9d7308d430c8615068e045473b8ece85ab367c0798ac8846b08d416a8f929cfb1af436e42d5846a0b5430c8eb9084210b421b8433194639f464e4eb98c2e186475c8cbb1cb6106473e8ca09d73185430b841f01f6393216ac2350c2e186416a8e7d1d72321cb028d909d733ad463f841d18f53ad621184351b150b5616a8eb38c2e18647598d99084631f2759c6170c32105420b8c869d57185c30c8d21190e3ee46c84ea98a124bda752c7930f1e36fa751c6170c2639d273ec5db0bb24f4a11ac07d0c2e18642248d0b077a0b3c11a889e9ceb368c3c68da4913f3cb47bc827b1e8508d668586190c2e1124167844706b20f5c1d482af06e60b341c68f2d073a3e8c7c48ef1113e4dc411a4ceb8d2a33aa673c06104e9315e0308270859f0b4c16746098d2a09d21c6cfa90eee3e8a167cfa30eee0e6c7d4424f849e0b3c79182891e950b3e141827b1e69093e7948f8304fe3cf2053c8f70efd01f61278e75071a01f405380bf06e618241778ea31f26186473e82cf18ae106c6734ea38c2e18641f684468c1318241a38e769ceb39d41274e9199761e3465c4e7580fa176c2ec8e751cca0fe47c98e798c3239e4745c423083a105c64d4e798c2e186473c8df9082a328273cc6170c32104420d8cae9ceb182430986191ce939de30986190451399630b86190891182603e8f10871b01f42ed85d90c2e184c30c838d070a0fe4304844899d709d400d8654900f1e3468e438d80fa0e3430986190c1339d4788438d859201f430b8619088a3e4a1a0c42f1a390b3e30b8619059d01f61c9807c859f105420b8c6880fb100403e82ce867f10d42148ca285ab185c30c8d9318fe10bc6d242cf871a3cbc164c24f1cb633aa14ec78f17b10a6630b86130f1e34d2127c6170c26091e68e878d1a3501f605380bf055e0dcc11f803524e220043d7829d0592091c12782f30db20a6403e8ed8849f091c164829d06e60abc053927110024d1401a86130c320b8c12780a3068e08a4767811d01a2132cb0b8f16849f0abc7b58ed70142047406884dd1ec5091e30a86192c460b2414e8373055e029c93887fb104a08fc20080bf05e60b3c123824e859f0dcc93888010f5e4d1401a86150c2618647a8833f01460b547858227035e021c7c085310a4a34b2164c29d06e60abc05392710ff24dd420082c9059e0d0203ec6130c32015c08e807d035e089c78544db80b23aca1a0c6170c320d042238f7a86830d046754345884e38921a0c6150c2e18642238f7b2ad60d047c386d10e0a34bc3418ebf1e790d06190831d1db2497479e42cf853a0dcc15780a724e21fec41284010c2e18640948e79088e0d1472d82cf1f624bfc26d8d2f016a3eb47a293611dc10b3e18683071dc249747a2429d86e60abc05392710ff6209411f8401017e185430c82cf0db20a741a0860905e639dc403809f01423a2c1a1811b2c323992745c6170c32111c74e92ff1dc20c2c7734e778ff6209473b8e91071a39e47458e989d23184c30c811b04523a02745c30b25fe3a9273cc7fb104a0abc1a14e778c2e186405a8e791cca111c7488e98900f029c05f823f059e1b6401a8373055e49c4400934508020a741a082f30c121fec41286170c32201c05a84471cee13747328e8b1f563a461848ec09d1702d47714e658c2618647324e778c2618640688e658236047c1148ece900f0dcc9388801268a00d430a86130c32201c068811b023e08a4b0c8ece900f132c26e84df1f6e57a40228fbb100e123423a86390559))) (q (ReplayFast.packedGroup 6 0x41d6211907489b70a0426d5677883e108c5b45675a08a4ee2b39cc0b02e63142b38c23d04760fd2b37c16728fd59b6374834705f1126623e8525093159ae07d8512a6c34d8401356698f0a3e7c9e85409833210c4a045667868e1212b32c5d52cc711043c35661886e366ab2fc46709f54f2e9e583dcacbb0174013535f818e117c46e41e583ca4d7aa74d4e909f5596e0208188acb317f406581f2a68f03449a386dcacaf0cd409b4d89883e3622b2ac86f1089594e335824caca303140f9564f987614946244c119822149460a564d80ce043a285c50b01c541de83b87030ba6175428d964b8b2a1e12b24c52529d94e7e23384b0a3cb180c8f2939eac8f275c17954c9a99222b2a80d501109159160ca903aaa0703cc25d950303e5590e5e4833d150559063d38850ac7f1174258563d882a106c6e0563b88fa58c272dc4351cb558a625d9628ac734d3c0134db78e0636dab1bc6d90e2958d63a89458ac6303cc25d9630a9d70b44a7556338cee11c25b1c0f316c558c610094b72c5158be36a84c8ac5b14a444053b5a63a17a22bac0f3097617ec30881dd082a1d940ff93b50fde15d43e7562ba582137c86a56298a521432a86c5330976543266ec5ab19b9589e2d98481095d157622c855c827314cc09c56258f8a04d2a99c4810b6654cc9e956238dde146a83bc70320ee18829dac611276958663a78784a76b12ec0798529276a07ec2b996178f9e1fbab05c4bb252d5826211841b1c3158163d78080ac0333cc19683eeabff108c20f8dbe9d7b0ff475e83fa9ac712ec43c88630ae6358aafdc7030a3d579e03d81b6abc30124a6e55dda63609e27c0c64f0c96116c7c040e580160392aecc05d021d29e65a4807914f1537e02894deab9b1b2c15655b5873256a6026825caa4b0134a92557382be0dbaab7c27104e601ac98d556d81760ab22dfc6cb055513a611b823b05dd139627285bf09d155ae0af838706d9559e33c825caab703cc286555780ba024aaa7cba908be2e62770c67d05ba3b82aa4c67b00961982a9bc74f0f1549c63089270aa531bc407a958caa4b19e412f54eb815e0392081c10329d554264eb84b0a9f314a4a5c54dd8cfa0972a6dc27d07013e5e30a84811f2d114e22995b4a99f10ac768544b8e961944a2554c78cee559aa41c061012d512e2408c711e460692a17c29307b941d620d84151bf13a2e7459075195d50b6005800d021d4f4e2d993baa76b12ec07981fb275752dc2865389a57649ac1ec92aaa6e311642a3859aa6cf036406d8026a6c316c40bf9482a6bf0d749a75357ab9a1a4a9a7c19b02c94cb6942928f0a9e455a988c583285d41d620a9074a5b312d425786710cc14a9602e803f012d4a5e29f85f50f9d26364c5898d004d021e4b8896f004d02169da8496800302140008086a4e30774a84499d933a267c013522f882e104460d51e58b06188a895c6230b06161c28e85e50421423e2fa955aa0eb104420b8ca099d708e4675504185064d8281dc72b2755407e2fe944a9f8b065caa74fbf8b4250b219fc41d067d3ad621b8eb49f7b0accb004fbb808257727dcc5ed29b5150e1589572897b0664a92447f8be653e20adc54302b5115622a84bc88a7114c23f4f898c2e3e22783c67b1e0d3ede03595fa9f6b02bcaf34fb18086095a7d7c1a9299d3eae2d194c6849308bc12448b7859a22da3fec0370ff93ea62cf85ed29b93c462d58f109f4b0e94ab74f9f86be2f1a3a6c5210a3e1224ad447498e9a1d2462a93d10f113e5e2a2935e8a2f17a405b85169f2712ec8204f9183c608427c5c4bb2bfd3e262a384590b7a1d0c2cd4f878f2628ea7c2c4130822277a7c1c5ab0c021f8a7c0c7730bd13d7e80f8f5f06a24794143903a9efb57849334f798a8e11643ad87530b353dd61f885e89edf57ac1784f47818e423a528c74f1e8d291e52885270a62291a528ca510a5629127b5c45708b202442dd84ae9ecf1494a944f6388b61164a964f5fa03e41448fd827d245d3d6e22b84592a913d5e0ed88de9ea316bc2b24f4d8b7a151c22c87471e8f06842cd4f459ac24c449fe4f4382e605b44c64f3d869a46e279dc1770bf24e5a79ad12b06ee4492798ca3308be28ea796ca59149e117c5324f238206131c28e45c1a73623942e087789e271bbc35187109e2318042b24f078ac211da46fc5a311bd3bde05a95409d433a847bc4ef39a3a317421a8d0688f3012c33b84789de314cc71e4eed8016003408c4ee78d2a19cc12d800b04e9357e152948f001a357a452c3cf0891203605795568b0308f411d83fc86071c9c32a42c98dae195214cc05b101908c611888a4846b0a6416482350b0201f4773814902960c0a773c23500fa0d22181cf031d020c0c1428ee31e310b2614c8581046a01f41a4814902960b247808e8105163c64772c695079e09ca75ec35908913a760a495369d1f0184049423585320f4c74e83cf07a60b2496c82351d793a167428e8e9dbf190415442c98592160403e85db0bb20e4c024838504b60ff431c953a888b568435342c98c32185c22282c89cf30124aec4d5f8c72096a164c2c91dbe160403e86130c323e4c6af8e79066e3de41e68f11029608aa164cedf05923e4a771c6731dc3012412d4edf80fa1022222c3cf0889053e030814e9abf185c30c8edf18ee10546af4edf8846) (q (ReplayFast.packedGroup 6 0x12442304f1b8b6e52121e2c54f04ee0f1439643538eaa0d4c8cb8f1d1e355d7e876917d062a45d2badc5090a7146de34a8ce6a35f161c1e0975c9e3b1d743ac869504e609d41e0806d1e393c7e1ba8379230d3c7678e859b0eee3c8278ec7771e3d3c6e3868f1d1e361a543ae975d1fdb0f047f6519786a646bc3869196a35f1d64bad51a985b60e4c12c4f098d2a5d721a9c7552252462c1a9975e91ab1ba427e43538d2a3c2c78487590eba46dcbae83a9076e0f3c8d489d706f2056438d91af06a6199c2a788d4aebf462c34a8f0b1e1244a43aa917700721d643ae91b70cd20decbae83a9076e0f3c8d4815906a620ac3fc824d055e10348d5575da69209e4035859aaeb71ddc8cd533da67a09329edc26321dd2b360938509159946d69ed8448a3335d6c8da919921f55d6ebad830d063e462abadd0f1060e43ba8c1d1830eee461a778cef115f55d6607080ad04215d5e00a800d012d5d568bd9753a35609ec8c75751aea244fc90a837924055d46ba8915d06ee45b2ba8c37b06ea4ababa7c015001a024aba6d285241609ec91d574bae9600e401e9162ae9744fc01d920a8e3b1c7439183a68957074c255809a82f305640bc43538e360d4aba4c66906f600e41255747814a33a407f87c11025001e1358007053556eeadd95b9095d5d162f38218ae87108c470574181f60664100573f84424fca9d0c5a927415cf62dd855d004e022c257573b8bde14d4a4b573980ba5692b12c0f329a65892a45d48b211d5cde0b9948b1f55535e43c904503ae535a9d5c0fb083e07fcaf893aaae6b067c10d8105042121760bc885d08c95cce1da8368aac32bbcab08ade87230e449735731802e0074089572f801a5cba9efc36927be05840ea572f816a5afab96c72b2db53a16ab782730d2a3a12b01c0b505590c960eb843706495806b008331066e350a9acc43d03c652ec98385991dee086214bc65d09260004b01846084d30a5c9ac8268ae57559c17a8256ae53010cb93c67304b95c9605a82a4ae47152c2a2818eae431c841b5571f833a4d34108815503be20e2b8ec1dd0332109c10154d98bf6031ca6c9552ab530e94ad4571b80ae00ac08e80809d4f19643448ea6ae3307340495717912a1fac0f656bd801a044aaf6d5ed2d795c5603c97138a66094ab88c21f0c513c5e09d80ab0126009caec81df269d3c5678a8f170bd15b662fb96d8ae1f098c193570d8d961b1c1fd570b8a36147c244810eae13005413a57079ea21ce2b82c39b29b95c0e1c98256ae03016c182826aabdb5c04af682bd21b15c0616182bf21855af690896bd2bd95bfe98d950eadfb1cfc1d956fb8da6523ab7cc16d11c15bde25d852901ea143cb7ad4432841553eaa78b9eade31514b7856f398e23e5cb78c5490e71085e10e819d27b6085ab77c53517c212f2b76d4350e9e0ab43698784a2570424895821f0ba6175c28e859704215bae10081ff0af215ec2e485cb0a264ef43bf56e98a5e4dbc98f95bf915256fa10bc19d043a085ab73c76d0f095b961de8270adc700ac32c84df2dc3124c23056df87da4bfab6ec06500d2166c0e585af03195b6e0ed94788dab1b5415456d982de2382b6bc1dd082a07fab6ac3d114095b4e3c9878d1ca15a5e3c687931c7d56fe10081ff0ae25a5aa69c879208a534aa98c33d2a614c7e3f995bf275e15b428850758e6616bc98f4e8ba0ea3a2a895c21f225555962cf95648bdb167c2f654e18e965382847c5a1211d4a9609d92a4aadb1b54ab65415a82e50522e0c5ff0b8112de29284b6ada3065ca014d498b463522a89c5a12a25532e2d194caa76714949d94cdf8466337a477c03111dd4ed62d293b4ad9f15dc3bf53b58a6e03cc9da56cd89821b5a1c7c38f2d971c8439c56c988920fe2b63c76d29c55b161998263103b20743f953b588fa4ed29b7c52f26dd5b0e75a8e0508623692b60c6b3090612b22e1c0fb0b85338e29780f30b4a230423e88a9276a21e467156bf85ea559c17756bd858242b2b5dcab900ee348ab5cc6750e7142168428129221d5ade2a5854906d95aa607d96a8ad6b33b407d8d16ad6716bc2b356b18d7212c2b57c07b271d5ab600d802108b2043c28e536f90f24114079820103fe15e49b756ab832a0802b52c6b72d4953ae02494eaad53107c10056a7885637ca09bc333026d5a963588654ad471ba427f84fd098255b44eb82f6ad431c0cade569f8dd213fab4ecaf30a5e38e2b4dc5370a562bda42ec7d110b917b62f68550ad330cec19e83eeab7b12fc28f446d8a8a185425f95f708d911be2378564aa43121c35054d381e6534c2bc8510a80b0774a9053b58fe641149d788a92b7a1432192c1ff064a50143f945c38f0a1e1c377840f2b7e07fc2e185c90c3a22bc287446d88da4ed2672c655263a3392b4bc5c30c39535e25d80f329ad56fe3f99045275e22a4adf552181e25482b4ac14b0e315a4e2438520ad231ac4258436386c60592839d073243609f4927568f890e166ab46c43103ae526247bc8f704055a2e5e393d0ad1305bc2aa56878022008c0c344d389a64a5a2b5c9b70ad616b49a947498e921e1ab42c5311b355a0e33b8660ad030ae48d04f07968e09045b6404f809e3c1a6c4c41b1b1159fe2c1851c9a231054688567d809a095a0f2c17d03c959ee20d8423183559e611e82390795) (ReplayFast.packedGroup 6 0x97c8d18ddd226e45d415783932fca469c1c98663091a095c42d82590016003c0268043212e18dc31d8673224e402c26f91a50a9e09dc42b9375105609b48d38cff050a462413c83a9076e34848cf4cff99f6158c67f4277807609da12fd13722ea0144157867f2fe6097a6eed13722ea1b641578ddd234a3384771919c9bbb44dc8ba82af1bba56ce0268ddf8732095a6eed7ef201644dc8ba82af267e468c24986d9224e5fc4be9909709be5b8c42b93752e06003c1c995d504b2469c31d854f1bba09b61bc919f06da0ea41db918900b21a24142826c9bbb377c6ee86052b655fce1c991a0afe30124b8191a0afdf44dc8ba91a1055e010cb81519d87265f4a89bc2af057e0ae4161919d212e44dc80597eb82920d22bf4c05f0386024abf3c01501c15d2601f975701c1475e97480e0a26f0abc36c9681057e0ae4bf397e9226e4eb48eb837b2e921fe441597eb0706467c76997ed87ae1022bf5c6d91d365a02769c1591da55fa615786d92fd25a02bf3d7e72fd30e5420657e7851609f41a991a4afcb0abcaea57d3afa6426a8ebd1a70572475a89bd137224d5a06b4091c6afc71a2413557e18cb61a92befc5950ebd5f7626c812b15fd5f6e3af87470e820db2becc6490e715f5e1cd95c0afab137c2a78b9aafa7471c15d91a0afa30abc1a457cfaf9e425c1589092af9f0af41599174af9b0abc0734f97a67e15a2235c48113a63e5ca53846b19a95f2ea13844eaad310540ee9568aa7b16cca9e94faaf635ec484755b380a256cabe4cfaf0bce4e12be3c22d04520674a5257c5883620cabe1c5f902de105447057c180ee14b409953f9a7f2166abdfc47d0a5a1442bdec5df29c55eee43d887d0d5a20ecbdcd4230aa950ae3a1942aaf6f1e343c98ddaaf6b1d0cbb3875e9e2f017401f8f16af670cb4227544d82de5132bd8c88b10f25922bd7c74329755eb630085ab0e6e3e0cbc18184a80706540eb9402af57059cbd356898bf25a22bd4c4670959514ea2981ecaf4f1cdcb5957a5807e0254bd1c01501c507be2fc816f03dd5e86378877eaf3f17f4063962caf3b1d0ca5f579ba08a5442bccc1e3033a086c1095797833a086c7c8579584423c6abc9c0f12f2310dc0ff578f82ee5592bc6c331089d5e2e2e8859aaf1351740f9550383ae031c2949502af0f535c3f05785a80a4e4caa95399889e4e649f0556982e655a2367c6cf09911f2e3e58850af0719c43af57818c6e1a3c39c875e911b22343f2577f8b2a12babbec5b909690c960788324ab5319f4ad455778e8655dc99056e18cba5b82bbdc1e30eda10f41fd40078d1a1b041898006914f4dd49a590490c62229abbcd269247e0c4488c5777a6b6478c1429072a6b708fc145907284d74d6c13556f589765bd42865775aece1c3abb9c53119a15dc682981c719b91c96b5b92e70e4a17a2b87c3332e1d5dbeab882ef09095a667c48a42a8c305bc03d948aa803103ca5d8c7a815b02b407153298032007c08940b7816e044a6c4d099023a403263dcd411b12326c2098c7a9b13104420c8c7c9a8721843d8807e94a3185c528419f833e4ca26a0c4151b1134ee69d91769a7f0aec8f54d3ba33a0adc84c4d399b2631fc2138d8a834306840ce844098d710248d54abf9a8631ac55f8b4e9a6f1c0ca714abfa72a12145ed8221157e16dc1e99305081a34fc07383492d325182635cd4317b612142da93952802087c63597431a7634dc6a083cf1a71350624293952802087c635841b1066126c6a04d3b82da4e5c69d8d38ae8717ac3104d3b82da5be4ba184151a8a50d469d5401835e4e541119401032e34e424285b50c4217549c2878f1a89500655f85b5093618846a086030b4605bc69f80c7280207b2bb6c6a30ebd5da6a1a96fb2b921e12552d6490b4a17bc5525575829604fc1084543aed255d42a19254aed347d490882b523d95d063859766adaf1bf4a7d553f88fa14b4079953eaa131ae4a848f5eaceb022404881c32a1d55ee0eb9489287e15c4b3a87e0a87f17e4a1f54418a320452a17c5bd0e86067430c821d27e617442ea85d70b36538c9b48210a5f7087478d4edb841a3b6a7f6c1d10382166a587c1c9161d2c4616d8fb0961f01040a19556961b3fb4ab74b098cca0b0cb034b018082063a57cc92115f12bb623e957a95cb076ca174add8eca50ba567c76525f52a96457861c924324845874a938aee144a490c921154a184454981dd0eca1e3c58885b52ed24c14377870316122b3c58685fb01f612ecb6b8ab98fde1fcc3e793af0ae6144a549ca9315da4e543b68921154a16d43a194bb2dce50d420786ef159e2b940cc93050e062c2458680fb09765d04a5c87f30a4a4ebc580851304461ae423d944092432484549c78f1621248e0368274924316d4490892327092486567892106622ae2490c7430b6a24843c389238baa1882490cae50e8616d44918921081e10f42278aed10921d9443c9769260a1c0c37f86fb0dde2c24586964915262c0456e86b927ba1d7abb5c419089e4e64ba04a93907e4bc45495769a9c61754a3e8b0eaecf4f5c3b494e2961f1e4c58757658b6a1d0c3af5763a79a5262bb0c6e50ca953262d2847d0a56532430e56bb82e6522a5cac7430f150b262a385490bba177c1644a7994f25aec03d8075160129e653c8b94a32f19c423b4f1d89ae))))) (q (q (q (ReplayFast.packedGroup 6 0x874a009282880b51f41ea9795069210341f7861b157e121419885b50f4e1d0c30b85d10baa175ca7186ff0e0610142ce87590d7250bc9ca8441022a07042c08f8928565254319d227221a0c4492a459d8ebe57547af44058b6a07340e1819f0c52543a193c1f90c362afc12f83ef079e0f44a1a8405090a0cc42ce8b5116a6104c1938b3128fa180458c957b16ad1676242825f286a0f3c20281f90c362afc2da87430c2e1674207841f08262e543c38c6f0baa177c2f381a9279e166c9b482188b3b0fbc30d8abf090a0cc4a1a83cf064e16746a38c6f11762f7a2cec3ef0c362afc24283310b6a188422785eb1092212c822939b299e31b49fe8bae878b1754a3e4327887e4a0cabb821f069107e60fc83d1090a206c12f9435079e10143c989d913b62afcb008d5d08260c9c1e28d790b3a31d442e85c583ba1eb22cec7430c2e10fc9c28b95250617542f386ff2e8240a43af43c59a9a3eac1e28894864f0f3c6a684850b3a16bc3ad85c51af210fc31941f9864e16f424281f910371e4c5ac41f987de0c9c0fc84850b7216743c98d571ae201ec40d481f88be4eca40dc19708320cc4a31432784be1e9c19381f88f4f185c16797bd2add0c9e12f874307de2f942078c772dce10f424286ef06621c0c3c98d5718ea35dc131819910ba0c9c40f881b273a1e9c41d8203076617245494c7797ca097c242879307de1214198844113b2276c6ab8d5d04c631dca7197b50ed2353c2028d4d06d6359a6a7c3d30e6e0e5c1ce8b591af245240b78be298ef276c4ec87430df61c0c37f8c7727ba50ac3af83830e16489a63bcd5d1aae185c1ea84051a9a3d04913834d069248c410d967527bd2f9612f83ef2f5e12143c98d5d090a104c3a187870ed25ebc5ca89d913b6355c9eb93d104c61d7c39a840524712d6e1318425247117166a68d5d18ea55a46bc425f890a1e3c12f457d832e4e8212fcbe50b8a097c24d8d7a84bf171412f8b5b18ee075c2da93051aea35cc1f785a128c252242be4b5b8b6a4c146ba8d7307de2f9424d8d7b28c24bec5ad425f84be12126a1c16d2b15097e2e2948d07de097cb88878f1aea2f9456280c70c524f3c10e860116b635ec0b7807528a5097e3c785c518ee350c6ac83cf07a22d6c0ca93cf0c02097a6a1c5c5279e18045f28d7b1e765f142bec57d07a62d6a690c1c91a9612ca67fc6b9277533662d38fc49623169c46cc197287111b6302846c917717fcb7c48b9a81255f425e43db87b60eb242ec0ed01f635dc38195fb0a42178cb25485983ae522242bc5fd018e1fb2416c5352a2d204e03a94728f5b540422747978be6515239ec1d72a7d1cb62fe95028d4b10449ea468780ee5aea31acb5527ce51aa319c72b257d171624287930f1e35f22bec78f1a9d150639985078e5e4f42268d641089d118e2ea94e2878b214c227435799b2557214ac5ef0c3909b60eb8aec84bf35ec81d8d4e83f32afc3c98484836b0f7c1c1836a82f35c2c08a40fd99da1e4c679407f8a3a1c1201dc6712999001601d825f05760ad489b82af000a45ec99f91c0800b0014462933f213d001614a917721260d2432c86bf0236052409f900721da45fc0528057000a461418c850925ee05e407f4005a00e43b424a83c522e6015c0528efb1dfe3c0477e869b059e09d41d483c3076e0f041de806d22f245f4baf859b07b2167414f8811102620b445e87ad0f8203fc07e850703f209b4319868706ae225c00281590faa06d403f426dafc209b21e2c689050a1aa4b0d904882f3211c3e1403b84be0aec89b82af02f200ec14ac2950726338442d90a2852b1ddc136d3ad230d056e02b80310cc6124478e81251a85020e2a7866302b21b6c42e403b82f2097c15d82b5226e0abc01d848d0926123c041839310b6095c0218fcc810745dc849900701065d220a7c5b10fc5020e0a49014807705e412f82bb056a44dc01d9177118a426201dc25f02f200ec15d82af010623141c98257162209640058fcd0c6e09d484a828504d9020e14a82bb0d7e0ad411982af118a0d240a790950d120c44189907f02863f3401882850105053e0ad909d069e41fc18c90a50d36053c13a434f877a3a1a0adc30f062e0c5484a90a524f241fa01dc6a304be0aec89b86d9055e424c01d917302b643b41a783c506325d7c8c28453877a0b3a1e2c6a308ba0d240a4917f0962135c6d3434f8996097c89b82af0db205e435182bb212600ec8b9815b21da029435f97d102360524803917f00625b8442b93412696221cbad9185059e0ef4204975f07ae0a7a0add2790e1d00ee12f82bb0d7e0ad411991370d1200ec1a79007050a056c1369049052a0c4c041434fa26e097c15d909301c30abcbf5403ba26e097c15d9093055e00a4018803b200e44940a480e103925d3a0adc6632c39020e331845100b20f1445c88bb117e4dd431a879710b21ebc75f85411e3a5b8423180830102065c1a7873d09a2168c0b481350f8a1f2443c815b0a1e1714229857c878b198c354426d8d12124c331961d046105e636c913722f65f4c024825f056a46ac33182af04ae3b8c7708373238a472c136912d00760e148dc871b02f212341e241798e3600ec2a786630d4a1cb424988d920221f4c0a48179035e026a352c03b0cc609dc1e2885f0c6622fc352426d855e01246ef425fa342) (q (ReplayFast.packedGroup 6 0x77420a89ab0326334c7ad8953129e24ec25d847d0a4a03ec28694b7040526264fd861303d206ec48f8f4d1312334cbca8a0b0aea24424c4c9fb03d206ec48f8a4d033207746698f5b1312291407995190a5a1fcc3e49531138929363b281dd0c1a12ec52692970fde4bb2526c5fb0aea2934bca8af8949b115c788860102ce5cfc9cb890493f707a40dd879306e20f5c48f84570a8e11644ae85bd13f612ec3c78a6b0e86294450b85750bf6249c7b58a4d2cc614942ea8a5714c63d444ca8167272d295e2fd853f08be168493884e190e2222c27087770aa127ee3c98a5703d206ec3c9899506e225740ee8415123e27ec49380f303fe411442489c9067a113a4fdc5bd0a8e11647b589fb142e294451b49fb8bfe0f5c009845b075253549cb93bf0fde059c4ff939b2f4e554c3c780bf14d653a43a1966483d31e4c1b8891f03d2283c4fd8a378f1e29aa4fdca0f13f6284e3c7899693f7283c10e878f0ae52626bca891c9253180c9f948dd8236183426584bb0bfa407c06380e30fc23ab4431457388ae004c010881b19a63d6c829892914b2038c79680c7213d07a64ae881b19a63d6c49b892d11fe254c4a7895903b6407c22f87e710ea5e7a0ddc91f0f2626cc1b88931004a008430983d708ae151c6698f5b2f2a26a44d3890703d2258c2fe80c703b607cc3f388752f3e117c4d78f1120a618040dd8f891f010dc648f857311ba18641b88193032e27ec0ed8793142e377c4c485b914c629346dc83cf13fd0dc648f857311ba27ec509864f123e15cc46e81af07ae004c012879314c61e3c2d78a6b1bbe0dc450b8a370e6e061c20389ff02da0d348ae4a378e8616bc2ff876503b6183422b87e30ad21d7c2ea860502ce1ae4a718a5728fe293437785251ac61f82509c91f0ae6237444689fb8f26265246ec1af126e16d46ef881b19a63d6c2e688dd149218d450448dd91ba065c4fd48dd9426244446e8a0a93f7076c00980250042006c4468af92bfa407c9f393a08b9b004c01280210036021c4c68905130a26040cb85a3274201dc22f87db264e12622b9c1af0f1e1e4c2b989b513661d0c770819312c624dc44689ae8ae71e4c48f85cd0ae63d6c526852513f515ce3c9891f0b9a4f843f993af0fde07743b2857313f7295c51b89fb14c528de0d7896788ae004c01285af0c0a259c3f145738c1a12ec2fd87cf0ae6143407d89f28b9b1e3c2e64a238c1a1f3c2b9955a923b334c48e45cd8b6a184c9f087ef273607740d78013004a008400d89370b9a263453288d10e8627f41e789348b9b4f843fb81dd0eca183429f97c30bee173466984bb130927eebe18994852b149c14a493788ae004c0128f11126e3e0a4f7c1d727d250ea4d5c7471dc126262d7874726e1255e2d787370ad1247e4c48a3713f6255c3c9878f14ba297c3098da70e8616d4770819314b61f849cd904510963bec51193b91356206c6ee891f1f0a27bc77ec335089d3beea1a94bf1269296e2ff947f03e2288c0eb94bf135527ee4fd8a5f0f1e28da4fdc9fb141f06747c449fb88b2151c77d8a5d0b6e29445078989146e115c4d589fb14b63c440b385ff272d27ee51b84590a8e3bec52e85b714a2283c4c489ab1e760f4c4fd4efb8f2628da0c1c7370b62060a770c6130b6a4dc275fd68122f5377e3a38ddd8c3206a49b84db98b4252226d3c45702ce05bc7888a5a9afb075ca6895109af7177c2ec859a8df303cc6dc46f79b7e104c71a46318dee18c437c4d7980f651ca6bbc5f31e8935d616d83a09ae71b9c9ae4d71908e20521cfc04d073e095a1c7c67d071d35ae25d88630fc2407a6b3c5a11ad6423a6aec11f1f993566b938d57ae0a1d7a6aac0ab2b5656926a8cbef17e2117c5fa40e581560394ad2486588fa117c25d849910ca14326a7c87509c523760ed85a908be031c0b788dc9a9b40643bb901a9a8f408c14091de98ef04242904c758bca13e21d8c1970761060e0c1856889d7060cbd340cd89d60332637c87109cd31b67eb948121c112de39f8433096d31ae0eb978727f52f9621f953697bb031ca294baf81e614b423e819529424e825abd2fd27412d465a882ff061249ba5a8d12105fa442a598c5fd018e075c3f692ec9633103cb6c4aed841a0452560c5950e8252a223fcfb70817102cb7f40858b42117c292847d010907f60eb847f272607f255fc5f708092a4e4458895106e20d4a6d96fc87231c841c849db81e64ed49b795be87430e84aea49d98b5e55ba469c19711a5274605592e2939f17bcb7749698be6075c5f09430911b2234a3549678aca24de39b8186926b006c01281ad26e121762958aec8b3b5f2c9d044058b4215520fdc1fb115215c430e43278e862e54a93878684bf599431041f9880a0f4c19381f904be0fbc30d8abf090a0cc43a1896710ba500424d893512d2273c4e8859c926b24dc49a859c92d3065c2278849109a41143ec92f3281a31ca42ec743297e10243a194bf07de186c55f8485066216d43d3930510ba489c1318d511aaa104c0ed8c6b089e087c4258ac12736407a4b3c3ef0c362afc24283310b6a1e9c3a1896717ba25a4131859d297e1024913885d8692206e10f93948b3b16d43a186210baa538cb3186ff0df64f743af86b52cd1101612f81f9064e0f5420683ef0c362afc24283310e865e541a484052aee) (ReplayFast.packedGroup 6 0x7a43c785b50376004c01086230c06038c1128a2b1442283c7ad89c5128508962da878f0c46377c48f82252f3a15cc1ab437192ea031c51043578c0618044968f5b0b990a560f4829508ae004c010801b19a63d6c0718919146628bc4be80c706ae08744a58937012a01dc7988fd486af246451980c708ae414c798909e852b021c51f41e9810e07a440d8a3e83d31e3c0f442038c06189a0f4c087037607a4bce881b145107a6043881b14d5021e48f84570026192c0128645010e07a41018619052a149c1b885c71eb65e7438283571bbe0f3c7a685af1402061c4af8f2d1e8645ba1abc5ef0a4e5e747ad8a4f0b4a191400d8a1904f2237410d861d12be0d5c4cb48ddaf3a17bc2938f5b149e16944fa864b00422a9430e88a910f23e2c0768319063e46648c4834705510d5e52483568b8f06ec49e43718ef6293214ac1bb14422564bce8a588407021c0dd8203052a2684b6388dc852b247c0dd80871eb6291c101860d127a5b1c1b88941145e28cc5218a0708fa16940cc84350e7e0a544549045112e171ca4c4941810e3d6c523879114b2293c50c85ef0b4a1874454904525e6265a489c07129910dc6b6383710b4e0654489879114b20a5445490452d5227d2489ca43122627a21b8c37107a2252a1b8d6c70f220f444af42039eb6291c0dd891f0dde0dc410189a9154a269a101cf5b128229142d28a47123e080c4acc7911465080e52c87430eda080a4a0cf5b148e247c3778aa50bde12ec7ad8941145e075c9d589ea92831e4c4be48af915e33421b8ca21143e1694b248879131107a604381bb123e07a44a0893112b224f4377891f06e21d0ca5d840f2dd229721b8c6ef123e0dc446e49598f1a25644d096c71369256649e96c714b21cb47634953866a5bda112c19d0042006c11249418376294449ec7931439244e07d86f1086e4c7cb754087810e296c0f4c7931231021e52d861b03d2358c114808686e307ec76340878036296c0108d630222247c4898013004a19144988ecf1e9a09e487789410b32254c043899d04c62662043c91f1226254c498801b14b60084088864504f243bc297864b127a021c38295891431021e30d8013004a008400d876d140e0dc4043841f12b124f629784bd263e1bbcb73893c92a724c4297861b1336277c4a989f50eda27a41b8896b083625660eb95f12a0d254e297843513b63d6c4f54941923e358c498801b14b6008408886451d9e3d3413c90ef0c963e2438290fb127a1e344fa493d8a5e1bc418e89b513b63d6c527493181e6254a112c1131f2107a60f4822512265e743c6895e844b247c297896712b233444549045002600940c4892d14b6186c010801b022224c411280f303ae4394a8c8177033224f41e7894083d33d6c52d891319c6186c0f4822d278907a648f89671226338c0f4979d14ad07a62d3852f0c360dc430e88ad0fb222a43068013004a008400d819703d226344c0853f08fa5e7444b873f132d07a62d38cd92aba05bc4fe979d0f1a07a2671ca5b0c36247c1b889671eb6169c297861d1152411400980250312186c112801b012a369c0ca951919c6075c4c04da7934e258c4d780771bb9244e52d81bb1eb6287c4ba89130c36004c012801b091a28746d3894312ce02541168077031228946eec16f1fdd369e2f988c1116a214c454904507a2280c4dd92f3067a26842278a0f083a28aa52dca5b0376369c4a1891f002600944ba8967031228940b784571eb6235450f84090a5645926d3ca5b0c3606ec48f8f6b143e1694295897506e2287430e88a9208a0f4450192f31342358e5078a4c97c3052c27d4a6581f65e4252dca4d14b6294430d854708b2185c3a18fed044d296e0108a510036046448f8f5b14b6297487b80fb14bf1e4c4f44a5d8f26269252dc91f0a561e4c5174a578f1a2862528d79d149b1e4c3c68a42949305b40f48a009447153c8b449fb8de210cc89141fb8be6075c29780f3263e534c0fd49c58026006c04a8457004a00848298189138a26044c6890508be01dc80949c5938a2be49db8a48938b115c0b791312112117c063891a92af3afc0fc495381ea266a46ac0dd11a9253e1a381f892533c447d28f828b8710fc9c281a92e8904de07a81368407170c4f641e988ae059c0b7895714c906ee10181bb129607a451f891f12fa0dc449484570a56254c6b08f450b5e22ac4fc939b0e6e253a4c4c8a90529254e51d816f1ac222ac9cd947e929f59bc2b4457b91da15ec3bf493baba607e246ec78d1369080e0dd891f03d223741018919127626940ce8ec12d3124ee51f852f084e276c494cf5b145d237610185bd03d206ec48f8021003624645038f4d1bbe269408882291d451d9e5f09510840707a448f81bb04050dc62f885ff1329080e51f8f6b145e16942958203134a17c45f094d507a2281a101c19d0f1a5a620f4c1bb123e07a410197951231080e0098021040626940ce821d12fa5a640ed876706e2237451943718406269410e89288407184c7a68a0701e65c743f993af0fde07743b28cd3146612ec29485fb144507a60dd81e90b6a26944a58ddf126e25f45038635147507a60dd891f03d218340ee84bb1296080c3f794cf13d1080e3b29297126e28ea0f4c1bb19a628ca0ddc9fb0b6a184c0f481bb06e2247c4c48203126a1d0c3c7895e8407))) (q (ReplayFast.packedGroup 6 0x3d843fd8e89005e0a2c1228803113a197c0008f4f049604ac0928eb71daa0b947b48ea706151fee744802f05160914401889d10021ebc32f8f61092a020402b80591daa0c2e79c87a10d061aa2000ce89005e092c1578287048a1fe440187fb26ea22744128f61025e00047b684db06863ce41858f591db23d9432f84951ee500067448f61005e0a1c1228803113a000451b8f6480033a247b0812f005e0a1c12288010f5e15143478001148a08e40088f3900b202042468491232e3d72000ce891ec200bc143824510021ebc42f83291442092c11f85450b1215fc7b482f30cc63d74338804b000211dc96c81af01ba08b47824a498d121aa226dc30709b528de14384950d55091612582af25ca0914334865f06e63dc42e38f64817b151c2a5823900c2009c2f085dd1d3a024c0a180bc931b15142a583951601162e4cd8f048497263412587290afe162c3af870d146d291e0a28f04946f1ddc7b44a218ba215fc3104a01872e28024c6cf71275a3d522e3c5490a8a4f6215fc1cd1e09092e7a78f5504963dc41cb8a010b8e3da2125cf4f03f20af415f8eb71ed2092c144827b050e3d9479c91b71d11092e125837306f62884775424b946e19a47aa824b0ff220ac2068383072a3d4c77597ed131929162a485470cda547251bc545007a00d47ae84791d6d28ae24a8f60944b0bcc0fc40018a8a012c8cb848d1ec204bc0004a21808e5c8a50fc1471e0928662ee85450ba253a42394539807e151c2a580ab2cb90fde23083f70a71285e94590c305764952505ca0b057a0b0415991f09417282c85882b12181282e15a82bf215128269a995a90fc5280e342802f05161254ad192e4940319d4b7849fd80ba266a4fdc5a127e11e0e2ca87830a3527d62e9851a93e71244bee45158c2a162428a85e893db02d408749eb8a6641c24f4cedb028a0834111822920ee27961e8844893bf005c00e810e93b716dc31043f387e63dd24e5c74b209d2726be78d3a938b11c4a7f978286af0d5c52f89f286af27a4043907706ad270e2cc91ae93770c64ba349b598f634e24d4c30d15990a5e0188296934f02acb97482d8a6a536224ec03d093902162fa80848bdf17bc41649a18b4651324cec74f2ed1198e3318f1c93370534b8c499981e65ba2490c2bb124111963358464931b0de476941b5876a06d24c4c5a32d11260626296d684ef199c13b491d88b624724bac0432e0925ae16e8ee292cf0bac73c40bb817658ba36ac0bb0da9257e302907492b33d8c043432f866a0cbc24248cd8f4219044664943810e50524a0c76d2cd124f62a4944a8013114400449318bea5142490c6bf19bd247e06e966c923b5ab4043491b8b4e50ea488c6052cbd24362118e5a88cb00f4232490b88965d723b3c5f30ecd069e0ce95ef034d241e0b388ff833207f246ec03f29f922665ba816f18151cf63b794e08c9757b4322c2f903f10e861d08f96893b19ac24e82488c4f012c23c84f52b4e54522e6c5cd2af22c222e6c03509ba0484068438b87160fa40b1933288df181423745c7857e07e22b9c5730b8e47e4141921a8b8f09fc13d929e8ae7493c916828923c5159631c97d889c7474c26f91ce8877086cb8f43a581f6107c0ff43718bf205bc9f4940c84db16dc11140218026006c04a802101c6252c519897d12324edc51742258b3252fa0f5c7e3074a15920f4d7c72b3906eeb24887b10e617f425d860d08be5ec494b81eb09c5021e0f481bb044a2684043891f04da26d43c789a484db334c4d48f5b134e149423e85b50c261d0c77d899b2f2a258c483899912620cccb7a4225810e16d4309891f044a09b41b88a430e865ebcb738ee11df6103c3778f5b03265e544be8a2f0e7a24621b8c225010e10ec3008a3b0a7e17ac4be81d7123e18343b18603146612ec44c93b11eb60dc451797951e621684a26894a887751f40434371923e089448c808719a628cc396897c84db08940dd8a1c844b021c30981bb123e08944d58f4d032609b44a18cd31eb6288450f89e5137611f429285a901f601eca33426d8f1e021c112891f0c263d3422b8013003650d44af8cd31eb6296452789cb0132149403d849b1e5a41c2112c08703d206ec48f82251406334c7ad8a0b141214943c78a190e865004b738ee10dde277c0c9826d12e10a560eb81fe844b089414a83578f1e27d214ac1bb13ca021c2da8613123e1d0c77d896b2f2a334c2ff890d2a0627b2112c01b0c8a09e401081e90232106c0dd891f01f60894220910504c626ea112c91f01f6106c0cc80870b6a184c11282950e863becbca8cd31eb624144c2963b13010a5600d8645004207a408c891f0c961c1422489fb132d089620d819903ae4bcc82288490f1e50744e580870b6a184c48f87432dce3bec37797951eb6242ca9f89c2810f07a404381bb145208945358295087627cc51f8995142e26cc9799045109250744e44295810e06ec51482252f5e29aa112c0870f1e28fa053c4350e7e029ca1b41e9810e07a40dd8a29052a5e7451b41e9852a07a40dd8013004a16d46ef8225043a24dc0c483570f1e15cc2da8ddf0376247c00980210036334c7ad80e30b9a171cbce8a2506e2044c4f2816f01ea41f22e3c45714b23cb45248f468ae7257cbce894286af24dc488892111fe241448e81971eb6352448d4225852a) (q (ReplayFast.packedGroup 6 0x1db466b8b5e94b7295c20c876d0ed20dac20385af14b60eac3ad92af0e56365252dc5870bce103c52d821304321db42038585081e11343c581f5244e07440a285b50459296e3b68c7a94af2944207876d080e326c52b8a5b0b5e30345bb816d031637d4395875b22d9296e3b685d50f2618846fb4a598e664f445ca4a578eda179c0ce8213043a293a528c76d1a81293e3c98df694931da43b688c8948f275c33e9706849b1d643489751046e0932522c04d2e4d28de351828504fe1d7c808897522f528ae18c83dc94430c4418c9242943f175417348c987a20daa463d1b9225a0de48e547f5961a07443fa8226917f003c1b78861879649e4a9b485f85de216eab881f8904b0bc43ffc54303f11fee24d818a8feb16d458643b19f8a15bc1d847d3a3921f4c108819d07a91f4eb0191a106263a1c8c747bb863e0c4c888960324bd198e18087ac8bbb412c14292888b8f0a2c8ef458ba472162c4cd905d04fa0a1490497272571162e91c928304f60a0c140920925725ca482e45478cca4cf436e45398eca076cb2a83dc8967073404d42d785ae07e2185c2d303f10afe11d85490a8e0afa173d47d044d0b261648289050e3a7a164ce83051a3cca15fc6cb28790a5e141830a849b19cc32a417b8a92151ca8f40bd84a207e2041c2e903f100060008f251eaa02f404183932e51020e0008f25017a010c7aa80831e9e17742a485450a9617447b2817b1eba093475b89751ee226341c98eeb2ace153c7b4850109be349c6f1828306f23ce47a983b706d90956021971882f700047928f550cfe05ec173825482f715140008f2529be3d542ee85d109fe0ba41c98d64817b3d540418f4f00023c942ee85450ba23a2405e81af05923d9415f828d049a0ba475b8f69025205ec26f8296859300047928f5507263a240418f4f0bba15142e886730b8e5c9c7b8885b19c2275cada800b1d6e0ba47ae85011dd63da426f854f1a4e378c14083791e723d4c1db8eb8817b00047928f5507263a240418f4f0bba15142e880bd0ce6171cb938f7110b633844eb95b500523adc15782e91eba140477581291ed2137c2a797d51192378c430816d0f76035a05ec0011e4a3d5474480831e9e3d94146824d1d6e0afc15782e91ed2196405e8f5d09265b8c26f885f118e22fc31586a8817b000479285dd0a8a174405e42bf9eca09340008f251eaa0e4c74485890afe35947ae84b309260b2450095251ee20afc77542c99eba3adc0418f4f0bba17447b48501058235b215fce8900023c947aa83931aca3d7424980831e9e0a342a2854f1a4509360008f25118a3d52122c1412aad020e0008f25048a000479286bb1ee2020c00095b31e49020e0008f2501063d9433991a91ea9020e77580011e4a4cfc7ae854f049a3a2401685450b1215fc3518493096635bc15f81af05923adc024896704ae3da41b9838501063d4a164c5451ade17742e880bf059213ec72a42c9819630ea15fc5890afe093435184b31d123d7424985dd0a8a174453c8f0502963adc7b084fb09b23952126c0011e4a09347d883931ea909360008f25048b0b6c7aa417b9eba02f627f94de800300041648eea80033c1401c87d31eca197c00081cd02f6053404d848d017a3ce413f86892b46091205ec001029a073404d87d30b1215fc05e824b808a12b20bdc001039a0afc76a817b1ee200e43e98f65049608fc7a7824d051200fc0a382450ff24dd41858e8f1e710c2e3449700857f05ec7b8830b1e0a00040e6823f04960afc02e87d30afe5d3c04d89d302250c2e000817b1ee2017401c8545008a1fd4246858b0fa63d9432f8f4f051209144018539113a0c2a15fc143027609361778a0105e505ee000817b049a05047824277808a5a0a126c17b04960abc01c87d31eca197c1bd824d1002217c15f86631eba09dc2478f608cc7000412585e10bba151c2a580450a723ce411c806126ce4e9215fc17b0cc600020bdc24b055e00e43e98f650cbe0dec1268803113a05ec7ae82bf0ff63ce229cc7d31eca1a2413f8001008a200c44e87f926ea092c11f85451e9e5c0476a853908ee12343e845398c7e19dc29c82f28ff71f4c7b2868904fe4d8a15fc001008a018415f80928fa3197c13f8a4882f7092c15780390fa63d9432f837b049a200442f87ff0fa200042a788c904ee1234265854502f62be23e9c00104960abc2a295f51eba00f433587fb05923bac7aa85c71ee2153c57c837b049a200442f87d3119209dc265848d02f7026cbab81af02f6031cac78eb68b8f0e5c2e342c9859200023fdc0010ff61514afa8f5d1e0a08fc1258001104a3bac75b811b007a0abc0a681411ec20bcc1778ed509b228040508f7101a24d0c46448258a8a152c0e4965a8ff7287c0004663829a3c12164c98d1ea900062ee85890ba215fc74487fb1ec2198c76a8125104a000433686711ed213e47ae84af09ae124457f40018ff63a24510827d1e721a5411c80011e9e1c3438582c8944320947b08e890cc63b5409280570b12177428e8a21005e091455b8abb100214acb024825849600041a38f4e8cc700047a78a471d121fec0008f4f101e3ce413e802f048a200c3d2880110be3d8412582af0bbe17742a485470a8a1624386870b1ed23db428d86d70cca198c73e93292d4a3d74265887e8ff73a247b28a2b1eca) (ReplayFast.packedGroup 6 0x287e83b9305192635ac64843dd8e9e17544ed87930eda00940f883dd0e9e101c3b085df0c2e373c6048dc903b616f4ab78d0104c648e43c0844113ff490c464c263247250748c78849041a20fc51591028e9f07c41ea46638f2637222c5c7931b9d0f7620984191b810b9e992963d191507c60f8876d004a162c1ee82e68b1707c42078b950eda00943a785e70bbe175430b81a90432162c2da8a290b35162e3c98dcf0826361a1eec41f0826322a173cc79082a35fa0f8c1f105ce1e4c1e88b950eda101c3a780250ed2179c50f81a9043259e42669263078a27fc11686ff27ae0514ae587191ae607e2173c1f10baa10fc1e882e683e31db401284070bce1d842ea8faf264207c43c083d123921e4c5b98dcf192e361c0ca81dd27721fbc42083dd0632198a0f8c76d080e46fa012c76d080e00940f888c90b160f52514d3cf26d1257698d890a8b17162c3b68407004a07c446485d512ba10fc173495d90c2287a2c5c76d080e00940f888c90ed20dac9809573076a0edc00b800f22c2162c3c983c5169605b45eb48c99192071c3b687690f020f441b589370e861dac2ef85d50c2e07347f687592692291c4ae87931452477c811920f050a294410e844094a334241a68d0e94530dd48b5914922ce3fec342828500b2197c135831f08820834874495da55a415495492310d0a0a1402c92030cbe1eec13549378b7a1d0c3b4876b0bbe185c3af81c11f120932464c7690eda071c8b08937257e0de446492a6926f1d0c3b4876d0bbe185c1e881c11fda3de41b58b95254e1a641ba9209046e19f462a4215a8fe064456741f1804a1db420381f1042a175499089370ec246fc3c091c90f262f0c9df81dd18320f445fb8b2b299e1fbc822884110920f74180844e926f1db451442158baa4c84012876d080e24dc3b68025080e08520f8c0250eda101c4ae81f703e229424aec76d080e00943c985d526421d0c3b491bf14ae07c4abd88bb14b20f444ad895d174e4f5c2d791c5077a2d2c52dca37231d29668df876d0881295e8df87930baa4c843b68cad117651945c24a518baa4c8449bc5e71f5e1dac3b691bf0f021e4c3e98d968b8f171c91f41f1804a1db4203821503e11a9641c81d4842b1db43b485e71f5e0dac2ea93210ed61e4c8df91b90f020d343e98d8e83e3076c2ff85d5264200943b684070ec246fc0f8878127fa47243f0939b107e212c1ee844f0602295a0f8c5d526421db48df879328ca2d02012c76d0bce175410a86a5004a3ebc49b932114a207c454f841314af1e4c64241f18baa4c843b6841f082a07c43c98b8483e317fc0b381d703e21f943ec85d526421db448d8d9694a3278420a8a298f26309a4f0c793178524de2f38215004a3ebc352876d080e44b44f0816d0eda24dc20f841516bd27862f38215004a3ebc3b689e1176e104c5d849e18eda107c20a8bea804b1a9410a840f0baa009443082e6804b1a942ea802505cd22fe34c848a804b4c0420792f5004a17dc395834b117e4c04007801d0d4a1db4203876b055a28a40a2813d13c128a61e2822c917f05cc2d1837e804b1a9410a840f0eda101c3b4876b117e294411e93012ae60074007802502c228a497a83c5045a0ab40a2813d2e565afcab88bdf08262f6a514c74f081e1da43b5876d044e28a466e8f11264619ec32a86992a6d294645f86a5042a103c3b685d510c2089c6b48a29984a10545e048618bce06a44308218917f1a9445f81f7143d22fe45f8a290d4a287a514c3c5081e179c10a81a904321a943b684070ed208b40a288612ae611348ab48618e9e218245fc6a5042a1d3c207876d080e1da43b585e702da24dc0d48219078a08b4b018145027a22fc4f0d72b2d7e55c45a98413169d24de3b68b3708262cca352c3d1042b1db4203876906d6103c10a86a5082624dc4f08a5717d217540ed8d8d0e5636e446f93cf16f527863b684070ed20dac20782150d4a29442f385d514524c844f04a29842a1db4203876906d6103c3528a290826295a514c743043a50024f0d49313c124de3b684070ed20dac20782150d4a104c2ea85af126e28a452b49378eda101c3b4836b081e08543528a51126e296411d893f12de5a1c0b6915d07b2454a52cc5d50eda101c3b4836b14a2085420786a5126e267c52c4a578f26363a4cfc0250026115c0c38f50926f24dc52d8a57141e267a52dc7931429295e39989370b5e1d0c2078c5513c206746bd8699172927863c98c9e926f1db42ea89e1264108563b685d5042a4c8449b89e1843a31ea49bc5d5081e296c52e82151452295c20c876d126e2784399840f14bf2e543b493d0945326dc3f1976508ae19c4bb89687064d0eae0ce821d0425085652e8a5b081e297c10a85d50bce08640ce92f52b5e1ccc5ca87690eda1e4c5138a2927a1085652b8a5b14ba297c10a840f04121db42ea86170e862e549b88d7b0d324da43c994c3144e315210ac76d0ed20dac20784070bce084c10a85990f1607d48dc83ab231d297e528876d153d297652d8a5714a21db452e8bb71956297c54fc7931959297e395876d0baa297c66b8b3704422a7c83b93cf260a32a46528ca70b4214b4a854a5f8baa188a52eca570832103c2f385d514be084c0ce93210eda2a9420c8a5c94bf1db452f87931b2d2a963c98e3094bf1db410e8d9514bb)))) (q (q (ReplayFast.packedGroup 6 0x1ddc8e5442ba0d21ddc83243db8fc215c4bcd43d9869a07d21bec00b29790dae21596d8849b05b440941f5884a098c1ed4025878a14441ec85bd0e861db4203890f0ac2076c01287690ed6177c2ea861703ea5b541e8836b1c06281c12687d31c02296432a837d1af63fb40de88c70c4a4d521bec76d0d3209ae2208b94849b177c30b85bd0e8606742cd96d507a2281c3b6876906d6179c2ea942b27ae4d246838d8b0c4a09345ca869920521f4c700424d8ed61db42ef86170f0209341be837504d6459c91f81c904fa418a1bed21323be0c7c18990ff2c0647b2135c375051609fc8a481c9206509369548a2b240507d628883d90b7a1d0c3b68407121e158401287690ed61d842ef861707520d341b58797141e06740fa840f0f024bc4956895d108648c441887bb13ce50ac9eb8ced0e524aa413f837c83eb177c30b85bd033a283c3b6876907520dac1a6876b0bce1754a498b95254e086421281f52462071c0e68937049a415431292a900b20a1490186890cbe09aa3cbc5610eda0ea42038511069a0f6401293bf0eda1da41b585bd0bbe175430b89a3134a50ac9eb8c5d255228ac9018625ab52291a288c3d9121e15840ed80250baa1444312973f07a2323456b8dc329aa1fbc9cd901f143d144601283d90eda101c3cb891b0a2211046e1876d0ed20dac4fb89f90b7a1d0c2ef85d50c2e06746c0895d27ae50ac67b81c7039a098c52385c78b8e40ca288c02507b21db42038dd90f2e27dc4fc85bd0e86179c2ef85d50c2e2e5437787f50436067410c8ad70b3603b428c847b0d324da46ea8c55298614bc6eb88af0a211fd6012856107b21db420387971236370c2ef861719ee36043fa8b5a92370f441ec47978f2e0f446e1479787521db43b4836b13ee27e42de87430baa4f5ca158cf7238a28dc8c793491af606f40e18a4720220a2c8bd43d9878a009452483d91b862db43b68407121e246c0c58dd702de1e5a48dc3d9004a29246e189f713f21d0c3b684070ed217542d78a5927ae4f445ca8be5077a089c67b8861a31e28dc8e243d994921db4203890f0ac2076c0128769078a0f645bc8b910fa6246c5c785af10c2251c4a5874327ae4f448e28b95077a296c5a3491b878a00941ec8b910e86243c2b081db0baa1f4c52c8b8e8fa7167ca4443d9878a29243a1876d080e243c2b081db004a17540b688d107b21f949d88fab14b2062c700879790c244b21ecc025121e158452483c507b2380c43081db11a21f8482285e71f5e32e4a678da287b3243c2b081db11a21f949d88fab0fb200943b6840714920f140b683d90ed21dac2ea899f0caa177c30b8d77140a16bc52e87d302da44b4ac88797123656d40c9807118ba45ec348931b051646523e9c7690ed61db42f38faf27a21f4c6c54a5d8b5e15844878025078a29243a185df0c2e089cac881930b361a64241848717ca37fc2958dfa940b062c700912d27a22f94113499f947e267c2d3948914750f6611e823b140a5a1c8a9912d22ba0f64113843f22c129261d483d4943f334c6e94a1d82ee05b45c7474f801a528a2b0c0250eda17542b0947d1c451586012876d143a1da450d93d70e863734203890f0bfe1dac2f187610bbe175430b8a5d1c4216bc3a7875f0caa2a7c2b0816702da3d445c0845d1492343452393551fda073450f869f090e386c70f9777299115862f1876d004a28743b48a1b27ae17543b0890f1b9a297471085af0ed61d0c3a78655153e1d7c39493d1080e17fc2b08e1d154a2bac56685c11156358430e8b810b4a386c50f91c2959b1b6436d96670e212a963b68e1d0e861d7c06381ed273622ac6b082e71702386c2418a1f1a4244b22b0c5e30eda009450e876914364f5c2ea8761121e373452e8e210b5e1dac3a1874f0caa2a7c9e8875f0c36101c2f185d52386459438b81c70ac22f841164a9fabee387c29585271c36387424197a894bb17fc39581772aca3ee444a93b10fd623a40f68779017e1b6426e84ff1c3929662d7874e94af1cac9fb4a1f8e86177c30b84831fd91d3e3a787330ebd243e0128bff0eda30744878b2112fa25e420387690ed6177c2ea86170e8616f45e68a4927ae50ac1e88c0f069a4aa450f86370e7228ac90195b12e0928ae13f8b0d2461287e32a975d0cfa48c413f9202921f06bc1ea81af121e0f14430c76d080e00943b585e7044e08b421f81a910c20864980813d2c06051400789dbae565dba487c025121e179c3b68769080e276c7d78bb9032a40ec61885af179a25f44bc87430bbe185c9eb91c5161a296a4edcc1d181e0dac79e490f804a2ffa460c17318611d3e338866f0fc50f762ca878a86a3003c04b42e78be623020f8c9db0445009601285d50e9e0f740f887930c4a361a0f8c74f0eda009420387610baa1e4c0f88bb31916325c2ff81db20ee4f3cbca85b727e6324c6478a9d039a316430680791d26287a0f8c7930eda00940f882e707ba1d3c20385d506a22ff460485b72e7e41dc9828a85180a15d460143518f261db43b4836b0baa17fc51592f3272e1fbc82281671092361c0eb86110baa5cfc9f985b7273617fc3b487610bbe185c83b93cf260a021c52b890f15b62b643a1942b27ae12ec0e681c1155e291c3e7844f08160d4479f4a57a03e360a515cdc90b6e5cfc83b930514532b546e3872d1b89) (q (ReplayFast.packedGroup 6 0x5174a1f4e0b8b721d7a191c2630645145e30385169bc712546474371832a075c1b84ddd897603eca8385792971373ea2e93ee9b8f0e946e0cb530fdd36c606397889b5b104c2108e3291471afc83788a29b4f03d4bdf41df83be539a037c10500dd360e0ed81f29983330470a42c5862a0b12437c86f10a11f7e13d920c8daf1f7c43644c5898a1b5a6bfd5b705e135ee294911e9adf120c38246b78dce1adc38c4d6980165e8a637c0c70bfa12eca6b8c6e9ac7179428d4c43999a385cb468dbc8bcb178c2f283f896232364a9c88d294bf076cb2c484581e611f429695068e93297c3a44403adf6538a0fdc1fb07a2100a0fdc1fb080633040ed87931b4234641e9876507b2358a421c6e911aa57d438c4403880607ecb6983cf18860f5c30d818b004a358c9c2816d044e1876203912c880707ec2b58cc10c365b4c62195c71ac63e1c30e840315f208b43c98765108635a442284849087210c3ec8b111a31211637481970be621141cb8869271a38ea422ca390a221cd439893d727a21c3a201d5c71ac618747c383d71ada100c0fc461d8f263682201c5a70be610946b78845108220fc201939d1096238c30e94d52f6628e465b87651aee21a471d852b1c920424b504d778e521cd4398877927ae4f449d34d6f884a076c56e4d6d8dd2235406e8347278e1c649a895f51ad7285c1794d69884a2b92660c7931c0107ee0fd87931861282601294e283f733040fd8a08946f1b7cbb04a098f26282240ec6e91039282651b8cb6903b2e0c1a388d501ba0f84b2341fb8ad628241e983d1103a103437496d32f5e5b1c20786ef0e061e4c0eb8e011b423924a4c80fb03f64c7c57c852b068e4f1c71d4b8391aa275c48f481d8b7a075cb6997af2d8e1d0c3d3840f0dde1c0c5c181f90f2638046d08d191c925264131832b01f620726b1c7931bad2e0eb69879317052e6e19897629707185c0fb8e011b423464724826301f6463c7a091031fda27a44d380690231148e291808694132e6c5048c2518621e44a1a8c50941333045048a37af3a5b4a504cb83146e2e6c5c185a7141250d466694031bdd2e0e5cd8b83286a1e345d44d41832a107ca884b9b8c362e6c11396d32f3a3302693d3592ef52e6e5cd96d3044a33025cdcb9b188628dc660c7931c4128de7c396d32d8e5ebc38186ff0df6103c3c98c31147232dc72493dd146e14ac4348e3a9737310c2d387931862380465b8b9b1bad310e3c98b8e9737075cb684a098ef65b4a464c0c50672430a2b5ce430ad62822112c225207115ae721856b19821e3c73488c914ab10fc529c3cf143123263c78e690ad63304bce8e291b62104c5cd8af920ee398c07a83350b6a310c3b281db14aa294c705844f1092350440c883f1bc62b3c1a5942b1a4e1e9c1cb88c92e1d15ae2b58e4297372e6c40d8cc09a830d342088849107e2b3a5cdca090ad735045cd8c430ad6382c97990451b622124a0e8d269a8335043c78e689a83310c0eb979515f241dc1e98e631a4e2864079833d081e1eb2504c7931ccd15ae2b5841f1b6115ae45d83cf1bc507ae0f5856a8b6f4b3c90782c321ad0f2605d83f2878f0f1c1e4840a83d74d4c0f5456bab622824a6e856a8a2b16dc10e819d03a902de03485890bd2145405b4a1d804600440e38186939b08dc11e83a7143a27324e0c909138214dc4e34d3faabe0544021972a9a770db4ba843efaae20bbc1f74b738f262dca69cc7012d25348e0249726943b08f411b9750918328744608b209a431e3c6294247848e1e3c3c98d3499c72e4c3c68b9099bf5b4c7274cd99602539a668c27d209532ae2eb83fc857b485494782bd21b92f865f0920c9953074cb3a4ca786f64a02652c493191d326e005801501d1323e02c86892b293206936830d22112d6e22d8b5a8f831f044144be1a4ce0ac49434b77a2f6468415891aa943f116422d851b010d0ad615a81f891af33cc50f8b7686bb0d7446b4bdf88b2116c5ed8086959b02bc5664bdb96f6146a5dbc5832fbd2dee77b86d50a392dde6988c6717ae5b645a549fb8bea27ea5afc7150d1e1c625adc4590a3a021a3bec77d22d52d4e306960a969f14c43b34a1782a2133438a42b5942e0ad45a782b321b12d3e93582b585820ad485e4b01803a003c0744adb860a488a4e4c9c903f12b660088023031d2b3601f80e89417042428f48dd807e2374bac4877941621da152c2a52e4a2a9605c8210953f05dc0b68ba890ef21dc54f82c31a7d2a7e85582b92175297600695c494b70714020818694a307749e594d494930ca409781232109291e8ca827f050a401a51bc1950b4e1d9a515d31b19cd287e63384311a1128663a180250f0d0d7e1af8726940b18142d787e290af215ca1b49b598ce1e4c62e499f97ae1e4c5e6493788ea15a248dc76d0e9123de28d851d0dde03b447b877e921f03b498a4877941647f492d82b721951fa606387e910ee52bc80f48c794a234022e6c2c30b9922be63d89b5115e10942188ca2915f5a9c64e48698b721d0c97548319f06354c66e4813a626423a3fac5a910d21f64a4f4113816a044a3e9c5b907aa0e5c3af47bb808a28623cbc70b09691dae3b58421084632023b5cdad083e32fa3b0c65f05164b92312cd971b1e36ec5b3863517ed0c0e11d96df060515862d7859a89c7138c8504511a38e) (ReplayFast.packedGroup 6 0x12c424540b1816217a40f08207055a0bbc0569491007e4c42058d56d099202c4177420f841e145a277c675080e0684a4795d50dda23f427789c909ee2374a5681d489df07341038f5f09de0fba47ec087043632a4b8f8157041e13ba43bc8770c4a3dbc97f800d29b921dea4795d51049198e1e880870b7a1d0c30b86b90eb24f5ca158549106a0da21e2c18907a20f4c50c840f0b7a1d0c3ff875f0e520f1443b83291cce113c424904525e6198a43bc18907a6286420785bd0e861ffc3af8729004a538c38183c510ee52fc22983d10dfe185c47e817b125e5374aea82e905a63bb469f8932925f3d7c0e68ca9125e1ba473387931bd6390c3968de4925f1034baa48779cce1e4c68043c583120f4c01294e30e0616f43a187ff0ebe52fc50c84530dfe1bbc30b892f078a1c2443b95d505b60d1c499c22910c121de194892f0b7a1d7c39483d1081e24cc114834923a2113c424884b10321ab443b845d10c20b8427e8939198e327c6428aa7127f03d4b874939af1e5662499c329068e103449989391e1e32a249cca47231d24ce206840f0a9a5a54227884b03f21ab4ae985b710ee117427e860707923d0413f8f2a90ef17e42f6855702ee325a1e2c18907a61d0ca5f802529c61c0c2de87ff0ebe24bc50c84530dfe185c1e288772bc253744ba8eed11fa0ba40a88229126521de0c483d30e8652fc01294e30e0616f43ff875f125e286422986ff0c2e3d7c0e688fd02f632a443b91b322ee09fc8c543c5925e1034aea83c51ebe05ec0e68ca9126721dc8d5492f8f26319a47ec18907a616f43ff871890ef0cc419e8a9a878b1034aea83c510491ffe01294e314321c0c04386b50eb21c1c385942b07be0fb443782590ffd21be1788d2305e920d600b819b2a1d189617895e105e90f160fc88052bd90e76071887714490b8e3a196c7297e1bec4ac8e790ca9062617185b520ee334c0c48a19081e0e741e281d70c4217441ea9435077e0ed421f87291cce2dc45ae8b6f16d61d946e343c583120e7450c840f19a641dc2fc853f04be0f1452a8b3716662cf459d8b2f03b6183425d8331089e1d94437439d83122864207854d031616d40b796d9073a0f1452a83bf077a0ed431085d1080e452421f87290eb2262446f9167112a076c41a8c8b18b609fc1c0443fa0ee021c2da87430c2e250c00c942a878b06241ea439d8312097ea1a83d4831341dc04385b50e8606240fb86210ba217542eb94e30df61bfc1e7862504bd062666985b50e8606241e7839d04be206c3d3843f0e6a1cc41cb88fd078a007c008893312a224fc49c80e3018e098c85b43c58e8641dc04383c52a6923f62da874304be1e9c40d9077010e29cc5388a7511fa27fc537443f83120f3c2da8743073a097c3d3881b20ee021c434809b087e118c4998955129a24fc994893904c603d403c8fde88c75d9459a85b520ee021ca1597b52e820e0c1c286fb1cd110fe5398a7114ea23f453781db0eca3a7ca15439da0ee021c2da87432d8e52fc37d86ff0c4224bc9ee85d1087d06261e78a4f0b6a1e9c0b781890e520e5c1cd8759073a511c46f9149227e459c0ed827f1a0906263a185b504be206c0b79077010e334c2a6976503122cd45a58b630726102400f80110476038c179870b08c52d8e83b80870b6a5d940c4942b166a0e0c5a5d16d0eee45a259ac70708c7118ca3e4189870e50ac00880230311293e83b80870b6a5b1c3b686fb0dfe18842e885d70c4b10fc30ec3970b024f7221fd4350e8652fc83b80870b6a185cbb28f9f27ae006401181ad12850b8e2a6843f023608b4171818b004a2864a71840f0e0618740fb96d9022a2dcc0bb90e526322d8a30ec02529c61c0c2a6818b023608b41ea94352f920454312816f0c39189659a8b3302ee4c6487242e3879e2df421f8e93079e189408d822d05c60e5c1cd875b0eb245ec3d391c511ae09fc8c742e3823608b44348a4f08121e4c08d809b16ce2e5c5a5833500f23534171900c949f046c04d901111ae01e43c98b9691af1e4c5a546259d26293c39488690c4910fe2a688d703162864207843f03ee089cb6c83d5286a2dcc0bb861c887f235c50c854d031631dca1a843f044e2e8c30e4c7791ae0f525d1c17702de2cd246bc8d7079e2df60fb87431746110463d878b2db21c0c5be4ba38e865b1ca5d8703081e5b645bec79316ce2df45a58ba316b30cc4bb548d796b20f3c74788d696b32954749895916b21ca439a8731072e1d6c3d38a4f0f262d9c4ad8b7d170a2d2c4ffc41327a2076c3b2826313fd293e2d18a4e96b321a4312879310d225643a1854d16ce256c5be8b8514f62d2c74e841903b61d94a0e875f1092212c2c1883f15ba2d646b68b9d16a62e8c3818c768c4b1e4cab1854d0c4a3a8c6848df728b6381a751c16f032e3a244468d0e9d3f0d2c0fa4a4f82de237c4c481db112a1ea4aae8a4e9d3b1ad4ab19767064e5a2c207834b0f2615343128e9d16fa37dc0b782149d3b3a745c28b4b03b61d940fa4e9d82de08547448d0e9d271d0ca5f8e8f286a235a747c59f0b462d0246bc7930a9a2d0446b8c8502de327c744d55d284e507273cc7931361399e0eb8e669cd357ac4124e67a87e0f6ca3c4e6385c607e272dcc5529c5395601293849c872a9c56f8f3b15cd17862f082109c534fbca22941c9c3f))) (q (ReplayFast.packedGroup 6 0x27c2c5878f19a625340ef872911be076c57887e91c5525364a689cd0fd20f3c39589c88fd3031c0b797171311162e04f878f19a61fa439481df02de162c4a6c94d1c551fa6a2388df03b637e21bfc7ff1036334c2da809f06fe1fa41e793ff01da1e3c371c5f9173e29f43718b75169a031c0f6872b067a1f943f393b10f92423c2ab9421173211744ea8ba48fd31e3c3f44813902607b2428c6b9282e21423f4c37f0ffe027c1ea8b7f103629f46698b9f03c616d430c854d12aa1cd43f48629279e1ae4a9983890ea60e6c1cb85d10baa2e945a683f9013a14a410595dd13574b24906827f24791fa666987e892ab206c66985b50a9a505c3f48629279e1ae42e988518ebe1654bbe84ad008a09dc33082450e1e18e4a4e87048fd32d345cf8a7d0bf215345cc954f0a661fa44288951a83a2da21bfc7ff013e15344a883cf03161e3c3a381a9087259e49ff89ab079e05bc0f1881b19a616d42a6837f0e52262444a87a90fd625549e786b90ba206c404e8c7100e212c433d96bd0cc125560b7895528322736582946115790dfe3a385a302de334c2da873d282e077c3af86b50caa4c744aa89c90bf21caca82837f081a0d2c15183fe93933784a308d0292ab34ac72c8b0b1bce01e4b9b495182de1ffc40d8cd3013e25443949447131222543f5878f1c1e506457449518ffe206c669809f03be1e3c2d1816f12a2162e2c580c703da1f943ec93b116aa423c704458b95d2162c58249519c1e34ac7448db483bf05bc2da85f90d721d7c2ca977d095a01c422e81df03612536695945b1cb11ffe04f894d0ffe1e3c3c98bab1be238d42d1972c8fff027c4a6878f12a21e4c3ff49518f1e248c31a87931c69253604f8951129a1e3c37185f91246168c49987930e8e06a421c93ff278a37c4116872b1f5652240a2837f2762172c1a588e907961de493c963692a30f3c04f8933129b027c3c7892302de168c49cc7931b7e3a2469a49338f1e24be3c98e1892471e4c5d548fda7fe02dc2cd48dd82125e5a467c41f0832328244ccb311bcd21de0ed946b203e2e7a422c3d11c3120be5a18cc30b1632fa3ffc3cf1c310e765708ae91e762aa21c0cdf1199e3cec70c4265873a13f427f84692955002619a844f1c3e212c0ec85ed273620bc35685c104ca07b41c08abf0aae199400446eb8b364c6c49146e382ee22622f6c849109620dc35697b88b9b4e8c84741178e7e183ca1b8199022d162e0cb8d488aab106419a84ef81ea10f622787cb28410a9623e852510f24dfa149c1f905260a9221dc1d725e64e4cb2843c58b424d7a1cec6eb0dc50c8e10e9476854b0a948d042f388fa14947df42e98c064e2a171c22d2f91083e2fc940d03bf4ea44d041a18552003412d418980ba044a0bdd2f506d9056e8868aab24a902c621e9306813f15340c4809f2f2a0f4c0ad863f0ca202c439c97648163334c008801f047608dc01294e3166a02c20adc189013e4bec1e9802529c61bfc37d86ef1432103c83b8cd32f2a1d0c30b85f903be0f44bb29663059e1ca40ad86d90cea1c240bd86ed119e4e54a3e81cd038e3fb42eb847b05c60ba47af81a1041e12c4733845d1532318c63085291f250b8e36c83fd23b620347af820f02ee399c8b2908d22ae04b454c420f98b22abc67d8cfd0a5231ba0adc189013e153497d83d3004a538c0ef83d1059e1d0cb31976520ee1bfc3778cd32f2a185c1078329272a0d240e681c728fa17442eb8fed02b60e3c16d82c707f9056e39483d11432103c2fc815b07c2113c7bf8849109641149cd882f0d5a0b8c0bb8e67287e0e040f685550aae076433585a12c7e122c02a800915450b8e17181d725e607cc6e280c715a90b8e63c8a9d19265bdc648415b8e520f4450c840f0a9a056c258845d2a920bdc14885f9089e2124425904510321ab42a885570ae205dca8882e318b1056e3948a19081e00942de81af0e86185c2a689c5106a57e41fe8291022a06842278849208a2064171817722c645948b490e902b63fea171c2e325e628a2171cc89064631e2107c189013e077c38c41e1807e5d5c07141a1804a06840bb8e6718c63184bd88c5e83bf0f4c01294e30dfe41dc33185bd07a61ffa0d0cc59155e33f467c81d7108902c6385839c813f06242de87430a9a0f4c01294e3013e18fc3288ad903421ce411d875f0e0e1c2c203886f016106862a683d315b2194431f83d10b7a17e439c802529c61d0c3af870b0e0e194411d82370c7e1bfc3818a19081e0b8c0eb80b105e602fc0f987e1208a4bcc14a8a0d01f62772058c23b046e10342a189cc813f06241e9802529c6286422983d10e061bfc37d86ef081e16f43a186170a9a0f14b3181a10cc61d7c394840701620ca438481df068e113c107845d013e537433e897500165bc4258950e813f103c0f080bf080e027c17b82efa5fe1334552409f880e1bbc207854d040e083422781e1017e0bdcab692ff013e083c22e84fd0c0e17a47ce8f411e563e847cc8edd04fe1732107c84b0d5a212440c85f90bda155c0bb8adf1bd637246c3893f1a010786227884b273617e40f68d8302ee162a0efc349291e575410d81df0286178465441df843607540fc95d303be55d2058c4070342114c38180870dfe1bec012861710ee05ec2cd84ef0dd2181c107843b016253744eb89750016) (q (ReplayFast.packedGroup 6 0x146408940b7830a02dcbce82932f3a08b49e28932816f00240c28793016d04c607a9424816f02dcbce834d0b5e2c4c06381e901da36fc19a83812836213c3e4813505de04c21c0d79d1b7e10645898335087a39c20f4d79d070206745898a6914d616bc0f4840f1b7e166473086b908d62c4c6df833509de39c22ccc3351a6a25343e5941c87035e7458980c70b5e08b45d58197070203b46df83350832113c426884f0fb21f249d0942102623984738807119fd0e06bce8b130b5e07a47c8840f0b3236fc19a844f109621349cd87d903da4e840b68e611be21ae439b875e85df14cc0388cff1cc1071619e8d34816f1e4cbce834d0b5e15140f1861914d629a47358b1312be18142368e7103560bbc0ce859b1a6a07140768dbf016e507498e884f09061f24730852d2a610716bce8b13075216bc2a2861903c629ac534895f0c0a06ac0ce859b269211b47388f91038a36fc37180f5220d0bbe1a6979d1cd60ea4bce82ef07a906ae3a28cd5263a06aa0e2c52d1cc21ae4a0f8467038a12c21a6d79d070d0a4e1e8893283231d1c2d78545032106163c7818483bf032c1c04185903606120c8cb0d079506160c281df00120e1c3c982930bfe39ac0c8821b07a6101c1e885ec832338d449181911be205b437b8dbf1b9e0cc469a41919c6a1d942d785450c320f3c49984111a6a36fc22186e32ade0644198894f24510a4e3c9866303c616bc2a2861914d629a41a6890b033a086cbcc97350dc655bc149434d8c321d1c0d493c527fe166c0828109028a05044a18d350dd654249b4834c9217198c6f8892302da24cc6df84191a6a1b8c49c941d2852508a331c5af079e24cc39b83d312461e4c33148538a625aba331c197079e34d46df86e308325074424884d106e1f64a1183b3036e1cec03d875f0d7239821c3d6d31ce50d363ac871685274d34af7918f004e0f7c0bf934e830b077c14981850f2615143a194bf0b5e295450c802529c61bfc485944f080e18641ea819d043659d40ea93df02ce46e44ee88c70cc621820c2c5af12b229543a194bf0e6e0f4c434875f0d6a06142ea94e30df61c1c38587930f4e21a41a6942b0032004450a89f1138e256c525809904c60cc403d902e869b0e0c1c28e688527002452a8743297e17fc2b58cc105261e4c6f68e311b760d343b281db03ea34c2149c7930e8652fc52a83d3001233044ac8a611c622e9c6dd876503b610440c881f9068e0a4c1c385830b72397442985e30ed21e04a9693d71cda1c4430684bb1ae61a846988c57283a0cc403d88491d1a218a429cdbb29c6513c3778e6d2c92220c698885328390e1e6dd8a611a621e9c131833103ea489c1a5839728550a4e3a486b50dce1c62101cdb31c1a098c69441df8012132c10181df12a21e4c1c3820309d6101c71a8df113fe248c0ce821b17060a4c6df49ff9c6a17fc0ed816d28e601c44ea89fe89d75e9c39b84eb02ce158c491879313ff38d469a8e6103b617fc6bc43878f26080c2d782ef03c6151430c8a6b14d211b41c383d504365e64ab786e3103a10348c743878b5e151430c874703524f149ff859b028204140a289d526d2122c357871685df0f3cbd3873709d624cc0b3856312461e4c73085a91271077e0ef879304065e7452a8387004a538c203895f07aa067410d8b8304b20bbc8bd81f92c025a0438491aa842b0d340b68214870f16bc4ac97a70e6e059c1c3942b0f2627765138a15138e27c42ff8e2883bf080c52a979d099607ec6b68e311b7633040fc81db08222b7442081de8bdb110c2f691be93ab1ae49cf49cd83f62e9a4a8c1fb1ce50646572819114bd17362fc85cc919f1ba40fc48658b42149443248998c065a7a36fc60d29ed0e060f6939b03bf212cbd940098f1e002204fc0912ef900260ef8009013e0e021cec6df09f90e061e883d30702334cbca839d12a222646e5872b1cce233c6c8495187a20f4c1c09795073a334c2fc8c99198605dc39580c703da204c3f28cbf276218a435c8557039a58fa44ccf3b11310e063c98380905f1d143a08d7283bf002404f81df0f1e2d0c4178b7f079e2dd439596771ccd20be9799045109225445a641df8012027c3c785a302de17e44f785a302de15344ee86130b6a334c3108cc30ba2077c1e7818b193231a44e697370e564d5c35c827d05162c348a741df99a62754417872903bd27763c98cce93ab2d0ca238ca0939b2d0c6348cc328c232fa417c82f1941272606388128bdb17b46fc84131b21255619e833519e917b620c84111b3115be70c8e3508221fa21bfc2c3213500261bf92fb06fe027c00489550f261e3c2fc8df11c6a05dc39596db27de15c42b787e1106e4bbc422400986fe0f442f6809f12aa1e3c3c98df11626299c70c8dbf0e5605dc2fc8419001125561e9837e925f0cf419a8cf2921f243c19a833b1a89243e562832d15a517b61bf809f2f32103c1e9878f121e24bc0bb85f90f261cac69a8dbf04c617b4a0e490f8f2637c243bc78f0f2639aa3ffc78f0f263982371ce191a6a098c6df458b91aa07e21bfc7ff1036027c1bf858b0f1e1b8a3f4c1db2f111b8e40d8cd30b6a2e1c5cf8a7d10ee1f9c9cd87c910961fa45bf81a9169a0cf44a68b99279e0f3c2eb844f121e1b8a4a6c53300f2575a3f4ca7d19a621dc9cd884b0822113c19e8b4c8b17) (ReplayFast.packedGroup 6 0x1e1c37783cf081e075c1df859b08f609ac5a48b6511622e82135d57f2df21fcc6f48d85275e12ecb3541c5893609ac0e285b50c42175c2ea874312b2538cb3186fb0dfe18741ea41c583be16d431085d50ba2126cba181c50e8e0b8c3c383b5077e10fa0e2c1df093609ac0e283d484d7310c6de8e1728be34ca0e2c5b5282e18842ea849b2e86334c2b58743038a2564a7187872eca598c1a68b3504d628420efc5b50c421754669849b0ad626bc4d68b3f199a320c3a194e30f0e1bec37f840f069a4f7464a816d03be31cc1c0884b089e0cc463243818e52334c2b5939b0b8207b436c80c715f20d1c9b6434d8e861d7ca1586b5076a0e041ea42e38e8e1d7c1e786b903ae2ea46f78e5f032a05b49f5426b83ae4bcc3f7904527362124b2c81f3089e07e405f8329042b100417c82f504a20a841518302838b103c20a841b2f5e37d204fc0b70012027c0e28793079e08542d7826b070e0eb41e885ff03ae1e3c6f8834d175509ae10a85af079e0e1c1354215879e08a457c8ccb0f1e39cc50494350e06101c6dd811501e243d20e2c09f016e002410a81c4846b1d0c504823510d107163c982e303ae0e24b048933075a075c3c781c52ec50eb63c78b12871328642078389125e5d8c3d680f11b1d0e265738ad117362aea171c793199626cc1358a091432103c1c4423589de141a10ac0b7013e00241e9878f042a0eb43c9823517563864b048b130bfe2cc417188e0846b1cdc2d782350e8621a449a84ef282e0e04492895b142a292c0ca8b5725e50eb657c87931c2a2e9c2ff841b03324bcc598843b0fe241142b581f90fb2212437493a1089e397419493c6842b08543c987370b5e09ac4d889b30e8613bca0b8380842b1e4c665409f816e08541d6809f07a20f6204fc78f08de075c05b8215013e1e4cb048e191a6a2e6c6df44ef8b5e1ccc35a875e88df02dc237821489d716bc3af43d9813e11bc3c9878f2bfe0f62237c793013e09aa21ec52529350f666f888bb17550eb61e783d30f2602dc1138215046a027c2d7854504d65824224956f23221e3c371426b8f1e333a04fc5af04d6027c1c3c3d1286a286450487030e861e4c2038227081e0e1c0eb83ad077a0f6421e833110c21c2c8d5443d9176235a1ecc8bb16cd0eb66808d87116237aa1c3cb41192e319c6428cad02da0cc42ff8dce813f09ac01287432cc60e1c1d68793013d0ec640e81f8813f075c50482cf1432103c381809f1a12363c4588e12813f075c50c840f14121c0c37792f32ec61fcc82283292c024ebc424881d076250746968d2901f6592425d85131a4a11ec35c809e87631bbc6db8cf31b6659246d580912a110eb61358a19081e28244ac8793071316bc64f8c6713623214a0e8263109220dc1d6834b0a8250aa1c3c3d504d725643a186170b5e151439b83cf0ebe505c1e986b50702006401181ad12861c0cb63826a870331544a09662852706042374215816e002410a87931996075c3c78e7314122864381840f1b7639b41d2904510925e346984215816e00241e78793199638546dd92f3208a2124a0e8d30830b1e3c1c340b7830a126c05b41858012061457c80b7052617fc669856b018e085452a878f1b7a38cc4aa8dad0fd1085610a907719a615ac06385ff0702076c1c48d8d066a104cbc4438983b6334c2b580c708225e2419a833d19e10e067168df50aaa365210accd30ad6031c2ff878f1c2e38cc0ed8411042a5e221a9c16d17b90bbeb9892f485271e3c97d849b2f3a2be45d482931bde2a7c669856b018e07b43f287d9036201d46994293af3a2ea457c81e30b6a18641e78e17032e334c2b582931cbe18a49e786b90ba2174c2ea8d3310a20e5c39a83890ea654cc1fc809d1cde082caee85291b7a098c91e429380ee4e8429987db0f92575c10ac3351b7907a60f1861903d102de3c780b684071bc449f40b78f2602dc1498203030a08544228e350eca2c4c1d4841105de37c49788841109607142274215816e0a4c10185ff1c6a076c0c28b131756085470c83cf1be20d361268d34842b38d41d4841105de08546f842ef8bfe13ac73580c71a6a0cf42b742e3af5639aa101c793030a0bbc1a6820307a6009452a94e31bee363c49786ef0e06076c2ff84132f12113c6e78e13018e21240b380f51c1a21e4a0f97bf1c0d080e116835305c60e04209820287030b8c6c7435385c637da1a6c2ef030a0d341e9892f004a2864a71840f0dde1c0c2278849103220fc1a983a90eca2b3c97888c71b0e24fc6f543539b2e343c49f8e2e869b0ea4116834d0822080e1ea85ff03b61d0c2d787370ebe24bc22797891096031c9cd947f02ce159c1018352869b0ea45c28d97032e0cd420c844f07aa213439b87d910d24e8471342ef830a0bbc52a8ae685df0614577876503b60ea456882ef07a62aecab081f485df2bbc1d4876503b6249449385af07aa1cdca158e9f15750a4e05b800905261e4c73942938f260024718829314aa3302149c009030a2be417785ff03b610441a68db105250d36004876503b60f4c6f68d3107b236ea149c0090822061457c89cd032e0a4c2dc8e5d27421f64426844f05df0cd46dd4293882200242ff876514c2298c0c28af91b760cd422788491096213441b883f11ca1f641d88acf1bda0d2c6bb942a83d31d1c47e413580d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x417c61780432b36026223fc3c919a62d2424d87190d6a1ae423885b50c42174c5af93950e2a2094325823b0da2051c529870308fe299c5e78bd317a23d9c5ea4a5396c61c14533959b04e90f265a48715153e2d2c1e481050e310fc62298a5286c30e14b4540eb8cfa13bc3af857f01d5041611b89590df61ad43a4810506b72ccc0d04105846e256437f86b518aa4f5c37d82b515de348c771968b06b63e7c1b082cf08824d9c0828ad481d72b9427e860701d50f265a48a9f12b21c5437d88250c9639a40578805123e1c6405dc70301765ebc1f8876d04761bfc37d86170d6a4f5c56f8ce50e5e181a075c0bb079203aa5b1c29d17992d265a49643066a0cc45404b5d97f21e345fb4b5795162d563c78a96969b2fb43c78bf896972fb43c98bf6954721dc5514b4997da2f341998a8a9687560c136930496832d0413d8283241d2d068ef8289247d2cfe91e84d724752cf6321978095a7499c17d923c921f2b4c3c68ad08ea31d4475d832f1ce91d460fc890f0f221d4259dd70510d12cde36886b503421c0c0438743046e133477682152e4d2cce3818087046e1ad43a486ff18aa1d6456f968b003a0a841c2973294fb2e2c3c98b9c94f729f43c68a7a96632afc22f8cde96172c2c9614b2f9c962c4e3c68e4c96174454820923a960b2b5c5718cd714ed2bc675d879307592bbe11b93dd2bc12ba630c93f895cf00140fc4a6b949a29ac3c78ec295cb0b444024ae182e644b256fc703010e1bfc37d93ed06061d2256ec015055111fe38180870dfe1bec30b856f27da31542a4847e95b70454a5f84cc95ab2b5488482fb22052b5617f8ada955f3f9c17f904290ef04bc09490d480ff1334368956d00fd1ee687f911106ea43a2280ca5520c2049c7f3411190ee2aba06bcbb1124e2a0a069c04900a21402001c0d30006035a032c11100ca1ee2567cc552c311a862c185850d42548a562c0b52c992b061e9809a957f5a5c71e4a9f953e2af63c98d20955f391c3c68e449557491491d854f22912aa624d94de954f3f4c83284df20bd2a9686a92cb09be4b02551cfd3025a094a17acaa31fa6047c7f342b585ea0ad2551c1230252420a0cfc097013616f40cf4a9f98661e3461a4a9d851a0a0491f406580ca044254dc20d045529d67d38f950a9e3bba003d34b000d256e34a875d12b529ce640830105fe4472531ca630c9529c6314948094df051c8bd4a6994d2408c146920e94d30a24143906294cf351c143827b2065298e0a391aa94c307348e34a5f891a11d252ac12f0246445a527c1230685292e01f81492fd1291e16386d1034128de3688a269453015c09280fe81ab0354abc960681ab00d406a4a27859654ea316c62d1f7928563478ce694230724af14a0d839a08b24ffd5931ee527761e1859a939b5c6cac986a8938f19e416f8ec8936702844d949c3806e04b426c951b01ad26ce090848f09b21974b0949b18cee53324d7cbf1188203ec5de49ad951a117c57c49a195062a443788a9692bf2a0458b8077179d256e3aa975c92ab32c4b308e3e92a7380c6d182631a350856b6386ff0df61db49ee8f9f1ae608524a8c6ad13f52506b048e53086a380a49fcbf117e614945f74429807e555a20ec429245e30a420e8c0c8853307461a8429181d24f607a8c2e927324e42098421185124e65f5841717f11b4e3699602926f174ca3a493594ee2e2403c8b4685ab24d416a80f101f62bda49acaa1196a03d463f493394f601e45cb492f924e2a4407d8a82924f03c40798bf2924b2ef45dd845f1781248e623845f187d03ae07582ac92172a2c0798c2e91fb0774b0b48e79d6632ca472c0091542031c6594005800a471a1bfd1c706fe45ea46bc72d1c91231e0af94e6916342b41bb90cc90c3374c22f8dd090a3002406280cb15e9130e2a284c28df303c437c484f909e2ac403d8af2909f01dc03a8d128dc74c7437146cd817e1b32422c0f505c5210e0638d1490831254943483fa3920c4c8d0481999ce05423f4d04b250e124494247cba4d24ae4187923e8f93021c0848b5a8f5b412c08e910c8ec357bc9b04751865a0cec568474d868e03740ab47338dd2210c06e8d6a85c30b840fc46f7946e13e21d2c3a501f611be23787f28dc755541fd41a78436069a352c52918d5198e327893c8c3b287c3a643a18cb239f21cfc39f074116362c689c28bdb00bc3b0435f8ede0d7a2e0c2df2fad16662fc89a0852716c4149456f8dfe1bec38180870ca902c638180b11416178c47345558e8a2b022a0ca1f2ee906ee29281ba8a470c64754450b80e24d6a283c0712eed13167ed8d8902463572178c6010b560be417880af0a15130e974850a8747507c1d1856288df4ebc171443f9aca24a221ec31905c510ee1ca839719b9106ea2197c087b31bc46d343bf818609aa1c4c6fd054613121c3c6150ea25a3a1c0c4c3283e119c0bf973c85c712ec21e426b833a086c9a686a483bf1bbc38a41c588b2116c29140b78e8613bc39b872f03bd027eb5989368013002405b809f093607120efc743004a54d20e2c1c507a21e3c0e2979515f2334c2b581df199a0f4c83b802529c6320c66286ef12a5077e598872d1c2e41dc70841c58f1e126c0ef81c5175236f4699841f278235020e2c5b5093618842ea81c50e8e077c2e8974319a615ac309907729c6) (ReplayFast.packedGroup 6 0x27a455f82850f9518ae8e28285202102b61a4800505ee02b4288c975141a14422adc61700862cec0cf44c392b208dc33f836113ad02b615782f7046e02b41ab8b8716965d040048da3159208443818c951b3e14bc964828516d1084611b8a09070a09441cd86a1285502b6510870b2ef202b492090b724462da4819923d0cb200ac05186bf09ba4d1a056c28518c900160028a37047602b409f814b02922d6c387896b2ece331c12340ad800a0b2c1a44005815a0b740fc8005015a081e16e8348815b255c5c2870b06920abc67886170e061d0c05680df040e5ce466780fd18de316cbbc8a4b033e16e42cd80630942356c0e484c2840f0d245c28cf10e161bec38186ff015a185c15785c701fa0844116822907a6071c0128a1913d2081c6378c5b2ef2130c2769336898731e4ba592e51006227431586a70d124902108c5c701fa1d0c4ac8349055e084499484c30ebe16f467a917a89874f746398a18842331a462d40ad8dfe1c0c1a482af0e1635a4ad284c3007e07846ad80e3015a21a41e8801d149628341e9937b0422009450c83fd0881130e6b495a50e86185c2e380fd18de317c62d878119ea16f43af8c691fda122c25895490ab6130a67ac22d18d133c65c2870b19be091a672c5b92efa4eec6b74cdf8b8e333e5068b3e970b255c5c24ccd9b4600245fb4b85943e1c3c5c28a092e820f4c116883f13e3279c3c989f0970b1c3c35c8b87153e091c3ff8a2100124a9475d80791709255e0a5834712ad332e34d82cf04ea0054a1a92fe994b32948304cc7a31e404413e917a998b48f493383132599330e57490789983070c3a98c70997f019c0894cad972a091a654c4bf2c1d2afe821830f20b91ffe3ff8abe970b410c5c29066994b483413e923c993f484c15c926c99334b1c91d831f222932568308fd302423f9a1a6c34d2479324e5d192d122320c8495c4a7b94f6419a642d2cf24d20aec86b4c6399124b0c24a905e98bf318c62f43c987922dfa63dcc8525824b0c869923b20be2dfc63d4c8589620f241238703190a4b24129923d21aa19740158ca4990b322468f43c989620f246428c919c6e1e4c72b4c8b829a5f4a642cc89190a4b22644c48f0922418a642c253050a48f22f2c69b0da20b3c13a8453076e005497f94350bca583c3824b6f96de320c090911904fe43fa641d0ad04fe435a640d083220644645c190fe98f700ac6f14c798cb2197c9084c77a59248341459060967f45ec8c7827f23892b9e1a3814b15cd18ae3d2889d0d4e1a2459f862a98e727a4634917a98df000476e83111e8131ae1da844298d34714808918f0d121112632cfe70622410a631cc6322060c3c8844c6386360c549114c61a046419415c904298bf444c91c831124c5316e8f691df062243fa002c14b000931661ad92ca98870c8418a926c97bb33b467a879119e52f4e96892690632446249dc93b216d2f4686d90bd0632420a5d5c27304e218dc005825a87932dfc5d583c924812df65be8a20863b0c745bec9e9107d135e26b92cb16fa43620c2c18519bd2f3e96290d3057649925d5cb7f154e0a1496784df21ad2ea62c2977e974f1ce4a0b4ba58b7a0f525d1cba30516419c7f3832120b92e8e90990ff064248223ccc79904e209cc15196e70c6e576a5c1c6890cbe1a9cad096068b8f2e0c2e34b7596ea09fc968831f22311b4eb6386d329c52e8688d9083058643fa5cfc27104e6005476f4b9d92762dd416192d3063e446a3c4d3072df61e22201d6c708052dce5b992409737505c1e9873897072e0c13f828520452e6687f82b92211111632f828b088a17b253dd04319d23f9a499c93314f601ecb4b8b02926701e403a969712652e5e821906706323f9a5c3cea51ce92e1618990329707483c831827d247d15862a2856096ff4b0c82f8285247520fe41f918e863b2dfc18e9243061e49b25bfd263257a0c4c91c478baf7a185ca9b878b0b0a55ba18ec31d062e488a598cb3108be06125bec4d925892dd6909831f21fd2dce85b82c323bd24ee86d831f21050bde17b893a96e34b2c90682c321a92dbe85b81212205135eb1584dd09ae434a5b5c80f0d2a339c88d906500ae142409289ba96d348f4819812522052886510924324460c648814b67a59a499c18c8313222e203c91e4a2196ce2884189911c96cf49b418f9108959736bc565852f1b650d6e93382b924190d36966831f222d0c0e181871883d716ac0f5430386b60d349458ae50e2a1a3c943849b16ce1bec4ac8cd30d6a1ae49eb832708e23154181928514a6135cb948c370922412a5b3c35b09360d34943928b19a61ad435c8471250a135c5b2cc470f1e30b2577c60326050d6e54f87190e2a1bec5728703010e1ad4193830315de0d6c15a4aef8dfe1c0c04386b50df62bbc1b08d2286072b9437f8703010e1ad462a87430df62094181864a969b0814bf147ad8f5a430a0acc1590f392cde092910c96672cb403b8c3e837f073c0df859a95cb08dc11d8824860702bc3ac830295bf20943688e6894a708dc66a93dd0f0f0e14393447f802a003404c43c989be42da1a6cb490e2a0f2466985b510365e5424d86210e322d7c2e985d50d6a1ae4238847f046e294c37d874312b21e1c1a68aef27ba57543128b372e520542529cb4d16c60cc46158c2d164230c403d845f1ece)) (q (ReplayFast.packedGroup 6 0x46dc3048ed7038a002c00a80172dda187436e906120ce3f9c64a85091342002457b405f800a03ac1f8805f0e1d0fc634d97092a810d6e31b863915ba09d202fc0eb000a2e7c4ce860900be0c561238a9f0d720f4400487ff00f6338a02fc00501d646dc0fc850300be1eb431842bb844e471a075c2bb24d600141ad82f7062a4b3c1f883470bba1a6c44d9279059e09d483292cb00161254461874701d6355a1f8c2bb000a0d6c17b926b062a4b3c99f85dd11364194965849509ad0c5638592d325963b9c1578b6a85770c5415d80050bba1a6c13a806d059e226c1a3870b07e21a2a18ac2bb000a0d6c2ee889b2086226c93c8fe7068e32540828315148d0aee002835b05ee177444d81f9267e3b9c64282bb179e124c26bc4d709fa12c464845dd8bba00141ad82f7068e3b9c38748c3896202ec26b84fd15fd177638780050d2a230c67385dc9187001440781c506b608e436ec0bb0f851776002880f06b62e5c64a810486b70d6c2ee835b24d60d2416e9211055e001436e870b0d36226c93c92cf04ea4194965911b00aa17b4017828b092a049476246dd855e0014969870f16d64b2a332c9bf20c10d6e00289b50d361e8457389b5000a226c34d835b04e609d41a4806d1ad20abc16e84cb1952199434585c30452471487a917b2386049416a828b0d7f0024540468b953e00241e8977d109e338a332c89b2086408c7f386bf0cca1b74461934b0d16291e229905c937f3f9c821906314f6419c6b88522936b0d6c3874957800a5b943c5488f820a2f745ae807500120f445b0463180165f9a1adc0050d2a339c1ad81f90c620014407870b111e4424002880f223a3b643c59113123f0c5c5c3488f868e001440781c504721f0c0928b672e822e1a3e1d76715e118c638586308f5b052c808463192d6408c33290430d7e0d6c0fc8005101e29ec40a87a50dba132c1a38d690c110d6e4b580050e1646dc630896b000a203c5cc835b024a327c28487ad23da029418c8a290f86211c318877b170d1eb6157880f0f5a002444780e72b7a2a423d6c2af101e1eb4447c14b2d011eb607395bd15ed0bd617a87ac907302bc16895448b4b16945a740b98bd20fcc05c92fe8f972cdc94347bb861e27a495d46a7892a4b2a15dcfd30576410a319c125020918ae4f491c68bbb052c8e341059592002454140bb8176435408e9116817704ac092908280bf408c1618fd2800b001438c8005020a017c05d85dc864f2b5431940bb8d720c0c0048d1b0176344c5588537141a470a082c0050e32017c00285dd064e02ee35c83030012346c4df8d13048e1c0c68b8ced0a564a1c082864b104a2b7c40280af123e02ea193c6b50d722b9418180091a3626fc5588d130a6e470c123928720c208a4193820d14a91776002805f15ca0c0c00489bf2ece091a27fc147238d130e3aa875d2fd2223c0cf437f8bba0a0c140906280bf130c002805f24820dfc27f89750c5513fe32591df028e5d4a261c00500be489c92086a72065017e002871909fe130c4ba8043000a2b943398ecd2e5256d403e83850d721d743aa83d30132006c02f8063285615842cd95f514ea06123c0d34f1071130e002837f09fe130c13d8a6f0c95130e9458a6312ea130a27fc00509fd0dfe1bf8781206628348c74781800a0dfc91392410d4f2a743ac862b8eee49121bfc37f000a13fc38c97290d722b0227fc4ff05060a048318759085513fe945904b050a4a243ac84c38eee4a3a1c6c5d718e90dfe002837f244e477c5338a0d2ea50dfe002821106fe0844506917a86ff09ec50691aa8423299c66891f483573fb411640eb8b5e16e49a840ad91822db2002c0ad035600141638d5f0eda2f7c99f861704761d0c20197412f5e1b44523870301d500160d580ad000a08444cf800906fe0d1c0fc84032b923bdc381979d17425ad44da437f815a08ec10881ab133e00244df9741000a1c3c558823b137e5d043a18703069203f456d8d17055e03d46404211835602b411d8211068e2f7cba0862a842306ac056895904765d0466f41ab815a00140d582c7267e08420d5c247015a00140d5834704221b545c381f9071a13fc302837f098518ae2e38511829a2cfa261c34703f22dcc3878b9d2bea0514663438d96e62a7c08884c301961c2c64141ab800a091c54f80091d76144453580ad047615040d5870b0b8e26aca598b6f141a555c05a805d161e5764a4996df2c7106ae00280ad048e2a7c0048ebb0a2215041a484fd14d608ec38786b50d721ffc3ac862b2bea52cc04d87bb071a18141e9819f03565a8a315c079085515062eb94ee8a232a7c08880c7216e320c38584c286ff1c2c2e3814d06fd130e38784d72bd23294a0584c304fa484426e90ac8987419426e8fd28793067410c40ad800a02b417b8347267e13f40fc8bcf023608dc10889592e82321432e8541191631ea108c4fd09ae0442056c00505ee0ca4056824701fa0f24381899f00122ac468d8d17026214bc68a91c309fa084411643c9815a03f45be8cac815b001417b8511015908461e989d6815b001417b82370c5602b438586fb0dfe25641e489d727ba130a056c62b015a0d2400282f7063a08dc1ab9741042118ae0568005170e2a7c0048ebb0cb21c2c31586a6879313f41e446a7a16e40cc095923c8cb30c745c3462b8c56) (q (ReplayFast.packedGroup 6 0x1c0c36282af0dce1ba46b9877d01fa4fb4b0f86dd0742002416c8c8104ee2c2c3a589b3216d097605c81bf000a02244ac86ff0d8a08dc33c804304ba4f741b040b9837e022438180050e0e1c241bf80b912ce2034367813d01fa1af42a386e92c3e00244cf46cf8112001405c880d0e121c1c1bf8215864e03f205cc00501121c2438381bf12b21bfc38186c502a2055c3d6885f04763bdc26680b50dce1ba46b9891b0d9e4fb42a483a1042a02e23d6c2370cf24fb462a8749041a3bb412d825d042a0f3cb3147a5899a02d411281188f333674b428da28efb4a1c88b92c9208248f219bc33713211d2e1828c808dbb4a2491f8305223102e630b80250c0e02e450c46d3a31e46ac17d91a08d7b2b4c94346a1928232e234ed2c920c2124c96043ad8136555c125c5b9049508fe82182b72045023611f808d07590b6616c90c28d17010c12e45c180c612b22dfc2b321a906fe00280890e0e16fc53585c100ba18c40df4659a0be4b0c24a92c08b831c24383837f048d16fe00280890e1206fc2df82d30b8116fe00281bf0cf2022438486c5170e068419343a18b5e1cbc3af4337801228f211fc337210506fe04480050e0e1c240df4089811208fc36981c5074208ec201d7670e2d0eb68868121250d0e8611f8005059a100c044434d8efa458219bd0c3024e4352044c23f000a02240cfc2d30cf21b2c0d0408981121c5c0028089047e58340cf8247170e171c5ba814d231d067e002819f0dd20d220cfc089033e1c5a16cc31d244e47d45c19288837f0c74123419f800a08fc36582cd2c1a1bb433b8111144e2e1c49d834d09b23262044c23f0112001450f82d30cda1b2c11d86af19aa476c12d865527ba00341af85be811b04b408f911681130cdc002823f0d9608ec357870d057e091c44f83a1033e022416c86e92bd20444ba684d90cb10226002870d113e1b2c11d866d143e335435782bf0d7220341d6808d011206e400e80b50c3a054c24581be875b11fc0dc419f8d721ffc3368a1f19aa067c01f868b0dd204442998531075a3aea345ca1f0e1a07e454f88c90f85196686190b704f642b219bc3370422091a19bc70d00090c0e1818337250e21dc8304337825604b48254303a18621dc7e9423f86060cdc02180050cf208dc11f8743143e5d9c3508d56847f0c0c19b8043047e170402e87170d725ca41e980988c63010c33c823704b658544178d568b830c9c5c34337866e08fc38b4337847e00141818679046e1ae43578a1f1cb6091c3ff95b50eb21d7419b86e902224d4c3f48569030a2cc4555828120bd0cde33c95b5048e259c0fc933f2b821fa42b483d3066e061467185e500f619621bfc37f0c62489a11fc303000a08fc33c82370e861c3450f86a10b821d7a11fc303000a271c16f823f0e1a4cfc25887ff048e2dfc644902709264b22318c37f0c61196615990428c632a7481945e5a11a434c2a790dc8bbf2a8c82590c302564a1a2eece3d0a4a392a2a3cb7703f11446564879315a114067958f770562000226bd20f21ae0adc93443efa412498c15b90d086070c0c28083ef09ae03f4193813d107d135e07e824709ae3312197c1f9065e0cb455845018606084418e8a1f0a8e1404193851102760cc4bb7454786060c7450f85010a220cc41998ebb122a5d9a288d22724aa0c4c9464501970e27c4bb344d7a9c61da438b8a1f0d7227049eb43a1a50e1f7c91e431d9682489c102928884230844533922686070c740048303133d0c86172813f06910c0e002870d0606171c0a18cce863b0014386831d198a26ac676431d860600143868321068e1b9c374831d1a362ac429a8d14863b001450f870d0cb22cfc18e89e913ce1d22190c3490286171c18e8cec8607288407e80050e1a171c2888cde83575c9c0058eb882b729cc0ad402994d247d4825828b2511001601480050e3103ae557904a800b06ac01483030012001493c8321056a2854665815101d50c860d580050d6a0c840578d2f0da20b3c30492ff19d601ac39e85490e961d5c3754321800a00a44128ee51a450c5628087cb209506ae014871481d70bd475d40bb80f21ffa02fc0bb192900a600280eb0bca1c3c00280eb00be0d1c5cf899d005246dc18a906480bf03ac1a482cb09ae1c3a014c00501d6179402f834701d60014014807103560c8456287a124ba02d4320869f0d3a0ab421c93c503c608b47f683b70bbe0fe2190c071035603ac19096ed002a255a190c071035603ac165834709ae0014281888f048e07461de8c92835703ac165834709ae001428193491d0e09c4139879900d618dc321869d170e091c64991b51cca08b40e88561173500a6075805f068e00140d58029158a1e843209603278a0f44116402980be0d1c07582cb09ae06ac15780050a0600a467382751fa6408c74b906720c6002c00a806d00d65bb419088030f4a0e8421584cb154e19ec33087470ac100a602f834701d60b2c0d582af000a140c320826f0bba18c40068029008a010415693ff045245ec8e4909b23821af426f8547076e4d52318c3d10125177602f834701d60b2c26b81ab000a140c8318957170e091c1de8ba2864303ac002850316120ef45d18b868357001407593491d0e315c13882730f323a5c8338e951fce01ac34e8b87064241740d591b489af00140758239101e) (ReplayFast.packedGroup 6 0x21549ca441da72a16d435c81cd27750cee61f950d11061f34a988bd885bf16a436b849882732d5c09c840708760b7c19d8c34867b41aca4092d6867710ec61885a3079e303c5e68b1117d90b7e3c78c510b460f3c60d841d17b20cf4be588d8827318c409c82df0676196624d8c3086772ffc5e680752e6d0b7e0d78cd30802039c0fc80c90cb230ac2998077093631b422f8c3082731e3c09c8c0b28fa1804628973700ea2f6209cc631080207e4064833b035e18c41e78659183630fc59981970b520b7c09c469d84464e52332c1af00ea257a205c7470b36102c03483cb1286122c31b95468cb30f3c20085b519a64f3c35c86010fa61654bbe84ad04ee0d2438c463199a62d922f3c1d70b9902b62a6800902de02b22f1c779290e3eaa2eec47d1f25170e24d8e508b3b075c42b413980ee04e22adc5a900ee14cca0845479f06337422e816710d61262288c3d9296e299227bc43509af0f44607444583ba3072217c409068e23549a88732885b0e5cbb242e59d160b92208c1970822167211fc5f7047d06ce2d1816f0365100e518800913050fbe65b800917810f06575800915110e8e550800914fd0dfe658800917750d86579800915190d160eb8ca2868310bc2168c7e867f3c7c8de837b22f10cbe094812f21bd0c8680691b3051645da181cc5d06823432172c2e5068a3812172c90d05c90bfe5c9837119750b9619f8c9c85bf4f240db42d982de17fc0ed888d28e6065c03b8dfa857f0e8c71f42b982de573ca0642b7a04e40041ba905684bb17d440f424ba5264314095904c847f17ec2b54215824e04b47e441a182564202075c42317610226290851f0b06174c311405fa5b6486415c927280532acc9858ab6800b0224014806701d6203c002814319ce017c62b4005811203ac01487a10d3e00141908e870e120854b06880f07a25df40d082b729c62f941a385e32bee04520d0c2470ffe31dc0d083bd076e0f0463181f9068e1ba449996331d2e06420d0c1a104ba135a10ac08901d6001416f82ff2b8103ae044802900ce49e43048716808f003c0238d3a81cb06fc08840b998c61a72014c08901ca00a40308ce718ae182402fc69f07a2026c125809280530394002802900be022400280290172039407596c7116e538c3b4870d038a08e41a48511055e0b7c6b98b97042a2f4c341844481d703ac02fc05f05ca0d22115c63705b103ae3868f9b121e0d2415782cd05be19945e9828b042900a605c80890472071400280e508060c540e282391f36243c0ad86cb033e3a8401486950cda182476b8ceb057e272c00a806b0dd60ab43ab873c8173001438480890d3609d403682cf01ca001438383d1062a5df411f85110606332c2e180eb0172125411591c286072c0c3c98af284bb12547be423f800a2d6c38380890d361b140728ce50ffe08fc3a8904b10824a2211fc7ff011208e400286e9105e35cc08883a1166258cc32c40b981724a220e8c3c113b906fe59887fe81cb03940028709011206fc0e8878b2d8e538c2f383bd04e21104035957483a303940028709037e0524386880d12ce2e1c123823f04290396072871701ca2d6c0448239000a1a543368ed7159e001407281bf101a056c5c340e581121a6c6738155059e0f440728005037e022434d8ce70e0e259c0148246837f022400281bf04ba0d1c38681d1056f1e2cbde861729c617542f186c7077a4d241398c5704e255bc31b977d001616bca7486ec83a306fc12e8347060607e4002870d01122e1c12382b70d960d6c5cf88a103721b5437683d103a2005423f891119ce58541e78643174d0ade26b8bd1042a0adc1459109172e310c62b83bd07dd0c760778e4486070014ae0808905ff0f3c5d5425d837e022412e871685b31904376425d8d2a206211fcbd305162e5a10ad21321fe0c648f641bf8112001434d87091031068611f8fd28313002455e40ef8bba14c42938e3881cb170c11340b9a2320bfc9344089800a02240df87030172062407781a10dce1b9407241a1837e0224381818901de001438380b926521c240d0831d101a25643a48aed0da603f2077c089000a1c1c38481a1063a06fc0c4880d01721c0c1938aad19e633bc29791172592483491e80ef0cbe2d320d0c1bf011200140c480b912b21bfc30b86c5046e19e402482eb0ade3154376854909ee475a0c4c0b9037e022438180050e12068412e885f03120014044870904ba217c383831d011a0852169c5290a6a392a12ec1bf011208dc00286790ade1524362895927da068405c855a834302e40df80050112256438187070e121b14181837f0342217c484821515b63bdc37393ec842b06fc04480b9155a1c0c55b8abb000a1c1c38482152b92349c19793e51531085615786e9156a1df20d0c00501121c2418180b9037e256438186c5046e19e49f6874903422b6c57686d302090686002867901121c24383837f060602e43628aad064e0b4c0d040b9811200143838709017209744b3880d02760c7410a425d817206fc0448703000a1c2412e805d02820b643d2885e85b3001405c81bf01122564383825d00ba18c212ec0b9037e001404489590dfe1c1c38486c502a6097442f823b05b226740dc8015001a1d0cb0a875f039a4f741ea42d9800a0224384825d10be08ec383831d0172046c0df89590dfe)))) (q (q (ReplayFast.packedGroup 6 0x101ca1a979d06a6041453f8a87151641dc54884bd96925daa1a9c35319a601941c984072f3a009483b857109a224bc0cc86b7086212f482288491dfa199461746b797e619963a1866489a3019483b8393080e0d4cbce802517722efc5d894e30a520cd420c80f50dde1344ac64665897653e22b8cc2d177a31045f883352ed50d4e66980650726101cbce9435004a303c6098bb514320f7c5f4833501e2538c37787430b6a17ec4b7897120ee50ac60a8729016e12ec29494d3297258946ee8c171116238c2b885cb06a61542318d3cd0979179e20a93988bbb117c2fa85dc87270e4c9ca45c3ab921e221c9c5c300ca334c83b80870bce088424d86310b6a1d0c2168393138a0064008897f1316261c4b2892b0132117c292807b20e1179e0329077010e179c2e18631125e10b421d8393120225fc4c5898712ca01e443243a583ba0e92318c0650d7210b22f3d3950bce087c4b08963093201922f3c5e700ca10b44be89790725179e032842d0c62179c10e83cf00ca10b483b86b9010e2d241c9892b120225fc4b7841112e518c6032842d2f3a179e4b189610725170e66980651306261424cc42d07274f5c1cb8383178d0d4e26f8778854b0a94438433b83da4c4c7d541b78eca06da0ecc8910b92353a0dbc1db10c505ee332895f00f22c8a09cc3d30445045e9ff817a80cb04e40048cd300ca391c08b8ddb036e32ec0ec8e3f03ae00246dc85c283b3002465d81d907a25e5419d81770b850cee0048e050332391c57e96c31af907660048cbb17264f3c3008a571ca106de0048ddb25f600242e18009172605b47d588950fd6206c004941915f9045e09c800900ca10ec728811707a6002417f411799a604e400480651c8e206c21d8afd1ca24bec5c9816f139238fc1e7849880cb0d4c09c8117081a334c2ff800900ca5e541a3849b067612e40db8b8f07de38ec6eb816d032a075c2d4954b00f634620dbc1d9072606da25cc87f2c661c621c9c0ad0012075c2e68b8914ae37420dbc18b00122ce4646872b036d0cee206979506760f520ecc0091ba632cc5c58a570ad5019666984b90d3a019424d83d10725019603283d10bce07641d145e7801207642f381771919179e00489c903b232c2272c8d715f112e603280091c6e374c65981d71b72135a032c5ff001216d43098629279e1ae411185d10c020f440e681c727a612c425a839308ba16543af87292a9219ec330800d00ca12e43b184e507462b8c57b81d71b8250da272c0c709ba05dc8488fcb024a41f226ec0091baa1cb464644b980122bd46e98dfd1966390468a8177033210d4079855715263f62205c891112a21d43f594b086a74bec08b83d5103604e4206840719a651c425c84dd0816126c0048dd7171e2be453c8352881710e40d487472cf216d46ef947127fe206c00486130a9a02b40c589c509ca102c2cd838726d2188437585d507960d946b9838927c61c3a272c09b1cf63bd4427845f171113760048af51c6e374c5c580772e6e135e24d856a897310e40d4874727fe206c0f185b50c264f3c35c85d10baa18043af809d18e258d408983ff06ca551cb5c83558c721c14387411787a6045a0ecc76303ae14fc307800903b21cfc0cc843510ae50dc1b087ef0fe216845a992970f462bdc25c847b11ed07660eb800915c637ec063901f08be14cc3f287e7276221d44fd877709c9045e1e7813906aa00242da8cd30c42126c2e981d909ae137459c8b7917162e245c7876303ae50dc2d0853f014e1fbc08b86ef16a611ec28d8b8c89bb002426e83ef1c7638040ca94370b521fc468c87d92bcd13760b784dd0bce065c0608d4906fd179e0048c9d0bce37ea26ec0091bfa030465941d98936002466982230c520e4c0ec8b3916f229dc2ce8b8a872700241f78af90ad616747004355879e334c09c8009103610ec24c835514ee2e2c0638b89171629dc2998b8f08be026c5a380791fae53c483843558876206c00481d915f2380471d8d190b5200245888da083b317fc1cb816f06e60024669809b109e0e541c183931ff23fc4802871b0cd251cc0d881d903b61f5c1aa939b105607b43fc88511d55126621d881b0b6a334c35c83970fa6505c2ca84ad096a011413b83ad0cc21c3c98786390e0906de2ff800913124fdc0b788df276232cc1bf88e70b9623a4409916f09ba1de209cc139093230d4bca881b09362cb45e28c51032a168c81d8c0b17b20f3c60d84d7187e01ec0db87d9109a50745fc449982721e3cbca881b09362c845dc8c31032a168c24c8c0f09ae30ac5e68bed09ef01ec4699539036d135e2da979509364e5466986b90fa61654256958104ee053438c4499879e40ec5ff433b868e1d1c2da8cd30d721adc38c875f0e2e1ce4a9986e10c861c1216fc07b05bd08062d0825c82732d5c09c8631040230d459692fb178a0cec626841d0936314461f83d318160f443958c1b13f6222c82284bd17f10cee29480f3067616d431486b907a2073460d967b0d7a12d2100cb57027218c43c78b210f1e1d8c24c860f0b6a080420e849b0c4230ac61885d30a7e16841e98bff09ee0f443958c0f13f61cfc0cc888b11da225c3bf847b2c4508063c78499185e242c3638c2b2a1a220c3fb84f70402066426b46c78b6a18a435c83d1039a303c25a84350d7b066423d96308933) (q (ReplayFast.packedGroup 6 0xe821a4c13b08510d062c9858c864701f438e430980fa0e9a17fc07d08190b6603e8406858b13d44d841e9835207a215fc44b12b90ae603e8ebc85270a4c1c0428f8a9620d2101c285191d07fe21982028163267422085c2815314c4579407d80ca01f40ff80b10152002462941ff816201f405480651ca507d637480dd0a8103364ca8009147d03167018009183102c61e980b1015203060328a9e816301f40548065001217fc5c883cf1c0607d475d80c51972075c4a08857018202c447040c58012019405481f51d7601f41e78e03172207fc71180cd018a100430c8065045a00245c88e03032e02a412383390572393c2a285af12a655bc1a4918a83ff076c0cb85ff001201f40548065048e01d444694731c9e059cbd38e45203e1f8441b81fe83eb0194004807d17220f3c70180a903ea32e40eb894128da1fc441d824703ff234c66641f5872e0194054807d00122e441e7824700ca002470181970e7e1d8c666843311a620f441d87dd11e650343bf8e4f0dde1bc42d78e4b1416174c184407d87a61e4c054878d172630d40fa825d00fa1ca439b93f71ca101f6054807d0f1a07d412e8c351726100424285a70be20bfc4f78e5102ce5acc72386db03fe369212ecbc5001232ea0fac3d30f2602a43c6807d172601940fa822d278a38140cb8c350802121457e85f104ba394468e85ef271a0afc723425d95fa031415c41f58f2602a43c68b9303ea3944054807d0f1a0f3c70287371a3a16bc200839f282e17c46d2827304c60e544db97a70ba6391c4298e3f0d7226e47268527271e142c8f141f581521e3403e8b93079e38140cb8c35080212145218a411a3a083ca0682b9158611743eb87db017e032c9cd86ad1016391c0fa839d0dca335421d8e3f091e12446d2832b04c60a3a03ec7930f1a01f40548e2483fb051438a41f582de166436681ec80fb0f4c0548065031202a43c68b932fda0f3c03280a9186a07f41238e0500fa0f5c5c38443084a07d43bb82631eae3ecc92589d91ca107f639487371eae39420fac0a91c0a01945c3842507ae110c0cb8c3503b6290c520807d0eca091c131888d03ea39441a585450b5e55bca0b9249072a35cc41789b70baa1c9a0f9c417068105d665c80091785033603280cd001212142008e228163059c72797a71c8902a60ba80a9016200240668065184e5e74b63943517862fdc3818c19065a5dac62540cd80ca309c2008be2816305d4054800900ca0f4c59580b1178610545eb939906622fda058c0a9001201940ba83d316560f5c20482af1326263c3a183cf17ee0e0c60c8c4f032e168c5eb843b066230f4208807b152a02c42178c4b019a31120bac79301530f4c05440f9a07a1ddc81f40a9879e02a207bc5450b5e1baa054c0a901ee019465c8b9118660dc41c18e4e81ef019405480f72f3a388a07bc06501522e443a183830876393c07b8afb05b230ca07bc0651a3638f403d83d71c06065c0328e3d1c9e30cc217816f1ace3912054c74301ee2de4590838308762e3c5c4859f01f22ce405496c716c21c0c4b4852b171902a659081d70332167c2f8860b08122e04157876529aa109c52887ef03fa1d9c9cd83dd02ea14ac298853703e602a436182c501a103e65c7859f0a7e2e242f88b210c161d0c03294bf17022d843b281db084a03e453e882d14ee02c45c681bb09762d4c29c887b087903e65c48b4700ca10bc116809b14ee14dc03c901481ef1d0c2f88383087603dc07c8c0f179a561c61596af10a64e342958c2d151630bc21781fb897e0c8a07cc0f70be21d0c20180f904ba5b1ca5d8703081e07ec70096d9193907ee0fd819710662b0c1bf852b1969097665183711c4103e66868c5d1a322c64a5d40f78be2169c3a194bf08120abc2168c2b12ee25ec6078bcd18622fb403d8197271a2a2c0588c2f085e30b4066c8651ace097407c80f702e205a4066442d8e8652fc2f884031c3637cc68696af10a614dc70e842f15d5100e2f881db080610b47008dfb02de35e2216c5f1032e22340fdc42d03f510ee35c87d28807346431a8d0687071d0c39b85af09de21a4a378383080510b64298e3a88075e9c2b4845708ea0044a1543dd8a7e17dc3e743538a6e14d471b43238e06039c3c196e686130e544db42c588aa1eca0ffc0cb03ae59643f087e7208a205cabf946906120b12073c70307ba5532032c35300ca039c83b84032f2a0c8c0ff842d09361392216c1af09ba5e5483b8009085a286420782d503ae50fc9c98294885b5e5483b8009196a0e8c50486ef18fe317419996f683ff039c201832300ca5e5483b83530012334c7208af5196603cc0eb8a191412101c20786ef1b3a3454a1a81ff2d8a37f2191c0650646101a201c0e700ca097c20340e781ce019483b83530012334c2428401085a10ec24c86a30d72100c5168a1b146a28e423e845f0a4a16840ed876516a6219c24b40e781ce3a6a26ed077001213745b6979515ad039e157840906a615c406582af00ca41dc0048cd30cca1adcbca832301ce045416a86db210e2cd421646b786a600244a384988ccb0d4c004849b0cca28e424c466580ca0d4cbce837106a600244d1849889cb0fbc00484e48ae3334c201849980ca41dc043849887273f747ec83751fc90d4e1a9839300ca101c268d4352f2a0f521a9c39300ca) (ReplayFast.packedGroup 6 0x1514a0f96b30eb2115c18e81fb0882039a18eca2d046e08e43238019146a122c295859b03860c720c7c42504ae0f744bc8357141228640eb8a350dde279c207885c811f008c21285bd04ae191c00c81c9037a0f7430b8743011e027c4ea84590ac1027e3a18651002218fc39c875f10d21c343858477038a1e12047c1bd084a095c1ee87430c2e186c3268011003e2b64b91835714320094203809f099200141f1855f0bd1008e212825707ba116c35c87590eaa16f40118011011e06f40c7809f8c2e16f400c854506ae250a047c425145a27dc12b8237002218fc11e9751013e28e423b872b093212140478a30893328b44de8237002208f400c8915012e01e4815905a890b235417f445b884a26f42de82570ca208dc11c863f1ebe093c0e481c3039a0f743a1875f0e72158422d88db2de6245451a852f0ae5116e323801908b30d5c2454457884a095c0378978884b1e4c12b433781c60bda12bc33704ae28748298ad884af019422d8651046e18fc11e975109361ce20f7c23b046e13a442d41c58baa567a0c1c0130476550a066cbe70012360204ad5c104ae012415a40879bb20024604401b83321692009c01312b22d6c3e480ed00365e54669849b038a28cc4a58a43134a25f451d860f03ae51a43b1802183de1fba00dc01b1d82006c4ac8a4280371e3c0048959132d004e01080cd090a060c009801b1eb6025424c808708ae41dc669849b038a28bc5198f31084907160048a128043293430d81831eb6021c327865308b218f4aa6856f038a2e5454d8793004112660c1894b001224b2242c905001224620c1c64f0ca618f40c18373090a00243c789970ade2822242c183090a4e541b98087019a1e345218357804a34da0c1c485010e18547a6845708b2126448c8a0712fa27e40c18a3b272a03342cf878d14860d5caa68a3286af01bc4d289cf06ad126624293950f260332242c91d141e087424280cc892f47cc900837922790c6e878831b235912160378ec688db388470d845f1c39108e2368c7d1b32108c6c9446d88da107c685446daaa232ba235c5a1032e05bc03b954a864b0ccc19244698942129c2cd44679c8a0024622445b93ee00244b6445584765552225cc5d00122eb2221cced00122f2218ec50720e64e0481341a7834e0c7221ec0cb1a290e1e3208387099110ee5f68c35086e2ee2217d5ed26e6150a0fac1f508d910b60cb84f682630374302813083df1ab49cd81ef09a61662214c72f0e7906ce0d9957e81af035c49380f5177d109e2d889d72b6253740a7442580ee27aa0b8c5350a6e32f20b4c17102d21e72133c50704cd105e03b84088823184447e8ed083cf4c740f3802707f20d9c37144058bfe05dc3958404881317e40b78989299615ec44541b3832a1fc43ec81b287b74cc4ac74321a9120f6ca1f4269814609a2173c32105ce401c1469180880716cc96c424d8bfe09321d0c2731dae55bc31b87452de21d7a1cfc7232ad50e0613982710c86005c1b6413380ea04ca18dc31b23150d7621885a486a3315c74242e786420a241439016852712046b1426589f2203427d413188ce158c1c0872f04c9042e00b8350821301f41ae408faee64c5c4fd406f8c36101cbce800907ba1e34004806f15fa293408485bd033a186c5c3839f030a042c0478b128217186c1cf81850a8a2e1c3c6800900de2bf452681090b7a067430c82e70ffe08941498111021604c2173c78d001201bc57e852f0c362e1c17388b50f9a04dc123439f8f1a0024084806f07420f447028afd2f6e05dc39584031f7214bc589406f8c3600241d097b70f1a001417f8a4d080e04242f9821b07a25e5cbcc88dd00de20741238e0501da103c5898b872da6044413181770e56149c25d95652f76222c28688370af215dc1d9408f873e023c3ff439f8c36101c52681e308da044417388b50f9a0e7c123440387425edc52681090b7a067430d817708061ffc35c89810116274c2a5845d18e23ea466a853508d20442201c61b170e16f429b8fb90e52505c123827304c6464c0e3914c82170ccc123408f8d7211aa037c1e32e6a06749a68f91272201bcaf78761254a009c0e4814301860f7c1f689da811716f435c93bb011e022c013810b098e527209bc079026d0e861e9810885e75ec478982f2868f0d1c9e341ff83fe501c20042938c0a119c2b182930e5e1bda1cfc3331299069eb4d969c80df515c0bf80911ed6067410d95ef0b624d340d3806f077a0e7a17ccd7f05f101be013855d00dd0e7e30c8e870bc255ba112c74528b104261cf861b021208b4112439f82120e7c20483a10c3600242f98ebb08061f64456949705ce5cec29787ff02222c4c35c85b9261a10369dd84810759102630d8109045a4f142034225844a101a084c1090c361d0ca5f84068807169c3c6840282130e7c1ea839f074210249ff93c501da04240a081450c360024bdb8b13081a1ffc35c93c70e2e1b14672440d8a56358445488ab10f24e6ca4d85c911a1102630d840785b20012201c0091bb63f1470244018e7e10ccbd043dd8f1a29021d3c14104590e8630d800919c50e7e03e839d8c360012128c07d0c7209443738f6e836f17fc0db439784fe2e0a149c45b05250e5629285dc83d718040f54389801224e21c1c77107110e062dc96c086ff0024b3d434b8e82))) (q (ReplayFast.packedGroup 6 0x6c0e1859b0d32510427c84850e5e09dc32a877d1a6e274c1238189022202a42b9477d80ca0b54293879302e9195632a90ec8ee30194114862d00120b54b0f90f680370b9c988977d003507061b48a010ade233c2bb808305da398c03e80230a721d643ad8717059e1dc40ab81511ebe070400d96f32d62339477682352d051dc616781c3039a02440a9801b26d2093c2cd417180ca1e6429381708ecf126428596e686d31d9c1b4476b84520cfa3b3c5bd05b201f40118539282e172a2e6c33306623aea1b4c07d004614e416c85cb0ece5e7446786d906d2505a2e5c56f09f212143934369810e01942dc85af153e04440c281890ffe05dc2e68ce30b960da23b3c083010e0194113833e892f125c211c42322aa0ddc8ad442386ea329a0f9c1f308450ee6043806517225cdc72741b587721c841c581b504251d861db83808eaf073419f401b88861b5c316800918ba341c68a8d130862006a19fc33f1e6a44e2316cbad0a4e2f322fbc5271561178e316960686d3021c39585f70bc5058e03e83e902c60da23a8c37b22651d367af82468e97019412347498516091a39cc229212604440c48a9f018e3aea399c2892b2d1c76383807d0046019427482468e3714e435784f90e4e1dbc16c46e38dc64a8237bc3bd07a91bb69398ef924ed1ba62d785bd03151b9e1b282d88dcb46c4850811f21ed1b8e1bb927c81533bc429a80a88c1b183455c46e18a4e30ca36bc06518ce149c68d46d39cc60bb40a84655a1ca0dd487945f39e023ba41ba8f0c8bcf47a489d837923b9167e81590208a4f149c1eb82d88a4f019429387930da5149e3c9852700ca162ca1a80c48a4f149c2c5c0090181149e3c9800900ca01f40128ccd1a6e312c5ac8bd6872b002459641318d9615c2043c07d00ca04c4043435d8662179a0fad649072a21ec3bb895082631b8c36b807d0f2604c456b82d92f6e1db4bd794e31a6e103c37789991ba904c603e97b700fa286403e87930dc207d46eb806f00ca04c411385bd05b2008c1ef8235816e13d20fac2350dc104c6370807d03ea1e4c0988dd7046b167c16c876d00de1b5c3c9807d1a6e50d417f8d811baa370c2938968826307d4370806f0dae0b643c9807d286a370c17f81990be6008c11a81311b0237441ae8dd283eb01f4bdb4131804607d42c581310caa375422e89131ba114ae73187168a4f14bc295852715ae37446e988cf068d1b8e03786e18f2601f45ff46dd897624c436c82f28daf01f40328c970f26323236aca49210a047486342ab8da20aaa369c009184d1b3e949922d061e495a366c6d1055109ae2de826a8a0f141c2b046c7a506434415992628927197424982028d7708ac99542af855e1aea1eec2af07b91b0e1579334812b0abc04a41f9855e5742009c01303f107d60fa81f8826304c40fc442f855e10ba0f3c1e703f11af6ac281f885f30be40fc4347868e07e2115c2af0455094612881f881630abc05843f1855e0fc21adc2af06b51ade1578acc8ccb0abcb3e4383870607e221fc2af087d19563a681f885e30bc40fc45398a7207e20dcc2af0371194e44c81f88c9f21bc0fc46258c4a07e2326c2af1f61191e1578cd88c7f0abc580463d855e326a31ac2af16f518c61578bda8c230abc494460b855e233227cc4f903f118161578ce08bf30abc76445f1855e35922f7c9a703f1179615786d48bc30abc45944c9899207e22eec2af1d9917261578ee28b870abcae445a7855e3bda2d2c2af2b81164e157947a8b1b0abc402457b855e4cfa2bcc2af11410a9e15782a685d70bac0fc42db85b607e2176c2ed03f10b4616881f885bb0b740fc40df81be07e2163c2c703f10b3616681f885970b2c0fc42a3854607e212cc2af04b1096e157825a8aef1b840fc4571855e1bb2074c2af01d10aae15782aa85530abc154456f8dce07e217fc2af05fd036606c81f881b7036c0fc42a1854207e22b1d78b0c4115760d4963481bb03740fc4555883218c2003d375000d0b0699685e5058245a4962854f25a90df61be95e288ab1b4422d4013802611520fac01303e904c6009813083cf004c0f343bf80260efa086c0130219022e009808a8a97004c66145458026294a2a1c01315d11506009876084d7004c1354235802608d205bc013016d14e6009882e8a17004cb4545078026335227dc0130e9113e60098d7289ef004c2aa41038026040a27ac013285513be009974089d3004cbb344e580263c5a26ec0132d49134e00995348993004c9b341a580260692263c01327b9128600993d68933004c9f6448580264c7222dc0130ca9009e009802688b3318c8304457aa565212212c01303921e021eed54105ed0c766598009177907ce0f98fc71975095e97a93ff2bf107ee33a96ca8347075c6dc418f8ed62552073c2dd267d027e0d183df0185023e2af86068047095c2128023128e169c4fb897900de500c4d14023811e10944de85bd2daa27dc12b863f07ba008c35c886908ae5bc404f8cc12775027e51a89a3046e007c11c823d0032279c08c826301f643f4880837521cd008e21280231462095c1ee87430c2e16f43238019145a027c51a848b01ce15840c9819d031e268a073c42513ee194431f8a390e721cacbb68084813f109412b835707b9008e212825707ba1d0c30b808f004626f42de83d1013e) (q (ReplayFast.packedGroup 6 0x5c628b86150229057618d8b510512091a07bc065020a05c466640d5a18a47dc1cb922881a32e943af408f80020f7c16c401b8002006c04783df18d5023e03e80230d5e13e400d80010ade233c16b808305da398c39085490e0e021c0328b870e3a4f0c3ae83af011e0f441a880d10e560612068c06507a2058c3ae87ff02222e1c39082d903120d9c07b8569038e072406885cd01aa06f410940f780ca1ffc0888b8700fa008c6a995e91fd201e475d826b01aa0a1c14091e70602476206ac6cf281e14c4350408f80fa1b9c1ea403787d61dca00dc7070ade15dc03e802302b9000e24780370cba0642000c08f00060b5c041800101ee186430b85d90bb61bcc1ff952f1e5d000606a808f0006006c16b808305da01f40118549000226347418eb109f204a434d86951e6e0b24765419189b20fda0c6caf915e6117c57a40f7811e006c03e86e91619035604780d50d36000c0418e631e523c9c00d807d161a0d4c32b8341039603dc0c6415d89325b9c16c40d59cc6020c2b7801b0006023c16b91eb23fe3ca4793807d0046019458681cb0dee13ec48f91f6811f023c001808302ba03548c0415d8036071c16c801b05da398c03e8065031608b4113811b038206440ae820914b605420e0c07d08cd064616b8619011e000c00d808305da398c03e81c10ade15dc0118507032213e439785ca83231abc34c91fb215e47bc0df8ecb2439023e03e802300ca023c29c83d10322089c16c81a9038310e41e54191811e01f401183d10d46006c0418e630322093c7af898d00820b640c5874f06fa16bc21481a5044a13e20c8c08f00060b5c04182ed1cc60b641eb83a922ea45dc8b990930d120bec134408f80fa006c351808f0dd20642047c07d1cc6020c00d808f037f3d7c0e483d4811f280400d856f119e01f401180650e96185c27d836908820f941f18d37011e02dc2f48a5d0d91064603e80230a725db20abc1c1022a131207ec72709f103460e481c702ad000e0c8823501a2000c351801b0ade233c731807d0046021c032850b022214e4275875f298e16e40df80fc846b000c351852a8323000c14482d901a215bc2bb807d004601943b3824681a3034403281910c2e091a0c8c0d105b2006c03e875b140215bc0118065032251bc0e481c708c2233c1768e6300fa008c03283e307ca091ca7182350e060da428b81570ee106460329435048d034603e801b119e352c50080030d460b5c04182ed1cc60194144827f01a248ac7af90b303920f542b984d9080d0346144875b161a0d442ec85db077a0ffca978f7a8007006c16b8e6301a20644001826f140209c43ad8b0c84df021c1a583771f1e3e3493f8b0d050e09bc82c434b9f824a8c7e18287161a41ec137c04100c25852001c0d10322021c137849d06ee4b7c068819105da09bc043849d06ee438c73192a305ae49dc00d88cf00fa008c09680031d964b7497094c70d360d2c27c449d84de03440c8801b0ade233c1768e6300fa008c24e8d530a72382a24ed2b3219e4ac4001927e88cf008c29c426f81a20644137801a84e3186430b85d90bb61bcc1ff952f1f5909be2b7807d004601941378271077a118627d824686a716142c88b0c84df01f4011806506a613e4b5c826f0ab21e9c123435380c2019c4678d4b0c8609cc1de88cf05ae0bb473186d306a62d44221435389624a7c864929b13e641420c8c07d00461a5427c869504e61d6439e82d881a3035406840fda53a0ddc93d40d580fa008c3ac871a81a3064400d88cf05ae0bb4731808700ca03f493f90c924b20ddc01a80a32546352c94d866b09b21184124849d01aa20042468009268a119c1a980d088c3398c467808300fa01947af81c907aa101e0889435080d03f60c8801b119e0b5c04182ed1cc601f4011808701fa3d247a59235217248941bb8035025a028c9298d4b249a19ac26c800301a23d7c3db81c926820f5423085390eb64ce42468a1081fb064400d856f119e0b5c043827b01fa04b400185f705f60d0c413882326764d2c2f145f7a4c20ddc3764003825a00d433584d904921e7c4008009268a000a07ec27b05ae0bb485f82fb01f906460c88e63010e17dc32a923306ee1d64928465584f61c722fbc0870eb21b8a0c8ce63253e0b5c927827b032203f603280fc83230bec93a401b803606441b4d79d05b10ade247865d138506461b4807d03225ae438f801b0e52233c16b86d900ca0b640f183ff081e10e454f808700ca002403785ff0222061472980c502ee1d8c3bc88e311d620dc449895328461a4a0c8c01b0c320da42b785771cc601f4011872f09f21abc0c8819d04c3141c34c8716832301f401183690e5e13e43578729003614e40c882d92f3a0adc36c8065153e06245c3806f0bfe338c72980c50ec61cfc21981970ef2238c41b88ed0766100413095211c950ade36c80650e022a7c0c48b8700de17fc72980c51c961d8c20088f10ef1064630c81a9032210e416c401b80360b6212fc25f07260adc2f9c12702423f421c9c1250da9097e1c981a1a10a04bc0d041c18bee2a6200dc0650036089c1b4807d0eb2097c054c8cf01060bb4731808700ca2a7c0c4811119c6350c0b69125225244d484480350e65006e1e88369140215bc46780831cc601f4011808700ca070411485f30a721d643ad87172ade) (ReplayFast.packedGroup 6 0x50b4aec81f120ee03ac032823b0ba65c2c38582f90ce62aa40809627049608d422497050e79093e0b281c1038602d40838051021e01a4a539603055250b44ef95d920ee0194309823b27a651f42e885d30baa175c30095f708e64e542da82230e32152c1e882c70e8213dcb648681098e0db2125c00920ee2d5211ac00904960cd41978bef2e262fc20b2c1c1016a070c0838051021e01a4a5382a9158a5764166830b02ca089e0bc82158ba60696310826d2641059600490770e0e3d7c14e410783e2070405a8603097e194c0dc938a80a306944a7810700a2126c43f81f1038208ecbca9395028251f435a86af09ee174c2eb82150d960c2c997870709f2146c2cb816503160896263835e82cb014c081836702c90856a3e85d50ba21ad411d84f70d5e16d40f881c120ee019430986450e2a1b4428c81010a8a166c0c980090f1e2cb4628903b181507ee004878f188d06960e085e50c62160c0d28145290906960e080b50b25041e24d81c1016a041c2d381b90e1d041e4a7810706161c62083c94f020e07c40e181c1016a019411d86bd054616d4a42894f00ca191435e90770c260504110947d0a721c5c2e885d50bae1d7c3808519098e166c3fd81fb00a60694b64410780a207c40e0810726a602d403282a9037257b431c814520a611c2083c05126a607c4032894f0c8a126cb1940518382041c0f880b5038608ec4c082a92c0601440a0862880a3253c4c085b320ee01949e996270ce21374358821500a21914383953c842b079c331844883e307040e182150c0612fc132804b044a12940f881c1016a070c25f970b099a180c83b80eb0012184c66d857f07e62d248d64225827a03742d391e4842b07040e180b5270e07a609e9394838307042f2851f261214742c185950f1e41dc004806517f20cb4669849b188e271462886db12464a1438492c48383070c83b80eb0381072e2f98fe281d700240e580eb17f107060f484810382126c66984b9272a070c83b821500121e3c12e8bf9165a2f6462881950662248c81d9291114a302a10accd3001208845a4878f04ba2fe46238a97187e084e0788533221d07060f484810386002483b8065129e0b3416582e9042655b41c484470a3e4bfc24d800d08e607043c78923256d084e0f485970b06165430985890dd60b3416582e9058e253c24081c3001241dc03281710e16521431082230baa175c1e881cd08920fe43c78c47152e30fc5ec853304cd07a628e85d328f9072e20f842104b9070e8959077272a334c10e849b03d208340e18213039600243c78bf9165a311c6288b33187e522c20c9673079e306a0e5c49b19a600243c78c4718a22ccc61f89230395084e0048b5483d351f42e9849b272a087466985b52256002483b93090a3a16545aa89c500121e3c6238c51166630fc4918533013641c20e5c5330679070e35c8481075a4f4a0e0c00915f215ac61d8533154906861c981a0834f344c2998d1483230194af6842f2f9a012c57741878d9619b42b841718a4224dc28f416180de2f320afc0590f56136a08bc1171492094a0aece050a4e32820a9c00917e1045e524821482031a3c22a40f7816e21a206ace0300de303a054cafb00de2a2a04fc5a702a5023e00494370e7e1fc441d819900ca0ecc3c68952810746ec8be8375225d00de00087188037121400983fe8003000406a807d006e57e40b0809f004615bc04784fb0e4213e40fd801b0aee020c731838102ae093c1304037813e00dc03e80230ade023c27d801b00ca0f4411380a8813f00dc2bb800101aa1c8403e80230ade023c27c81fb08ce280400d80831cc6186403e802309f616bc390806505b2045c07b95f9003a003c0b0809f0a864c6c243973102821d3207bc6190b5e01f4011855d0352141c9b48716806f15dc00080d50e4201f4011856f011e13ec01b84f903f616bc1c58a010036233c0418e630722057cab9855f01ee186408b81a903d217a4080838681ef01f403283d102ae089c0c3804105cd035606a807d004615bc04782d909f6006c00080831cc6019429c80d107a21d849e293ff074e1d3206ac07d004615bc04784fb02ae006c000808305da398c3b080f70012149c5d8825d0662108406a929481ef398c00d808300fa00043b080230ade023c27d81571ebe01c42b980f7119e021c032817102ba09747238e53186a075c29895c31c7e02445c9417180ca2e1a0aec07d004615bc04784fb00ca2a7c00d807d0046021c03285ff0f1a05d421b96f90a7203441e88b9082af18b436b8009100d03de03e80230a72006c07b84eb00fa008c2b7808f09f60194114801b031602a207bc00100fa03dc1e896b681ef01f4011856f011e13ec000876100ca08a400d88cf0aee020c1768e6301ee16ec0ab81c318e2057413b81150ee212b42b984830e0a46640828ccd0a6a2b2a0aec1c90b7605742e789b682af4eec7af815682bb16ec0e481c308d215a207bc07d004615bc04782d909f600043b0806504520fac1f4801b119e0b5c04182ed1cc605742d88171029e174c0c887710ae603dc0d383310635053e2d8814f1aa626da0c8c0232bee13e41b397da82e316c403e80010ec2006c2b788cf0106398c032942d08ea15a40e4874c82bb01940ae81710e2d0576032822902ba041407b86e482bb0194114815d0e71))))) (q (q (q (ReplayFast.packedGroup 6 0x1b7c0db81d715d62a8497d8a77026a083ca24845d0e524be209acaf9151629dc0b785b500ca184c0c9819715c60f3c3a393ff0872062c2cd8191026a0fea164c78f15162be429f8cd315ea01943078af3031a0b34445889505921fac1e09553036e135426792c12c664b2a166ca8b0b32101453b83d301590b26a3e878f19a62bd457c8a8b15e60b2457b8065059a075c55092fb14ee041416b8b0502ca10e4ad642d7879e0b5a166d47d0f1e334c57a8af915162bcc1648af70b42175c2ea9489015a0b3497d83cf14ee041416bcae304ca2ac2166c77b00d20ae2164c1f50de22b22152c5fb09c10a8e36887108523245c0048902806700cc3da80cf001205ac4a489450f3509c65c78009165109be362857084d7499c2df928684d303341b7975084030c24ba880cc83d71be466480f5190d05e636586790ae103360798269015b03340f5811b01e6021c6698dd317fe031c1358dd520ee4e540b2947d015a0874646978504023732056c1eb01e6334c6e9811b04d637541368dd10a66126c6eb8bff018e1fec056817929e24242136c5b5261e107435c840c84d703cc6698dd303d62ffc06380cd0236141429480f504d618a424d8dd70e5a323410e818b015a43ac6aa909084d703340f580f501e6334c6e98bff018e3744171887b110621cc3e6979f08ba21846eb90531e22059cbe086a516da087464642699bb2021c1ce41eb81e609a464681eb17fe01bc40d8dd884d309a4043800484d303cc1348b6d0936375c1b88bfe84d35e540f5402183ae0084abf41eb81e62b5a0ccccd32f9903ce00480f30f263022079c00901e62a14134802503d62eccbca907719a62c7424d8c051806065460385f50976168ca7185b517ce1bbc07d96a903ea1fbc3f98c010d5a4ebc35c88690a261ca423d855108ba12b2079c26900121e4c604826b04d2002483b8cd3180a300c25d800903d62ecc0798269004a15d45fe8743286a52e40cc8bfa84d741dc6698c050a52300a134c0090f1e302a0f5c1eb00121e4c40d8c0883d70024542879318121e3c6058be720ee301407a8cd3180614a40f58bfb08322824377958d11062084b878bca83d700243c78e55181506e600481eb03710896328822481af046c06b426781d610ea09bc52d026d09962d4842c808f01240234261ae56217a129c0310925093e09e89d0807b00f4b29410184760402125c577070508d61dd839e844f08f4390845a843316a42a342158c761512023c373008d084e34b8b3c838714a422f81c30252048c152888084032794ad641f18ad6312461d964f29d907ae22f8c48839711bcb5541c390ca047c10041c18baa32aa0dcce39001230e20d2c93d17d9068e13f9034830f126c9a8417b8236061c004817a834302d40dc4063896212b40318fba830f213c49a416580d2126c028907700ca4e542da8cd328fa08742e985d7031605942cb8595090227140bc88c1030e147c10c86ef081e45940d0818d22c5068646081a10e56068c6158b891c7e1d8c87481250811068e2998c2d1c8e2e2c3b18416830f1204106851922ca06440c381a18ad614cc71d4191869a2bf20c3c187185a14cc6154187869a391c4e48e3e82f3062c5ff8ad71bae374c6e88861015a14cc8b7416580d24e5410e947d0ba617442da86130a3a08242cd874707a901a65a1806900a2196426b869d00d21074028907709360f446d08cb71ca22be471d84492ab203c4063818680d3059434e806902f21a740288191196630b471b81d71b720f4c6e941918d3a014483b819104ba30d457e8e3f03ae031ca8983d31bb5064634e805103222a845458af303460f4c56b41918a9a1a74028907703222ee463f88e51962239c29983d10892327421981a08323153434e805120ee06445f68d9b018e14cc22f83d108923ad40d0d2d729e2437a0c8c54d047e1a74028907701e210dc0c88c2b0a66117c1e88449223e4b5ca168472832310dc07881d7018e1fb414a41878a66447caf290de82f307349e941659e361a72087c5d32cfd041e2c1948480d301a43858171034a02d42e9817880d301940348107021e02d4a1682f90e0e089a087c10f042a1472087c069020e019408782f9001a1914ac7858302e2521411186ef0902012c178805120ee05940c881871b4a391c71f8e511a3a03c422f80791fd5061e028806900ca041c08782f10c8a0be4025848120ee05c43778583290a088c0b281910522061c6d08c31064a34620c8ccb318fe32c44738c5d0a660ccc94c4187a0ee01440348065020e043c178848102e21bbc2c194850446059414881871b3630ac1928d12830f41dc028806900ca041c08782f1090205c43778583290a088c0b2818717da30b45a48212830f1d8c02881d7014e36e41e881171b85059657e8aa115162bcc57c8763014e075c6dc8ae3079a2b5a087c70702e1041e0c3819080d3014403294eb00d217942ee8631091212049a9861113da147c083870715ea063436d92c480d301a408781172e5104e6985810b0c39043ea758051020e2a8454581d7021e045e09c9394821f275c56b962703d62bcc6dc8af8820f06841298117039501a605a810f00d2529cb01942d061619cc11d9727020e040438a41078ce6190c3b7854480a3070c0838051034a093c0b281c1038602d40838051021e01a4a5396030552) (q (ReplayFast.packedGroup 6 0x543a0cfc0c70bfa0f14847845f03b10656a19859882e7142418f8dae81ef05cc07b413595c60dcc54580a91542067c11493bf15d6068c0b681950269068e57d80a91542027454588ff081e28620cfc0110139065604e94770eda2b8c69b96c715920b5408a8ab1059e4f6a054c09d002202a20c9c3031a22112a0c8ce4d15fa14a4723418d879e0332049c0430136024c2d985c0822f045c06b417382e6491c13e906c82e70a2c0d1416180120576008829c81ef03dc90b411780120a7207bd1e1050a4092079ccd3000903660d38ab081af058468d40b78a6e14bc3ff8cff162502c6032815d0f1a380a056c2d3022102760568afc80c702b457e8009152d00f6a42814b2f99009636886c5104900460128011007a02dc72a942f07a900f63a180f70b6a334c00889c500c6009450486fb0dde2864207907700ca185cbca881b272a00f431085d10bd60f1c06b819101e6027488a8d5101620c9c3858709129e052cbb282af05ed02c605882ad129e036423f8150813b0274960923b127e0c441829265250a02c44a740f3828a04f4776960304c1035e0c580cd001223048b188e708da0774b7c832104e1004603180f7004a286420780cd20ee019430d877b091a21a435c93cf0e5217ac0089795103600f40c583bd01ae0024460916722921e5447d88bd0d561f44142913f12ea3fea06bc0f301ae309461883ef17ea0d745ea40f396362c9c58b8b1516422c7c07d83310b89035ea5a8173032a459c8a48bad050a5cda008d3cf0bd621a4394806301ee0094066801107822be405b8e5525f604d4a5a8f57032e2a1a05bc063004a2864008844107a2035a031c0f70022334c83b87430b6a0194bce80b7022e0e8c08a80f3031a21a435c86291a96018a0c6caf9138a0d8488a818d08be002454740f7804a008c07b8192822f0194012979d20ee02dc08a8011074603cc8748105286a033457c817715162a4425e8a8681e70b54004892e81af033403281350936088c0c58ae115f102de01284d0813b00244d789251aa203ec0dc408da2c6459426c908c804b16d40328025047a08ec04681c10c410236012808d022e0f3c01e408d8022206c4808009122900960088cd320ee1d0c1e983cf004a00f41e08135011a1ca405b87310e6a2be426985d5279e0d847ab8a8f15222a1c54089ad032e0b7a046c463004b1d0cb6386ff0df6131c1128024807b1d0c40d966528f900962509764802300940048743002216d46698193138a046c83b8065007a5e74a1a80d7022a44544928d51066a15546098c11222d00f6008819319a6009404680090e8616d44e2907700ca308c6128c1f1ece3082012c011004a50bc01e8e5507a900f6669801103260094bce942f0e8616d44e2811b20ee1dec1e7817b013608fc08d80650c36417c3ca846d11f64cec01e8fd3013a2e2c6168dfd0ad638dc0ed846a813b031c61781a518622194615403d86e65f3401e902305d60e6c21540258236045c008811b19a641dc3a185b500ca185c06680251412045437f86fb013a1c1c38495f32eca51f49ca96f1044e175c11183d1038e07347f69663117e0ff46b4819f04bd027608d907705aa28243778115019a1d0c00885b519a6064c4e2877b01e6027441c81b7009a35620dbc0650c361e5447d9341032243a488d9083222a05dc3fe4191985e30b461881f518550276079811b20ee0b5450486fb022a033450c8cd300ca02743258e69015e0fb497187b8813b282437f811b20ee0454066802300221d0c2da80650c2e4e5427782232eca0f4414795f9038e0272079ca090dfe004408d8cd320ee1d0c032861701e60bdc6b493950916088ca3e85d11fd903ce01280230022064c08d874300ca4e5411180f3056a13bcbb283d128fa0e3c655966281e7578469197648023046c66990770e8616d40328869279e18a42e885d52826538c57686ff0df60644111979d04164e1415f80f307aa131c008823b13ce1c2419340f3a79e175408d8629282641dc4348d3d29c61bfc37d819104464e14bce8009011a2c7c6068973184a335c26380f28323046c3148aed0d72019497d83d3038e073406684b113ae19ec113809d0012035c3dc409d82360b543dc408d87ae334c83b85b500ca06449e786290ba21754a09808d25f65192046d4e30df61bfc08d941315da1d0c4348223270a0274046870907aa00461cd84c7003e004411d8336811b046c18a8d5b0119064666990770e8616d40328193036e06449ca41b7a72a0ca43a185b519a6064c4e28009023641dc032947d0baa504ca71840f15da1bbc37f86fb0e165d9422788491096411443c86ad03e206dc0798fab03864b0488a893f01ae03d4a178b268387064c66990771aa25014492942f164e369c59141b78236131c1e9817b013611644bf419399a61d0c3008a592f5a20c401180b68323002408d823f138a064419a841325064a14576910d01ea06e462041919aa22fc45f98bef17ea070c942413594ee0024536402780ba009a056c0ad026a00243c88a94826b1dec75d80ad89361e3c6698af50bf616d457c939515160b2435c81350faa222c0c884b12efa11742ca85990ebe29dc39483d30aae05dc056419180e20734a608a76826b1e3c6698af5059209b457b84bb0d7251f42eb85d50ba22a2c57c853f0bf61d8c2da877b0c1e) (ReplayFast.packedGroup 6 0x5c3ac83d10b7a01f40d383570f4e045416a907f21de43e41cb90ec8117013c1e8808700ca110445782bf048e00ee045803b039a020a01dc0170eb20f442de807d01ee00ec1d0408b8392022a027c5bd00fa0f4430c83a1033a034c17f8001006e005c3ac8023010e019416c83d72f3a018c1238a9f170e062403780d50372394c3b1843303fe392c06e83e1016e46d402781c90186043402284fd0222031c84590a706ea42d2027c1d52776013c3ff80791f9e40dc81e8921205902de0438065038e073405b93bb0176407206ed391039a03da069c0170eb20bfc00080d185c21c6205fc07d0cfa09646ba800126da005a05bd03106ea453c1458ff281170f444578441002e1d642de807d00ca00ec1d082ce807701947d68f2f0e923a6201bc2ff002e006e3ac800101c9005e06f801b016e005c01b81c703920bfc0008087230609f411e900e8037037c05b808b0076005c01b82d905fe0f442de807d0046021c032941709ea1ad435c8a9f031212143ff94f5003604d4114807903ea0a740e48e7f12b5006e03e802308b6092c00980650ffe00044a78a25017e037408885ff01de0b340c2814f0bae112400d40b7811600ec00b803705fe0f4404380b7067e07340e080df01a63b5c06840df802e16f403e802300ca13d412340d3810e0a044a7849681a3179c068837b06ea48da068d15106ee451a05bc08700ca1daa045c03b002e00dc17f800105b20f442de807d0046021c032979d011607c41df94170d6a091c54f818900c6121403780d529ea394c22d877504962e1c0ff8e4a81170b6401d816701165e640f188dd05b25e7417f800100fa019454f8189030a1ae44a783b100de1ffc08882f31c95022e16c979d00c618642de807d07a20e8416c979d00760bfc0008065048e1ae40e480de807716f45db80b70076072425a403b87a200dc00b807d01a21d143a1803b010e01943b582ff0002021c00b803703e202dc1e8807d01a21d0c0328189153e091c3a2803b00c6008c061806f01aa022c7298e4b0eea07fc5c340b787a201f4068874300ca091c01b80170e8a00ec03180870ffe01e405b8757038102de1e8807d01a21d0c01b80170e8a00ec0318065048e1ffc03c8087038e072412f403b85fe0194123894f04e6021c03e81bf03b9005e17f800105b20f442de807d07be5ebc01d80d12fb61d1400b8279016e034c072c94f0e31034e17f800100ca018c08581c301ca08a205bc3d100fa00ec06885bd2fb608d439d82d907be5ebc0b18037010e019405b8063048e0624069949301620a3c3508e910f1a22e46d240d3845228349dd82ee816f0bfc000834680770b641ef97af07a2058c01b82ff0d7200ec4a780d301f2073405b40f980c6021c032949304c20a3c0c487ff0a6e1a8205bc6b905fe00ec4a780d300fa0f441c082d907be5ebc0318037000216f403280b701cb045c06fc1890ffe06e403c80f8816f0b64bd78063010e01941148261051e062405b86a081a701f41e8838105b20f7cbd7806302c601940e381c92926055c0c487ff01622e1c03c8263201100ee35c82d907be5ebc1f383eb07a2058c01b82ff000216f403e8a2501a6012c01d919709da159c06e84f30e4a018c73b81c91e2a3c2c0978e8081a70bfc16c83e7006e000451286b90b7a505c1ef97af00fa0f44b5b802300ca034c5a28a050fc605fc0c092e70b9e1d0410781bd0392091c3ff80df13a2040c0d140df80ca2e1c7f0807902aa018a069c2ff05b20f9c01b8001144a034c26580dd01be0b641ef97af00c601f417f83e7006e000451288c70d720f44b5b816307ae021c0328247153e1ffc0c2807902ee039495283c904523ba426140e59fe23fd47fb90031ffa090c17e88a281a701f417f82d907ce00dc0008a25118e1ae41ef97af07a20e040438065048e2a7c0c280e502ee45648a5827b228100de17f800105b216f4043807d00ca23144eb82db01a60f7cbd78247153e505c1648063068e13f40d580372e5229142b4818501ca05dc8ac8fff0502452a0d5c3d10b7a01f40d58279002e5f6a164c2d901a60f7cbd7806505fe0b6c4628247000201f44eb82c885a74da438a40d38b7a0bfc00080d3006e01f44eb88c500ca29142b484fd0c0d034e03e80230b7a13d40328189153e505c17f82db00020b640438427030a05dc01b86732e4e1ae424287ff29ea116c12580d302220bcc59740d38982034a01bc2ff05b600da167c0f7048d0b36043817708be102c847428f851e45f2164c07d00ca1c6427e86b92e520444b8a87fe857f5ebc16c801100090ab61dc807b1c79027e04f8712853b45cc8c68377233507d60fa8f00851f44bc1bd91cc84170194370817483bb125c10585e705060772138cf031e323c041cb8eae8417108c144827b041509868ea875122fd097e8079007047b0ddc80d408f886a023a0f1c1e3033a01f4011821b2e6a4d34bcc854107be1092107c1c726f1082e8a7923506f2494a0facf2106ee3c320f8c1f103ea4ad41ba917083eb0dec1bb915e83e348848a28379240d077690f914306f248120edcb2100de2e420dcc0d712a601bc0dc41d983b2076c1a241d9888a2ee20e1c23529e504d609a80868383167c815905b06f63fe209ac3a30a4e04d20dccc0f04c62fb20dbc8431561069e03280090a4e5e744f041a3adba))) (q (ReplayFast.packedGroup 6 0x419404192c500624b2c2488033251618242588055027e436426c8e37001230da02ac00100b200c4019928b0cae4b4c13a86410106018430484b1259e419496292cb0922046c88d8d390a12000c6d490d90632289c93540338062016430483290cae1c4a018c00100b2019c88d8055001601848328083258a00c4037811b25961244019928b02a2055400287190e2a02fcbca861b043e577c31e916901020a1c90884532e0a348c7da92bb25aa0e14226854f07ea4e2471040818102112c3d887af111220a429d80fb0685023e000828d050e4b3c2e49210806700044a7806120ca020c96292cb09220164033911b00aa1144037811b000a02fcbca861b2bbe18f48b490d909b202842b5853d11de221c442862f02d200ca041c00100c2419402c806f0236020c04792cf0122253c073813f2422446c965802f0516197c02b849501021ec444e86a90d0618f413a40918e32023e0378083009619c40474083800201640378083259e19c4304800b011f02fc330408380021a8c02c8083223649e4389894f0af6182c17b40838002018483292cb092a43640158059023603b402b8151129e15ec90882f70516197c1f8808113fe4b4a030c00100b201bc08d8061011e05340a4894f0286226c304827518ae4df486c911b25a64b3c96586370a1217e417b8579054e4f1400192c508ea19840488082811f023c02c80610c121c4a047c89b00b30004920805920ca13fc000806f24820164832808f258a57a404f92cf25160a0c344811b0c9615ec14c80b0813f0004037924100b2419404792c50002053400280bf14e1023e000924100b2419405d808f00024b3c02c906500de4a2c14180c1223604ec0a090d9056a027c96582b709b2002468a40c180020a0c32e8689052e202444e86a9091e4b2a05dc00124820164832806f023602ec90880c125162094325827b0276446c35b830526d60922060c00125960164832806f029a05240a1870b21b2001488d92d309b202240b940bb8002490402c906500de02ec27f90d881770004b9492cb09b202fc2b5800112ea0e6451192d480b3000408d8059050209f4142928b24224b3c4a7896b055e15ec00290d925964b54962861b09b2199c4774059800202ec02c848d01824b1406186a7259d030e03780bf10fd03060008491259502ee0008031005e00b4962921122d219fcada40598002016408d80810f62227405d92cf04a61f4410192c52422196c4eb839b25a902fe000849b000902ee00086b9000a058468940b78002471a058d11b0282471a041d0530105023e0a691c681170004140828d010f490440792ce8107000415d407d99a605e2037c00101e5019600085490a0208ec365845a806f00dcbe880170e3100de00097d10c95005e00b97d10296009e9ca80258002001200bc7150002172441280af0d5e1ad43aa802502020aac1128001008e0012000c00105b250d403e8016803700fc0558026802f005c1ea40018b1600dc000807d002e019411682d9278a0f52000c03700ca00040378a9e80030b640328017006e076c00d80d705fe253c00093c71c7a18640418e030e8e06a49ff82d30ac1020e7298265170d006e01b858b018201bc03280d70036021c00b88c103b601f40c58da3010600049e382ac81070cac043807d048244f42d286050e3100de0328a9f0012019400b808705fe000404180bb006e02741a387ff0b52500a041c01700120194671404799a616d4023803d008e5f440458083019a334c00880651036126cbca80ad1182023c89f908d04ce090421e40ad80121e3c6288b2d2c8a0972047c0cd00ca230489f82411e0e112c45d8b628117022c24d809481175f44023c083019a334c03280470a9a022c32586c32d721cac15e408b8116011c2a6808319a6019442f882508f21b0cb5c80ac808f020c669802300ca023c361822b008e19dc22d86cb10be11e469e82c4808f334c04786c301060194023885f015a126cb5c40ad815a334c7c1864700ca08041b68269076a56b4a3e40ad99a618fa023ccd3011e1b0c04180cd0b6a004403286cb0ae219d4af98f830e8e15ac02382bd015a08d405880cb18621e3c62840b1a15a0dec84640ad99a615ac06680652ea2025457c80c911610256bca818a808f019402380af19a603a2047c08300ca192c412808b815e164a041c5b500ca10fc2f8864d0c0a19942d281f92fca1d7c3a383d52f2a5f4438880950582169c17a8af8809f0a8c15a403b8b4e1c5200dc07d002e0f5400d82ff129d006e16c80170036021c0329435278a018c01bc189048e2a7c05d8ce303ae093200dc0650459005e1e88017006e0bfc00d4037802e1d6403e803707020bfc00080d100ca00ec11482ff002e01f401b95f9001e5374138801700fa00dc01d806504521d4cafc819b2d6e16f41c881d5021631c417f80012e420f7cbd78157026a003ca6e846923a213f40c480ac8077005c01b85bd00fa008c01d83d12e4257e4b5b83df04ae007400782ff00021d4c3ac85432e621464387403b806e005c10d81b4806f005c05f83d1010e013c01b86d70106110445782bf0075020e01b804f07a2019405b820b018a05d40c4808f1ca500de027803707a2021c032808b045202dc54f8b870312112405880bb0862241c04140bb83123a4205bc065009e00dc17f822901a6) (q (ReplayFast.packedGroup 6 0x79a073c0010d79039600085de81c300040ad40df8002193a06ec0010c49035e00085b681ab000415a40d380022f82068c0012e19033e00085ee8197000432540c9800259c2062c0010b01030e0008e6881830004ad640bb8002217a05bc00127e902ce00091de8163000491f40a98002434a052c00120bd028e000926481430004942409f800248ea04ec001258d024e000920a8123000417b408f8002408a045c0011049021e0009160810700047fd408180024592039c00107f5019e000928880c7000483440618002489a02dc001250d016600090d480af00047e9405580024182020c001218500e6000904a806b00041fe40318002499a016c001208500ae00091c280530e240f9401b8022018a003c001040a4a2413d920e800b00041084003804a000c0188007013a41dc0024007804a000c01880090f1e004454b40058002000c01880a9022a0b5488d400380020094001928b259604b486c8127223604bc8328cd32b71000e000800325a600ac832870b259e0004016911b00ba001c92086890036010401490d90062471c4f480b3257600e490882f7006a197c9b289ed1006227400080310d52001424683ab013500e600082c724d60c3c221401b8002000c969802921b2001c920803100364844385806f2596001405f812b29be41948e381cd012500b6000802900b64362015c0010052436409592ca8053000400192d30e16000401490650062081c90880b700064b4c51b926b000e4904967802b00de5f32015c001050a17b43fc9375114e08c43dd911a805302dc0008005007e00c44cd81cd0966005482393ce8037000400192d304fe1c2c96740078002000c969889b20ca1a6c96581250f42446a001c1df0082000496580030062006c86c8029000e04ac0159064800f001c01880808053000400d90d92596001c00186ef0062446c0508509024200a48328057137649ac163928b061a293c3e08a28805308dc021806080370004965800700060b74168928b24d6006c88d81271195006e000800305ba0b44377802920ca006c38940298002000c16e928b05a249ac18092cb025e00a2015c05d0071001e0008003005600b402c90d9000e446c02a805b82424b2a02ac001006200acbe880072236000c163805524d500b6000802b0006010401682c724d500b600080030056001c88d802d20ca436408e803100ab0c64082402d8062081a015c001000e446c0018031251600ac02a906500ae048c146808f05224b3c168864f0ce656d4935838522d208cc0528ce9255600b403340558002000c01580492516001c88d82370dde00c49658139135100e612a91c680570004003911b2516436408f830d0051001e000803920ca001c045928a800f0004001803920ca016c86c8031000e00ac40792412fa20b1c93586c101460c4c14d8815108e01549bb92ba80ab0004315402b800200e4832800300b643640158031259e0a1492085030f420d3c02a926b0c6e4aec95583f5271208cc36080a32b6a0c5c563829f13c645a4039806782b2204202dc0010062016c103928a80b700041468281259e49046918067079e3ae200dc001000600c40219557046e006c0cd805d012e16ec3778fa11f4619cc69184a309521a440be859b2b760e340e2934f2d9a1c8c22d405981c20b7201cc0030062010c0489556800f00043468685010d000e000800324221bbc01892cb000e419402e805b01062c3c02c97d122d24b3c01c865f0d0a4d94401889d0d5212342478097008a4b12041c0010006001c83280830c9502460008a6081070004530834880b70004908805b25160a2413d808680b7000490880311f423e8c5878059259e09fc92082390f423a1c9be869f077a0edc0e884e503a60bdc04d8cbf0526580a02cc00100620174255805b05ee00fc4cd805880b7000402e8031016a044caec80052a7a00be97d809a800f0004908805b000e000496592cf0cbe280a003c00100b600bc94580032422203c920827d000e020c9354007800209f400387f92c2219a43ac92d48107000496580310596436409580818d7e2ac202dc001005e0104945402f8dde0ca43898001000600bc4079240805f0004194864b24220a1c965812f005e057c2468491258a19c402580bf08ed00a601881048007077c00092cb0002010488d8003059649ac6748815108e0c64360802920ca142429192cf0dea46dc3469240808300c4be840298002000c88d803100525f34000911b0dde00c496595bd024a142457b8009152100a600082cb24d60c6401886332595000e000921105ee000411d911b21b21bbc96581210a1200a48328041259e000c02d92c480c304e455b405b800201140188fa11f465fa409c8ab704fe490451584a729050106000802920ca00c488d90d9259604841488509047600d4050822f0dde46dc920805b063e03fc3df87bd26821e743da8061258a13f426c8b0708ca033c09c816b008245a2030c0bf2be900a6000911b2596142486c81210dde018496780810052123406140818002446c86c92cb024200c496284fd13e613649858b06805300049658fa11f4600a413e92410d2a3b5c30483410786002c05f849f232d00a6000911b0a121bbc018802880c3197c342828b092a273202cc001290a001202ac3850ec100ce337822680630004037805900c2) (ReplayFast.packedGroup 6 0x3c0098cd3090216ccb1392d90f2e012c0654029a8fa4e542e994fb000200a4034801b00260874387817b022d00a600980290ba6147c0fe80290ba6115a014c0130002003c01485e5129e1c52014c51b0a3e160c3118145027a032a000c49b001e004c0488cd3000253c402584810805008e00d80f1017100060119627000202e2011d6270172003c009808b0206008c4a780f10035008e00780130122022c01b80ff027e052c24a849101121c2c02f400f802600a405c8035001e006c06c80790206334ca3e8601005202e401a94df00031d64000400faf2a51f42e9959b225600d401195f70baa174411b80130c2600f406a87190e2a054450b867302021bf428c85b509ee08542cd9727001e06b43ac873c807b51f42e98035005202e4669860129be00fc0a2803d0a3d00fe01a80290172334ca3e860129be04ec01ec70b000100d6a3e85d3007a14742448034807b017401ac04300520264bca80968053008c669947d0c02537c2e98013090216cca4e962729f612b402e80430e165ca4a4280d5048a13340f281828047008c0f4802328fa334c7da85d30a3a160c014803d129d00a6a3e85d30a3e5e5437e912b2bee18042eb85d5046e004c83b87190ce6116c01a8447005200fc06687fb015a2304043403f846e19cc10a845a8047334c7da80492f9a038c16e80ab28fa174c28e85950b06147c37e95f70baa08dc00987190ce6116c10a80dc803b00e404782b10059004e00e803f0e0e04ec0b8820d20ee1124223947d0ba617542eb80c50046004c15c40238d5e011c3ac873d09f1007601f87072a7a02e4669849b2c661c3483b947d0ba657dc28d84890282007406780c90046036413a80e5003644ac06f8029010d008e0648023003a51f40a0803f0e0e174c28d84892bee175c669953d093658cc0b8866d01a203042b8880d011a02d402980ec819300fca3e85d32bee1c1ca9e80c90282146c2ca813b0c3e17542e88cd3093658cc0b8870d20ee184c1e787591e12050c00d912b027a0b94077801301de02ec07c838501f9050e06c80e501710326a3e85d30192004c06040e5823a001419c82eb01c9033e1e9947d2f2a050400e85150ba600fc38381710e1a011c067970a803b51f42e9803f0e0e05c424d870d003a011c04a87fb019e4becb85401d807e1c34669870702e204ec12780ef0ba6004c1cc80ba802700fc383851b0b2a57dc0b8866d0d96131c3659603003a0d7c0094141807e1c1c0b88cd32b7204ec0a085d30a361224a9e870d012e026c02192fb00d202ea01fccd3007e4f4c05c849b2c66000209dd4852642160c4fa4127847208dc02840e98b0e0824a4240738a66049a01ac03500e60d9422440519ebe036201fc051027600fc669856f0332051ca4280e90b063c8a028ccd300a2050c2b7849b2a66055c04d415984de1c5a0a1c14319a609bc0288158828701440a18159afa21c5a0a1c6750cf2056200ec6cb05520684006801d0c39014602886790cea15bc0ac817102861c5a0acc70901762edc31a405180a2271c38b86c50e2e1c0411b845b28fa175410a868a811b334c2b8830a80a3126c6699533017244acbca827700e24e540a0814d02e234e407780bb0d8a01442b885390b6a1d7c26380cd0316037c0ac808d0b525cdca018c30811b02345c5415999662ce4b5d83ee82ab10dc0d9413b82aa043e09d8147290a043c990415582aa055e0e68f1a82ab126c66995332f4900be24d8cd30e321c3c0aa86812a6600bc048814903c100be0ab802f00d1055e4a7979508fe1b320aac49b19a65204022862913fa4c3a0a7c6370c721c1424d8cd30d6a1a040258473090216cc98795b925b104e60008135896202e2092c61b0049048e43c8134824303d420d884481e301e406c40b981e202e409080f1001230fa05cc011017104863c780f181e20d8401281212f2a2e22090c02501e20d84090881b196104866cd8c2b03ee02fc71d811f02460484b6c41239b3630ac1b58e1a823f05bc2ff843111c103c601280f11962047c97d8b88823f02fc71d8c2b023e37440bb811b035e062c0bd809b0105047e08980bf1c7638fc6cd83d31712168c1e78dfb16220362078cd9b01e230ac0fb811f280a5a3414a8e1b024337eca1a818e823f30ac0eb80250fde4e6c80f8cd31c6d02e63c980b91c790366012811f001204840918cd3036e34545588125093634640b780d904da345c294813510f254a467640d980122ac468980d9033d04d60b787e103d9049e0b7819e81b3334c06c4125823e00240918cd3024a344c0db8b47024e31740eb800919a6345424d8d192a260f4c67b4127823e002497d8b46824b047c0048cd31a2a2d1c0918ab1272a09b410e8d170e5a3172091ccd3023e002468a9395023e002424d8d1902421d8c3bd860f043e0884a3e8c5d168e075c2d180212912103c779819319ee0d6405b4121823e00240088d1c823f05745e6411d80b600e424880a08167029426f805680c3001c03082890165045e3ac810281bf044c066881b093602b446040dd81ba037c3af411380220092027c577009d02e60048c3c8003000405c404f8002013a088c0010b8d04360008ade82170004135408d80020232082c0010401040e000842a81ff000462c40f980021b1a07bc00107b903ce0008b7081df00040f740ed8002)))) (q (q (ReplayFast.packedGroup 6 0x2e3445d8437009900bebca804a805300a40108001005d012e000801b00420024025804d80223932025c029004200bc0eb80092f261fbc669939b203e3902014c017079e00940008025103600240108029171a009400d80091baa05b46698e410936031c19d8e4880530f4400b4021804a00a400b80110b6a0084282849b009602e429283cf09365e5406f80950101012e00587470d720f3c9e1875f0aca012a014c021002e002400d8529079e126c1e880cd03162304040402199a6008400d800b0a0a005c24d80290e321c5c00885b5079e1aec2bb804b84261c12014c02100361ae4669849b0ad65e54014800901720044723881b01b20c7403d81548043002466980111c8e008405c83d911061f3409b80d8804318a40108cd3002e08740148cd301b2126c1e780750ad65cdc06640218012334c0088e470236005c18e81d70a2202e431483d10445005e01280110042013428280252f2a006c6698009002e087410b8d550bfe016c6fe8e0500ae012a02dc021004a0134bca801b19a6002402d8e470ec607fc06c405b804a334c0108017043a17fc02685052f2a085c6aa801b00b6015e02b887a80b7211402cc6290171015e29480c7097621ccb1684e708ba1b6427140538ec6012c9de8400802f00840268505004a5e5400d8cd3022a005c010804d0a0a0094bca81150892006c669800900a610c402b8e470de21d8c053405781ea35ea029c021009a0094bca801b03ae03d466980091bfa38142fe84bb0de21d8c3069790802f112407a8017063a58846bd404d804a004400480011bfe334c72080210026013497d802e809b00842ce8047af2a006a010c009004a044c000804d008e39346ff81970866014c05c802109363922010c0250ec6183c004800119a6390403980210036206c0174053801200940008cd31c8217f424d8e4902de1ae42a94047809a00940898cd30012011c6fe8e470e7e10cc3b186f100a61dfa023c04d004a044c0008cd3001212ec02b8e0500b202e424d8e51023e0974b88801b0322031c07a804701b10166004852500b2006c005849b1ca205bc36e4059818e048202bc02500121d8c378805700b202e40dd849b1c01016602b804d004a002424d8e0106e2005cb88801b018e048c02540578ec60134200805391e620ec46980d8809b0094089800119a600245bc8b9300522e343b184b7017200240008b8d0de2334c0148763014e100459c88f52e224ebc00d804b8a5254a2023c1330f8a1f1c43c87d90a1a15b446c404182a2006a01dc001004900e606381952c5900c6110801a805b1f643fa94c50361005e5da80091939002e012894f272a0534002c00b027200140168016803b2fcc0048d9e800b00b40018005003a002c27e8139004a036401897d0805b002c016800480635e5402a807b0db600a2016c70d02710076002802d0e1a0072016c05700060b0c047800b016602940128611003a19cc12d84fd009a15ac041854f055e018a00ec13900170014be8802509360014005806f003a03642bd8091005a044435c887e805b15e41ad8660803b012c0a5862920a611ca005c00500de1c3402380bf2c665a0c00580250b664e0c13a4005805a00e400280bf08f1001601681390b92009401c813919a619b400280b90262047400e80d3006212441588092800b009401c81390cda184c5d496910b66019425780d90b2e1bac00240398e2a00b401c858d011500e6016857b0b9204e2018c0a3092200c2016c02d01aa00e401d8150805b01bc029804101760094554802d00ab1ae405c402d8216047402a849100ae0acc016405581520acc0514053808202ec33c81590272010405d84f1004a014c0c34041808200e40a885a70e2d014e9e78024808319b4365806f0ae100e600d803900a6016c095804080a704bc0948058807300e402a812d00ad012603e830a808f036409c8111007f00946698aa8807b054c6ce4007800e0184058403780b6019c24780a08037006c01240358b6602e2019d3cf017100be65a8009177d00a659280091715004e62680091c99003e30985628003004c00780010052006c017894f021e032a017c0290036004c0078001005e334c35b85e5019618c40a68106805f022c0a48090805300a405c811b0002003c0098cd30066024403492fb005d00ce2d984812b760f6a017c0290172046c000800f0026334cba7958f019600bc385953c805f004c0078cd30002126c01480b90b66120425695330cf600ba014c48d02360004007801319a6008c0f0809125f601a2011c48d0236026a006c3d7018500062da803500521c0437e849b000208ec007801319a600cc51b870b006e00344a78022801b02e407b80d701e6003424a848f08e6029201bc03300020594023894e806700040148013001e032c37e80c3015e00cc28c85970e0208ec66986210baa175c01b816500d24b8ca5296df098e041201bc013000200a400780cb0b1a1bf406184890b2e08ec83b912b09925e5401b88a5021100de3fd836307a900ce0078013006e032c0198621290a174ca7240338026003c01b80cb19a6000483b80290e0201fc31a82a125c601a40b286fd0c261884a4287190ba2174c28e80e9041a166c05b83230066053c08040378052000431a8701006a1bf411d8013129e0594011c023098e040a01ac0290936) (q (ReplayFast.packedGroup 5 0x189c52f805d0b2e16542c786ea806f00fc09c800b0e2e010c033823700161c64027856f012600dc321808b00761c12045c2370ed21264045409380161c642b7868a8123002c0938139007e02542bb84f901260244052409581321c4a020c0950081024e09c803f00a202ec34f8626806f024c005806701aa02ec27c803f01b202ac057805f006e0cc405440ab815602be37f8716815700fc02180ab0a72355a055c05f0072008c06c81cf008a09941e780788127002c04980a70da2116c34d800b01560c2c5af40ab8016001e00380d881531e3c02c40a780161c5a052c80d0081028e1eb95cc81370f5c0ec409987ae043204bc3d70b8502561eb80e681270f5c128409187ae580a014c0d10051023e1eb85e080bf015c02f408d80f614a4043408bae0a1e1a004c009034902260048266810f002461740818012312203fc009163501f60048c3280f3002460740758012314202cc00917f1011e0048c30808b00245904039801230d2019c00917e900ae0048bb0804700245f64017977200260128cd3004a126c015803300460334012801700122d842d18039272a006c42c8c7e8073002400b8023004a3674000807d019a23040c58529010100ae01280470002005c00492fb005631fa011c02519a6008a015c01700123674396807c804700e40228023004a00241e98079171600040158b8c8073011401c8023035e01e4012800100fa00ae294802a8073011401181af00f2009402c8045004600940048cd300722ebc6594039804a00240008038808b009424d8025004e00c401180170012004463f8b611b423694b6c83cf1d69008605e845b28fa1754010403999a63902019c01700123682011c023004a006c9ca402380fe0f3c01180d900661cdc01c4033804a0004004807d19a6005c5b08d9d007201d43008219006500e60128001001201f4669801716c236746d0803908be117402a81348047009400885b519a60004011803300aa18040438bb7282e0184022827706aa1982043c025004600cc300801700121ca45b08d8b288e3682041c6790bf101f600b801c80b7016c031407b9b3a005c616405f80be01ea014c02500fa0044014407fa5f6009203ec07d0f1e307203ec01717d600246c9407b80b6018203cc11b044501ce08d81148037087c00d406981b6006a033c1470035002e005801a8043190c01040398bfa00e2032c48d08e1018e25a80b880c312b405c405f8d6602e202ec5ad0171016e24180b880af16e405c404d9c8e0024623404b872a2e4a017ce050012306a014ce25001230a2010c6490429005e0128021079e005a010c021001200a401780011baa) (ReplayFast.packedGroup 4 0x3341e7806f00060014012803100361e3c00680010022004c02c80fb28fa175c24d804b009a002c1bf84490396015438c8717000e00a4382400d80220972003c06f00ae017c13b805a800b001400d807c800b005c012806f0002004403d8023011200e404387630de212ec07d96eb0fe61fdc9d788f92d9e144a001c00b0006001403380070196023c05d40078016000c00280670bba001c04180d4800f023c04b87128007001c00580250062006c000849b0006005400e800d0032007c11d811901c100360378007004a00c400d849b0016000c00a8001003a1d94006800f006600ac02a80650042117c04083a507dd008604e809f060e0282001c0250936000400d8031000e002c00185770e0e012400e82370002038477686af00425c9a019c06f00f613a40fd400380de001c012849b0002006c018801d000601ec00881fa80071d9400080030057011400b809b010e011c6e094ce80070004351878f0006015400887770026021403a401d80de08fc3b2803d00460074019807f005612ec29f84150821003631c856f0ce60032007c025000e1a5413a806b00da09cc3a385b5001d00563838098800f002c01b803b00ce02ec06580a3002a029c32b800b006e001a01dc037012219242a4863b00160104034806f00160034028813908f2))) (q (ReplayFast.packedGroup 3 0x21c03d84bb00060234171807710fa002c02385ab0c0200b2005c87908be1684152400580de0094008878f000a012c02680030002004c29492fb07a201cc0f580eb0892447a002c06f0f1e0094008804d000600040098529097616d400280550936016403a80f50b46001c44188790f9a0a94b2b845d00e204d2003c06f000614a425d96290a1e11ec377806300c209dc387400580de000c3c780250022013400080130a5216d403b800700ea180402c802d01ea0012003c06f00060094000878f0022004c23e804d0d0e156c066886d079e1ea42be802e800b1f1cb2b4003804e049400280250062006c008849b015a) (q (ReplayFast.packedGroup 1 0x1141e8802300a601e2003c06f000a00e403d80250002021c001800b006a126c0238055000e008c43d80530d5a01e47d5818c801701bc0128001000a) (ReplayFast.packedGroup 0 0x940088005004a0004001800900de001401c807b004a00040438003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38746 : (runProg 6 (evenMask 217) (s38746,get4 s38746 0) p38746).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1957 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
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
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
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
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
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
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [40] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6365 := (m.poolC false [18, 29] [40] 0 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h16 h30 h62 h64 h78 h84 h87 h92 h96 h104 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38746 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3495,(R Z6758 u104 104),(R u1 Z3 1)⟩,⟨(R Z749 u16 16),Z4468,Z7432,(R Z749 u16 16)⟩,⟨Z1550,(R Z5118 u78 78),Z1550,Z1550⟩,⟨(R u109 Z2356 109),(R Z5666 u96 96),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z164,Z3686,Z6889,Z164⟩,⟨Z995,(R (R Z4752 u78 78) u84 84),Z7641,Z995⟩,⟨(R u107 Z1815 107),(R Z5226 u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2574,(R Z5968 u16 16),Z2574,Z2574⟩⟩,⟨⟨Z328,(R Z3978 u78 78),Z7084,Z328⟩,⟨Z1152,Z4870,Z1152,Z1152⟩,⟨Z1994,(R Z5347 u84 84),Z1994,Z1994⟩,⟨(R u120 Z2819 120),(R Z6236 u16 16),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z500,(R Z4156 u78 78),(R Z7302 u16 16),Z500⟩,⟨(R (R Z1333 u28 28) u30 30),(R Z5002 u96 96),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u107 Z2227 107),(R (R Z5511 u87 87) u96 96),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3252,(R Z6472 u104 104),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3543,Z6782,(R u65 Z30 65)⟩,⟨Z821,Z4524,Z7484,Z821⟩,⟨Z1581,(R Z5140 u78 78),Z1581,Z1581⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z5711 u96 96),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩⟩,⟨⟨(R u1 Z195 1),Z3737,(R (R Z6926 u16 16) u104 104),(R u1 Z195 1)⟩,⟨Z1076,(R Z4774 u96 96),(R Z7676 u104 104),Z1076⟩,⟨Z1867,Z5257,Z1867,Z1867⟩,⟨Z2626,Z6012,Z2626,Z2626⟩⟩,⟨⟨Z357,Z4026,Z7147,Z357⟩,⟨Z1168,(R (R Z4911 u78 78) u96 96),Z1168,Z1168⟩,⟨(R Z2047 u104 104),(R Z5383 u84 84),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R u113 Z2928 113),(R Z6288 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z548 107),Z4212,(R (R Z7323 u16 16) u30 30),(R u107 Z548 107)⟩,⟨Z1351,Z5036,Z1351,Z1351⟩,⟨(R u43 Z2244 43),(R (R Z5545 u87 87) u96 96),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3326,(R Z6586 u30 30),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3591,Z6806,(R u65 Z63 65)⟩,⟨Z894,(R Z4586 u96 96),(R Z7535 u30 30),Z894⟩,⟨(R (R Z1619 u87 87) u96 96),(R Z5165 u78 78),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R u113 Z2511 113),(R Z5761 u96 96),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z249,Z3800,Z6967,Z249⟩,⟨Z1111,Z4801,(R (R Z7776 u30 30) u104 104),Z1111⟩,⟨(R u109 Z1924 109),Z5286,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2694 49),Z6070,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z384,Z4076,Z7195,Z384⟩,⟨(R Z1223 u56 56),Z4932,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5425 u87 87),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z6366 u30 30),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u92 Z597 92),(R Z4278 u84 84),(R (R Z7363 u16 16) u30 30),(R u92 Z597 92)⟩,⟨(R u92 Z1394 92),(R Z5067 u78 78),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u45 Z2300 45),Z5587,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3388,Z6682,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3641,(R (R Z6850 u30 30) u104 104),(R u65 Z117 65)⟩,⟨Z936,Z4674,Z7583,Z936⟩,⟨Z1754,(R Z5200 u84 84),Z1754,Z1754⟩,⟨(R u49 Z2527 49),Z5810,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3868,(R Z7016 u104 104),(R Z294 u78 78)⟩,⟨Z1135,Z4837,Z7846,Z1135⟩,⟨Z1964,(R Z5321 u84 84),Z1964,Z1964⟩,⟨(R u120 Z2764 120),Z6140,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4122 u78 78),(R Z7257 u30 30),(R u65 Z446 65)⟩,⟨Z1290,(R (R Z4969 u87 87) u96 96),Z1290,Z1290⟩,⟨Z2201,(R Z5464 u96 96),Z2201,Z2201⟩,⟨Z3105,(R Z6426 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u109 Z659 109),(R Z4378 u87 87),Z7403,(R u109 Z659 109)⟩,⟨Z1494,(R (R Z5092 u78 78) u96 96),Z1494,Z1494⟩,⟨(R u109 Z2324 109),Z5624,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3451,Z6735,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3506,(R Z6765 u16 16),(R u1 Z18 1)⟩,⟨Z755,Z4480,(R Z7453 u30 30),Z755⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),(R Z5122 u78 78),(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,⟨Z2382,Z5679,Z2382,Z2382⟩⟩,⟨⟨Z172,Z3696,(R Z6901 u16 16),Z172⟩,⟨Z1002,(R Z4757 u78 78),(R Z7655 u30 30),Z1002⟩,⟨(R u107 Z1828 107),Z5235,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2579 49),Z5978,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z335,(R Z3986 u84 84),(R Z7098 u30 30),Z335⟩,⟨Z1156,Z4877,Z1156,Z1156⟩,⟨Z2006,(R Z5358 u84 84),Z2006,Z2006⟩,⟨(R u120 Z2870 120),(R Z6246 u16 16),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4164 u78 78),(R Z7307 u16 16),(R Z507 u78 78)⟩,⟨(R u92 Z1337 92),(R Z5012 u96 96),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u107 Z2232 107),(R Z5521 u87 87),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3261 u128 128),(R Z6500 u30 30),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3550,Z6788,Z35⟩,⟨(R (R Z827 u78 78) u96 96),Z4536,Z7504,(R (R Z827 u78 78) u96 96)⟩,⟨Z1585,(R Z5147 u78 78),Z1585,Z1585⟩,⟨(R (R Z2486 u104 104) u128 128),Z5726,(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩⟩,⟨⟨(R u1 Z213 1),Z3758,Z6933,(R u1 Z213 1)⟩,⟨(R Z1091 u87 87),Z4783,(R Z7700 u30 30),(R Z1091 u87 87)⟩,⟨Z1879,Z5261,Z1879,Z1879⟩,⟨(R Z2651 u56 56),Z6032,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z365,Z4048,(R Z7176 u16 16),Z365⟩,⟨Z1201,(R Z4915 u78 78),Z1201,Z1201⟩,⟨Z2053,(R Z5392 u84 84),Z2053,Z2053⟩,⟨Z2946,Z6304,Z2946,Z2946⟩⟩,⟨⟨(R u107 Z557 107),Z4224,(R Z7332 u16 16),(R u107 Z557 107)⟩,⟨Z1360,Z5046,Z1360,Z1360⟩,⟨(R u43 Z2251 43),(R Z5552 u87 87),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3339,(R Z6596 u30 30),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3614,Z6815,(R u65 Z67 65)⟩,⟨Z906,Z4600,Z7542,Z906⟩,⟨(R (R Z1623 u87 87) u96 96),(R Z5172 u78 78),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u113 Z2515 113),(R Z5768 u96 96),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z263,Z3817,Z6977,Z263⟩,⟨Z1123,(R (R Z4816 u87 87) u96 96),(R (R Z7782 u30 30) u104 104),Z1123⟩,⟨Z1939,Z5297,Z1939,Z1939⟩,⟨(R u113 Z2713 113),Z6088,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z391,(R Z4083 u96 96),(R Z7206 u30 30),Z391⟩,⟨(R (R (R Z1248 u84 84) u87 87) u96 96),(R Z4946 u84 84),(R (R (R Z1248 u84 84) u87 87) u96 96),(R (R (R Z1248 u84 84) u87 87) u96 96)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5433 u96 96),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3037 107),Z6382,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u92 Z605 92),(R Z4296 u84 84),(R (R Z7367 u16 16) u30 30),(R u92 Z605 92)⟩,⟨Z1404,(R (R (R Z5074 u78 78) u84 84) u87 87),Z1404,Z1404⟩,⟨(R u45 Z2310 45),Z5593,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3395,Z6713,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3654,(R Z6854 u30 30),(R u65 Z127 65)⟩,⟨Z958,Z4706,(R Z7600 u30 30),Z958⟩,⟨Z1769,(R Z5207 u84 84),Z1769,Z1769⟩,⟨(R u49 Z2531 49),Z5827,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3876,(R Z7044 u30 30),(R Z298 u78 78)⟩,⟨Z1139,Z4848,Z1139,Z1139⟩,⟨Z1969,(R (R Z5328 u84 84) u87 87),Z1969,Z1969⟩,⟨(R u120 Z2776 120),(R Z6172 u16 16),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z463,(R Z4132 u78 78),(R Z7261 u30 30),Z463⟩,⟨Z1301,(R Z4978 u87 87),Z1301,Z1301⟩,⟨Z2205,(R Z5468 u96 96),Z2205,Z2205⟩,⟨(R u109 Z3143 109),Z6434,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4384 u87 87) u96 96),Z7409,(R Z665 u78 78)⟩,⟨Z1498,(R (R Z5103 u78 78) u87 87),Z1498,Z1498⟩,⟨(R u109 Z2328 109),Z5632,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3456,Z6740,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3521,(R (R Z6770 u16 16) u30 30),(R u65 Z22 65)⟩,⟨Z772,Z4490,(R Z7457 u30 30),Z772⟩,⟨Z1573,(R Z5129 u78 78),Z1573,Z1573⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5687,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z185,Z3712,(R Z6911 u104 104),Z185⟩,⟨Z1042,(R Z4761 u78 78),Z7660,Z1042⟩,⟨Z1850,Z5239,Z1850,Z1850⟩,⟨(R u113 Z2603 113),Z5988,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z348,Z4004,(R Z7119 u30 30),Z348⟩,⟨Z1160,Z4893,Z1160,Z1160⟩,⟨Z2021,(R Z5372 u84 84),Z2021,Z2021⟩,⟨(R (R u120 Z2888 120) u128 128),(R (R Z6260 u16 16) u30 30),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4170 u78 78),(R Z7312 u16 16),(R Z511 u78 78)⟩,⟨Z1343,(R Z5016 u96 96),Z1343,Z1343⟩,⟨(R u107 Z2236 107),(R Z5531 u87 87),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u64 Z3274 64),Z6520,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3566,Z6795,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4558 u96 96),(R Z7513 u30 30),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1589,(R (R Z5151 u78 78) u96 96),Z1589,Z1589⟩,⟨(R u49 Z2495 49),Z5738,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3762,Z6942,(R u65 Z227 65)⟩,⟨Z1096,(R (R Z4789 u84 84) u96 96),Z7713,Z1096⟩,⟨(R Z1886 u104 104),(R Z5268 u96 96),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u120 Z2660 120),Z6042,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z374 u16 16),Z4056,(R Z7181 u16 16),(R Z374 u16 16)⟩,⟨Z1206,Z4922,Z1206,Z1206⟩,⟨Z2060,(R Z5403 u84 84),Z2060,Z2060⟩,⟨(R u124 Z2976 124),(R Z6328 u104 104),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4234,(R (R Z7337 u16 16) u104 104),(R (R Z586 u16 16) u28 28)⟩,⟨(R Z1383 u28 28),(R (R Z5059 u78 78) u87 87),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2272 107),(R Z5560 u87 87),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3359,Z6620,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3618,Z6824,(R u65 Z71 65)⟩,⟨Z927,Z4624,(R Z7555 u104 104),Z927⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5182 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2519 113),(R Z5778 u96 96),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z270,Z3825,(R Z7001 u30 30),Z270⟩,⟨Z1127,(R Z4821 u87 87),(R Z7788 u30 30),Z1127⟩,⟨Z1949,(R (R Z5313 u84 84) u87 87),Z1949,Z1949⟩,⟨(R u113 Z2720 113),Z6112,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z402 u104 104),Z4090,Z7213,(R Z402 u104 104)⟩,⟨Z1275,Z4953,Z1275,Z1275⟩,⟨Z2176,Z5443,Z2176,Z2176⟩,⟨(R u107 Z3045 107),Z6404,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u92 Z610 92),Z4324,(R (R Z7383 u16 16) u104 104),(R u92 Z610 92)⟩,⟨(R u124 (R u92 Z1449 92) 124),(R (R Z5080 u78 78) u84 84),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u109 Z2314 109),(R Z5608 u96 96),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3417,Z6719,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z141,Z3671,(R Z6863 u104 104),Z141⟩,⟨(R (R Z983 u84 84) u87 87),(R Z4737 u87 87),Z7610,(R (R Z983 u84 84) u87 87)⟩,⟨Z1778,(R Z5212 u96 96),Z1778,Z1778⟩,⟨(R u113 Z2551 113),Z5846,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z308,Z3882,(R Z7056 u16 16),Z308⟩,⟨Z1143,Z4858,Z1143,Z1143⟩,⟨Z1986,(R (R Z5334 u84 84) u87 87),Z1986,Z1986⟩,⟨Z2807,(R Z6200 u30 30),Z2807,Z2807⟩⟩,⟨⟨Z474,(R Z4144 u78 78),Z7288,Z474⟩,⟨Z1306,Z4984,Z1306,Z1306⟩,⟨(R u43 Z2214 43),Z5476,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u109 Z3151 109),Z6442,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4402 u87 87),Z7419,(R (R Z694 u16 16) u30 30)⟩,⟨Z1506,(R (R Z5107 u78 78) u87 87),Z1506,Z1506⟩,⟨(R u62 (R u45 Z2332 45) 62),Z5646,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3463,Z6749,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3536,(R Z6775 u16 16),(R u65 Z26 65)⟩,⟨Z776,Z4512,Z7469,Z776⟩,⟨Z1577,(R Z5133 u78 78),Z1577,Z1577⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5701,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3719,(R Z6920 u16 16),(R Z191 u84 84)⟩,⟨Z1064,(R Z4768 u84 84),(R Z7667 u104 104),Z1064⟩,⟨Z1859,Z5246,Z1859,Z1859⟩,⟨(R u113 Z2613 113),Z6000,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4012 u96 96),(R Z7140 u30 30),(R Z352 u87 87)⟩,⟨Z1164,(R Z4906 u78 78),Z1164,Z1164⟩,⟨Z2041,(R (R Z5376 u84 84) u96 96),Z2041,Z2041⟩,⟨(R (R u120 (R Z2892 u104 104) 120) u128 128),(R Z6276 u16 16),(R (R u120 (R Z2892 u104 104) 120) u128 128),(R (R u120 (R Z2892 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4192 u84 84),(R Z7317 u16 16),(R u43 Z531 43)⟩,⟨(R u92 Z1347 92),Z5028,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u107 Z2240 107),(R Z5541 u87 87),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3318,(R (R Z6578 u30 30) u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3574,(R Z6800 u104 104),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4566 u96 96),(R Z7531 u30 30),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1610,(R Z5158 u78 78),Z1610,Z1610⟩,⟨(R u113 Z2507 113),(R Z5754 u96 96),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3793,Z6954,(R u65 Z237 65)⟩,⟨Z1102,(R Z4793 u84 84),(R Z7771 u30 30),Z1102⟩,⟨Z1890,(R Z5272 u96 96),Z1890,Z1890⟩,⟨(R u124 (R u120 Z2671 120) 124),Z6052,(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4066 u87 87),(R Z7186 u16 16),(R Z379 u16 16)⟩,⟨Z1213,(R Z4927 u96 96),Z1213,Z1213⟩,⟨(R Z2072 u56 56),(R Z5419 u87 87),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R Z2997 u126 126),Z6350,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4256 u84 84),(R (R Z7344 u16 16) u30 30),(R (R Z591 u16 16) u28 28)⟩,⟨(R u92 Z1389 92),(R (R Z5063 u78 78) u96 96),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z5571 u87 87),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3378,Z6640,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3633,Z6834,(R u1 Z91 1)⟩,⟨(R Z931 u84 84),Z4648,Z7573,(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5195 u84 84),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2523 49),Z5795,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z276,Z3848,(R Z7005 u30 30),Z276⟩,⟨Z1131,Z4830,Z7815,Z1131⟩,⟨Z1956,(R (R Z5317 u84 84) u96 96),Z1956,Z1956⟩,⟨Z2734,Z6124,Z2734,Z2734⟩⟩,⟨⟨(R u1 Z414 1),Z4100,Z7231,(R u1 Z414 1)⟩,⟨Z1281,Z4961,Z1281,Z1281⟩,⟨Z2197,Z5453,Z2197,Z2197⟩,⟨(R u124 (R u92 Z3093 92) 124),Z6418,(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨(R u45 Z625 45),Z4350,Z7398,(R u45 Z625 45)⟩,⟨Z1477,(R (R Z5087 u78 78) u84 84),Z1477,Z1477⟩,⟨(R u109 Z2320 109),(R Z5612 u96 96),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3434,Z6731,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z160,Z3680,(R Z6872 u104 104),Z160⟩,⟨(R Z988 u87 87),Z4745,Z7630,(R Z988 u87 87)⟩,⟨Z1782,(R Z5222 u87 87),Z1782,Z1782⟩,⟨(R u113 Z2555 113),Z5960,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z319,Z3886,(R Z7063 u16 16),Z319⟩,⟨Z1147,(R Z4862 u96 96),Z1147,Z1147⟩,⟨(R Z1990 u104 104),(R Z5343 u84 84),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨(R Z2812 u56 56),Z6220,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨Z483,(R (R Z4150 u78 78) u96 96),(R Z7296 u16 16),Z483⟩,⟨Z1317,(R Z4992 u96 96),Z1317,Z1317⟩,⟨(R u43 Z2223 43),Z5494,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u62 (R Z3183 u30 30) 62),(R Z6460 u30 30),(R u62 (R Z3183 u30 30) 62),(R u62 (R Z3183 u30 30) 62)⟩⟩,⟨⟨Z741,(R Z4432 u96 96),(R Z7428 u104 104),Z741⟩,⟨Z1515,(R (R Z5114 u78 78) u87 87),Z1515,Z1515⟩,⟨(R u45 Z2336 45),Z5662,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3488,Z6753,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3496,Z6760,(R u1 Z4 1)⟩,⟨Z750,Z4472,(R Z7435 u30 30),Z750⟩,⟨(R (R Z1566 u78 78) u96 96),(R Z5119 u78 78),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u109 Z2357 109),(R Z5667 u96 96),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z165,Z3688,(R Z6892 u30 30),Z165⟩,⟨Z996,(R (R Z4754 u78 78) u87 87),(R Z7652 u30 30),Z996⟩,⟨(R u107 Z1818 107),(R Z5229 u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2575,Z5970,Z2575,Z2575⟩⟩,⟨⟨Z330,(R Z3979 u78 78),(R Z7086 u30 30),Z330⟩,⟨Z1153,Z4871,Z1153,Z1153⟩,⟨(R Z1995 u104 104),(R Z5351 u84 84),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨(R u120 Z2821 120),(R Z6240 u16 16),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z501,(R Z4158 u78 78),(R Z7303 u16 16),Z501⟩,⟨(R u92 Z1334 92),Z5006,(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u107 Z2228 107),(R Z5513 u87 87),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3255,Z6476,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3545,(R Z6784 u30 30),(R u65 Z31 65)⟩,⟨(R (R Z824 u78 78) u96 96),Z4528,(R Z7492 u30 30),(R (R Z824 u78 78) u96 96)⟩,⟨Z1582,(R Z5141 u78 78),Z1582,Z1582⟩,⟨(R Z2483 u104 104),(R Z5712 u96 96),(R Z2483 u104 104),(R Z2483 u104 104)⟩⟩,⟨⟨(R u1 Z200 1),Z3739,(R Z6927 u16 16),(R u1 Z200 1)⟩,⟨Z1077,Z4775,Z7680,Z1077⟩,⟨Z1873,(R Z5258 u96 96),Z1873,Z1873⟩,⟨Z2628,Z6016,Z2628,Z2628⟩⟩,⟨⟨Z359,Z4028,Z7149,Z359⟩,⟨Z1170,(R Z4912 u78 78),Z1170,Z1170⟩,⟨Z2048,(R Z5384 u84 84),Z2048,Z2048⟩,⟨(R u113 Z2934 113),Z6296,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4214 u96 96),(R Z7325 u16 16),(R u107 Z551 107)⟩,⟨Z1352,Z5037,Z1352,Z1352⟩,⟨(R u43 Z2246 43),(R (R Z5546 u87 87) u96 96),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3327,(R Z6588 u30 30),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3593,(R Z6809 u30 30),(R u65 Z64 65)⟩,⟨Z898,(R Z4588 u96 96),(R Z7536 u30 30),Z898⟩,⟨(R (R Z1620 u87 87) u96 96),(R Z5166 u78 78),(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R u113 Z2512 113),(R Z5762 u96 96),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z258,Z3810,(R Z6973 u30 30),Z258⟩,⟨Z1114,(R Z4803 u96 96),(R Z7777 u30 30),Z1114⟩,⟨(R u109 Z1925 109),Z5291,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2700 49),Z6072,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z385,Z4080,Z7197,Z385⟩,⟨(R Z1224 u56 56),Z4936,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5426 u87 87),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z6368 u30 30),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u92 Z599 92),(R Z4280 u84 84),(R (R (R Z7364 u16 16) u30 30) u104 104),(R u92 Z599 92)⟩,⟨(R u92 Z1395 92),(R Z5068 u78 78),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u45 Z2301 45),(R Z5588 u96 96),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3390,Z6684,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3649,(R Z6851 u30 30),(R u65 Z118 65)⟩,⟨Z941,Z4676,(R Z7597 u30 30),Z941⟩,⟨Z1755,(R Z5201 u84 84),Z1755,Z1755⟩,⟨(R u49 Z2528 49),Z5817,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3873,Z7029,(R Z295 u78 78)⟩,⟨Z1136,(R Z4839 u96 96),Z1136,Z1136⟩,⟨Z1965,(R Z5322 u84 84),Z1965,Z1965⟩,⟨Z2770,(R Z6148 u104 104),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z449 65),(R Z4124 u78 78),(R Z7258 u30 30),(R u65 Z449 65)⟩,⟨Z1292,(R Z4972 u87 87),Z1292,Z1292⟩,⟨Z2202,(R Z5465 u96 96),Z2202,Z2202⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z6428 u104 104),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4379 u87 87),(R Z7405 u104 104),(R u109 Z660 109)⟩,⟨Z1495,(R Z5097 u78 78),Z1495,Z1495⟩,⟨(R u109 Z2325 109),Z5626,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3452,Z6736,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3512,(R Z6766 u16 16),(R u65 Z19 65)⟩,⟨Z756,Z4484,(R Z7454 u30 30),Z756⟩,⟨(R (R Z1570 u78 78) u126 126),(R Z5126 u78 78),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5681,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z176,Z3707,Z6903,Z176⟩,⟨Z1005,(R (R Z4758 u78 78) u96 96),(R Z7656 u30 30),Z1005⟩,⟨Z1833,Z5236,Z1833,Z1833⟩,⟨(R u49 Z2587 49),Z5980,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z341,(R Z3988 u84 84),Z7102,Z341⟩,⟨Z1157,Z4882,Z1157,Z1157⟩,⟨Z2017,(R Z5362 u84 84),Z2017,Z2017⟩,⟨(R u120 Z2873 120),(R Z6248 u16 16),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4166 u78 78),(R Z7308 u16 16),(R Z508 u78 78)⟩,⟨Z1340,(R Z5013 u96 96),Z1340,Z1340⟩,⟨(R u107 Z2233 107),(R (R Z5522 u87 87) u96 96),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3262 u128 128),Z6504,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3553,Z6791,(R u1 Z36 1)⟩,⟨(R Z828 u96 96),Z4552,Z7505,(R Z828 u96 96)⟩,⟨Z1586,(R (R Z5148 u78 78) u96 96),Z1586,Z1586⟩,⟨(R u49 Z2490 49),Z5731,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3759,Z6934,(R u65 Z221 65)⟩,⟨Z1093,(R Z4784 u84 84),(R Z7701 u30 30),Z1093⟩,⟨Z1883,Z5262,Z1883,Z1883⟩,⟨(R (R Z2653 u56 56) u60 60),Z6036,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z366,(R Z4050 u78 78),(R Z7177 u16 16),Z366⟩,⟨Z1202,(R Z4916 u78 78),Z1202,Z1202⟩,⟨Z2054,(R Z5396 u84 84),Z2054,Z2054⟩,⟨(R u62 Z2965 62),(R Z6314 u30 30),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u107 Z558 107),Z4228,(R (R Z7334 u16 16) u30 30),(R u107 Z558 107)⟩,⟨Z1371,Z5050,Z1371,Z1371⟩,⟨(R u107 Z2269 107),(R Z5554 u87 87),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3351,(R Z6608 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3615,(R Z6820 u30 30),(R u65 Z68 65)⟩,⟨Z907,Z4602,Z7544,Z907⟩,⟨(R Z1624 u87 87),(R Z5173 u78 78),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u113 Z2516 113),(R Z5769 u96 96),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z267,Z3818,Z6978,Z267⟩,⟨Z1124,(R Z4818 u87 87),(R (R Z7783 u30 30) u104 104),Z1124⟩,⟨Z1943,Z5298,Z1943,Z1943⟩,⟨(R u113 Z2714 113),Z6092,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z393,(R Z4084 u96 96),Z7208,Z393⟩,⟨Z1254,(R Z4947 u84 84),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5435,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3041 107),Z6384,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u92 Z607 92),(R Z4312 u84 84),(R (R Z7368 u16 16) u30 30),(R u92 Z607 92)⟩,⟨Z1412,(R (R Z5075 u78 78) u84 84),Z1412,Z1412⟩,⟨(R u45 Z2311 45),Z5597,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3397,Z6714,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3656,(R Z6857 u104 104),(R u65 Z128 65)⟩,⟨Z959,Z4708,(R Z7601 u30 30),Z959⟩,⟨Z1771,(R Z5208 u87 87),Z1771,Z1771⟩,⟨(R u49 Z2532 49),Z5831,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3878,(R Z7047 u104 104),(R Z299 u78 78)⟩,⟨Z1140,(R Z4849 u96 96),Z1140,Z1140⟩,⟨Z1975,(R (R Z5329 u84 84) u87 87),Z1975,Z1975⟩,⟨Z2779,Z6182,Z2779,Z2779⟩⟩,⟨⟨Z466,(R (R Z4136 u78 78) u87 87),(R Z7262 u30 30),Z466⟩,⟨Z1302,Z4980,Z1302,Z1302⟩,⟨Z2206,(R Z5472 u96 96),Z2206,Z2206⟩,⟨(R u109 Z3145 109),Z6436,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z676,(R Z4388 u87 87),Z7411,Z676⟩,⟨Z1499,(R (R Z5104 u78 78) u87 87),Z1499,Z1499⟩,⟨Z2329,Z5633,Z2329,Z2329⟩,⟨Z3458,Z6741,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3524,(R Z6772 u16 16),(R u65 Z23 65)⟩,⟨Z773,Z4492,(R Z7458 u30 30),Z773⟩,⟨Z1574,(R Z5130 u78 78),Z1574,Z1574⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5688,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3713,(R Z6917 u16 16),(R Z188 u84 84)⟩,⟨Z1044,(R Z4762 u78 78),(R Z7661 u104 104),Z1044⟩,⟨Z1853,Z5240,Z1853,Z1853⟩,⟨(R u113 Z2604 113),(R Z5993 u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z349 u87 87),Z4008,(R Z7137 u30 30),(R Z349 u87 87)⟩,⟨Z1161,Z4897,Z1161,Z1161⟩,⟨Z2022,(R (R Z5373 u84 84) u96 96),Z2022,Z2022⟩,⟨(R u120 (R Z2889 u104 104) 120),(R Z6264 u16 16),(R u120 (R Z2889 u104 104) 120),(R u120 (R Z2889 u104 104) 120)⟩⟩,⟨⟨Z512,(R Z4171 u78 78),(R (R Z7314 u16 16) u104 104),Z512⟩,⟨(R u92 Z1344 92),(R Z5020 u96 96),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u107 Z2237 107),(R (R Z5532 u87 87) u96 96),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z6572 u30 30),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3569,(R Z6797 u30 30),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4560 u96 96),(R Z7516 u104 104),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1590,(R (R Z5152 u78 78) u96 96),Z1590,Z1590⟩,⟨(R u49 Z2496 49),Z5742,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3763,Z6947,(R u65 Z231 65)⟩,⟨Z1098,(R Z4790 u84 84),(R Z7718 u104 104),Z1098⟩,⟨Z1887,(R Z5269 u96 96),Z1887,Z1887⟩,⟨(R u124 Z2662 124),Z6044,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4058 u84 84),(R (R Z7182 u16 16) u104 104),(R Z375 u16 16)⟩,⟨Z1207,(R Z4923 u87 87),Z1207,Z1207⟩,⟨Z2062,(R Z5407 u84 84),Z2062,Z2062⟩,⟨(R u124 Z2986 124),Z6330,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z587 u16 16),Z4236,(R Z7338 u16 16),(R Z587 u16 16)⟩,⟨(R Z1385 u28 28),(R Z5060 u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2273 107),(R Z5561 u87 87),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3372,Z6622,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z87,Z3619,Z6826,Z87⟩,⟨Z928,Z4626,Z7559,Z928⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5186 u78 78),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2520 113),(R Z5782 u96 96),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z271,Z3830,(R Z7002 u30 30),Z271⟩,⟨Z1128,(R Z4825 u87 87),(R Z7791 u30 30),Z1128⟩,⟨Z1950,(R Z5314 u84 84),Z1950,Z1950⟩,⟨(R u113 Z2725 113),Z6116,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z403 u104 104),Z4092,(R Z7218 u30 30),(R Z403 u104 104)⟩,⟨Z1278,Z4955,Z1278,Z1278⟩,⟨Z2177,(R Z5444 u96 96),Z2177,Z2177⟩,⟨(R u124 (R u92 Z3082 92) 124),Z6406,(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨(R u92 Z611 92),(R Z4330 u96 96),(R (R Z7384 u16 16) u104 104),(R u92 Z611 92)⟩,⟨(R u124 (R u92 Z1455 92) 124),(R (R Z5081 u78 78) u84 84),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u109 Z2315 109),(R Z5609 u96 96),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3418,(R Z6722 u30 30),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z147,Z3672,(R Z6869 u104 104),Z147⟩,⟨(R (R Z984 u84 84) u87 87),Z4739,Z7613,(R (R Z984 u84 84) u87 87)⟩,⟨Z1779,Z5216,Z1779,Z1779⟩,⟨(R u113 Z2552 113),Z5856,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z309,Z3883,(R Z7057 u16 16),Z309⟩,⟨Z1144,(R Z4859 u96 96),Z1144,Z1144⟩,⟨Z1987,(R (R Z5335 u84 84) u87 87),Z1987,Z1987⟩,⟨(R Z2809 u56 56),Z6204,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z475,(R Z4146 u78 78),(R Z7293 u16 16),Z475⟩,⟨Z1307,Z4986,Z1307,Z1307⟩,⟨(R u43 Z2216 43),Z5480,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z3153 u126 126),Z6444,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4404 u87 87),Z7423,(R (R Z695 u16 16) u30 30)⟩,⟨Z1507,(R (R Z5108 u78 78) u87 87),Z1507,Z1507⟩,⟨(R u45 Z2333 45),(R Z5653 u96 96),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3464,Z6750,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3539,(R Z6777 u16 16),(R u65 Z27 65)⟩,⟨Z808,(R Z4514 u96 96),(R Z7474 u104 104),Z808⟩,⟨Z1578,(R Z5137 u78 78),Z1578,Z1578⟩,⟨Z2435,(R Z5708 u96 96),Z2435,Z2435⟩⟩,⟨⟨(R Z192 u84 84),Z3721,(R (R Z6923 u16 16) u30 30),(R Z192 u84 84)⟩,⟨Z1065,(R Z4770 u87 87),Z7668,Z1065⟩,⟨Z1862,Z5247,Z1862,Z1862⟩,⟨(R u113 Z2614 113),(R Z6006 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z353,Z4016,(R Z7141 u30 30),Z353⟩,⟨Z1165,(R (R Z4907 u78 78) u87 87),Z1165,Z1165⟩,⟨(R Z2043 u104 104),(R (R Z5377 u84 84) u96 96),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R u49 Z2902 49),(R Z6278 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4200 u87 87),(R Z7318 u16 16),(R u107 Z542 107)⟩,⟨(R u92 Z1348 92),Z5030,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u107 Z2241 107),(R (R Z5542 u87 87) u96 96),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3319,(R (R Z6580 u30 30) u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3575,Z6801,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4568 u96 96),(R Z7532 u30 30),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1611,(R Z5159 u78 78),Z1611,Z1611⟩,⟨(R u113 Z2508 113),(R Z5755 u96 96),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3794,Z6959,(R u65 Z239 65)⟩,⟨Z1105,(R Z4794 u84 84),(R Z7772 u30 30),Z1105⟩,⟨(R u45 Z1892 45),(R Z5276 u96 96),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2681,Z6056,Z2681,Z2681⟩⟩,⟨⟨Z380,(R Z4068 u87 87),Z7188,Z380⟩,⟨Z1215,Z4929,Z1215,Z1215⟩,⟨(R Z2074 u56 56),(R Z5420 u87 87),(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨Z2999,Z6352,Z2999,Z2999⟩⟩,⟨⟨Z592,(R Z4272 u84 84),(R Z7345 u16 16),Z592⟩,⟨(R u92 Z1390 92),(R Z5064 u78 78),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u107 Z2277 107),(R Z5572 u87 87),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3380,(R Z6656 u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3635,Z6837,(R u1 Z100 1)⟩,⟨(R Z932 u84 84),Z4652,Z7574,(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5197 u84 84),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2524 49),Z5797,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z285,Z3854,(R Z7006 u30 30),Z285⟩,⟨Z1132,Z4831,Z7823,Z1132⟩,⟨Z1957,(R Z5318 u84 84),Z1957,Z1957⟩,⟨(R u62 Z2754 62),Z6128,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z429,Z4102,Z7236,Z429⟩,⟨Z1284,Z4965,Z1284,Z1284⟩,⟨Z2198,(R Z5454 u96 96),Z2198,Z2198⟩,⟨(R u124 (R u92 Z3094 92) 124),Z6420,(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩,⟨⟨(R u45 Z628 45),Z4352,Z7399,(R u45 Z628 45)⟩,⟨(R Z1489 u30 30),(R (R Z5088 u78 78) u87 87),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2321 109),(R Z5616 u96 96),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3436,(R Z6732 u16 16),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z161,Z3682,Z6876,Z161⟩,⟨Z990,Z4746,Z7636,Z990⟩,⟨Z1784,(R Z5223 u87 87),Z1784,Z1784⟩,⟨(R u113 Z2556 113),Z5962,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z320,Z3889,(R Z7065 u16 16),Z320⟩,⟨Z1149,(R Z4863 u96 96),Z1149,Z1149⟩,⟨(R Z1991 u104 104),(R Z5344 u84 84),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R u120 Z2815 120),(R Z6233 u16 16),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z485,(R (R Z4151 u78 78) u96 96),(R (R Z7298 u16 16) u30 30),Z485⟩,⟨Z1327,Z4993,Z1327,Z1327⟩,⟨(R u43 Z2224 43),Z5498,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3211,Z6464,Z3211,Z3211⟩⟩,⟨⟨(R Z746 u16 16),Z4444,Z7429,(R Z746 u16 16)⟩,⟨Z1516,(R Z5115 u78 78),Z1516,Z1516⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z5663 u96 96),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3489,(R Z6755 u30 30),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3498,Z6762,(R u1 Z5 1)⟩,⟨Z752,(R Z4474 u96 96),Z7439,Z752⟩,⟨(R (R Z1567 u96 96) u126 126),(R Z5120 u78 78),(R (R Z1567 u96 96) u126 126),(R (R Z1567 u96 96) u126 126)⟩,⟨(R u109 Z2360 109),(R Z5671 u96 96),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z166,Z3690,(R Z6895 u104 104),Z166⟩,⟨Z999,(R Z4755 u78 78),(R Z7653 u30 30),Z999⟩,⟨(R u107 Z1819 107),(R Z5230 u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2576 49),Z5972,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z331,(R Z3980 u78 78),Z7087,Z331⟩,⟨Z1154,Z4875,Z1154,Z1154⟩,⟨Z1996,(R Z5352 u84 84),Z1996,Z1996⟩,⟨(R Z2839 u87 87),(R Z6242 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z505,(R Z4160 u78 78),(R Z7304 u16 16),Z505⟩,⟨(R u92 Z1335 92),Z5007,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u107 Z2229 107),(R Z5515 u87 87),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z3258 u128 128),Z6480,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3546,Z6785,(R u65 Z32 65)⟩,⟨(R Z825 u78 78),Z4532,Z7496,(R Z825 u78 78)⟩,⟨Z1583,(R Z5142 u78 78),Z1583,Z1583⟩,⟨(R Z2484 u128 128),(R Z5716 u96 96),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨(R u1 Z206 1),Z3741,(R Z6929 u16 16),(R u1 Z206 1)⟩,⟨(R Z1089 u87 87),Z4778,Z7685,(R Z1089 u87 87)⟩,⟨Z1877,Z5259,Z1877,Z1877⟩,⟨(R (R Z2649 u56 56) u60 60),Z6020,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z360,Z4030,(R Z7173 u16 16),Z360⟩,⟨Z1172,(R Z4913 u78 78),Z1172,Z1172⟩,⟨Z2050,(R Z5385 u84 84),Z2050,Z2050⟩,⟨(R u113 Z2937 113),Z6298,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4216 u96 96),(R Z7327 u16 16),(R u107 Z554 107)⟩,⟨Z1353,Z5041,Z1353,Z1353⟩,⟨(R u43 Z2247 43),(R (R Z5550 u87 87) u96 96),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3328,(R Z6592 u30 30),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3595,Z6810,(R u65 Z65 65)⟩,⟨Z904,Z4592,(R Z7537 u30 30),Z904⟩,⟨(R Z1621 u96 96),(R Z5167 u78 78),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u113 Z2513 113),(R Z5763 u96 96),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z261,Z3813,Z6974,Z261⟩,⟨(R Z1119 u30 30),Z4812,(R Z7778 u30 30),(R Z1119 u30 30)⟩,⟨(R u109 Z1930 109),Z5292,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2708 113),Z6076,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z387,(R Z4081 u96 96),Z7198,Z387⟩,⟨(R Z1227 u56 56),(R Z4937 u84 84),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5430 u87 87),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z6372,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z602,(R Z4284 u84 84),(R (R Z7365 u16 16) u30 30),Z602⟩,⟨Z1397,(R Z5072 u78 78),Z1397,Z1397⟩,⟨(R u45 Z2305 45),Z5590,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3392,Z6692,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3652,(R Z6852 u30 30),(R u65 Z125 65)⟩,⟨Z953,Z4692,(R Z7598 u30 30),Z953⟩,⟨Z1756,(R Z5202 u84 84),Z1756,Z1756⟩,⟨(R u49 Z2529 49),Z5818,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z296,Z3874,(R Z7037 u16 16),Z296⟩,⟨Z1137,Z4843,Z1137,Z1137⟩,⟨Z1966,(R Z5326 u84 84),Z1966,Z1966⟩,⟨(R u120 Z2772 120),Z6156,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z455,(R (R Z4126 u78 78) u84 84),(R (R Z7259 u30 30) u104 104),Z455⟩,⟨Z1293,(R Z4973 u87 87),Z1293,Z1293⟩,⟨Z2203,(R Z5466 u96 96),Z2203,Z2203⟩,⟨(R u62 (R u45 Z3115 45) 62),Z6430,(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4380 u87 87),Z7406,(R u109 Z663 109)⟩,⟨Z1496,(R Z5101 u78 78),Z1496,Z1496⟩,⟨(R u109 Z2326 109),Z5627,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3454,Z6737,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3517,(R Z6767 u16 16),(R u65 Z20 65)⟩,⟨Z758,Z4486,(R (R Z7455 u30 30) u104 104),Z758⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),(R Z5127 u78 78),(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5682,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z178,Z3708,(R Z6908 u30 30),Z178⟩,⟨Z1008,(R Z4759 u78 78),(R Z7657 u30 30),Z1008⟩,⟨Z1837,(R Z5237 u96 96),Z1837,Z1837⟩,⟨(R u49 Z2588 49),Z5981,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z344,(R Z3996 u87 87),(R Z7109 u30 30),Z344⟩,⟨Z1158,Z4883,Z1158,Z1158⟩,⟨Z2018,(R (R Z5363 u84 84) u96 96),Z2018,Z2018⟩,⟨(R u120 Z2879 120),(R Z6252 u16 16),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z509,(R Z4168 u78 78),(R Z7309 u16 16),Z509⟩,⟨Z1341,(R Z5014 u96 96),Z1341,Z1341⟩,⟨(R u107 Z2234 107),(R Z5526 u87 87),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6514,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3557,Z6793,(R u1 Z37 1)⟩,⟨(R (R Z829 u78 78) u96 96),(R Z4554 u96 96),(R Z7506 u104 104),(R (R Z829 u78 78) u96 96)⟩,⟨Z1587,(R (R Z5149 u78 78) u96 96),Z1587,Z1587⟩,⟨(R u49 Z2491 49),Z5732,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3760,(R Z6937 u30 30),(R u65 Z225 65)⟩,⟨(R Z1094 u87 87),(R (R Z4785 u84 84) u87 87),(R Z7702 u30 30),(R Z1094 u87 87)⟩,⟨(R Z1884 u104 104),Z5263,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z6037 u16 16),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z369,(R Z4052 u78 78),(R (R Z7179 u16 16) u30 30),Z369⟩,⟨Z1203,(R Z4920 u78 78),Z1203,Z1203⟩,⟨Z2056,(R Z5398 u84 84),Z2056,Z2056⟩,⟨(R Z2970 u60 60),(R Z6316 u30 30),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z559,Z4230,(R Z7335 u16 16),Z559⟩,⟨(R Z1381 u28 28),(R (R Z5057 u78 78) u84 84),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u107 Z2270 107),(R Z5558 u87 87),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3353,Z6612,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3616,Z6821,(R u65 Z69 65)⟩,⟨Z908,Z4604,Z7547,Z908⟩,⟨(R u64 Z1634 64),(R Z5177 u78 78),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2517 113),(R Z5773 u96 96),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z268,Z3820,(R Z6983 u30 30),Z268⟩,⟨Z1125,(R Z4819 u87 87),(R (R Z7784 u30 30) u104 104),Z1125⟩,⟨Z1946,Z5302,Z1946,Z1946⟩,⟨(R u113 Z2718 113),Z6096,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z396,Z4086,(R Z7209 u104 104),Z396⟩,⟨Z1255,(R Z4951 u84 84),Z1255,Z1255⟩,⟨Z2155,Z5438,Z2155,Z2155⟩,⟨(R u107 Z3042 107),Z6388,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u92 Z608 92),Z4318,(R Z7375 u16 16),(R u92 Z608 92)⟩,⟨(R u92 Z1442 92),(R (R (R Z5078 u78 78) u84 84) u96 96),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u45 Z2312 45),(R Z5598 u96 96),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3399,(R Z6715 u16 16),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3660,Z6858,(R u65 Z130 65)⟩,⟨Z960,(R Z4733 u78 78),(R Z7602 u30 30),Z960⟩,⟨Z1774,Z5209,Z1774,Z1774⟩,⟨(R u113 Z2549 113),Z5838,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z300,Z3880,(R Z7053 u16 16),Z300⟩,⟨Z1141,Z4853,Z1141,Z1141⟩,⟨Z1976,(R (R (R Z5330 u84 84) u87 87) u96 96),Z1976,Z1976⟩,⟨(R Z2785 u126 126),Z6184,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z471,(R Z4138 u78 78),(R Z7263 u30 30),Z471⟩,⟨Z1304,(R Z4981 u96 96),Z1304,Z1304⟩,⟨(R u43 Z2212 43),Z5473,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u109 Z3147 109),Z6438,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4392 u87 87),(R Z7414 u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1503,(R (R (R Z5105 u78 78) u87 87) u96 96),Z1503,Z1503⟩,⟨(R u45 Z2330 45),Z5638,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3460,(R Z6742 u104 104),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3525,(R (R Z6773 u16 16) u104 104),(R u65 Z24 65)⟩,⟨Z774,Z4494,(R Z7459 u30 30),Z774⟩,⟨Z1575,(R Z5131 u78 78),Z1575,Z1575⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5693,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z189,Z3715,(R Z6918 u16 16),Z189⟩,⟨Z1045,(R Z4763 u78 78),Z7662,Z1045⟩,⟨Z1856,Z5241,Z1856,Z1856⟩,⟨(R u113 Z2605 113),(R Z5994 u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4010 u96 96),(R Z7138 u30 30),(R Z350 u87 87)⟩,⟨Z1162,(R Z4904 u78 78),Z1162,Z1162⟩,⟨Z2035,(R (R Z5374 u84 84) u96 96),Z2035,Z2035⟩,⟨(R (R u120 (R Z2890 u104 104) 120) u128 128),(R (R Z6270 u16 16) u104 104),(R (R u120 (R Z2890 u104 104) 120) u128 128),(R (R u120 (R Z2890 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4172 u78 78),(R Z7315 u16 16),(R u43 Z519 43)⟩,⟨(R u92 Z1345 92),Z5023,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u107 Z2238 107),(R Z5536 u87 87),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u64 (R (R Z3289 u56 56) u60 60) 64),(R Z6574 u30 30),(R u64 (R (R Z3289 u56 56) u60 60) 64),(R u64 (R (R Z3289 u56 56) u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3570,Z6798,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4562 u96 96),Z7517,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1591,(R (R Z5156 u78 78) u96 96),Z1591,Z1591⟩,⟨(R u49 Z2505 49),Z5746,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3764,Z6948,(R u65 Z232 65)⟩,⟨Z1099,(R Z4791 u84 84),Z7728,Z1099⟩,⟨(R Z1888 u104 104),(R Z5270 u96 96),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6048,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨(R Z377 u16 16),Z4062,(R Z7183 u16 16),(R Z377 u16 16)⟩,⟨Z1209,Z4924,Z1209,Z1209⟩,⟨Z2064,(R Z5411 u84 84),Z2064,Z2064⟩,⟨(R u124 Z2987 124),Z6332,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4252,(R Z7340 u16 16),(R (R Z588 u16 16) u28 28)⟩,⟨(R u92 Z1387 92),(R Z5061 u78 78),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z5565 u87 87),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z3373,Z6624,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z88,Z3620,(R Z6830 u30 30),Z88⟩,⟨Z929,Z4628,(R Z7569 u30 30),Z929⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5193 u84 84),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2521 113),Z5790,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z272,Z3842,(R (R Z7003 u30 30) u104 104),Z272⟩,⟨Z1129,Z4826,(R Z7792 u30 30),Z1129⟩,⟨Z1953,(R Z5315 u84 84),Z1953,Z1953⟩,⟨(R u113 Z2726 113),Z6118,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z404 u104 104),Z4094,Z7227,(R Z404 u104 104)⟩,⟨Z1279,(R Z4956 u96 96),Z1279,Z1279⟩,⟨Z2178,Z5446,Z2178,Z2178⟩,⟨(R u124 (R u92 Z3087 92) 124),(R Z6414 u30 30),(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨Z613,(R Z4332 u96 96),(R (R Z7386 u16 16) u104 104),Z613⟩,⟨(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R Z5082 u78 78) u84 84),(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96)⟩,⟨(R u109 Z2316 109),(R Z5610 u96 96),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3432,Z6724,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z158,Z3675,(R Z6870 u104 104),Z158⟩,⟨(R (R Z985 u84 84) u87 87),Z4740,(R Z7618 u104 104),(R (R Z985 u84 84) u87 87)⟩,⟨Z1780,Z5217,Z1780,Z1780⟩,⟨(R u113 Z2553 113),Z5882,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z310,Z3884,(R (R Z7059 u16 16) u30 30),Z310⟩,⟨Z1145,(R Z4860 u96 96),Z1145,Z1145⟩,⟨Z1988,(R (R Z5339 u84 84) u87 87),Z1988,Z1988⟩,⟨(R Z2810 u56 56),Z6206,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z477,(R Z4148 u78 78),(R Z7294 u16 16),Z477⟩,⟨Z1315,Z4990,Z1315,Z1315⟩,⟨(R u43 Z2218 43),Z5487,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u64 (R u62 Z3160 62) 64),Z6452,(R u64 (R u62 Z3160 62) 64),(R u64 (R u62 Z3160 62) 64)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4420 u87 87),(R Z7425 u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1513,(R (R Z5109 u78 78) u87 87),Z1513,Z1513⟩,⟨(R u45 Z2334 45),Z5657,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3465,Z6751,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3540,Z6779,(R u65 Z28 65)⟩,⟨Z810,(R Z4516 u96 96),Z7480,Z810⟩,⟨Z1579,(R (R Z5138 u78 78) u96 96),Z1579,Z1579⟩,⟨(R Z2457 u16 16),(R Z5709 u96 96),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z193 u84 84),Z3733,(R Z6924 u16 16),(R Z193 u84 84)⟩,⟨Z1067,Z4771,Z7671,Z1067⟩,⟨Z1863,(R Z5248 u96 96),Z1863,Z1863⟩,⟨(R u113 Z2616 113),(R Z6008 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z354,Z4020,(R Z7142 u30 30),Z354⟩,⟨Z1166,(R Z4908 u78 78),Z1166,Z1166⟩,⟨(R Z2044 u104 104),(R (R Z5381 u84 84) u96 96),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨(R u113 Z2921 113),(R Z6280 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u107 Z545 107),Z4206,(R Z7320 u16 16),(R u107 Z545 107)⟩,⟨(R u92 Z1349 92),Z5031,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2242,(R (R Z5543 u87 87) u96 96),Z2242,Z2242⟩,⟨Z3321,(R Z6582 u30 30),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3578,Z6802,(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4570 u96 96),(R (R Z7533 u30 30) u104 104),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1614,(R Z5160 u78 78),Z1614,Z1614⟩,⟨(R u113 Z2509 113),(R Z5756 u96 96),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z244,Z3795,(R Z6962 u30 30),Z244⟩,⟨Z1107,(R Z4798 u84 84),(R Z7773 u30 30),Z1107⟩,⟨Z1913,Z5277,Z1913,Z1913⟩,⟨(R u49 Z2682 49),Z6060,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z381,Z4072,Z7190,Z381⟩,⟨Z1218,Z4930,Z1218,Z1218⟩,⟨(R Z2075 u56 56),(R (R Z5421 u87 87) u96 96),(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R u43 Z3015 43),Z6356,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u92 Z594 92),(R (R Z4274 u84 84) u96 96),(R Z7351 u16 16),(R u92 Z594 92)⟩,⟨(R u92 Z1391 92),(R Z5065 u78 78),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z5576 u87 87),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3384,(R Z6664 u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3637,(R Z6848 u30 30),(R u65 Z115 65)⟩,⟨(R Z933 u84 84),Z4656,Z7576,(R Z933 u84 84)⟩,⟨Z1731,(R (R Z5198 u84 84) u96 96),Z1731,Z1731⟩,⟨(R u49 Z2525 49),Z5802,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z289,Z3861,(R Z7007 u30 30),Z289⟩,⟨Z1133,Z4832,Z7825,Z1133⟩,⟨Z1959,(R Z5319 u84 84),Z1959,Z1959⟩,⟨(R Z2757 u56 56),(R Z6134 u30 30),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u65 Z434 65),Z4104,(R Z7239 u30 30),(R u65 Z434 65)⟩,⟨Z1286,(R Z4966 u87 87),Z1286,Z1286⟩,⟨Z2199,Z5459,Z2199,Z2199⟩,⟨(R u124 (R u92 Z3098 92) 124),Z6422,(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4374 u87 87),Z7400,(R u45 Z634 45)⟩,⟨(R Z1490 u30 30),(R Z5090 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2322 109),Z5617,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3437,Z6733,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z162,Z3683,Z6884,Z162⟩,⟨Z992,Z4750,(R Z7637 u104 104),Z992⟩,⟨(R u43 Z1789 43),(R Z5224 u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2557 113),Z5964,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z321,Z3974,Z7068,Z321⟩,⟨Z1150,(R Z4867 u96 96),Z1150,Z1150⟩,⟨(R Z1992 u104 104),(R Z5345 u84 84),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨(R u120 Z2816 120),(R Z6234 u16 16),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z488,(R (R Z4152 u78 78) u96 96),(R Z7299 u16 16),Z488⟩,⟨(R (R Z1329 u28 28) u30 30),Z4997,(R (R Z1329 u28 28) u30 30),(R (R Z1329 u28 28) u30 30)⟩,⟨(R u43 Z2225 43),Z5502,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u64 Z3220 64),Z6466,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4448,Z7430,(R Z747 u16 16)⟩,⟨Z1517,(R Z5116 u78 78),Z1517,Z1517⟩,⟨(R u45 Z2338 45),(R Z5664 u96 96),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3491,Z6756,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3500,(R Z6764 u16 16),(R u1 Z8 1)⟩,⟨Z753,(R Z4476 u96 96),Z7440,Z753⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),(R Z5121 u78 78),(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨(R (R Z2381 u78 78) u126 126),Z5675,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z167,Z3691,Z6897,Z167⟩,⟨Z1001,(R Z4756 u78 78),(R (R Z7654 u30 30) u104 104),Z1001⟩,⟨(R u107 Z1827 107),(R Z5234 u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2577 49),Z5976,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z333,Z3984,(R Z7089 u104 104),Z333⟩,⟨Z1155,Z4876,Z1155,Z1155⟩,⟨Z2003,(R (R Z5353 u84 84) u96 96),Z2003,Z2003⟩,⟨(R u120 Z2867 120),(R Z6244 u16 16),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4162 u78 78),(R Z7305 u16 16),(R Z506 u78 78)⟩,⟨(R u92 Z1336 92),Z5011,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u107 Z2230 107),(R Z5516 u87 87),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3260 u128 128),Z6484,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3547,(R Z6787 u104 104),(R u65 Z34 65)⟩,⟨(R (R Z826 u78 78) u96 96),Z4534,(R Z7503 u30 30),(R (R Z826 u78 78) u96 96)⟩,⟨Z1584,(R Z5143 u78 78),Z1584,Z1584⟩,⟨(R (R Z2485 u104 104) u128 128),Z5720,(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩⟩,⟨⟨(R u1 Z211 1),Z3756,Z6932,(R u1 Z211 1)⟩,⟨(R Z1090 u87 87),Z4779,(R Z7697 u30 30),(R Z1090 u87 87)⟩,⟨Z1878,Z5260,Z1878,Z1878⟩,⟨(R (R Z2650 u56 56) u60 60),Z6024,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z363,Z4032,(R Z7175 u16 16),Z363⟩,⟨Z1173,(R Z4914 u78 78),Z1173,Z1173⟩,⟨Z2051,(R Z5391 u84 84),Z2051,Z2051⟩,⟨Z2942,Z6302,Z2942,Z2942⟩⟩,⟨⟨(R u107 Z556 107),Z4220,(R Z7330 u16 16),(R u107 Z556 107)⟩,⟨Z1358,Z5042,Z1358,Z1358⟩,⟨(R u43 Z2249 43),(R Z5551 u87 87),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3337,(R Z6594 u30 30),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3613,(R Z6812 u104 104),(R u65 Z66 65)⟩,⟨Z905,Z4596,Z7541,Z905⟩,⟨(R (R Z1622 u87 87) u96 96),(R Z5171 u78 78),(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨(R u113 Z2514 113),(R Z5767 u96 96),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z262,Z3816,(R Z6976 u104 104),Z262⟩,⟨Z1122,(R Z4815 u87 87),(R Z7779 u30 30),Z1122⟩,⟨(R u109 Z1931 109),Z5293,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2712 113),Z6084,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z390,(R Z4082 u96 96),Z7204,Z390⟩,⟨(R u120 Z1243 120),(R (R Z4942 u84 84) u96 96),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5432,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z6380 u104 104),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u92 Z603 92),(R Z4294 u84 84),(R (R Z7366 u16 16) u30 30),(R u92 Z603 92)⟩,⟨Z1403,(R (R Z5073 u78 78) u84 84),Z1403,Z1403⟩,⟨(R u45 Z2308 45),Z5591,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3394,Z6696,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3653,(R Z6853 u30 30),(R u65 Z126 65)⟩,⟨Z957,Z4705,(R (R Z7599 u30 30) u104 104),Z957⟩,⟨Z1768,(R Z5203 u84 84),Z1768,Z1768⟩,⟨(R u49 Z2530 49),Z5823,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3875,Z7039,(R Z297 u78 78)⟩,⟨Z1138,Z4844,Z1138,Z1138⟩,⟨Z1967,(R (R Z5327 u84 84) u87 87),Z1967,Z1967⟩,⟨(R u120 Z2773 120),Z6160,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z459,(R Z4130 u78 78),(R Z7260 u30 30),Z459⟩,⟨Z1299,(R Z4974 u87 87),Z1299,Z1299⟩,⟨Z2204,(R Z5467 u96 96),Z2204,Z2204⟩,⟨(R u45 Z3121 45),Z6432,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4382 u87 87) u96 96),Z7408,(R u109 Z664 109)⟩,⟨Z1497,(R (R Z5102 u78 78) u87 87),Z1497,Z1497⟩,⟨(R u109 Z2327 109),Z5631,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3455,(R Z6739 u30 30),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3519,(R Z6768 u16 16),(R u65 Z21 65)⟩,⟨Z764,Z4488,(R Z7456 u30 30),Z764⟩,⟨Z1572,(R (R Z5128 u78 78) u96 96),Z1572,Z1572⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5686,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z182,Z3710,Z6910,Z182⟩,⟨(R Z1014 u28 28),(R Z4760 u78 78),(R Z7658 u30 30),(R Z1014 u28 28)⟩,⟨Z1849,Z5238,Z1849,Z1849⟩,⟨(R u113 Z2602 113),Z5984,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3998,(R Z7112 u104 104),(R Z347 u87 87)⟩,⟨Z1159,Z4889,Z1159,Z1159⟩,⟨Z2020,(R Z5368 u84 84),Z2020,Z2020⟩,⟨(R (R u120 (R Z2887 u104 104) 120) u128 128),(R (R Z6258 u16 16) u30 30),(R (R u120 (R Z2887 u104 104) 120) u128 128),(R (R u120 (R Z2887 u104 104) 120) u128 128)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4169 u78 78),(R (R Z7311 u16 16) u30 30),(R Z510 u78 78)⟩,⟨Z1342,(R Z5015 u96 96),Z1342,Z1342⟩,⟨(R u107 Z2235 107),(R Z5527 u87 87),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6516,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3564,Z6794,(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4556 u96 96),Z7507,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1588,(R (R Z5150 u78 78) u96 96),Z1588,Z1588⟩,⟨(R u49 Z2494 49),Z5733,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3761,Z6941,(R u65 Z226 65)⟩,⟨Z1095,(R Z4786 u84 84),(R Z7703 u30 30),Z1095⟩,⟨(R Z1885 u104 104),Z5267,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u124 (R u120 Z2659 120) 124),(R Z6040 u16 16),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z372,Z4054,(R Z7180 u16 16),Z372⟩,⟨Z1204,(R Z4921 u84 84),Z1204,Z1204⟩,⟨Z2058,(R Z5402 u84 84),Z2058,Z2058⟩,⟨(R u124 Z2975 124),Z6320,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z565,Z4232,(R Z7336 u16 16),Z565⟩,⟨(R Z1382 u28 28),(R Z5058 u78 78),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z5559 u87 87),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3357,Z6616,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3617,(R Z6823 u104 104),(R u65 Z70 65)⟩,⟨Z926,Z4620,(R Z7552 u104 104),Z926⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R Z5178 u78 78),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u113 Z2518 113),(R Z5774 u96 96),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z269,Z3823,Z6987,Z269⟩,⟨Z1126,(R Z4820 u87 87),(R Z7787 u30 30),Z1126⟩,⟨Z1947,Z5306,Z1947,Z1947⟩,⟨(R u113 Z2719 113),(R Z6108 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z401 u104 104),Z4088,Z7210,(R Z401 u104 104)⟩,⟨Z1270,(R Z4952 u87 87),Z1270,Z1270⟩,⟨Z2175,Z5442,Z2175,Z2175⟩,⟨(R u107 Z3044 107),Z6402,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z609,Z4322,(R (R Z7377 u16 16) u104 104),Z609⟩,⟨(R u124 (R u92 Z1443 92) 124),(R (R Z5079 u78 78) u84 84),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u109 Z2313 109),Z5603,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3401,Z6717,Z3401,Z3401⟩⟩⟩,⟨⟨⟨Z139,Z3661,Z6860,Z139⟩,⟨Z982,(R Z4735 u84 84),Z7607,Z982⟩,⟨Z1775,Z5211,Z1775,Z1775⟩,⟨(R u113 Z2550 113),Z5842,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z307,Z3881,(R Z7054 u16 16),Z307⟩,⟨Z1142,Z4854,Z1142,Z1142⟩,⟨Z1979,(R (R Z5333 u84 84) u87 87),Z1979,Z1979⟩,⟨Z2787,(R Z6198 u30 30),Z2787,Z2787⟩⟩,⟨⟨Z472,(R Z4142 u78 78),(R Z7272 u104 104),Z472⟩,⟨Z1305,Z4983,Z1305,Z1305⟩,⟨(R u43 Z2213 43),Z5475,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u109 Z3150 109),Z6440,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4396 u87 87),Z7418,(R Z693 u16 16)⟩,⟨Z1504,(R (R Z5106 u78 78) u87 87),Z1504,Z1504⟩,⟨(R u45 Z2331 45),Z5642,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3462,(R Z6748 u16 16),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3531,(R Z6774 u16 16),(R u65 Z25 65)⟩,⟨Z775,Z4496,Z7463,Z775⟩,⟨Z1576,(R Z5132 u78 78),Z1576,Z1576⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5697,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3716,(R Z6919 u16 16),(R Z190 u84 84)⟩,⟨Z1063,(R Z4767 u78 78),Z7665,Z1063⟩,⟨Z1858,Z5242,Z1858,Z1858⟩,⟨(R u113 Z2612 113),(R Z5996 u30 30),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4011 u96 96),(R (R Z7139 u30 30) u104 104),(R Z351 u87 87)⟩,⟨Z1163,(R (R Z4905 u78 78) u84 84),Z1163,Z1163⟩,⟨Z2038,(R (R Z5375 u84 84) u96 96),Z2038,Z2038⟩,⟨(R (R u120 (R Z2891 u104 104) 120) u128 128),(R (R Z6272 u16 16) u104 104),(R (R u120 (R Z2891 u104 104) 120) u128 128),(R (R u120 (R Z2891 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4188 u78 78),(R Z7316 u16 16),(R u43 Z522 43)⟩,⟨(R u92 Z1346 92),Z5024,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u107 Z2239 107),(R Z5537 u87 87),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3317,(R Z6576 u30 30),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3572,Z6799,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4564 u96 96),Z7520,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1592,(R Z5157 u78 78),Z1592,Z1592⟩,⟨(R u113 Z2506 113),(R Z5753 u96 96),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3765,(R Z6950 u30 30),(R u65 Z233 65)⟩,⟨Z1101,(R Z4792 u84 84),(R Z7769 u30 30),Z1101⟩,⟨(R Z1889 u104 104),(R Z5271 u96 96),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u120 Z2666 120),Z6050,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z378 u16 16),Z4064,(R Z7184 u16 16),(R Z378 u16 16)⟩,⟨Z1212,Z4926,Z1212,Z1212⟩,⟨Z2067,(R Z5418 u87 87),Z2067,Z2067⟩,⟨(R u124 Z2988 124),Z6338,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4254 u84 84),(R Z7341 u16 16),(R (R Z590 u16 16) u28 28)⟩,⟨(R u92 Z1388 92),(R Z5062 u78 78),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u107 Z2275 107),(R Z5567 u87 87),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3375,(R Z6632 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3632,(R Z6833 u104 104),(R u1 Z89 1)⟩,⟨(R Z930 u84 84),Z4632,(R Z7572 u104 104),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5194 u84 84) u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2522,Z5791,Z2522,Z2522⟩⟩,⟨⟨Z273,Z3847,(R Z7004 u30 30),Z273⟩,⟨Z1130,(R Z4828 u96 96),(R Z7797 u104 104),Z1130⟩,⟨Z1955,(R Z5316 u84 84),Z1955,Z1955⟩,⟨Z2731,Z6120,Z2731,Z2731⟩⟩,⟨⟨(R Z405 u104 104),Z4096,(R Z7229 u30 30),(R Z405 u104 104)⟩,⟨Z1280,Z4960,Z1280,Z1280⟩,⟨Z2180,Z5449,Z2180,Z2180⟩,⟨(R u124 Z3092 124),(R Z6416 u30 30),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u45 Z622 45),Z4338,(R Z7393 u16 16),(R u45 Z622 45)⟩,⟨Z1466,(R (R Z5083 u78 78) u84 84),Z1466,Z1466⟩,⟨(R u109 Z2317 109),(R Z5611 u96 96),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3433,(R Z6725 u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z159,Z3677,(R Z6871 u104 104),Z159⟩,⟨(R Z986 u84 84),(R Z4741 u96 96),Z7625,(R Z986 u84 84)⟩,⟨Z1781,Z5221,Z1781,Z1781⟩,⟨(R u113 Z2554 113),Z5956,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z316,Z3885,(R (R Z7062 u16 16) u104 104),Z316⟩,⟨Z1146,(R Z4861 u96 96),Z1146,Z1146⟩,⟨Z1989,(R (R Z5342 u84 84) u96 96),Z1989,Z1989⟩,⟨(R Z2811 u56 56),Z6216,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨Z478,(R (R Z4149 u78 78) u96 96),(R Z7295 u16 16),Z478⟩,⟨Z1316,Z4991,Z1316,Z1316⟩,⟨(R u43 Z2222 43),Z5489,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u64 (R u62 Z3169 62) 64),(R Z6458 u30 30),(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩,⟨⟨Z724,(R Z4430 u96 96),Z7426,Z724⟩,⟨Z1514,(R (R Z5110 u78 78) u87 87),Z1514,Z1514⟩,⟨(R u62 (R u45 Z2335 45) 62),Z5658,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3467,Z6752,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3542,Z6781,(R u65 Z29 65)⟩,⟨Z812,Z4520,Z7481,Z812⟩,⟨Z1580,(R Z5139 u78 78),Z1580,Z1580⟩,⟨Z2474,(R Z5710 u96 96),Z2474,Z2474⟩⟩,⟨⟨Z194,Z3735,(R Z6925 u16 16),Z194⟩,⟨Z1068,Z4773,(R Z7673 u104 104),Z1068⟩,⟨Z1866,Z5253,Z1866,Z1866⟩,⟨(R u113 Z2617 113),Z6010,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z356,Z4024,(R Z7146 u104 104),Z356⟩,⟨Z1167,(R Z4910 u78 78),Z1167,Z1167⟩,⟨(R Z2046 u104 104),(R Z5382 u84 84),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨(R u113 Z2924 113),(R Z6286 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z547 107),Z4208,(R Z7321 u16 16),(R u107 Z547 107)⟩,⟨Z1350,Z5035,Z1350,Z1350⟩,⟨(R u43 Z2243 43),(R (R Z5544 u87 87) u96 96),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3322,(R Z6584 u30 30),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3589,Z6804,(R u65 Z62 65)⟩,⟨Z883,(R Z4572 u96 96),(R Z7534 u30 30),Z883⟩,⟨Z1617,(R Z5164 u78 78),Z1617,Z1617⟩,⟨(R u113 Z2510 113),(R Z5760 u96 96),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z247,Z3799,Z6966,Z247⟩,⟨Z1108,(R Z4799 u87 87),(R Z7774 u30 30),Z1108⟩,⟨(R u109 Z1918 109),Z5284,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2688 49),(R Z6068 u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z382,Z4074,(R Z7193 u30 30),Z382⟩,⟨Z1222,Z4931,Z1222,Z1222⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5423 u87 87),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u43 Z3018 43),(R Z6365 u30 30),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z596,(R (R Z4276 u84 84) u96 96),(R (R Z7362 u16 16) u30 30),Z596⟩,⟨(R u92 Z1392 92),(R Z5066 u78 78),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u45 Z2299 45),(R Z5580 u87 87),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3385,Z6676,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3639,(R Z6849 u30 30),(R u65 Z116 65)⟩,⟨Z934,Z4672,(R Z7579 u30 30),Z934⟩,⟨Z1742,(R Z5199 u84 84),Z1742,Z1742⟩,⟨(R u49 Z2526 49),Z5806,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z292,Z3866,(R Z7010 u104 104),Z292⟩,⟨Z1134,Z4833,(R Z7835 u104 104),Z1134⟩,⟨Z1962,(R Z5320 u84 84),Z1962,Z1962⟩,⟨(R u120 Z2763 120),(R Z6136 u30 30),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4120,Z7244,(R u65 Z440 65)⟩,⟨Z1287,(R Z4968 u87 87),Z1287,Z1287⟩,⟨Z2200,Z5463,Z2200,Z2200⟩,⟨(R (R u124 Z3099 124) u128 128),Z6424,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4376 u87 87),(R Z7402 u30 30),(R u109 Z657 109)⟩,⟨Z1493,(R Z5091 u78 78),Z1493,Z1493⟩,⟨(R u109 Z2323 109),Z5619,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3439,Z6734,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z163,Z3684,(R Z6885 u16 16),Z163⟩,⟨Z993,(R Z4751 u78 78),Z7638,Z993⟩,⟨Z1807,(R (R Z5225 u87 87) u96 96),Z1807,Z1807⟩,⟨(R u113 Z2558 113),(R Z5966 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z323,Z3976,(R Z7073 u30 30),Z323⟩,⟨Z1151,Z4868,Z1151,Z1151⟩,⟨(R Z1993 u104 104),(R Z5346 u84 84),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨(R u120 Z2818 120),(R Z6235 u16 16),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z489,(R Z4154 u78 78),(R (R Z7301 u16 16) u104 104),Z489⟩,⟨(R (R Z1330 u28 28) u30 30),Z5001,(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u107 Z2226 107),(R Z5510 u87 87),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3237,Z6468,Z3237,Z3237⟩⟩,⟨⟨(R Z748 u16 16),Z4452,Z7431,(R Z748 u16 16)⟩,⟨Z1518,(R (R Z5117 u78 78) u96 96),Z1518,Z1518⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z5665 u96 96),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3493,Z6757,Z3493,Z3493⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38746 ok38746)
