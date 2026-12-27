import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s17968 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1008911876090232878) (lf 90119) (lf 90119)) (node (lf 7583834161) (lf 11140562982) (lf 7583834161) (lf 7583834161)) (lf 15101272273) (lf 1080963977066709046)) (node (node (lf 11476770955) (lf 9371846814931498893376) (lf 11476770955) (lf 11476770955)) (lf 69823216607263) (lf 110620845065368920025317422) (lf 1080947480969199640)) (node (node (lf 10330573011789929414664) (lf 9372063014101892137072) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 13893197963) (lf 3178765) (lf 109955994992670)) (node (node (lf 128104984289447) (lf 13959757832) (lf 128104984289447) (lf 128104984289447)) (lf 974919) (lf 3490145) (lf 8265042157312772997160))) (node (node (node (lf 2483101701) (lf 1117005965339246638) (lf 2483101701) (lf 2483101701)) (node (lf 417813) (lf 12751192124) (lf 417813) (lf 417813)) (lf 7449927719) (lf 954876383787122766)) (node (node (lf 918828891447050372) (lf 8855446067257749012544) (lf 918828891447050372) (lf 918828891447050372)) (lf 1613893) (lf 202317723713584) (lf 8855301930079440338968)) (node (node (lf 1581209) (lf 950363984509779982) (lf 1581209) (lf 1581209)) (lf 1695823) (lf 3473695) (lf 918839882200645662)) (node (node (lf 1417261) (lf 6567833600744187363340) (lf 1417261) (lf 1417261)) (lf 9076798002143725928598) (lf 3424633) (lf 1116987273641312300))) (node (node (node (lf 2617368583) (lf 9150449851752004452406) (lf 2617368583) (lf 2617368583)) (lf 532535) (lf 108807456308923179341512744) (lf 927825091356770328)) (node (node (lf 1225005487863463944) (lf 8855446071655795523656) (lf 1225005487863463944) (lf 1225005487863463944)) (lf 15503843527) (lf 2023543) (lf 7822347312344609701912)) (node (node (lf 94569074278532) (lf 14966636582) (lf 94569074278532) (lf 94569074278532)) (lf 8781650092016033906830) (lf 3211577) (lf 1008919572671741982)) (node (node (lf 97318390243469) (lf 936853185627668494) (lf 97318390243469) (lf 97318390243469)) (lf 16711950553) (lf 864780748853870616) (lf 7822320301741961707564))) (node (node (node (lf 92919001325703) (lf 8265096208204882935862) (lf 92919001325703) (lf 92919001325703)) (lf 12819259563) (lf 1925291) (lf 6715389545532692463640)) (node (node (lf 14295441557) (lf 9372062994310682837068) (lf 14295441557) (lf 14295441557)) (lf 128106595131529) (lf 136905708339416) (lf 900812289282998302)) (node (node (lf 22542605918217) (lf 778300) (lf 22542605918217) (lf 22542605918217)) (lf 1728707) (lf 3408207) (lf 9150359772062875484200)) (node (node (lf 34637770711055) (lf 13959856148) (lf 34637770711055) (lf 34637770711055)) (lf 6510321749) (lf 864785697394393132) (lf 9371954890327439704108)))) (node (node (node (node (lf 1204357) (lf 927851479636181038) (lf 1204357) (lf 1204357)) (node (lf 132504104607913) (lf 11408998442) (lf 132504104607913) (lf 132504104607913)) (lf 1990887) (lf 927848738507571264)) (node (node (lf 13624500363) (lf 8855355995265201438784) (lf 13624500363) (lf 13624500363)) (lf 17114325175) (lf 140203907735783) (lf 7379517368183718068248)) (node (node (lf 14563877013) (lf 14161084424) (lf 14563877013) (lf 14563877013)) (lf 1495245658989871172) (lf 3440913) (lf 136347495284766)) (node (node (lf 1044931881915957412) (lf 6493920523659648335884) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 1777875) (lf 3211625) (lf 9150512894450206359592))) (node (node (node (lf 9463472261) (lf 1144030862041055278) (lf 9463472261) (lf 9463472261)) (node (lf 303125) (lf 15972810812) (lf 303125) (lf 303125)) (lf 15638257831) (lf 1144027568137027662)) (node (node (lf 3154370575) (lf 9372026958916594040896) (lf 3154370575) (lf 3154370575)) (lf 97926681115941660810297348) (lf 16175194289) (lf 7600959361861928157208)) (node (node (lf 303139) (lf 1004396186398179364) (lf 303139) (lf 303139)) (lf 12322920488879339913230) (lf 3195173) (lf 1080969471201902622)) (node (node (lf 33538124898341) (lf 936856484028383244) (lf 33538124898341) (lf 33538124898341)) (lf 8120901717) (lf 3416479) (lf 8264961094718503436332))) (node (node (node (lf 11208302727) (lf 9150485880549023481910) (lf 11208302727) (lf 11208302727)) (lf 4362526745) (lf 136904835915945) (lf 1116976278524903448)) (node (node (lf 149536802701320) (lf 9372026963314640552008) (lf 149536802701320) (lf 149536802701320)) (lf 57729259987013) (lf 16712130803) (lf 8855392002071987912728)) (node (node (lf 88859811084653856798556166) (lf 14161362986) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 123709085573321) (lf 3506497) (lf 1117009263874179102)) (node (node (lf 792728653582860428) (lf 107761669537806) (lf 792728653582860428) (lf 792728653582860428)) (lf 761931) (lf 1080953530968047640) (lf 9371846803936382615596))) (node (node (node (lf 110511187370117) (lf 8855446061760190873654) (lf 110511187370117) (lf 110511187370117)) (lf 1458346) (lf 1974507) (lf 7822194189957278826520)) (node (node (lf 1237015) (lf 8855446074954330406990) (lf 1237015) (lf 1237015)) (lf 7969930299079227113608) (lf 14093884496544365527102) (lf 94561087356958)) (node (node (lf 7046766631) (lf 1728720) (lf 7046766631) (lf 7046766631)) (lf 12544200349672429731908) (lf 3539279) (lf 954855485616799784)) (node (node (lf 1450033) (lf 765702100633337892) (lf 1450033) (lf 1450033)) (lf 778319) (lf 1008900880973791267) (lf 864791188308672558)))) (node (node (node (node (lf 1204359) (lf 1117002666804314158) (lf 1204359) (lf 1204359)) (node (lf 131954281685160) (lf 11811651632) (lf 131954281685160) (lf 131954281685160)) (lf 1925283) (lf 1080971125838446656)) (node (node (lf 3020005381) (lf 8265069192104676802624) (lf 3020005381) (lf 3020005381)) (lf 4362575921) (lf 140203773452495) (lf 8855256894083166552088)) (node (node (lf 2080595979) (lf 950356287794053132) (lf 2080595979) (lf 2080595979)) (lf 114912724082829) (lf 3178773) (lf 918834384642424862)) (node (node (lf 1044931881915941000) (lf 936838891842076684) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 1777815) (lf 3342703) (lf 9150666016837537234984))) (node (node (node (lf 10000375941) (lf 1117024657037197358) (lf 10000375941) (lf 10000375941)) (node (lf 105015642841255) (lf 15570960488) (lf 105015642841255) (lf 105015642841255)) (lf 16577781927) (lf 1117024662070427760)) (node (node (lf 9597698182) (lf 8855355999663247949896) (lf 9597698182) (lf 9597698182)) (lf 7822338331541218279556) (lf 16174948529) (lf 9150485864056349065240)) (node (node (lf 1368227) (lf 122606552842276) (lf 1368227) (lf 1368227)) (lf 131405666967751) (lf 3211559) (lf 954873077803057182)) (node (node (lf 26941055082509) (lf 936839991487938574) (lf 26941055082509) (lf 26941055082509)) (lf 6510288921) (lf 3473791) (lf 7379562415175108132908))) (node (node (node (lf 13355835527) (lf 8265060179407863906358) (lf 13355835527) (lf 13355835527)) (lf 532505) (lf 132506789159081) (lf 7379454317788934766616)) (node (node (lf 945853788350218387) (lf 8265096220299510841420) (lf 945853788350218387) (lf 945853788350218387)) (lf 12101532535098123534344) (lf 17114783987) (lf 9150593950447406153752)) (node (node (lf 127005875298439) (lf 122607358148656) (lf 127005875298439) (lf 127005875298439)) (lf 132506252353737) (lf 3342661) (lf 1144037459110920222)) (node (node (lf 26941189316623) (lf 127552879132686) (lf 26941189316623) (lf 26941189316623)) (lf 1007699) (lf 13086605342) (lf 9371864818334892130348))) (node (node (node (lf 900812293645844612) (lf 9372026953419035902006) (lf 900812293645844612) (lf 900812293645844612)) (lf 35738356211743) (lf 1974445) (lf 9371720692151699734552)) (node (node (lf 2080563207) (lf 9372062995410194464846) (lf 2080563207) (lf 2080563207)) (lf 8560262142083443753096) (lf 140204243271902) (lf 927836086473162782)) (node (node (lf 2751766537) (lf 15973736558) (lf 2751766537) (lf 2751766537)) (lf 12544200348022960848916) (lf 3473749) (lf 1144006672784932904)) (node (node (lf 4362477615) (lf 96768029491236) (lf 4362477615) (lf 4362477615)) (lf 1827023) (lf 1080958479508570156) (lf 1008906378532012078)))) (node (node (node (node (lf 1597579) (lf 1008918473160097838) (lf 1597579) (lf 1597579)) (node (lf 16308953267) (lf 13960085552) (lf 16308953267) (lf 16308953267)) (lf 6778560549) (lf 1008916278633300040)) (node (node (lf 13758472331) (lf 8265096213702441074752) (lf 13758472331) (lf 13758472331)) (lf 565315) (lf 1144046262788341966) (lf 7527136356769936703512)) (node (node (lf 10551960982613777399830) (lf 14161117196) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 114912724033677) (lf 3473689) (lf 1080963973643681822)) (node (node (lf 10994736874783047434250) (lf 6567806579146423091212) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 1827015) (lf 3506545) (lf 864785690750468140))) (node (node (node (lf 13221666949) (lf 7527136373262611120182) (lf 13221666949) (lf 13221666949)) (lf 855784546461073558) (lf 66528037642313) (lf 819738698689265688)) (node (node (lf 1006739465) (lf 9150512912042392404040) (lf 1006739465) (lf 1006739465)) (lf 5302198343) (lf 2040051) (lf 8265060162915189489688)) (node (node (lf 88255274378863047984037892) (lf 14161313828) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 131405532717199) (lf 3244331) (lf 1144024264971190302)) (node (node (lf 97318390292621) (lf 8781442890692871716878) (lf 97318390292621) (lf 97318390292621)) (lf 14564368585) (lf 107212584501272) (lf 8265006130714777223212))) (node (node (node (lf 1122313) (lf 7822347328837284118582) (lf 1122313) (lf 1122313)) (lf 991257) (lf 7449960491) (lf 8264898033328603856920)) (node (node (lf 10268876947) (lf 8855446073854818779212) (lf 10268876947) (lf 10268876947)) (lf 119311039013061) (lf 16577781943) (lf 9372062965723380514840)) (node (node (lf 1035927981061849222) (lf 14966718512) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1080987069898670280) (lf 3457353) (lf 6715389554328785485864)) (node (node (lf 61026049810471) (lf 96766955749396) (lf 61026049810471) (lf 61026049810471)) (lf 1007643) (lf 774711505823563816) (lf 9150539918246993887276))) (node (node (node (lf 1006739467) (lf 7822320312737077985344) (lf 1006739467) (lf 1006739467)) (lf 69823350956063) (lf 69826572574799) (lf 918817891967942680)) (node (node (lf 12282175639) (lf 9372062998708729348180) (lf 12282175639) (lf 12282175639)) (lf 13893214411) (lf 3162371) (lf 1116987273641295902)) (node (node (lf 7046832169) (lf 90169080578056) (lf 7046832169) (lf 7046832169)) (lf 729159) (lf 3375457) (lf 8265006128515753967656)) (node (node (lf 4362477613) (lf 13959987236) (lf 4362477613) (lf 4362477613)) (lf 1585320401457348696) (lf 107215269134382) (lf 900825483422728238))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1080969471201902638) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 91882494649641645491191848) (lf 6567833617236861780010) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (lf 123709958062288) (lf 1080971125167358006)) (node (node (lf 13624254603) (lf 7600977398250670227520) (lf 13624254603) (lf 13624254603)) (lf 12953575607) (lf 110621361578709332567638062) (lf 1116976278525034520)) (node (node (lf 10268893333) (lf 1004392885984198664) (lf 10268893333) (lf 10268893333)) (lf 15772246155) (lf 3244301) (lf 116553870065694)) (node (node (lf 97318121808009) (lf 127552476479496) (lf 97318121808009) (lf 97318121808009)) (lf 581655) (lf 3514795) (lf 8855337967672552390696))) (node (node (node (lf 2483134469) (lf 1144027563506122798) (lf 2483134469) (lf 2483134469)) (node (lf 4094058517) (lf 13153894460) (lf 4094058517) (lf 4094058517)) (lf 16040927463) (lf 1008919579315667022)) (node (node (lf 1171471) (lf 9150593972437638709312) (lf 1171471) (lf 1171471)) (lf 46734412161093) (lf 1657386792662138928) (lf 9150449835259330035736)) (node (node (lf 1843353) (lf 14161133582) (lf 1843353) (lf 1843353)) (lf 12322920488879339946054) (lf 3490079) (lf 927847081589604382)) (node (node (lf 26941055131685) (lf 792710504258076684) (lf 26941055131685) (lf 26941055131685)) (lf 1777753) (lf 3449251) (lf 7084369473998944649260))) (node (node (node (lf 2617434119) (lf 9371810780636921724982) (lf 2617434119) (lf 2617434119)) (lf 450601) (lf 136905372803303) (lf 954846689523646488)) (node (node (lf 149534520999944) (lf 9150593976835685220424) (lf 149534520999944) (lf 149534520999944)) (lf 13893165191) (lf 8523817079) (lf 9150512885654113337368)) (node (node (lf 30239724216359) (lf 1004399485335765034) (lf 30239724216359) (lf 30239724216359)) (lf 114912858317001) (lf 3350935) (lf 1117005965339246622)) (node (node (lf 11879686309) (lf 8781505941087655018510) (lf 11879686309) (lf 11879686309)) (lf 16711885001) (lf 878307490654584856) (lf 8265042159511796252716))) (node (node (node (lf 110511187370119) (lf 8855392018564662329398) (lf 110511187370119) (lf 110511187370119)) (lf 12752142506) (lf 16040943819) (lf 7084324427007554584600)) (node (node (lf 117108257235077) (lf 8855392031758801862734) (lf 117108257235077) (lf 117108257235077)) (lf 119311039013001) (lf 2089087) (lf 927833887449874462)) (node (node (lf 57727112241189) (lf 1826876) (lf 57727112241189) (lf 57727112241189)) (lf 1990867) (lf 3440975) (lf 9371720700947792756776)) (node (node (lf 61026049777679) (lf 6494001601647080685604) (lf 61026049777679) (lf 61026049777679)) (lf 6510321741) (lf 878307491996762156) (lf 9150666019036560490540)))) (node (node (node (node (lf 1335429) (lf 954873077803057198) (lf 1335429) (lf 1335429)) (node (lf 105564995944616) (lf 13960036394) (lf 105564995944616) (lf 105564995944616)) (lf 1892547) (lf 1008911880586788928)) (node (node (lf 909820592747806859) (lf 9150503900445091135552) (lf 909820592747806859) (lf 909820592747806859)) (lf 139650863194294) (lf 132507192058063) (lf 7527091320773662916632)) (node (node (lf 14563877001) (lf 1004380791624548364) (lf 14563877001) (lf 14563877001)) (lf 12249052438445024641036) (lf 3457297) (lf 139646432821278)) (node (node (lf 8560081976655523119240) (lf 6272631652368769122316) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1827033) (lf 3228009) (lf 9371873823335123632168))) (node (node (node (lf 10000343173) (lf 1080987063388209198) (lf 10000343173) (lf 10000343173)) (node (lf 1499191) (lf 13960200254) (lf 1499191) (lf 1499191)) (lf 16577847527) (lf 1144030862041055267)) (node (node (lf 5301854223) (lf 9372062987713613070400) (lf 5301854223) (lf 5301854223)) (lf 117111747322053) (lf 132507191877809) (lf 7822320290746845429784)) (node (node (lf 319523) (lf 950356289404665892) (lf 319523) (lf 319523)) (lf 100949364644899552838074382) (lf 3309861) (lf 1116998268757737502)) (node (node (lf 24741897609229) (lf 1044949472155336716) (lf 24741897609229) (lf 24741897609229)) (lf 5973385241) (lf 3359103) (lf 8855256905078282829868))) (node (node (node (lf 13355786375) (lf 9371846809433940754486) (lf 13355786375) (lf 13355786375)) (lf 8120705079) (lf 128108608430249) (lf 1143997876691779608)) (node (node (lf 1543675923) (lf 9372062992111659581512) (lf 1543675923) (lf 1543675923)) (lf 57729259970569) (lf 17114800375) (lf 9150539907251877609496)) (node (node (lf 88859811120682653817520134) (lf 14966669354) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 132505178595529) (lf 3522881) (lf 1144030862041055262)) (node (node (lf 26941189349415) (lf 1044949472289554446) (lf 26941189349415) (lf 26941189349415)) (lf 1007709) (lf 1116982327987077144) (lf 7822338316140471222316))) (node (node (node (lf 110512261243017) (lf 9150593966940080570422) (lf 110512261243017) (lf 110512261243017)) (lf 4362575917) (lf 1925325) (lf 8264916047727113371672)) (node (node (lf 2080579607) (lf 9371954909019137376334) (lf 2080579607) (lf 2080579607)) (lf 8560226109437932765320) (lf 14093884494345342271550) (lf 819749693805658142)) (node (node (lf 3288670245) (lf 1827024) (lf 3288670245) (lf 3288670245)) (lf 102762089264516544363790356) (lf 3375445) (lf 1008898681950552104)) (node (node (lf 3288719405) (lf 93469494558756) (lf 3288719405) (lf 3288719405)) (lf 1040479) (lf 1008900885470511148) (lf 900819985864507438)))) (node (node (node (node (lf 1597575) (lf 1144024264971190318) (lf 1597575) (lf 1597575)) (node (lf 1080969475564863656) (lf 936853187909369904) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 1089999768120737954) (lf 1144019866924613667)) (node (node (lf 5167751181) (lf 8855365002464456196160) (lf 5167751181) (lf 5167751181)) (lf 1441187619047702576) (lf 1144046262788374758) (lf 9150404799263056248856)) (node (node (lf 1220749) (lf 1004399483322499084) (lf 1220749) (lf 1220749)) (lf 112713566560397) (lf 3375385) (lf 927841584031383582)) (node (node (lf 1400875) (lf 90169349013516) (lf 1400875) (lf 1400875)) (lf 1728711) (lf 3375473) (lf 9372026945722454507560))) (node (node (node (lf 11074117765) (lf 1144046255204073518) (lf 11074117765) (lf 11074117765)) (node (lf 105015642841239) (lf 15973613678) (lf 105015642841239) (lf 105015642841239)) (lf 15503777959) (lf 756688302966554648)) (node (node (lf 113259295359110) (lf 9150503904843137646664) (lf 113259295359110) (lf 113259295359110)) (lf 918844288368394372) (lf 132506789224625) (lf 9371846792941266337816)) (node (node (lf 1400995) (lf 116012436717604) (lf 1400995) (lf 1400995)) (lf 114912858267791) (lf 3227943) (lf 1008916274136809502)) (node (node (lf 33538393350157) (lf 936842190511226894) (lf 33538393350157) (lf 33538393350157)) (lf 8120901705) (lf 3506559) (lf 7527136367765052981292))) (node (node (node (lf 11208417415) (lf 8855355989767643299894) (lf 11208417415) (lf 11208417415)) (lf 991297) (lf 136904835670185) (lf 7527028270378879615000)) (node (node (lf 1220629) (lf 8855392030659290234956) (lf 1220629) (lf 1220629)) (lf 12101532535098123517960) (lf 16577880247) (lf 9371954879332323426328)) (node (node (lf 819747502366670982) (lf 116012436815920) (lf 819747502366670982) (lf 819747502366670982)) (lf 1008921229322191048) (lf 3375433) (lf 1117024657037197342)) (node (node (lf 61026184060967) (lf 936838892378947604) (lf 61026184060967) (lf 61026184060967)) (lf 679963) (lf 113262784528414) (lf 9150512896649229615148))) (node (node (node (lf 900812294652502150) (lf 9372062982216054931510) (lf 900812294652502150) (lf 900812294652502150)) (lf 69823350956087) (lf 1679533) (lf 819738698689396760)) (node (node (lf 3691241495) (lf 8855446078252865290324) (lf 3691241495) (lf 3691241495)) (lf 1663051) (lf 140204243140798) (lf 954857684640038942)) (node (node (lf 7046766629) (lf 936825697433911304) (lf 7046766629) (lf 7046766629)) (lf 14564368533) (lf 3359063) (lf 7084369471799921393704)) (node (node (lf 62126769446959) (lf 801730897652367396) (lf 62126769446959) (lf 62126769446959)) (lf 2089183) (lf 1080971124496269356) (lf 1080963973643681838)))) (node (node (node (node (lf 1597587) (lf 954876376337989678) (lf 1597587) (lf 1597587)) (node (lf 1089971177395601554) (lf 130853695766576) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 1892455) (lf 1117002669690388552)) (node (node (lf 11610988677) (lf 8855392024062220468288) (lf 11610988677) (lf 11610988677)) (lf 1614019) (lf 1974385) (lf 7600923333064909127704)) (node (node (lf 10551960982613777399822) (lf 14966423564) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 14027432077) (lf 3359007) (lf 1116992771199516702)) (node (node (lf 11611234443) (lf 765688906493804556) (lf 11611234443) (lf 11611234443)) (lf 1826967) (lf 3252619) (lf 927836086473179180))) (node (node (node (lf 13221798021) (lf 7822284278442500816950) (lf 13221798021) (lf 13221798021)) (lf 1107989974220161190) (lf 66528037642281) (lf 864774695634059288)) (node (node (lf 3288457229) (lf 9371873840927309676616) (lf 3288457229) (lf 3288457229)) (lf 13893181639) (lf 1990869) (lf 8855355973274968883224)) (node (node (lf 774711505958748292) (lf 14966620196) (lf 774711505958748292) (lf 774711505958748292)) (lf 8781650092566125297862) (lf 3359023) (lf 954875276826345502)) (node (node (lf 11879686315) (lf 96766553096206) (lf 11879686315) (lf 11879686315)) (lf 16711885013) (lf 774708756306296856) (lf 8855301941074556616748))) (node (node (node (lf 2751668233) (lf 8855364996966898057270) (lf 2751668233) (lf 2751668233)) (lf 8120705049) (lf 7181262891) (lf 9150341748868272947224)) (node (node (lf 117108257235091) (lf 9150593979034708475980) (lf 117108257235091) (lf 117108257235091)) (lf 128107132035269) (lf 9372063017957968363702) (lf 774711497837576222)) (node (node (lf 1384489) (lf 14966980668) (lf 1384489) (lf 1384489)) (lf 1080987069898653896) (lf 3391821) (lf 7084324435803647606824)) (node (node (lf 34637770743823) (lf 936846588960456724) (lf 34637770743823) (lf 34637770743823)) (lf 1827019) (lf 878296496611885096) (lf 9371900847131911159852))) (node (node (node (lf 2885787659) (lf 8265042170506912530496) (lf 2885787659) (lf 2885787659)) (lf 34638307647519) (lf 69826572574767) (lf 927825091356901400)) (node (node (lf 12282159251) (lf 9150666047623862812768) (lf 12282159251) (lf 12282159251)) (lf 15772262603) (lf 3195139) (lf 1144008871808172062)) (node (node (lf 7046766601) (lf 936845488643506184) (lf 7046766601) (lf 7046766601)) (lf 974937) (lf 3408225) (lf 8855301938875533361192)) (node (node (lf 7583703085) (lf 127554355527716) (lf 7583703085) (lf 7583703085)) (lf 1585320401457348696) (lf 113262784528430) (lf 918839882200645678))))) (node (node (node (node (node (lf 1106053) (lf 1116998268757737518) (lf 1106053) (lf 1106053)) (node (lf 106114751766697) (lf 792726996932493354) (lf 106114751766697) (lf 106114751766697)) (lf 876647) (lf 900825489529700416)) (node (node (lf 11476787339) (lf 7822338327135587500096) (lf 11476787339) (lf 11476787339)) (lf 17114341567) (lf 110621361578709332299202606) (lf 1143997876691910680)) (node (node (lf 10268893321) (lf 1004399483054063624) (lf 10268893321) (lf 10268893321)) (lf 8634004080183119200394) (lf 3293453) (lf 123151745138718)) (node (node (lf 128104984289445) (lf 130851011411976) (lf 128104984289445) (lf 128104984289445)) (lf 974871) (lf 3539297) (lf 7822338313941447966760))) (node (node (node (lf 4630618117) (lf 1008922871206674478) (lf 4630618117) (lf 4630618117)) (node (lf 499749) (lf 1703996) (lf 499749) (lf 499749)) (lf 16577798375) (lf 1080977173353726030)) (node (node (lf 2080497675) (lf 9371954901322555981888) (lf 2080497675) (lf 2080497675)) (lf 46734143692805) (lf 202317723664432) (lf 9371810764144247308312)) (node (node (lf 1843393) (lf 14966439950) (lf 1843393) (lf 1843393)) (lf 12322848423038629232654) (lf 3522847) (lf 954868679756480542)) (node (node (lf 33538393350187) (lf 96766418878476) (lf 33538393350187) (lf 33538393350187)) (lf 6510288981) (lf 3187075) (lf 7379517379178834346028))) (node (node (node (lf 9597689991) (lf 7600959378354602573878) (lf 9597689991) (lf 9597689991)) (lf 450585) (lf 132506789404841) (lf 1008889885857398808)) (node (node (lf 149536802717708) (lf 9371954905720602493000) (lf 149536802717708) (lf 149536802717708)) (lf 15503777927) (lf 8121147447) (lf 9371873814539030609944)) (node (node (lf 88858040197222780681601030) (lf 122606955495466) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 123709085573325) (lf 3375425) (lf 1008922871206674462)) (node (node (lf 11879686285) (lf 104463134605326) (lf 11879686285) (lf 11879686285)) (lf 14564270233) (lf 900809545872900120) (lf 8855337969871575646252))) (node (node (node (lf 110512261111943) (lf 9150539923744552026166) (lf 110512261111943) (lf 110512261111943)) (lf 1556658) (lf 16040943787) (lf 7379472332187444281368)) (node (node (lf 14295408773) (lf 9150539936938691559502) (lf 14295408773) (lf 14295408773)) (lf 128107132035209) (lf 14093884496544902529118) (lf 1008898681950502942)) (node (node (lf 3288670247) (lf 14161576004) (lf 3288670247) (lf 3288670247)) (lf 1728659) (lf 3457359) (lf 864783491727212584)) (node (node (lf 61027123585039) (lf 8560036937906308562980) (lf 61027123585039) (lf 61027123585039)) (lf 6241820749) (lf 954857689941966892) (lf 9372026947921477763116)))) (node (node (node (node (lf 1597573) (lf 1008916274136809518) (lf 1597573) (lf 1597573)) (node (lf 131953275011240) (lf 97868346441776) (lf 131953275011240) (lf 131953275011240)) (lf 1892515) (lf 1008913531800387648)) (node (node (lf 1155085) (lf 9371864829330008408128) (lf 1155085) (lf 1155085)) (lf 1581121) (lf 140203907735759) (lf 7600878297068635340824)) (node (node (lf 972861642219094152) (lf 950349690724188172) (lf 972861642219094152) (lf 972861642219094152)) (lf 1495245658989871116) (lf 3522833) (lf 864791188308672542)) (node (node (lf 1044928033423917192) (lf 6493992581253686394892) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1777863) (lf 3342697) (lf 8855446054063609479208))) (node (node (node (lf 11074084997) (lf 1117015860944044078) (lf 11074084997) (lf 11074084997)) (node (lf 3691405351) (lf 13960249412) (lf 3691405351) (lf 3691405351)) (lf 16040911047) (lf 1144030862041055299)) (node (node (lf 5301985295) (lf 7600977402648716738632) (lf 5301985295) (lf 5301985295)) (lf 117111478853765) (lf 16175145169) (lf 8265042148516679974936)) (node (node (lf 352291) (lf 1004399484933111844) (lf 352291) (lf 352291)) (lf 131405666967755) (lf 3326245) (lf 1144019866924613662)) (node (node (lf 33538124898317) (lf 13959790604) (lf 33538124898317) (lf 33538124898317)) (lf 6510288969) (lf 3383707) (lf 9150404810258172526636))) (node (node (node (lf 10134610055) (lf 7600977392753112088630) (lf 10134610055) (lf 10134610055)) (lf 8120623129) (lf 136905372803273) (lf 6346436649659320827928)) (node (node (lf 82814444134824463330082835) (lf 7822347340931912024140) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12101532535098123534404) (lf 16712130791) (lf 9371900836136794882072)) (node (node (lf 100616656707719) (lf 950357389721616432) (lf 100616656707719) (lf 100616656707719)) (lf 132506252353743) (lf 3547567) (lf 1080987063388209182)) (node (node (lf 26941189349391) (lf 1071971070053826574) (lf 26941189349391) (lf 26941189349391)) (lf 761883) (lf 1144003925751349272) (lf 8265060173910305767468))) (node (node (node (lf 756688309476966532) (lf 9371954895824997842998) (lf 756688309476966532) (lf 756688309476966532)) (lf 1564735) (lf 1925293) (lf 8855211858086892765208)) (node (node (lf 3691192343) (lf 9150666037728258162766) (lf 3691192343) (lf 3691192343)) (lf 8560262138234951729288) (lf 115457101795695841518534718) (lf 864785690750451742)) (node (node (lf 26940786647049) (lf 15571083368) (lf 26940786647049) (lf 26940786647049)) (lf 12544200349672429731860) (lf 3391829) (lf 1080956277062221864)) (node (node (lf 35737416622121) (lf 792723698397610020) (lf 35737416622121) (lf 35737416622121)) (lf 778271) (lf 1008900880973979692) (lf 918834384642424878)))) (node (node (node (node (lf 1204363) (lf 927853678659469358) (lf 1204363) (lf 1204363)) (node (lf 1466419) (lf 107763951239216) (lf 1466419) (lf 1466419)) (lf 7047258181) (lf 1144019869408149568)) (node (node (lf 9887797121270128132100) (lf 9150512907644345892928) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 12953575601) (lf 1080995317913796814) (lf 9371765728147973521432)) (node (node (lf 1212556) (lf 116007872462860) (lf 1212556) (lf 1212556)) (lf 13758980237) (lf 3408153) (lf 954863182198259742)) (node (node (lf 10994466657705893576714) (lf 936839991353720844) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 2023635) (lf 3457393) (lf 9372062974519473537064))) (node (node (node (lf 13221601413) (lf 1144050653250650158) (lf 13221601413) (lf 13221601413)) (lf 135802505322675) (lf 9076870068535266164902) (lf 774702701744472088)) (node (node (lf 13825597578) (lf 9371864833728054919240) (lf 13825597578) (lf 13825597578)) (lf 954875284410613892) (lf 2023667) (lf 7600977376260437671960)) (node (node (lf 1466531) (lf 122609506484260) (lf 1466531) (lf 1466531)) (lf 131405666967695) (lf 3162411) (lf 1080973869248479262)) (node (node (lf 33538124849165) (lf 792711603769704462) (lf 33538124849165) (lf 33538124849165)) (lf 5973286937) (lf 3539327) (lf 7600923344060025405484))) (node (node (node (lf 13356032135) (lf 9150503894947532996662) (lf 13356032135) (lf 13356032135)) (lf 335897) (lf 1117024664621465800) (lf 7600815246673852039192)) (node (node (lf 5704458261) (lf 9150539935839179931724) (lf 5704458261) (lf 5704458261)) (lf 114912455614661) (lf 17114783975) (lf 9150666008041444212760)) (node (node (lf 1035927981128999074) (lf 1044957720908464176) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 1080978823360118984) (lf 3408201) (lf 1144050653250650142)) (node (node (lf 61026184060943) (lf 90169885884436) (lf 61026184060943) (lf 61026184060943)) (lf 1007691) (lf 136350381572126) (lf 8265096202707324796972))) (node (node (node (lf 900812294652502148) (lf 7527172407557188288576) (lf 900812294652502148) (lf 900812294652502148)) (lf 35738356146207) (lf 131957100478636) (lf 864774695634190360)) (node (node (lf 10268893331) (lf 9150666041026793046100) (lf 10268893331) (lf 10268893331)) (lf 5302231115) (lf 140203706269886) (lf 1008900880973791262)) (node (node (lf 57727112224777) (lf 6493893499862860808200) (lf 57727112224777) (lf 57727112224777)) (lf 14295802005) (lf 3424599) (lf 7379562412976084877352)) (node (node (lf 7583703087) (lf 936846590034198564) (lf 7583703087) (lf 7583703087)) (lf 1843297) (lf 1116987276527599660) (lf 1116992771199516718)))) (node (node (node (node (lf 7158066364012550996100) (lf 1008919572671741998) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 499763) (lf 11945869362) (lf 499763) (lf 499763)) (lf 7449944167) (lf 954875282128011340)) (node (node (lf 13758472325) (lf 9150539929242110165056) (lf 13758472325) (lf 13758472325)) (lf 1630403) (lf 62129856913457) (lf 7822284261949826400280)) (node (node (lf 10551960982613777367054) (lf 1004392886386851854) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 13758931085) (lf 3408159) (lf 1144014369366392862)) (node (node (lf 15772000427) (lf 936842190377009164) (lf 15772000427) (lf 15772000427)) (lf 1630359) (lf 3375481) (lf 954857684640055340))) (node (node (node (lf 1105927) (lf 8265006136212335362102) (lf 1105927) (lf 1105927)) (lf 1107986125593821334) (lf 108807751488355205487820872) (lf 900803493189894168)) (node (node (lf 3288457225) (lf 9150539933640156676168) (lf 3288457225) (lf 3288457225)) (lf 15503794375) (lf 2040021) (lf 9150503878454858579992)) (node (node (lf 94569275629730) (lf 1004399485067329574) (lf 94569275629730) (lf 94569275629730)) (lf 8191291231262545068174) (lf 3457327) (lf 1008918473160097822)) (node (node (lf 11611234469) (lf 114358739238926) (lf 11611234469) (lf 11611234469)) (lf 14564368537) (lf 878296495538143256) (lf 9150449846254446313516))) (node (node (node (lf 4899151881) (lf 9150512902146787754038) (lf 4899151881) (lf 4899151881)) (lf 8120508441) (lf 1958123) (lf 9371702677753190219800)) (node (node (lf 14295408787) (lf 9371954907919625748556) (lf 14295408787) (lf 14295408787)) (lf 114912455598217) (lf 2039929) (lf 92362064068638)) (node (node (lf 26940786663461) (lf 679996) (lf 26940786663461) (lf 26940786663461)) (lf 696403) (lf 3457357) (lf 7822194198753371848744)) (node (node (lf 61027123585067) (lf 97866467393556) (lf 61027123585067) (lf 61027123585067)) (lf 1728715) (lf 819749701120606252) (lf 8855446056262632734764))) (node (node (node (lf 2885804043) (lf 8855337980866691924032) (lf 2885804043) (lf 2885804043)) (lf 69823216672815) (lf 62129856700463) (lf 954846689523777560)) (node (node (lf 12282159239) (lf 9372026976508780085344) (lf 12282159239) (lf 12282159239)) (lf 13758980235) (lf 3252619) (lf 100059182383134)) (node (node (lf 92919941079177) (lf 96766150443016) (lf 92919941079177) (lf 92919941079177)) (lf 729111) (lf 3440993) (lf 9150449844055423057960)) (node (node (lf 4362477609) (lf 8560081975002093977638) (lf 4362477609) (lf 4362477609)) (lf 193520556818524) (lf 131954482479150) (lf 927847081589604398))))) (node (node (node (node (node (lf 1138821) (lf 1144019866924613678) (lf 1138821) (lf 1138821)) (node (lf 132504104607917) (lf 96768432144426) (lf 132504104607917) (lf 132504104607917)) (lf 1925351) (lf 918839888039215168)) (node (node (lf 13624270987) (lf 8265060184905422045248) (lf 13624270987) (lf 13624270987)) (lf 140200686117047) (lf 140203907735787) (lf 7084369463003828371480)) (node (node (lf 10268876937) (lf 1044957718224109576) (lf 10268876937) (lf 10268876937)) (lf 1679437) (lf 3375377) (lf 131948911902750)) (node (node (lf 128104984289417) (lf 6272559594774731063308) (lf 128104984289417) (lf 128104984289417)) (lf 103367511432038938879508502) (lf 3178857) (lf 8855364989270316662824))) (node (node (node (lf 4630814725) (lf 1117009263874179118) (lf 4630814725) (lf 4630814725)) (node (lf 499733) (lf 15570108476) (lf 499733) (lf 499733)) (lf 15638257863) (lf 1117005970372755534)) (node (node (lf 2080497671) (lf 9150666030031676768320) (lf 2080497671) (lf 2080497671)) (lf 97926681079912863791333380) (lf 16175194321) (lf 7527172385566955733016)) (node (node (lf 15033958552) (lf 1004393987374891044) (lf 15033958552) (lf 15033958552)) (lf 12322920488879339945998) (lf 3178789) (lf 1008911876090232862)) (node (node (lf 26941055131661) (lf 9395732492) (lf 26941055131661) (lf 26941055131661)) (lf 5973385289) (lf 3219847) (lf 7822239236948668891180))) (node (node (node (lf 10134560903) (lf 8265042165009354391606) (lf 10134560903) (lf 10134560903)) (lf 991287) (lf 136904835915977) (lf 1080947480969068568)) (node (node (lf 149536802717704) (lf 9150666034429723279432) (lf 149536802717704) (lf 149536802717704)) (lf 1646665) (lf 8523800631) (lf 8265096191712208519192)) (node (node (lf 88859811120685952419553314) (lf 122609506533418) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 132505178595533) (lf 3473729) (lf 1080980466318344222)) (node (node (lf 11611185293) (lf 936856484162600974) (lf 11611185293) (lf 11611185293)) (lf 16711884953) (lf 927848735823216664) (lf 9150485875051465343020))) (node (node (node (lf 92919001325701) (lf 9371900852629469298742) (lf 92919001325701) (lf 92919001325701)) (lf 1556650) (lf 15772246187) (lf 7527046284777389129752)) (node (node (lf 954846693886673028) (lf 9371900865823608832078) (lf 954846693886673028) (lf 954846693886673028)) (lf 8560262142083443769540) (lf 14093884496544902398014) (lf 1116985074618007582)) (node (node (lf 2751782921) (lf 14966882372) (lf 2751782921) (lf 2751782921)) (lf 1744981) (lf 3490127) (lf 927833887449923624)) (node (node (lf 91277957943850287122169870) (lf 6494019616045590200356) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 794719) (lf 954870334929666092) (lf 9372062976718496792620)))) (node (node (node (node (lf 1138823) (lf 1080973869248479278) (lf 1138823) (lf 1138823)) (node (lf 131954281685164) (lf 114361020940336) (lf 131954281685164) (lf 131954281685164)) (lf 1990891) (lf 1080969474624847936)) (node (node (lf 5167489035) (lf 7822347334334842257472) (lf 5167489035) (lf 5167489035)) (lf 4362592317) (lf 140203773485263) (lf 8264961083723387158552)) (node (node (lf 2080595987) (lf 1004392886252634124) (lf 2080595987) (lf 2080595987)) (lf 14027432139) (lf 3358995) (lf 900819985864507422)) (node (node (lf 1044931881915957384) (lf 738667308729532428) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 2023641) (lf 3162479) (lf 9371954888128416448552))) (node (node (node (lf 13221568645) (lf 1144037459110920238) (lf 13221568645) (lf 13221568645)) (node (lf 4228309031) (lf 127556503011396) (lf 4228309031) (lf 4228309031)) (lf 16040911015) (lf 1080987066810892384)) (node (node (lf 43433863667727) (lf 7822338331533634011208) (lf 43433863667727) (lf 43433863667727)) (lf 954875284611965122) (lf 16175145137) (lf 8855337958876459368472)) (node (node (lf 1351843) (lf 116009483075620) (lf 1351843) (lf 1351843)) (lf 114912858300559) (lf 3162407) (lf 927851479636181022)) (node (node (lf 33538393350181) (lf 936838891976294414) (lf 33538393350181) (lf 33538393350181)) (lf 8120967257) (lf 3441023) (lf 9371765739143089799212))) (node (node (node (lf 11208351879) (lf 7822338321638029361206) (lf 11208351879) (lf 11208351879)) (lf 532521) (lf 136905372803241) (lf 756688303369289752)) (node (node (lf 12013707411) (lf 8265069198701746569292) (lf 12013707411) (lf 12013707411)) (lf 12101460469257547055112) (lf 16712130743) (lf 8855446045267516456984)) (node (node (lf 127005875314855) (lf 116010288382000) (lf 127005875314855) (lf 127005875314855)) (lf 123709085556937) (lf 3227973) (lf 1117015860944044062)) (node (node (lf 61026184060971) (lf 13959806990) (lf 61026184060971) (lf 61026184060971)) (lf 680011) (lf 1144021517937393688) (lf 9150503889449974857772))) (node (node (node (lf 900803497552822404) (lf 9150666024534118629430) (lf 900803497552822404) (lf 900803497552822404)) (lf 35738356211759) (lf 1974477) (lf 9150359763266782461976)) (node (node (lf 2080563219) (lf 9372026966613175435342) (lf 2080563219) (lf 2080563219)) (lf 8560262142083443769480) (lf 140204310388927) (lf 900814488306286622)) (node (node (lf 57727649128485) (lf 15973638254) (lf 57727649128485) (lf 57727649128485)) (lf 12544182333624451366932) (lf 3424597) (lf 1116985074618056744)) (node (node (lf 3288719401) (lf 8560081973902582349860) (lf 3288719401) (lf 3288719401)) (lf 1843423) (lf 1008913530458210348) (lf 954863182198259758)))) (node (node (node (node (lf 1335435) (lf 954875276826345518) (lf 1335435) (lf 1335435)) (node (lf 12282388627) (lf 1071971072335527984) (lf 12282388627) (lf 12282388627)) (lf 7047258149) (lf 1144019866924638272)) (node (node (lf 11610988683) (lf 9371873836529263165504) (lf 11610988683) (lf 11610988683)) (lf 12953567408) (lf 1144046262788374734) (lf 7379562404179991855128)) (node (node (lf 10551960965571011592206) (lf 122604942229516) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 14027432133) (lf 3424537) (lf 1008906378532012062)) (node (node (lf 90068884478223274941366282) (lf 6494019602851450667020) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1728663) (lf 3482023) (lf 819749693805674540))) (node (node (node (lf 11074183301) (lf 7379562420672666271798) (lf 11074183301) (lf 11074183301)) (lf 105015642742935) (lf 1908841) (lf 83565970964504)) (node (node (lf 13825597574) (lf 8265069196502723313736) (lf 13825597574) (lf 13825597574)) (lf 1630279) (lf 1990835) (lf 7822338305145354944536)) (node (node (lf 3020234789) (lf 1044957720103157796) (lf 3020234789) (lf 3020234789)) (lf 113813078204559) (lf 3195179) (lf 1117002666804314142)) (node (node (lf 97318390292645) (lf 936845489046159374) (lf 97318390292645) (lf 97318390292645)) (lf 15101272277) (lf 89620398456856) (lf 7822284272944942678060))) (node (node (node (lf 7305658333200028598407) (lf 9371864823832450269238) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 991273) (lf 8255299691) (lf 7822176175558769311768)) (node (node (lf 10182981044251920580612) (lf 9371900864724097204300) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 110514274869385) (lf 17114783927) (lf 9372026936926361485336)) (node (node (lf 1035920284480454790) (lf 14161412144) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 1080987069898670284) (lf 3424585) (lf 774711497971826728)) (node (node (lf 25841409253391) (lf 6494019607249497178132) (lf 25841409253391) (lf 25841409253391)) (lf 614427) (lf 136352529055774) (lf 8855392013067104190508))) (node (node (node (lf 1138699) (lf 7600959383852160712768) (lf 1138699) (lf 1138699)) (lf 69823350956079) (lf 1957999) (lf 900803493190025240)) (node (node (lf 10268893319) (lf 9372026969911710318676) (lf 10268893319) (lf 10268893319)) (lf 5167996939) (lf 1148553160883421374) (lf 1080958476085461022)) (node (node (lf 3288670217) (lf 936826796945555464) (lf 3288670217) (lf 3288670217)) (lf 972894631594852500) (lf 3318163) (lf 7527136365566029725736)) (node (node (lf 3288703017) (lf 11006345252) (lf 3288703017) (lf 3288703017)) (lf 1585320401457348696) (lf 1116999921515298860) (lf 1144014369366392878)))) (node (node (node (node (lf 872488965) (lf 1080977167783411758) (lf 872488965) (lf 872488965)) (node (lf 417829) (lf 13960101938) (lf 417829) (lf 417829)) (lf 7047274535) (lf 954875284275494988)) (node (node (lf 13758734477) (lf 9371900858127027437632) (lf 13758734477) (lf 13758734477)) (lf 1663171) (lf 202317723713640) (lf 8265006119719660945432)) (node (node (lf 86441664369572064459407374) (lf 950356287928270862) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 936861435992506508) (lf 3440927) (lf 900825483422728222)) (node (node (lf 1053936882281627786) (lf 93467883945996) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 2023575) (lf 3408249) (lf 1008900880973807660))) (node (node (node (lf 2617319431) (lf 8855301946572114755638) (lf 2617319431) (lf 2617319431)) (lf 1107989974220062870) (lf 108807751488355205487820840) (lf 918817891967811608)) (node (node (lf 3288440841) (lf 9371900862525073948744) (lf 3288440841) (lf 3288440841)) (lf 13490512007) (lf 16644980948) (lf 9371864807339775852568)) (node (node (lf 92370051022980) (lf 14161330214) (lf 92370051022980) (lf 92370051022980)) (lf 8781650092566125265038) (lf 3326257) (lf 954876376337989662)) (node (node (lf 11611234445) (lf 9529950222) (lf 11611234445) (lf 11611234445)) (lf 15101272265) (lf 107212584632344) (lf 9371810775139363586092))) (node (node (node (lf 4899282953) (lf 9371873831031705026614) (lf 4899282953) (lf 4899282953)) (lf 11511308769138040963096) (lf 1925323) (lf 774702701878804504)) (node (node (lf 10268876933) (lf 9150666036628746534988) (lf 10268876933) (lf 10268876933)) (lf 119310502109321) (lf 1693419988264484952) (lf 864783491727163422)) (node (node (lf 2751782949) (lf 1728572) (lf 2751782949) (lf 2751782949)) (lf 1745107) (lf 3359055) (lf 8264916056523206393896)) (node (node (lf 61026049810447) (lf 9932603412) (lf 61026049810447) (lf 61026049810447)) (lf 14899888330) (lf 878301994438541356) (lf 9150593961442522431532))) (node (node (node (lf 9597722763) (lf 9150485886046581620800) (lf 9597722763) (lf 9597722763)) (lf 69823216672799) (lf 69826438094895) (lf 1008889885857529880)) (node (node (lf 1253401) (lf 9372063005305799114848) (lf 1253401) (lf 1253401)) (lf 15772278987) (lf 3514795) (lf 105557411610654)) (node (node (lf 97318121824393) (lf 9127297032) (lf 97318121824393) (lf 97318121824393)) (lf 778263) (lf 3473761) (lf 9371810772940340330536)) (node (node (lf 7583703081) (lf 96768163708966) (lf 7583703081) (lf 7583703081)) (lf 193520556818520) (lf 927848737836482614) (lf 954868679756480558))))))
set_option maxRecDepth 524288 in
private def p17968 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3320a5c41f0256052a1fcc3e707f104661f6811889d70fac2754ab787e62ada590c3c716092ac61af8ab0955304b45544aa582662a9254cc131153110ce0998432855f0a6c15740d186ca03420acc13102b1100e1f7840282af04c40ab4155826205520a9c13102a50dde1af8376860b0a7c18242b185360ac2159c29b05650cf61f8833c833f04cc0cf433b87e20cea19fc3f1067d0d061f8834089e30fcc27844f587e613d210dc135043528de09a8a3689ef0fcc27b4aa782622a9a24cc3bf09312c7e331825502792c7615e83a09637045c1eb8324963315ec2b6c5a90ada0da61ae8368962f00440734b1581aa2c0a589c3b1097a1edc56dc35d07c22b6a55bc4d5156d2af625d8abc962311a457a4b0f87e20aec1d04b0d81f204320a1c14314010fee1f383fa96170fb407581189613151414945578b46155a583c469082516ae2d683eb0b56139a2ecc5d906fa0dec11d4b05899e1382581c4bd0f6d2c0623e879886d70d741b54aff80be25f257ec45d15e928be1518a2e955f02ac3da4aab89c2109c1d04a9180b207fc0634a4587da25e452287bf04da13ca52fca5f0f690fde1f683f6951704cc5454a5985fa0f7a4bcc3ed04fe29123b1c3f315551d860bd89788ebf0d74069836c8eb302a43cc4757898213141d0854d81f21e8a286c54d0a19157e2d6855e8db7016c02f86648bb70fac26185da8c9b04cc54845db88f6128c2758ad50b2516561af8aae8b07165c2ca44f387e6132c27942f186960bc229ec5970a79148e1f78aaa827b176c09e423b87d6296209ec23b0eb204f43b18287850e2bf209ec75f027a1d841d7823b09861b6c090864d01d61d5c1cfc3e7050202a41cf811d0b5a148c2bc858307f616cc1e584e68eb70be41ef451b813a04521cfc51b0b5604641ec84e684771d6c09e82530ec108e611c839f04752b8e57184de94b3296408c4afd89ae2bee1f984f295570a245554af9866a02d257bca630b3d2bb61ae82a306d11d66576813d0ec21d64090824d0c9915ce2d68573070d2bd626884d508252b3e1ec8ace95db1d6c3ac813d15d92bce1f78351077e100a578c0d315870f84561454b8a9a152a577c5b10acb165c2b24aed84961d82575c0d5020127ce1f5828113e52ba61fa812695cf0d8c1ef4ae594760072571c38105a12b7e02e810087f30eb41fc45818a8a15242d685830a36160456f811887ef0fdc0758585023214962a685248a2f168c28b44c9899a13242094ae18a8a15242d685830a36160408c83cd07f51d763ae851a80eb160c2c0407380e6001403a4adf86fa0fea56ec35d15b703541b64ac989960fcc25c84f1157b121c244841293e711ec27445d987d617623aec5ad0af1176e09281230eb6094432645d987f615e42d6851b0b562af209ecac90c9a2b6c3ad82410eb203e426785d9027a12f43ae8add078e176c091875f1586034c11482270442043408a8931125e27cc0148a3b0742085c025801c95932b6c5644add87c2048c3af4adb8242193425e875d024a2b1c3af4ad9878611342704ad78af22b562d685aa95a70fac263827309cd2b462bc8a4a959f0fac263827f09cd2b3606f80d900392b2e15d82ee959309443ad4ac787562b061ae83e101aa2b02562c2d30aab15b42d485548adf168c2b74ac386ba0e94560c36d14ca292a55fc56d0b52145255ec119070a139a55dc4cb15730fcc14284f2956f108c2784ab58972104a559c5830a4504e6013813895630ee41bb4aaf85560dda219c081151510c6219843107412ab623284929557135c2794aa988b2077c03e8196954f10a40c08a9894f30e3c53c41d780fa075c0cb4aa5810a067a551c135096e086a550c31507bd0c4e18983de953f10942094a9d857e0072539c3b90741166e01c8a728b17166c2c544f98a7213f4544400389f2000a27dc4fb00050ad614d831d056928e60978a38827f04bc09f4a9b85360ad254cc04f02ad14be2d2852e8a6704bc01d813e89fb13f42994a9788be0f7a54ac29f07bd2a4e209801d02a2104c00e84d901fa08fa0a0c12f096e0504004821a8a6f14c42d38536952311840cf4a8f853600ec1594577825e04f229ac5a50a6914162bb85048a9f166c2a74a8d80220054058413b825e04ea280c50101292a2e232819e951304b402081d702912a1e28380b78b5a146a05ac0b5001e02da542c4b7097d28ae512828f14552a0e43f82510d612a061c5838914ff02241ef448b8826122c23a4a7d87160e2404383de94f70e2c1c48a3b022929e61f784f08ab3165c2ac4a77840207c43404a7583ea07ac3dd4a5b87de0d7c1db83a085e30fc452d42eb85e20e341754a7385360dd415a4a71825e0502537c0a914cd29b623183de94d70bfc1ef4a69878a0432533c637015a1902532c57b14c716a42b64a6185ea0c2a2b3c3f307bd13fe27f856686ff0e141bf84e694bf0fc415d82f906860cf252ec3ef0692296e15d833e89330fbc1a78402892f1264203849694b3139c52bc5230b0616ca52ac4d90825294e0cf846707bd294620e84590901293e2358412949b11b42094a4b87ce0e941f083fa94930f8c1fe4a47948e09441228840948f1a8c1208692948b03cc08c4a4387c60c2a520c3e707620ffa51fc3e3147b0f9c1fbc3b107ed28ee04183de947300dc0a04a37819e086a51ac1290271) (ReplayFast.packedGroup 6 0x48c169454d815226ea061c07507f5019e16980c3077a1ee407084bd06ee1ef41d78757027a15341ff857d0aae1d643d882a105a6030c07083bd021a016403382cf05660ae43da83f10f3115363ab813d01860b4c07084bd0a9a1ef23abc0c3097a1d5a3ccc7b9075a0b4c06183bd06be0ddc15082cf05721d6c3da475981f2091c3d146ed85760cea2a6c06b05a6091c2a68a688cc70f5418645e3891a13c2185c3c70427113c2704159809e0562061c0c304261ec43db830b0f6e1ee41d283e10bc32c64525430b854611bc3d94243899613c2061c7b90f6e0e941f083fb0af6298c3af86ed04861ee43db8059074a0f841fd85850a1a1d64061808d0229090e3dc82130f621edc1d283e107f615ec12187b3054615b2121c7b904261ec43dd87b7074a0f841fd857f0b0615e42af82d30bc20c2c3de8439021a0e241c5838d04861d6c1ac42438eb2090c3da82f90f320cea2f0c2d30bc2178c07b80f5022a0274596430b878e0432121c2b90cc5084e10987b906160b4c035813d04861d5e12b87bc84870b4c2268b2104861e8a21dc5650afd0c2e3db83e1074a1bb423787b307f615ec531875f074a0f841fd857b0ab60c2c1a587b505ea0454046830c86170e941f083fb0af2157c185857b05a60f1417482a10ad90c2e15d8aaf16510ade150830a84271ee43dd87b707c20e9416983fb0dda15fc2c182130f7a0adc3df83570eae01ac09e81ff087612923abc2bb07e21ee43de8af1074a0f841fd857d0aea15ec16983c50ada0a84176843709be1d5c1cb8a688f7f1edc15b87b90f760e941f083fb0b0a14342bd8a630ab615e42af82d30f7e01ac09e875915211efe3d987b705a60f141f083a512f6290c5948a44856f1ee43dd83a507c20fec2c2850d0af2157c05b82d314be1efc56282b68f7f0d0c3da8b310f7e0fcc3318383022e04741eb826d064e11dc27b830f072a0f7a15bc7b915e20e941f083fb0af6298c15b479988ee1e6215bc2d3078a0adc522c2e905420da215bc39d14d1084e3dc83a507c20fec2bd8a630af22b5405b82d30dda2c0c3df8213056e1e8c07c875f14d20b9459042b7959e2912109c7bb074a0f841fd8579016e157c2c2850d056e1ecc2bd855b05a62c4c0358212962725ec5218b291625290e16983c5014602ac05c87b505760cf417482f30542290a581c75916050ade3dd82d314be2c0c3df82b716621ed41a18ac516252cc623c8b1f86520c9c1c183d7022d2c4e3dd82d3078a0bbc2298213827a084c0ff8a18960713cc136811d01e61d8c3d142b7856e0aec3da847906512c0615d835695c710dc22984a503fe04f2562c06b152204f253ac45d08e9198e58083288b4f0174571440185460f94562836a87d300d4159430985e60c221a8ca7506d90b4e3318b3d16062c4c3dc82d3163e113c1ae866306a21ec41da8b3f08020d3427087b50dda13041f482b9015603ac598435185a62cfc1a881268aa7053c26c843485a7198c59e8b030dda154c3d9812707de0f942d387b105460b4c1ca8b4285a7198c02e83ab167e1004270843705a5169e2a987b30cc603ac59f812708021eec58f834908a61ed427082f50156133c26587a30f7e09fc23c8b468aa72cfc09387bb0cc60d3c1a287b10f6a01741da82b90b4e1ef421c85528b4f2cfc093834f0f620d143da82b90cc60ed402e86ed01d602ac2b185170b4d1686022806e8aa70b442a980b70abe1bb407580ab0b412d2657d84f104da11dc5a3c11d064e2d162b2852096870f7c22f847496830c6c05047998f32128a59fc1270cc62c9459ec2590f7913961ea84e496770f642734b399476028259bc0b715aa25e6567897894bf028c0558a5e966b0edc201455581520a0408e8a5709cd0b4e169855506d12cce04c82fc951702145454b31870e158e28f85630b412b8e1d8843915c52cbe26184e694db29b419c83049627198c1d883e107f615ec5318b12965b026400e4b29856e0aec59442fd85fa0c7a595c2b906492ca658a87b4964f00bc158479983ea1e624bdc799041e16344bd45a381fa168a592c3c108052c8e05b857907f52af6151836b061215742b8459987c22af224fc4f1065a0f7a191c323093e13fe27f859896370be419d4b1585ea0c92570c3d706492af61fd8a6506d929d655f8100859b0b3426f451180061442535c03b14e10b361c082cc94a702dc2bc83fe94932af427845ad80720aca185c08d061516a623d827d09d5169e58a81008b4b00ac01783768097012c1d045a381f600722d0c3e91635122e22e848a87cf0f9c524459787ce2b822c0c3e70b0116460998a528b1f0fc45354139883204e20ebc12b03ad16360f88a7482370fb408d4145825605121ffc3e707fd05260958148828f04ac0a34197825a065a0cac12d032906660968198854f0a6415342a985320aa21b7c35d06dd0c961f4832486db0d741b6437186ba0dc21fec3e707f9139e1f584e6823f0fb408f411787da045a08ec3ed023913a61f584e889cb0fac27244ed87d613b2195c3e906550ca61f4832886470fa4191432787d20c9a27dc5a709f514a62d385288abb165c2ae450b8b2e142a1c3c5a3070d15d62d185a08ab716a42ad40cd8b5a033229dc5ad0a75150e2a185908aa3150c2c6450f8a861542001c5a50005107e2d2858e870f15d41c340cd8a1e)) (q (ReplayFast.packedGroup 6 0x1d9c48240498092054a3b3c0490852055a371c3f107e61d9c3c587708dbb1b8c36e478b87e20fcc3c5476788f611e43b3478787e20fcc3c9876d08fe1e1a3c5c47d0f151b8e1f880ad01521b8a101c49d04051e2e23d878a85230a444ac4b5182a208f201fc03f16a12d6e0bf8049085e055a5acc3f101692d5e1f883f3092d2d5622c81968883127420e844096a701040f18b51884205225a7c75d02391b761f886dd01561d9a5a6c49b092d2d2e1e384e092ab2d2c4aa817312592d2e0b58179126d2d1e0108a3493eb11840dd8aa48047008c51a49db88fe13a24e9c47d064d087e10f89db045227d210fc21f0442274a59fc9e1167b08a44fc4b2d875a0ffa594c09f02290b8601782e105652c6623081bd08e92c5e12382590d1d2c4e0708376873f0fcc1cf4b03875e0ffc4f4857e95fb0b1c22a4af7840a0a5a131c133026a098a575caeb142227c40da89a495d72bac4fb81b1134d2bae0d781b313252b8e05a805695b704840524a0d86360d5a4ecca0d0442087c4ec8a3913e12b3e0c1813a958b091c12c867282b310bc0ac4a49864e0f241fd4a4387c60fea502c03700760dda4f6c0f3098a0ebc13f87a50bd317a41fd49e98b0612821e7c5210aca147c1f680ab05720e1c1e783248b2b0ee42ca4031806200d41bb49e7962229221cec03314850e461c8839d05d9266e20784be854f143c1534997866a0d5a4c7c2f5064d2636207847486bb0c141ef411f86ba047a4c5c98b131e263450281b5132d263e0d181b1035e266a4c6c1a90356268a4c5c98b13da26340d689e69317263c4c581b313d1263e0d381a5131d2b0620484be957b001458b4aaf8872176a54ac007002a039a548c0391535109e1e583fa81db03cc076864886db0f941b64425884e10941d04a8187c20db253dc3a507560e9c356412d825a068c09c4a5f835206bc5034a4588de11c405045ab8b560fea521c1c714e125ee151836a8fbb130c26286948f8b130c262886c8f7b12dc51b47bb8f5609a23d9c07d039a06523d5c1bf0c991e961e683cb04751e6615d834b05dd0ab615680e515611e5e1c684028ebf145417346ef899e2b622d5c5ab0af117de14182a48beb0a0423d80a7161517c61d38abc8bdb11ec27544a383ea11ec25145bd85060a5a28cc1f5018d0296033812501490d765a28328814b0294033851906ba169e1418a8504c90d7628c835d0b4e1f721aec51906ba169c336435d8a321e641ae85a70fad0d761ae85a7899e0a0c133829708d212bc0cf8a8109c10d761f086f701d6133c141826708c203541ae835100ba1f1228cc5130b7a146433486350cc217b4338451992f6169c28c85f108de292c2bc80b70bea099425b85dc8beb09b4075811d01521e8412687968be702040cf45f18fca1eac2f6ca4b0bd32cdc2bc45a78b4e12e423784690bba09a40cf8007002a020407381148bbb28dc10d8115002a002405045a7848a1eaa28cc6f9049a1baa28ac02f1535144e1f98285073f13d41338afb08ba04cc1ca8a9515e90d761e18ad909c217c42f987b2854b082414b4215850216ea066c75d1495029603381250149029e52b84ea814b1e641cf85a70cd61f543e186f5048a019c3d4849b01d601741ae85ed0bd20a0c1328267052e085423081e901aa11d41a88101060e0f3428985150a32033405b8a630a16045c1b780c9014a029c15280028b4f0e7c3cc80670b4e1774332866907c20fe42bd85850afe298c2868583050617d414b81e906d2177e16584a48bbb019c1cf85a70f32177437987c101d601741ff857d0b0a145c286810101a6177a2eec3e10f32177452545f58ebe177e1418115052e02340f480c88bbb15ec5318adc8b4f1e642d386690cc20f841fd86350af203cc05b87b70cbd169e2fb85dd0b4e29043de87d88b4f292c2bc857d016e2b542ef85750aae169c3d286ee8bbb17743ec824d0f4d177652585dd0be917de55d87bb148215e405b8ad50bee15f428b80eb0f4a017457547a58f4a25e43e4497b848a1e9a3dfc1f50152031a3ddc2450dd51ede13d85bb815204721cfc0670b761e641cf866b07861ee21cfc38f073e19a431a83e1149615e42bd80b715aa298c3db866106da034c3dd47b792f22ae4338439f87861edc56386f3148203ac3de82870fb6130c1cf47bd8af22b5405b85dd0bed1eee1c583890506099c1ef8a7b08ce067a2eec579016e09342ee86ea8f6f0e2c1c48a410af217d42ef82830bdf0f7c13385eb88ce02240cf45df8bbe1eb22ddc0670b7619ac12287a90bd617bc14182670f6e1ee612c87de8f6f133c27084610f67111c55a45af8b5e25e22ddc0670b761e6403387b30ce219a452586350af22b5405b89790cc215fc2c1828304ca1edc54247b38f6629042bf858315821edc12c87d88f6f133c57184e0873f0e7c3ce47b58896104a3d9ca410af215ec05b8ad514c62b6c2fbc7db0f4e25e437945df95aa02dc3f389790df116ee3cc82870b7616f633582450f5116ee2ef85bb0b7a1ed22efcac10bce17943da45dd850e03ac2fa824d0bba177c3d9826d023a02a43cb45f58bee17d43dac2850f672bec57e84f48a03026408a4003800614023d8c45309c11e8e05581168f331e6433483b10fa91e661d583a50cd5143e287852c8eb3124424784128eaf02ac59542d386d22bdc26f406780ce) (ReplayFast.packedGroup 6 0x1154327432384b22cd4191869715e617061a486a117961a6a191c25905a61a9459a85c10b860c1c163832313ce0d52191c2c704b20b4c35284dd17a21a8421c83230b3b091c3434455956e1152191cb3509ae19d427880a909220cd422a89d085a7096426182d30d3602ac191869d0b3a0f941d482a30ac315843ab432384b20b4c34d80ab09860c8c2cec69715e61a845e38b7086470d7c12c82d30d360bd41f78307058e0ae45b783df02261674350847908720c8a2cec471166a019c51c846909622f3a169c259060e2dfc34e82d30d2e1d7c21b82590752130c26f859d178e2972169c25916fe1a745e886a109860b4a5bfc259076e2dfc5dd869696ff09641db835f0b82170c1f78307058e2dbc1ef80e506020bfc5be82c3048e1a1c2d183a116fe134c2094bd1860e2bcc1a68697166a1a7415182af14592f3e1828089131529762618ad516f629742754b81877e2eea597c3cd0796046c52b8b2e8b3f2e0408e42cd86d215c453185590b3e0b325e6c27917992e365c6826708cf119c1824bcd84ea1a125e5c0ab09fe19d25e4c0ab01891d5e17a8756978f0a0433a4a9d853a2a725e2c507018d13fe0fa84fe978709ec4034bc18f6e201a5b7c11515970edc0188b6e8ebf0d2415d83bf0ebe2b2a5d3c5a3174e2c3a52ec0a308ee29725dfc48d069a29e42014bbd89ae13c25ddc34908052ee60d189f694ff29fc2c84bb184f22ec25dbcb45131d2ed626a84f6976709d413887f0976309d44174baf914a0a044004bad848e20f25d5c5b1024d2ea625d8a4c94e7168c53945b1824216c2517c07f0da7011405845b1824a16c232bc05f0cad0b4e21c82d2807700ec54d464f887228ba2b6c4a709e115862b685608b630a3409b82590a261b4c261867f0c9e11ec14084eb13d216c25d3c4d909a629322edc4390bb5054e075855480a7054c0aa805308612dbe1598b6e94e70afc5394ba5887228c22edc1f50bb52e4e16d82b2962f02a40fa80c4948b0cbc1ef499381560c924aac04500d91f7636682a30d6508d612c82570cb108ce11a8233074119760fa87f08c9f07d433f45ab87160f7a09bc247026e0f8c12c87dd171204dc12c8257075e0f8c32e84c307f615e405b85ab0b7a0824327465d8ec60a0c15282570cb916be04080a08b4f066c13341378b5e2e2412c868f050613742d382a506be039432c813f08e219ac0498137132624ec51d8a448b5f25545c98b168a3f147c2d749eb9412281c0d789ea962f08ac58b4955972609644aa868e9727091c5c94ba3850a13d25d0c7b70d092e7e1d783e30bc12e4e5c9825912aa18e25c9cb9312ab0a0c4aa4b9387c609643eec3af07f615e405b85130d2a1f745c9495592aa04525cec093173702a40f580c49733123458884f0972716ac33945bb81d616ea5c4cb8911421ca45c98b9b173a0ebc1f1887d01f20c1c2f08b9911352e765c98b8911421ca45cd80f9173e03845ce4b9f9712226c5c98b8911421ca45cd80f9075e0f8c1fd857b14c60db40698b9c96030bb458082ea973b0f1412b810d00d61dea5cdc83f075e0f8c1fd8579016e1edc4014b99877a03845cbcb79172b16940864b939712049a5c7c2811005178615185e0971b0fcc53f82668f0701743c14b8982422e225c5c1c501412e265c78b931716144c5c44b8b9726144c5c5824d10e12e2e5c684c3147e27b42bc8ad517160a043f94b9384b21b3c1f182870dae130c1d783fb0af202dc56a86810502139c5c8c3d90152046a5c7c2590c8d2e36126886897170fdc2734b898d9e1b5c4f68690970f096412386908b570a0405485ab07b2046a27fc47d170e13fc2504b8788fa263a5c2c005000e02c2565c3bf06922b2a5c1c1fd03f204f25c0cb450649198e1e5866296ff13641608a5a96fb0374072801c96f702dc56a811b07b22cba169c3b307ca0a8c1694361853a0d841d0435d802a0d941ae4b7985662c4a5bbc0f501a1022e180808a96eb04d4098823c96e72a6c1744b7188f22b3e2758aef131d25ee26b84d10435250e1f2897a88030e9c200478788c2250a371c6e30f0d1e2e140878a8b53131c2d447b781e61eda09cc02d159d04a6094813896df0edc1bb43f987f215fc2c184a494e70d7c5394a6d810e29b2595c2f516552db61f88b6896d7139c08cc38502312da614f836107bd2d9e1e4832696270ef45894b658aba15fa4a8c18502750eee1dd8376928b0f1c1b0829d099e03e41d040cd819a04624a1c1bb08e924b6224841292530fc43cd86f1015a1ba23cdc0ab01521e6a1fbc3cb07b20fda2ecc3d70bb1245e4968917128a06bc4944917834a245a496c951125a06a44a14b63800a003c05042b5806a0ad25b0c93b12c606bc4ac4b5f929606a44b14a0d87e20fbc5064b5d80b2032248ec0ab1039242e48e81b51215249e48d892712c525563d58266927b067c1344931826a04cc13447ab81021eaa48bc1a3126104ee019813a92270a2c132490f926e244c48b81af121d24de49b892d036624c249bc1b1036a2542493c1b51275101e203847485230a444b14907920e24b40af893c920f05940b58926920b10bc0aa4903809e054a3c9c0ab0ff91e2e13c827f0fd11dc63b8817b02e224da3b8c90702e6240a3b3c76702d6057c0b887708ecf25540ad892d02ca05dc493876712051dc60ad8955127a))) (q (q (ReplayFast.packedGroup 6 0x2da44f38bdc803f007c36681370d8a0ab43b183af07ea2f541f183fb0af215ec2c280b714c6143426f824706da1fa40698115011a2c5c5cd8bcf08e2019a156c3f3075e0d7c32780e1055a0f7c1798bd507c60fec5b282b702290ab61f9835f07be24c45b48289177a2e3425d8758818b09642ce401f84a61b14366813709ba0fd4498801f018a0f1415684bf06c612d425b898d04ca09a40cd81bf0516045407c810701be03645488b0f153a0d5c17440c589ba0fd4327839106b61d5c25f8a250432087450f401f826e1b142b086cd018a0ab400f83af07c60fec2bd8a630752170c1b9889e87530ebc1f183fb0af20ea434e82570ec90ea61d783e307f615ec53185790b82034c34e83af15021ffa00fcb77075e0f8c1fd857b14c61de44f6868504ae1dcc1d4806b08a20a8400f42ad818a24c41af8b1301c20ab414d8115107203e43ad85c1027e28ec34a801c9477020404b8a3b00ce082c48b4839875e0f8c1fd85790ef21a744f687e8818b20e406280e10b82095c3bb45618d8a1b3409b83af0c9e0e441f183fb0af215ec5318b5d0d3a1fe42b087fe96bb2f04440475796ba2e7c5bb43918c9e03164428a4b174e15e200fc3c507220432001c0c5018e007c00145c381f21d5c2e088810b862f065cf889e974f223434e87fa89bf137c41d4b77907627b444f4839911a27b441c4b5d906e27b444047b589ae2dd41448bbd04ca08643da823e966706b4503493783f203122e6c5cd0b65067e2358473097e0d8c25b8269041e067c53f87ab000e02141f8891b124a29c449b879a9663041c0c74a6992621d6c08a8099013a29a400e45bf8b7e0452597c08d16b91b3612986cc95d304541b9c0d315010c7e08a80e501ba0d7c49884bb06ea0dcc18f8b3307b60a7c00e85a3149e136416283a095c702a43fc4a6981f229a4030814d071a2b8a534c061161929561b184be8f6b10bc52746cd826e1b1436684dd0f6a045406f846f08e629c425f806706c612dc134820f121e29fa3dac6c50d9a137404c84bf096e1eea3adc21716ed1b3658980e1063a0452362c13715d11a560318a688d0b034c0708bd28cfb0be433dc9d1068119ce5258579016e2f022dfc35f06262c4a26fc7b70ffd04de1fa828d0242137c24d81370b7e27b412c86730d16048414182a504ae194a339c46f09bd173603a83fe8b7f0fd4090828d09be126c09b82590a2611bc35f457586be14ee1f8875a89bf04841d7851309be096436b868101520a0434e8579165e0fea26fc3af07fe15e412c81210b9a27b434e8673075e0ffc2bc80b70abe17342e7869d0986096409082830a760d7c49882670b7e19ec1f883df14fe0c0426f82ad07722e9a26fc3af07fe15f42ba86770872137a2e7c0ab166114ee14185cd04b20ebc1ff85790a76099c0c981e7024219f456180d30f5604522e6c51304b20ebc1ff8579016e048434a851304b204841d783ff0afe160c2c2850d0af2157c05b86cd0b9a1acc21c8685094b07d425245cd86be0a0c132821904ce04842e685cf0d0a2f8458b86c5011a0fc408a8a7f0336067452a87b48d9b04841d783ff0b0a14343668ac301a604540468b170d09079e0fa80a9050211ec0f34ba1952a045234acba10d292f960558b1e97c71bb423b84a097c302a423e8b1e8ddb0be41a186ec97bf13c457d847704da292408d83cd07ae0fec21d832695cf2b9c2094a498a4202dc2b2857914912f7623884bf06c612dc5edca7f04d12ac61ce8114856f0adc55840d1842e03425ecc39701ee2b925ebc2c107412f56123883897a72b0c41d4bd188d6067a5e7cb8911112efe1388bbe97970a8c3634bc785660dda061c0c30a912efe13a82790fed2eee13587c8975b0b4c3534bab806e04fa5ccc677015e1aa2167c2b9059d15a62b48525022d2e5e17f833a971f2e3c4544b7f91020a043fc4b7b95ea0e820ccc1df03312dc654380c696df152c1494b1d84020a4a588c275105129ce51d8304809f013c05842ab85562c4a4e8c39307bd1ed61568a7316f9150e1e683fa88cb150c296433187e6135c07c84f706620e82169c2d3024611923bcc24710851d5e12b877e859b0f94151843905991196129846487530ea41f283688c1b136458e460b840220aa2cfc0ab05ea167a2d8c36309a60e822d2c1f103fa1daa232c5b10b4a1d5c4e882d3060e2eb41e2860d0c16135c144826509ee099c10c846504ae1de42e0806b0f6a29762cd8b0093a31834305847116de2e6440080b500ce2c440f589bb095213c23abc5b105a6169452e875713a222623afc1a116711d5e52e85b1114a0b4c2d283a90eae1704069875f06d92dbe054880094bb16c45d647578b621d5a4e8c0e10b821d5e12b87788b4b16c44e8887b0766169444c83e505460b341b484390ad622842af82470eae20f444885e389ae178a2d2c5b105a60c1c2d28bac93a316c443d83b305a60c1c452864f11320f9415183690ebf15ac400869d81520a045bd464f877a03845bc80310229170e1de8b968b4b0ef40708b790b4a2c32166c3b30599170607c806b14d10b4e2d882d31755115605484548ac30ecc1f28aec88ab02ac33d42d384a60b4a191c34d16690b4e12c82d30d2e0efc57985c108050b4e12c83230d3a0f941d482d30d4a0a8c22a8bbf0ac21a6a22ac69d058e0c1c26e86a1055e) (ReplayFast.packedGroup 6 0x7ec2a6409190821e444f34003800611dc04e8091019a03e4077846f097a133c24b822904da03c412f8a4b165a0ff441488f7117e0f340f880a9023614842c18be284bf000c23b8091013a0334077846f099e03e4114826d01e216142bf854b0b0611cc309811184021282078c1190af2185a077c09d0242033404880f109cd0336048809d0242007c2a0825e8123000c23b809d0242007c07780f9022211bc25e85cf099e14ec114826d056e033444f88a9100e292c05481f508e60244107834312a50ade2bc859314962cb444d87ff10f207d45f140cd95aa167427484eb019a1ffa114c267047e067e2178aac822322ac4ed80f18a760d7c237819e81df000c23b809d0242007c07784bd0a9203c444f8673108503c60788579149608a441d83cd0796043e079845081e32b5428b84e909d603361ec8385019903be455884113b62cdc29d857906be292c44e40c79126226c1b98ad080070274090810f056e0f1c23784bd0a8203e4267859907e21bb433e80a3147609b40018a4b165a0ff41ff8685117d000e04e80f9060e15e42bd85850afe02dc56a8a630a9614342c1811d02360df407880ef079a0f64088837f000611cc30982010526031c5dd8059021a034c2ef836a8c2720cc3f281f10d89000e315862d11ee080400182928b3312f42cc8a4b0c2613ec473861787fa1a141ff461384f22c422ccc4bd08de15e42c2854b0c26185c2cc88ef0d9a239a2ccc61715aa02dc34a859d074a207c10085988b3b02dc5c8859c8d2b238c40d869508f60e14275461784f209d441146138b0a14342bc84bd08de0dcc13c827510520e9441982011792023426f4541897a11bc30985411496185c27d88e710b2131c07987a507f9185e138827910cd15062c2854b0a82185c120885b10b21b3610083a50b31185e138827910bd15062bc8bbf06e50ade087809d0242007c12f84e70a760adc1af819e89cf027400f84e714962cb430b82790a81185e47c82ab1195139e04e801f09ce185c08980e111ca0e9426f46178c4e29a4127878889cf15e41b982790d99097e273825f0c27223c29d425f84be15e45258b2d0a8313ec45c82ab11c913ee055859707fe0f341e4837902362d144c9425f86e6097a273c27104f221ca12fc8f1166e2172087c09d0242007c4f6846f097a173c1f8853b0dda19f41cb83950146223c51d826d0122292c5968878812308ac04e812101fe007c2bc8585016e2b542868913023604741ec8111021e0e1407884e70c2e184c440880708e607d458b8067018e024402f84fb0a82097a51dc267143f08fc042804e922702dc4548b8f1006046c1ec859c911f170c48945cf897a11bc2e7857914960ff444d889f111e0f341e4847907fe15a61be85688b9f02dc56a85cf112e224c3fe8281172227ca2e7c55f016e0dcc5c785cf17c2201a4f6c8ab13b614ec376839306be21fc58d889d075a0c6c26f49db93b6279e5258b2d113a0aac43f49db912a15e41b98281100927661e683fc93ab09d40548920800709ac0014569815615a419349d181562d9c493492d87e613dc136867d01462d3c1fe49278156165c1fe826d0af213dc05b855f121f11dc58f411f95f609b40558bdf06fa0de45a483d7023d20e605b87b710411e462bc80b70f6e20122ccc599052508a628b82288ef30e942ccc2270b311dce5b785848ebb2cdc114475783020842366c27510691b1613582928d0b0df41bd87a48c63046c08e83d906fd165e1fe83730af115f613882750fed15263c58bc31085145e44f8b371075027604e83f50a26049a213c219125902761fa809d063f0a340934119816e2b5427484eb07b20462080c2790a8a15242cb8ad500ea109c1bf409d87ea049c080831f013a145c239857d152a0a0c5e882668afb044c2398a390972029451b857c8b3b2b5405b828106fe08522cac4cd09c1145e25e831f803e145c069831f15861b2a18fc01f0a2e03742ca847306be044c3378a39063e0c3c49383de8b2b11cc089866f14722a8c2bec2650b3a0a544874517822a2ca4046866f0afa1b2c28b8a4a8afb165435883ad07fe145e2c2850d17361a0a114c57907f9045e3db875d07f9006e00d800d01cd040604e846f003e0fd40938631020211cc114410181a60ec40758901148215e42be857f0a2e160c080805d119620d40fa811717c623c2318c09d0c6211cc1fa8127045312e451c86c50b3a28dc14182288b3b1674134463188de02743188113076203ac00f83ff0af215ec05b8a6315d21a12318c473097a18c234ec44709c118c61af823b07ea049c089801f04aa28e425d86310d8a0f7c187831f0d3a1eb2362c963044a24ea34eca3703f6099414a89d88c6324c4318879110de293c14184d9029e099c11f839b14fd08a62ce8266813b045404e8b290d3a089c1148a7113ed1a7634e8115013a2ca4538469d8d3a277a08bc55f016e02bc08b83d713a51a7611289d48d2b206c10a88e68d0b085441345c386ca0d8c10d443b90b602bc3f9432588760c922ceca7f06be2a54326456180ea2acc51e83cd161508ee1d880eb04fe131c2f483f7079a08ea26fca4b14ca2ba2228c4c704750ea614089da8723004c00c829d01620cf21b9c55f016e02ac08e811b07062b821a3c0eb02390ade1f882f9068e274458d401f84a6007a156c93107e6)) (q (ReplayFast.packedGroup 6 0x2db400644e989d218440fa85f889d308040f885fc896712ac4cb410184f204020afc01f0b4d009e013815e890b02143694483804e13a2011c1b1004504de1f1813685230a7c148446787ba29b21c8c1c112a104ee0e3813a81130224233436183e207ac033413182622a4a198c28906610b3e05684fe854f0f942f84291872200320b4c5070a1602dc2bf842e82bf106415381288237046c0af816502d227ba08dc11b02d605cc4fe411b93c605e44f240b3815e09d408d400d80260064059800d052224945b4429b87860bb2148c0ab05210a160578284852302b42e84137874a178200dc559059d003600d85c7001a0944304401b8036048c311401b8036189c00f85d28037174c14d8b130c42292c2bc80b7003618a456a800d0c1225e437885ff128a04dc312847b0bf504de5908291096625aa00dc3f316d100360068627003604dc311401b87de2da2006c00d07362da2006c01b090617fc26783610c4600342de436187de0f041b0400d8ba6000c08a81c50019006e25e81210035120e24181250c45120e2418abb0c51120e25e862107c20e942f485d2826f04dc2e9440589061014242458d838615b21bdc12506f6048c033824104a219821bdc58d0a461c641bd812304b619c21bdc603050e048c033837b04a219ba1bdcbbd050e019c09183f50b4e2c9457c85990c6a0dec0548a77041e26ea2ccc2870b31180e09181250b3219c22cec24f027916362ce858c873f295c1cf458d8cca1634091866f164a049436d860300cd1636332812307ea169c337866d164a04942c6877a8ccb1c6409183f50b4e0a3427181f10cce19b4107847b1436125c0ab8b810cc9199e09183f50c6a0b4c23786668c07082c301477b89c60fbc24d847b041e286c4ab8497068a2d0a38cc12500cd1b6e26786da8427133c109415784ee055a378c55715a11b6e1e082128d9b09e4193c479064e02ac1c246c583e2169a1e7c3cf070e0f4c3d14695876a2b7a348ca0514e119f6172835a8ce72a141344663899a110c270432987c60ca2318cac90559180e09e83f50b4e07b41a680b50c061e6c05686f0856300e41584603827a2bcc03986db12e90c6618c8b92862700d41898b388c03068453545d9895e11d22cbc02f056501be163806e8aaf09e408c450f96f20ac2193c5250b6a14842b280ab08f20c9a284c3c3099e1ec2274c4190552143c09442d18f7e02a42838509016e155c168811c89bf031c28387be88c703841de810c887707c4149437f89860dfa1cfc0a9050b0a0408d4239887608e4265886f08c6048c434801f0e3108e64388719050a20fc13c839f0876137c437823910c60f8426683950c02180c2cb885b0b1e2ad226fc01f073f0e7c434443b8e320e7c434843b0472218a231c4630d2108e625e823888770e7c4348285107e0e941f0843b10e209e452584df0af602342ad80030bb2214a21dc39f10d2007c43784b90c02180c57d84f104da11dc3ac843b09d2216a2ecc30d0cc61762231c28504a220fa1cfc285107e048c1288690860b118c18242858c620484348828510e219cc38c4285850a19f41cf88708cfb1c640908691024a21a4339c00310a628fc2bc80c70fe5197e1e18b0e8c6304944344239803e21ba098c135026208e2000c42108b2076400041d78a5e14d4544840503ad18b64e589770596271a0aac155120a2ed2315c01f05a5185e45381f51009184e0f888308bbf222439485cf85a6229a0fbcb8300ce07dc0fd877a8b7f03d45ec45a78f3e169c091865e8b4f1e7c2cec1250b330944033458193ee057c500456d830a15da2b4c283146d15362d3801c8a870f1c3d8448183a61202061c0c30525055e0f98aae80ab01540ab437b899615b2080c5450202160456a837b167513e613c81191611052627c81d68143068423a400f801e001c0364001829200040cb401792fe0b2c511400d80320034050400b802e002c050454185fe0d0228bc1fd03fe200a0cac1950a6e051a1beca19093a28c2168c37d07060b42288c3af07fd13ee246824289ef1184133402382de008a276c28d04a6291a06bc51101ad13963ee86be86ff09dc2f6432996461eda193c329064e0e04272434386fe15e44ec8342870b047408d8383070a0f5c1ec832b15de13b2274c37306a215e421744e7837a29c2268c4611549114613c8450893f03e42678b7488a32b5405b8630885f047408d837d0a850dfe2af80b717c90d462908a490aca0de4194434387fa0ffc1e48568860f02ac05b855f06e609b448784f6856f09e412fc3730af213ea114c3a51501047e1d3894281e30fc424f40cd87560d42063c2810b39027605a89ce8123170c3dd400380060fcc5b4809d018e024407c87b4818f0fcc5b48931099612e45278ab716950246048800307e62da4498809d003e033429d83630eb2007c04e812100060244066853b072a0fcc063846f01e208042e18473041e253c10e894c81e321bc47a80f307c224b2066c3f3018e033407883e11496249c2bc883910b903c6120886481df02ac0548820819b0fcc5b4893109a2135452740c781c216fa048c00307e62da4498809d0242007c063809109ae0a245de89e704ca11dc2bc82190abe274444a8491149d031e1f98b6908de24c426584f3097a09b41218477097211cc08f875900ce083c06380b50ffa) (ReplayFast.packedGroup 6 0x1fc4122867e80a7284414b895f12c60a0c0298a0103a205943b5415582421e4c32c896303d208143058143057605545c2895512fe119c292816702f628045538a2682ab0a540f4860b0cb2081409089bf02aa14940f081db03ca282451481b70b01078612a867e82ab1d8c0aa8a0103c208bc3f8446795722e8c1c78af908ce013c5b9465992be258c5a14143828601cc4bf805b0ecd050e0398659028625fa3b9c017144d044608881bb0ee509fe3cf847b04fd1e7e475847d105d1e4e1ab8a248bc32eb4358405f8bc218f402f863281df02a405580ef05a620522f0c05b0bc11e463c880a90f251e4639180ad0dfd1e2635c8bcb0d591e1646e82d311fd1e0642882d310d51dee44382d311451dce0ef8a088ecf01743c0414380be1ab2024c6e500b625fc37287170e0a01240a1411184da04422e7c5cf11111d0e3fd82d310091cee05481f514221a8e02689be8a8f1a6416986a282232c742a3858302211a4643d8887097a0abc348889886db03541d5836c8ccf199c35c45bf8e760b4c2df473b91b207d440c471d8e9a07d43824159839607340e781588e3318fc32182a30c790d561aa8a248e1701cc383c0bf12fd16064fb858102e22d6c4bf46ed8d721914333c2d30da111e60d0820e84ff11e440e40558ece0152053c281050a11fc053410f84fe043a30bc479131d16fe47d81f51059145e23f80ad159d08b626c822c89132ec4333875082b328a40ac89be890f1a24151868a890306ec13341ed83da145a210c6130c2d0886210848082eb10ac1104021804205d2011c41700450c6601a831888cf0f6c233400d8486121c24484fb001a2ad21cdc39b0b7d187e100861e8dc3092c12d86388da703bc38480ad0e851ade06d875a86830fc426c8bd6853b0a7414f83408c4b1894139826f0e151a461518a228cdf0a8c3e3466d833a066c209801d09b22d42333c27704f21c12314c2770c5110ee13b843a8ccb11fc4dc4629851a09cc3c586fc8a8315041aa4627892e02d423f89c280ab0e8421880548c4b1c7413b86fc8c4711dc4f446138402184a310c4f108da2bd2009c29f0025187e0f887068c3b02b44e9461188e20dea1cfc281073d10462068411092917b621184e0873f0e7c2f6460b94220a5451044f989f20ff22b0ca530f6d155e575848b8f5617fa1a0c34100190b06140847b02310a96160848b110a048414186b704aa1e141338297054a1e1a160c73b109e158446b855711a20b04442812104761ada2b0c6110a2622122abc60b024a221227cc2010ee5122e160873a87ef11ec0f984f885830b044698241109e182c468861111ae0fdc35b881708f6155c2bc8b2d115e0f1412782530f0a235403585c108a629721fbc2c111a6182c468861111ae09e42b083f70b6627cc40b42c18c16234430888d704f2097c466862111aa0904427828d0c3e187423887cb097211a458381f904d6122c22182c10aa6082c50846218c16007c468461184821d8c427460b8246094435b460981120f7a26dc98b039204f2110c4ef096a136a10ec609043a0882304ca1d044e2772301c5fd14222ccc4d245fd8bfa28240d9899e8bff27ac2ff8bb9142117fe52f81a513e10cee19d833d951617ac19e405187ca01422fec1a70bf706944d345f9878e198c55a45f1877a1a42221c44315690a9e17a82a68bc3017437045d388ee2c0a2e8cad70b5116d62c984a08a4b1dac37282810f1d079e29285b50b51064e0c981e68b5715e41f345678ace168e13b82790e01159e40982750e7105d620b81751469058603d8161035600fa246c8c1054623ca116c14f047d004e14e800d002612341a042218442277a0acc1591401051e0e981468313074c116411b8312046c09e422d82ca08b40a3c421028d080e0bc820289a7073c5aa429186be0d94016829088c7044c08643dd9756045219cc2c700e50cde22e84948523041c0734219871216aa0e0ca870f7d01461d38aec809b02d4028832f07e20134027c35f07bd013602884b1052a0134107821104320a4408a85d1145e0704027818c85232a345c280e684330a54107805102460864239835a84330a5410880b506662be40268b850dda01ac1e28a9b05d9014610c8a8d052225ec0284291843213c410c8289016a0ce41f883df0b86014210cc295016a08640938b3508062a345c280e70712045453e853b1715086614a828b01f20134590805104320a4423184be852328bc119c107022901464fa8268809b12bc14a820f154e02d41f88051051608cc099808504c206740588b69009a134c11e4233852a014414885d3022608440c3820f154e02d41f8823307be0cdc4a4807b12310cde0ad81a1121225bc4a4803f127d08ce14a828b170a02d41f883dd053e0c0417f8337126209a42d184d3019e08cc084812714b6039a028c5d305120144249c7bd04d1014604280b1009a014414a820f033a24c405a83f10ba62da4148849307ba159c093810916f5159e53c856689270fc41ef848f872a13c2148c0b507e22be419c84230522124c247893115cd124e22e84928ba70a5410781c50229159e2b3832f0805174603f81148b8f166c08a41d9858e0aca01fc45903b200fa29bc4cf09960a2a01fc03f0a6e065a269c4d3153d16660f8860a8ab307c406380a9178900661a68b248027006400980b089ff)))) (q (q (q (ReplayFast.packedGroup 6 0x5fc54c8903144208dc2184025945210644d38025137e2aa429c81150a9e034c56182a880f312cc5ad89bf1402058c0eb8527025101de0dd8b4280e3269c4bf80bf007a257c4b18041038601c42588b4280e3070c150856d05d501064bf89a712be258c4fb8a2509620104021c1a116850106029801507ea010451380210a4e14d405c89bf096627d45148a09009a116451081dd032d0106258801507ea1e1c50480b906ae26fc19a8aa7008100f64d3803d142201e40218a23164e00bc5bc80bb0b4226fa021c079007a28444d380ef01e200b40218045834229c2021c49b0542289425684a7144e28a420a80430a06162c27e8a27083a00b405d89bf008a16840388b1302b605f421f8a01031213745428a1c808700b400a83f5017626fc02285a100e20d4c0ad817d06420ccc50081d301fe009405d89bf008a105400a895f12ba25844b18107021604144ef83a1098201dc04783e70af22b5402184410b0e1544297841f0a7e051c11084050406115c569404382560a641d682c9054615cc02180cb01ad01de05d89bf012a01dc05840f181de269c03c803d14222bac07885270a5614d42828a25094e28a405d89bf0222023c26980fc8223009405d89bf012a01ec07ec485141103c64fb816b025102fe05f8a1080f300f45088707134d00f601e80ee80a701ec03c8053141103be00a83f506b62892024c47508c217fa020ca2902c2280200ac049024600540208af300e625fc07780f1142205dc09e80fd0f5604ec2ff40fd824603f2078c125041503be024801508e20106020820d142204940fb4041824606840208a1101de282408880f100e60d544bf81450a4e05344fb816d0295053609d83dc829727dc26d812907d2288a0a2c95f12c60f7c29a87b3137e0cbc5124111824604440a58b81016a26fc0e681448297044453b807312fe08043c1414584021db2088c28d03d903be0208a11037e269c09180ef0e1503f638589a681e304940db40ef92be258c5c086088083049410840158092005401e847101de04940338a1112be258c53f804081df11c44af896314fe11c401e8a110d8a01062fe839d0bfd00f62588a24802b0124092803d142201240918041170202d44df879114ee0054284825b0c2500565c080b5137e1e4430f895f12c605541ef808904d200540774041807a2844274804912be258c1aa804101e20514131811101fa0f0426784e107be099417f8426828b1d8c1aa84e904da05141e084cf09c211244af896307be0bfc4988ab4828b108407e871f0dfe1ca42ed872c81e32844091825114ed01061aa803d142201244af89630082067c1ef817b01e203f4088c6ff03ea1ca207ec5cf03ea1d0a020c3550092048c4af896302aa0f7c088817a807b01240928041036e0104024812502ce257c4b1814b007a0f7a073cb7f0e3d00f6092826306aa083c091826504ce085c0dc8115007a26fc5c2832f166a039a01ec35506020a7c115820f0342028c0a2803d01fa2df4158414b824a257c4b1804d137e05140a583de828b2b8c38f40418092049410781670ec6048c0208b81092e02d451489bf028a28841288bcd14cd05160d0815b12be258c3048a09155214e427e8b53140208c41344041824a083c240812512be258c1ef804d137e0d54107822b02b6048c0a580570782133c2708757030a051450089f70082288a0a5c355009a26fc11580fd028b0fa42d6811481fb083c0ad8a2301fa27dc0208a010eae05fc3b940fd830606143b94041834204a4293852f0081015e1298a82808301040ac8144807b08ac0ad8005007a03f40a682c31402015c0c38183144e27dc0a585310a5204a41598a2282cf01240b3819f032206de5c080b50f2226fa0cfc28b1442152438686ff04fa1cb20c8c3550092059c091895f12c60f7c0bd80f1148e2e1c562873b0c76093438641678246257c4b1815507be059c5c0860904d213b400ac243060a0054551416792be258c0aa83df06aa059c0bdc4f515f60cb41c7840282cf0d540aa828d0246257c08841658bc218f20acc1e314520cb45124155851a0a2c51081438c5215f4312411189da03c6592853701e1014e4fa89be809304440248a1100a6049c0b38155028614dc1858ad90b4a1a420a1c77b03e2050a0aac70503e21c9a029c0490b7a014a0a1c81905a620b2029c04902aa0484508817b00a6113c0b28159141202a44df8485010a06440de864c80a7050c22683c300a626fc5c280b512aa1e620bdc781048a199a0aaca110e0a07bc37285f70e2e04841228644809301240b3804d137e05ec054817b0092049c0aa881905a620b42578b2082f701240b3804d137e257c4b1870508e229fc2548a0903be28a20aac1670516004e00989310c6101260f482090242182c0a1815500921d8c377852502f60a043c2417b8c8a09743a7404980920a0413d886d15761e02024c0490c8905560f0876a822305540888a110b3222840fa8800822305540b3804d022226fa0b3ca2102ce05ec3b18489175d05ee5d9878b0ef613cc45241678e0a1c9c244826f0ec61c5a088c15504220444054812710320b4c4168a250a6e150c1ad411182aa19643a6870502221c9a0aac12102aa284438e85bf15760a5c1418167137e1e4c4af8963148a28920b3ca1102ca07440ac81d5140228240cf8a2882cb) (ReplayFast.packedGroup 6 0xaf426c840b0812035c118847116ae10d4225821081df136420580f9045a08fc0a8810b0415036e09080da81af035c13440db81c6052402a820f077a038c070846f178d01ee1be8a3280ab136407180f9077a0d7c03d85f100aa08fc11e815d0c1a10941d0811b058a0984206840b077a0d7c4c580ef06ee036c572415d89b203e41af83bd00aa08f411f834107de241c0ae813d02361114225835912d50576130891680ab1364218814f00aa2d8409e414981c22ca45bc407b877a0d7c07c841b01c611c4239814902da2c640e3814f00f618342128b31178d01ee0ad81a10456246c4ac894b128201ec0e58194829305f4239847101c603e41de835f029218345bc4149837e068420d893b12b2252c5ab897108b205bc214894102ba05245ac892482df25c41cc855312da05bc371417d81c204520bdc721003e222a071c0f9077a038a0bcc1010419038e0718b94829b066c134411382261b52096c4cd0bd90446054891c820304b40888abb08e612f4092812109fe24c423884b9149a05e40a38295055e0d6c0bd818502021d1432187470e0605f438a410194f604045638a19048a0532080c1010c8906160c282a50312218409587ee8313131c59b857907ce2094363815311e506160c28a19145a05345638486830b2cdc2bc8a4b145a09143c4417b86b605ec50c8245047207d43fb417b86b61394516412d8b7a0a0c2404111824a05ec096882d02f604b43a7812102220a1c47f86d101d60854290853d050611c4133819311f504b60bd8111050e06441038205024204b432482550dcd04b60968185000606220c8c5bd022106260c488310256237a0c4c3b107fe15e416082550edd061612a8794825b000c096417b82220a0c57b817b024208d20bdc121003e095c12c863282db0ef4502813e822305b4088871b02da044409082590c7105b6092816d022205ec23881850ea61d3c3aa870902fb0ec40be4185849a05ea0bec5d107fd05ee0b681110242192432283af08e204062e6810082db04942398111024211c40b6824d0ea61d3c2eb85d50e120ec41ff862103ea188c2bf416d88e218dc2dc86ed0c9216dc32381f50ba61882088c17b022204840b6812510d505b609285130d1e1f14075816c82f705ec0888121024a144c07986d1105a23fc263855508e20f642fa88fa82db0b4c238847311ba236440c816d0aa905ee088812108e6049412686ec8223048400f81110d26000c42a83e70af202dc3fa80eb042a144c43941118a26007c001812d076208ec088417989020a5a0bbc3cb021d05c60f387b682a7054c0b6c3d9073d05ae5b8834682cf0a0c1334163815205a428c412d824204b4341812b0d7905860e087b682b302ac30b4111822223820aac4490b29053632e823882972afc34a4147899a0f0c34e414593f605c44c1413b8f0a1d4209cc3e307c20a9203ac0750a21023e04786d8817702ac05d412d8c96007c36c412b818e16aa089cb890d75044619488348217098c2a641058f5a17a43f341018c96191c31c85a90c6d03f60ff81f50ec9015e146805680ff13b403f40f186ca0f7a077c31d07d1035e099866c8197133455540c584f20a4c2a28101016e2b541e683cb16d5030e0fc80c2817f0eac56e409381560dcc2838093126d02f60fe8afe81770ae41d983ed01e613141e785628163096443f409584b2222a03bc0770d41023e32582d30d7d01fe0628a4680f30964395407784b2229a038c2d30549014e455872d05a62232025c5470c75012606385450875011e4ce80b913650106497894f0362245201ec1c700fe2d02016c2c706b5009e023804a804b042c08283a0804329cc1ef401782262b2a00ac1b90be500065128001061e257c4b183de800300540008a25004a005c01081c70052257c4b18b388043005c51289f7142200a41fa80270b5e282401e80211451009e1fa802d144e05bc04681a1037e282401e8a29094e265c1ad89bf058e0b740e6807d144604b424180270a4e0f8452585350af6065c2ad845b061900f60168a27082e05bc01e82c705ba110451185890a5204b201ec1cf005a289c24e816f06a6165c1908a2314a21194096402d895a19f200bca25002e009625881c50cb1005e1ce80168043129c53a4017944a25fc50889f707ea00945138017058e00b42458020805b105c0b6852d0aa202f4029401793ee105c4bf8a1102da0d6c2538a2907d2288c00b84410b1214a409480bd034217fc26889be804b27dc50884ad004a068402440258632288c20c83f5095a0d6c163816d011a2d1c24180270a4e0f8452585350af602f42ad89bf061a009417b8a2909a61eac5044001807a0004511802d134e25fc05f8001144601040e18a6a8083269c4bf8041017d00b616e8a24800301c4000802d008a00f403882c7000201dc4d38a11144a0b945138415002a0fd403c8a0900f602ec4df80251452134c29c858b02f2110203cc02d09cd01de00080710047070c09c400180e2269c01e82c7002a0fd44fb84190002284451282e5144e008c0b7852d0aa202ec029c441137e28a4012c4a7132d00064d389f712be258c00081ab1412289425880768003269c01e807100a627dc163801507ea257c4b18a2509620b941718a2700ee282403c8a29004a05cc22c895f12c604a4293852f0a6a00040cb8a0103ba)) (q (ReplayFast.packedGroup 6 0x1aec31586d5097217240a34113820205a408984b90142118427b826905060772089c16d07ea0a3408941698c8e000c0b640a380921a02004c12102460004004810502d2073c129893102d2240446f875307c609ac3bc88f50356015405141cf91122e244534169834a09ac0018728829309ac0d240cb848208e2004c105097a032c45480091135032e065826b0001032e25c8931078e06940d880db02920d6c4b4816913c2040c065416981a62ac459e4149897224c40a3c147036100263948803050200240018888801302a4307813710fa05a45ce8149001106860d081ce839b06840e6413d834204f20a6c14d001106ae0d580088217042c0044101820200220cfc19f001107c60d0864c83df068419e41ed83420cea0f5c1a114fd07a60d085d883cf068453a41e5834217aa0f1c1a10bdd002e0d0800a83c32ca400441df834228e20eec1a10bb905060d0814083b711b400441c3838600220e2c1c5001106fe0df8008813f027c004409b813600220dec1bd001106ee0dd8008833b06740044097812e00220eac1a10415074e0d0820c8393072400441d1834216420cdc19b001105260a384b9029106c60a4800882db0494082c62f02da040408281b1039e0024133839d052a17fa0e7c407131a11840a241b182da0414080800903622c6457581b1020a1e1a0d8c16d020a040408a826904ce26342b4410582da073c14a816d0e9a073c41580a9020200240f581d10a2623f408282690b8614ec4748497016a1992082c461020217ac1308009036204142808085147226d4485891f07bd073e0b6851303a209942e1853b039d07460b6828304ce144c47e874d10560a0405481cf0a760e5c1ca8a1f1241073e3a6882b015223f4140862711d105b60b688fd039e0024450862f03a223ec26584b90292094455b8b4b0d9d074612988a082db1d34450827903a212f441588f30092031c113856b02da072a0e8c1cf001223ec169847311b1073e0e78239048222820e7c8a104d620ac3b188fd114201243a641cd94ea123c5a1416d86ce094c1358251049e23ec00486cf0f1a0f1c23988d902da01ac24641cb86e21a141b7416d86ce23641f28371054205b424641a588e600220d1c949039606940d1892e8397253c0d4892a838f06e411189d7035a26220e0c223130d06e60dc89a1034a26620dcc1b3035a280a0dbc1010aed06c6080893c835713fc5d4410b89fe042a0cfc4ff0c41065e27f8442832b13fc264419389fe2c1a0c8c4ff0735062627f8ae6830b13fc3ac417389fe2b320afc4ff1569057627f8af4826313fc098415189fe293a0a4c4ff1499051627f8412803b13fc00e4139828a05cc3b04105820217ca073c56701cd036e1f8835712d5035e499893507bd0306238800881471d7411c4067815205aa014c13907f90026014876301ae002406080670f5a000c3e783e70af202dc05140d782a2019e03386ea81471edc06b40678292002603381050146002412086608013019c004810504821baa004c029018204f406d8af10052030408283f3022a000c0ae8b390012057c10d840f004213ec23a415f87e62f6a0aec4cb0b8609a421984f0827b0fcc1af8b1301c204f2033c0291576019a082c7630053028c01480c10ce21bec082857b14c605743e883e3003e04843f38067097a036c0af82a30f922b0c06982410f5e17042ce415f81820e941b4415d800603020a8c01f0181041601480c114960f9c59680db0fa20aac3e440ff8896154a051c0c107ea028c052c0ff024d028e28980a300521bea051c0ff0a260a3401480c1014a007c25e87e68053028c08286350052096437c410581460484033802904a61be2051c0c1003e00a400180a2805300a425e80da81471f3c09580d6805300a406083a507c20fec2c2854b02a2019c0af86e8805303041d283e107f615ec531822901a60da40ae810501f215e40a8806704f21bc422884770146061424f83c7021a028c14e80c100061d6c08a8b6300520074041879b125219ea0c2c0c1003e0e941f083fb0af206341b980030fc61f4c3e782f10cdd04160a88067031203041d283e109c606140c8801f020906460a486ea831309e413986ea830b0574060815100ce06140c4818d87c21de427c418981820e941f082390bd21bda0c2c93102df13fc23485f882bf1de421d415d81820fd4093815186ce0a3456d4149848e1be2060c37b018104f6189811481830524335812100ce030412087a88183057c0ae87cd029219ac2d380c101c2036c1f280d302a21f7c1e380670dea1d8c3f080c7049e15ac09e805106e21f0c15086ef02db114c580415f829219ac2d3810701830d8437a80a9029219ac0a887df01f20f1c0868059022a1d8c04687e10182031c283415d8b4e0d8437a80a908de083c4ab853b016a26ea0a8c25300cd052607f815101fe05243dc4151863e019a0a4c4bd051a029208dc3a901df295c1c240db81b60dec3ea40db8de6036c3ed80ef0f4e2cdc2bc800307ce0a92077c0ef0cd2094405240ef81de007c3ec83c7099e179c2f28b21097210dc2ce830b02aa14243ce87d7149e1f040f9813907f1036e06d80a501b603be090806681b71d8c12087a681af057c3d040558242036c02a80d70be2082c0a7806b0896063206bc0e300aa036c1af83bd01f2183435b812101de) (ReplayFast.packedGroup 6 0x2b412988c6815b138c05681271262094c1208057109208040c68151018a22f413581aa802704c424d8931002604b423784bd01820abc234819702be106c135896312be288c51381e303d6105421e8a09021e161c2548535145205a4351413189ba04c4099c4dd055904c6129812d824e232c39b82b701fe04b40e88578825b292c1f388bd0aea22ca093c00b10f604b40938732825b002c43d87630482211a093c127024a1ab201bc09b006d049e09382531185049e462861902de04144068599018e11ec2da412580160292080c00b08f103fe08088b7024603fa080c72f024a22ec080801f1171049600188ad0256202207fc0ff0d5104062798289108a002c120887681ff002c1288876819f002c09340bd81f203d410d40ad84ea09e441a801f1761026612184b912620612048c93104860f1c0968166808b0bd430e403d90621d4c05788ec8017049404880990016011408081150a2602f42358033007a0a5413280cf0f7a12dc03981b3097e14ec0728375026206d452c81d303260d641cc80fe8133002c02287ab0065024604880450202002c2358033026605541c4838b03d502460228101013202443d5803d0229026605e8178808b040400581df0a360112048c0330015021650581ad135900ce0dc8033034a11bc23c4033806602b40424033834a0c540488b5f0065024604c831504ce0f7c1418090837317fc0d24151881205420d4c1230145068e12880a2807b077c57581df0915003e0d4846b0016076c2308469141a2a5c00781a2802b00540d9400f8726117401e800f0a81068e23c81a283530e740ed8461032327e451281a9141500c61de80310321064e0f3853b092d05261888148814301344e640158372064c0e081b908c22c940c980a1061e001c09283ef07be11e400a41c1964a118418d80a08373064c0928479021d064e1e089310972198c0c9415582aa057a0dbc4bb028906d604082fc82ef1d741e6817683670d7c52a41af8606013a0d3c4bb00aa05120d0c28b0f7a09920ccc3c102aa12e40d8417b88ba0572038c28100e1059e22e815e82a3015425f4021952e2a840104147910602ac390414182f6221a09fc9f9036a26b209ac4cf07821382090c15d09e10326064850b0afe0f9a020c9310782010412184b9025a06c2020c3c11262003412184b903ce04b40a84015802a01040d981b51255044617a80af1691035e2b2832a817b11bc005400f817a003c1af81a5007502f6300800e806f025c00e400f873a04541b1835f07260e2401b829105da04fc22984be801702f406b878701ae02f408081f104120484007800113ea06dc23081e9001604441af81eb12161dc436e4111820202f409081f100162e8206bc00b0202035c0ef811481af04040058aea802b005402040bd801602b4042810103be035c08881b9017a07040808111015a002c04281df01ae06cc0e34111941202f60058101017a17ec05e80ad0016021408081df01ae071c4d140d78202059c0a040bd820202b40d681a7142102b614a8266806724e449d83de802b24440d7890c8017002c3d58101017a00543af80330bfd00561ce891680170404005801503420e7409a80ad07be035c4af4015852a11a400a826681af25240d48938815b0f6c506895b01ae06a44a3406d82221c140568740804f009c036413588be028208dc2190805043e08785fe800f07c400384e6821f0e7430140ef851e284a05ec39d0345022617a8275015e051c08e842f07060c9201ec033007902164c581c880e704d425b8144803715c400d85710aba15ac2af82a307ca298405c8b2a80e302bc23f811a80bf094c39b4017802e048c128805f097a094c324405f802e048c2378af304a20abc38c8a2d018207e42588a14802f0944044805f15e6048c0388017010a0064191867280e311bc1fa81650db61a2200bc01700e62bcc091846f07ea0abc05e80710d9502f62378123017a1af435a84c3015603bc33c40bd87ea0b4c15181dc80e7022413c805f024611bc1e082130d1a01cc345408981120e8c201834d04562bcc091828d08de02f425e807e817b0de40798279049202f41d382a50b3e1b0205ec6a70b3e1aa2044c51f0ade03cc13c8af30246022405e8019097a0924237810f0d4e1aa40498610821f0ae435a80510d8102f607980890a3e15bc579812308de0fd412481650572092c57983f508de048c0b286c30d7a0c8c02886ca811302f41e983d1021d005e579846f002e2cd4191835f07de18441ef8115096202240cc40bd87d6131c1c3851e80bf017c13c8251024611bc1fa824f0ca60b4c32d80190caa01ce04980c080bf09440918af300e618cc31e805f017a2604255834d130a190423f863683bb28b41a680b50da627220e8c0c7102103be140847f01de13aa0ccc1df1315061e53784550c6d02161f7834d030e021430881e503a20e4c0f64187869a100c0c3838d03de18420c3c797067d05b60c3821082d3116403e819882930cb41824147816e15e4290856514860de458a400d92620032089c2fb07bd028e05186d70226144c35041138196028c3b186d68147051c323811301461a820a3c647028e1abc0a486bb0c561b5425e86c9055e0f94151805112ca259c2b883df0aba0c220a4c11302921a820a3c647028e000c24c8104828f044c350826b0c8e))) (q (q (ReplayFast.packedGroup 6 0x6940408089048612e423b8185017b0fd41ab80b50686273c054881e811323d4039cac113362b0c0698073043900f64988001034a020425e81ab00fe10ac216849104a6237c41888ed007a0bd405e8089020902f652d80e91691021600081a48103043c06587630012028c128810e80ff00040cf407b81f6034203bc453000501ae498819880770004060401588fe0052017c34f000500960128a8f007604bc0008533089606aa012c03b025e00040d584bd005e00940078533031e053c03f4033834601da017c00103850096007803b151e009425d8001077206f408680bd04d10096070803a801f003c08389310002003c017850f00c6045401b836505ae0b7c16e806b02460b840ed80c10a2a07140df81a7097a036c133802502ea057403d8008801f165c16e8515000f2cd40674001800e00042ab400783fa0006003800f020200042588084800f001c0078101096204fc512400f801e02040f8400f806607540fc8191001e07a40c182051302000c5478a31059628b2019c39d006508161c8860105d507ce4d4897313560bac0f942038692000a0a5c3b502960daa0fec39d000e180a0fdc3c50005052614d80028107020c0a441f9896204020fbc2ed0005009e5c08002801708040054025804a009a0f9c2cb00050196032800283df034c2e0800283db0aec00141eb8cbe000a0bdc3bf000503f657d817b09e9002e00580fc828f002c0a341a1801606820a0c00b0281079e00585de82db002c0b641cf8016073a04ac00b012901e6005807880ef002c03b407f801601fa029c00b00a5012e005804a83cb002c30741d5801607520f1c00b04210786005888c83bf002c3bb41dd8016220a0e9c00b0e410746005888a839b002c44441c98016221a0e3c00b0c0d070600588948373002c44b41b580161ff20d9c00b0d3506b600587228353002c44841978016227a0c9c00b113105e6005889c82df002c36f416980161df20b3c00b0efd0596005869882ab002c34f415180161a1a09ec00b0d4904ce00586148263002c3fd412d80161ffa095c00b1001049e0058802823b002c3f4411b801619d208cc00b0e55044e0058726821f002c39440ff80161c32073c00b0e49035e00586fe818b002c39640c3801618ea059c00b051502c600588aa815f002c42040ad8016228a053c00b1135029600588068127002c45440718016229202bc00b1079010e1758002803301ac001401784ea02bc23e8351023a02cc217838307ae0c9200ac07107b202bc0388285014e0f54290838101ad004e0058804801b048c0d140038026043c009812700861cd40018043002e23241f981cd0019004e0218017002a004c46481230082015c05140138016003400b801508de004c45a80a5003203fc39c80e70125029600b801302461acc12c88ca80270104156400d8026005400681270086005c05288c8801b00340218017002a004c464804100af096c463400d8086005c00683f502461acc051804108de0592006c043002a049c02b800d014b203c39a80031162022407f801f0132231a006c057002a049c099800d0d621cdc40880030c9e22cc45e8089149603fc2bc85e3016e1edc42440578086005c00988c88087010c00a824900ae010c05280150e0218f41378123024e02c40f080e1015902c6052801500861c041378123024e193c056c18d0e61015e00a80ad04d6015c0918127014a04f439883a507c2005402180c3049609b42798736815b029431e804304920052021c0430e1e029605282410029029602187eb0086015c05286890246049c00a827504be03fc04c82531091029600a8043014a049c5208579016e09243f582750b75029600a825b00ae010400a80430492212202bc017002a010c120884a8087005c0218015014a015c09384bd117e159c0c640a5802a010c00b82531195017e116815e80af005c021812301621aca021c00b0a460294291805700860244056873701522042021c1270c7a007c0218b9880af135c0938057002a0314048805e818b049c00f83f30122186c06288bd06be0ef407081a701c6044c5e340c5802a049c40882750319015e31e801f0d62010c25e80ff0d560e945ef404381321ac2009c0150c22004a00bc017008602c433b4043802a048c0624017802a02c40218017018a004c05140438162005402b8043024618f41fb85c5002a09ac12781990ca1010e00a80b100ae137409380c50232292c0214119802a0314058847b04ee15e408c863c821f004c00a40b184a20052056c2530029015e00a80ad024e048c02b40ad802a0fd40564017802e06a2021c6b1097a1aaa00ac00b002a049c021871f016221d41f187f9022e1d8c41b40b18016005409380030e3d010e005871f002a049c001800b1102005438f812710ea04ac3fc40158016046c0208881021e21d400a80ff02461a5c38f80eb0ff202ac10a847f176d005600581230d2e04b400a80190161005608783ef002a010a096c00b02461a5c30281db02360f0412a81550ee9046e005812301621a5a087c10f05f20d1408d410f80161c7c237887d0c0a03fc0878881034a07ec235815d09e20c1c23b85b4821f002c38f846f10fa03fc00584e301ce0c9a062c127018a02b425e8731101604ac00182a4815b004c12980ad0e6d031609384e3002600242d1818c815b) (ReplayFast.packedGroup 6 0x3961db814506ed037604a8078803b037407280e9036e02240d7801c826b025403c80170c5603060a38012812b00041e08b25004212f449880bf012a039c0a3812c812b005c1e08001164a008449880bf020206541f2809501d6035406640bf80b20174040409592620f0404a809309c1025600b80d500ba10041228437026a03fa00ac119002a0702041c25902f1005e00b814102ca074c04a81d5010606f40c58a4103c215fc2c181908107005c0a0816503a6020c05f806b03be016c06040bf802e020c0f0814102ca074c0a981c88107005c0d8804100fe02fc0e4840302f6020c10d40c1802e05040b281e10182051e0be80a9050205aa05fc017028205940e981b1008203f40e4826d017e080c02e819b041a030205fc017036203f403f84ef04da05040b2809503aa074c075814703ba0dcc5a4856b079202fa0a9c4c302a6030204ac0170282059425e80948283005c091819903aa12f40a04199802e048c0de8a4b0afe160c0e9818b03c206460608017036205f401e418b802e06f45258579018e03020c1c1fb021d05b621b81fe82bf017410740cb83da080c0654065805a00840324131805a04c20a5c10102bd020e22e842302be020a0a4c2030305020604981f7010212e40c840ef81de283a098c0a7004207b40a4408583da029a01ec07f005311dc0d140178482094400b8029007a07940c580850a460662042c1f1029607a4024c0c70b26068a01ec12303a200f40ed805504f2084c0ea81ab0262012406385590ad6164c02c8253044e07fc0f181cb086e0b2c1e382a103da07da01ec1230122094c0f14029838e048c0e740178052076400b81e704f200f425e8084802f07640b68017034a026401ec01f039900a60f8803d00aa075401485850a1a01cc56180d3022a2cbc0a6413f81a606fc08a4085831a075201dc03b027d002e042800a81ef03dc09f402d810a00b409f40a7827e02140534045808a04fa041c083027d043e042810e801f0214007407d80fa04fa0c1c0850305005e00b813e84372e9409f4147810a051a0a0c085028105c60b8813e809f013c09f418d831a04fa0b1c163027d054e0a9813e82b3056409f416182c204fa09dc0850275023e042808e8433129409f4095810a0252029c08500a5012e042804a82eb05d409f421784fe04fa10ac37f027d084e366813e84230c9c09f415782ae04fa107c4df027d0836168813e84171efc09f4209962e04fa103c2cd027d0816167813e840302141ae41ff894604fa0fec085152107e65a6813e83eb07fc09f41f1840204fa0f4c47b027d079e042885683c302140f041df810a077a0f2c0850d71078e04288da83bb02140ee41db810a23720ecc0850e21075604282a483a702140e941d1810a1cf20e7c0850d1507360428854839302140e841c7810a21420dec085039106c604281c68357021446741a5810a213201fc03f027d068e250813e833710e409f4165810a05920ccc0850d7d062e042863e82fb07d409f416d810a1fb20a5c0850cf104c60428818818302140984093897202dc006406581260dda004c03300ca02240608009000505160128b3e802b00540094139854603540a54121810a06643b184928177021415c80bb04e203cc2cf86bc821b09640b440fb815a044a06dc1ad003e0702068cbcd0c6e09dc325408b8336022a056c08503920b4c05640cb82f603ea060c077011207da01dc49b007500b624d802c814f126c1ab408389362bf203ec49b02d9013e24d8410807f126c24a403b88460cda01ac035033d00e64d880b9132900be4988120804300e40048203016a00bc1f780cb007600842e3403b86be0ad40864031810a166a005c0e11521002618b8009056a171a004c009038a067a004c0390076036c1f8813901a2030406580a7004a0514004832f009d00260df835f00120fc42c78931009e020c018818b0016281c4be89bb13fe286c03e803e80630d7c01880ce828b0c5c2e3403b862e00ec1ab403182fa00c421883a1096a051209cc0250072032c0688138833f05f4067410d9232242405c892280730c5c01a81d90072045204fc10d092201fa01ac035013d053e04281d8817b02f40a7419987e61822012c08500490646498800c805302140144069810202f40fb406380d2018a0c7c1ed172d060e0bd81ed021d018e031801c82eb126c0f140f7840207d40da40f581ee03d401b414f8102000a097c0b7025d015602a8931021905361e38b0c813f027c0ec413f80760022097c08101f5049e01981ed0005043e54d80e8820b04143dd401b874e006a021c62d0085043600081aa80d70004035410580020532080c00103b5000e177800281f70b9c00140e985d2000a06dc34b0005034616d800281970b7400140c185aa000a05ec44b000502de2238002814f0b6400140a385c6000a031c063000501a6034800281270ee40014089857e000a040c2bd000500ce1e18002801b00040d84009801a07940408001006600240918105034a01fc0e78477013202f2019c0890066033a044c081001a028c044857901820fd42b58093010a079a049c001097a0694053836d0399022604980a301d602dc04440c194820412044c215024d00ce0208032807b0fd4067400d801a00240d1400d810200f400f800c807b00f4006c00d020900f601e89310002)) (q (ReplayFast.packedGroup 6 0x65408a810300c6002a00ac001008e0ff42bc855f0012005c498857f0b06048c02a8015003e0f1c009811501a6041c561873f0e96001c0ff84370261007e03980330e91005602383fd0afe160c02180291779002600a80550011005601a86fc80130004381809b04da099c09f8ac28007002401880030082005400f805500e600cc413401592620f1c25e8091002604540698ac31052021440d803b000e00543b4401f803e0f1c49880910026068408a401f806a007c3fa40138002010c04680f5015a0164231400380620024067803f0002001c009802b0afe160c01681fb03da058c02c8003086e0862018c00900820124003802d00be00c40248099105a07ec003809900be00d44358bbd06620a2419a8070809300c402f803f012220b201fc0a9014e0272011c03f004a008a018c05d009207e410b804f02fa02a40538031016a02844e0404f809220bc03e881c8093017c0038049105a005401d876a8093012409d8007002a00ec3c740498002001c03c802d018e083c0fd859300b2016a020c009019d0056000802d00320052004c04f0092048c1fa805f0082172c29186830d261edc004851d0d86298c04f80510d95013e024812307ea017c02085cb0202057401386c3009e02ac5a480ed0a461a4a024c12307ea01bc024817b004e02d422a80af1262024c03489c480930124035c001164a008425e8043024601ac0ba8339142a25f4029865680930fd402f8123011e1a0c0f4817d009102be02f808f00fa1b0a004c0bb001101160688008802f011400b40ad8192005a00dc01b002d029615380168137063400440978a2e005a04ac6e10011021615b800881070854004405180a2005a03ec213001101de0ab800880e32754004406f979a0022033c205002d017e169801680bb2ec40044057931e005a029c2a3002d013e17a801680970f9400b404787c6005a021c1f1001100ee127800880730944004403584820022019c253001100ae13a8008803b000409180351625002e004800103e2099c00581430376284a005c0090002099c0ce81f101f2017c0ba80ee800f001c0048001038600ca003c01d0056002c00381fc805700ec00081c50229007601d8001009607140ba801d02fe00e200ec001009606ec0ba815b038a007403e8b3f020e00ac06780cb00de2cd455e40398302010c0f980b9130100764c08047007200fc05c81d70a4e0072025c009009a28aa01fc9af044a26f2011c00903e226dc2c68023008500ee004803383e22862017c365006e08ca00ac02d00ee04c2009c3e7002d002600080170012004c00a804109961d8c04c80570256044c0d480f30221005600b8931002600540388123078212f4592813d018a065c01080eb07ca035405f80cc801300bc00483f50026026409080a712d100be00483f30026040408a87630132080455181048013005c02783f5002a00ec009804b0776065c525857b0ab600fc019813300020f8c0808115011a0c34053807905e60fc40788189006e02dc001800900b200ba027c04b002600fc0198015026604bc0a5404b8076012c15a8114809712f4009403f8076000401f814f0136045201fc0170076004c00a83bb026e065a01dc0150002034c052801707ea00541f3857f0b061614286857b14c6031400982050416082410c81b900b2023421b8131033e049c08f8196805f03240fa81668027005c01d862b002a02c43b180af007600bc01f83f50246004c025403f805e00ec05683ad007e02ba017c017015e00ec01780ad07c6013a017c027005d004e02e81610025013e08b8012807f1584009403b823200ec017801501f624c4062803f01862b1c04f80e6807f00ec0008015018a24c4017824701fe00fc07380e11626038c25d81a700ca053c0c2818e807f005c01d80fb048e03fc103808503de2b0a01dc01507ea014c00b81230232030c01f83b7007605ea01fc017024600bc08c89310186100c101809f0077081c041402f8002025409183f5002a014c080802f007e013c01d84d5085a03f41368097018206cc033805900ba02f2060c01707ea0054029812305ea03040558b4901d603cc0a840c18246046407f824d018502f60bd8002812f02541fa80150a46014a033c1ad036606d407b8066812b03ec00b80db07ce15e42af804501ae18ac00940858232095c0b74079805a0212031c02d03d6029a02dc16d0005005600b8015126201e400080950256035c1f381770c5615e408e80130abe03e402a84cf02b204b40da813703d6016c1b280d3029a045404b8062812b005c00a80790002025407d8113097a083c0b88281018e08440c9805900ae15ac2c981a9029a07fc0698437023e04c40934095802e05f40f483e70afe160c0d14015802e01e400a811b02aa0f9c2bc80c7018501e600a8123023605f40f48123002a01240614069960a02ca02dcac3025900c605381f9142d000e001802103ed00560928095002a01e200ec991025226a200ac017012a0074315800100b600c400a806903da05ec0a480e9013607f408a406980b20302018c0170c5600c202dc017012a007404183e501ba18ac07580150272080a018c15f0025007604a8001076e24c409a805900b6017400e802109760034034810c803b005c09a805d00b6016449883b7012a0fbc06e862b02d202f407280310039) (ReplayFast.packedGroup 4 0x72001400480030002001c324864b098600143208637008a025a002c0030002001c324800b0c96001429180948017000c00080070c9218dc03b8083004e16cc03a86448013000c00086410b6e01fc23b80090b26157c0c380568013000400185b7008600f2003c0050002000c31b806700d6009c3204005819e00060018001024600b400380090e82007400587448003003c0088005001a07ec0448001030603a40708055004a2a8c10f4001800200340fd89310012048c010803301021d3a007c00112620024091800f022a00dc03d8012801f048c004893101b205cc0078001006e022c053806d0045003e0008123001224c406980e10e8a003c0b9810901be03640068043010e005405383f107be042c0268956802b043c1c9839907bd003e01680a5000e1d02006c00d0012048c0308014801b00040048123001e2c4c3a28931005e00343a0800b0032005601d86e4801b005407c812312620fc40038079005a028c2d88341001900560918009002700d438b400b80960e9c029801b06d10026000804707fa15e42af8009002e048c00a800b01c2019401a80070e25002e02383fd126215fc2c18043007a000400a8931024602cc00f826704ca0f1c0ce85c30026)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17968 : (runProg 6 (evenMask 217) (s17968,get4 s17968 0) p17968).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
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
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h28 h40 h64 h78 h79 h80 h87 h90 h93 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u92 := (R u28 Z1413 28)
  have u29 := (R u93 Z1466 93)
  have u94 := (R u126 (R u93 (R u78 Z1555 78) 93) 126)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u122 := (R (R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126) u128 128)
  have u118 := (R (R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126) u128 128)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u114 := (R u122 (R u118 (R u113 Z2553 113) 118) 122)
  have u54 := (R u118 Z2734 118)
  have u58 := (R u122 Z2946 122)
  have good : Claims4 f s17968 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5546 u87 87),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u8 Z1221 8),(R (R (R Z7538 u64 64) u94 94) u128 128),(R u8 Z1221 8),(R u8 Z1221 8)⟩,(R u80 Z2479 80),Z4498⟩,⟨⟨(R u65 Z226 65),Z5760,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1592,Z2810,(R Z4975 u87 87)⟩,⟨⟨(R Z587 u16 16),Z5870,(R Z587 u16 16),(R Z587 u16 16)⟩,(R u109 Z1931 109),Z3372,(R (R Z5226 u79 79) u87 87)⟩,⟨⟨Z1022,(R (R (R Z6873 u40 40) u64 64) u128 128),Z1022,Z1022⟩,(R u43 Z2222 43),Z3762,Z5385⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5569 u87 87),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u28 (R u26 Z1310 26) 28),(R (R (R Z7775 u64 64) u94 94) u128 128),(R u28 (R u26 Z1310 26) 28),(R u28 (R u26 Z1310 26) 28)⟩,(R u49 Z2588 49),Z4652⟩,⟨⟨(R Z296 u72 72),Z5779,(R Z296 u72 72),(R Z296 u72 72)⟩,Z1731,(R (R (R Z2864 u40 40) u54 54) u64 64),Z5017⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z6138,(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,Z1996,Z3464,(R Z5269 u79 79)⟩,⟨⟨Z1095,Z6971,Z1095,Z1095⟩,(R u107 Z2241 107),Z3860,(R Z5428 u87 87)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5669,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u28 (R u26 Z1414 26) 28),Z2651,(R Z4930 u79 79)⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z5807,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,(R u107 Z1827 107),Z2999,Z5036⟩,⟨⟨(R (R Z934 u90 90) u114 114),(R (R Z6400 u64 64) u128 128),(R (R Z934 u90 90) u114 114),(R (R Z934 u90 90) u114 114)⟩,Z2048,Z3582,(R Z5293 u79 79)⟩,⟨⟨Z1133,(R Z7146 u40 40),Z1133,Z1133⟩,(R u107 Z2274 107),Z4082,Z5475⟩⟩,⟨⟨⟨Z175,Z5693,Z175,Z175⟩,(R u93 Z1503 93),(R u118 (R u113 Z2714 113) 118),Z4954⟩,⟨⟨(R u78 Z498 78),Z5836,(R u78 Z498 78),(R u78 Z498 78)⟩,Z1879,(R (R Z3103 u92 92) u128 128),(R Z5199 u79 79)⟩,⟨⟨Z992,(R (R (R Z6599 u64 64) u94 94) u128 128),Z992,Z992⟩,(R u109 (R u107 Z2139 107) 109),Z3682,Z5324⟩,⟨⟨Z1165,(R (R (R Z7282 u40 40) u64 64) u128 128),Z1165,Z1165⟩,(R u45 Z2330 45),Z4330,Z5502⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5552 u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1245,(R (R (R Z7604 u64 64) u94 94) u128 128),Z1245,Z1245⟩,(R u113 Z2512 113),Z4564⟩,⟨⟨(R u65 Z239 65),Z5764,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u93 Z1611 93),Z2818,Z4993⟩,⟨⟨(R u80 Z604 80),(R (R Z6026 u64 64) u128 128),(R u80 Z604 80),(R u80 Z604 80)⟩,(R (R Z1964 u40 40) u54 54),Z3394,(R (R Z5232 u79 79) u87 87)⟩,⟨⟨(R Z1037 u92 92),Z6905,(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R u107 Z2226 107),Z3794,Z5400⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5576 u87 87),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 (R u26 Z1321 26) 28),(R (R (R Z7795 u64 64) u94 94) u128 128),(R u28 (R u26 Z1321 26) 28),(R u28 (R u26 Z1321 26) 28)⟩,(R u113 Z2605 113),Z4672⟩,⟨⟨(R u8 Z308 8),Z5785,(R u8 Z308 8),(R u8 Z308 8)⟩,Z1755,(R u118 Z2870 118),Z5022⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6300,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R Z2021 u40 40),Z3489,(R Z5273 u79 79)⟩,⟨⟨Z1100,(R Z7016 u40 40),Z1100,Z1100⟩,(R u43 Z2245 43),Z3875,Z5449⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5677,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u28 Z1419 28),Z2663,(R Z4934 u79 79)⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z5813,(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,Z1840,(R u107 Z3028 107),Z5043⟩,⟨⟨Z959,(R (R Z6446 u64 64) u128 128),Z959,Z959⟩,Z2080,Z3618,(R Z5300 u79 79)⟩,⟨⟨(R Z1142 u94 94),(R (R Z7157 u64 64) u128 128),(R Z1142 u94 94),(R Z1142 u94 94)⟩,(R u45 Z2299 45),Z4106,Z5480⟩⟩,⟨⟨⟨Z182,Z5698,Z182,Z182⟩,(R (R (R u93 (R Z1517 u77 77) 93) u94 94) u125 125),(R u126 (R u118 Z2762 118) 126),Z4960⟩,⟨⟨Z512,Z5843,Z512,Z512⟩,Z1885,(R Z3235 u64 64),(R (R Z5208 u79 79) u87 87)⟩,⟨⟨(R u28 Z998 28),(R (R (R Z6670 u40 40) u64 64) u128 128),(R u28 Z998 28),(R u28 Z998 28)⟩,(R Z2176 u58 58),Z3688,(R Z5334 u87 87)⟩,⟨⟨Z1201,(R Z7414 u94 94),Z1201,Z1201⟩,(R u45 (R u43 Z2393 43) 45),Z4349,(R Z5522 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5556 u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R (R Z7659 u64 64) u94 94) u128 128),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,(R u113 Z2517 113),Z4576⟩,⟨⟨(R u8 Z259 8),Z5769,(R u8 Z259 8),(R u8 Z259 8)⟩,(R u28 Z1636 28),Z2830,Z4998⟩,⟨⟨(R u45 Z633 45),Z6054,(R u45 Z633 45),(R u45 Z633 45)⟩,Z1973,Z3412,(R Z5250 u79 79)⟩,⟨⟨(R Z1041 u92 92),(R Z6940 u40 40),(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R u107 Z2230 107),Z3825,Z5412⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5581 u87 87),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1397,(R (R (R Z7836 u40 40) u64 64) u128 128),Z1397,Z1397⟩,(R u113 Z2616 113),Z4712⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),Z5792,(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,Z1779,(R u118 Z2882 118),Z5026⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6316 u94 94),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2028,Z3500,(R Z5279 u79 79)⟩,⟨⟨Z1107,(R Z7089 u40 40),Z1107,Z1107⟩,(R u43 Z2249 43),Z3884,Z5464⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5682,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u28 (R u26 Z1425 26) 28),Z2673,Z4943⟩,⟨⟨(R Z455 u77 77),Z5823,(R Z455 u77 77),(R Z455 u77 77)⟩,(R Z1862 u40 40),(R u107 Z3037 107),Z5048⟩,⟨⟨Z982,(R Z6460 u94 94),Z982,Z982⟩,Z2092,Z3641,(R Z5306 u79 79)⟩,⟨⟨Z1154,(R (R Z7166 u64 64) u128 128),Z1154,Z1154⟩,(R u45 Z2307 45),(R (R Z4200 u79 79) u87 87),Z5487⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5704,(R Z190 u72 72),(R Z190 u72 72)⟩,Z1578,(R u126 (R u118 Z2775 118) 126),Z4965⟩,⟨⟨(R u43 Z530 43),Z5851,(R u43 Z530 43),(R u43 Z530 43)⟩,Z1889,(R (R Z3258 u125 125) u128 128),(R Z5215 u79 79)⟩,⟨⟨(R u28 Z1003 28),(R (R Z6708 u64 64) u128 128),(R u28 Z1003 28),(R u28 Z1003 28)⟩,(R Z2180 u58 58),Z3712,(R Z5339 u87 87)⟩,⟨⟨(R u8 Z1209 8),(R (R Z7433 u64 64) u128 128),(R u8 Z1209 8),(R u8 Z1209 8)⟩,(R u109 (R u107 Z2419 107) 109),Z4354,(R Z5527 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5561 u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1293 93),(R (R (R Z7677 u40 40) u64 64) u128 128),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u49 Z2532 49),Z4602⟩,⟨⟨(R u78 Z282 78),Z5774,(R u78 Z282 78),(R u78 Z282 78)⟩,(R u49 (R u1 Z1688 1) 49),(R Z2838 u87 87),Z5013⟩,⟨⟨(R Z747 u16 16),(R (R Z6098 u64 64) u128 128),(R Z747 u16 16),(R Z747 u16 16)⟩,Z1982,Z3436,(R Z5254 u79 79)⟩,⟨⟨(R Z1068 u29 29),Z6960,(R Z1068 u29 29),(R Z1068 u29 29)⟩,(R u107 Z2235 107),Z3831,(R Z5421 u87 87)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5664,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1407 u92 92),Z2645,(R Z4925 u79 79)⟩,⟨⟨(R u8 Z354 8),Z5799,(R u8 Z354 8),(R u8 Z354 8)⟩,(R u43 Z1789 43),(R u126 (R u122 Z2973 122) 126),Z5031⟩,⟨⟨Z906,(R (R Z6346 u64 64) u128 128),Z906,Z906⟩,Z2038,Z3521,(R Z5284 u79 79)⟩,⟨⟨Z1124,Z7115,Z1124,Z1124⟩,(R u107 Z2270 107),(R Z4056 u79 79),Z5468⟩⟩,⟨⟨⟨Z141,Z5687,Z141,Z141⟩,(R u28 (R u26 Z1429 26) 28),(R u49 Z2694 49),Z4947⟩,⟨⟨(R u78 Z486 78),Z5828,(R u78 Z486 78),(R u78 Z486 78)⟩,Z1874,(R u107 Z3045 107),Z5055⟩,⟨⟨(R Z988 u87 87),(R (R Z6492 u64 64) u128 128),(R Z988 u87 87),(R Z988 u87 87)⟩,(R Z2100 u72 72),Z3656,Z5315⟩,⟨⟨Z1161,(R (R Z7237 u64 64) u128 128),Z1161,Z1161⟩,(R u45 Z2311 45),Z4254,Z5496⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5755,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1582,Z2795,(R Z4971 u87 87)⟩,⟨⟨(R u107 Z548 107),Z5861,(R u107 Z548 107),(R u107 Z548 107)⟩,(R u109 Z1918 109),Z3317,(R Z5219 u79 79)⟩,⟨⟨(R u28 Z1007 28),(R (R Z6792 u64 64) u128 128),(R u28 Z1007 28),(R u28 Z1007 28)⟩,(R u43 Z2212 43),Z3758,Z5377⟩,⟨⟨(R u8 Z1215 8),(R (R (R Z7478 u40 40) u64 64) u128 128),(R u8 Z1215 8),(R u8 Z1215 8)⟩,(R (R Z2457 u16 16) u40 40),(R Z4384 u87 87),(R Z5542 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5547 u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1223,Z7567,Z1223,Z1223⟩,(R (R Z2482 u110 110) u128 128),Z4500⟩,⟨⟨(R u65 Z227 65),Z5761,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u93 Z1599 93),Z2811,(R Z4976 u87 87)⟩,⟨⟨(R u80 Z592 80),Z5972,(R u80 Z592 80),(R u80 Z592 80)⟩,(R u109 Z1936 109),Z3375,(R (R Z5229 u79 79) u87 87)⟩,⟨⟨Z1027,(R (R Z6877 u64 64) u128 128),Z1027,Z1027⟩,(R u43 Z2223 43),Z3763,Z5386⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5571 u87 87),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u26 Z1313 26),(R (R (R Z7781 u64 64) u94 94) u128 128),(R u26 Z1313 26),(R u26 Z1313 26)⟩,(R u113 Z2602 113),Z4656⟩,⟨⟨Z300,Z5780,Z300,Z300⟩,Z1742,(R (R Z2865 u40 40) u64 64),Z5018⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R (R Z6166 u64 64) u128 128),(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,(R Z2017 u40 40),Z3465,(R Z5270 u79 79)⟩,⟨⟨Z1096,(R Z6973 u94 94),Z1096,Z1096⟩,Z2242,Z3861,Z5444⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5671,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u28 (R u26 Z1415 26) 28),Z2659,(R Z4931 u79 79)⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z5808,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,(R u107 Z1828 107),(R u43 Z3005 43),Z5039⟩,⟨⟨Z941,Z6404,Z941,Z941⟩,Z2076,Z3613,(R Z5295 u79 79)⟩,⟨⟨(R u118 Z1134 118),Z7149,(R u118 Z1134 118),(R u118 Z1134 118)⟩,(R u107 Z2276 107),Z4084,Z5476⟩⟩,⟨⟨⟨Z176,Z5694,Z176,Z176⟩,(R (R (R u93 Z1514 93) u94 94) u125 125),(R u113 Z2719 113),Z4956⟩,⟨⟨Z500,Z5839,Z500,Z500⟩,Z1881,Z3211,(R Z5201 u79 79)⟩,⟨⟨Z993,(R (R (R Z6600 u64 64) u94 94) u128 128),Z993,Z993⟩,(R u109 (R u107 Z2140 107) 109),Z3683,Z5326⟩,⟨⟨Z1167,Z7399,Z1167,Z1167⟩,(R u45 Z2331 45),Z4332,Z5503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5553 u87 87),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1248 u72 72) u87 87),(R (R (R Z7622 u40 40) u64 64) u128 128),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,(R u113 Z2513 113),Z4570⟩,⟨⟨(R Z244 u77 77),Z5765,(R Z244 u77 77),(R Z244 u77 77)⟩,(R (R Z1623 u79 79) u87 87),Z2819,Z4994⟩,⟨⟨(R u80 Z609 80),Z6032,(R u80 Z609 80),(R u80 Z609 80)⟩,(R Z1965 u40 40),Z3395,(R (R Z5234 u79 79) u87 87)⟩,⟨⟨Z1038,Z6933,Z1038,Z1038⟩,(R u107 Z2227 107),Z3795,Z5402⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5577 u87 87),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1360,(R (R (R Z7807 u40 40) u64 64) u128 128),Z1360,Z1360⟩,(R u113 Z2612 113),Z4689⟩,⟨⟨(R u8 Z309 8),Z5787,(R u8 Z309 8),(R u8 Z309 8)⟩,Z1768,Z2876,Z5023⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6302,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2022,Z3495,(R Z5274 u79 79)⟩,⟨⟨Z1101,(R Z7022 u40 40),Z1101,Z1101⟩,(R u43 Z2246 43),Z3880,Z5450⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5679,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u28 Z1420 28),Z2664,(R Z4936 u79 79)⟩,⟨⟨(R u1 Z408 1),Z5815,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1853,(R u107 Z3031 107),Z5044⟩,⟨⟨Z960,(R (R Z6448 u64 64) u128 128),Z960,Z960⟩,Z2081,Z3619,(R Z5302 u79 79)⟩,⟨⟨Z1149,(R Z7158 u40 40),Z1149,Z1149⟩,(R u45 Z2300 45),Z4110,Z5482⟩⟩,⟨⟨⟨Z187,Z5699,Z187,Z187⟩,(R u26 Z1530 26),(R u126 (R u118 Z2768 118) 126),Z4961⟩,⟨⟨(R u43 Z519 43),Z5846,(R u43 Z519 43),(R u43 Z519 43)⟩,Z1886,(R Z3236 u64 64),(R Z5210 u79 79)⟩,⟨⟨(R u28 Z1000 28),(R (R (R Z6672 u40 40) u64 64) u128 128),(R u28 Z1000 28),(R u28 Z1000 28)⟩,Z2177,Z3707,(R Z5335 u87 87)⟩,⟨⟨(R u8 Z1204 8),(R (R Z7422 u64 64) u128 128),(R u8 Z1204 8),(R u8 Z1204 8)⟩,(R u45 (R u43 Z2394 43) 45),Z4350,(R Z5523 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5558 u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1253 u72 72),(R Z7661 u40 40),(R Z1253 u72 72),(R Z1253 u72 72)⟩,(R (R u113 Z2521 113) u114 114),Z4585⟩,⟨⟨(R u8 Z263 8),Z5770,(R u8 Z263 8),(R u8 Z263 8)⟩,(R (R Z1649 u16 16) u64 64),(R Z2835 u87 87),Z4999⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z6056,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,Z1976,Z3432,(R Z5251 u79 79)⟩,⟨⟨Z1042,(R (R Z6945 u64 64) u128 128),Z1042,Z1042⟩,(R u107 Z2232 107),Z3826,Z5414⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5583 u87 87),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1398,(R (R (R Z7841 u40 40) u64 64) u128 128),Z1398,Z1398⟩,(R u113 Z2617 113),(R Z4921 u79 79)⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z5793,(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,(R Z1780 u114 114),Z2885,Z5028⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6326 u40 40),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2029,Z3501,(R Z5280 u79 79)⟩,⟨⟨Z1109,(R Z7101 u40 40),Z1109,Z1109⟩,(R u43 Z2250 43),Z3885,Z5465⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5683,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u28 (R u26 Z1426 26) 28),Z2674,Z4944⟩,⟨⟨Z459,Z5824,Z459,Z459⟩,(R Z1863 u40 40),(R u107 Z3041 107),Z5050⟩,⟨⟨(R Z983 u87 87),(R Z6470 u40 40),(R Z983 u87 87),(R Z983 u87 87)⟩,(R Z2097 u72 72),Z3652,(R Z5307 u79 79)⟩,⟨⟨Z1155,(R Z7196 u40 40),Z1155,Z1155⟩,(R u45 Z2308 45),(R Z4228 u79 79),Z5491⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5706,(R Z192 u72 72),(R Z192 u72 72)⟩,Z1579,(R u126 (R u118 Z2780 118) 126),(R Z4967 u87 87)⟩,⟨⟨(R u43 Z531 43),Z5853,(R u43 Z531 43),(R u43 Z531 43)⟩,Z1890,(R (R Z3260 u125 125) u128 128),(R Z5216 u79 79)⟩,⟨⟨(R u28 Z1004 28),(R Z6725 u40 40),(R u28 Z1004 28),(R u28 Z1004 28)⟩,(R u122 Z2197 122),Z3716,Z5353⟩,⟨⟨Z1210,(R Z7435 u94 94),Z1210,Z1210⟩,(R u109 (R u107 Z2420 107) 109),Z4356,(R Z5528 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5566 u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1304 u90 90),(R (R Z7686 u64 64) u128 128),(R Z1304 u90 90),(R Z1304 u90 90)⟩,Z2575,Z4610⟩,⟨⟨(R u78 Z290 78),Z5775,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u113 (R u65 Z1714 65) 113),Z2840,Z5014⟩,⟨⟨(R Z748 u16 16),(R (R Z6100 u64 64) u128 128),(R Z748 u16 16),(R Z748 u16 16)⟩,(R u118 Z1985 118),Z3460,(R Z5255 u79 79)⟩,⟨⟨(R u93 Z1076 93),(R Z6962 u94 94),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u107 Z2237 107),Z3854,(R Z5424 u87 87)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5666,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1408 u92 92),Z2646,(R Z4927 u79 79)⟩,⟨⟨(R u8 Z356 8),Z5801,(R u8 Z356 8),(R u8 Z356 8)⟩,(R u107 Z1815 107),(R u126 (R u122 Z2978 122) 126),Z5032⟩,⟨⟨(R Z930 u90 90),(R (R Z6348 u64 64) u128 128),(R Z930 u90 90),(R Z930 u90 90)⟩,Z2043,Z3536,(R Z5286 u79 79)⟩,⟨⟨(R u118 Z1125 118),(R (R Z7117 u64 64) u128 128),(R u118 Z1125 118),(R u118 Z1125 118)⟩,(R u107 Z2271 107),Z4062,Z5469⟩⟩,⟨⟨⟨(R u8 Z158 8),Z5689,(R u8 Z158 8),(R u8 Z158 8)⟩,(R u28 Z1432 28),(R u49 Z2700 49),Z4949⟩,⟨⟨Z489,Z5829,Z489,Z489⟩,Z1875,Z3047,(R Z5193 u79 79)⟩,⟨⟨Z989,(R (R Z6580 u40 40) u94 94),Z989,Z989⟩,(R Z2101 u72 72),Z3672,Z5317⟩,⟨⟨Z1162,(R Z7242 u40 40),Z1162,Z1162⟩,(R u109 Z2319 109),Z4256,Z5498⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5756,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1589,Z2796,(R Z4972 u87 87)⟩,⟨⟨(R u107 Z554 107),Z5863,(R u107 Z554 107),(R u107 Z554 107)⟩,(R u109 Z1924 109),Z3319,(R Z5221 u79 79)⟩,⟨⟨(R u28 Z1009 28),(R Z6823 u40 40),(R u28 Z1009 28),(R u28 Z1009 28)⟩,(R u43 Z2213 43),Z3759,Z5378⟩,⟨⟨(R u8 Z1217 8),(R (R Z7482 u64 64) u128 128),(R u8 Z1217 8),(R u8 Z1217 8)⟩,(R (R Z2458 u16 16) u64 64),(R Z4396 u87 87),(R Z5543 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5548 u87 87),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1238,(R Z7569 u94 94),Z1238,Z1238⟩,(R u49 Z2495 49),Z4554⟩,⟨⟨(R u65 Z232 65),Z5762,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u93 Z1602 93),Z2812,(R Z4978 u87 87)⟩,⟨⟨(R u80 Z596 80),Z5984,(R u80 Z596 80),(R u80 Z596 80)⟩,Z1939,Z3378,(R (R Z5230 u79 79) u87 87)⟩,⟨⟨Z1028,(R (R Z6882 u64 64) u128 128),Z1028,Z1028⟩,(R u43 Z2224 43),Z3764,Z5391⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5572 u87 87),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u28 (R u26 Z1318 26) 28),(R (R (R (R Z7786 u40 40) u64 64) u94 94) u128 128),(R u28 (R u26 Z1318 26) 28),(R u28 (R u26 Z1318 26) 28)⟩,(R u113 Z2603 113),Z4660⟩,⟨⟨(R u8 Z302 8),Z5782,(R u8 Z302 8),(R u8 Z302 8)⟩,Z1746,(R (R (R Z2866 u40 40) u54 54) u64 64),Z5020⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R (R Z6168 u64 64) u128 128),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,(R Z2018 u40 40),Z3467,(R Z5271 u79 79)⟩,⟨⟨Z1097,(R (R Z6981 u64 64) u128 128),Z1097,Z1097⟩,(R u43 Z2243 43),Z3866,Z5445⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5673,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u28 (R u26 Z1416 26) 28),Z2661,(R Z4932 u79 79)⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z5810,(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,(R u107 Z1830 107),(R u43 Z3009 43),Z5041⟩,⟨⟨Z957,(R Z6416 u94 94),Z957,Z957⟩,Z2077,Z3614,(R Z5298 u79 79)⟩,⟨⟨(R u118 Z1137 118),(R (R Z7151 u64 64) u128 128),(R u118 Z1137 118),(R u118 Z1137 118)⟩,(R u107 Z2277 107),Z4086,Z5477⟩⟩,⟨⟨⟨Z177,Z5695,Z177,Z177⟩,(R (R (R u93 (R Z1515 u77 77) 93) u94 94) u125 125),(R u113 Z2720 113),Z4957⟩,⟨⟨(R u78 Z503 78),Z5840,(R u78 Z503 78),(R u78 Z503 78)⟩,Z1882,(R Z3232 u64 64),(R Z5203 u79 79)⟩,⟨⟨(R u28 Z994 28),(R (R Z6650 u64 64) u128 128),(R u28 Z994 28),(R u28 Z994 28)⟩,(R u109 (R u107 Z2141 107) 109),Z3684,(R Z5330 u87 87)⟩,⟨⟨Z1168,Z7406,Z1168,Z1168⟩,(R u45 Z2334 45),Z4346,Z5505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5554 u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1250 u72 72) u87 87),(R (R Z7642 u64 64) u128 128),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,(R u113 Z2514 113),Z4572⟩,⟨⟨Z247,Z5767,Z247,Z247⟩,Z1625,Z2821,Z4995⟩,⟨⟨(R Z615 u92 92),Z6042,(R Z615 u92 92),(R Z615 u92 92)⟩,(R (R Z1967 u40 40) u54 54),Z3399,(R Z5248 u79 79)⟩,⟨⟨(R Z1039 u92 92),Z6934,(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u107 Z2228 107),Z3800,Z5408⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5578 u87 87),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 Z1362 28),(R (R (R Z7822 u40 40) u64 64) u128 128),(R u28 Z1362 28),(R u28 Z1362 28)⟩,(R u113 Z2613 113),Z4691⟩,⟨⟨(R u8 Z310 8),Z5789,(R u8 Z310 8),(R u8 Z310 8)⟩,Z1772,(R u118 Z2878 118),Z5024⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6304,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2025,Z3496,(R Z5276 u79 79)⟩,⟨⟨Z1103,(R (R (R Z7026 u40 40) u64 64) u128 128),Z1103,Z1103⟩,(R u43 Z2247 43),Z3881,Z5451⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5680,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u28 Z1423 28),Z2671,Z4937⟩,⟨⟨Z429,Z5817,Z429,Z429⟩,(R Z1858 u40 40),(R u107 Z3033 107),Z5046⟩,⟨⟨Z970,Z6450,Z970,Z970⟩,Z2083,Z3620,(R Z5303 u79 79)⟩,⟨⟨Z1151,(R Z7160 u40 40),Z1151,Z1151⟩,(R u45 Z2301 45),Z4118,Z5483⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5701,(R Z188 u72 72),(R Z188 u72 72)⟩,Z1572,(R u126 (R u118 Z2769 118) 126),Z4962⟩,⟨⟨(R u43 Z522 43),Z5847,(R u43 Z522 43),(R u43 Z522 43)⟩,Z1887,Z3237,(R Z5212 u79 79)⟩,⟨⟨Z1001,(R (R Z6688 u64 64) u128 128),Z1001,Z1001⟩,(R Z2178 u58 58),Z3708,(R Z5336 u87 87)⟩,⟨⟨Z1206,(R Z7425 u94 94),Z1206,Z1206⟩,(R u45 (R u43 Z2395 43) 45),Z4351,(R Z5524 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5559 u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1254,(R (R Z7672 u64 64) u128 128),Z1254,Z1254⟩,(R u49 Z2525 49),Z4586⟩,⟨⟨(R Z272 u14 14),Z5771,(R Z272 u14 14),(R Z272 u14 14)⟩,(R u80 Z1659 80),(R Z2836 u87 87),Z5001⟩,⟨⟨(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),(R Z6066 u94 94),(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110)⟩,(R u118 Z1979 118),Z3433,(R Z5252 u79 79)⟩,⟨⟨(R Z1063 u29 29),(R Z6953 u40 40),(R Z1063 u29 29),(R Z1063 u29 29)⟩,(R u107 Z2233 107),Z3829,Z5416⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5585 u87 87),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1399,Z2626,(R Z4922 u79 79)⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),Z5795,(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,(R Z1782 u114 114),(R u122 (R u113 Z2921 113) 122),Z5029⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6328 u40 40),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2032,Z3517,(R Z5281 u79 79)⟩,⟨⟨Z1112,(R Z7109 u94 94),Z1112,Z1112⟩,(R u43 Z2251 43),Z3886,Z5466⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5684,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u28 (R u26 Z1427 26) 28),(R Z2675 u114 114),Z4945⟩,⟨⟨(R u26 Z475 26),Z5825,(R u26 Z475 26),(R u26 Z475 26)⟩,Z1864,(R u107 Z3042 107),Z5051⟩,⟨⟨(R Z984 u87 87),Z6476,(R Z984 u87 87),(R Z984 u87 87)⟩,(R Z2098 u72 72),Z3653,(R Z5311 u79 79)⟩,⟨⟨Z1158,(R (R Z7201 u64 64) u128 128),Z1158,Z1158⟩,(R u45 Z2309 45),(R Z4242 u79 79),Z5494⟩⟩,⟨⟨⟨(R Z193 u72 72),Z5753,(R Z193 u72 72),(R Z193 u72 72)⟩,Z1580,(R u118 (R Z2783 u114 114) 118),(R Z4969 u87 87)⟩,⟨⟨(R u107 Z542 107),Z5857,(R u107 Z542 107),(R u107 Z542 107)⟩,(R u45 Z1892 45),(R (R Z3261 u125 125) u128 128),(R Z5217 u79 79)⟩,⟨⟨Z1005,Z6736,Z1005,Z1005⟩,(R u122 Z2201 122),Z3719,Z5373⟩,⟨⟨(R u8 Z1211 8),(R Z7438 u40 40),(R u8 Z1211 8),(R u8 Z1211 8)⟩,Z2435,Z4358,(R Z5529 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5567 u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u28 (R u26 Z1308 26) 28),(R (R (R Z7704 u64 64) u94 94) u128 128),(R u28 (R u26 Z1308 26) 28),(R u28 (R u26 Z1308 26) 28)⟩,(R u49 Z2576 49),Z4626⟩,⟨⟨(R u78 Z291 78),Z5776,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u113 (R u65 Z1720 65) 113),Z2847,Z5015⟩,⟨⟨(R Z749 u16 16),Z6112,(R Z749 u16 16),(R Z749 u16 16)⟩,(R u118 Z1988 118),Z3462,(R Z5257 u79 79)⟩,⟨⟨(R u93 Z1077 93),(R Z6965 u40 40),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u107 Z2239 107),Z3858,(R Z5425 u87 87)⟩⟩,⟨⟨⟨Z88,Z5667,Z88,Z88⟩,(R Z1410 u92 92),Z2649,(R Z4928 u79 79)⟩,⟨⟨(R u8 Z359 8),Z5804,(R u8 Z359 8),(R u8 Z359 8)⟩,(R u107 Z1818 107),(R u126 (R u122 Z2984 122) 126),Z5033⟩,⟨⟨(R (R Z931 u90 90) u114 114),Z6356,(R (R Z931 u90 90) u114 114),(R (R Z931 u90 90) u114 114)⟩,Z2044,Z3540,(R Z5287 u79 79)⟩,⟨⟨(R u118 Z1128 118),(R (R Z7139 u40 40) u94 94),(R u118 Z1128 118),(R u118 Z1128 118)⟩,(R u107 Z2272 107),Z4064,Z5470⟩⟩,⟨⟨⟨(R u8 Z159 8),Z5690,(R u8 Z159 8),(R u8 Z159 8)⟩,(R u28 Z1433 28),(R u118 (R u113 Z2708 113) 118),Z4951⟩,⟨⟨(R u78 Z492 78),Z5831,(R u78 Z492 78),(R u78 Z492 78)⟩,Z1876,Z3052,(R (R Z5194 u79 79) u87 87)⟩,⟨⟨Z990,(R (R (R Z6597 u64 64) u94 94) u128 128),Z990,Z990⟩,(R u45 (R u43 Z2103 43) 45),Z3675,Z5321⟩,⟨⟨Z1163,(R (R Z7247 u64 64) u128 128),Z1163,Z1163⟩,(R u109 Z2322 109),Z4322,Z5499⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5757,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1590,Z2797,(R Z4973 u87 87)⟩,⟨⟨(R u107 Z558 107),Z5865,(R u107 Z558 107),(R u107 Z558 107)⟩,(R u109 Z1925 109),Z3322,(R (R Z5223 u79 79) u87 87)⟩,⟨⟨Z1018,(R (R Z6828 u64 64) u128 128),Z1018,Z1018⟩,(R u43 Z2214 43),Z3760,Z5379⟩,⟨⟨(R u8 Z1218 8),Z7507,(R u8 Z1218 8),(R u8 Z1218 8)⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z4408 u87 87),(R Z5544 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5550 u87 87),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1242,(R (R Z7577 u64 64) u128 128),Z1242,Z1242⟩,(R u113 Z2511 113),Z4558⟩,⟨⟨(R u65 Z233 65),Z5763,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1605,Z2815,Z4992⟩,⟨⟨(R u80 Z602 80),Z6012,(R u80 Z602 80),(R u80 Z602 80)⟩,Z1943,Z3392,(R (R Z5231 u79 79) u87 87)⟩,⟨⟨Z1034,Z6904,Z1034,Z1034⟩,(R u43 Z2225 43),Z3793,Z5399⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5574 u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u28 (R u26 Z1319 26) 28),(R (R (R Z7790 u64 64) u94 94) u128 128),(R u28 (R u26 Z1319 26) 28),(R u28 (R u26 Z1319 26) 28)⟩,(R u113 Z2604 113),Z4664⟩,⟨⟨(R u8 Z305 8),Z5783,(R u8 Z305 8),(R u8 Z305 8)⟩,Z1754,(R u118 Z2869 118),Z5021⟩,⟨⟨(R u80 (R (R Z828 u72 72) u79 79) 80),Z6296,(R u80 (R (R Z828 u72 72) u79 79) 80),(R u80 (R (R Z828 u72 72) u79 79) 80)⟩,(R Z2020 u40 40),Z3488,(R Z5272 u79 79)⟩,⟨⟨Z1098,(R (R (R Z7008 u64 64) u94 94) u128 128),Z1098,Z1098⟩,(R u43 Z2244 43),Z3868,Z5448⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5675,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u28 (R u26 Z1417 26) 28),Z2662,(R Z4933 u79 79)⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z5811,(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,Z1837,(R u43 Z3018 43),Z5042⟩,⟨⟨Z958,(R Z6428 u40 40),Z958,Z958⟩,Z2078,Z3617,(R Z5299 u79 79)⟩,⟨⟨(R u118 Z1140 118),(R Z7152 u40 40),(R u118 Z1140 118),(R u118 Z1140 118)⟩,(R u107 Z2278 107),Z4096,Z5478⟩⟩,⟨⟨⟨Z181,Z5697,Z181,Z181⟩,(R (R (R u93 (R Z1516 u77 77) 93) u94 94) u125 125),(R u113 Z2726 113),Z4958⟩,⟨⟨(R Z509 u90 90),Z5842,(R Z509 u90 90),(R Z509 u90 90)⟩,Z1884,(R Z3234 u64 64),(R Z5205 u79 79)⟩,⟨⟨(R u28 Z997 28),(R (R Z6652 u64 64) u128 128),(R u28 Z997 28),(R u28 Z997 28)⟩,Z2155,Z3686,(R Z5333 u87 87)⟩,⟨⟨Z1172,Z7411,Z1172,Z1172⟩,(R u45 (R u43 Z2383 43) 45),Z4348,Z5507⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5555 u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1251 u72 72) u87 87),(R (R Z7654 u40 40) u94 94),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,(R u113 Z2515 113),Z4574⟩,⟨⟨(R u8 Z251 8),Z5768,(R u8 Z251 8),(R u8 Z251 8)⟩,(R u28 Z1626 28),Z2827,Z4997⟩,⟨⟨(R u45 Z631 45),Z6044,(R u45 Z631 45),(R u45 Z631 45)⟩,(R u118 Z1972 118),Z3401,(R Z5249 u79 79)⟩,⟨⟨(R Z1040 u92 92),(R Z6937 u94 94),(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R u107 Z2229 107),Z3818,Z5411⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5580 u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 Z1365 28),(R (R Z7826 u64 64) u128 128),(R u28 Z1365 28),(R u28 Z1365 28)⟩,(R u113 Z2614 113),Z4694⟩,⟨⟨Z320,Z5790,Z320,Z320⟩,(R Z1778 u114 114),(R u118 Z2879 118),Z5025⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6314 u94 94),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2026,Z3498,(R Z5278 u79 79)⟩,⟨⟨Z1106,(R Z7076 u40 40),Z1106,Z1106⟩,(R u43 Z2248 43),Z3883,Z5453⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5681,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u28 (R u26 Z1424 26) 28),Z2672,(R Z4938 u87 87)⟩,⟨⟨(R u65 Z440 65),Z5818,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1859 u40 40),(R u107 Z3035 107),Z5047⟩,⟨⟨Z971,(R Z6458 u94 94),Z971,Z971⟩,Z2086,Z3635,(R Z5304 u79 79)⟩,⟨⟨Z1152,(R (R (R Z7162 u40 40) u64 64) u128 128),Z1152,Z1152⟩,(R u45 Z2306 45),Z4120,Z5485⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5702,(R Z189 u72 72),(R Z189 u72 72)⟩,Z1577,(R u126 (R u118 Z2774 118) 126),Z4963⟩,⟨⟨(R u43 Z525 43),Z5849,(R u43 Z525 43),(R u43 Z525 43)⟩,Z1888,Z3255,(R Z5213 u79 79)⟩,⟨⟨Z1002,(R (R Z6706 u64 64) u128 128),Z1002,Z1002⟩,(R Z2179 u58 58),Z3710,(R Z5337 u87 87)⟩,⟨⟨(R u8 Z1207 8),Z7429,(R u8 Z1207 8),(R u8 Z1207 8)⟩,(R u109 (R u107 Z2409 107) 109),Z4352,(R Z5526 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5560 u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1292 93),(R Z7675 u40 40),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u49 Z2526 49),Z4587⟩,⟨⟨(R u78 Z281 78),Z5773,(R u78 Z281 78),(R u78 Z281 78)⟩,(R (R (R Z1673 u92 92) u94 94) u128 128),(R Z2837 u87 87),Z5012⟩,⟨⟨(R Z746 u16 16),(R Z6068 u94 94),(R Z746 u16 16),(R Z746 u16 16)⟩,(R u118 Z1981 118),Z3434,(R Z5253 u79 79)⟩,⟨⟨Z1065,Z6959,Z1065,Z1065⟩,(R u107 Z2234 107),Z3830,(R Z5419 u87 87)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5663,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1403,Z2628,(R (R Z4923 u79 79) u87 87)⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),Z5797,(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,Z1784,(R u122 (R u113 Z2928 113) 122),Z5030⟩,⟨⟨(R u26 Z894 26),Z6332,(R u26 Z894 26),(R u26 Z894 26)⟩,Z2035,Z3519,(R Z5282 u79 79)⟩,⟨⟨Z1122,(R Z7112 u40 40),Z1122,Z1122⟩,(R u107 Z2269 107),(R Z4054 u79 79),Z5467⟩⟩,⟨⟨⟨Z139,Z5686,Z139,Z139⟩,(R u28 (R u26 Z1428 26) 28),(R u49 Z2692 49),Z4946⟩,⟨⟨(R Z481 u14 14),Z5827,(R Z481 u14 14),(R Z481 u14 14)⟩,Z1867,(R u107 Z3044 107),Z5053⟩,⟨⟨(R Z985 u87 87),(R (R Z6490 u64 64) u128 128),(R Z985 u87 87),(R Z985 u87 87)⟩,(R Z2099 u72 72),Z3654,(R Z5313 u87 87)⟩,⟨⟨Z1160,Z7215,Z1160,Z1160⟩,(R u45 Z2310 45),(R Z4244 u79 79),Z5495⟩⟩,⟨⟨⟨Z194,Z5754,Z194,Z194⟩,Z1581,Z2787,(R Z4970 u87 87)⟩,⟨⟨(R u107 Z547 107),Z5859,(R u107 Z547 107),(R u107 Z547 107)⟩,(R u45 Z1899 45),(R Z3262 u128 128),(R Z5218 u79 79)⟩,⟨⟨(R u28 Z1006 28),(R Z6742 u40 40),(R u28 Z1006 28),(R u28 Z1006 28)⟩,(R Z2203 u110 110),Z3756,Z5374⟩,⟨⟨(R u8 Z1213 8),(R (R (R Z7460 u64 64) u94 94) u128 128),(R u8 Z1213 8),(R u8 Z1213 8)⟩,(R (R Z2456 u40 40) u64 64),Z4360,(R Z5531 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5568 u87 87),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 (R u26 Z1309 26) 28),(R (R (R Z7722 u40 40) u64 64) u128 128),(R u28 (R u26 Z1309 26) 28),(R u28 (R u26 Z1309 26) 28)⟩,(R u49 Z2579 49),Z4628⟩,⟨⟨(R u78 Z293 78),Z5778,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u113 (R u65 Z1723 65) 113),(R (R (R Z2861 u40 40) u54 54) u64 64),Z5016⟩,⟨⟨Z750,Z6122,Z750,Z750⟩,(R Z1991 u110 110),Z3463,(R Z5268 u79 79)⟩,⟨⟨(R Z1091 u87 87),(R (R Z6970 u64 64) u128 128),(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R u107 Z2240 107),Z3859,(R Z5426 u87 87)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5668,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1411 u92 92),Z2650,(R Z4929 u79 79)⟩,⟨⟨(R u8 Z365 8),Z5806,(R u8 Z365 8),(R u8 Z365 8)⟩,(R u107 Z1819 107),(R u122 (R (R Z2996 u90 90) u114 114) 122),Z5035⟩,⟨⟨(R (R Z933 u90 90) u114 114),(R (R Z6398 u64 64) u128 128),(R (R Z933 u90 90) u114 114),(R (R Z933 u90 90) u114 114)⟩,Z2047,Z3551,(R Z5292 u79 79)⟩,⟨⟨(R u118 Z1131 118),(R (R (R Z7144 u64 64) u94 94) u128 128),(R u118 Z1131 118),(R u118 Z1131 118)⟩,(R u107 Z2273 107),(R Z4068 u87 87),Z5472⟩⟩,⟨⟨⟨(R u8 Z160 8),Z5692,(R u8 Z160 8),(R u8 Z160 8)⟩,(R u28 Z1438 28),(R u118 (R u113 Z2713 113) 118),(R Z4952 u87 87)⟩,⟨⟨(R u78 Z496 78),Z5832,(R u78 Z496 78),(R u78 Z496 78)⟩,Z1878,(R (R Z3073 u58 58) u64 64),(R Z5198 u79 79)⟩,⟨⟨(R u28 Z991 28),(R (R (R Z6598 u64 64) u94 94) u128 128),(R u28 Z991 28),(R u28 Z991 28)⟩,(R u109 (R u107 Z2129 107) 109),Z3680,Z5322⟩,⟨⟨Z1164,(R (R (R Z7264 u64 64) u94 94) u128 128),Z1164,Z1164⟩,(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),Z4324,Z5500⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5758,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1591,Z2807,(R Z4974 u87 87)⟩,⟨⟨Z565,Z5867,Z565,Z565⟩,(R u109 Z1930 109),Z3337,(R (R Z5225 u79 79) u87 87)⟩,⟨⟨Z1021,(R (R (R Z6855 u64 64) u94 94) u128 128),Z1021,Z1021⟩,(R u43 Z2221 43),Z3761,Z5381⟩,⟨⟨(R u8 Z1220 8),(R (R Z7511 u64 64) u128 128),(R u8 Z1220 8),(R u8 Z1220 8)⟩,(R (R (R Z2460 u16 16) u40 40) u64 64),Z4488,(R Z5545 u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17968 ok17968)
