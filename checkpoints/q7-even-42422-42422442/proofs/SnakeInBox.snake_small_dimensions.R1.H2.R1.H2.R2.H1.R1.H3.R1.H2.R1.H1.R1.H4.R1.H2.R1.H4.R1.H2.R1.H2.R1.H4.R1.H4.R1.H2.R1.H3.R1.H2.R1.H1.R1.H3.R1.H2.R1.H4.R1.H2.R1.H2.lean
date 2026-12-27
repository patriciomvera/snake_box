import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s19245 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 7822320294045380313118) (lf 1106053) (lf 1106053)) (node (lf 33539064438813) (lf 8560036924712169029644) (lf 33539064438813) (lf 33539064438813)) (lf 13282128667113555558440) (lf 123156241842204)) (node (node (lf 14026924173) (lf 123151745286188) (lf 14026924173) (lf 14026924173)) (node (lf 128106595131529) (lf 114359947362360) (lf 128106595131529) (lf 128106595131529)) (lf 16712130743) (lf 107214866481210)) (node (node (lf 10478164998020038557708) (lf 900822184887844922) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 9003002017000365523092) (lf 1062947375842558002) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3473693) (lf 954846689523761176)) (node (node (lf 33538124849165) (lf 116009885696042) (lf 33538124849165) (lf 33538124849165)) (lf 761941) (lf 3408225) (lf 123151745138716))) (node (node (node (lf 2483200005) (lf 116553870049320) (lf 2483200005) (lf 2483200005)) (node (lf 34638576082975) (lf 1062926485121630220) (lf 34638576082975) (lf 34638576082975)) (lf 16846250155) (lf 1008895937332641822)) (node (node (lf 1220629) (lf 1144037459110920236) (lf 1220629) (lf 1220629)) (node (lf 7315431437) (lf 8560036937906308562980) (lf 7315431437) (lf 7315431437)) (lf 1121531563521933528) (lf 136350381572160)) (node (node (lf 123705863954585) (lf 954873077803057216) (lf 123705863954585) (lf 123705863954585)) (node (lf 1630359) (lf 1099008059235991612) (lf 1630359) (lf 1630359)) (lf 3359023) (lf 927825091357048856)) (node (node (lf 12550856883) (lf 738678308946083848) (lf 12550856883) (lf 12550856883)) (lf 123709622460577) (lf 3375481) (lf 136347495432220))) (node (node (node (lf 9597689991) (lf 139646432968744) (lf 9597689991) (lf 9597689991)) (node (lf 4362592317) (lf 8560054940210190172174) (lf 4362592317) (lf 4362592317)) (lf 1958121) (lf 13086605356)) (node (node (lf 12282224791) (lf 139646432968750) (lf 12282224791) (lf 12282224791)) (node (lf 8781650092566125265038) (lf 8707718976887310499876) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16779215084) (lf 1144030866671910996)) (node (node (lf 1368103) (lf 9372062992111659581512) (lf 1368103) (lf 1368103)) (lf 16711885013) (lf 3440961) (lf 9372062965723380514840)) (node (node (lf 31339772796967) (lf 765686707470549000) (lf 31339772796967) (lf 31339772796967)) (lf 1990851) (lf 107212584615960) (lf 819741997224230942))) (node (node (node (lf 11476770955) (lf 139646432821292) (lf 11476770955) (lf 11476770955)) (node (lf 1630279) (lf 765703206855852070) (lf 1630279) (lf 1630279)) (lf 2007283) (lf 136350381572142)) (node (node (lf 1269787) (lf 900819985864589366) (lf 1269787) (lf 1269787)) (node (lf 1843409) (lf 7231979452087373643814) (lf 1843409) (lf 1843409)) (lf 8120967233) (lf 7822131139562495524888)) (node (node (lf 57728185999397) (lf 950352989259120652) (lf 57728185999397) (lf 57728185999397)) (lf 104576584825608356753915930) (lf 3440975) (lf 109955994943516)) (node (node (lf 35737953443865) (lf 765699906978791436) (lf 35737953443865) (lf 35737953443865)) (lf 16443547845) (lf 1116999920173121560) (lf 1116979577059917854)))) (node (node (node (node (lf 1138823) (lf 9150512888952648220702) (lf 1138823) (lf 1138823)) (node (lf 35738356244535) (lf 7674611223571009454092) (lf 35738356244535) (lf 35738356244535)) (lf 15638257865) (lf 139651063988252)) (node (node (lf 14027071631) (lf 954873077803057196) (lf 14027071631) (lf 14027071631)) (node (lf 8560262138234951729288) (lf 127554087092284) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 17114783927) (lf 1008908582051905594)) (node (node (lf 10551960982613777399822) (lf 1116994970222854202) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 581655) (lf 936853181466918968) (lf 581655) (lf 581655)) (lf 3440927) (lf 954846689523777560)) (node (node (lf 11068532865973856059404) (lf 1044951123436044330) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 1843421) (lf 3514795) (lf 100059853537308))) (node (node (node (lf 10000343173) (lf 4295344168) (lf 10000343173) (lf 10000343173)) (node (lf 69823216672815) (lf 8560172032700990390284) (lf 69823216672815) (lf 69823216672815)) (lf 1941739) (lf 1144003926154002462)) (node (node (lf 14295408773) (lf 1008906378532012078) (lf 14295408773) (lf 14295408773)) (node (lf 12249124504285802479628) (lf 7674611236765148987428) (lf 12249124504285802479628) (lf 12249124504285802479628)) (lf 8523833451) (lf 954873085252239432)) (node (node (lf 303139) (lf 954876376337989696) (lf 303139) (lf 303139)) (lf 6510288981) (lf 3162419) (lf 1143997876692058136)) (node (node (lf 102816619585683) (lf 1044923083607834632) (lf 102816619585683) (lf 102816619585683)) (lf 1013431976714698912) (lf 3219847) (lf 1117002666804314140))) (node (node (node (lf 13356032135) (lf 1008922871206674472) (lf 13356032135) (lf 13356032135)) (node (lf 565315) (lf 1062927584633257998) (lf 565315) (lf 565315)) (lf 1941713) (lf 116561319460908)) (node (node (lf 10330428896601853558792) (lf 954876376337989678) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 6510223439) (lf 91263492096038) (lf 6510223439) (lf 6510223439)) (lf 16376496348) (lf 1144037463741677664)) (node (node (lf 100066766635142) (lf 9150593980134220103758) (lf 100066766635142) (lf 100066766635142)) (lf 15101272217) (lf 3260741) (lf 86865713807388)) (node (node (lf 93696104703966975552176150) (lf 1062924286098341896) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 7047258149) (lf 878301993096364056) (lf 86865713922078))) (node (node (node (lf 1155085) (lf 1116992771199516716) (lf 1155085) (lf 1155085)) (node (lf 15503843527) (lf 936839992696242214) (lf 15503843527) (lf 15503843527)) (lf 16712114405) (lf 878304194132918326)) (node (node (lf 10671579283) (lf 1116992771199598646) (lf 10671579283) (lf 10671579283)) (node (lf 1990867) (lf 1062942977796014122) (lf 1990867) (lf 1990867)) (lf 3211529) (lf 83565836828696)) (node (node (lf 32438747504683) (lf 1062972117002059788) (lf 32438747504683) (lf 32438747504683)) (lf 2056413) (lf 3375445) (lf 136347495235612)) (node (node (lf 11511056563710617518104) (lf 1062937482385784844) (lf 11511056563710617518104) (lf 11511056563710617518104)) (lf 7449944167) (lf 13086605340) (lf 8264961087021922041886)))) (node (node (node (node (lf 1335443) (lf 9150593953745941037086) (lf 1335443) (lf 1335443)) (node (lf 35738356211759) (lf 76969840934924) (lf 35738356211759) (lf 35738356211759)) (lf 16712016073) (lf 878304192522305566)) (node (node (lf 1319053) (lf 954876376337989676) (lf 1319053) (lf 1319053)) (node (lf 647243) (lf 1044942876427747396) (lf 647243) (lf 647243)) (lf 8121131113) (lf 1144021520219095098)) (node (node (lf 105014166282391) (lf 9150512904345811009594) (lf 105014166282391) (lf 105014166282391)) (node (lf 1827033) (lf 936856480001851452) (lf 1827033) (lf 1827033)) (lf 3178789) (lf 8264961083723387158552)) (node (node (lf 61026049777679) (lf 129756532932668) (lf 61026049777679) (lf 61026049777679)) (lf 1040479) (lf 3309929) (lf 900822184887795740))) (node (node (node (lf 11074117765) (lf 102258876825640) (lf 11074117765) (lf 11074117765)) (node (lf 140200551866551) (lf 738678309348737038) (lf 140200551866551) (lf 140200551866551)) (lf 17114718443) (lf 107214597963816)) (node (node (lf 3691192343) (lf 1008908577555300398) (lf 3691192343) (lf 3691192343)) (node (lf 100949364644900102929465414) (lf 90163980468260) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 2056427) (lf 954876383787122766)) (node (node (lf 1368227) (lf 1008922871206674496) (lf 1368227) (lf 1368227)) (lf 6510288969) (lf 3277113) (lf 7822347312344609701912)) (node (node (lf 16443138197) (lf 738665109706276872) (lf 16443138197) (lf 16443138197)) (lf 1892581) (lf 3441023) (lf 1144027563506122780))) (node (node (node (lf 9740205152082650513412) (lf 1144037459110920232) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1613893) (lf 765702107344224292) (lf 1613893) (lf 1613893)) (lf 16443662515) (lf 139651063988268)) (node (node (lf 10330573028832560971784) (lf 1144030862041055278) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 14027448521) (lf 1062940778772758566) (lf 14027448521) (lf 14027448521)) (lf 1148555360443678942) (lf 83565836730392)) (node (node (lf 1035927981061849222) (lf 9371954912317672259668) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 761931) (lf 3457353) (lf 1008893184392282140)) (node (node (lf 1107986125593821334) (lf 1062924286098374664) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 7852564517) (lf 900809545872900120) (lf 1116979577059901470))) (node (node (node (lf 43433863667727) (lf 927843783054671916) (lf 43433863667727) (lf 43433863667727)) (node (lf 57729796874309) (lf 855777398426681386) (lf 57729796874309) (lf 57729796874309)) (lf 2007253) (lf 954863187500105782)) (node (node (lf 12550627467) (lf 8265069186607118663734) (lf 12550627467) (lf 12550627467)) (node (lf 102762974726248130400632900) (lf 1044928579018129450) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3408153) (lf 1008889885857480728)) (node (node (lf 128654337392778) (lf 116009886548010) (lf 128654337392778) (lf 128654337392778)) (lf 1728667) (lf 3539285) (lf 109955994976284)) (node (node (lf 94905178124558541550600218) (lf 738667308729532428) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 15638257831) (lf 107214866432028) (lf 8264979101420431556638)))) (node (node (node (node (lf 872488965) (lf 102258474057768) (lf 872488965) (lf 872488965)) (node (lf 69823350956079) (lf 1062926485121597452) (lf 69823350956079) (lf 69823350956079)) (lf 16846266603) (lf 900827138461597726)) (node (node (lf 1712289) (lf 1008922871206674476) (lf 1712289) (lf 1712289)) (node (lf 5033730061) (lf 1062977066146562152) (lf 5033730061) (lf 5033730061)) (lf 113643491687329514818043960) (lf 116559171977280)) (node (node (lf 8191210140627843104910) (lf 9150593969139103825978) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1728711) (lf 1062963868517138492) (lf 1728711) (lf 1728711)) (lf 3309861) (lf 8264979098121896673304)) (node (node (lf 11142328850567594819598) (lf 7231754255613330292744) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 2089183) (lf 3178869) (lf 109955995140124))) (node (node (node (lf 13221798021) (lf 113254932676648) (lf 13221798021) (lf 13221798021)) (node (lf 139650796044470) (lf 6272631653468280750094) (lf 139650796044470) (lf 139650796044470)) (lf 17114718415) (lf 123158389325864)) (node (node (lf 10268893319) (lf 113254932676654) (lf 10268893319) (lf 10268893319)) (node (lf 100949364644899552838074382) (lf 936838887815741476) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 17114816699) (lf 1144027568137027662)) (node (node (lf 10773096719422698307588) (lf 1144050653250650176) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 5973286937) (lf 3244349) (lf 9150539907251877609496)) (node (node (lf 16376021140) (lf 747672308692598792) (lf 16376021140) (lf 16376021140)) (lf 1892547) (lf 734173610880778264) (lf 1117015860944044060))) (node (node (node (lf 10268778629) (lf 109955994992684) (lf 10268778629) (lf 10268778629)) (node (lf 954873085387358340) (lf 936838893184614436) (lf 954873085387358340) (lf 954873085387358340)) (lf 1675405039932047444) (lf 13086752814)) (node (node (lf 972865490711134356) (lf 837769590544482358) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1712335) (lf 936839987327369254) (lf 1712335) (lf 1712335)) (lf 9408965512754617893054) (lf 1143997876691763224)) (node (node (lf 31338833174537) (lf 116007604027400) (lf 31338833174537) (lf 31338833174537)) (lf 679963) (lf 3440973) (lf 3087335452)) (node (node (lf 66524816023607) (lf 6272532573176966791180) (lf 66524816023607) (lf 66524816023607)) (lf 15638241445) (lf 954870333587488792) (lf 86865713938462))) (node (node (node (lf 13892706439) (lf 1144016568389681196) (lf 13892706439) (lf 13892706439)) (node (lf 99135754527527676485877828) (lf 1062942981286101034) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 8523800631) (lf 1116999922186387510)) (node (node (lf 10478164980977407000588) (lf 9371900852629469298742) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 9003002018649834406084) (lf 8560226092389193351210) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3522841) (lf 819738698689380376)) (node (node (lf 59926403964965) (lf 1062965521542905892) (lf 59926403964965) (lf 59926403964965)) (lf 9224371956932425629850) (lf 3391835) (lf 136347495268380)) (node (node (lf 1126002723126591642) (lf 8707601870102859120652) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 9076870068535266164902) (lf 109964249595932) (lf 954849988058808350))))) (node (node (node (node (node (lf 1138821) (lf 9150485867354883948574) (lf 1138821) (lf 1138821)) (node (lf 35738221912093) (lf 765688906225369100) (lf 35738221912093) (lf 35738221912093)) (lf 13282196222757367775272) (lf 123158389325852)) (node (node (lf 10805698697) (lf 136347495432236) (lf 10805698697) (lf 10805698697)) (node (lf 8560262142083443769540) (lf 129753110380600) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 17114783987) (lf 900827140340645946)) (node (node (lf 1302559) (lf 927843783054721082) (lf 1302559) (lf 1302559)) (node (lf 729159) (lf 127550328635448) (lf 729159) (lf 729159)) (lf 3490077) (lf 1008889885857513496)) (node (node (lf 59927477723173) (lf 116009885728810) (lf 59927477723173) (lf 59927477723173)) (lf 6241820701) (lf 3440993) (lf 136347495284764))) (node (node (node (lf 4630683653) (lf 123151745122344) (lf 4630683653) (lf 4630683653)) (node (lf 69823216705583) (lf 1071933684510588940) (lf 69823216705583) (lf 69823216705583)) (lf 15772246187) (lf 1008913529518686238)) (node (node (lf 46731190542357) (lf 1144050653250650156) (lf 46731190542357) (lf 46731190542357)) (node (lf 12249124504285802479684) (lf 8707610890496253411364) (lf 12249124504285802479684) (lf 12249124504285802479684)) (lf 136905708339416) (lf 136352529055808)) (node (node (lf 15100813471) (lf 1008916274136809536) (lf 15100813471) (lf 15100813471)) (lf 2023575) (lf 3440943) (lf 954846689523925016)) (node (node (lf 16308953267) (lf 765699906710355976) (lf 16308953267) (lf 16308953267)) (lf 1013431976714764496) (lf 3449251) (lf 139646432968732))) (node (node (node (lf 11208302727) (lf 1008916274136809512) (lf 11208302727) (lf 11208302727)) (node (lf 4362592313) (lf 78069352562702) (lf 4362592313) (lf 4362592313)) (lf 1958097) (lf 10939269164)) (node (node (lf 6715326495144419672198) (lf 927851479636181038) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8781650092016033906830) (lf 8707908128071660404772) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16779215068) (lf 1117015863829921888)) (node (node (lf 30239724216359) (lf 8265096221399022469198) (lf 30239724216359) (lf 30239724216359)) (lf 14564368537) (lf 3506497) (lf 86864103194652)) (node (node (lf 93694038668630720082395158) (lf 7231889363602151653384) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1597603) (lf 89620398587928) (lf 86865713889310))) (node (node (node (lf 11476787339) (lf 100059853537324) (lf 11476787339) (lf 11476787339)) (node (lf 5302198343) (lf 91270202982438) (lf 5302198343) (lf 5302198343)) (lf 16712114405) (lf 136352529055790)) (node (node (lf 2080612379) (lf 927841584031465526) (lf 2080612379) (lf 2080612379)) (node (lf 696403) (lf 8560226090190170095654) (lf 696403) (lf 696403)) (lf 3514795) (lf 8264852997332330070040)) (node (node (lf 57727112224777) (lf 116007872462860) (lf 57727112224777) (lf 57727112224777)) (lf 1827037) (lf 3457359) (lf 113254932480028)) (node (node (lf 66524816023593) (lf 87970325921804) (lf 66524816023593) (lf 66524816023593)) (lf 16443547813) (lf 1144021517937393688) (lf 6863008537417445982238)))) (node (node (node (node (lf 1204359) (lf 8265096195010743402526) (lf 1204359) (lf 1204359)) (node (lf 35738356244527) (lf 8560054939110678544396) (lf 35738356244527) (lf 35738356244527)) (lf 136904835915977) (lf 89620801224734)) (node (node (lf 1712271) (lf 1008916274136809516) (lf 1712271) (lf 1712271)) (node (lf 8560262142083443769480) (lf 129753110380604) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 9372063017957968363702) (lf 1008913531397734458)) (node (node (lf 10551960982613777367054) (lf 1144016568389730362) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 974871) (lf 936856480001851448) (lf 974871) (lf 974871)) (lf 3473695) (lf 1008889885857529880)) (node (node (lf 25841409253391) (lf 1062965521945559082) (lf 25841409253391) (lf 25841409253391)) (lf 1810645) (lf 3539297) (lf 1008906378532012060))) (node (node (node (lf 11074084997) (lf 100059853537320) (lf 11074084997) (lf 11074084997)) (node (lf 69823216672799) (lf 8560226075896518934540) (lf 69823216672799) (lf 69823216672799)) (lf 1941733) (lf 1144021518340046878)) (node (node (lf 954846693886673028) (lf 1116992771199516718) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12249124504285802430476) (lf 8560054952304818077732) (lf 12249124504285802430476) (lf 12249124504285802430476)) (lf 8523833403) (lf 1008916280780783688)) (node (node (lf 319523) (lf 1008919572671742016) (lf 319523) (lf 319523)) (lf 5973385289) (lf 3359031) (lf 7822320290746845429784)) (node (node (lf 8929061901273685835922) (lf 1062937482117349384) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1013431976446263456) (lf 3416479) (lf 1144024264971190300))) (node (node (node (lf 1122313) (lf 1117009263874179112) (lf 1122313) (lf 1122313)) (node (lf 1614019) (lf 1071934784022216718) (lf 1614019) (lf 1614019)) (lf 1908945) (lf 123156241842220)) (node (node (lf 10330573011789929414664) (lf 1117005965339246638) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 53331750412361) (lf 855775192826708006) (lf 53331750412361) (lf 53331750412361)) (lf 2089087) (lf 1144050655733727352)) (node (node (lf 126456052375714) (lf 9371954909019137376334) (lf 126456052375714) (lf 126456052375714)) (lf 16711885001) (lf 3375433) (lf 900806791724777500)) (node (node (lf 93696104730989123407757334) (lf 882780298319200264) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7315693637) (lf 878304192119652376) (lf 900806791724892190))) (node (node (node (lf 3020136461) (lf 1144014369366392876) (lf 3020136461) (lf 3020136461)) (node (lf 13893165191) (lf 1062940782262845478) (lf 13893165191) (lf 13893165191)) (lf 16712114389) (lf 100066497396790)) (node (node (lf 10671579275) (lf 1144014369366474806) (lf 10671579275) (lf 10671579275)) (node (lf 1728659) (lf 1098971775351849002) (lf 1728659) (lf 1728659)) (lf 3293449) (lf 819738698689347608)) (node (node (lf 129205167022219) (lf 950352989393338382) (lf 129205167022219) (lf 129205167022219)) (lf 1810587) (lf 3391829) (lf 139646432772124)) (node (node (lf 1531963) (lf 6125057699778824273932) (lf 1531963) (lf 1531963)) (lf 7047274535) (lf 100066497314844) (lf 9150404802561591132190)))) (node (node (node (node (lf 1597587) (lf 9371954882630858309662) (lf 1597587) (lf 1597587)) (node (lf 35738356211743) (lf 882782497342423052) (lf 35738356211743) (lf 35738356211743)) (lf 1117020816129425608) (lf 89620801388574)) (node (node (lf 1712269) (lf 1008919572671741996) (lf 1712269) (lf 1712269)) (node (lf 15772278987) (lf 1062957274937262148) (lf 15772278987) (lf 15772278987)) (lf 8121131065) (lf 109962102112320)) (node (node (lf 105014166282383) (lf 8265096210403906191418) (lf 105014166282383) (lf 105014166282383)) (node (lf 1777863) (lf 1044942872669356092) (lf 1777863) (lf 1777863)) (lf 3195173) (lf 9150404799263056248856)) (node (node (lf 11142112669538808283150) (lf 129757338239036) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 778271) (lf 3342697) (lf 927843783054671900))) (node (node (node (lf 13221601413) (lf 1008908577555300392) (lf 13221601413) (lf 13221601413)) (node (lf 140200551866527) (lf 936836692953399310) (lf 140200551866527) (lf 140200551866527)) (lf 16040943823) (lf 10939269160)) (node (node (lf 3691241495) (lf 1116994970222805038) (lf 3691241495) (lf 3691241495)) (node (lf 100948774286038799349235726) (lf 1044925280483213348) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 2056379) (lf 1008919579315667022)) (node (node (lf 1400995) (lf 1117009263874179136) (lf 1400995) (lf 1400995)) (lf 8120967257) (lf 3359035) (lf 8265069170114444247064)) (node (node (lf 16443023509) (lf 8560027915313891016712) (lf 16443023509) (lf 16443023509)) (lf 1925349) (lf 3473791) (lf 1008922871206674460))) (node (node (node (lf 79791760605869319544422404) (lf 1144050653250650152) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 5704851525) (lf 90170691354660) (lf 5704851525) (lf 5704851525)) (lf 9224480056519836713138) (lf 107214597963822)) (node (node (lf 88520954912905) (lf 1117015860944044078) (lf 88520954912905) (lf 88520954912905)) (node (lf 14027448521) (lf 1071947978161717286) (lf 14027448521) (lf 14027448521)) (lf 1148555360443547838) (lf 837753097467166744)) (node (node (lf 31338833174565) (lf 9372062998708729348180) (lf 31338833174565) (lf 31338833174565)) (lf 761883) (lf 3539273) (lf 1116979577059786780)) (node (node (lf 1107989974220062870) (lf 1071931485487333384) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 6778560549) (lf 900827138058944536) (lf 1144001175226777630))) (node (node (node (lf 10671480971) (lf 954865381221548076) (lf 10671480971) (lf 10671480971)) (node (lf 44535120437257) (lf 882798996190953514) (lf 44535120437257) (lf 44535120437257)) (lf 2023543) (lf 954870335600754742)) (node (node (lf 837756402512576650) (lf 9150512902146787754038) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 102762089264516544363790356) (lf 1062942977796046890) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3424537) (lf 1116976278524985368)) (node (node (lf 1053944578863022218) (lf 950352990869733412) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 2056395) (lf 3359063) (lf 113254932512796)) (node (node (lf 105015911276715) (lf 7010501415318493364236) (lf 105015911276715) (lf 105015911276715)) (lf 16040911015) (lf 10939269148) (lf 9150422816960100646942)))) (node (node (node (node (lf 2483101701) (lf 4295327784) (lf 2483101701) (lf 2483101701)) (node (lf 69823350956063) (lf 882782497342455820) (lf 69823350956063) (lf 69823350956063)) (lf 15906726091) (lf 927831144039825438)) (node (node (lf 936836692953890952) (lf 1117009263874179116) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 7315529797) (lf 1071986464424575084) (lf 7315529797) (lf 7315529797)) (lf 1121531563521933528) (lf 116561319460928)) (node (node (lf 8191210140627843072142) (lf 9371954898024021098554) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 2023635) (lf 1062977062656868412) (lf 2023635) (lf 2023635)) (lf 3326245) (lf 9150422813661565763608)) (node (node (lf 91277957943849737030778894) (lf 8559919828922833928200) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 1826975) (lf 3195253) (lf 113254932676636))) (node (node (node (lf 1006706695) (lf 116553870213160) (lf 1006706695) (lf 1006706695)) (node (lf 1144019321196298398) (lf 738668408241160206) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 1144045712696983758) (lf 136352529055784)) (node (node (lf 12282175639) (lf 116553870213166) (lf 12282175639) (lf 12282175639)) (node (lf 8781650092566125297862) (lf 1044925280483246116) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16846332141) (lf 1008922877850550356)) (node (node (lf 10773348923201055662114) (lf 8265096218100487585864) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 8120901657) (lf 3350935) (lf 9371900836136794882072)) (node (node (lf 134152365310100) (lf 747672308961034248) (lf 134152365310100) (lf 134152365310100)) (lf 1990891) (lf 878288798956634136) (lf 1144037459110920220))) (node (node (node (lf 13490135177) (lf 116553870065708) (lf 13490135177) (lf 13490135177)) (node (lf 1026930679425286276) (lf 1044925284241702948) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16712114419) (lf 109964249595950)) (node (node (lf 972861642219094152) (lf 8264979114614571089974) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 15101206729) (lf 1044926379994873894) (lf 15101206729) (lf 15101206729)) (lf 8523817057) (lf 711652306961285144)) (node (node (lf 57728185999399) (lf 122604673794056) (lf 57728185999399) (lf 57728185999399)) (lf 1007691) (lf 3457357) (lf 100059182333980)) (node (node (lf 31339772715033) (lf 639588116927201292) (lf 31339772715033) (lf 31339772715033)) (lf 16443613413) (lf 1008895936929988632) (lf 900806791724908574))) (node (node (node (lf 13892837519) (lf 109955995140140) (lf 13892837519) (lf 13892837519)) (node (lf 99135164195684672269221896) (lf 97867272781874) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16712130803) (lf 1144014371850010678)) (node (node (lf 10478164998020038606868) (lf 9150593966940080570422) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8117540287063797563540) (lf 8707800044979138199594) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3375389) (lf 837753097467297816)) (node (node (lf 33538124898317) (lf 1062972118612672548) (lf 33538124898317) (lf 33538124898317)) (lf 6510321749) (lf 3440987) (lf 139646432804892)) (node (node (lf 9224227823600260169882) (lf 8781388846397831544844) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1908841) (lf 113262784528412) (lf 1008893184392560670))))) (node (node (node (node (node (lf 1335429) (lf 9371846796239801221150) (lf 1335429) (lf 1335429)) (node (lf 1423172670715166748) (lf 765688906493804556) (lf 1423172670715166748) (lf 1423172670715166748)) (lf 13282196222757233557544) (lf 136350381572124)) (node (node (lf 1171593) (lf 139646432968748) (lf 1171593) (lf 1171593)) (node (lf 7969930299079227113608) (lf 107762877497404) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16577880247) (lf 927848738104918074)) (node (node (lf 10551960965571011592206) (lf 954865381221597242) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 974937) (lf 129749620326456) (lf 974937) (lf 974937)) (lf 3359007) (lf 1116976278525018136)) (node (node (lf 59926403915789) (lf 950367284923760682) (lf 59926403915789) (lf 59926403915789)) (lf 761885) (lf 3473761) (lf 139646432821276))) (node (node (node (lf 4630814725) (lf 136347495268392) (lf 4630814725) (lf 4630814725)) (node (lf 69823216705567) (lf 8707718963693170966540) (lf 69823216705567) (lf 69823216705567)) (lf 9224444023324234301610) (lf 1116982328389730334)) (node (node (lf 10268876947) (lf 837769590141796398) (lf 10268876947) (lf 10268876947)) (node (lf 12249052440094292082700) (lf 765702100633337892) (lf 12249052440094292082700) (lf 12249052440094292082700)) (lf 136905574121688) (lf 139651063988288)) (node (node (lf 15100813465) (lf 1117002666804314176) (lf 15100813465) (lf 15100813465)) (lf 9076798002143725928598) (lf 3457327) (lf 1008889885857677336)) (node (node (lf 12550824083) (lf 87970057519112) (lf 12550824083) (lf 12550824083)) (lf 8302034753247350751392) (lf 3506553) (lf 927851479636181020))) (node (node (node (lf 11208351879) (lf 1117002666804314152) (lf 11208351879) (lf 11208351879)) (node (lf 4362575929) (lf 1044913185855307790) (lf 4362575929) (lf 4362575929)) (lf 15906709713) (lf 13086752812)) (node (node (lf 1253401) (lf 954873077803057198) (lf 1253401) (lf 1253401)) (node (lf 1712209) (lf 765703200144965670) (lf 1712209) (lf 1712209)) (lf 16779149532) (lf 1117015865977405536)) (node (node (lf 88859811084653856798556166) (lf 9150539936938691559502) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 15101272265) (lf 3522881) (lf 86864371630108)) (node (node (lf 93696104730989123407855654) (lf 74770817679368) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 8929278100447367282850) (lf 107212584632344) (lf 1008893184392364062))) (node (node (node (lf 11476885643) (lf 900819985864507436) (lf 11476885643) (lf 11476885643)) (node (lf 13893181639) (lf 91270203015206) (lf 13893181639) (lf 13893181639)) (lf 16712114389) (lf 139648916504622)) (node (node (lf 3959660571) (lf 954863182198341686) (lf 3959660571) (lf 3959660571)) (node (lf 1745107) (lf 93462515351594) (lf 1745107) (lf 1745107)) (lf 3547567) (lf 9150296712871999160344)) (node (node (lf 57728185999369) (lf 122604942229516) (lf 57728185999369) (lf 57728185999369)) (lf 1810643) (lf 3490127) (lf 116553870016540)) (node (node (lf 66524816023577) (lf 87970325954572) (lf 66524816023577) (lf 66524816023577)) (lf 15369543845) (lf 107212987154460) (lf 819741997895434270)))) (node (node (node (node (lf 1597575) (lf 9150539910550412492830) (lf 1597575) (lf 1597575)) (node (lf 35738356244511) (lf 8707628891700623392780) (lf 35738356244511) (lf 35738356244511)) (lf 16712016101) (lf 107212987269150)) (node (node (lf 10805682313) (lf 1117002666804314156) (lf 10805682313) (lf 10805682313)) (node (lf 8560262142083443753096) (lf 130852622024764) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 2039929) (lf 1116999922454822970)) (node (node (lf 86441664369572064459407374) (lf 7822320309438543102010) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 103367511432038938879508502) (lf 1062957271447273528) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3490079) (lf 1116976278525034520)) (node (node (lf 61026049810471) (lf 1071972721200316458) (lf 61026049810471) (lf 61026049810471)) (lf 794719) (lf 3162467) (lf 1116992771199516700))) (node (node (node (lf 13221568645) (lf 1008906378532012072) (lf 13221568645) (lf 13221568645)) (node (lf 69823216607263) (lf 8707800028486463782924) (lf 69823216607263) (lf 69823216607263)) (lf 1957999) (lf 10939105320)) (node (node (lf 1237015) (lf 1144014369366392878) (lf 1237015) (lf 1237015)) (node (lf 1695823) (lf 8707628904894762926116) (lf 1695823) (lf 1695823)) (lf 2089211) (lf 1117002671837872200)) (node (node (lf 417827) (lf 1117005965339246656) (lf 417827) (lf 417827)) (lf 8120901717) (lf 3424567) (lf 9150485864056349065240)) (node (node (lf 12013838485) (lf 6125057697579801018376) (lf 12013838485) (lf 12013838485)) (lf 843877) (lf 3359103) (lf 1008919572671741980))) (node (node (node (lf 40134926082057) (lf 1144030862041055272) (lf 40134926082057) (lf 40134926082057)) (node (lf 1630403) (lf 87970862825492) (lf 1630403) (lf 1630403)) (lf 130857723298000) (lf 123158389325868)) (node (node (lf 10330573028832560988180) (lf 1008922871206674478) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 6510223433) (lf 936839987327336486) (lf 6510223433) (lf 6510223433)) (lf 115457101795695841518534718) (lf 1144050657881211000)) (node (node (lf 126455045701766) (lf 9372062995410194464846) (lf 126455045701766) (lf 126455045701766)) (lf 14564270233) (lf 3408201) (lf 927828389891653660)) (node (node (lf 105015642841255) (lf 936823494652952584) (lf 105015642841255) (lf 105015642841255)) (lf 7315693605) (lf 89620398735384) (lf 954849988058644510))) (node (node (node (lf 9463480452) (lf 102258876825644) (lf 9463480452) (lf 9463480452)) (node (lf 8486430125394151096454) (lf 1071947981517602854) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16443547861) (lf 107214598045750)) (node (node (lf 12550660251) (lf 7822320307239519846454) (lf 12550660251) (lf 12550660251)) (node (lf 1744981) (lf 882798990016872490) (lf 1744981) (lf 1744981)) (lf 3326217) (lf 83567179005976)) (node (node (lf 102266058326154) (lf 1071979316391034894) (lf 102266058326154) (lf 102266058326154)) (lf 1728715) (lf 3424597) (lf 3087368220)) (node (node (lf 94902964506261946789871642) (lf 6272631652368769122316) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 7449927719) (lf 107214597963804) (lf 837756396404949022)))) (node (node (node (node (lf 7158066364012550996100) (lf 9372062969021915398174) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 69823350956087) (lf 936825693676175372) (lf 69823350956087) (lf 69823350956087)) (lf 7449960523) (lf 107212987432990)) (node (node (lf 1319049) (lf 1117005965339246636) (lf 1319049) (lf 1319049)) (node (lf 13893197963) (lf 1044949473497514064) (lf 13893197963) (lf 13893197963)) (lf 66528306077753) (lf 109964249595968)) (node (node (lf 8191075032088930599054) (lf 9150539925943575281722) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 2023641) (lf 1062957271447273532) (lf 2023641) (lf 2023641)) (lf 3227941) (lf 9371765728147973521432)) (node (node (lf 11142328850567594852390) (lf 6051162634893771505672) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 1843423) (lf 3285391) (lf 1008908577555300380))) (node (node (node (lf 11074183301) (lf 1116994970222805032) (lf 11074183301) (lf 11074183301)) (node (lf 140200551833759) (lf 1062937482520002574) (lf 140200551833759) (lf 140200551833759)) (lf 17114718439) (lf 13086752808)) (node (node (lf 10268893331) (lf 1144016568389681198) (lf 10268893331) (lf 10268893331)) (node (lf 100949364644900102929465358) (lf 1062939679261130788) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 17114816755) (lf 1117005968225271886)) (node (node (lf 1466531) (lf 1144030862041055296) (lf 1466531) (lf 1466531)) (lf 6510288921) (lf 3391803) (lf 9150512885654113337368)) (node (node (lf 11946721428) (lf 8707601867903835865096) (lf 11946721428) (lf 11946721428)) (lf 1876163) (lf 3506559) (lf 1117009263874179100))) (node (node (node (lf 10268778631) (lf 100059182383148) (lf 10268778631) (lf 10268778631)) (node (lf 97926681115941660810297348) (lf 90170691387428) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 2007157) (lf 107214866432046)) (node (node (lf 720660063086346376) (lf 1144037459110920238) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 15101206735) (lf 855775192826740774) (lf 15101206735) (lf 15101206735)) (lf 1148555359906676926) (lf 83567178907672)) (node (node (lf 22542605918217) (lf 9372063005305799114848) (lf 22542605918217) (lf 22542605918217)) (lf 680011) (lf 3375437) (lf 1144001175226662940)) (node (node (lf 35737953558569) (lf 8707745983091911983112) (lf 35737953558569) (lf 35737953558569)) (lf 15906709733) (lf 927831143637172248) (lf 819741997224280094))) (node (node (node (lf 13892706443) (lf 1008908577555300396) (lf 13892706443) (lf 13892706443)) (node (lf 57729259970569) (lf 936842191719497770) (lf 57729259970569) (lf 57729259970569)) (lf 8523817079) (lf 1008913531129298998)) (node (node (lf 33537050976269) (lf 8265096208204882935862) (lf 33537050976269) (lf 33537050976269)) (node (lf 102762974726248130400632852) (lf 1071950177185005610) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3473689) (lf 1143997876691861528)) (node (node (lf 33538124898341) (lf 116009483075620) (lf 33538124898341) (lf 33538124898341)) (lf 1663131) (lf 3424599) (lf 116553870049308)) (node (node (lf 1126004372998078618) (lf 7674584201973245181964) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16577781927) (lf 13086752796) (lf 900806791725056030)))) (node (node (node (node (lf 4630585349) (lf 109955994976296) (lf 4630585349) (lf 4630585349)) (node (lf 34638576148527) (lf 936825693676208140) (lf 34638576148527) (lf 34638576148527)) (lf 15906726059) (lf 927848736225869854)) (node (node (lf 3422773267) (lf 1144030862041055276) (lf 3422773267) (lf 3422773267)) (node (lf 5436383245) (lf 747687701855387684) (lf 5436383245) (lf 5436383245)) (lf 136905708437736) (lf 123156241842240)) (node (node (lf 8191210140077751713934) (lf 9372062984415078187066) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1728663) (lf 1071984262045827132) (lf 1728663) (lf 1728663)) (lf 3162407) (lf 9371783742546483036184)) (node (node (lf 1466419) (lf 8707493781512778776584) (lf 1466419) (lf 1466419)) (lf 1843297) (lf 3277173) (lf 116553870213148))) (node (node (node (lf 2617319431) (lf 123151745286184) (lf 2617319431) (lf 2617319431)) (node (lf 139650796044446) (lf 747675607495917582) (lf 139650796044446) (lf 139650796044446)) (lf 16040960233) (lf 139648916504616)) (node (node (lf 10671546515) (lf 123151745286190) (lf 10671546515) (lf 10671546515)) (node (lf 8191291231262545068174) (lf 1062939679261163556) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16443613405) (lf 1117009268907638868)) (node (node (lf 10773348921001831055364) (lf 9371900862525073948744) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 15101272277) (lf 3375425) (lf 9150593950447406153752)) (node (node (lf 16375906452) (lf 8560036922513145774088) (lf 16375906452) (lf 16375906452)) (lf 1925315) (lf 107212584583192) (lf 1144050653250650140))) (node (node (node (lf 900803497552822404) (lf 123151745138732) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8412670170696942895236) (lf 1062939682751217700) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16712114419) (lf 123156241842222)) (node (node (lf 972865490711134344) (lf 9150422830154240180278) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 15101206729) (lf 1062940778772791334) (lf 15101206729) (lf 15101206729)) (lf 8523817025) (lf 6862900447727854010392)) (node (node (lf 57727112241161) (lf 950349690724188172) (lf 57727112241161) (lf 57727112241161)) (lf 614427) (lf 3359055) (lf 102258474024988)) (node (node (lf 66524279136297) (lf 738678309214519308) (lf 66524279136297) (lf 66524279136297)) (lf 15906676933) (lf 1008913529116033048) (lf 954849988058660894))) (node (node (node (lf 927828394254614662) (lf 113254932676652) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 99135754527527676485877768) (lf 10737909816) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 17114800375) (lf 1144021519950659638)) (node (node (lf 10478164998020038606860) (lf 9371954895824997842998) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 9003002018649834406036) (lf 8707908131370195288106) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3391773) (lf 83567179038744)) (node (node (lf 59927477723179) (lf 950352991003951142) (lf 59927477723179) (lf 59927477723179)) (lf 794717) (lf 3318163) (lf 4295344156)) (node (node (lf 35738222026797) (lf 747674507715854348) (lf 35738222026797) (lf 35738222026797)) (lf 66527500509225) (lf 116559171977244) (lf 1116979577060065310))))) (node (node (node (node (node (lf 1597573) (lf 7822347315643144585246) (lf 1597573) (lf 1597573)) (node (lf 1564735) (lf 7010528436916257636364) (lf 1564735) (lf 1564735)) (lf 16712016103) (lf 136352529055772)) (node (node (lf 1319055) (lf 927851479636181036) (lf 1319055) (lf 1319055)) (node (lf 8560226109437932765320) (lf 114359947362364) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 17114783975) (lf 954870335869190202)) (node (node (lf 10551960982613777399830) (lf 1008908577555349562) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 729111) (lf 130849266171960) (lf 729111) (lf 729111)) (lf 3408159) (lf 1143997876691894296)) (node (node (lf 59927477723149) (lf 950373881993625642) (lf 59927477723149) (lf 59927477723149)) (lf 15101305045) (lf 3490145) (lf 837769590141796380))) (node (node (node (lf 9463472261) (lf 139646432804904) (lf 9463472261) (lf 9463472261)) (node (lf 34638307647519) (lf 7674728317161321299980) (lf 34638307647519) (lf 34638307647519)) (lf 1941613) (lf 1116999920575774750)) (node (node (lf 14295441557) (lf 100059853537326) (lf 14295441557) (lf 14295441557)) (node (lf 12249124497688330010636) (lf 7010528450110397169700) (lf 12249124497688330010636) (lf 12249124497688330010636)) (lf 2056315) (lf 927851487487967304)) (node (node (lf 123156108132504) (lf 1144024264971190336) (lf 123156108132504) (lf 123156108132504)) (lf 1777753) (lf 3522863) (lf 1116976278525181976)) (node (node (lf 16308986035) (lf 936836692550746120) (lf 16308986035) (lf 16308986035)) (lf 1013431976714764448) (lf 3187075) (lf 1008916274136809500))) (node (node (node (lf 11208417415) (lf 1144024264971190312) (lf 11208417415) (lf 11208417415)) (node (lf 1441187619047702584) (lf 1044913185855340558) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1941737) (lf 116559171977260)) (node (node (lf 31337759285257) (lf 1144024264971190318) (lf 31337759285257) (lf 31337759285257)) (node (lf 5436465225) (lf 8560054953404329705510) (lf 5436465225) (lf 5436465225)) (lf 137455329968348) (lf 1144037461594194016)) (node (node (lf 88859811120682653817520134) (lf 9371900865823608832078) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 16711950553) (lf 3547567) (lf 86864505847836)) (node (node (lf 93696104730989123407855638) (lf 1044909887320424456) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7852597349) (lf 819744752580083736) (lf 86864505962526))) (node (node (node (lf 13624500363) (lf 1008906378532012076) (lf 13624500363) (lf 13624500363)) (node (lf 13490512007) (lf 855775199403425830) (lf 13490512007) (lf 13490512007)) (lf 2040053) (lf 139651063988270)) (node (node (lf 3959676955) (lf 1008906378532094006) (lf 3959676955) (lf 3959676955)) (node (lf 1728707) (lf 1044928579018096682) (lf 1728707) (lf 1728707)) (lf 3178761) (lf 9371657641756916432920)) (node (node (lf 1400875) (lf 1062965519932293132) (lf 1400875) (lf 1400875)) (lf 1810635) (lf 3539279) (lf 123151745089564)) (node (node (lf 66524279021593) (lf 1044923083876270092) (lf 66524279021593) (lf 66524279021593)) (lf 1892455) (lf 10939072540) (lf 7822239229252087496734)))) (node (node (node (node (lf 1597579) (lf 9371900839435329765406) (lf 1597579) (lf 1597579)) (node (lf 69823350956091) (lf 8781415867995595816972) (lf 69823350956091) (lf 69823350956091)) (lf 15638241481) (lf 107212987285534)) (node (node (lf 1155209) (lf 1144024264971190316) (lf 1155209) (lf 1155209)) (node (lf 1663051) (lf 134151156957244) (lf 1663051) (lf 1663051)) (lf 8121147509) (lf 1144016570873266234)) (node (node (lf 105014166282395) (lf 7822347331036307374138) (lf 105014166282395) (lf 105014166282395)) (node (lf 1777875) (lf 1062963868517138488) (lf 1777875) (lf 1777875)) (lf 3522847) (lf 819738699360550936)) (node (node (lf 61026049810447) (lf 1098994318964588586) (lf 61026049810447) (lf 61026049810447)) (lf 778319) (lf 3211625) (lf 102258876825628))) (node (node (node (lf 10000375941) (lf 1116992771199516712) (lf 10000375941) (lf 10000375941)) (node (lf 105015911309471) (lf 8707908114877520871436) (lf 105015911309471) (lf 105015911309471)) (lf 69826438094895) (lf 13086588968)) (node (node (lf 2080579607) (lf 102258876825646) (lf 2080579607) (lf 2080579607)) (node (lf 61028331806735) (lf 8781415881189735350308) (lf 61028331806735) (lf 61028331806735)) (lf 2056435) (lf 1144024269602144328)) (node (node (lf 1351843) (lf 1144027563506122816) (lf 1351843) (lf 1351843)) (lf 5973385241) (lf 3506487) (lf 9371846792941266337816)) (node (node (lf 16443138213) (lf 738665109437841416) (lf 16443138213) (lf 16443138213)) (lf 106994141370981130044981282) (lf 3383707) (lf 1117005965339246620))) (node (node (node (lf 9740061028098481635332) (lf 1117015860944044072) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1663171) (lf 7674728321559367811092) (lf 1663171) (lf 1663171)) (lf 7852679219) (lf 139648916504620)) (node (node (lf 10330573028832560988168) (lf 1117009263874179118) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 123709085573321) (lf 1044926379994841126) (lf 123709085573321) (lf 123709085573321)) (lf 140204310388927) (lf 83565568294936)) (node (node (lf 1035927981061849222) (lf 9150593983432754987092) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 16711884953) (lf 3424585) (lf 954849988058529820)) (node (node (lf 1107989974220161174) (lf 1044909887320457224) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 7852564549) (lf 107212584779800) (lf 1008893184392396830))) (node (node (node (lf 1171471) (lf 900822184887795756) (lf 1171471) (lf 1171471)) (node (lf 1646665) (lf 93469226270762) (lf 1646665) (lf 1646665)) (lf 2007269) (lf 927848737836482614)) (node (node (lf 12550627475) (lf 7822347328837284118582) (lf 12550627475) (lf 12550627475)) (node (lf 64327135043605) (lf 936842186350624810) (lf 64327135043605) (lf 64327135043605)) (lf 3375385) (lf 954846689523728408)) (node (node (lf 128655344099490) (lf 950352989795991572) (lf 128655344099490) (lf 128655344099490)) (lf 2056403) (lf 3473749) (lf 4295327772)) (node (node (lf 94905178124558541550665770) (lf 738667308461096972) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 6912794663) (lf 102265520603164) (lf 7822257243650597011486)))) (node (node (node (node (lf 1089541) (lf 100059182366760) (lf 1089541) (lf 1089541)) (node (lf 35738356146207) (lf 1044912086343680012) (lf 35738356146207) (lf 35738356146207)) (lf 16040960235) (lf 900809546275553310)) (node (node (lf 1712265) (lf 1144027563506122796) (lf 1712265) (lf 1712265)) (node (lf 1053955576127045770) (lf 1062963872007028816) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 8121032761) (lf 113262784528448)) (node (node (lf 8191210140627843104918) (lf 9371900854828492554298) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1777815) (lf 1044949469739221052) (lf 1777815) (lf 1777815)) (lf 3260709) (lf 837753097870065688)) (node (node (lf 11142328850567594852366) (lf 630578718649188360) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1827023) (lf 3482023) (lf 1116994970222805020))) (node (node (node (lf 13221666949) (lf 109955995140136) (lf 13221666949) (lf 13221666949)) (node (lf 105015844192414) (lf 1071944681774759950) (lf 105015844192414) (lf 105015844192414)) (lf 16040911055) (lf 109964249595944)) (node (node (lf 10671562903) (lf 109955995140142) (lf 10671562903) (lf 10671562903)) (node (lf 100949364644900102929432590) (lf 882795691481989156) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 17114816747) (lf 1117005970372755534)) (node (node (lf 1351717) (lf 1117015860944044096) (lf 1351717) (lf 1351717)) (lf 8120901705) (lf 3506491) (lf 8265096191712208519192)) (node (node (lf 16376021156) (lf 6272640657369000624136) (lf 16376021156) (lf 16376021156)) (lf 1925351) (lf 107212584484888) (lf 1144030862041055260))) (node (node (node (lf 110511187370119) (lf 4295344172) (lf 110511187370119) (lf 110511187370119)) (node (lf 1026937276696404162) (lf 882795697656070180) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 1675405039932162148) (lf 10939269166)) (node (node (lf 7969714099905612644488) (lf 1144050653250650158) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 15101206735) (lf 882796790993616934) (lf 15101206735) (lf 15101206735)) (lf 1148553160883421374) (lf 1116976278524887064)) (node (node (lf 57727112241189) (lf 950352988990685192) (lf 57727112241189) (lf 57727112241189)) (lf 1007699) (lf 3391821) (lf 2953117724)) (node (node (lf 35737953558553) (lf 6051171644292049518604) (lf 35737953558553) (lf 35737953558553)) (lf 15638241477) (lf 927848735823216664) (lf 837756396002197534))) (node (node (node (lf 10671480967) (lf 1116994970222805036) (lf 10671480967) (lf 10671480967)) (node (lf 57729796874249) (lf 1044928582776586282) (lf 57729796874249) (lf 57729796874249)) (lf 8121147447) (lf 1116992774085738550)) (node (node (lf 10478020865789331144716) (lf 9150539923744552026166) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 134704470204565) (lf 8707718980185845383210) (lf 134704470204565) (lf 134704470204565)) (lf 3490073) (lf 83565971079192)) (node (node (lf 24741897609229) (lf 122606552842276) (lf 24741897609229) (lf 24741897609229)) (lf 2056347) (lf 3359067) (lf 123151745122332)) (node (node (lf 1126004372998013082) (lf 8560027917512914272268) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 15503777959) (lf 109962102112284) (lf 927828389891932190)))) (node (node (node (node (lf 2483134469) (lf 113254932512808) (lf 2483134469) (lf 2483134469)) (node (lf 34638576148511) (lf 1044912086343712780) (lf 34638576148511) (lf 34638576148511)) (lf 16040943787) (lf 954870333990141982)) (node (node (lf 7748434236364146507923) (lf 1117015860944044076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7315529741) (lf 747687702123823140) (lf 7315529741) (lf 7315529741)) (lf 136905708437720) (lf 123158389325888)) (node (node (lf 10805829785) (lf 927851479636181056) (lf 10805829785) (lf 10805829785)) (node (lf 2023623) (lf 1071986461069115452) (lf 2023623) (lf 2023623)) (lf 3457325) (lf 900803493190172696)) (node (node (lf 11289920815357025861650) (lf 639585917903945736) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 12986944728738600517712) (lf 3252619) (lf 123151745286172))) (node (node (node (lf 2617368583) (lf 136347495432232) (lf 2617368583) (lf 2617368583)) (node (lf 139650796011678) (lf 765690006005432334) (lf 139650796011678) (lf 139650796011678)) (lf 1958125) (lf 10939121708)) (node (node (lf 10671546503) (lf 136347495432238) (lf 10671546503) (lf 10671546503)) (node (lf 8781650092566125297806) (lf 1071946878650122276) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 137455329968348) (lf 1144030864524427348)) (node (node (lf 125355399856260) (lf 9150593976835685220424) (lf 125355399856260) (lf 125355399856260)) (lf 14564368585) (lf 3408193) (lf 9371954879332323426328)) (node (node (lf 1499191) (lf 8707610875103090622472) (lf 1499191) (lf 1499191)) (lf 1925283) (lf 89620398571544) (lf 86864371712030))) (node (node (node (lf 9597722763) (lf 136347495284780) (lf 9597722763) (lf 9597722763)) (node (lf 1026937276495052932) (lf 1071946882005975076) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16443662549) (lf 123158389325870)) (node (node (lf 972865490711117960) (lf 9371783759039157452854) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1712329) (lf 1071947978161750054) (lf 1712329) (lf 1712329)) (lf 8523620417) (lf 711652308303462424)) (node (node (lf 31338833158153) (lf 1004392886252634124) (lf 31338833158153) (lf 31338833158153)) (lf 1007643) (lf 3408207) (lf 4295295004)) (node (node (lf 66524279136281) (lf 747685508469276684) (lf 66524279136281) (lf 66524279136281)) (lf 15906676901) (lf 1116982327987077144) (lf 1008893184392413214))) (node (node (node (lf 1171597) (lf 116553870213164) (lf 1171597) (lf 1171597)) (node (lf 128107132035269) (lf 104464342564920) (lf 128107132035269) (lf 128107132035269)) (lf 16712130791) (lf 102265520652346)) (node (node (lf 85837127663780156267462668) (lf 9372062982216054931510) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9002984002601856041108) (lf 8781695107665167712298) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3440925) (lf 927825091356885016)) (node (node (lf 59926403964941) (lf 950357389318963242) (lf 59926403964941) (lf 59926403964941)) (lf 6510321693) (lf 3375457) (lf 113254932529180)) (node (node (lf 35738222026781) (lf 747674507984289804) (lf 35738222026781) (lf 35738222026781)) (lf 13282196222757368004648) (lf 116561319460892) (lf 1144001175226941470))))))
set_option maxRecDepth 524288 in
private def p19245 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x81c05b80ed0736047c08a806f00f621f4164842f08f20e442b2819a838b029402c419b838a072c0ce830903f20adc0b385670336151c2934565872214bc29685890b4615942d882b506b6133240dc81b110a1384450481b89ba1d5a40bc14303951efe1688b4c8b6706642d985258b2e14923abc4db11011ba659681068c5b1d5c60e86e91036205c5fb88270912208c1ca84ad17f2134c19e8235104218b43df4c1d90460d245fc4b5d897208c40768c1b16ba07da60dc39b018203b408e4c198716131a602c14d03a1300e1ca8c02975f0e0c05180af174920962448bc690330e6c5d7462d815e18b441281e506760e0c05180cd174a13bc22a85af0a0a2ea45f388188adb0b8c1c180a317a213fc2d1856d1809305e1ca8c0e9047206c316882509c2208a0e7c231039d305602d8b4480b3016402a80148a6b16ac29a4c1385c6094c1784c118b5e14aa607c349074d15ce2d785730619302e241848707892fee1ca82db068a0e8a2a2c5470a892d262d9881f8b2e158a40ec4711691205e40e8757102e206c5fc8c0b103e1efa5fcc62d104a206c270882317cb0e541c48be8903f2fec0918822903b1d5c40b862d104a20743df839301c602cc5fc8327103e208c1a4833d0dd220840ef80a3070603345d284ef08aa16bc282838916462f9410f8818903f0c9c18a831101c60dfc1c9862d104a136c41384ad09a2134c21c8207103e2c8c606c5050b5e15fc164839e98170c9c059862d104a076459485050b5e13bc270882306920cf437488211813028c0664bfd872a2e3a5fcc81b0c5a20945fe8827073213845fc4bfd8c5a1374412481d8eae18b4412881717fa0c9c5fd8823068a0d2419e881d0dd2208405881df180f0b8c1c180a3019a13c42d5856b180b094c1794c038712300617083a897ff10ac23784be97fb0e6c5fc8bfb8c5a2094270881a97f32e3c4114bf78c5a209426e881a964f0e6c1198b2685fb029c17e4bf585b20b025d9c481093d2e062068b4307892dde5d982f2968710a425884be966f0b945c0462f85ca2dda287c5470a1d18b640d8467093a2d0c413862d0c5e137c4118389072a0d1c20684070746127c222847b166e12fa5f9c37709852fc62d1852c97df160c5f6c5a309e52fae23f847b07892fa617083a297cf0e245f2c4b309852f8e21c82ba97770e34073839f0afe16bc057822117752ef65de850497c312dc25a83c497bf0ba425a845297bb0e34166839e97b70e6425c823309b12f6603d82bc97af0b9417e4bd581662ea25e9c5431726042217cc2e505f12d0e233847d1686127a5e8c0e503fe03ea5a1c327069e0d041a3834b16852f3e5c884f0970f038c0578b87020d2f3659680cc979702bc5d44b439046208440e86e9071a0dec171875701460b3412982f3168614725e1c4ad17370e242614463881a2e6a22dc47d0732116c23184ad17852f2623e8bc7873212b42694bc5834207d25e1c4d1178310c421a83c4977f0d3c06c4bbd8b5e15fa5ddc505020d2e661a78b98977303ac0398114974b0cbc1718ba4976f161c2c48542976b0d2c20884a297670a641b045ad8b5e16b25d8c4810182073e0d081ce975f08bc0608b2696fb08c45be4bad872a2e7a5d5c26505152ea61c9820d01ce041a2a6c56b0b5615325d3c5a30ad92e9617a80cd174715ac2d584f0974315ac2d58506973f0d1c5c74b9d8ada168c27f80fa973711f41cc8407078a12dc21884d0973302ec06c4b97873212b423e84d1086a10c424f8b9588b6118c1e24b938b1214325c8c5ab09f92e3e1c483a6971b14142d7853c971702ec24481ce9713038c5948b8781f62e1628285af09f52e0e05b8b2696b70e545ad4b8187160d0417e4b7f88fa11ac1a0849e8a3b0cd41cf43f780a214742d384e687eb0fdc1fa832496fb12e429cc48909a5053e09883f7029d0efe1df83b70086053228ac5390a292d8e1f9841f16c605425bdc41d02dd2de61f88b6c87430c4c18a83a096ef0e1c17e4b7580c605c25a4c38b0985167e5b5851084cf099c00a425584920bbc12a414f8092053a252c0371691127624e8315094914e62cf853896e7166c2d4858e96e30cfc17e45298b4e14a25b7c0cf09cb139427c44c189820da4264459d80920c922a4c5490b2a167212fc24b04bd2db6022814c96d7169c28e44198832106c1bc4b65825e2da409f83b107662d925b4c001000605341db817087cb10740b84039849600e41f2825a96cf092c01c83e504bd2d960a68b63801205c25b0c38b05f92d7e097803907ca04fa5aec063083e05c25adc387067a0e925acc5af0a092d5e18685090b4615d2375c1e303b207943754b5583ba079c3874b5380ce0de25a8c43707890e861ca83a109a20dcc15d4b4f872a0d1416e83a4969b0e5c59a4b4b884205c2146c0eb00290a1e1468313050d2d2612582f707c2097a5a3c34d01b52d161a680dc96871604202c5ab0ad5100e20283ad08052d061c182f3167f03e459ec56d0b4613fa59dc37f01f20e7c59cc4fd0b561602152c29105492cde25883c489c716d415884e30ac92cd613282c0966712e426a4b318966131a597c393067602bc0f2810b019e2cb628285af09dd037e1a780dc81ab037c18b80d496572cac3ca81fd0eed2cae0ff820310e92ca61c980e316492c9e0768116964b084c591c0b3020d) (ReplayFast.packedGroup 6 0x2fe61a7849e934f066c4d385a097ef12045bec467093d2de609781b6934f0d3c23384df093e11f4328864f1045209e23e849e8b43190c440819b022618b42338b8b09820e2c43f8329104e1bf460781db093a218c1ea81a1060b06dc61381b8833718b408980e303360c1444f81e307261374450839916fa2174433821702862c9423b80b30a5b14245f881ca83eb08c40fa43058b420dfc089819b01c60e4c259862d134e228c1cc8b7d10d2075459282130166141428485af0b4615fc296885f0286072c239830509a20e7c21c82c91129269e26f819a85fb11c417e45a189c2066a2b1c0af019910f621e84c08337044c0818881134e066c0934499872608ac591436387322df20cdc883033618b4089888306c60ccc1bf80e3072612cc1cc8b7d16f2218c28285090a16077423b80b30b5e168c2cb85a10afe15d42b1839f058a0b3443d805b069a2fdc24c83fb05160c7c130826509a20c3443e842d06aa215c03882b897ef12cc5fb436386fe038c1c9836306ce0e2c43f8bf910f60b7c60e8c210afd269e4d38880984f00d409f4c25815e079c0e149a79106044c612833301c618b44d386fd015e079c0e184ef184316bc28284db110a2de65be8863168b307c42b49a798420b7c5a288830666044c32180e3072612cc316805b185602846148b3b134e309c034816502b2026c54a8b7914d130ae02d80d49853016c1a682df059221f4132828b050a111c25284be984f0b7c5404c219106044c199837f072621ec61082c505b20e7c43e857f04c60a442d7855d0566308e03888569843220c612862d1846077426d8c2110c530961cc819a98472a04166887a98432df44424b459106044c316836306ce0e2c43f8c210dfa0dfc071839317f221ec16f8c1d0afe16bc2828b4498430ccc0f38c0e968b016c42b8c1f10c602ec5a24c1f8726089c5914c1d86660e7c26d82c9110a21f45f1c26517c5303e1c5887f05c60dfc0718393015e028c0e184f109e616ac2d184fd0ad6160c07c82f3053a14725fcc33307260ff41668253073e15fc2c185af0b4614142a7827904c20c24131810510fa01bc16c82bc8227044c1c48b8b02260f943e8838917b61b6c3e4862d03c60cec1c4839509662fec17087cb0746013419e87cd05c60e0c05180c909e216ac2b582f517ef11542614bdb872a0d241d3c125074d2f162d7855c971712cc23384c2970712cc5e243e58246300a068c13307c90326068830701912dc61c483fd17f621ea114c229102d2d8e23a8389098611545fd849907fa21ea5b0c389072a04846074b5d81622d360a18a630396304429e4b3597da1502565c2e516c1298e108824693bf1374450481b89c2182e26f88a28b6311fc203849a8337136c44241138226066c3e787c90c1a182c1cc84b309c21f4423e84d10a47116c21f84c083eb06845c5419b896608cc07681f503ee04d40cd8523103618b443381d5073216c442e481b8a4612cc11980ed03ea04d40cd81f709c218b4259852b10d207541cc885f0b6308440a18acb16c62cca291c4b3046614ac4408523110514ae1cc847d09a5148e25980ed046607d409a819b10c6067431683330326077423b86fd0162070c27785af0a5607240a188568387033406780a10146013443f887b03530b941c5847116e1066e2448b5d17b5064e11983990b61044e259881b0336228c3e980ed022608bc5e24113910a18b445081a90e0e03b41bf84b310d6044c0fa81f7033a059c43080b1066a07841c682110286070c295852d0b5e168c277857f0a46033c28e8193032a0134162806f085a0abc4478b4d112d044e44281a90e0e18b40f0886b08ce03b41cd84b3040e21844ef8143022602c419a837f071a193c32884c1098610ac21483650716227417180a3019a13bc27884f30b5e16ac2d1852b0ad6160c0e581c305e61474239819d04a60b141648453111e225c5a88b3493bf18b443588610286221438381e10c9e277c05f814914c5277e316886b10c2050c4ef41a981da193c25980b7170608bc60d848103ea07dc0e981a917ed2e0e076811f0c5a21ac4308143016e277e1cd864f022a01ec03b808b112e05241648a688337206c0cd89df09be1f3a5b0c46516c1277e5c189df1762137c44f4bf780c601145b48b6d077200524efc4b301da2e0c0fb816703ea067431684df10ce075410a847913be1c0c05881c70a5a168c291885d042a0e6c0a18195032610b4217806f112604741908bf4970712cc3168207045e137c433885d113e075423c814313be1c0c05881cb0a562cde2d784ef08ce130c1c5889914db0cbc60449df81da02dc316886710ba050c325839b023e045403d8077011601fc449814914d2277c2178a6d053e10fc535482195ba0a7c4ff42fd85ca0e2c17e41c5816e0e6c08f811501ba036403981c48337206c259862d0f92220c076819b166e07d441086fd03b606844314b378c5a08bc43181db0dfa209e1a784670c861914411c4c1093e10ac2148bea8337220407684b3033607dc4118c1b00c60304240864302e20edc5b681d2904718b4440886310421bf42b2c85708f208a40a1856490430e6c2d8c11f1705066e31684b3040e08bc431885708f2050c2b2819b0df915960588335039614ac2d784ef019a0284051887f0a4f119c59b419b8c5a08bc43188570286)) (q (ReplayFast.packedGroup 6 0x70c239856b17ca222c43a87cf0e060ce402680af019e2cb45d444739036215a0e1c62d0336035c2d0811308e612b429c81c30a0a07fc1f2889f0eaf1c0c42e8867041611dc5ae450587ca21d2239c19b10360f9437e40d78336044c31684730c86035c282860b10ea2cac072864503c6227a322c60b10ea1f3c10684ad07321c043ab4505895a0e341bf84e110ee1f4443280e503fe083443181d510d202ec32285050b5e13ec5e880a100b6036a436c4290789218e32282fd8a0a16bc29e824681af044c0cd84730c8612b43168b610a72218c43a8b2b113e219c42e81e314c614fc2d584fd05fa22641c180d690c7044c0cd84730c8612b429c862d06fe138443b886910be07fc0ea8a630a7e16ac27e80d797a2028405b811f00b6035a321c5c10c170e245fd45c18b82182c44f45c189c2277a239c19b022618b43218863073211cc2e0888a88e7218c1cc84730b8304945c7447390c612b41cc862d0226066c32188751656227c07281e3066e17043e78393041a1c0426884730912219c5ea80b30a12168c2ba82fd10ca226444982e304c60c32380c3930872217444984f780e213da2e0c62d113e0ff4256886d090e15442e082c71125170625685390c5a227c0f18399023e1c042e0486d895a0e642688439023e21b2380c0b70c9a192c045811501d203ac38045c190ce192c31685c110b921b65fe8893095a14e4433864b073218b4268843510ba052c0a18443058e110457148638c5a044c0cd86430336215e5f286fc8f9321dc26e88788dfb277c44f4643903615ae25681c38386138444641c389c2070c07281ff0dfa12241c68869041215ac3e88b230a0a16bc2bf88650c8515ae2b585430b12161c2a886428dfb0e641c684d309a2081c21c86430afe161c2d785890a0a150c2b5853909c219163e8885f112a01c4084464386620dfc1c684e1073e0b2c44a456b89c2159642f88690abb0754531435b89be223a0e1c4e110ed066e0e1819b11020a3e1a38be48337066c0e181130c5a1bf41bf838d10da03942b28885073212b423e84d1085a10e443e828f06820d2c43f887b0596098c28e856b0afe0d6c2d7855d05610a3e23e86450c860a3a2b2c6fd01ca12ac2b2886317ee0d041a5887f10f60b342b5c0a305c60cd41bf838d0a3a2cec2bf85810b5e16ac2bb856b16ed159637e81db0ac9192623e850d869e2df20cdc1c30c861914286819b110216d61ca8125173d14361a78b96851f116c24f419b8386044c436888503361f2442b834f051e2fdc431428f86620894255837f071a039405984790932141428385090a1a16bc2d585a30b1215fc2bc85750b6a0e7c32484cd058a0b2c1478355085a21f4186839704c20aea42bc87b0dd3104413e44e38902128a13ec4670939066e05b811f0336016c06f419b8c8a190c111887d071a0d3c43d82cd04c62fdc4368885033612ac43184790522215c21784e30999088e08f80b7073601ec08a80e901d6016406f41c38c5a044c4418223038622041c486e9110a12b413e89a70f911ba631681131106088c0e1888107121bf419d886d01ca0e444d387c9184a02bc11286e8934f0e540918c0083871bf40f3833b10da039426d8885095a070c3e48c2509de16bc4328505134e21f20e1c4ad06fe0e3429c88630162070c27985a30b060e7c164855110f9088e111888302262cdc0db8880966f21b4072837f09b6221419984ad0f920e4c432887d181a269e256839907262d14431848909a6081c611810890cb0e6421c875789a2135424482368447088c5b088808a970e6c13282d317b1088e1118885016e047c60a84ad0aa221f408f88830c5a0ccc1c680b70736190c322887b07fa0b3413182910a9616bc2ae82b3056201bc216811509a203a407583150e03016406e464986fe0e34072836105c60bf443f454b8a9609e4129887f0c8f0d0c17e4539873608d429c45c1829616fe0a18acc8aa30e6c21c807b09a20c7c5fa44f5978a152a1d3c2e305e5088e4418b610ead066e11188568227066c1c48b8b0c5a13d41d385a10226066c1c483950966169418a833d0aa2130c26284550b7e10fc26845bf8e0e2ebc44e455183360e241d385a50c5a13d42d085508b4b0e545f445a183c60784382455183360cf41c483a7022613d425984c308aa13743828baf113514ae0518ba48a472e4429f44f797a6091a27ac19b0712044c259862d074e09f45c5888284fb1bf405780e307260cec61284ef09ea13dc2d785970b1214142a885a5020e081c37e81e706762dc41c4839504fa0c542698b63110909f637e839507460b1416e82d710f621f4026826304f90e9e0cd81b786920e241ca83a68337044c259862d033616844d381b70e0607840578523166e1412291c0e307262ca4083886704360d8c45041b7934e066c0db8329066a16fc38041b783361684291836309be193c23381a1036e06e401a813f07be1302291c19b0b4212cc23384df0a5617041cc847d09a2209c1a086490c8e148a2e0c89d0b7f0e2c5c5452b822616844d384df01c6066c3168467072612cc607839908fa14ac2688207104e0d2c43281d5164a02cc28285af09de30242df85c10a4521961c988650df201340f080af0dd2033a607c0e307261c1c43581e1015e028c5e68b24934f066c1a789a70c961934411c4671045) (ReplayFast.packedGroup 6 0x225417a4897874e225620285810719224e18482b291230b2437f44a588220a2c143831f094a150a446c21f01ce192a445c389169d22265c880f8910f2fbc37d48858162077c5364883846a045a440c225038521fe244823509b121f6119887b8972134a43cc4d309a2081c216810b056a121640f850a834712140d1845290ef0a4c21982ba8a9b1534178487584c60aca439c02d04b121c61a383a290df02bc071810485632d24158455b8ab615ba436c33d17f921ae05e801490d3094c527486787120ea2432c2910565218e21384c090af12b426a481b84a60e9a3e6c48909a51f2e13186fe8f930e1c19e83a28edf10e43abc4ad09a11c0622f84d08dff0a4415846fd895a168a37dc37f073d1be601b825a8b5f0e2c17c40d781ae13422d5c3d704ad16a613282828337066c3b7451d83b614722aac2a305622f142aa45a7882e2d422d1c55110c9166e1c98b868b2f0b8c5a0422988f208a22cac3351775164e1688be28b1b0e5c5fa458982622dea2bec13316f515ee0f18b54833f04cc5b4416f826205ba084c39302110516096819e827704ac0a24129825204ea159c38f05650bd617182f485e30b8c178410d87260432082c3930209042e1c9810a899b0e4426642b9871e0ae215bc38f056d0ac61c782b0856b0e3c15a413d825204f209cc1290271140e2c485028af316a42cd45138b52144a2adc5970ab5147e2cb851e861b168c18645758b5615d22abc5ab0aad15de2d785768a6716bc29945218b5e148229dc53b0b2513ae2be84ea8a63165429843af8b4e16341d743618af60d822bbc57706c115d62bc8360861b15d418646db87d6051e09581468c9702cc083c393020d0e7e19a838d871a0e7a322c3931649138e1a784e28c870e645c7462d82662dd22e0c13116d916ce0998b4a8b430e6459942578496095a12ec24b04b9114e1748452813f0bac04f413f825e04fa0a8c13102a105b6099816c87530e541d443a5872a0e921d1c39507450536098814c829704c40a5414982620522180c2e506010bee17282fa85ff0b9417f4297849e0a5a12cc24b04b1096e125825a857b0e5c15e43ab872a0eaa136c24d04d905ce09981728b0f04cc0b74171826605c215fc397057d0aee1cb82ba85830e5c16042c3872e0b0a26cc39909b113461cc84d089ab0e6426a41ab826a06aa08dc39b023504561cd8114822f0e6c08b411987360462269c39909a5135e1cc84d68ad708bc60d456589062f7a24fc49f093a16c423d8b80896b12dc25a843508c6153e5ca849c823b0e6c08e454784ca0b4c145451d81620cd41c680cf17de14722a1c34b0a0b104424d445f88da117c5e044fd895a14e227cc42918151326215846f099113de1cd8bb889eb076c0588ba4896302ec06d407380e601dc00a435b824220620e1c393015e041a089c38301462f4206bc4b1095e0f1202ac19b022618b406b805506220c541a78341068e0d2c1ad81c3095a1344233843c88e7168c2a742f385c6028c5e88b3d05e510f621e849c86b7222c43a88990e0601340f085048387070c0f084df0e0d070e0e184df0c85015606b805508fa2df2111c247166a033a06fc42b10d9015602a86e901ad015606b819b022618b402a822301be0d6c0cd80d70c5a2f94111888b0e06013428288991596028406484f10b5613f41c28bd086b7066c06b80550c5a044c11180df17ca21d206fc0df0385088e0ea81e117ee1be206fc37f09be223c3838643009a2b2c050847280ab035c0cd81130c5a0d6c02a81d517ca2fdc43340558c5a044c0cd80d706b601545f288a080ab18b4089819b01ae0d6c27a81ff041e01543168bf717ca1f3c42e886708f202cc5a64055833618b408980d706b613d45b0820f0956047c326864b0446224c45080b70c5a217421784f70902037c251849f1732015420381b1180913de42e88a107220e6c11c8867023611e40a1806f0b66133227ac5b510e90d6e1ad81d509be13d21adc1c303fe03941c6835b09be1f4c5fb886110d62c945c68a6289eb2fdc43544f3976e091a1adc35b041e082c430435b86b607fc1bf838d0662137c328864f048e150c2c48587073e0b2c11188968387137c43c40d78336044c31680d706220c540e184ad09a6081c27a8345069a0cfc2d084f30b420dfc270870510ee226c0ff80a317a2148c12344f58c5a044c0cd80d7038612b418a831109a210e42698207064e15ac27a85a10aca0cf427c80e503fe0f9427b85c1009a14142a3889a8b83222444387cb0706028c1c78b868a8f14143e6885b112201c459744f78dee1bfc36d838f09ed13e621c86fb10de21cc438804d0146098c06482c704a613e413d85470aa515962d085651656227c07287570e0214e43e744f5895a0c5418884d1087210b419383490686222c44f889911260ff41c78263058e0a4412982b109ea09e20e1c1c3068a17022b2c87709c221d20e1c1c310361f2437e833d0b42190c26e8705111a159444d46438e0e223c44e8565809a14161c180a308e703245e78bd083870d242e040d78336044c31680d70b42070c3058643095a11cc279c8751656227c07286450a721d5a239c643095a16841c684e10e0a21dc19a80e503fe11cc43287d1041a218a239c1ff095a14e44348565016215042d184f31812207444d41c38c5a066c06b85a10226))) (q (q (ReplayFast.packedGroup 6 0x94c3974c4787c6311a1f0c3e11899328616c82be993f12b42624c418442310264ec2cd1279326e21c84ad09a213e4262429584ca0a525a9c39909722d4c0fb4c87825e06d20f8c16903e10b3e1a282cf1755121624282b2941b09341738324834b069416487a4834b0b1c16687ac813f069404f40b587660edc209409f816a027a2ffc135026207422fec05b190e28322bac2e30ae917b62fe85ff002917ae2f685eb002915362a6827888a306f40da8451035530b616b83a506260c5c15e83750229206e1c0881a912b08b4616437b86f62252154cba50551322e1cc8c8a83df0f840f74c9980c22a82031c06302d9325e1a38826910703044414b3b845e2cea2c9c3990b25225e194837b112d32561c48870992712cc40e4c91834e15920e7c489039d15561488554991f03b408a40dd823e02dc06e84f700b132361488c0e99170b9c126834f08fa0c92329c20b0412194a644c4670981321e1dc83b518fe104a642c33d070e0be2641c32b066e1af2640c377098931fe16f8c74941b092c126834d051127d64fa8a0c966f2cdc2b44c7d826e28140c189f898cb12246324c7b89660de263cc2c5170231de16482cd0d4d08161be82c9052208145a64c758496093402d834d050931ce16c8c6c98df31bc2708c7189be1b32637c6a309b61a925a2c2c7168931b6127824d16952e06125824d17012f561bd8bd5169931ae33e8c69869e2fda633c34f05ce09342408c6581760c925c3cb87020d318e1258c0c83a703040e9470184a61a6a2d4c1e50e010a5603a829505790bde16885a883df0bdc12e41ed83de0d7c0f64c618692190a62fc06316f5317601983dd04bd316e49a893109b624ca62cc90b120e136c4844c4f87e20f6409f8001029925de49c896d885e24b24b4c16d0b0e000c627496580e210bc4b6495f92ee25944af818312d1315e03080d098ab04d409981f898a7068411f4c51876e05c2263c3df098d2fa60188be8989f0ecc09f4c4d8066097a625c74109be1cf2624c3d9188f00c409f4c4587e2052a621c4df109d310607381c2987f01ac152c337054930f61ec802b805604fa4bbc977030a06044c9497b8a3213ac027497792ee061c4bd4c3b88c20f1261cc79f0f42136c3d14c3783b628da61ac7f904a61fd2619c8bd1182136c45f4c3187e6052a617c045029130b610d822b114d30ae021814c9853010c0a44c278086167e1f8814c8277167c09d4c258ece137c3b543ed87e605321f4c3e9080104ee01f819107da04ea611c57f169b0ca45a64c21907a0b2441c4c1d87e6170209cc01f0271306e20e862c981f098c16582b2981b0d041c5846505f1302621b826905750a0614083d7005a09725dec30306120e345de810697bf00b41eb828104b52a86018806c937b07740a18ace936726f45598aa102b226ca4decbdf02a6057c4de4bdf938e05545674aad8716097a554c3dd07c21302152c2cd0549120e2418bc709f22dc24fac9f5157205dc50e49f582f605d44fa4a0d95de28240c08aa889072f1c24184ad17821352502ca0d155a28140bc89f0955b05fc5ef4a0d94422af40bb8af293f327e40bd8181155927e6506817513f130160bf8b189803000400580aa97eb003c003806c97d30f7c09f4895865222525f2c49714212e1e1948b8697c727840ba89dc97bf0614552410593be04125eccb9101ed2f5659c80fc97a708740a18a66979b107c2c34101800a001c60540ff870a01ac07f40f781ee0d4c0804a71871610ac23684be89af0ad41a8838c86ab05a4538430d89aa135c2438be0851b0d5418641c980e2042a096c4c5051a130a095c12b025a0722102c2050b01222644485068e030cec06642b185820afc19083750239045e217826305220ac42664073822e01ca146c4ad09f21c02039c0730233045c08d8119017e0a32443c88714d90a96129826306f60a92135c0ed023101e613580790579045e07480bd022d2e0e194837f0a0e2d645c884050afe2e0a5ddc40100a21646275859097730a4415a4b5581622d52435c0bf10d528de051832f01c62ee22acc42f146d0a96152855b0ab211cc24882788a570e0c058852a9727038c0e1452f972614ba5dcc0b3179a192a5d2c33317492ea60578bcd03852e96196833b0e6d14561c082f485531ce419a894e840b155c1544129825214541024b9f816203325ccc00302e12d5605787ea88d30b541d44283893a0c7c234828b16aa0a0a5cbc0af110214242498bed14d92e3e203849c970f2ef45a64b8381f20e9c14e838c97030d2c2088282896b11f426984b509ad2df61a38bf690c711544314b7b883e05c22bac3810ae92dde1b383a296c72d8c2604b75978e135424184f917822dc623784c096db01840b84b69982213ba5b1c44709392d8627c8b5d978213425aac02d04bd2d461278378969f01c40824b4d86f60e325a5c43905752d161298b109683039c1108108967703b45c14b3796b22206073888096671344269842d040e2ccc15b449981c6126259ac0e3020d09b613683248ab70e04152855b05e12cce2b3850f02112cbe5ac8108965b0f8412b4b258856096a26cc4b909b12c8e05080da95c7099415d4acb86f60ca41668253112d13e621584f894c70a442bb445388f6114a527c3e104b9277e5de838c934f12b4450c47d09a1161640f8584912b) (ReplayFast.packedGroup 6 0xb445714b2f88aa2f0a547cb2f048d2a1602a877894f70e0c6734a73848e2edc5a6412d871612b40964a4d85921bea2c7cbef090915e61be838c88070c542d243cb84de095c5a24255807609d402885910805008e6648023084e3332011c02314e605f45af8a8480630a6c52c4023884e332466689e114e605f46248c47151200c45268a7d151e12542bc802304a900c60be8c47151e00c409f83b118922a240d68a7d14f60f2c2bcc275011e26921e5c44f092a05f45b989a50796100c0ad8c2b14c90f2e22784950796163c2bc845696e712541e5816508ae2dcc2014a73884e33b45398bd713c133b66648b5f14a133ae01e83eb02ba051a5ebc093053629d24f0cbd713ca27840be89e8999b294452e817d14a9325e64b8cc98306333264bca7902ea2a2a632cc6514a206045374c6582f605dc52a4c4394ee05ec5444bd797ae29e40bd8a8a97af061c0bf8a6e83e307f40f84bb19886214a441c88306ee14e243fc88306ee21fa51bc21303ae28da452c383014608340ff859a85fb08340ec82fd111921ee25781a290c3080c123485f81460e9a42ec467192d216e035820490b311f443d42f587060bd242ac471190903e61c180a301f11f8e22a8be68fb302dc08f8c8e81bb0d3c06e4459824a11623ebc22d02111f5618f828483ef03b425c823303ed1f1e1198bc88edb0b345a6428d8a16207c284839304c601c414682b8815311c41c58cc9190a130405483dd17f6096a1ddc213041a23720d5c3bb03551906320876d0fc6082c3ea476d841208443eb46f787323192320c20d1149087e45787d9043e229a16ec85d05ba06dc37b463f87120e8a16ec85d0eda18fc42f83470c82066c60181230f8e18fc42f834701c6075c1098645146e142442d8bed0f920e1c23582dd17ae21640508339090919065fb8854845f08bc5d8463f8c8218fc0cd84dd0992218260bc389182d2f361b18421179a13425b8c7cb06620df408b40eb81d604525b0c15f02b22a7a22ec42b16e1114e2198ae2834f11740d38452906b20cc41a84e110611326256838917861314264846116c12b560a18ad492970d1c1c4894a99ab039410081f0985b13e421f8756940b0d3c41141178b0a0e32086c39304c601c40868116809301240a640cd8162077c06649f998161d5a0cbc071032d252e233849e8a9307fc66a4255879e095212ec3d704b911661a483aa84ab0bbc12a854908b104f64a6892f09c2252a09dc13b027927b650289f9030e05f44f64b9f82a604f25cbc37702392d5e10d859a890b075c5cf42678166042a02bc34d04ce005402b828481d303a408a435785ae0d5a05cc071042e04245de848480ef02e408f807702290416071833306fe041259bc23301da21ec2d0832318be047214bc23301da12e41cc82969603048c445447f865e0e0c5cb8b3705e911ee58281c1160106660a18198881f11fc23d83c5172a103a5a4c439134d298e004814c84db0fd413641cb88f2072a210c4210b0d205e59c839e86bf0e3c1be8a6286bb11dc0ee881686af01ec616812306ce0dac15e832186420452086c35f06ae2d5c086430b82160424184830b06ba0d7c15c8b49099933a625c84d0838b10b417840dd838a03a406e4423884605c25d4c0a31751339e051859a99bb02ec24085fe89af042c084830719b90ade28584d7103e0c0c15b4c2d824630b240dc32b1035045e1638116894b0d2c2524c07865e301a205c40b093533961a084651765338e10982171155338625c88a0856b01c415a43af875e115a66fc07119bd0ace2c282b28453076c114451d809a1472207c40d09390b4e057810a852b0b4c14a4409881e102266fc2170215321e11088d8881310241e24b5185ce2d422d4c135190d0d4e05785a8832f04240cb85250a150ad626884d3085a081c26b810906a60d741c68585056933761a9838c8a5f14bc08544d78a162d6440f857f09ad2d2e16c8b4a99b709a42c64cd98402241a66bc22701c6192a2b2c56517813356100819a85eb028c17a4cd3840232ea14cc2990ae933462168caa999f20f426d8840999b05e45374ccb83b2079438841ef806e07ba452c2131149156618982bc814b01f421d80710ab1027e052809e999311c43174cc79552097a60cc471183133161018cba84f7098c163827a998713446488bc0902f02cc113881699830f741ed82f88a5b02cc1138c1f028614b2017c02f015532fe11688b6997b0b240388bb88083010400a40fd833a05040e840ef8a4603f204fc0ef013d0ebe1d7859899770e1403580fc914b085c45242f184a60bc43e54cb9874210e416a836706d20aec65bc31f09a11f2e16387ca996b07945d44b2f965e14f2432c2c910c915be21c84d885e315bc1784cb384a60bc6196838105e10a5e14b83789963078c0ec882c89b3122411884d884af0f7412b4c3b895a08dc269446f88de30ea5a9c2d50f910a5e25c8b5303ee108c14b4caf96220a8450e462f867a18ba133c24d04cd1bfe21686fe995b2e9c17843a188720b5423483a1074532ae24484d099530a442ba4ca78436085c46a4c5383f2314c0fb4ca5842e084c454456f903e15ba651c4391941122e1dc83c1091628321a8caa904ad0aae0a4814b008e0fd2153c2a706a20aaa112cca3044a087c47e4ca3923608ac46d4c4d862a0c5c0e8472f8e76)) (q (ReplayFast.packedGroup 6 0xb2c33c86070ca607541be81ff09e60e3202ec635014e1a8c00383b9076a00342a6869f036e173c0f3860b0d2a104c02e83fd0b0515360538c6f014e043c35185b50c2a153434a8263066612b42bc857f16b22f14446889119a219b22a6c5b50c6a1a8c2fe82df0b9e15340f382c9150116d631a86a3077200342da86950bfa0b7c2e781e709fa19b40a88659059216fa2dac3b5077209bc20986350d460ff400684fd0cda05444de86588aef13f4637457587121de22a6c39d024d0dde12587c90e02289a1afc2350a7203045cb42ff8496028405182ff0d810c1e30e86a88187187434a40a781860a3c053824b0d3e173c2fa8c790c3a30341838694868f15fc2bc43078d36028c3808896856b0b6c63e89ec8197277c59a40c3851e043c05380cb0d3e092c606869b05c617d407280ff178a0d7c06187ca81ff1a7c1658c230d3503ce1bb84be819731fc34a40c3894e12ac21688a10d49029e06580f3068e029c0618bf70b91030e2da80f2814f043c06580a7060e03cc2da81bf068e0e54073838f0496030c606847d0bb2178c44684ab1952141a079c0a7060e0ad4065810f0bba03cc2de86c881e717b4255829101ce0e3c1c085750a0e191433a848109c631fc5fc83fb0d5611542a640a7856a032c08785c5023e03cc2dd86c9095602dc1c7860303fe03941488385014e2efc35d80a105c615dc27d80ff05b517161c385dc8b7704845d64307856a032c31185b50b750ad618382b503d617141a782e7049a137c315847d0dee30ea2e2c307056a083407384df18f217142de85fa8b8b2e1c05680b3191631aa2dec24d05ce0d3c37b847d03d630ea15ac0cb060e16ec087824b18f2303426f85d90bc60ca423e84ad056a1712183c4df060e17ec3048c7901ca2d342c08b91067b331416d43078196092c07985b7181a31e427e81ff0bb217242e28b4d0b1615142ae85bc81e702dc64540cb81e60e1c1cd80cb015a0c1c05885d70bd619d43a2833d06961aec2b686aa8c63094c17945eb81e60e1c06580b10bae02b426f85eb02262e442c08c79169917ae1cd85fb08fa28341a084fd0ce5032e06585eb019603cc1c385ed01ca03cc1c38c790df61ddc2c0848f97223312065c0f3070e0cbc24781bf0e8a0d2c2eb811301460e0c5f784ff17220bcc0f08bed0b02032c31c863704e62d322ebc60309be175c304448f821e03cc1c3848f0c06137c304847d134e31e42168b4d0afe2f1423385430f9617e2247cbef03ae078431840f3891e07ac3378685072a0e2407984ad0bf6229430446858d0a17b445286028d0b2f2c5ac857f0d0a17ac63c86fa8d0b039c10687708af30b242bc466f821e123c125862b095a30341cc861f03d61794079811307122e4431185811499123e26f848f051e188a247c28f09be180c24785ec8c3b0b7c5c045fb8496303436045ed8496303435d45eb8496001c009800f001a30342f645d7800e004c007800d0bd608d45e44583809a271a235c1d717dd0e7e259877a867b0d042408a0c85ff0d0423582fe821f17ec34b87d10bae092c08786b3066a137c270837f0d721adc6068c790d620e7c05185810b062e445f68bd1090a1a141b1866e821f1a5c3e885d70c161a9c14786b703ca137435c82e1072a093c1c482e7095a0de43e885d70c7e0ea43e483150d622f1c19e810f0c391f4e1a385a48fa31f4435981250fa2305c35947d18d2e1f4435b84df0c921ae23e8c4e10d2d1dee1cd80ed16a11de625680f28eeb092c42a4773992e33323b8c0af18f22e1a3a2c4810e0b0e6c0608a0c8b3b0b1463a8c7685f70e2c17d457186d632021d7c91b0416235217cc38b16860be412583c4868700d409f430598c633b206ccb790609029e1a180a701b10d4e230887a85e30bd442f83cf075d0b6e16d859d0eee0d4c178860b111d1396051881a86a70bc43b8877b0e8a1c1416d83370eee0b843e4889d0706028c42f857109ca066c1a983e50fa51dc62ce82da8e8b0b6c17887450b3a1c1a3a2c1b70eed1c163bb825110aa0b6c1788253113a167626e819a85b72a1416d438782462eb216dc59d051e1dda141c34717f60b6c2088bb5070e0a0a368c2d5192916763bb87d10b3a02a444d459d85e2228c3bb82e108b21de4382819b091f0e0c051821b16ae09145b943a18ae615a4659433d815e301a178c28d03350b765678a4503162b9a146c4cb0b3a0cf402a87770c161dc419b838907421dcc1ce83e517b602a42d287450da21dd418a80af0eae2f1c216820705ba01c4085828d091e0bc219ec77707121de454287d1067a1692542c3e50eed0cf63bb8315067a0d245e3889b0e0a081c327cb73048a29ea2cec77710ba193a136c59d04d915361958253058e098c2a6465183ae14aa327c6510c9e252c3bbca850eed10961b48424845302c41144a8583362a1426f80550ef52d8e2338b6299db0e2c1a08465093d2a160cd8777150a119c21e8777134e2a162708a84983f0dfc07189df183d339e0eb8ca2999312b440e4ca381622fbe0898bcf979e29b25ebc40510352f4e2188424966f2cdc0fb477780aa1dda061c00d0026030c5064bb796c226ea5d4c247171a2ca25b9c0e3065e2ea208cc11917a52d1621c8ca30b1a0dcc65b4487829630c424387568233052c61781490772000408c40f3801e004c0798b5095c7) (q (ReplayFast.packedGroup 6 0x1abc2f186c1015e079460340ff82420b8431f8315071201742598757087e1312056c4b301fe038430585f904c60b1c170863f062a137430480ad16650486003812109c20f0a090c05d00fa001c1b184e10c0619d432f80e308ee07642968638819b077c5d74083862a1d5a02ec07d0206001c02e868101061a2c1ca84dd0aea1a42041c05d0d021384003407d80ba0334340812100ba0334041868b000e01f411585f10b961a040f28775095a14e4343866904632cbc295422b89ba1a42066c083024208ac03e80070d3e2cec30185dd03ca022435d80a3067619d40668bed0a82197c10888610c9908ae115807c824301f41cd8007091a02dc090823105fe0d241ad848a85ff08c4041800707861a7a118c07d0326048603e808300ba1a2c1a481210c860174348800709ba1a02041c08300f9054623b80b10ae502261c5839e8107001c246805d021e092c12684e10d0231bc07684b3073e08cc43e84d507160c54191842d05922c9c08e8083067e0224142407d800e01f431184e10c2901f602e8611000e043c3f1860b0c320cdc3ba860b0c320b1c2f2861f04a6156c035860c800f01f41c480070fa601f207fc395049e0b9c1c48c7a814b038c084407d82a203fc003805d0d16188c03e86c90d3e029411886750bda180c51b86490bb9029607f805d0d16001c03e88590d9101f607f869f00fa132c07f81510c46043c1de800f07720034052865e80fb03fc30181510c46132c003810f077a003c1dc800d024e0bfc33a8c670cbe01f421d896485ff03fc0a8862301c612642838b91198a1932115c389073d054607f800702a20e1c34f4151800e0bfc5d682ff021e017407f822b09960ef41dc800d0d16206433a865f08760544217863903aa050c56942ff800e03fc091811f0bba180c17f867503ae02c42f68c070c3a1aaa17fc12301fe0174345822f000d08ae07f800700ba08ac17f83870d150bfe3e38006845703fc00383870d9103fe003810f045603fc1858347045e0df416487c70c3a1abc19883b9001a19f40a88359023e0e342f182ff0c110d663e3837d0592187435783310cce0ef40078b71071a15fc5e28c8d031e06440b88a6085ff0bfc2c7434786161f1c352430b80ba043c348830b0c3a1a0a185c2c916e210b44d340ff800e043c07f84df085e196207fc4df021e0e741258c0d0c3a1a543e58bc501fd0c1e02d8b468457001c02e810f0c3a31dc183830b04561844670862b085e183a115c10f00ba001c30e8c77060e0e3c1a38ce107320ed434a86a50cda098c19880b3045611e42bc857f16b215cc1ac864a876b001c30e8c7709be1abc33e837d06620e342bf8b59165218221cccce107320cd405783b509be15e42bf8b5919be199a1cccce107320ed635282970cb10e6667084df18d2178a1a3c61d0d060cc42bc857f178a3234038865486171874185834716e2187467086af052e196a1a3c61d068d0c1e30e8c77021e10b4183834796e21862183c61d18ee043c1258c0d068e2f142bf8579169a0cc41834347885a18743e58cbd0cb50cfe34a869b0f9616145a6430b8d060bee19887cb178a0d1a14bc071085e08b415b830a851b137c32c426b80e21f5a009c0a30909001e003805d0d1a043c13586c5072a0d2463f86ad058e004c31380b706b6064c2454013824a043c02e868d0cc6004c007800d020601f41708a3284d7181c02e868d000e09ac31380e3021e017434680070cc609ac313837d0b3a0a4405c86a284d7064c14b401380de01c43ec8626800f043c148805d0d1a0ee400685e1000e1b1416486070df615fc5ac8bc50026198c0b98627103219e40a8828d00de09ac119829798e21a8a146cc0f0d5a0b7c53481430c7505ce05780e3169d004e2f0810f00ba1a3400386c50592181c37d857f178a0b9c35181270cc6004c33c80b103ae221c35e84df0d9a0e2c14b40138ad601bc5dc842d085e136436640078c0e001c1638012800f02a417080070027182c35640078bc2092c00380130d7a02ac0518868815b01c42f440a78ee60b6a02ec0a702e6017427083c1015a0a343058c7f0bb90a3617d833f051a182c35d433f83ca2fbc058860b0ce90bee1a68345067e13841e086751996177465186ba815b0ed427083c10c1613cc24483990bba02b419f86bb114a13f431140ad86760794072824b141a1c14056862317de083465a86bb01420bea279c60b0787137436443c18c16180a1dac2e7049a0d3437b84dd09c2182c36442f9823e02dc60a40a782e6017405383b50d8a181c17c86bd18fe178431d88a503c2189c5f780b10aee19e21dac60b02e50be619f828d87820f0c1dc83b5051905ce02e80a702e60be427981eb0ada0e542a6456d8c0e137430444f38b060b8422c87c9190613cc2b684dd0bc515b626e856d0d81160e1ca81eb0a9b0f942ba44f3870a320c2f086310d790be60b9805d0bf20b8422c87c90ba61aa445283e50c310b7610581f0851b11c417c4173851a0174053810f02e61b1431386ad01ce0b2c148837d0172198a0b9c28d014e0ed41dc841300ba1384355863907fa078c0f583bd001e0ee400681730cbe053403e82dc851b029c1da83b9082601740f5810f077a003c00684f309c2137435586390d9213f41fe81730cbe053433a8143158e05a414644f38d8a18ec35685770662) (ReplayFast.packedGroup 6 0x3943f7445188ce10f44d3443b86ce0dcc261443783ba14b2217c07b000d108e1cd8cdd18ce037220bc1eb05b6019410fc169043d0ffe26e88d087d7075c43040ff81fe23921eec11f10310f6e26f880e87ab0f641f184a085870b0c00343d187aa137c1e843d59266136c49a43d3815e085c59a43d1926a13844a9429385260afa1e6cb8d10c10f0e1e183cd1576061c4fb43cd8306061450f43c3945e2b0c0c08b1a8783055c4dc43bd886e336a1ddc0a31595053e618814f0b190ee614f835a86e30dc45d843b5876a138426f88d6876b235426e88d2864301ec16c82bf0b1a0dd41904379999e20fa1b8c4e109ba21421b7c56513f10db6000800900d90d9601e83eb177507e625981f884ab007412a4245849e091218ec24d049e0aec003431b8f021d4403887ac86330394669430189661082177c2bb05d7317c03382bc83931d4c3c181c90f5d0ba65cc813e82770e041cf4025804a0f4c09d4245849a091400342e7800a004405585a88553038c0578bcf01f10a2e48a879705ea1c6a144c2cd01950a06166817884bb119c5c7424585b20af210fc02314f1087603d8ca080cb05b40318065022907be48e816911ad07a61c58300838332ec0decb390af1062e54c8a9304e22a5a041c08317f905e605783350195046e43f8c1d0235050622d80d281df03bc123413d87761fac10487f281e305c4033858701e20de209cc641043e04e410e82270fd904e664387e4826f04dc09c8aa702fe27ca09cc18502f2281a09bca25158205dc57b41298eb6078c3c6410980be1bac084410f95d61244573410983c2075438940d3869611f428240c7990a1be43174081967a206a02fc05f0dda1bac379405f80be20ac0ef883e80bf075c375882e80a71104221828a809f013c10c821b0fb5013e4638217100901060bb817b12e900fe1548ba506520cbc39e4029937600a456d402f8316063c56f402982c62a7a00fc34f1765005e0148957002e25cc18e830f003e06cc4b78c471306258407a898101b6031c01786ce803f00a44c7803f002e25cc01a898f12ae0c6418d830f16be04fc4c2898107b226242508289092a059400f403f930200a44b7831d061e036c0148957018e005c4b982e516be261417786ef005f05640b2897d189e2622014c01712e60dbc1b280290366131c015402992de260400b897305ca0c6c187802b187a2d7c1d883e3131226144c784a105de1254425815b185625f2013c3c902ae0fac2004021827a0b244aa40179302260c122801712fa00844c6810912ae0fcc09882e905ce0c6418d830f004e105c1e283d507b60f744c4898f09422614144849504ea2492013c36f06ca1312010c021085a005c4be836f06360c3c268802718560fc44c484a302c2125c429402793060914216836f063613444ab815f108100864c1801712fa0914010802707e230ac4ab815f105210bc41c402786360c3c4c484a3092e25b445f4021885a0db418c80270585007e13a8844802f054c17280170a3213ac01083d3079a0f441e489851316263c4c48c5d050225844ab801f007a0144027826f018e07bc4b74027810e25c2010c153002e14642758021130a00940148961005e07044bf8135007e009c4ab803d00a500fe0148961007e02344b8403f802e00844c2802512d600fc01489610a3213ac4ab8153076a0104027402f805e260a029c08100a209cc4c3402f8052258400b8021130a009428b85310a222dac0a9824503d20314017896f0b52031c4ab802712d600fc09d86db131a11044c4402992e2014c09b805f05d606f401482e50771017e09b815300a6260c0c0805f12fe06c44b780f5048a04a202fc14106e20dbc17282eb06360c740ce81d103f2017c4b780290156034c4b8405f85d602842284053802e00844c280250a3213ac0a98957007a01444b8895704e602644c340218042258400f815300a600b401b895712de00f41da40538a3614ec28c84eb05ca014c4c483eb080209bc12c405385ca0a0412e895704de00f402840218a3614ec28c84eb02a60b94019802113120a0412e895704de006c01e8053021e0106062802f12dd0086172803307d610041ff826f092a293c4c74017802e054c17283d3079a26144c58c5d12c204e40c08982802f2e7c00b801b0042255c4b783bd12e1009e01382e705d6017c02043bd85ca0bac1dcc0d3015500be17282eb005d0ed60aa801b018e25ec5cf43a183c607643e0439f8656304a1ccc31f099e0aea1bbc36705750d6e50a8a190536284a11ec237195608f2146c00705b20bfc333835b051a197a1adc35b0da2001a1adc0071972199c33184dd0cb1087e320821e86b312dc5e94347865e217a19fc48917990bd619782f4866f0a4c229430b871211a2033c06708450bfe6368006852f31cc003422b8b820edc31641a58972330a090c39d0349032e1bf80ca821f031c029410980860fb2082cab302ba2a7207fc6710ce6137c27088f911ee116c4d3847d085a10e42a188ef05922dc447640ad80e2085c084405d865a0b8c1c782630741001e02e80070be901f61648296800f02b402e807d000e043c34f833305220b242bc857f178a03fc038865881ff224c08240ad80ba043c30582db17ea0b842fa869500d60b1c1bb405d821e001c03e805d024202b41c4860b05c22f6c3e480ff09ba))))) (q (q (q (ReplayFast.packedGroup 6 0xbb446f820b11590bb610882091169092610a820f11b5072e0c289e4825723f4428814311a9027607280ee8103020407b401387220cbc17186510162004c0eb8479042a13ac27784f117da15cc12483cf182216b420281cb025602740e34243862e0c8c24d41d18e0e0744120c06b01dd08c6208834b05ed07b6058801303ae13ac44384f1053a2f620e9c219041e22c20e8c1d703aa1bd20e0c07b0fb1069e3ec842f01b9065602481d0813b0fbc04e41458c9e090408dc0e3070603ec27f8bed065e166c1218562821312cc0d34049864a0fd4024409d889e0cbc1c8838305c60bc422b84a90b3213342948415028a02741b040fd973a206a009c32f002500fe01f81c1021212b401f80bb091207d4228838302361d5c269842d040e074c07281ff05da1dbc16d833d065208c40b482f309f61484299819501fa07b219ec8d31292065e0b4819685e7039419e42ed88a20424244803f0eae0d4c05d85ff0c4e11745e041d392321fcc45980e30ede244405cc291059202e208dc0bb046a074c08f811a8213042401f81c1824a3182084c45102120b6c10182f305da0f4c07183eb0652070437e88f287d7114408482db04060bcc17682b707a71fcc072832903821bf440442ed8212114417682da86f720445948b590a7a234c2ae884e85e70b6c101845102120bcc194837b0cee19e43f580e3037a11745e0806b038233a45ea88f3063e302c162887686f70b6c1798109056e00fc04f84b908a2189431381bd08ba2f04674831506460c7c27c8c0b0982131422a836706b205ac31386251696016440482c916460dea179c45102120bb647d8811056f038c594828b891e141a0dec461192104f627984b710ad042601f8451027a2cdc19482db040600fc05b8451023e019401181bd01ca0a5c37e82310212070435a42318382232a0dec6fd10b6244209ec6c30d8a234c59b8919021302dc08f8c2d082d00fe228813d0bbe17840848489007e12b41c4835317fe2d7209ec32f021200fc2288383037a08c41c4882517f6081c09e8a7b0fe618c4401413d807e114417681ff17861fcc22a813d17420a2a118c363021104f645283d31165042601f8451021217842ef84c8821300fc0de823108a22d5409e810914f611aa118c1bd007e114411887eb11560f4c28384051786115417a423183ae1f8c29541bd87ca00fa084c45103fe23740eb8230807f1144084803f0e7a1b9407181bd09120d8c3b787570e1a1cd421680ad00e20fac15b41bd88a200fc08486e50e262ca42838b9101c60cf201fc10908a20bb401f81bd05e511ae3f5846b0fe50bce228829705e61fac671864e85e7114451b81d70a56189422a8c2d098104262288b3709fa0bcc39e871b0e2607fc10483eb021229ca1f5c2c90dfa1cd2179c4510212114459b850505da00fc1c18511040e0fac46e80e503fe0bcc539829d01dd0fae05182ed007e12145f6854107d60b6a0dec48906c6145c5e382070c9e1fcc3b78113037a202228bc919114a2042288c4510a0a12b442b8439000e144433b8b748a2311440588bef110e0b2448845059232339c47d44f389722dd2275c38314da2e8c1a341d3891208d40e944d9846616820fdc23301da07ea248ccad09fd118e2488710880f1274203840d08c62f840d144b78872001a248c1d50de111d609a8005002204bc0ddc0ab03750ffe6708439000e12e423e8467171611741b58c5503490f360ea824684430a440388b33061221e2086c3cd0e7204344678221101a0f4c2838b9101c613521e6c221021a0f34370870901c6137439d84e10e6e32e425683890c161cc42d2872b00e20c5427543cd844204340f283ff09c223341e6880a87ff04340f2822107fe32e423a849106c613641c4860b0b4a0b6c18a88610eae14f421684b6892311d465c81e5092212b43058403195610b425b853d10c20b6a26cc211042e1f9a25bcb59178a0f4c40387cb1001124610582170fdd11d665c87dd11920e2430585a5118a0c545e38757040e10b45c9850b103e1f2a1ffc1e507fe137440783cd87a6085c1e682da8443088459b847507ca0f444a7447584422cdc08683e5096d0e5659d88f48443043411083e5007e253c1e8891503fe039437e89450382226a110c10d04420f94270873684430434110839507ca13f423a84e1122511d607f810d09c211d429f8b910632226223ac1ff0422079412342b185b201ec1584395821a0f9427088cc84430f942708490821b1c8c49988bb09b21fe40718221021a0d8c472847703be14b441d410d84421c8c3fc80af067622ec34d8699126a11d411684db12620e5425983890c161694490830f17ce13140868429125203c4629837508c2037c16a8c0884431c8c3fc80e3067622ec4828c4116b215fc110893509e624c42bc86fd125113ce25687f91972182c20189291242122403884eb84c60b1c59942218e461fe462085070a6a08842558cd50335136634d869909b20f9449884eb097208cc5ba44eb8e4624cc482833b0dfa24a42bc858117220c640cd44d987ca316a26accc51135133e65d8b851651088e05881d7042a088a201c389080630ea263cc5b093212de26e83d112a112664a784df12a5125e29180f6892b080c16d449189ba254207fc0ff11e9122e5b7855288d3243417d890e88b73024237445381c6) (ReplayFast.packedGroup 6 0x1c1e241ef8872136410e81ed86e6168a0ebc9a7086210d45a480071729054619d815083a7074c1d741d18e3a083437341a7903e00fa07fc4dd002502e65fd8804802702e40108013071203fc5ed810c81ff02a405cc02103a20dfc0d380ff0042004c0eb88cf122a039405c880d023e02dc27b81ed0dfa2514164889b02da05a410f844914e907b6009802107a102e626f80b912a61bf44a241d78c8e03fa01fc291007d069e07f8647034e132c01080130931069e07f86470042069c07f8013101a254c07181f511ee2ca42838b9109a9069e0d384df0042074607f80130c8e253a0d3c0ff0042004c59b864712a5046628380559722015207fc0ff0042312c0098021021a03fc64982db02320dfc26f891d076a0d3410580e50406090208cc0130042043407f82db1926255448c820f095604641da41a389121d5c2568a7108be068c5e041379926043207fc0130042332408640f7985a112417f40c9849a093c161405586320b6a01bcb0715ca063c5214021851e0084064834117ee03fc01b837f181a092c29380a101ee01541018b8909be085207fc03716fe0c1426f8628806f191c07f8127192603dc01b8225047629fa07fcc0d0496188467640c9802600842338055019212045fb8c690a860bc423a832708a60e1466284fb17222d642c080ff026e0e3426f8c9c826f202c39b8bcb122503fe2338b49000e101a064c055019203dc1ed80e3198a13ec5ac8b2901fd03de23e83ff18750326101880b11ea212410982f280ef084c5d44069800e0b6418e403f858e21d201bc03f08c500861c38021002601dc01b84df0c8e303412585db19d900de0098021034e00dc26f8b2a806f137c03b8527181a00dc05084650716132c6728249007e08e45a182db16be161c123853f0a822e445f680f7019201a402581370892129459241a78042137c0d34089811207c20d3c013004201dc2f681f080ef137c03b8913041e12ac0f788cc81a701ac24b886080ef01dc26f839480ef12cc0768c55034e01dc26f873680ef125425980ed18aa042423384df0d761304215842901be2fac2d888490a860c9c111804d127500861c3801301a617ec0f6807705ca0d042328527181a00dc0f880210a4e02841a0837f17ee075c07281ff17a213fc5f682150412074419a8484842b11941c583410cf6127a0ebc46507160d04347849e80ef17ec35f8077122e075c06e873a83af075c47c848106fe119c2a182db127a0c64166881683af07fc072837f0412075c12082da80ef03b410a811f08461f640e08077109a052447c88d1128e050c164808b14d108561bf873b0d7e17ec59d846711f21174260884d0852044c5f58543127907b62fd89510d8e07b448d8647070a149c0508bd1172214fc0ff83410e7e2fdc47e820903ae091a0f8c4b301da31540f6c39b071603b41728527181a00dc232834102122cc4592841919822fac20583c482270b3428e40d380262dfc5a48bc9046a1f1c07f89a7085a081c256864908ce034c16d8203022611a40728319172207b429f87090aba1bba0f6c06b04060e140eb80ee822724ec46688a10aa210b44a187cb0ace21242a2855c814b0af4003403f83ae07844164021823e007c1cd823905da0aac0398a670cf619940a1863c8027004c0db8b6303da00fc05280210e1a044c38d84ab03df0b6c08cc11919a903f61c180fc8227004c1c48bfb16c6008439681ed0dca038c1c182db198a13fc0898be68043004c1c48bfb03da2d8c0a280a3092a008416d403f83da2d8c01f8815028a1d02089cba7022507b61f2801280430cf440140138042137c009418986d62fca07dc2d1066e116a009c01316c6080c44f40138042137c00940a58432086c3f0401396c600840f688110436038c01f83b500262464255818880272d8c01f83b5002600840f68811043629ec39e80bb01c60d4c1c181a108ba02942838b91080a03ec05083070372044c49f40a581c61b0c36280a5015a01bc4a482d9077a0f14219829283db00845b1803f00262cec48c820f095603941da8189913e07c408cc5370a060c62009c02109be2d8c47d81191232004c4088b290a0e2e4418c889e802700845b18119123223ec009873d007e085408f80b7113e0ed411c806506a904665b188fb0042004c39e837b16c6047c3ec889f00d601fc4f2401399ce004a010cb63007e0464010411388aa0e7a010c03f16c607b448e80e50042255419481130176228c0f7831900d614045ea851f059a06244a0829b060e02842cb4113807e2d8c0f6891d0e82044c5c8853f1146235c1058861069b078442941ed804200fc5b18955007e2d8c59d881501c60d4c36586cd0706046c3a088d70172253416c88a300d62f541668941069a016c2a383370811046e051811a804300fc5b180210233080c4514021807e2d8c47f8021023220545948b590a7a0d8208ccb63007e23fc48e8ce70e821b2c08f885311ae08e408c4021807e2d8c47f895506520e0c0f6874107220e34010876d0382250440a834d00b6151c10988d7047e214c6228ad487232d8c01f858b0a8a0d8646b855d10a507b601f8b6312aa028c0f6433d80d60202192c0e3099d0bde25984670a1a09f45c5840d087a13041b58429088a315418e8bea85e72ca45c683cc85e3119c0d0845d01b10516051814485db)) (q (ReplayFast.packedGroup 6 0xcc23380b50526089411d42938526078a053c0a7188e130215bc8bd00261e02053c091014d0aae4e089d102fe265a145c28b13990a4e53289a502aa295210fc21f176e2b2210fc21f02aa2d84558421f9362054c4e24215843e0854581815315750a2e55c815515b109fe578817f143d092e1258b1304ee272a125c27104e6273a124c9f102ae287a0e8c09103a1085610a821e848f091c55d89b102ca2ac2123c24702be05844e742479606058c4e24223963a2bc40c78a46842b056c0ab8ab083c70dc41bc419d844606740f18adc815b00bc04380ac831b063458c82151441091614e8a208483286c0bf8aec833b088c0ce815d16360a8450f4225862a1f52014c2250051084652489db030a28ea0a5ca1b030a2ada0a4c149029600246284209841208440c28b1f0322292211dc4d119d21082105c20b15b90896112815702ba26c211cc9c113a6063c4cf42259576273c0aa8ada84472c4c4e5815d15ad02b60568a64843f2b6c54f81611591085614e8b1484232afc0c88a3a841727fc0c28a9e8413288c0c889da84072ae40c28a1c831b32bc14f829b143500be0178adf158a063c51e402f840600bc0c68a4a84072bd40c88a3e83ff30943af41f5987207ae0f584e109be1ef20f5c7b909ba1eea0f4c7690ebe13843b341e585f61eba0f1c2a113fd074e1da8c3283a3020416d411d90d604720e7c00902e1072e0ac805e838f31bc364869f09ba1b120d4c36706e613120d1cb6704fe1f220cec99713a20a844e54197972a2fac251831307f1053e4458872828b15f425980f0826f107c174412b883e2db2092c59107d1046e1ef802a821f1fd465f892681ff239c45e8143107903f61c48c9e81df1eac16387b081a7094c3d5409d8f8607743f2408180462a2a032ca8b03962952010cabf144605dc57a401383ea019404e80af01c6034c00984ad09120b6c269820705162cd2009c09d01c60194009808109ba0b6c010891b05162f2a069c02101020194062809d0206049c00981e50c8208dc53f402180ca0314010809d028a04da04ec1f501de0274032801303ca031404080210f9e188c31087df04061374409836303461fc4086820b01a503be04e80650026079406280810042138416d87df0fd2080c07f821119260434069c0a301a50276032801303ca020427084dd05b6027459d84fd0235027616d801309c2020407e80ff116203bc45480e5013a331427d84ff18222fb408740ff85b6004c270808101fe049404e820b11b50496032801303ca0204430853d0a7e15046088b9117da043c18c88da821f12b4032801306760794062802108ee02c44428485038e0434050819d071629c423881a903d22d0c125825b000a0dba07fc2db00261374270806503ca020408d40fd80ca03140408021192604340518b37076a0b6c101801309ba138403281e5010223f410880d281df020407f88d4815b2a340c68a6e80cb07d400984dd00c901de617814e80cb125403b8065091212b405680bb19560d4c2ff845d03e10196032808110a2004c0f1808101c6329c123853f172232ec16d406580ee019404088130102019405680bb00261f140f181cf0fe21f7c25686230c4232ac21a843108de1f3c19f81690882043a03bc0ef01fa0204071801300ee32c465288a9151e01bc0388b4511e103f6077808100ee23f2077c0650102204c009808100ca1fa43ef81d90f8a050c2438ac880cb004c26e806480f7001c03d824480cb07d4032409d84120844458406585b602b407e811f110602dc08f81930102004c65880650046080c243838500d603bc45488b104120272077c081002632c409280e5041603ba092c68911b620cc07b814314d503f616d8081015a004c07e81e310a103f604080fd0237074c08d891a81fb0204101811f0fb20f74617812b14c902e623784c0815b004c26e81f501021cfc04080b90dc612b40718703015a1c2c24483631956085c3b78719085a065c39940b98026137404080b903ea03f416d80810e22004c66580810e32082408dc8610a7e2e4418c40fd810207d459b873e817307d427e873e815b02043818711056e1b8a040c01309ba02a4010808107122f6c08681450172125416d838917f602a4010801301022f6c086838301c6040c2d2831501fa0d4c056811b03a2124c12040fd802602041c48bdb0206100c07e82fd0e3902b63058389095a0a5c65c8757086a10c410a85c30baa02b42e840fd88061c5205cc01309ba0e245ed82db092a02e45fd8be708aa03f408d8363052e171c264411b817202a4010801301020e245ed810d07060cb4071872f092232ea07ec325010102e6054802101020e245ed811b021901de00981d900ed020607f83890152008417083e51806182c31f8125062a043405c81eb03fe039404084ad052e1d5c61d843508620d4c10a85b901fa185a10ac46f01be12fa07ec0a301f902e605480211806049408682e10c7e0c541f28013010212b465c82970eae134c21a8431040e0b6c24a80b90dba028c0f280d28173182c1c48be708de131430d83cb0c2d020605480211806049408683e507121b9c05c80a3092a084c040413d846604f2109c06b05b502b60568071034f069c28540c788e2031a0fdc4b903f5083e1c18346841b0b4419b41f589c2004a010c48d004107c621a84310872) (q (ReplayFast.packedGroup 6 0x2c4099821101b904ce099813c81bb004c044800d01ba02c40b68935125e0be44938c3f033505b60c9893881630e7400580dd041202240098c591212241417c81ef1202240c16582a504a602c206ec08905ee0824006801312161924044400d811202dc006811f182900361ce80890412132c06e84db002608540b681c1001a0bec0fd4215873a022410484cb05ee037600980dd18b108460e0890a84130e740d14205869e077e0eb88268347152400541418b02101409d40b181ea225a044c089166e0224009819b073a002c10081330e2e1a0427e812d115e236448280a31596240437e814105be240c4848835090e0b240ef85be81130dfc1ce80130346022459d8c93021a03b40518acb02da072c05881e3018a13d44438455059210ec2a581fa839723ac26d88e881db1c9c26d87288113068c1048335045e03b400984b301123154102893511761a6c472883b104602c40e5834b1241081605184670982109c07684b318aa10ec22e81090026066c0358acb040a01ec411834b123e169c10e42098346004c0cd85cd0b9e119c044882309821c8c1a5842700d61c7c12982cd054e155c2c0876c8347004c0cd839d0346002c1008c588347068c009819b073a002c10086810cfe119c260845d060a10a44828beb0146150c56589008347004c0cd839d04121c5a04ec3a10139065e1638196818b07840624039834600e2105c15d06c904a60098128841308040054203859208820fdc92f09b624b20fcc4ad047a215a073c4ab1102039c283853505b907ae30180130d3d076647380130f1507563aa80130ffd037633f868101b907463fd80130ea104ce09a813303f619fa0cbc2530702065a094c12903aa07643b4405d816211dc02e41cb83b601341148b69019d06760f0804d0672122c13d419784c615520c8c0e70f1d063608687b482970fec226411384a628a2080c7f900261d3a078c7f500261d2a062c0c50af6076c47440d181c61fb2064c57b00bd02f610d8746816b04343ce400f831e06444db400d92ee22fa005c00f001a002c60d82db00fe021c017400f801e0034005808717d2170416d813101ee097408089e480af0df4089403786a607c2010c24b01a100360078131001600845f48093011e01b462b8447087e015c0068037044608e40b180b509f2078a02bc00b088e09f2010c00f0262002c0a580c900ae002c0a5818d05b6111c00780bd001a078c1238021185630a42c483bd0ad607d4080801313b6287c5f287fd00e224b205ec00b0852052c0c682db0892111c064800f02620c14207854f093a128c5da83bd097a12ec596830f062203c44fa80bd012a00ba05ec247049602f4610418d80160324007813100ae002c0078b6505b6111c5b1800d0042078a01bc18d157d0086111803702ca058411c819d0042063651d818f154905de51f8177147501e603c82cd0592247a0c2c01303d505b649384db1249003e007814b887e002a056c0ad0c0103a649b80130f71034658b89cd04ea2c4205ec84709be210a056c0130d39029605e80e880db093412780a4801f002c056806d0266015c00780d0828b10740a2406d815a002c036812787be052a036c00b0856049c056841d0266112418e806d032e1272036c2db03c600a4047810100d9052e20e82e8824f111c00540ad96c602b2034c06900ad02b6056800a820301ac0fa40d785760e6413480d6815b02b4006407992460b1c4954041802e01044b1400d83a6003407b405789f21d5a023cabb143e05dc578402f98ca2792006c65d0cae1384330400b805e00340f4802f001a2d940808abd0456067c0a481cf14920cfc0058b1b089a025c16f89d104b6058c0e58b14801700bc006814900ce08ac03481011322264c613844b0b3e01e4004804706da05b404d856b024e002c2088481069e09b2005c02f001a167c00485b300160fc40e7819f0262104c0c28056820300bc0068b6504560b6c0cf8149067e073c0f4818d089a024c16f810104220f0c12d81d1029507a61f98a6316f5073e1d883b3039e05320e8c2a113e2058c0e5c1e3091a0952080cb650126025c080418d801a00bc0cf82db16ca112c2cf800902e216cc1d9836d04060a6c0c2814a8173049c545400d805e074415a818d07e605340068001026202e409f419d80560ec4615418d805e074415a82db189e1134040c099010102e61d980b8830b2ab4262416986620a2209bcaef180a2872080c9b1030a265a05ac75703c502360468a8a814f0564582406d849227fa017c02f00da130405383e303662d7c015813708ce02d4256875719560c54191896901b62cdc0938a65134a072c53e40b583c60634225819c814f1304017813300da02d405381d703d2004c41e882905b6082c0358101095a13141c58367031a28741a882c90b2620e2053c0b5014d0406221808b041102d605a8441042902d603680b50896085205ac44d031a2f7c1458821016a055455e829f13e102d64e8829f132d00be03682b5016a029c16d812f09820f8c0eb846103d207c40098829005e021c4f040b585b601b415a812f098215c41f181af08c2119c015813f03f202d40b484ad03e213143ab836706b204020b4c1d303ea05a40098c58816b2b1457281591381029e64481e280db029c09580930122023c2268b6d1892018422684c100da) (ReplayFast.packedGroup 6 0xa1c4e88b15163209cc52483bd055e0a744618a21031e2db4579401b85da006458a8b1906da091200cc02713a2007400c803916362d7c03f8093157a292458c801b02c60f2401d827700a213b429d840107ce0db40a6403985da006401983d70071006600e82ed00322c6c1eb859f000200e60df825e8033007400c8a4916be08ac15a4019804e274458c82771442006400e803b16be2af415a8163079207a40288125163d009e00e8043012a023c04b814d18520efc5108b19076200ac15a819f02de206414e8b1504b6097c02d80b8803b2b7400e89d1004e2c5404b8095001606fc0a7402785da2b7400e89d105de0234510401d814e0074013826f00722c5401e8b1b04ee0bc201ec2ed037e16aa01cc27305e1007600e801b162a2d7c55e4027807a0144276853b00722c6c013820b05ba2af41e38b21035e11ea01cc2ed1632002c0a38039162a0a746248a20828f002c0db803d00a213a428984e716d6051c1608283106d051e5828abd173e017c1d68146837f1f240054147837e051a178c2ed16310bbe14e8b1885db0b8400540b996b602e20f9c08f18922d7c14341ab83e606ac2c3421b8436060c0c3895c82b7138412a410582b626cc08283c1135d04160b1810485d711243e4424b85b21ecc270879c82fb089410081fd0f41048603c8013024104de09b824b030e05f450442e981ee1302079c36b01e500960c18a9314d628d40128a9a85cb0d6c14e83b9161905864e1817f1331056e4d9816102b50b7601e83f719d5077e2f781de83231b54006872481ff059407f800d028503460c880e501a106460c8874881db03b439242d98f6a004c49940db81b602545df41438f12050c3be42d1907a004c3b340f985ea2cf407c42cb802614ac5d787e4858726844d281831355055e0b18157137d0b0600982bb90ba0aea15fc0130577019c3b5428986ce10920eec1dd04e90596144883c8297109c0a5415b82b605944d642b395462b0c0ae89b485330acc14c817f030e2b9214cca0302fa0a62159cae9143205ec58242a78126024443342a587b203620bac17512b906060fd81811471032612380c8838307040bd817513f507260e48a88853f09dc1398a2885332c140bf8a10852f29d4543817514b10a4e54e818113f90a3e5418a7d030e278a126ca531506060c53e424b945a05ec57d417782ee07ea118c3df068507266218a7713ce05d45f48a5a80f701ec505818715f901ee0be817b145d011e023807b02f6072210dc99112ce06044bc41fb93b2275c0ba89da839305d44fb4155871207220a9c2e913c1043e087821e80f701ec505410f821e054c0aa41c986021312018c03114b9070e4d18175134100b6118841105a20d2c5d5802d060a331a0d3c2d50c7d063621c80688193130c06484c082170a44164821700e209a408584d706120aca09dc427032d039e05e81fa800f001c12540c7849a031a033c28f00cd038603881a680cf019c00983e509ba1d4a033c4dd0026019c30587a880cf004c0db86d705c21f240c680670a0e101409d845517ce0894009878301ce0b6a033c013036e1b5c17080af0436040c26582d31796070c037822501c207243d7806718a60da41b985590b49072600982ad0391069e0d382d2819312bc06f40c5923e004c3d2405f80be04a406480c50e4d086649280130f51019e14982d500ce0bbc1898087075502f60098219017a1e1210cc21704320752149c2d50c7e0a2c146c31305d50a2e16082bf06262dda144c00d0ebd0a063d0800d126d09f6009876709c21da213dc1a1036909d6473800d0f1109b63f283630fd909a65ac857f0a16207c2bc830310c907ae0f58ce8806300c452b425d888e138a12ac90700261e52127cb2b19b21e7a126caa908da3212075c0b30a5d0056075801481af06cc1f1802b01a9001e00380d68497001c186411d800e047207dc00701f50926003848281bf001c06f412d800e04b2123c00708dd08f6003894a8477001c5024239800e13220d2c007034908be0038c9a80e7001c0394229800e12d202cc00700b107ae0038c0a802b001c00a4155830e2ad455181591369054e0c181551392054c4df415582be055456841c787aa0d0a087c10f030626740af8a18821f26544f5815913dd013e027810e83832abc0c08a0e831701942be802e80cb062c0324139801a17ca061c449056901ee0c08aaa800f01ec3ba800680f70a5c0e3406d840e1f3409c4007852e071c0038cb905aa182c31f8349018601ec00382d500da01bc11485f50d361a5430a886f01460702061c0c3002615b20e3c1c70187001c16c8c95051a01ec0f580c3045e08e434f86150bea08b4140423983d60a5c352422f83d60a5c35281eb0d3e07ac2e780c303d6001c146807b072e319c30a85f50cda08b405981688187030c0f5c22f09be07aa117c013052e1822114c5cf002616da112c90900261e5a111c6330026179a10ac7c300261d0a108c82900261d62104c15d13d507ee3be87a3045a1d220e2cc4d0961062e0c58183030227a20c5c9dd030e2972011c023031500be6328be3005d07065eb8506833710145c880f90532083a0c9c0e311122e4a0b6c4550111050623b8436827b07143b14133909e00343b440dd977a1bfa044c1410ed900360448647001902c643182a6801b003410480890026)))) (q (q (ReplayFast.packedGroup 6 0x9dc0b089d4811b0b5403e83a3062606a415e408381062fec1ec82d510e20ef4209408385aa021c1d4407d85aa10fc034c28b010e0eac1d4831306ed00ee600803a80530f0c01480690306055a034c02907860acc0c382091329018606189f480a704e4056403f830a07d464981a318b100e63c98013120500de198837d17b900c603e80130062018401b8cb900d100de018806100fa00e40c2876f045e0c7c1b38b4a806301f40098783006e03a40858030806f0b8401b803f085a01f400987830062085c0388bb90ace143c16984590dad00de3e482d9007e10b403e80130f0600c410b807105220b1c01281b7068a1b5c057832f05a614242858bed103e00dc15c826100a500fe03e80130f0600c403887c905220b641c0860b004a098c163803f04a60cac2af85610aae11cc151814b04f100c603e80130ea6020c0468b3700fa00c4112408d80fa0614041c07d00261d4c305803d00d101f603e80830ffa0b8414040838106018445f807100fa0b143d082e105be03a4012837f0662045c01f407d8106018445f808d1272029c074828100fa1ff2053c0a707ca1ff2053c3890106023449c8061117e1e84071826b0a0e101422c87c917f61c9c16c84e500490236046809787122fec028408d8106018445f87a101d20a043fe8071011a23a41348cd6811b002c1b1808c8107025c16b80830f4202e43fe80e30726116439380a70a0e10140cd82f5094e11545cd40a78f4222fc66b8b93188223a4116822506c624e204bc083012e02e43fe87a101d2002c0538025169a16042ab8acb0112094c07a80b0810702e43fe8083014e0092041c2d90106191c3934083812e02e43fe88bf0f42020c49c822d02f22d4c07440838672025c05c87fd117e1e845a980e906fe16540414097818a0b1405c87fd117e1e8422c87c90e4e0b64051832f070632e449c822d172629ec0c98507080a025a062c0c5004a0b3407440c58172029c3fe40b986ae0a02053c0a70c1603a2053c2650072029c5a58367045d029e1ce8103041a0a5401c800b011a12cc0b88c5306ea03ec0c4408d82fa0b6a041cc1f044a0d8c474406980ce1ef2030c7af002624b2028ccc91972014442e803d004a06dc08682e300d21ff43fb8c350dbe0e3c1318061041e03942b4815104d901a60718061836e018405185cd04710186129832b017101462f98238807b0f94028803d0502001600281d705d101466648051001a1234012824b09c200342f98061085a10d42188439048e010c09d84c080c300342f9806902da1302028c051006201760d1879e80a32cdc028803d07ca056a028c025166e1e3c006825510ba048c1ab84fd17860894630886d1206236422a871700ba02d2021c0430f3500f60098025007a01443dc80fd084e048c1ab808310da1ebc21681970f69014642e87c7009700c412a403d80260094030803d044a08cc42b842d0872079201ec013004a1f1c2f78205007a1b4c3c3837d059a1474016403d846a08a2012c03d004a012c01e80130bee08e43d5404f83fa002a025c03d00ce009401ec04b0e3e06dc01e404b807a029c01e808d09662e6c22a879905ea15a45ac804b124a21741c3804f172603c2025c799007a02342598b9b08aa0bd42b48b5900a203c4066804b17250236480803d011a029e0638920811b00f4349808d047a2492046c799007a1a4c02880f108fe08e4493405187ca00f2025c8e106c6013a01ec8b70f320144078804b043200f447080e3028220da01ec8b7007a1e64025821900a203c426d89270912038c256876f018a0484110404b8096238402880f1116e089c046871f0f321a4c1828921186e00b2046c6930475012e025803d0f32014407880e30d26013c182892118d21c7c5c980a31705012e3cc836303462402012c00b0096004c0128790809700f427084df002617dc3d5821903ae11f422e81a4807b023449140378096033c0f0802d814e00b400981ff042200dc10a802d0026029c168810b04fa2d243b14037805a029c168800b09c204cc16d87c703fa00f2016c0a70ebe05941688223005a12b422e8125006e32aa092c249040e1174096883b065220a43e1882b046e02cc60f81bd02d230840f88837041a07aa016c0a7005a1bb4111823b03c500b605381650f861d7c1688223005a038c0f1812d1076028c5c18b93040e0922016c0a70ebe0b441118125060a00b441d83bb106d04960538c21014e0b440b287c30ebe20e437d857f16b205cc10840a7814e004c1c4812517b61bb2092c0a700260e241f287c301c6182c17085a5106e1f24193883b0146094c05cc2130b2d029e3af80a705761da2053c75f057e182c3b08223178603f40968069031a115409e8764813f272c150899680c30e74018c00b004b07f416d401189820a9c047809300fe0244005877300c204ac2d9844d098a0e2c1b683e10b3e0b0c126803102be0092002c4ad026a0014008812f00721924233881d0375025e14e80f5074d023600987a680b32c2c58782a106b50146491800d0f31010e009800d125501060fd817702f6060200bc017008205ec0ba403d9062004c3ae403b839a06d201cc6a100261812013c09f00b10076094828103ba059200dc9ff02fe2b1200cc019162a0bb458c801b00fe091200dc01d00360fb458f814d076e006401382ed0b3e) (ReplayFast.packedGroup 6 0x54113889511810056059800d001e038c01681070a122fc45b1803106ba074a007c00d001200b4000879f0be61df40a18789044e003c11f87a309b600540188071060a1ba43cd879d004a0d4403b825315c1005626d826700622d64374857f006e0092007c77d00121e2411385f3005a12b4174800f03ae00c4075835c8023089c284850b17e214941ae8199006210b4670400f80de01c43cd8439196e1632006c06905c206dc00080a9001200b416d8c030c16325404a8091004a0d4402f82e7001a0144007400d8c1601a40098067047208fc05e80ef16110026016800105b600240db80a905c201a40068c0316fa182c04a8091004a0d44007801300ce1d543db80d300fa1b64057819c801f02d400780e70daa1d243cd80e10ef9003e03582531332289c02682c70e410036004800106c607e421f80fc8013000416d800906c62d8c018800b03f20d4c22e804b03e2004c0fe85ee80130b6c00680bb0012120412e801f069e036c0e3801112be002c10d81b1032900260058003001a117416d8647040200c405d8013005a000462c84c703420cb406c806b08aa003c04a8091002e028400a80e30011005e0d080bb04f62d1c0e28b5f004a313c1fe8112802b0e0c59f8514801f115416d806b0002035c60a81b5004a028412980890b2e038c0e8400d8006004c016800105b62d8c018803f01da131c0f3806b055200260e884db03a9000e5b181f480030b6c0018087012a048c00c8009000215ac1af824f19120052000c0010012000c091811f0122026401e8b5f005a003c009800d0e4a239c0ed8058801f32240fa40018012000c08f80910132025416d82b5005a0c042b88c19001e00040874015801a07d2000c59f029200ec000400f856a11340f480288013000c0168095010e111c004857d024e15ac0a481048013111c21f82db0006025400c802d02460264043800f025e2d7c1438025002e00241fe8b6300610026004817b002a290457c82af15fd005e1de821d06ce106c064400f888e10fc16d8003012a00640918091010e0e6c02081c1002e011c03082af002a0ac43df858d02220094189831f00a609dc024800e802b01e402181fd09be00e40fb807c80070b6c0018015087e111c2248321003a0084047807f003200b40e182970046058c0e440239462297c52882af031e006a010c01d000600bc16d401d802a11240018c1b18ae026c03a801c802b0b6c001806500220b6a001c2db16be000c0498be9189232640f980230049000e5b180150006278416d40038006021401080d5002a022c5af80631032017c02c401585b6000c042808b16be111c60d8287004a2d8c016803107fa0722001c0030892046c04d400380420b6c00183b30056026c06a844b13c225a42b58c8f062e0c8c251805f051d000e16d800307c6054a001c021025e0b6c0dc8003027e0f6402a801480070b6c001817113c100560528073002a011418b8323018212840d5805f0531008616d8b5f046206b401a81b3027e0a941d980210066015605f80f3022900ce05281b3006a2d7c0978015008a0c5c2d780aa8043022c042862d050e029c012401d810a023c22382db00420304614803d0182002c019801d030a03fc149403388ce090a010cc8f0315006e3bf80131171006600c82a70015006600c801b056a0554005401b8066006a00cc0330032006e224805c8033002c0aa80330032090400d801908960a6c09b401b8032008400d805504fe0574016402196ca01ec0408033189e008203dc033189e020a02ac055055600cc03d805d888e008202ac05512b6256402e814481071124010407b8132269202ac019013e00ce00582e10f920154019802d16be0ad410f819f039e097a019c2e1006602444458b5b04b1015603d805504ad01ee175800a80f324ac00987ac80db064436f405d8712002a02ac60b0015014e16682b6808b02dc00a4021850e00840124015814a0052004cb5f0012024c0478091050e0094022805304e62a42029c0090126024454a40458012023c04889a8801300244cd809513cd00260228a0b16ca00245004045943e0b6c5af816700f6046c4cd805314560a1c02240538132279a022c29f0049002650b81590059000609880010012011408e404f8fee004c3a6404b86c6012c04b84890ede014c3cd404b812e13f402581d10e921fb4199857900aa1602025c4fd01a2012c3cf833306fa013a025c4fd01a20e14025805d056d012e27e84ad01a21224038806d0096095408c8b4080db0ab403c822080bb0ccc027404b8206012c03680e306fe0ccc027805c80db10e4571856f03d901761ce836300a7068c01c404f820612242bc82c90afe2f141b184ad0eae01b406e404b89120d8c256876f0efa0344101879a807b00f458080530466012c027878f001a241a027c04b160201740258b01005a09d416f82f90322076c07f81ef0086121c1648acc8097014c16d82330026012c02784e100620d2c0ef404f9602013a025cb010095014e0298b01015a0922029c05309c22f240184053873a014c124407d8f62004c4974075812a300a02cc2e500b101a6034807505aa0a340d3406985aa01a203ac07500fa0ad4048830a80eb0e2416d808d00ea2a84046808300fa0b54042808716be0b3c1d280250626029c43b862c814f008409b807b04e2)) (q (ReplayFast.packedGroup 3 0x1d5c0368025062a0c7c16f805b0b260a1400b804e800f0b6c004800d001600b4007820101c6117400a8cc9000a001c46c81d90cd623940de833300d603dc17481f10352327c22a875703d6022407c8315063e0a240b580250e1e2d2c01382df11c60a1400bc2c904a2156a003c007000b001401840078166117407181410cae22bc15b80f7049206f419981a9040e07c406582c50592001c00d40158012005400b800905b60034005800f01c6080446c81d9114e23ac64987d711ca2e0c05181cb05ee1c3a00bc00905b60034005800f040201bc00b88d903b2229c335807111c60ef40e58c890212037a00bc009002b) (q (ReplayFast.packedGroup 2 0x1d5c18f8b4b09c2074415b81d9063600441334003800e00340098002800f0b6c0068009005a0004005800703a21d243f282010fda003c0ea84db0ffa1ba417b802500ae1b7a007c001001a001c0e882db0012002c3a482010fda324c080832908ba01ac309800501ee0ba40de809d035211540f882cb0112) (ReplayFast.packedGroup 1 0x3000e004c0068005000213843004001801a001c0098003000a00b422e8009000203dc174824903521184103823703e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19245 : (runProg 6 (evenMask 217) (s19245,get4 s19245 0) p19245).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h38 h64 h72 h78 h87 h88 h90 h92 h94 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u86 := (R u120 (R u88 (R u72 Z1243 72) 88) 120)
  have u84 := (R u120 (R u88 (R u72 Z1246 72) 88) 120)
  have u96 := (R u120 (R u88 (R u72 Z1247 72) 88) 120)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s19245 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z5279,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1527,Z6954,Z1527,Z1527⟩,(R Z2651 u56 56),(R Z4170 u78 78)⟩,⟨⟨(R u72 Z383 72),(R (R Z5468 u86 86) u96 96),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1879,(R (R Z7356 u16 16) u92 92),Z1879,Z1879⟩,(R u107 Z3035 107),(R Z4516 u96 96)⟩,⟨⟨(R Z697 u16 16),(R Z5708 u96 96),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z2206,(R Z7701 u94 94),Z2206,Z2206⟩,Z3455,(R Z4960 u86 86)⟩,⟨⟨Z1112,(R Z6410 u92 92),Z1112,Z1112⟩,(R u45 (R u38 Z2334 38) 45),Z3759,(R (R Z5110 u78 78) u87 87)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5321 u84 84) u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1586,(R Z7005 u94 94),Z1586,Z1586⟩,(R u113 Z2725 113),Z4234⟩,⟨⟨Z459,(R Z5502 u86 86),Z459,Z459⟩,⟨(R u38 Z1962 38),Z7406,(R u38 Z1962 38),(R u38 Z1962 38)⟩,(R Z3102 u92 92),(R Z4578 u96 96)⟩,⟨⟨Z810,(R Z5755 u96 96),Z810,Z810⟩,⟨(R u107 Z2239 107),(R Z7792 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3536,(R Z5014 u96 96)⟩,⟨⟨(R u90 Z1281 90),(R Z6764 u16 16),(R u90 Z1281 90),(R u90 Z1281 90)⟩,Z2479,Z3858,(R (R Z5154 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5381 u84 84) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u64 Z1629 64),Z7102,(R u64 Z1629 64),(R u64 Z1629 64)⟩,(R u120 (R u88 Z2873 88) 120),(R (R Z4316 u86 86) u87 87)⟩,⟨⟨(R u107 Z557 107),(R (R Z5550 u87 87) u96 96),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z2047,Z7464,Z2047,Z2047⟩,(R (R u126 (R Z3206 u94 94) 126) u128 128),Z4692⟩,⟨⟨Z936,Z5815,Z936,Z936⟩,(R u107 Z2271 107),Z3616,Z5055⟩,⟨⟨Z1362,(R Z6809 u94 94),Z1362,Z1362⟩,(R u113 Z2518 113),(R Z4064 u86 86),(R Z5196 u84 84)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5430 u86 86) u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1784,(R Z7307 u16 16),Z1784,Z1784⟩,(R u126 (R u90 Z2979 90) 126),(R Z4410 u87 87)⟩,⟨⟨Z618,(R Z5663 u96 96),Z618,Z618⟩,⟨(R u120 (R u72 Z2095 72) 120),Z7539,(R u120 (R u72 Z2095 72) 120),(R u120 (R u72 Z2095 72) 120)⟩,(R u64 Z3283 64),Z4931⟩,⟨⟨Z1004,Z6050,Z1004,Z1004⟩,(R u45 Z2312 45),Z3683,(R (R Z5079 u78 78) u84 84)⟩,⟨⟨Z1430,(R Z6919 u16 16),Z1430,Z1430⟩,(R u113 Z2556 113),Z4112,(R Z5232 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5295,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1573,Z6965,Z1573,Z1573⟩,(R u120 Z2660 120),(R Z4188 u78 78)⟩,⟨⟨(R u72 Z388 72),(R Z5475 u86 86),(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1887,(R (R Z7365 u16 16) u94 94),Z1887,Z1887⟩,(R u107 Z3044 107),Z4534⟩,⟨⟨(R Z748 u16 16),(R Z5714 u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u43 Z2223 43),(R Z7742 u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3463,(R Z4973 u87 87)⟩,⟨⟨(R Z1119 u24 24),Z6430,(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u126 (R u109 Z2358 109) 126),Z3763,(R (R Z5128 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5330 u84 84) u87 87) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1590,Z7017,Z1590,Z1590⟩,(R u126 (R u120 Z2762 120) 126),Z4250⟩,⟨⟨(R u90 Z505 90),(R Z5527 u87 87),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u38 Z1967 38),Z7417,(R u38 Z1967 38),(R u38 Z1967 38)⟩,(R u45 Z3119 45),Z4600⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5768 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u43 Z2243 43),Z3553,(R Z5020 u96 96)⟩,⟨⟨Z1292,(R Z6774 u16 16),Z1292,Z1292⟩,(R Z2485 u128 128),Z3868,(R Z5162 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5403 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7141 u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u120 (R u88 Z2882 88) 120),(R Z4348 u86 86)⟩,⟨⟨(R Z586 u16 16),(R Z5566 u87 87),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u38 Z2051 38),(R (R Z7522 u92 92) u94 94),(R u38 Z2051 38),(R u38 Z2051 38)⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128),Z4708⟩,⟨⟨(R (R Z983 u84 84) u87 87),Z5844,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,(R u107 Z2275 107),Z3637,(R (R Z5063 u78 78) u96 96)⟩,⟨⟨Z1384,(R Z6844 u92 92),Z1384,Z1384⟩,(R u49 Z2526 49),Z4076,(R (R Z5212 u86 86) u96 96)⟩⟩,⟨⟨⟨Z247,(R Z5451 u86 86),Z247,Z247⟩,⟨(R u107 Z1827 107),(R Z7314 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u90 Z2987 90),Z4472⟩,⟨⟨(R u109 Z657 109),(R Z5669 u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7593 u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3352,(R (R Z4937 u84 84) u86 86)⟩,⟨⟨Z1044,Z6088,Z1044,Z1044⟩,(R u109 Z2316 109),Z3707,(R (R Z5085 u78 78) u84 84)⟩,⟨⟨(R Z1434 u26 26),(R Z6928 u16 16),(R Z1434 u26 26),(R Z1434 u26 26)⟩,(R u49 Z2576 49),(R (R Z4136 u78 78) u87 87),Z5253⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5304,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1577,(R (R Z6992 u92 92) u94 94),Z1577,Z1577⟩,(R u120 Z2671 120),Z4212⟩,⟨⟨(R u88 (R u72 Z393 72) 88),(R Z5488 u86 86),(R u88 (R u72 Z393 72) 88),(R u88 (R u72 Z393 72) 88)⟩,⟨(R u45 (R u38 Z1892 38) 45),(R Z7378 u16 16),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,(R u64 Z3063 64),Z4552⟩,⟨⟨Z756,Z5735,Z756,Z756⟩,⟨(R u107 Z2227 107),(R Z7776 u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3488,Z4997⟩,⟨⟨Z1167,(R Z6586 u94 94),Z1167,Z1167⟩,(R u45 (R u43 Z2394 43) 45),Z3799,(R Z5139 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5363 u84 84) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1611,(R Z7053 u16 16),Z1611,Z1611⟩,(R u120 Z2815 120),(R Z4268 u84 84)⟩,⟨⟨(R u43 Z522 43),(R Z5537 u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z2017,(R (R Z7444 u92 92) u94 94),Z2017,Z2017⟩,(R u126 (R u109 Z3139 109) 126),Z4652⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5774 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u43 Z2247 43),Z3585,Z5036⟩,⟨⟨(R u90 Z1343 90),(R Z6784 u94 94),(R u90 Z1343 90),(R u90 Z1343 90)⟩,(R u113 Z2506 113),Z3883,(R Z5177 u78 78)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z5411 u84 84),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1731,(R Z7294 u16 16),Z1731,Z1731⟩,(R u113 Z2928 113),(R Z4368 u86 86)⟩,⟨⟨(R Z591 u16 16),(R Z5576 u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u120 Z2081 120),(R Z7527 u92 92),(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R Z3258 u128 128),(R (R Z4906 u78 78) u86 86)⟩,⟨⟨(R Z988 u87 87),Z5856,(R Z988 u87 87),(R Z988 u87 87)⟩,(R u45 Z2299 45),Z3656,(R Z5068 u78 78)⟩,⟨⟨(R Z1410 u92 92),(R Z6852 u94 94),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u49 Z2531 49),Z4086,(R Z5219 u86 86)⟩⟩,⟨⟨⟨Z320,(R Z5457 u86 86),Z320,Z320⟩,⟨Z1849,(R Z7324 u16 16),Z1849,Z1849⟩,(R u126 (R u90 Z2991 90) 126),Z4490⟩,⟨⟨(R u109 Z664 109),Z5688,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z2176,(R Z7600 u94 94),Z2176,Z2176⟩,Z3433,(R Z4947 u84 84)⟩,⟨⟨(R (R Z1091 u86 86) u87 87),(R Z6242 u16 16),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,(R u109 Z2324 109),Z3715,(R (R Z5093 u78 78) u86 86)⟩,⟨⟨Z1490,(R Z6937 u94 94),Z1490,Z1490⟩,(R u113 Z2605 113),(R Z4148 u78 78),Z5263⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5316 u84 84) u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1581,(R Z6997 u92 92),Z1581,Z1581⟩,(R u113 Z2712 113),Z4220⟩,⟨⟨(R u88 (R u72 Z399 72) 88),(R Z5494 u86 86),(R u88 (R u72 Z399 72) 88),(R u88 (R u72 Z399 72) 88)⟩,⟨(R u38 Z1950 38),(R Z7388 u16 16),(R u38 Z1950 38),(R u38 Z1950 38)⟩,Z3076,(R Z4566 u96 96)⟩,⟨⟨Z774,Z5744,Z774,Z774⟩,⟨(R u107 Z2232 107),(R Z7783 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3495,Z5007⟩,⟨⟨(R Z1173 u24 24),Z6724,(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R u109 (R u107 Z2420 107) 109),Z3842,(R (R Z5148 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5375 u84 84) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1620 u87 87) u96 96),Z7069,(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,(R u120 Z2821 120),(R Z4296 u84 84)⟩,⟨⟨(R u107 Z547 107),(R (R Z5544 u87 87) u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z2022,(R Z7455 u94 94),Z2022,Z2022⟩,(R u109 Z3147 109),Z4672⟩,⟨⟨(R Z904 u26 26),(R Z5787 u96 96),(R Z904 u26 26),(R Z904 u26 26)⟩,(R u43 Z2251 43),Z3601,Z5044⟩,⟨⟨(R (R (R u90 Z1356 90) u92 92) u94 94),(R Z6796 u92 92),(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,(R u113 Z2513 113),Z4054,(R Z5184 u78 78)⟩⟩,⟨⟨⟨(R u72 Z178 72),(R (R Z5422 u86 86) u87 87),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R Z1779 u102 102),(R Z7301 u16 16),(R Z1779 u102 102),(R Z1779 u102 102)⟩,(R (R Z2972 u26 26) u62 62),(R (R Z4384 u87 87) u96 96)⟩,⟨⟨(R Z614 u92 92),(R Z5653 u96 96),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u120 (R u72 Z2085 72) 120),(R Z7533 u94 94),(R u120 (R u72 Z2085 72) 120),(R u120 (R u72 Z2085 72) 120)⟩,Z3263,(R Z4920 u78 78)⟩,⟨⟨Z997,(R Z5994 u94 94),Z997,Z997⟩,(R u45 Z2308 45),Z3674,(R (R (R Z5074 u78 78) u84 84) u87 87)⟩,⟨⟨Z1420,Z6888,Z1420,Z1420⟩,(R u113 Z2552 113),Z4100,(R (R Z5225 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u72 Z333 72),(R Z5463 u86 86),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1858,(R Z7328 u16 16),Z1858,Z1858⟩,(R u43 Z3018 43),Z4504⟩,⟨⟨(R Z693 u16 16),Z5697,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z2202,Z7618,Z2202,Z2202⟩,Z3439,(R Z4954 u86 86)⟩,⟨⟨Z1102,Z6334,Z1102,Z1102⟩,(R u109 Z2328 109),Z3735,(R (R Z5099 u78 78) u86 86)⟩,⟨⟨(R Z1517 u94 94),Z6942,(R Z1517 u94 94),(R Z1517 u94 94)⟩,Z2626,(R Z4156 u78 78),(R Z5271 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5282,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1533,(R Z6961 u92 92),Z1533,Z1533⟩,(R Z2653 u56 56),(R Z4172 u78 78)⟩,⟨⟨(R u72 Z384 72),(R (R Z5470 u86 86) u96 96),(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1884,(R (R Z7358 u16 16) u92 92),Z1884,Z1884⟩,(R u107 Z3037 107),Z4520⟩,⟨⟨Z724,(R Z5710 u96 96),Z724,Z724⟩,⟨(R u43 Z2212 43),(R (R Z7736 u92 92) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3456,(R Z4961 u86 86)⟩,⟨⟨Z1113,(R Z6414 u94 94),Z1113,Z1113⟩,(R u45 Z2336 45),Z3760,(R (R Z5112 u78 78) u87 87)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5322 u84 84) u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1587,(R Z7006 u94 94),Z1587,Z1587⟩,(R u113 Z2726 113),Z4236⟩,⟨⟨Z472,(R Z5507 u86 86),Z472,Z472⟩,⟨(R u38 Z1964 38),Z7407,(R u38 Z1964 38),(R u38 Z1964 38)⟩,(R (R Z3103 u92 92) u128 128),(R Z4580 u96 96)⟩,⟨⟨(R u72 Z812 72),(R Z5756 u96 96),(R u72 Z812 72),(R u72 Z812 72)⟩,(R u107 Z2240 107),Z3539,(R Z5015 u96 96)⟩,⟨⟨(R u90 Z1284 90),(R Z6766 u16 16),(R u90 Z1284 90),(R u90 Z1284 90)⟩,(R Z2482 u128 128),Z3861,(R (R Z5156 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5385 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u64 Z1632 64),(R (R Z7128 u92 92) u94 94),(R u64 Z1632 64),(R u64 Z1632 64)⟩,(R u120 (R u88 Z2876 88) 120),(R (R Z4330 u86 86) u96 96)⟩,⟨⟨Z559,(R Z5552 u87 87),Z559,Z559⟩,⟨Z2048,Z7479,Z2048,Z2048⟩,(R (R u126 (R Z3207 u94 94) 126) u128 128),Z4698⟩,⟨⟨Z941,Z5838,Z941,Z941⟩,(R u107 Z2272 107),Z3618,(R (R Z5057 u78 78) u84 84)⟩,⟨⟨Z1381,Z6811,Z1381,Z1381⟩,(R u113 Z2520 113),(R Z4066 u87 87),(R (R Z5198 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5444 u86 86) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u43 Z1789 43),(R (R Z7310 u16 16) u92 92),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u126 Z2983 126),(R Z4412 u87 87)⟩,⟨⟨(R u45 Z622 45),(R Z5665 u96 96),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7552,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3337,Z4932⟩,⟨⟨Z1005,(R Z6066 u94 94),Z1005,Z1005⟩,(R u109 Z2313 109),Z3684,(R (R Z5081 u78 78) u84 84)⟩,⟨⟨Z1431,(R (R Z6922 u16 16) u92 92),Z1431,Z1431⟩,(R u113 Z2557 113),Z4120,Z5247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5298,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1574,Z6966,Z1574,Z1574⟩,Z2662,(R Z4194 u86 86)⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R Z5476 u86 86),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1888,(R (R Z7366 u16 16) u94 94),Z1888,Z1888⟩,Z3047,Z4536⟩,⟨⟨(R Z749 u16 16),(R Z5716 u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u43 Z2224 43),(R Z7748 u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3464,(R Z4974 u87 87)⟩,⟨⟨Z1160,Z6434,Z1160,Z1160⟩,(R u126 (R u109 Z2361 109) 126),Z3764,(R Z5133 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5353 u84 84) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1591,Z7022,Z1591,Z1591⟩,(R u126 (R u120 Z2771 120) 126),Z4252⟩,⟨⟨(R Z507 u78 78),(R Z5529 u87 87),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u38 Z1969 38),Z7418,(R u38 Z1969 38),(R u38 Z1969 38)⟩,(R u45 Z3121 45),Z4604⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5769 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u43 Z2244 43),Z3572,Z5023⟩,⟨⟨Z1306,(R Z6775 u16 16),Z1306,Z1306⟩,(R Z2486 u128 128),Z3875,(R Z5164 u78 78)⟩⟩,⟨⟨⟨Z141,(R Z5405 u84 84),Z141,Z141⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7142 u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u120 (R u88 Z2885 88) 120),(R Z4350 u86 86)⟩,⟨⟨(R Z587 u16 16),(R Z5569 u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z2054,(R Z7523 u92 92),Z2054,Z2054⟩,Z3211,Z4726⟩,⟨⟨(R (R Z984 u84 84) u87 87),Z5846,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,(R u107 Z2276 107),Z3652,(R Z5064 u78 78)⟩,⟨⟨Z1385,(R Z6849 u94 94),Z1385,Z1385⟩,(R u49 Z2528 49),Z4080,(R Z5213 u86 86)⟩⟩,⟨⟨⟨(R u38 Z267 38),(R Z5453 u86 86),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u107 Z1828 107),(R Z7316 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u90 Z2988 90),(R Z4474 u96 96)⟩,⟨⟨(R u109 Z659 109),(R Z5671 u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7595 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3357,(R Z4940 u84 84)⟩,⟨⟨Z1088,Z6118,Z1088,Z1088⟩,(R u109 Z2317 109),Z3708,(R (R Z5087 u78 78) u84 84)⟩,⟨⟨Z1466,Z6932,Z1466,Z1466⟩,(R u49 Z2579 49),(R Z4142 u78 78),Z5255⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5306,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1578,(R Z6994 u92 92),Z1578,Z1578⟩,(R Z2678 u84 84),(R Z4214 u96 96)⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R Z5489 u86 86),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R u109 Z1930 109),(R Z7379 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u64 Z3065 64),(R Z4554 u96 96)⟩,⟨⟨Z758,Z5738,Z758,Z758⟩,⟨(R u107 Z2228 107),(R Z7777 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3489,Z4999⟩,⟨⟨(R Z1169 u24 24),(R Z6588 u94 94),(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R u45 (R u43 Z2395 43) 45),Z3800,(R Z5141 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5368 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1614,(R Z7062 u16 16),Z1614,Z1614⟩,(R u120 Z2816 120),(R (R Z4274 u84 84) u96 96)⟩,⟨⟨(R u43 Z531 43),(R Z5539 u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z2018,(R Z7448 u92 92),Z2018,Z2018⟩,(R u126 (R u109 Z3141 109) 126),Z4656⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5776 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u43 Z2248 43),Z3589,Z5037⟩,⟨⟨(R u90 Z1353 90),Z6788,(R u90 Z1353 90),(R u90 Z1353 90)⟩,(R u113 Z2507 113),Z3884,(R Z5178 u78 78)⟩⟩,⟨⟨⟨Z165,(R Z5416 u84 84),Z165,Z165⟩,⟨(R u38 Z1742 38),(R (R Z7297 u16 16) u92 92),(R u38 Z1742 38),(R u38 Z1742 38)⟩,Z2942,(R Z4376 u87 87)⟩,⟨⟨Z602,(R Z5578 u87 87),Z602,Z602⟩,⟨(R u72 Z2082 72),(R Z7528 u92 92),(R u72 Z2082 72),(R u72 Z2082 72)⟩,(R Z3260 u128 128),(R Z4910 u78 78)⟩,⟨⟨Z991,Z5861,Z991,Z991⟩,(R u45 Z2301 45),Z3660,(R Z5070 u78 78)⟩,⟨⟨(R Z1411 u92 92),(R Z6853 u94 94),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u49 Z2532 49),Z4088,(R Z5221 u86 86)⟩⟩,⟨⟨⟨(R u72 Z328 72),(R Z5458 u86 86),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1850,(R Z7325 u16 16),Z1850,Z1850⟩,Z2999,Z4492⟩,⟨⟨(R Z665 u78 78),Z5690,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z2177,(R Z7601 u94 94),Z2177,Z2177⟩,Z3434,(R Z4949 u84 84)⟩,⟨⟨(R Z1094 u87 87),Z6298,(R Z1094 u87 87),(R Z1094 u87 87)⟩,(R u109 Z2325 109),Z3716,(R (R Z5095 u78 78) u86 86)⟩,⟨⟨Z1503,Z6938,Z1503,Z1503⟩,(R u113 Z2614 113),(R (R Z4150 u78 78) u96 96),Z5265⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R (R Z5317 u84 84) u86 86) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1582,(R Z7002 u94 94),Z1582,Z1582⟩,(R u113 Z2713 113),Z4226⟩,⟨⟨(R u72 Z401 72),(R Z5496 u86 86),(R u72 Z401 72),(R u72 Z401 72)⟩,⟨(R u38 Z1955 38),(R Z7392 u16 16),(R u38 Z1955 38),(R u38 Z1955 38)⟩,(R Z3099 u128 128),(R Z4568 u96 96)⟩,⟨⟨Z775,Z5746,Z775,Z775⟩,⟨(R u107 Z2233 107),(R Z7787 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3496,Z5009⟩,⟨⟨Z1174,Z6726,Z1174,Z1174⟩,(R u109 (R u107 Z2421 107) 109),Z3843,(R (R Z5150 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5376 u84 84) u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1621 u96 96),(R Z7073 u94 94),(R Z1621 u96 96),(R Z1621 u96 96)⟩,(R Z2839 u87 87),(R Z4304 u84 84)⟩,⟨⟨(R u107 Z548 107),(R (R Z5545 u87 87) u96 96),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z2043,(R Z7456 u94 94),Z2043,Z2043⟩,(R u126 Z3189 126),Z4676⟩,⟨⟨(R Z905 u26 26),Z5802,(R Z905 u26 26),(R Z905 u26 26)⟩,(R u43 Z2252 43),Z3613,Z5046⟩,⟨⟨(R (R u90 Z1357 90) u92 92),(R Z6797 u94 94),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,(R u113 Z2515 113),Z4056,(R Z5186 u78 78)⟩⟩,⟨⟨⟨(R u72 Z185 72),(R (R Z5425 u86 86) u87 87),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1780 u102 102),(R Z7302 u16 16),(R Z1780 u102 102),(R Z1780 u102 102)⟩,(R u126 Z2973 126),(R Z4388 u87 87)⟩,⟨⟨(R Z615 u92 92),Z5658,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u120 Z2092 120),(R Z7534 u94 94),(R u120 Z2092 120),(R u120 Z2092 120)⟩,(R u64 Z3270 64),(R Z4922 u86 86)⟩,⟨⟨Z998,(R Z5996 u94 94),Z998,Z998⟩,(R u45 Z2309 45),Z3675,(R (R Z5076 u78 78) u84 84)⟩,⟨⟨Z1421,(R Z6892 u94 94),Z1421,Z1421⟩,(R u113 Z2553 113),Z4102,(R Z5226 u87 87)⟩⟩,⟨⟨⟨(R u72 Z335 72),(R (R Z5464 u86 86) u96 96),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1859,(R (R Z7344 u16 16) u94 94),Z1859,Z1859⟩,(R u107 Z3028 107),Z4510⟩,⟨⟨(R Z694 u16 16),Z5699,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z2203,Z7619,Z2203,Z2203⟩,Z3451,(R Z4955 u86 86)⟩,⟨⟨Z1103,Z6336,Z1103,Z1103⟩,(R u45 Z2330 45),Z3737,(R (R Z5101 u78 78) u86 86)⟩,⟨⟨Z1518,Z6943,Z1518,Z1518⟩,Z2628,(R Z4164 u78 78),(R Z5272 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z5284,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1545 u26 26) u62 62),(R Z6962 u94 94),(R (R Z1545 u26 26) u62 62),(R (R Z1545 u26 26) u62 62)⟩,(R Z2654 u56 56),(R Z4178 u78 78)⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R (R Z5472 u86 86) u96 96),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1885,(R (R Z7363 u16 16) u94 94),Z1885,Z1885⟩,(R u107 Z3041 107),Z4528⟩,⟨⟨(R Z746 u16 16),(R Z5711 u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u43 Z2213 43),(R (R Z7737 u92 92) u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3460,(R Z4963 u86 86)⟩,⟨⟨Z1114,Z6422,Z1114,Z1114⟩,(R u45 (R u38 Z2338 38) 45),Z3761,(R (R Z5114 u78 78) u87 87)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5324 u84 84) u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1588,Z7012,Z1588,Z1588⟩,Z2731,Z4242⟩,⟨⟨(R u90 Z488 90),(R Z5521 u87 87),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u38 Z1965 38),(R Z7414 u94 94),(R u38 Z1965 38),(R u38 Z1965 38)⟩,(R (R Z3104 u92 92) u128 128),(R Z4588 u96 96)⟩,⟨⟨(R u72 Z821 72),(R Z5758 u96 96),(R u72 Z821 72),(R u72 Z821 72)⟩,(R u107 Z2241 107),Z3540,(R Z5016 u96 96)⟩,⟨⟨(R u90 Z1286 90),(R (R Z6770 u16 16) u94 94),(R u90 Z1286 90),(R u90 Z1286 90)⟩,Z2483,Z3863,(R Z5158 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5387 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u64 Z1638 64),(R Z7132 u92 92),(R u64 Z1638 64),(R u64 Z1638 64)⟩,(R u120 Z2878 120),(R (R Z4332 u86 86) u96 96)⟩,⟨⟨Z565,(R Z5553 u87 87),Z565,Z565⟩,⟨Z2049,(R Z7492 u94 94),Z2049,Z2049⟩,(R (R u126 (R Z3208 u94 94) 126) u128 128),Z4700⟩,⟨⟨Z959,Z5840,Z959,Z959⟩,(R u107 Z2273 107),Z3619,(R (R Z5058 u78 78) u86 86)⟩,⟨⟨Z1382,(R (R Z6839 u92 92) u94 94),Z1382,Z1382⟩,(R u113 Z2521 113),(R Z4068 u87 87),(R Z5203 u84 84)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5445 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u107 Z1815 107),(R (R Z7311 u16 16) u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u126 Z2984 126),(R Z4418 u87 87)⟩,⟨⟨(R u45 Z628 45),(R Z5666 u96 96),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7588 u92 92) u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3339,Z4934⟩,⟨⟨Z1009,(R Z6068 u94 94),Z1009,Z1009⟩,(R u109 Z2314 109),Z3686,(R (R Z5082 u78 78) u84 84)⟩,⟨⟨Z1432,(R (R Z6923 u16 16) u94 94),Z1432,Z1432⟩,(R u113 Z2558 113),(R Z4124 u78 78),(R Z5248 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5300,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1575,Z6967,Z1575,Z1575⟩,(R u120 Z2665 120),(R Z4196 u86 86)⟩,⟨⟨(R u72 Z390 72),(R Z5478 u86 86),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1889,(R (R Z7367 u16 16) u94 94),Z1889,Z1889⟩,Z3052,Z4544⟩,⟨⟨Z750,Z5719,Z750,Z750⟩,⟨(R u43 Z2225 43),(R Z7750 u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3465,(R Z4976 u87 87)⟩,⟨⟨Z1161,Z6438,Z1161,Z1161⟩,(R u45 (R u43 Z2383 43) 45),Z3765,(R Z5135 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5358 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1592,Z7023,Z1592,Z1592⟩,Z2787,(R (R Z4254 u84 84) u86 86)⟩,⟨⟨Z512,(R Z5531 u87 87),Z512,Z512⟩,⟨Z1996,Z7419,Z1996,Z1996⟩,(R u126 (R u109 Z3134 109) 126),Z4612⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5771 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u43 Z2245 43),Z3575,Z5026⟩,⟨⟨(R u90 Z1341 90),Z6779,(R u90 Z1341 90),(R u90 Z1341 90)⟩,(R u49 Z2490 49),Z3880,(R Z5173 u78 78)⟩⟩,⟨⟨⟨Z161,(R Z5407 u84 84),Z161,Z161⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7179 u16 16) u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R (R u120 Z2887 120) u128 128),(R Z4352 u86 86)⟩,⟨⟨(R Z588 u16 16),(R Z5572 u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u38 Z2060 38),(R Z7525 u92 92),(R u38 Z2060 38),(R u38 Z2060 38)⟩,Z3237,Z4728⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z5851,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,(R u107 Z2277 107),Z3653,(R Z5066 u78 78)⟩,⟨⟨Z1397,(R Z6850 u94 94),Z1397,Z1397⟩,(R u49 Z2529 49),(R Z4082 u96 96),(R Z5216 u86 86)⟩⟩,⟨⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),(R (R Z5454 u86 86) u96 96),(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨Z1833,(R Z7317 u16 16),Z1833,Z1833⟩,(R u126 Z2989 126),(R Z4476 u96 96)⟩,⟨⟨(R u109 Z660 109),Z5674,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z2155,(R Z7598 u94 94),Z2155,Z2155⟩,Z3359,(R (R Z4942 u84 84) u96 96)⟩,⟨⟨(R (R Z1089 u86 86) u87 87),Z6160,(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,(R u109 Z2322 109),Z3710,(R (R (R Z5088 u78 78) u86 86) u87 87)⟩,⟨⟨Z1487,Z6933,Z1487,Z1487⟩,(R u49 Z2588 49),(R Z4144 u78 78),(R Z5258 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5311,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1579,(R Z6995 u92 92),Z1579,Z1579⟩,(R u49 Z2693 49),(R Z4216 u96 96)⟩,⟨⟨(R u88 (R u72 Z396 72) 88),(R Z5491 u86 86),(R u88 (R u72 Z396 72) 88),(R u88 (R u72 Z396 72) 88)⟩,⟨(R u109 Z1931 109),(R Z7383 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z3067,(R Z4556 u96 96)⟩,⟨⟨Z772,Z5740,Z772,Z772⟩,⟨(R u107 Z2229 107),(R Z7778 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3491,Z5001⟩,⟨⟨(R Z1170 u24 24),Z6716,(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R u109 (R u107 Z2409 107) 109),Z3823,(R Z5143 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5370 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1617,(R Z7064 u16 16),Z1617,Z1617⟩,(R u120 Z2818 120),(R (R Z4276 u84 84) u96 96)⟩,⟨⟨(R u107 Z542 107),(R Z5541 u87 87),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z2020,(R Z7449 u92 92),Z2020,Z2020⟩,(R u109 Z3143 109),Z4662⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5778 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u43 Z2249 43),Z3591,Z5039⟩,⟨⟨(R (R (R u90 Z1354 90) u92 92) u94 94),Z6789,(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,(R u113 Z2509 113),Z3885,(R Z5180 u78 78)⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (R Z5419 u86 86) u87 87),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1755,(R (R Z7298 u16 16) u94 94),Z1755,Z1755⟩,Z2946,(R Z4380 u87 87)⟩,⟨⟨(R Z612 u92 92),(R Z5580 u87 87),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u120 Z2083 120),(R Z7531 u94 94),(R u120 Z2083 120),(R u120 Z2083 120)⟩,(R Z3261 u128 128),(R (R Z4911 u78 78) u96 96)⟩,⟨⟨Z992,Z5867,Z992,Z992⟩,(R u45 Z2306 45),Z3671,(R Z5072 u78 78)⟩,⟨⟨Z1418,Z6865,Z1418,Z1418⟩,(R u113 Z2549 113),Z4094,(R Z5223 u87 87)⟩⟩,⟨⟨⟨(R u72 Z330 72),(R Z5459 u86 86),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1853,(R Z7326 u16 16),Z1853,Z1853⟩,(R u43 Z3005 43),Z4496⟩,⟨⟨Z688,Z5693,Z688,Z688⟩,⟨Z2178,(R Z7602 u94 94),Z2178,Z2178⟩,Z3436,(R Z4951 u84 84)⟩,⟨⟨Z1100,(R Z6314 u94 94),Z1100,Z1100⟩,(R u109 Z2326 109),Z3719,(R (R Z5096 u78 78) u86 86)⟩,⟨⟨(R Z1515 u94 94),Z6940,(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u113 Z2616 113),(R (R Z4152 u78 78) u96 96),(R Z5268 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5318 u84 84) u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1583,(R Z7003 u94 94),Z1583,Z1583⟩,(R u113 Z2714 113),Z4228⟩,⟨⟨(R u1 Z423 1),(R Z5498 u86 86),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u38 Z1956 38),(R Z7401 u92 92),(R u38 Z1956 38),(R u38 Z1956 38)⟩,(R (R Z3100 u92 92) u128 128),(R Z4570 u96 96)⟩,⟨⟨Z776,Z5751,Z776,Z776⟩,⟨(R u107 Z2234 107),(R Z7788 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3498,Z5011⟩,⟨⟨Z1254,Z6727,Z1254,Z1254⟩,Z2435,Z3847,(R (R Z5151 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5377 u84 84) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1622 u87 87) u96 96),(R Z7086 u94 94),(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,(R u120 Z2867 120),(R Z4310 u84 84)⟩,⟨⟨(R u107 Z551 107),(R (R Z5546 u87 87) u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z2044,(R Z7457 u94 94),Z2044,Z2044⟩,(R u126 Z3201 126),Z4684⟩,⟨⟨(R Z907 u26 26),Z5806,(R Z907 u26 26),(R Z907 u26 26)⟩,(R u107 Z2269 107),Z3614,Z5048⟩,⟨⟨(R (R (R u90 Z1359 90) u92 92) u94 94),Z6801,(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,(R u113 Z2516 113),(R Z4060 u84 84),(R Z5191 u78 78)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z5426 u86 86) u87 87),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1781,(R Z7303 u16 16),Z1781,Z1781⟩,(R u90 Z2976 90),(R Z4402 u87 87)⟩,⟨⟨(R Z616 u92 92),Z5660,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u72 Z2093 72),(R Z7535 u94 94),(R u72 Z2093 72),(R u72 Z2093 72)⟩,(R u64 Z3271 64),Z4926⟩,⟨⟨Z999,Z6042,Z999,Z999⟩,(R u45 Z2310 45),Z3680,(R (R Z5077 u78 78) u84 84)⟩,⟨⟨Z1422,(R Z6917 u16 16),Z1422,Z1422⟩,(R u113 Z2554 113),Z4104,(R Z5229 u87 87)⟩⟩,⟨⟨⟨(R Z352 u87 87),(R (R Z5466 u86 86) u96 96),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1862,(R (R (R Z7353 u16 16) u92 92) u94 94),Z1862,Z1862⟩,(R u107 Z3031 107),Z4512⟩,⟨⟨(R Z695 u16 16),Z5701,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z2204,Z7623,Z2204,Z2204⟩,Z3452,(R (R Z4956 u86 86) u96 96)⟩,⟨⟨Z1104,Z6350,Z1104,Z1104⟩,(R u45 (R u38 Z2331 38) 45),Z3756,(R (R (R Z5105 u78 78) u87 87) u96 96)⟩,⟨⟨Z1521,(R Z6949 u92 92),Z1521,Z1521⟩,Z2648,(R Z4166 u78 78),(R Z5274 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z5292,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1572,Z6963,Z1572,Z1572⟩,(R u120 Z2659 120),(R Z4180 u78 78)⟩,⟨⟨(R u88 (R u72 Z387 72) 88),(R Z5474 u86 86),(R u88 (R u72 Z387 72) 88),(R u88 (R u72 Z387 72) 88)⟩,⟨Z1886,(R (R Z7364 u16 16) u94 94),Z1886,Z1886⟩,(R u107 Z3042 107),Z4532⟩,⟨⟨(R Z747 u16 16),(R Z5712 u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u43 Z2214 43),(R (R Z7738 u92 92) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3462,(R Z4965 u86 86)⟩,⟨⟨Z1115,Z6426,Z1115,Z1115⟩,(R u109 Z2356 109),Z3762,(R Z5127 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5326 u84 84) u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1589,Z7016,Z1589,Z1589⟩,Z2734,Z4244⟩,⟨⟨(R u90 Z501 90),(R (R Z5522 u87 87) u96 96),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u38 Z1966 38),Z7415,(R u38 Z1966 38),(R u38 Z1966 38)⟩,Z3105,Z4596⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R Z5760 u96 96),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,Z2242,Z3543,(R Z5018 u96 96)⟩,⟨⟨(R u90 Z1287 90),(R Z6773 u16 16),(R u90 Z1287 90),(R u90 Z1287 90)⟩,(R Z2484 u128 128),Z3866,(R Z5160 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5389 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1646 u16 16) u24 24),(R Z7140 u94 94),(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,(R u120 (R u88 Z2879 88) 120),(R Z4346 u86 86)⟩,⟨⟨Z579,(R Z5558 u87 87),Z579,Z579⟩,⟨(R u38 Z2050 38),Z7496,(R u38 Z2050 38),(R u38 Z2050 38)⟩,(R u126 (R Z3209 u94 94) 126),Z4706⟩,⟨⟨Z960,Z5842,Z960,Z960⟩,(R u107 Z2274 107),Z3620,(R (R Z5059 u78 78) u87 87)⟩,⟨⟨Z1383,(R Z6843 u92 92),Z1383,Z1383⟩,(R u49 Z2524 49),Z4074,(R (R Z5208 u86 86) u87 87)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5449 u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u107 Z1819 107),(R Z7312 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u126 (R u90 Z2985 90) 126),(R Z4420 u87 87)⟩,⟨⟨(R u45 Z634 45),(R Z5667 u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7592 u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3351,Z4936⟩,⟨⟨Z1042,Z6086,Z1042,Z1042⟩,(R u109 Z2315 109),Z3688,(R (R Z5083 u78 78) u84 84)⟩,⟨⟨Z1433,(R Z6927 u16 16),Z1433,Z1433⟩,Z2575,(R (R Z4126 u78 78) u84 84),Z5252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5302,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1576,Z6968,Z1576,Z1576⟩,(R u120 Z2666 120),(R Z4200 u87 87)⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R Z5480 u86 86),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1890,(R (R Z7368 u16 16) u94 94),Z1890,Z1890⟩,(R u64 Z3053 64),Z4550⟩,⟨⟨Z753,Z5732,Z753,Z753⟩,⟨(R u107 Z2226 107),(R Z7755 u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3467,(R Z4992 u96 96)⟩,⟨⟨Z1164,Z6442,Z1164,Z1164⟩,(R u45 (R u43 Z2393 43) 45),Z3794,(R (R Z5138 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5360 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1610,Z7027,Z1610,Z1610⟩,Z2807,(R (R Z4256 u84 84) u86 86)⟩,⟨⟨(R u43 Z519 43),(R (R Z5532 u87 87) u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z2006,Z7420,Z2006,Z2006⟩,(R u126 (R u109 Z3137 109) 126),Z4620⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5773 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u43 Z2246 43),Z3578,Z5028⟩,⟨⟨(R u90 Z1342 90),(R Z6783 u92 92),(R u90 Z1342 90),(R u90 Z1342 90)⟩,(R u49 Z2505 49),Z3881,(R Z5175 u78 78)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z5409 u84 84),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7272,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2902 49),(R Z4366 u86 86)⟩,⟨⟨(R Z590 u16 16),(R Z5574 u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z2080,(R Z7526 u92 92),Z2080,Z2080⟩,Z3255,(R (R Z4905 u78 78) u84 84)⟩,⟨⟨(R Z986 u84 84),Z5854,(R Z986 u84 84),(R Z986 u84 84)⟩,(R u107 Z2278 107),Z3654,(R Z5067 u78 78)⟩,⟨⟨(R Z1409 u92 92),(R Z6851 u94 94),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u49 Z2530 49),(R Z4084 u96 96),(R Z5217 u86 86)⟩⟩,⟨⟨⟨Z300,(R Z5455 u86 86),Z300,Z300⟩,⟨Z1837,(R (R Z7323 u16 16) u94 94),Z1837,Z1837⟩,(R u126 (R u90 Z2990 90) 126),Z4488⟩,⟨⟨(R u109 Z663 109),Z5687,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z2175,(R Z7599 u94 94),Z2175,Z2175⟩,Z3432,(R Z4946 u84 84)⟩,⟨⟨(R (R Z1090 u86 86) u87 87),Z6182,(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,(R u109 Z2323 109),Z3712,(R (R (R Z5092 u78 78) u86 86) u96 96)⟩,⟨⟨Z1488,(R Z6936 u92 92),Z1488,Z1488⟩,(R u49 Z2591 49),(R Z4146 u78 78),Z5262⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5315 u84 84) u86 86),Z35,Z35⟩,⟨Z1580,(R Z6996 u92 92),Z1580,Z1580⟩,(R u113 Z2708 113),Z4218⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R Z5493 u86 86),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨(R Z1939 u102 102),(R Z7384 u16 16),(R Z1939 u102 102),(R Z1939 u102 102)⟩,(R u64 Z3070 64),(R Z4564 u96 96)⟩,⟨⟨Z773,Z5742,Z773,Z773⟩,⟨(R u107 Z2230 107),(R Z7782 u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3493,(R Z5002 u96 96)⟩,⟨⟨(R Z1172 u24 24),(R Z6722 u94 94),(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R u109 (R u107 Z2419 107) 109),Z3830,(R Z5145 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5373 u84 84) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1619 u87 87) u96 96),(R Z7065 u16 16),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,(R u120 Z2819 120),(R Z4280 u84 84)⟩,⟨⟨(R u107 Z545 107),(R (R Z5542 u87 87) u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z2021,(R Z7454 u94 94),Z2021,Z2021⟩,(R u109 Z3145 109),Z4664⟩,⟨⟨Z883,(R Z5780 u96 96),Z883,Z883⟩,(R u43 Z2250 43),Z3595,Z5042⟩,⟨⟨(R (R (R u90 Z1355 90) u92 92) u94 94),Z6793,(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,(R u113 Z2511 113),(R Z4052 u78 78),(R Z5182 u78 78)⟩⟩,⟨⟨⟨Z176,(R (R (R Z5421 u86 86) u87 87) u96 96),Z176,Z176⟩,⟨(R Z1778 u102 102),(R Z7300 u16 16),(R Z1778 u102 102),(R Z1778 u102 102)⟩,(R (R Z2968 u26 26) u62 62),(R (R Z4382 u87 87) u96 96)⟩,⟨⟨Z613,(R Z5585 u87 87),Z613,Z613⟩,⟨(R u72 Z2084 72),(R Z7532 u94 94),(R u72 Z2084 72),(R u72 Z2084 72)⟩,(R Z3262 u128 128),(R Z4918 u78 78)⟩,⟨⟨Z993,Z5978,Z993,Z993⟩,(R u45 Z2307 45),Z3672,(R (R (R Z5073 u78 78) u84 84) u86 86)⟩,⟨⟨Z1419,Z6886,Z1419,Z1419⟩,(R u113 Z2551 113),Z4096,(R Z5224 u87 87)⟩⟩,⟨⟨⟨(R u72 Z331 72),(R Z5461 u86 86),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1856,(R Z7327 u16 16),Z1856,Z1856⟩,(R u43 Z3009 43),Z4502⟩,⟨⟨(R Z692 u16 16),Z5695,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z2201,Z7608,Z2201,Z2201⟩,Z3437,(R (R Z4952 u86 86) u87 87)⟩,⟨⟨Z1101,(R Z6316 u94 94),Z1101,Z1101⟩,(R u109 Z2327 109),Z3733,(R (R Z5097 u78 78) u86 86)⟩,⟨⟨(R Z1516 u94 94),Z6941,(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u113 Z2617 113),(R Z4154 u78 78),(R Z5270 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5320 u84 84) u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1584,(R Z7004 u94 94),Z1584,Z1584⟩,(R u113 Z2720 113),Z4232⟩,⟨⟨Z455,(R Z5500 u86 86),Z455,Z455⟩,⟨(R u38 Z1959 38),(R Z7402 u94 94),(R u38 Z1959 38),(R u38 Z1959 38)⟩,(R (R Z3101 u92 92) u128 128),(R Z4572 u96 96)⟩,⟨⟨(R u72 Z808 72),(R Z5754 u96 96),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u107 Z2238 107),(R Z7791 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3531,(R Z5012 u96 96)⟩,⟨⟨(R Z1279 u26 26),(R Z6739 u94 94),(R Z1279 u26 26),(R Z1279 u26 26)⟩,(R Z2457 u16 16),Z3854,(R (R Z5152 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5379 u84 84) u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1623 u87 87) u96 96),(R Z7098 u94 94),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,(R u120 (R u88 Z2870 88) 120),(R (R Z4314 u86 86) u87 87)⟩,⟨⟨(R u107 Z556 107),(R (R Z5548 u87 87) u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z2046,(R Z7458 u94 94),Z2046,Z2046⟩,(R (R u126 Z3205 126) u128 128),Z4690⟩,⟨⟨(R (R Z932 u84 84) u86 86),Z5808,(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,(R u107 Z2270 107),Z3615,Z5050⟩,⟨⟨Z1360,Z6802,Z1360,Z1360⟩,(R u113 Z2517 113),(R Z4062 u86 86),(R (R Z5193 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5428 u86 86) u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1782 u102 102),(R Z7304 u16 16),(R Z1782 u102 102),(R Z1782 u102 102)⟩,(R u126 Z2978 126),(R Z4404 u87 87)⟩,⟨⟨(R Z617 u92 92),Z5662,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u120 (R u72 Z2094 72) 120),(R Z7536 u94 94),(R u120 (R u72 Z2094 72) 120),(R u120 (R u72 Z2094 72) 120)⟩,(R u64 Z3274 64),(R Z4927 u96 96)⟩,⟨⟨Z1003,Z6044,Z1003,Z1003⟩,(R u45 Z2311 45),Z3682,(R (R (R Z5078 u78 78) u84 84) u96 96)⟩,⟨⟨Z1423,(R Z6918 u16 16),Z1423,Z1423⟩,(R u113 Z2555 113),Z4110,(R Z5230 u87 87)⟩⟩,⟨⟨⟨(R u88 (R u72 Z382 72) 88),(R (R Z5467 u86 86) u96 96),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1875,(R (R Z7354 u16 16) u92 92),Z1875,Z1875⟩,(R u107 Z3033 107),(R Z4514 u96 96)⟩,⟨⟨Z696,Z5706,Z696,Z696⟩,⟨Z2205,Z7624,Z2205,Z2205⟩,Z3454,(R Z4959 u86 86)⟩,⟨⟨Z1105,Z6406,Z1105,Z1105⟩,(R u45 Z2333 45),Z3758,(R (R Z5108 u78 78) u87 87)⟩,⟨⟨Z1522,(R Z6950 u94 94),Z1522,Z1522⟩,(R Z2650 u56 56),(R Z4168 u78 78),(R Z5276 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19245 ok19245)
