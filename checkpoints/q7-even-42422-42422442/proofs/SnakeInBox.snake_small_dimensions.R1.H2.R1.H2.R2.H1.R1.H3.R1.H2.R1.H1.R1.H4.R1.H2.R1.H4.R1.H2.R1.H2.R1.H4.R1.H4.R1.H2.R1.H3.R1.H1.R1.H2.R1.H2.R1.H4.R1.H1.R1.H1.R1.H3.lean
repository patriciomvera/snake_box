import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s32721 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 136350381768824) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8560118009301034123428) (lf 8264898033328603856920) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15772262603) (lf 918844282663174216) (lf 15772262603) (lf 15772262603)) (node (lf 130307833233612) (lf 140747018305550) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 1138699) (lf 123158389325870) (lf 1138699) (lf 1138699)) (node (lf 105564995911824) (lf 8264898036627138740254) (lf 105564995911824) (lf 105564995911824)) (node (lf 123709085573321) (lf 1062965520469164052) (lf 123709085573321) (lf 123709085573321)) (node (lf 13872496543863466164312) (lf 1098968476816998436) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 117108257235077) (lf 1117005970372755534) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638710399019) (lf 918834384642424878) (lf 34638710399019) (lf 34638710399019)) (node (lf 14564368537) (lf 1062965524495695952) (lf 14564368537) (lf 14564368537)) (node (lf 3211529) (lf 1044936280431722544) (lf 3211529) (lf 3211529))) (node (node (lf 1581201) (lf 139647641436206) (lf 1581201) (lf 1581201)) (node (lf 141300197744825) (lf 9371900852629469298742) (lf 141300197744825) (lf 141300197744825)) (node (lf 7852597349) (lf 738667308729532428) (lf 7852597349) (lf 7852597349)) (node (lf 3391829) (lf 1062963868517138492) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1089541) (lf 927848735823216664) (lf 1089541) (lf 1089541)) (node (lf 4093992997) (lf 8264961083723387158552) (lf 4093992997) (lf 4093992997)) (node (lf 114912724082885) (lf 1144024264971518024) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856946281) (lf 1153019371074240532) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 112709673787531) (lf 1116999922186387510) (lf 112709673787531) (lf 112709673787531)) (node (lf 4094058533) (lf 9371765731446508404766) (lf 4094058533) (lf 4094058533)) (node (lf 1728659) (lf 116009617293350) (lf 1728659) (lf 1728659)) (node (lf 9445854496202495295672) (lf 1071947978161750054) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1253401) (lf 139651063988336) (lf 1253401) (lf 1253401)) (node (lf 1126002723126591642) (lf 105560632983598) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2056415) (lf 6567779555349635563528) (lf 2056415) (lf 2056415)) (node (lf 3522841) (lf 8560226095687728234544) (lf 3522841) (lf 3522841))) (node (node (lf 125355601207458) (lf 1116994971833925690) (lf 125355601207458) (lf 125355601207458)) (node (lf 46734412128261) (lf 7822320309438543102010) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047274535) (lf 8560054939110678544396) (lf 7047274535) (lf 7047274535)) (node (lf 3228009) (lf 8707800059272789360708) (lf 3228009) (lf 3228009)))) (node (node (node (lf 13221666949) (lf 878301993499017246) (lf 13221666949) (lf 13221666949)) (node (lf 11068532865974057386020) (lf 7822284261949826400280) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 61028331806735) (lf 9150593983432754987092) (lf 61028331806735) (lf 61028331806735)) (node (lf 16577896691) (lf 7010528450110397169700) (lf 16577896691) (lf 16577896691))) (node (node (lf 927828394321764490) (lf 1144016570873266234) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11437512784544503578646) (lf 900806794409476126) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 974919) (lf 122607358148656) (lf 974919) (lf 974919)) (node (lf 17181917428) (lf 8781451913285289263146) (lf 17181917428) (lf 17181917428))) (node (node (lf 1269899) (lf 756691608480841758) (lf 1269899) (lf 1269899)) (node (lf 34638576148527) (lf 116555749425198) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843423) (lf 7010555456314998652936) (lf 1843423) (lf 1843423)) (node (lf 3359031) (lf 8707718984583891894322) (lf 3359031) (lf 3359031))) (node (node (lf 1384489) (lf 1144024266179592264) (lf 1384489) (lf 1384489)) (node (lf 13893181639) (lf 9150593969139103825978) (lf 13893181639) (lf 13893181639)) (node (lf 66528037642281) (lf 801717703512834060) (lf 66528037642281) (lf 66528037642281)) (lf 3449251))) (node (node (node (lf 1122313) (lf 1116982328389730334) (lf 1122313) (lf 1122313)) (node (lf 61026049777679) (lf 7822347312344609701912) (lf 61026049777679) (lf 61026049777679)) (node (lf 8781650092566125265038) (lf 116007872462860) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8121147495) (lf 828760198977306660) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456905) (lf 918844288233209928) (lf 11879456905) (lf 11879456905)) (node (lf 106115288719529) (lf 9372062969021915398174) (lf 106115288719529) (lf 106115288719529)) (node (lf 1630359) (lf 122608700391484) (lf 1630359) (lf 1630359)) (node (lf 9445881518900173848766) (lf 1153025969620500522) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10551960982613777367054) (lf 927833891879370792) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 140200551866527) (lf 7527136373262611120182) (lf 140200551866527) (lf 140200551866527)) (node (lf 1925349) (lf 8707800026287440527368) (lf 1925349) (lf 1925349)) (node (lf 3178821) (lf 1098992670636671056) (lf 3178821) (lf 3178821))) (node (node (lf 101716705222823) (lf 123154966904928) (lf 101716705222823) (lf 101716705222823)) (node (lf 110514274869385) (lf 9371864829330008408128) (lf 110514274869385) (lf 110514274869385)) (node (lf 1117020815994978472) (lf 8707745985290935238668) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 89620802043934)))) (node (node (node (node (lf 1335429) (lf 734173610880778264) (lf 1335429) (lf 1335429)) (node (lf 8560118009301034107016) (lf 900803493190025240) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15772246155) (lf 8265069196502723313736) (lf 15772246155) (lf 15772246155)) (node (lf 69826572574767) (lf 9002749779680795328532) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9597722763) (lf 139651063988270) (lf 9597722763) (lf 9597722763)) (node (lf 105564995911824) (lf 864777994169073694) (lf 105564995911824) (lf 105564995911824)) (node (lf 114912724066449) (lf 1004396186398179364) (lf 114912724066449) (lf 114912724066449)) (node (lf 141303956300009) (lf 8707800041680603316260) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 2080579607) (lf 1008922877850550356) (lf 2080579607) (lf 2080579607)) (node (lf 94905178124558541550665770) (lf 864793387331960878) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16711885001) (lf 1099008065611399276) (lf 16711885001) (lf 16711885001)) (node (lf 3178765) (lf 140749837828144) (lf 3178765) (lf 3178765))) (node (node (lf 15101075609) (lf 918834389206007862) (lf 15101075609) (lf 15101075609)) (node (lf 12953526449) (lf 1116992771199991862) (lf 12953526449) (lf 12953526449)) (node (lf 6778560549) (lf 8560027917512914272268) (lf 6778560549) (lf 6778560549)) (node (lf 3490135) (lf 1071984262045827132) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630585349) (lf 1008889885857701912) (lf 4630585349) (lf 4630585349)) (node (lf 7315365931) (lf 7084387477402337886232) (lf 7315365931) (lf 7315365931)) (node (lf 112713566560397) (lf 8265096220299510841420) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856913457) (lf 1098979474081218580) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13758472325) (lf 900822190994817082) (lf 13758472325) (lf 13758472325)) (node (lf 7852154917) (lf 8264979101420431556638) (lf 7852154917) (lf 7852154917)) (node (lf 102762089264516544363790356) (lf 116010826154026) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2056435) (lf 828759099868315690) (lf 2056435) (lf 2056435))) (node (node (lf 10268876937) (lf 83572547764248) (lf 10268876937) (lf 10268876937)) (node (lf 532541) (lf 1008916274136809518) (lf 532541) (lf 532541)) (node (lf 1728667) (lf 8707601867903835865096) (lf 1728667) (lf 1728667)) (node (lf 3473695) (lf 9003074054247129382960) (lf 3473695) (lf 3473695))) (node (node (lf 1368103) (lf 927847086018904128) (lf 1368103) (lf 1368103)) (node (lf 125907840344261) (lf 9371846811632964010042) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577798375) (lf 1153014972490792972) (lf 16577798375) (lf 16577798375)) (node (lf 3244399) (lf 1153052359644790852) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1006706695) (lf 878307491057238046) (lf 1006706695) (lf 1006706695)) (node (lf 61026184060971) (lf 9371810764144247308312) (lf 61026184060971) (lf 61026184060971)) (node (lf 100949364644900102929432590) (lf 1117015860944175200) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9224480056519836713138) (lf 8781415881189735350308) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956877) (lf 918841539252813888) (lf 9731956877) (lf 9731956877)) (node (lf 135802102669491) (lf 7822338308443889827870) (lf 135802102669491) (lf 135802102669491)) (node (lf 1777875) (lf 140751649767472) (lf 1777875) (lf 1777875)) (node (lf 2089087) (lf 1098979475557613610) (lf 2089087) (lf 2089087))) (node (node (lf 12550660251) (lf 864777999537930270) (lf 12550660251) (lf 12550660251)) (node (lf 69823216705583) (lf 1117015860944044078) (lf 69823216705583) (lf 69823216705583)) (node (lf 1843297) (lf 8707655911099364409352) (lf 1843297) (lf 1843297)) (node (lf 3522871) (lf 114361557975100) (lf 3522871) (lf 3522871))) (node (node (lf 26940786663433) (lf 112159850627148) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893165191) (lf 9372062984415078187066) (lf 13893165191) (lf 13893165191)) (node (lf 108807751488355205487591464) (lf 1098979473544347660) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3187075))) (node (node (node (lf 92918464454791) (lf 927848736896958504) (lf 92918464454791) (lf 92918464454791)) (node (lf 1450033) (lf 8265096191712208519192) (lf 1450033) (lf 1450033)) (node (lf 53331750412365) (lf 1004417075508805644) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114800375) (lf 1153019372147982372) (lf 17114800375) (lf 17114800375))) (node (node (lf 7674638247921714299016) (lf 109964249923656) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 136901614297257) (lf 92366493302824) (lf 136901614297257) (lf 136901614297257)) (node (lf 5973385289) (lf 127558314950716) (lf 5973385289) (lf 5973385289)) (node (lf 17249067201) (lf 8707800044979138199594) (lf 17249067201) (lf 17249067201))) (node (node (lf 10671546511) (lf 1116985076229275688) (lf 10671546511) (lf 10671546511)) (node (lf 9371810785588751548574) (lf 9150449851752004452406) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1925351) (lf 6272532573176966791180) (lf 1925351) (lf 1925351)) (node (lf 3342661) (lf 140753327554668) (lf 3342661) (lf 3342661))) (node (node (lf 128104447402121) (lf 139647641436272) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912455598217) (lf 9371873836529263165504) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726091) (lf 9003074034455920082956) (lf 15906726091) (lf 15906726091)) (lf 102265521307706)))) (node (node (node (node (lf 1335431) (lf 837759151089598488) (lf 1335431) (lf 1335431)) (node (lf 128655344099490) (lf 83570400280600) (lf 128655344099490) (lf 128655344099490)) (node (lf 44535388872717) (lf 8265096218100487585864) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773485263) (lf 765693304540315668) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 11476787339) (lf 918841538581725238) (lf 11476787339) (lf 11476787339)) (node (lf 7718002739) (lf 86868935163934) (lf 7718002739) (lf 7718002739)) (node (lf 941365585509941392) (lf 116009483075620) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 136905641238713) (lf 1153051257985663012) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10671562903) (lf 1117009268907638868) (lf 10671562903) (lf 10671562903)) (node (lf 105015911211163) (lf 1008908577555300398) (lf 105015911211163) (lf 105015911211163)) (node (lf 761931) (lf 6272523563778688778248) (lf 761931) (lf 761931)) (node (lf 3211535) (lf 1044931877553012784) (lf 3211535) (lf 3211535))) (node (node (lf 1351843) (lf 1116992772810670134) (lf 1351843) (lf 1351843)) (node (lf 1153027620231119024) (lf 7527136375461634375738) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15638241445) (lf 747674507984289804) (lf 15638241445) (lf 15638241445)) (node (lf 3440993) (lf 140753326932028) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9463472261) (lf 1116982327987077144) (lf 9463472261) (lf 9463472261)) (node (lf 7315267621) (lf 7822257240352062128152) (lf 7315267621) (lf 7315267621)) (node (lf 130306155323533) (lf 1008918474234003532) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129722499121) (lf 1098959680723976212) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 25840603750407) (lf 954865386523361338) (lf 25840603750407) (lf 25840603750407)) (node (lf 7852236821) (lf 7379562407478526738462) (lf 7852236821) (lf 7852236821)) (node (lf 1098997070630109380) (lf 1004417077522071594) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 17114816699) (lf 8560081977201117233194) (lf 17114816699) (lf 17114816699))) (node (node (lf 14563877001) (lf 900803498022076440) (lf 14563877001) (lf 14563877001)) (node (lf 35738356244511) (lf 927853678659469358) (lf 35738356244511) (lf 35738356244511)) (node (lf 1126021966727823514) (lf 7010510420318724866056) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3211559) (lf 1062950679075455026) (lf 3211559) (lf 3211559))) (node (node (lf 88859811120682653817520134) (lf 1116998270368809024) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377247941) (lf 9371864826031473524794) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911015) (lf 7010555458514021908492) (lf 16040911015) (lf 16040911015)) (node (lf 3441009) (lf 1153052360450097232) (lf 3441009) (lf 3441009)))) (node (node (node (lf 9597689991) (lf 918841536971112478) (lf 9597689991) (lf 9597689991)) (node (lf 34637904994319) (lf 8265042148516679974936) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405666967751) (lf 116007604027400) (lf 131405666967751) (lf 131405666967751)) (node (lf 16443662549) (lf 792723698397610020) (lf 16443662549) (lf 16443662549))) (node (node (lf 14026940559) (lf 1008911880586788928) (lf 14026940559) (lf 14026940559)) (node (lf 105015642841239) (lf 8265096195010743402526) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777815) (lf 14161477692) (lf 1777815) (lf 1777815)) (node (lf 14093884494345342271550) (lf 936842186350624810) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1269901) (lf 1008893187614048286) (lf 1269901) (lf 1269901)) (node (lf 69823216672799) (lf 7084387493895012302902) (lf 69823216672799) (lf 69823216672799)) (node (lf 1585320401457348688) (lf 936849886690279432) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3350935) (lf 17181376572) (lf 3350935) (lf 3350935))) (node (node (lf 57727649128485) (lf 1008919575893114958) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259986953) (lf 8265042170506912530496) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108608430249) (lf 936825693676208140) (lf 128108608430249) (lf 128108608430249)) (lf 3383707))) (node (node (node (lf 92918464454789) (lf 105564055535662) (lf 92918464454789) (lf 92918464454789)) (node (lf 35737416622121) (lf 1008889886931681304) (lf 35737416622121) (lf 35737416622121)) (node (lf 62128917192783) (lf 140752454778892) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880247) (lf 1098979475154960420) (lf 16577880247) (lf 16577880247))) (node (node (lf 1220629) (lf 954875284275494988) (lf 1220629) (lf 1220629)) (node (lf 136902151184537) (lf 837761897184313384) (lf 136902151184537) (lf 136902151184537)) (node (lf 8120967257) (lf 134154579509308) (lf 8120967257) (lf 8120967257)) (node (lf 17249018049) (lf 9003074050948594499626) (lf 17249018049) (lf 17249018049))) (node (node (lf 1302681) (lf 105562780467246) (lf 1302681) (lf 1302681)) (node (lf 1441187619047702576) (lf 900819988549009462) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990891) (lf 6493920523659648335884) (lf 1990891) (lf 1990891)) (node (lf 3391821) (lf 1071961172301299772) (lf 3391821) (lf 3391821))) (node (node (lf 101716168319113) (lf 7822131139562495524888) (lf 101716168319113) (lf 101716168319113)) (node (lf 7969930299079227113608) (lf 9371900858127027437632) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040943787) (lf 8707601871202370748430) (lf 16040943787) (lf 16040943787)) (lf 112161125957708)))) (node (node (node (node (lf 1597579) (lf 900809545872900120) (lf 1597579) (lf 1597579)) (node (lf 3288686629) (lf 7084369463003828371480) (lf 3288686629) (lf 3288686629)) (node (lf 100344237589254090412032012) (lf 1008916275210747976) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 131407344877774) (lf 8707655917696434176020) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 7453250302387237781643) (lf 1008913531129298998) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1089973376620322978) (lf 7822239229252087496734) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 696403) (lf 1062965521542905892) (lf 696403) (lf 696403)) (node (lf 9445854497302812360888) (lf 792724797909237798) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10671546503) (lf 1117015865977405536) (lf 10671546503) (lf 10671546503)) (node (lf 855786745484361882) (lf 918839882200645678) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1007691) (lf 7674476113383164837896) (lf 1007691) (lf 1007691)) (node (lf 3408153) (lf 140749300006960) (lf 3408153) (lf 3408153))) (node (node (lf 1351717) (lf 918836588229263418) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 864793390553235514) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 765688906493804556) (lf 16443547845) (lf 16443547845)) (node (lf 3539297) (lf 1153051259730493502) (lf 3539297) (lf 3539297)))) (node (node (node (lf 10000375941) (lf 756694358199435294) (lf 10000375941) (lf 10000375941)) (node (lf 4093943821) (lf 9371783742546483036184) (lf 4093943821) (lf 4093943821)) (node (lf 1062963875027697804) (lf 954876378217087054) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 111225344864161882050265136) (lf 6494019616045590200356) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 113809185431687) (lf 1008913531397734458) (lf 113809185431687) (lf 113809185431687)) (node (lf 1499191) (lf 7527172388865490616350) (lf 1499191) (lf 1499191)) (node (lf 729159) (lf 140752455024682) (lf 729159) (lf 729159)) (node (lf 17249034477) (lf 1153018273038991402) (lf 17249034477) (lf 17249034477))) (node (node (lf 2080595979) (lf 1008889889079164952) (lf 2080595979) (lf 2080595979)) (node (lf 69823350956087) (lf 1144026463994478638) (lf 69823350956087) (lf 69823350956087)) (node (lf 794719) (lf 7231889363602151653384) (lf 794719) (lf 794719)) (node (lf 3424553) (lf 1062947375842558002) (lf 3424553) (lf 3424553))) (node (node (lf 1035927981128999074) (lf 954873081829687368) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 8412634141899923931268) (lf 954865383100809274) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908841) (lf 8707655913298387664908) (lf 1908841) (lf 1908841)) (lf 3252619))) (node (node (node (lf 13355835527) (lf 1008895937332641822) (lf 13355835527) (lf 13355835527)) (node (lf 61026049810471) (lf 7600977376260437671960) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405532717199) (lf 1004392886252634124) (lf 131405532717199) (lf 131405532717199)) (node (lf 1117027414004498644) (lf 8560081973902582349860) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 114908697043081) (lf 1116998271643877440) (lf 114908697043081) (lf 114908697043081)) (node (lf 9076653869361651925142) (lf 1008893185466564638) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827015) (lf 122608298688574) (lf 1827015) (lf 1827015)) (node (lf 140204310388927) (lf 1098971775351881770) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1302559) (lf 92368640786472) (lf 1302559) (lf 1302559)) (node (lf 140200686117047) (lf 837769593765707830) (lf 140200686117047) (lf 140200686117047)) (node (lf 1153045214564909264) (lf 1062924286098374664) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3473729) (lf 1098982775032021054) (lf 3473729) (lf 3473729))) (node (node (lf 97318121824421) (lf 1008922874427998292) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729259970569) (lf 7600977398250670227520) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117020816129425608) (lf 1098955282677465100) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3506559))) (node (node (node (lf 110512261243017) (lf 113262784528430) (lf 110512261243017) (lf 110512261243017)) (node (lf 7583703081) (lf 1143997876692451352) (lf 7583703081) (lf 7583703081)) (node (lf 62128917192777) (lf 950349691261059092) (lf 62128917192777) (lf 62128917192777)) (node (lf 2039929) (lf 936838887815741476) (lf 2039929) (lf 2039929))) (node (node (lf 10268876947) (lf 1144026468625399884) (lf 10268876947) (lf 10268876947)) (node (lf 1116998273120780440) (lf 1008898683024703528) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 8120901657) (lf 17181696060) (lf 8120901657) (lf 8120901657)) (node (lf 3293443) (lf 801737494722134064) (lf 3293443) (lf 3293443))) (node (node (lf 12953313433) (lf 116557896908846) (lf 12953313433) (lf 12953313433)) (node (lf 175926223028272) (lf 927841586313281590) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990819) (lf 6272631652368769122316) (lf 1990819) (lf 1990819)) (node (lf 3457359) (lf 1044942872669356092) (lf 3457359) (lf 3457359))) (node (node (lf 128105521225897) (lf 9371657641756916432920) (lf 128105521225897) (lf 128105521225897)) (node (lf 8560262142083443753096) (lf 1144019866925006912) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129722662989) (lf 8781442890692871716878) (lf 62129722662989) (lf 62129722662989)) (lf 116561319952468))))) (node (node (node (node (node (lf 1106053) (lf 136352529252472) (lf 1106053) (lf 1106053)) (node (lf 8560081976655523119240) (lf 756688307798474776) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13758980235) (lf 9150503904843137646664) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 6567779561946705330196) (lf 1957999) (lf 1957999))) (node (node (lf 1006739467) (lf 10939662382) (lf 1006739467) (lf 1006739467)) (node (lf 12886352040) (lf 756691606333358110) (lf 12886352040) (lf 12886352040)) (node (lf 114912858284177) (lf 140751649538068) (lf 114912858284177) (lf 114912858284177)) (node (lf 1693419988264484952) (lf 140748494700580) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 14295408773) (lf 1144027565989544014) (lf 14295408773) (lf 14295408773)) (node (lf 33539064487979) (lf 954863182198259758) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101272265) (lf 1099000918584492112) (lf 15101272265) (lf 15101272265)) (node (lf 3227913) (lf 1062950678941237296) (lf 3227913) (lf 3227913))) (node (node (lf 1843345) (lf 837769595913191478) (lf 1843345) (lf 1843345)) (node (lf 12953575601) (lf 1008906379606097974) (lf 12953575601) (lf 12953575601)) (node (lf 7047258181) (lf 7010501415318493364236) (lf 7047258181) (lf 7047258181)) (node (lf 3473749) (lf 1071971067906097212) (lf 3473749) (lf 3473749)))) (node (node (node (lf 872488965) (lf 954870333587488792) (lf 872488965) (lf 872488965)) (node (lf 2885984269) (lf 819738702581776408) (lf 2885984269) (lf 2885984269)) (node (lf 130306155323595) (lf 9372062992111659581512) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129856946257) (lf 101165002358804) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 13758472331) (lf 1144021519950659638) (lf 13758472331) (lf 13758472331)) (node (lf 4094058517) (lf 7084387480700872769566) (lf 4094058517) (lf 4094058517)) (node (lf 1744981) (lf 122606687060006) (lf 1744981) (lf 1744981)) (node (lf 2056315) (lf 140748628918310) (lf 2056315) (lf 2056315))) (node (node (lf 1261056275853262868) (lf 1144050657881211000) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 4362575931) (lf 1144019866924613678) (lf 4362575931) (lf 4362575931)) (node (lf 1826971) (lf 738665109706276872) (lf 1826971) (lf 1826971)) (node (lf 3359007) (lf 8707800048277673082928) (lf 3359007) (lf 3359007))) (node (node (lf 1026913085091496068) (lf 1144016569598197818) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 97926681079912863791333380) (lf 8265042167208377647162) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927719) (lf 8707628891700623392780) (lf 7449927719) (lf 7449927719)) (node (lf 3309929) (lf 1153035866970128452) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13221798021) (lf 837759151492251678) (lf 13221798021) (lf 13221798021)) (node (lf 26941189349415) (lf 8265006119719660945432) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364644900102929465414) (lf 9371954912317672259668) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16443662515) (lf 7674611236765148987428) (lf 16443662515) (lf 16443662515))) (node (node (lf 927828394321764486) (lf 900825489529700416) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11437512784544503480342) (lf 9150485867354883948574) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 581655) (lf 950363986791481392) (lf 581655) (lf 581655)) (node (lf 17181917420) (lf 101166478753834) (lf 17181917420) (lf 17181917420))) (node (node (lf 1532059) (lf 86871082647582) (lf 1532059) (lf 1532059)) (node (lf 34638576148511) (lf 1117009263874179118) (lf 34638576148511) (lf 34638576148511)) (node (lf 1827023) (lf 7231916385199915925512) (lf 1827023) (lf 1827023)) (node (lf 3408183) (lf 1153025970157371442) (lf 3408183) (lf 3408183))) (node (node (lf 26940786663461) (lf 927853683088670796) (lf 26940786663461) (lf 26940786663461)) (node (lf 15503794375) (lf 9371954898024021098554) (lf 15503794375) (lf 15503794375)) (node (lf 62129453998121) (lf 101164465487884) (lf 62129453998121) (lf 62129453998121)) (lf 3473785))) (node (node (node (lf 40134926082057) (lf 1116999920575774750) (lf 40134926082057) (lf 40134926082057)) (node (lf 91277957943850287122169894) (lf 8265069170114444247064) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8781650092016033906830) (lf 122604942229516) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147447) (lf 801730897652367396) (lf 8121147447) (lf 8121147447))) (node (node (lf 14026940553) (lf 927851487487967304) (lf 14026940553) (lf 14026940553)) (node (lf 106115288719513) (lf 837761893560336424) (lf 106115288719513) (lf 106115288719513)) (node (lf 2023575) (lf 116012436029500) (lf 2023575) (lf 2023575)) (node (lf 9408965512754617893054) (lf 7674728333653995716650) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 86441664369572064459407374) (lf 954855489643642920) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140200551833759) (lf 7822284278442500816950) (lf 140200551833759) (lf 140200551833759)) (node (lf 1990885) (lf 9002947931467330224136) (lf 1990885) (lf 1990885)) (node (lf 3195205) (lf 140751448506448) (lf 3195205) (lf 3195205))) (node (node (lf 97318121824393) (lf 1117015862554853472) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107132035271) (lf 7822347334334842257472) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449960491) (lf 8560226075896518934540) (lf 7449960491) (lf 7449960491)) (lf 107212988088350)))) (node (node (node (node (lf 1597573) (lf 878288798956634136) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 918817891967942680) (lf 1400875) (lf 1400875)) (node (lf 8634004080183119200394) (lf 927851481917931592) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856700463) (lf 1153011674492731412) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10403029131) (lf 837769597188259894) (lf 10403029131) (lf 10403029131)) (node (lf 105564995911824) (lf 900806791724908574) (lf 105564995911824) (lf 105564995911824)) (node (lf 123709085556881) (lf 950356289404665892) (lf 123709085556881) (lf 123709085556881)) (node (lf 136905775456441) (lf 1153035864822644772) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3691192343) (lf 116559172206676) (lf 3691192343) (lf 3691192343)) (node (lf 94905178124558541550665754) (lf 900822184887795758) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564270233) (lf 140753327775852) (lf 14564270233) (lf 14564270233)) (node (lf 3195149) (lf 855780690384879664) (lf 3195149) (lf 3195149))) (node (node (lf 1008911880251703440) (lf 954863186225037366) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 141300197695665) (lf 1144014369366868022) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906709733) (lf 8707601870102859120652) (lf 15906709733) (lf 15906709733)) (node (lf 3318163) (lf 140753058463804) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 1008913529116033048) (lf 2483134469) (lf 2483134469)) (node (lf 7315218445) (lf 7379535382582227583000) (lf 7315218445) (lf 7315218445)) (node (lf 130305886871693) (lf 954875278705459276) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856716849) (lf 140749837598740) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 918813498284261508) (lf 900827140340645946) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7852154901) (lf 837756399626174494) (lf 7852154901) (lf 7852154901)) (node (lf 102762974726248130400632852) (lf 116009885728810) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056427) (lf 792726996932493354) (lf 2056427) (lf 2056427))) (node (node (lf 12416393365) (lf 819738704729260056) (lf 12416393365) (lf 12416393365)) (node (lf 1564735) (lf 109958679560238) (lf 1564735) (lf 1564735)) (node (lf 2056395) (lf 9002749773083725561864) (lf 2056395) (lf 2056395)) (node (lf 3490079) (lf 1153051258790969392) (lf 3490079) (lf 3490079))) (node (node (lf 30239724216359) (lf 954868683783176256) (lf 30239724216359) (lf 30239724216359)) (node (lf 112713432342661) (lf 7600977394952135344186) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638257863) (lf 6567833600744187363340) (lf 15638257863) (lf 15638257863)) (node (lf 3342703) (lf 8707908152260916215888) (lf 3342703) (lf 3342703)))) (node (node (node (lf 2617319431) (lf 900809546275553310) (lf 2617319431) (lf 2617319431)) (node (lf 34637904994343) (lf 7527172385566955733016) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364644899552838074382) (lf 1144037459111051360) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2007157) (lf 9002776810074652622884) (lf 2007157) (lf 2007157))) (node (node (lf 97316511015053) (lf 927848738507571264) (lf 97316511015053) (lf 97316511015053)) (node (lf 105015777091735) (lf 9371864810638310735902) (lf 105015777091735) (lf 105015777091735)) (node (lf 1827033) (lf 140752455073840) (lf 1827033) (lf 1827033)) (node (lf 14093884496544902529118) (lf 140749837778986) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12550627475) (lf 900806796556959774) (lf 12550627475) (lf 12550627475)) (node (lf 69823216705567) (lf 1144037459110920238) (lf 69823216705567) (lf 69823216705567)) (node (lf 12986944728738600517712) (lf 801715504489578504) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3359035) (lf 129754720993340) (lf 3359035) (lf 3359035))) (node (node (lf 57727649128487) (lf 1117004867438575692) (lf 57727649128487) (lf 57727649128487)) (node (lf 15503777927) (lf 7527172407557188288576) (lf 15503777927) (lf 15503777927)) (node (lf 108807751488355205353373736) (lf 140749837533196) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3219847))) (node (node (node (lf 110510650499207) (lf 100066497314862) (lf 110510650499207) (lf 110510650499207)) (node (lf 3288719401) (lf 954846691403137048) (lf 3288719401) (lf 3288719401)) (node (lf 62127843434573) (lf 1062965519932293132) (lf 62127843434573) (lf 62127843434573)) (node (lf 16712130791) (lf 101166076100644) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013707411) (lf 1117002671837872200) (lf 12013707411) (lf 12013707411)) (node (lf 136901614297241) (lf 7084369471799921393704) (lf 136901614297241) (lf 136901614297241)) (node (lf 8120901717) (lf 129756532932668) (lf 8120901717) (lf 8120901717)) (node (lf 141304358969569) (lf 8781587021274110623786) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 12819095703) (lf 1144006673993547816) (lf 12819095703) (lf 12819095703)) (node (lf 1144019871287689374) (lf 9371810780636921724982) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1990887) (lf 639588116927201292) (lf 1990887) (lf 1990887)) (node (lf 3424585) (lf 140753864425588) (lf 3424585) (lf 3424585))) (node (node (lf 101716705222821) (lf 1144050654458658936) (lf 101716705222821) (lf 101716705222821)) (node (lf 128107668971721) (lf 8265096213702441074752) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906726059) (lf 1153051256375050252) (lf 15906726059) (lf 15906726059)) (lf 107214867136570)))) (node (node (node (node (lf 1597575) (lf 878304192119652376) (lf 1597575) (lf 1597575)) (node (lf 128654337392778) (lf 1116976278525034520) (lf 128654337392778) (lf 128654337392778)) (node (lf 59928820162573) (lf 954873079682203720) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203773452495) (lf 8707628896098669903892) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 13624270987) (lf 927848737836482614) (lf 13624270987) (lf 13624270987)) (node (lf 102816619585683) (lf 6863008537417445982238) (lf 102816619585683) (lf 102816619585683)) (node (lf 1008921229322190992) (lf 122606552842276) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 141303956185305) (lf 1153055656032239652) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12282175639) (lf 1144030866671910996) (lf 12282175639) (lf 12282175639)) (node (lf 138001528610987) (lf 102262098051118) (lf 138001528610987) (lf 138001528610987)) (node (lf 1007709) (lf 6493884492663606050824) (lf 1007709) (lf 1007709)) (node (lf 3244303) (lf 1062946276330930224) (lf 3244303) (lf 3244303))) (node (node (lf 1368227) (lf 1144014370574942262) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 7600923351756606799930) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 6494019602851450667020) (lf 16443613413) (lf 16443613413)) (node (lf 3473761) (lf 140753461166140) (lf 3473761) (lf 3473761)))) (node (node (node (lf 10000343173) (lf 1116999920173121560) (lf 10000343173) (lf 10000343173)) (node (lf 4094042125) (lf 8264979098121896673304) (lf 4094042125) (lf 4094042125)) (node (lf 130305886822541) (lf 9371954907919625748556) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129454063665) (lf 140747420958740) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 43433863667727) (lf 1008908577555300387) (lf 43433863667727) (lf 43433863667727)) (node (lf 7852040213) (lf 8265006123018195828766) (lf 7852040213) (lf 7852040213)) (node (lf 972894631594852500) (lf 1062965521945559082) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16846315707) (lf 8707655929791062081578) (lf 16846315707) (lf 16846315707))) (node (node (lf 7969822186296669536392) (lf 918817896531591192) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 69823350956091) (lf 954875276826345518) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510321749) (lf 6494019600652427411464) (lf 6510321749) (lf 6510321749)) (node (lf 3227943) (lf 1098979476094484530) (lf 3227943) (lf 3227943))) (node (node (lf 100616656707719) (lf 1144019868133081152) (lf 100616656707719) (lf 100616656707719)) (node (lf 117111747289221) (lf 8265069188806141919290) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781927) (lf 7231916387398939181068) (lf 16577781927) (lf 16577781927)) (node (lf 3457393) (lf 1153052362060709992) (lf 3457393) (lf 3457393)))) (node (node (node (lf 10134560903) (lf 927848736225869854) (lf 10134560903) (lf 10134560903)) (node (lf 61026184060943) (lf 900803495874592792) (lf 61026184060943) (lf 61026184060943)) (node (lf 131405666967695) (lf 122604673794056) (lf 131405666967695) (lf 131405666967695)) (node (lf 16712114405) (lf 7010555471708161441828) (lf 16712114405) (lf 16712114405))) (node (node (lf 114910844559503) (lf 1008913531800387648) (lf 114910844559503) (lf 114910844559503)) (node (lf 135802505322675) (lf 954849989938020382) (lf 135802505322675) (lf 135802505322675)) (node (lf 1728711) (lf 14966784060) (lf 1728711) (lf 1728711)) (node (lf 115457101795695841518534718) (lf 1044928579018129450) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10403094669) (lf 86871083188254) (lf 10403094669) (lf 10403094669)) (node (lf 69823216607263) (lf 7379535399074901999670) (lf 69823216607263) (lf 69823216607263)) (node (lf 1585320401457315920) (lf 882780298319200264) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3375425) (lf 936853188446388286) (lf 3375425) (lf 3375425))) (node (node (lf 57727112224777) (lf 113259362254926) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874309) (lf 900825486107148352) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835899561) (lf 1044912086343712780) (lf 136904835899561) (lf 136904835899561)) (lf 3408255))) (node (node (node (lf 92919001325701) (lf 107215269134382) (lf 92919001325701) (lf 92919001325701)) (node (lf 62125695688745) (lf 9150593950447406153752) (lf 62125695688745) (lf 62125695688745)) (node (lf 53331750395977) (lf 116008006680590) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114783975) (lf 140749837729828) (lf 17114783975) (lf 17114783975))) (node (node (lf 5704425491) (lf 1008918479804039244) (lf 5704425491) (lf 5704425491)) (node (lf 136901614182553) (lf 7822284270745919422504) (lf 136901614182553) (lf 136901614182553)) (node (lf 6510288921) (lf 17180549180) (lf 6510288921) (lf 6510288921)) (node (lf 17248821441) (lf 1153051258388316202) (lf 17248821441) (lf 17248821441))) (node (node (lf 1302673) (lf 109960827043886) (lf 1302673) (lf 1302673)) (node (lf 1441187619047702576) (lf 9150485880549023481910) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925315) (lf 828743704692031500) (lf 1925315) (lf 1925315)) (node (lf 3457357) (lf 1098982770468175932) (lf 3457357) (lf 3457357))) (node (node (lf 128105521160357) (lf 8264852997332330070040) (lf 128105521160357) (lf 128105521160357)) (node (lf 8560226109437932765320) (lf 1008911877164236864) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16846250155) (lf 747675607495917582) (lf 16846250155) (lf 16846250155)) (lf 112163273441356)))) (node (node (node (node (lf 1335443) (lf 900827138058944536) (lf 1335443) (lf 1335443)) (node (lf 4094042155) (lf 7379517368183718068248) (lf 4094042155) (lf 4094042155)) (node (lf 100344827885064449117683724) (lf 9150593976835685220424) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139654017663182) (lf 828760197903564820) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 1155085) (lf 100066497790006) (lf 1155085) (lf 1155085)) (node (lf 1089971177395601554) (lf 8264961087021922041886) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1745107) (lf 1062972118612672548) (lf 1745107) (lf 1745107)) (node (lf 9445854497302812229816) (lf 801731997163995174) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12282224791) (lf 1144037461594194016) (lf 12282224791) (lf 12282224791)) (node (lf 1126004372998078634) (lf 927847081589604398) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 614427) (lf 8707493781512778776584) (lf 614427) (lf 614427)) (node (lf 3424537) (lf 7674728336952530599984) (lf 3424537) (lf 3424537))) (node (node (lf 335909) (lf 954865385248292922) (lf 335909) (lf 335909)) (node (lf 1613893) (lf 9150449853951027707962) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 7010528436916257636364) (lf 16443547813) (lf 16443547813)) (node (lf 3309923) (lf 1153052359242137662) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11074117765) (lf 89620801241118) (lf 11074117765) (lf 11074117765)) (node (lf 7315365925) (lf 7379562404179991855128) (lf 7315365925) (lf 7315365925)) (node (lf 1062962225558880396) (lf 1008919573745631310) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13577312605488510795824) (lf 6567806592340562624548) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 113810124972175) (lf 102265521045562) (lf 113810124972175) (lf 113810124972175)) (node (lf 34638307680295) (lf 7600959365160463040542) (lf 34638307680295) (lf 34638307680295)) (node (lf 974937) (lf 116010826203184) (lf 974937) (lf 974937)) (node (lf 16846332141) (lf 828760199379959850) (lf 16846332141) (lf 16846332141))) (node (node (lf 3959676955) (lf 83572548304920) (lf 3959676955) (lf 3959676955)) (node (lf 35738356146207) (lf 954876376337989678) (lf 35738356146207) (lf 35738356146207)) (node (lf 778319) (lf 7674611221371986198536) (lf 778319) (lf 778319)) (node (lf 3391789) (lf 1071954575231516722) (lf 3391789) (lf 3391789))) (node (node (lf 1035920284480454790) (lf 1008916277358231624) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8412670170696942895236) (lf 9150539925943575281722) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66528037642343) (lf 9002803818478277361676) (lf 66528037642343) (lf 66528037642343)) (lf 3375481))) (node (node (node (lf 11208417415) (lf 1008913529518686238) (lf 11208417415) (lf 11208417415)) (node (lf 61027123585067) (lf 7822338305145354944536) (lf 61027123585067) (lf 61027123585067)) (node (lf 8781650092566125297862) (lf 1004396184787566604) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023543) (lf 8707655926492527198244) (lf 2023543) (lf 2023543))) (node (node (lf 11879456909) (lf 1116999922857476160) (lf 11879456909) (lf 11879456909)) (node (lf 9076626847213796245654) (lf 9150593953745941037086) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023647) (lf 130856850489454) (lf 2023647) (lf 2023647)) (node (lf 9445881521099734106334) (lf 140748897353770) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10551960965571011592206) (lf 837761899331797032) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 140200686117023) (lf 9150422830154240180278) (lf 140200686117023) (lf 140200686117023)) (node (lf 843877) (lf 1098953083654209544) (lf 843877) (lf 843877)) (node (lf 3506497) (lf 140750643200068) (lf 3506497) (lf 3506497))) (node (node (lf 101716168335525) (lf 116557897138260) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729796874249) (lf 7822338327135587500096) (lf 57729796874249) (lf 57729796874249)) (node (lf 1117020816129425576) (lf 140746884087820) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3539327))) (node (node (node (lf 6198790635083801870468) (lf 116559171977262) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7583834161) (lf 9372062965723380514840) (lf 7583834161) (lf 7583834161)) (node (lf 114912858317001) (lf 950352989795991572) (lf 114912858317001) (lf 114912858317001)) (node (lf 13872496543863466164312) (lf 1044925280483246116) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14295408787) (lf 954876383787122766) (lf 14295408787) (lf 14295408787)) (node (lf 1116998273120665752) (lf 837769590141796398) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 15101272277) (lf 950373883335802942) (lf 15101272277) (lf 15101272277)) (node (lf 3514795) (lf 101166881407024) (lf 3514795) (lf 3514795))) (node (node (lf 1253521) (lf 123154966773806) (lf 1253521) (lf 1253521)) (node (lf 175926223011888) (lf 8265096208204882935862) (lf 175926223011888) (lf 175926223011888)) (node (lf 8929278100447367282850) (lf 6493992581253686394892) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490127) (lf 1062957271447273532) (lf 3490127) (lf 3490127))) (node (node (lf 128104984289417) (lf 756688303369289752) (lf 128104984289417) (lf 128104984289417)) (node (lf 1663051) (lf 9372062987713613070400) (lf 1663051) (lf 1663051)) (node (lf 7584194637) (lf 101164599705614) (lf 7584194637) (lf 7584194637)) (lf 123156242235488))))) (node (node (node (node (node (lf 1138821) (lf 139648916652158) (lf 1138821) (lf 1138821)) (node (lf 8560118005452542083208) (lf 837753097467314200) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15772278987) (lf 9371864833728054919240) (lf 15772278987) (lf 15772278987)) (node (lf 62129856929839) (lf 828752501322055700) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 2885787659) (lf 13087146030) (lf 2885787659) (lf 2885787659)) (node (lf 11879645328) (lf 819741997224280094) (lf 11879645328) (lf 11879645328)) (node (lf 123709085573265) (lf 140752454844436) (lf 123709085573265) (lf 123709085573265)) (node (lf 1693419988130267224) (lf 1153025969217847332) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 954846693886673028) (lf 1144027568137027662) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638576115755) (lf 1008906378532012078) (lf 34638576115755) (lf 34638576115755)) (node (lf 16711950553) (lf 140751650029648) (lf 16711950553) (lf 16711950553)) (node (lf 3293449) (lf 1071957878195994672) (lf 3293449) (lf 3293449))) (node (node (lf 1843393) (lf 864791193677463606) (lf 1843393) (lf 1843393)) (node (lf 141300197744817) (lf 9150593966940080570422) (lf 141300197744817) (lf 141300197744817)) (node (lf 7047258149) (lf 7231862344203410636812) (lf 7047258149) (lf 7047258149)) (node (lf 3539285) (lf 140751447654460) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1409359877) (lf 1008889885857439768) (lf 1409359877) (lf 1409359877)) (node (lf 7315218469) (lf 9150404799263056248856) (lf 7315218469) (lf 7315218469)) (node (lf 114912724082829) (lf 8265069198701746569292) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856946225) (lf 936849887495585812) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9731940485) (lf 864793393975787578) (lf 9731940485) (lf 9731940485)) (node (lf 7852236851) (lf 7379535385880762466334) (lf 7852236851) (lf 7852236851)) (node (lf 64327135043605) (lf 1004399485335765034) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523833403) (lf 8781587019075087368230) (lf 8523833403) (lf 8523833403))) (node (node (lf 1261056275853262856) (lf 711652313672171544) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 4362575931) (lf 927851479636181038) (lf 4362575931) (lf 4362575931)) (node (lf 1728715) (lf 7231862342004387381256) (lf 1728715) (lf 1728715)) (node (lf 3408159) (lf 1153035865627951152) (lf 3408159) (lf 3408159))) (node (node (lf 1026913085091496068) (lf 900825488254632000) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 97926681115941660810297348) (lf 900822187572265018) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6912794663) (lf 8781415867995595816972) (lf 6912794663) (lf 6912794663)) (node (lf 3342697) (lf 8707908145663846449220) (lf 3342697) (lf 3342697)))) (node (node (node (lf 7231862348606289805445) (lf 878304192522305566) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 34637904994347) (lf 864774698855563288) (lf 34637904994347) (lf 34637904994347)) (node (lf 100948774286038799349235726) (lf 1144030862041284692) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577880243) (lf 8560054952304818077732) (lf 16577880243) (lf 16577880243))) (node (node (lf 927828394254614662) (lf 900827140743299136) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 105015777091763) (lf 9371846796239801221150) (lf 105015777091763) (lf 105015777091763)) (node (lf 974871) (lf 1062965522348212272) (lf 974871) (lf 974871)) (node (lf 16779215084) (lf 855785095679164458) (lf 16779215084) (lf 16779215084))) (node (node (lf 10671579283) (lf 819742003264143390) (lf 10671579283) (lf 10671579283)) (node (lf 69823216705591) (lf 1144030862041055278) (lf 69823216705591) (lf 69823216705591)) (node (lf 2089183) (lf 7674638242969750470664) (lf 2089183) (lf 2089183)) (node (lf 3424567) (lf 1153055656971763762) (lf 3424567) (lf 3424567))) (node (node (lf 22542605918217) (lf 954875280852942924) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512007) (lf 1116994970223247418) (lf 13490512007) (lf 13490512007)) (node (lf 66527500509225) (lf 1062950676525318156) (lf 66527500509225) (lf 66527500509225)) (lf 3506553))) (node (node (node (lf 9740061028098481635332) (lf 1144003926154002462) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 91277957943850287122169870) (lf 927825093638864920) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1712209) (lf 950367282910494732) (lf 1712209) (lf 1712209)) (node (lf 8523800631) (lf 7010564478907416199204) (lf 8523800631) (lf 8523800631))) (node (node (lf 114910844559497) (lf 954873085252239432) (lf 114910844559497) (lf 114910844559497)) (node (lf 136902151184567) (lf 864783491727212584) (lf 136902151184567) (lf 136902151184567)) (node (lf 9076798002143725928598) (lf 122609505796156) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17249067257) (lf 8560172049193664806954) (lf 17249067257) (lf 17249067257))) (node (node (lf 10671579287) (lf 1008898685172187176) (lf 10671579287) (lf 10671579287)) (node (lf 864796144299327646) (lf 8265006136212335362102) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1876163) (lf 8707908112678497615880) (lf 1876163) (lf 1876163)) (node (lf 3227973) (lf 1062977067757174888) (lf 3227973) (lf 3227973))) (node (node (lf 128104984289447) (lf 1144037460319125600) (lf 128104984289447) (lf 128104984289447)) (node (lf 128106595147913) (lf 8265069192104676802624) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040960235) (lf 8707800028486463782924) (lf 16040960235) (lf 16040960235)) (lf 13087408174)))) (node (node (node (node (lf 1138823) (lf 107212584632344) (lf 1138823) (lf 1138823)) (node (lf 3959808043) (lf 954846689523777560) (lf 3959808043) (lf 3959808043)) (node (lf 1679437) (lf 9150512912042392404040) (lf 1679437) (lf 1679437)) (node (lf 69826438094895) (lf 6494019607249497178132) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 11476770955) (lf 864791194952532022) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 954849988058660894) (lf 1466419) (lf 1466419)) (node (lf 123709085524113) (lf 1004399484933111844) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303956283625) (lf 8707908128071660404772) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3691241495) (lf 116561319690324) (lf 3691241495) (lf 3691241495)) (node (lf 94905178124558541550600218) (lf 918836583665713198) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16711884953) (lf 140753327874156) (lf 16711884953) (lf 16711884953)) (node (lf 3244301) (lf 882802288551755824) (lf 3244301) (lf 3244301))) (node (node (lf 319523) (lf 1008906381753581622) (lf 319523) (lf 319523)) (node (lf 17248559289) (lf 9372062982216054931510) (lf 17248559289) (lf 17248559289)) (node (lf 16443580645) (lf 8781388846397831544844) (lf 16443580645) (lf 16443580645)) (node (lf 3375457) (lf 1071986461069115452) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630618117) (lf 89620399128600) (lf 4630618117) (lf 4630618117)) (node (lf 4094042149) (lf 7527109335172172431384) (lf 4094042149) (lf 4094042149)) (node (lf 130306155323589) (lf 9150539935839179931724) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129722695761) (lf 855765297222090772) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1171471) (lf 918841538850160698) (lf 1171471) (lf 1171471)) (node (lf 4093943829) (lf 9150422816960100646942) (lf 4093943829) (lf 4093943829)) (node (lf 134704738771093) (lf 122606955495466) (lf 134704738771093) (lf 134704738771093)) (node (lf 2056379) (lf 7010555475006696325162) (lf 2056379) (lf 2056379))) (node (node (lf 14563877013) (lf 837753103238774808) (lf 14563877013) (lf 14563877013)) (node (lf 35738356244535) (lf 1117002666804314158) (lf 35738356244535) (lf 35738356244535)) (node (lf 1663131) (lf 6272640657369000624136) (lf 1663131) (lf 1663131)) (node (lf 3522847) (lf 101167015624754) (lf 3522847) (lf 3522847))) (node (node (lf 88858040197222780681601030) (lf 1008911879311720512) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125908377215173) (lf 7822338323837052616762) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257831) (lf 828759097855049740) (lf 15638257831) (lf 15638257831)) (node (lf 3375473) (lf 8781695128555888640080) (lf 3375473) (lf 3375473)))) (node (node (node (lf 2617368583) (lf 900827138461597726) (lf 2617368583) (lf 2617368583)) (node (lf 26941189316623) (lf 7600959361861928157208) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405666967755) (lf 9372063005305799114848) (lf 131405666967755) (lf 131405666967755)) (node (lf 8121131093) (lf 1153014974101405732) (lf 8121131093) (lf 8121131093))) (node (node (lf 114908697059469) (lf 954868685058244672) (lf 114908697059469) (lf 114908697059469)) (node (lf 135802505339063) (lf 8265069173412979130398) (lf 135802505339063) (lf 135802505339063)) (node (lf 1777863) (lf 116010422599730) (lf 1777863) (lf 1777863)) (node (lf 14093884496544902398014) (lf 855777391849996330) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12550627467) (lf 918821195066474526) (lf 12550627467) (lf 12550627467)) (node (lf 34638307647519) (lf 139646433361966) (lf 34638307647519) (lf 34638307647519)) (node (lf 12986944728738600517712) (lf 7674647250169005228040) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391803) (lf 130854232637500) (lf 3391803) (lf 3391803))) (node (node (lf 57727112241161) (lf 1144026465202847820) (lf 57727112241161) (lf 57727112241161)) (node (lf 8486430125394151096454) (lf 7600959383852160712768) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835915977) (lf 855760899175579660) (lf 136904835915977) (lf 136904835915977)) (lf 3416479))) (node (node (node (lf 92919001325703) (lf 102265520603182) (lf 92919001325703) (lf 92919001325703)) (node (lf 4362477615) (lf 9150539907251877609496) (lf 4362477615) (lf 4362477615)) (node (lf 53331750412361) (lf 1062972117002059788) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712130743) (lf 936849888569327652) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013756563) (lf 1144024269602144328) (lf 12013756563) (lf 12013756563)) (node (lf 106115288604825) (lf 7084387486198430908456) (lf 106115288604825) (lf 106115288604825)) (node (lf 5973385241) (lf 129757338239036) (lf 5973385241) (lf 5973385241)) (node (lf 141304358969537) (lf 1153035865225297962) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 12819095695) (lf 100065222246446) (lf 12819095695) (lf 12819095695)) (node (lf 1144019871287656606) (lf 7600959378354602573878) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1892547) (lf 8707502790911056789516) (lf 1892547) (lf 1892547)) (node (lf 3457353) (lf 882809985133166652) (lf 3457353) (lf 3457353))) (node (node (lf 97318121808009) (lf 6715326495137909162008) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107668906121) (lf 954868681635692608) (lf 128107668906121) (lf 128107668906121)) (node (lf 16846282987) (lf 1153052355886694412) (lf 16846282987) (lf 16846282987)) (lf 105564056191040)))) (node (node (node (node (lf 1204363) (lf 864780748853870616) (lf 1204363) (lf 1204363)) (node (lf 1053944578863022218) (lf 1143997876691910680) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59928551661581) (lf 9150539933640156676168) (lf 59928551661581) (lf 59928551661581)) (node (lf 1144045712696983758) (lf 828759098391920660) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 11476885643) (lf 954863187500105782) (lf 11476885643) (lf 11476885643)) (node (lf 133603213631667) (lf 7084369466302363254814) (lf 133603213631667) (lf 133603213631667)) (node (lf 1008921229322158224) (lf 950373881590972452) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 141303956185273) (lf 765703200144965670) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10671546515) (lf 123158389456992) (lf 10671546515) (lf 10671546515)) (node (lf 102816351084699) (lf 1144016568389681198) (lf 102816351084699) (lf 102816351084699)) (node (lf 761883) (lf 630578718649188360) (lf 761883) (lf 761883)) (node (lf 3293455) (lf 1071953475719888944) (lf 3293455) (lf 3293455))) (node (node (lf 1400995) (lf 864793392700719162) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 7822284280641524072506) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 6567806579146423091212) (lf 15906676933) (lf 15906676933)) (node (lf 3490145) (lf 140753863868476) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074084997) (lf 1144003925751349272) (lf 11074084997) (lf 11074084997)) (node (lf 7315365937) (lf 837753101091291160) (lf 7315365937) (lf 7315365937)) (node (lf 1062963875027697860) (lf 1144026463994773580) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 13577312605488510992464) (lf 1153025968144105492) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9961593105863866925062) (lf 1008908582051905594) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1387172460931465236) (lf 864777997390446622) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 1098997070630109332) (lf 1098994318964588586) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16846250171) (lf 8781442906086034505770) (lf 16846250171) (lf 16846250171))) (node (node (lf 1269787) (lf 927825095786348568) (lf 1269787) (lf 1269787)) (node (lf 35738356211759) (lf 1008918473160097838) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510321741) (lf 765686707470549000) (lf 6510321741) (lf 6510321741)) (node (lf 3309863) (lf 140749837844530) (lf 3309863) (lf 3309863))) (node (node (lf 127005875314855) (lf 918844284810657864) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670172896167502018) (lf 927843785336537146) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15503777959) (lf 7674638245168773726220) (lf 15503777959) (lf 15503777959)) (lf 3482023))) (node (node (node (lf 11208302727) (lf 954852741804097566) (lf 11208302727) (lf 11208302727)) (node (lf 34637770743847) (lf 9150485864056349065240) (lf 34637770743847) (lf 34637770743847)) (node (lf 131405532717255) (lf 1062965519663857672) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712114389) (lf 7231916400593078714404) (lf 16712114389) (lf 16712114389))) (node (node (lf 9731940489) (lf 105564055928896) (lf 9731940489) (lf 9731940489)) (node (lf 7010591510958326464662) (lf 9150539910550412492830) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2023635) (lf 104465953349694) (lf 2023635) (lf 2023635)) (node (lf 141304358953151) (lf 1062942977796046890) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1220749) (lf 1116979578671136798) (lf 1220749) (lf 1220749)) (node (lf 106115691405495) (lf 7822257256844736544822) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101272273) (lf 936823494652952584) (lf 15101272273) (lf 15101272273)) (node (lf 3408193) (lf 1062953978012991550) (lf 3408193) (lf 3408193))) (node (node (lf 57727649128457) (lf 1117005966950203470) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535120437257) (lf 9150485886046581620800) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108474212521) (lf 1062926485121630220) (lf 128108474212521) (lf 128108474212521)) (lf 3441023))) (node (node (node (lf 110511187435657) (lf 109964249595950) (lf 110511187435657) (lf 110511187435657)) (node (lf 62126769446959) (lf 9371954879332323426328) (lf 62126769446959) (lf 62126769446959)) (node (lf 62127843418185) (lf 122605076447246) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114783927) (lf 855774093315112996) (lf 17114783927) (lf 17114783927))) (node (node (lf 1677893637) (lf 112163273179212) (lf 1677893637) (lf 1677893637)) (node (lf 864792845495894168) (lf 8265006128515753967656) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 8120901705) (lf 17181597756) (lf 8120901705) (lf 8120901705)) (node (lf 1157564758855778496) (lf 1153052357899960362) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1581215) (lf 112159850332206) (lf 1581215) (lf 1581215)) (node (lf 175926223028284) (lf 9371846809433940754486) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925283) (lf 666609714691473420) (lf 1925283) (lf 1925283)) (node (lf 3359055) (lf 140750239547452) (lf 3359055) (lf 3359055))) (node (node (lf 128104447385737) (lf 711652311524687896) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262138234951729288) (lf 9371954901322555981888) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15772246187) (lf 765690006005432334) (lf 15772246187) (lf 15772246187)) (lf 113262785069134)))) (node (node (node (node (lf 1597587) (lf 918823944382414872) (lf 1597587) (lf 1597587)) (node (lf 3288686605) (lf 7527091320773662916632) (lf 3288686605) (lf 3288686605)) (node (lf 100344827939107644646129676) (lf 9371954905720602493000) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139654017630414) (lf 801722101559345172) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 1207006482449645572) (lf 107214598438966) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1089973376418857106) (lf 819742001116659742) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1728707) (lf 140751649669156) (lf 1728707) (lf 1728707)) (node (lf 9187586568371679461560) (lf 9002812839971183280166) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12282159239) (lf 1144037463741677664) (lf 12282159239) (lf 12282159239)) (node (lf 1126004372998078618) (lf 954868679756480558) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1007643) (lf 7674512142180183867400) (lf 1007643) (lf 1007643)) (node (lf 3473689) (lf 8560172052492199690288) (lf 3473689) (lf 3473689))) (node (node (lf 303109) (lf 1008908580776837178) (lf 303109) (lf 303109)) (node (lf 46734412161093) (lf 9371810782835944980538) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369543845) (lf 7231889365801174908940) (lf 15369543845) (lf 15369543845)) (node (lf 3178857) (lf 1153055657777070142) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13221601413) (lf 107212987285534) (lf 13221601413) (lf 13221601413)) (node (lf 7315169293) (lf 7527136356769936703512) (lf 7315169293) (lf 7315169293)) (node (lf 1062963875027648652) (lf 9371954909019137376334) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 13577312605488242360368) (lf 828755800930730020) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 711647915559436422) (lf 1116994973108994106) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 11437260579116744491030) (lf 7822320294045380313118) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 729111) (lf 122607895969840) (lf 729111) (lf 729111)) (node (lf 17248985325) (lf 801734196187250730) (lf 17248985325) (lf 17248985325))) (node (node (lf 1302683) (lf 1116976280136253464) (lf 1302683) (lf 1302683)) (node (lf 69823350956079) (lf 1144027563506122798) (lf 69823350956079) (lf 69823350956079)) (node (lf 1040479) (lf 8560054936911655288840) (lf 1040479) (lf 1040479)) (node (lf 3359023) (lf 1098976173398392882) (lf 3359023) (lf 3359023))) (node (node (lf 8486322021408760414342) (lf 109960827371592) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8412670172895966150788) (lf 9371900854828492554298) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642341) (lf 1153018271025725452) (lf 66528037642341) (lf 66528037642341)) (lf 3408249))) (node (node (node (lf 13356032135) (lf 89620801781790) (lf 13356032135) (lf 13356032135)) (node (lf 61026049810447) (lf 918817894384107544) (lf 61026049810447) (lf 61026049810447)) (node (lf 8191291231262545068174) (lf 950356287794053132) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8121147507) (lf 9002803831672416895012) (lf 8121147507) (lf 8121147507))) (node (node (lf 14026940557) (lf 1144019869408149568) (lf 14026940557) (lf 14026940557)) (node (lf 9076653869361651826838) (lf 9371954882630858309662) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826967) (lf 17181597880) (lf 1826967) (lf 1826967)) (node (lf 9445881521099733975230) (lf 8707718980185845383210) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10551960982613777399830) (lf 864783497096069160) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 105015911309471) (lf 9371783759039157452854) (lf 105015911309471) (lf 105015911309471)) (node (lf 106994141370981130044981282) (lf 140746615652360) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522881) (lf 1044949475108126800) (lf 3522881) (lf 3522881))) (node (node (lf 92919941079177) (lf 1117009265485086804) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135754527527676485877828) (lf 8265060184905422045248) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1049465172316979368) (lf 1153025967607234572) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 89620399390744))) (node (node (node (lf 7379382255801213173892) (lf 116561319460910) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 62126769446953) (lf 756691601904173086) (lf 62126769446953) (lf 62126769446953)) (node (lf 123709085573325) (lf 950357387842568212) (lf 123709085573325) (lf 123709085573325)) (node (lf 1693419988264583272) (lf 1062939679261163556) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10268876933) (lf 1008919579315667022) (lf 10268876933) (lf 10268876933)) (node (lf 1531963) (lf 864791188308672558) (lf 1531963) (lf 1531963)) (node (lf 14564368585) (lf 950373883738456132) (lf 14564368585) (lf 14564368585)) (node (lf 3547567) (lf 855785096081817648) (lf 3547567) (lf 3547567))) (node (node (lf 1581209) (lf 9664593966) (lf 1581209) (lf 1581209)) (node (lf 106115691389105) (lf 954863184077553718) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876069) (lf 6567779557548658819084) (lf 1876069) (lf 1876069)) (node (lf 3539279) (lf 140750642249788) (lf 3539279) (lf 3539279))) (node (node (lf 128105521160329) (lf 6862945483724127797272) (lf 128105521160329) (lf 128105521160329)) (node (lf 5302231115) (lf 7600977402648716738632) (lf 5302231115) (lf 5302231115)) (node (lf 15906726093) (lf 1062927584633257998) (lf 15906726093) (lf 15906726093)) (lf 123158389719136))))) (node (node (node (node (node (lf 1204357) (lf 139651064135806) (lf 1204357) (lf 1204357)) (node (lf 8560118009301034123400) (lf 864774695634190360) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 13893197963) (lf 7822347338732888768584) (lf 13893197963) (lf 13893197963)) (node (lf 69826572574799) (lf 738671706776043540) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 2885804043) (lf 136352529055790) (lf 2885804043) (lf 2885804043)) (node (lf 12886352016) (lf 837756396002197534) (lf 12886352016) (lf 12886352016)) (node (lf 123709085556937) (lf 950352990869733412) (lf 123709085556937) (lf 123709085556937)) (node (lf 136905775554793) (lf 8707745998485074772004) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1237015) (lf 1008922875703066708) (lf 1237015) (lf 1237015)) (node (lf 94902964506261946789871642) (lf 100063074762798) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 15101272217) (lf 140752455336016) (lf 15101272217) (lf 15101272217)) (node (lf 3326217) (lf 1098979475960266800) (lf 3326217) (lf 3326217))) (node (node (lf 15100747921) (lf 900819990696493110) (lf 15100747921) (lf 15100747921)) (node (lf 17248559295) (lf 9371954895824997842998) (lf 17248559295) (lf 17248559295)) (node (lf 7315693637) (lf 7674584201973245181964) (lf 7315693637) (lf 7315693637)) (node (lf 3424599) (lf 1062977062656868412) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483101701) (lf 1008895936929988632) (lf 2483101701) (lf 2483101701)) (node (lf 4093992973) (lf 9371765728147973521432) (lf 4093992973) (lf 4093992973)) (node (lf 130305886871749) (lf 927853680941187148) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856913489) (lf 1062950677062189076) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 13758505101) (lf 878307492936286266) (lf 13758505101) (lf 13758505101)) (node (lf 3422855189) (lf 7822257243650597011486) (lf 3422855189) (lf 3422855189)) (node (lf 102762974726248130400632900) (lf 950357389318963242) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2089211) (lf 6567833617236861780010) (lf 2089211) (lf 2089211))) (node (node (lf 101715094462601) (lf 756688309945958424) (lf 101715094462601) (lf 101715094462601)) (node (lf 499771) (lf 954873077803057198) (lf 499771) (lf 499771)) (node (lf 2056403) (lf 7674584199774221926408) (lf 2056403) (lf 2056403)) (node (lf 3440927) (lf 8707908134668730171440) (lf 3440927) (lf 3440927))) (node (node (lf 125355399856260) (lf 918839886764146752) (lf 125355399856260) (lf 125355399856260)) (node (lf 117111747322053) (lf 9150485882748046737466) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040927463) (lf 9002776796880513089548) (lf 16040927463) (lf 16040927463)) (node (lf 3162479) (lf 1153049061109858372) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1105927) (lf 864780749256523806) (lf 1105927) (lf 1105927)) (node (lf 26941189349391) (lf 9150449835259330035736) (lf 26941189349391) (lf 26941189349391)) (node (lf 100949364644900102929465358) (lf 9372062998708729348180) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846315699) (lf 8707628904894762926116) (lf 16846315699) (lf 16846315699))) (node (node (lf 79724190736521) (lf 918839888039215168) (lf 79724190736521) (lf 79724190736521)) (node (lf 101717107957911) (lf 7600977379558972555294) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038938879508502) (lf 1062972119417978928) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17181868268) (lf 1062950678538584106) (lf 17181868268) (lf 17181868268))) (node (node (lf 10671579275) (lf 837756401773658142) (lf 10671579275) (lf 10671579275)) (node (lf 34638576082975) (lf 123152819290158) (lf 34638576082975) (lf 34638576082975)) (node (lf 1826975) (lf 8560081958509419560968) (lf 1826975) (lf 1826975)) (node (lf 3506487) (lf 104465953177660) (lf 3506487) (lf 3506487))) (node (node (lf 57727112241189) (lf 1008918476381487180) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503843527) (lf 1144016568390123578) (lf 15503843527) (lf 15503843527)) (node (lf 108807456308923179341512744) (lf 1071957875780075532) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3539321))) (node (node (node (lf 9740205152082650513412) (lf 1144021518340046878) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 91277957943850287122137102) (lf 9150512885654113337368) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535523156041) (lf 950373879980359692) (lf 44535523156041) (lf 44535523156041)) (node (lf 16712130803) (lf 9002812838871671652388) (lf 16712130803) (lf 16712130803))) (node (node (lf 14027202705) (lf 1008916280780783688) (lf 14027202705) (lf 14027202705)) (node (lf 101717107875993) (lf 1008898681950552104) (lf 101717107875993) (lf 101717107875993)) (node (lf 6510288981) (lf 127557509644348) (lf 6510288981) (lf 6510288981)) (node (lf 17249067233) (lf 8560226092389193351210) (lf 17249067233) (lf 17249067233))) (node (node (lf 12819095707) (lf 92368641327144) (lf 12819095707) (lf 12819095707)) (node (lf 1144019871287689398) (lf 864791191529979958) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1876131) (lf 6051171644292049518604) (lf 1876131) (lf 1876131)) (node (lf 3293509) (lf 1099008063799459948) (lf 3293509) (lf 3293509))) (node (node (lf 128105521160359) (lf 136349106503792) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107132035269) (lf 927847083871420480) (lf 128107132035269) (lf 128107132035269)) (node (lf 16846266603) (lf 8707908114877520871436) (lf 16846266603) (lf 16846266603)) (lf 107214598701110)))) (node (node (node (node (lf 1204359) (lf 878301993096364056) (lf 1204359) (lf 1204359)) (node (lf 102266058326154) (lf 1008889885857529880) (lf 102266058326154) (lf 102266058326154)) (node (lf 59928820162629) (lf 9371873840927309676616) (lf 59928820162629) (lf 59928820162629)) (node (lf 110620845065368920025317422) (lf 828755799856988180) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 13624254603) (lf 878307492667850806) (lf 13624254603) (lf 13624254603)) (node (lf 3959873587) (lf 1008893184392413214) (lf 3959873587) (lf 3959873587)) (node (lf 1008921229322191048) (lf 950357388916310052) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 141303956283577) (lf 9003074047650059616292) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10268893331) (lf 1117009266760155220) (lf 10268893331) (lf 10268893331)) (node (lf 105015911276715) (lf 954865381221548078) (lf 105015911276715) (lf 105015911276715)) (node (lf 9150593986187708924056) (lf 140753462091886) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3162383) (lf 936845484885508144) (lf 3162383) (lf 3162383))) (node (node (lf 352291) (lf 100065222721590) (lf 352291) (lf 352291)) (node (lf 17248559281) (lf 7379562422871689527354) (lf 17248559281) (lf 17248559281)) (node (lf 15638241477) (lf 1153011673955860492) (lf 15638241477) (lf 15638241477)) (node (lf 3408225) (lf 1099008059235991612) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630814725) (lf 107212585173016) (lf 4630814725) (lf 4630814725)) (node (lf 3288637453) (lf 7600896311467144855576) (lf 3288637453) (lf 3288637453)) (node (lf 114912724033677) (lf 9371900864724097204300) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129722695729) (lf 1062930883168141332) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 25840603750411) (lf 927848738104918074) (lf 25840603750411) (lf 25840603750411)) (node (lf 7852236837) (lf 9371783745845017919518) (lf 7852236837) (lf 7852236837)) (node (lf 134704470204565) (lf 950373881993625642) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114816755) (lf 7231916403891613597738) (lf 17114816755) (lf 17114816755))) (node (node (lf 12416393353) (lf 864774701003046936) (lf 12416393353) (lf 12416393353)) (node (lf 35738356244527) (lf 1144024264971190318) (lf 35738356244527) (lf 35738356244527)) (node (lf 2056347) (lf 6494001586253917896712) (lf 2056347) (lf 2056347)) (node (lf 3162407) (lf 936849889508851762) (lf 3162407) (lf 3162407))) (node (node (lf 88859811084653856798556166) (lf 105562780860480) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117111478853765) (lf 918836586081779770) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911047) (lf 792710504258076684) (lf 16040911047) (lf 16040911047)) (node (lf 3408241) (lf 1153049061915164752) (lf 3408241) (lf 3408241)))) (node (node (node (lf 4765048839) (lf 918823944785068062) (lf 4765048839) (lf 4765048839)) (node (lf 61026184060967) (lf 7822320290746845429784) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912858300559) (lf 1144050653250650224) (lf 114912858300559) (lf 114912858300559)) (node (lf 16712114419) (lf 828759099465662500) (lf 16712114419) (lf 16712114419))) (node (node (lf 11879456911) (lf 954870336271843392) (lf 11879456911) (lf 11879456911)) (node (lf 105015642841255) (lf 927828392173748254) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023641) (lf 950373882530496562) (lf 2023641) (lf 2023641)) (node (lf 14093884496544365527102) (lf 882798990016872490) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1269909) (lf 954849992085504030) (lf 1269909) (lf 1269909)) (node (lf 69823216672815) (lf 1144050653250650158) (lf 69823216672815) (lf 69823216672815)) (node (lf 1585320401457348696) (lf 9002812823478508863496) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3506491) (lf 134152767569980) (lf 3506491) (lf 3506491))) (node (node (lf 26940786647049) (lf 954876380364570702) (lf 26940786647049) (lf 26940786647049)) (node (lf 1646665) (lf 7822320312737077985344) (lf 1646665) (lf 1646665)) (node (lf 136904835915945) (lf 882782497342455820) (lf 136904835915945) (lf 136904835915945)) (lf 3359103))) (node (node (node (lf 110512261111943) (lf 107214866432046) (lf 110512261111943) (lf 110512261111943)) (node (lf 7583703087) (lf 9371900836136794882072) (lf 7583703087) (lf 7583703087)) (node (lf 62127843434569) (lf 140751649472524) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114783987) (lf 1062950678135930916) (lf 17114783987) (lf 17114783987))) (node (node (lf 7748434236364146507923) (lf 927853686511222860) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184553) (lf 8264979106917989695528) (lf 136902151184553) (lf 136902151184553)) (node (lf 6510288969) (lf 130856849883196) (lf 6510288969) (lf 6510288969)) (node (lf 17249018081) (lf 8707908131370195288106) (lf 17249018081) (lf 17249018081))) (node (node (lf 8191210140077751713934) (lf 102264245534766) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1581121) (lf 8265042165009354391606) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 6272559594774731063308) (lf 1892515) (lf 1892515)) (node (lf 3375437) (lf 1062953972912341052) (lf 3375437) (lf 3375437))) (node (node (lf 128104984289445) (lf 7379409281792660979736) (lf 128104984289445) (lf 128104984289445)) (node (lf 8560262142083443769540) (lf 9150539929242110165056) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040943819) (lf 738668408241160206) (lf 16040943819) (lf 16040943819)) (lf 107215269789760)))) (node (node (node (node (lf 1335435) (lf 878307490654584856) (lf 1335435) (lf 1335435)) (node (lf 1053944578863022218) (lf 6863008534118911098904) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100344827939109294114947140) (lf 9371900862525073948744) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139654017663206) (lf 792714902304587796) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 13624500363) (lf 1008906383028650038) (lf 13624500363) (lf 13624500363)) (node (lf 837769598262853778) (lf 7379517371482252951582) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1008921229187940496) (lf 1004417077119418404) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 9445854497302812360920) (lf 828759099599880230) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12282159251) (lf 1117015863829921888) (lf 12282159251) (lf 12282159251)) (node (lf 138001260109995) (lf 900825483422728238) (lf 138001260109995) (lf 138001260109995)) (node (lf 680011) (lf 7231754255613330292744) (lf 680011) (lf 680011)) (node (lf 3375385) (lf 1098975073886765104) (lf 3375385) (lf 3375385))) (node (node (lf 1466531) (lf 900822189719748666) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 8265006138411358617658) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 828755799320117260) (lf 15906676901) (lf 15906676901)) (node (lf 3514795) (lf 8781587032269226901566) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221568645) (lf 1144021517937393688) (lf 13221568645) (lf 13221568645)) (node (lf 7315267597) (lf 9150422813661565763608) (lf 7315267597) (lf 7315267597)) (node (lf 936861435992506508) (lf 9372062994310682837068) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13577312605488510992432) (lf 747687702123823140) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 113809185431691) (lf 1008908577555374138) (lf 113809185431691) (lf 113809185431691)) (node (lf 1387172460260261908) (lf 9371810767442782191646) (lf 1387172460260261908) (lf 1387172460260261908)) (node (lf 1098995421161226388) (lf 140751649718314) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17249034485) (lf 9002803834970951778346) (lf 17249034485) (lf 17249034485))) (node (node (lf 2080595987) (lf 954846693550620696) (lf 2080595987) (lf 2080595987)) (node (lf 35738356211743) (lf 112157702848558) (lf 35738356211743) (lf 35738356211743)) (node (lf 6241820749) (lf 7010528434717234380808) (lf 6241820749) (lf 6241820749)) (node (lf 3326247) (lf 855781789896507442) (lf 3326247) (lf 3326247))) (node (node (lf 127005875298439) (lf 927851484065415240) (lf 127005875298439) (lf 127005875298439)) (node (lf 7822338331541218279556) (lf 8265096210403906191418) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9076870068535266164902) (lf 8560081960708442816524) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506545))) (node (node (node (lf 11208351879) (lf 954870333990141982) (lf 11208351879) (lf 11208351879)) (node (lf 25841409253391) (lf 9371846792941266337816) (lf 25841409253391) (lf 25841409253391)) (node (lf 113813078204559) (lf 950349690724188172) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443547861) (lf 7674638258362913259556) (lf 16443547861) (lf 16443547861))) (node (node (lf 97316510998665) (lf 107215269527616) (lf 97316510998665) (lf 97316510998665)) (node (lf 9076653869361651925158) (lf 9371900839435329765406) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728663) (lf 116011228921918) (lf 1728663) (lf 1728663)) (node (lf 141304358887615) (lf 1071950177185005610) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10335977612) (lf 1144001176435408926) (lf 10335977612) (lf 10335977612)) (node (lf 140200686117051) (lf 8264979114614571089974) (lf 140200686117051) (lf 140200686117051)) (node (lf 17248821457) (lf 1044909887320457224) (lf 17248821457) (lf 17248821457)) (node (lf 3440961) (lf 1071961177267748926) (lf 3440961) (lf 3440961))) (node (node (lf 10920940892388331929636) (lf 1144027564714475598) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 48933166948361) (lf 9371846814931498893376) (lf 48933166948361) (lf 48933166948361)) (node (lf 136904835670185) (lf 1071933684510588940) (lf 136904835670185) (lf 136904835670185)) (lf 3473791))) (node (node (node (lf 110512261177481) (lf 112163272884270) (lf 110512261177481) (lf 110512261177481)) (node (lf 4362477609) (lf 1116976278525575192) (lf 4362477609) (lf 4362477609)) (node (lf 62128917192781) (lf 1071979316391034894) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577781943) (lf 882795691481989156) (lf 16577781943) (lf 16577781943))) (node (node (lf 5704458261) (lf 1117004870861127756) (lf 5704458261) (lf 5704458261)) (node (lf 1116998273120780456) (lf 864783494948585512) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 5973286937) (lf 17180647484) (lf 5973286937) (lf 5973286937)) (node (lf 3252619) (lf 828760199782613040) (lf 3252619) (lf 3252619))) (node (node (lf 1843359) (lf 113259361976366) (lf 1843359) (lf 1843359)) (node (lf 1441187619047702576) (lf 918834387058524214) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990851) (lf 8707529812508821061644) (lf 1990851) (lf 1990851)) (node (lf 3440975) (lf 936856480001851452) (lf 3440975) (lf 3440975))) (node (node (lf 101716705222793) (lf 9150296712871999160344) (lf 101716705222793) (lf 101716705222793)) (node (lf 8560262142083443769480) (lf 1116998268758130752) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1941613) (lf 792711603769704462) (lf 1941613) (lf 1941613)) (lf 116559172468820)))) (node (node (node (node (lf 7158066364012550996100) (lf 918841536568459288) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7315267627) (lf 7822239225953552613400) (lf 7315267627) (lf 7315267627)) (node (lf 100344827939109294114897932) (lf 1117002666804641864) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1144045712696983758) (lf 9002812830075578630164) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 9731940491) (lf 1116992774085738550) (lf 9731940491) (lf 9731940491)) (node (lf 8929061901273685835922) (lf 9150404802561591132190) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1990867) (lf 140752454975524) (lf 1990867) (lf 1990867)) (node (lf 9445854497302006923448) (lf 1062940778772791334) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 6715326495144419672198) (lf 136352529055856) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1126004372998013082) (lf 1008911876090232878) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1827019) (lf 6493992579054663139336) (lf 1827019) (lf 1827019)) (node (lf 3490073) (lf 8707746005082144538672) (lf 3490073) (lf 3490073))) (node (node (lf 92370051022980) (lf 102264245977146) (lf 92370051022980) (lf 92370051022980)) (node (lf 55530505183301) (lf 7600959380553625829434) (lf 55530505183301) (lf 55530505183301)) (node (lf 7449944167) (lf 7674611223571009454092) (lf 7449944167) (lf 7449944167)) (node (lf 3211625) (lf 8560226106682844512324) (lf 3211625) (lf 3211625)))) (node (node (node (lf 11074183301) (lf 819744752982736926) (lf 11074183301) (lf 11074183301)) (node (lf 7315365901) (lf 7600923333064909127704) (lf 7315365901) (lf 7315365901)) (node (lf 1695823) (lf 1008922872280514644) (lf 1695823) (lf 1695823)) (node (lf 13577312604388730732592) (lf 765702100633337892) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 927820697673220230) (lf 1116999922454822970) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11437512784544503578662) (lf 8265042151815214858270) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 778263) (lf 116010288382000) (lf 778263) (lf 778263)) (node (lf 140754267570412) (lf 8707664936990316838954) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 1269907) (lf 1143997877900525592) (lf 1269907) (lf 1269907)) (node (lf 69823350956063) (lf 1008922871206674478) (lf 69823350956063) (lf 69823350956063)) (node (lf 778271) (lf 792708305234821128) (lf 778271) (lf 778271)) (node (lf 3391797) (lf 140749434224690) (lf 3391797) (lf 3391797))) (node (node (lf 1035927981061849222) (lf 1117002668415320136) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302198343) (lf 1008908578629353530) (lf 5302198343) (lf 5302198343)) (node (lf 66528037642313) (lf 828760197366693900) (lf 66528037642313) (lf 66528037642313)) (lf 3424633))) (node (node (node (lf 7305658333200028598407) (lf 107212987826206) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 34637770711055) (lf 9371864807339775852568) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781650092566125297806) (lf 1004399483322499084) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523817079) (lf 1153018272636338212) (lf 8523817079) (lf 8523817079))) (node (node (lf 114910844559501) (lf 1144021520621748288) (lf 114910844559501) (lf 114910844559501)) (node (lf 9076653868811560468630) (lf 1144001175227334686) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023623) (lf 116011630624828) (lf 2023623) (lf 2023623)) (node (lf 9445881521099197104318) (lf 8781505956480817807402) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10551960982613777399822) (lf 918826692624613416) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140200551866551) (lf 7379562420672666271798) (lf 140200551866551) (lf 140200551866551)) (node (lf 1892581) (lf 8707745983091911983112) (lf 1892581) (lf 1892581)) (node (lf 3547567) (lf 1062963873617641552) (lf 3547567) (lf 3547567))) (node (node (lf 128104447402149) (lf 1144030863249358932) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135754527527676485877768) (lf 918839884616663104) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1117020816129196200) (lf 7674728317161321299980) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 107212585435160))) (node (node (node (lf 7379454313395251101828) (lf 123156241842222) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 106114751733905) (lf 7084306415907579953182) (lf 106114751733905) (lf 106114751733905)) (node (lf 114912858316945) (lf 116008409333780) (lf 114912858316945) (lf 114912858316945)) (node (lf 1693419988264583256) (lf 1071946878650122276) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14295441557) (lf 113262784806990) (lf 14295441557) (lf 14295441557)) (node (lf 34638710399027) (lf 900819985864507438) (lf 34638710399027) (lf 34638710399027)) (node (lf 16711885013) (lf 1062965523690389572) (lf 16711885013) (lf 16711885013)) (node (lf 3178761) (lf 936849889374634032) (lf 3178761) (lf 3178761))) (node (node (lf 1843353) (lf 136349106503726) (lf 1843353) (lf 1843353)) (node (lf 12953575609) (lf 9150539923744552026166) (lf 12953575609) (lf 12953575609)) (node (lf 7315726437) (lf 828752500785184780) (lf 7315726437) (lf 7315726437)) (node (lf 3375445) (lf 1044949469739221052) (lf 3375445) (lf 3375445))) (node (node (lf 6789194545579406164104) (lf 7084306412609045069848) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13893214411) (lf 8265060189303468556360) (lf 13893214411) (lf 13893214411)) (node (lf 15906676941) (lf 1071934784022216718) (lf 15906676941) (lf 15906676941)) (lf 13087408240))))))
set_option maxRecDepth 524288 in
private def p32721 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43f68498378a1f7147484350f9893603fc28084b4a1ef192c33f50f58c521a0a3afc5330c9a41da3aec75f0eb943ce7dd87950f2e1f14878c64d0cfd43be3eb87798f6a1de2876c6631f8543ae29c86630d4a0d14366908f0a9d3fd67fa831ea1d313d4873c5bf0d05427e29e8353213d152e27784790a95439624f8530a1c716b42ee50af893642ba870c6a90d81437e336869aa14b1d4c3ad87d10f2e1c8c3ca90a502b9437684281090f320574396c75f0e59436e1578e68a1b30b043a2c7c10e89435e09190d58f22434e3e0871aa1a319ac333857aa0e30dd4352813b0ea61f448385065a0ca0572867c6ad0d814336146831ca1971d4c3ad87d10f2e1c8c3ca815d0a2a153a840c3392102422a830d0610f9d43260858343218d426e29c813b0a9a1e343e88109068e426a84ed09d0e45431e2798539027642ac0ae50c588a61862848c49f0d5e1922395c72b21220dda861c25d1e2943062a286b106c21b8a85fc49b096942f61d384b0a177029c85cc47f216f0ffc21b50b587f610ea859c49b096142c63cb8794a15f03fc25a429781d60a5a856c6a70d8142ae7e98122a153042483d50a78b4e162c2ee50a5897a153a851c27506f1428635386dc9e6f0a3c79b509f8c121b3a84cc53d213142763e8878ca0e314f4838509b8e46057284cc54f0f1a1f44838c7230f9e41c2839c4ed093241ca3a4c75f0e91425e7dd909586ea424e3ca90918f2e1d6a3c0c49909da042407b81230e2e1c643e887cd0e461e040ae8515095541d63259074a11f1e34846c7d10f9d422e29e866506721b32844c78d1f75421e29e866506a21b32842c4f30a9d420e36690818f9e1f443a98374a0ff0f041fb507589da12642999074a0fb172c255507b8a7e0cc409d815ca0eb03dc83a5079851e0ad283bc49909ce41d625585cb1f7541ce25581230f021f3438c507182ba1314366506f8d6219a42a286ed06ae1b72836c5a70db541ae32786530af541a63cb872aa0cf1e543cb87c4a0cb0dd4831c72320c31f443a9505f89fa12ca82ec3a70965416e27c8124a0b302346a0472f80ce1cbc3e486fe8b6716d42d984e4a0af17c430b50558d62414e33a86dc81db15c42ba80ed053941463e2871f8f2e1c7a827c58b0bb541362c58600a09717ac0468214a093025429850478a121392822c5e72065410e2f58210a083162c2d681e50bb535360cb8d4ca07f16b40f28ff8a07b19b428485d70d3940ee0488212a07304ac0825037832e190c14d47678f161d9a81ac5630c0140ce2158530a0630f0c1fb4429885214c2817c3c5003d3f8627e84e48d4301047f046998d32133c35047a18f721e82385c7cb0e1540b63e887ba877b0e5421983bc9f6b06447da4721884e14c237ec6fd0e4140ae2958438834b06442c881a4a053165c813c191034940961ca83bca047169c2ee4ffb8b4e176a7fcc0570375358e2cd81a1832206826a8c1911ff135360758ffe9a3b1f2439747338b4e1a342ed46f78dee1cca0d3c1a71a9a35541528d630b3606446aa82a31f6a34720d3cd511a8a06447fd8d1d007e069c2cb8d61046a3552810c5e7203f17a4298501d873214c20dbc57b003e06dc2bd801f0cee402608e82dc9ff7402469d8ffb0322069c0028007203a0a742b88214a03b06440d3803b01e20c540ab501b8322166c32181a7000e0a6a804cd511a8a064410e8d190076069c2cb821f1ac1068e0ec81912036068c2af85612011406e0018005037615a410950198bd6084a80bc191000a069a80ac1430639404e0c881a6a0230e54021859d0771403e36b86f4a01b0e54021859d0775402e0c88591034135460c88d50a01306ec0068212a00f100c21c50059fba055a801c4fd0969400638687658f721d927ffc6430539067e0c8819e9ffb0644021859d03453fde2fa8097042935467fb8d1d1aa207ac0d08ffb8b36358c1588d549ff3166c321829d000e069a7fbc03f033e07ac6a84ff5812235062f88212831f063c0268257035d34de3e887229a63169c7e440c38b2a1afa060c0c1001a030a697c6430cb134b60cb813f02860a72125c04b0b4206ba122c2451a5a34cc1258d36848b350469882451a5d350612a82431a813fce26584c902823fc604b85309fdf197c3418fed86f21db63df87c10ead17863da876c8bbf17842af85de9fd7150423e83ff08b93f662a18fd89fd317c430c4fe78be6084a7b2cfe70c6618c47b24fe79e0218b47814fe58bda18527f1c32107f31ad4359857a87e70fe426683f29fc30e542578599077917be0c8859d034d17b62f785ed0a613f7e28581329fbb04fc0a0801e8b971e3c2e4c7cd0f01156e2e5855b0b911dee20384628df71bec3bd44bf898a12fc3664fdb8a860f041ff847b08b93f661e084609faf1ac436f4fd58a82121c2ac461d8d5a1b1210bc5f1042d186e30e85690c353f4e39187d10e2d3f4629f813b0d4a057c7e7c6cd1f9b1cac3cb87d88637083c10981430be617d42984319863614bc18c4fcb8b3e178c3074145822a05140b74fc98b1a17627e3c32306e93f162fe85ff0af53f0e14782c09f830e4c23c847707453efe27c867e9f7b0cdc7dc46238c4e188c7c34fbb8a72139c299854e9f7304340ae408b8116023c2984fb78aea15847dac03f034d3616075829a9a4b349401580271a2d34966c280231a49) (ReplayFast.packedGroup 6 0x1bec3db4115822a007a8e6c4f30745472e2cc83b8a21f443c25351c987fe116a8e3c60b0891471635283431f9d470e1fe8444a38315343c785c9214946fe2a685cb095546f62f68618a3771a9c36f51b78dce46da804c58f077106ce0d99008a1d71e6c87591b10736192c25b51b9821246722f7c0430bdd46be86991aea36f19d48dac6a70db946ce83383a28d031a0426083dca36316fc34251af8f220e8a8d6cd370f1a0e8a8b5c6ad063943ae3b5879b0b7e0f742608682a1971a9c36d50b587fa110a852c64d0955426e02083b8a0ef0fec20cc09b0831410e1ff845c9fa318241a786d08fa3108c29847cd8caa42ca3e5c66d0d391f2601980370965045e08b801e8a7714ec85a44b1893612c23e0c53921951efe29c90a48637065418d47b9827645aa3dac4f321351eae29990768f0314fc3c047a789e243aa3d2c03b0bdd1e5e1a58fd08f2b0ac43ca46cd8326410a2a9c1952085092e0e6824a82bf14fc0af41ad831a06b21d1c5390aa506be0c681ae87270e4c1d143a587260e92222c53b088912ae24c84aa894f126425345518a72154229ec53d0d99058e29f816282b714fc0ad41618a7e0582367c53d0d9d1b2e29e86ca8da714f4369444b8a76112a224c53b0891110e29d8442888f14ec22347898f2e1e22381c7b90e051d8e3e587628ee71ed43b944c78f82131a39cc7c10e711e6e3e087be8ee31f343b8473f8f9a1cfa39dc7cd0e751d2e3e8874a8e7b1f4439e47518ea21eaa3c5c7510f491da63a887688e2b1e2c38a47058f161c123c3c7c90f4d1c3e3e4870e8abb1e6c2ae44c78f0e131a3c4c789098d46ae32f912d8d4a04ec89651a98b4206c60c681b08a9714e42a551a7821a057629f815ca34b13cc2a6c5390a99468e00a829ca17b13f485e46d18a7a1b428d0c6631f7d3ef629f8fbca0db15148364297832e0a5a82fc49b20bd40ee0ca903aa07b0ba481e4ff983263fe282cc19520b1467e2cd8d2e9fff065c7ff4fe78b623fa27ebc1951fcd349e2a28fd68ef7150c3bd4217832a085a1dac39507690eee1ca83ba8c93127c32440ef894203ba0dec193037906fe0c981be841f065410745598a8215620ddc193037506e60c981b8896f126c25b44b3893612ca205c39908150ede1ca83b687730e541dc445d8a8611721e6c397079908460ca8210842b065410a4213832a084a22fc54308bd116e2a1845a88c3150c23044638a86118a371c5450dc51b6e2a286da8dbf151436f41a7834e349a14ec19705390a7e0cb829e8537065c14d4299832e0a626c2c1971b091b762a286dc8dc31514370512b86ba44aa89ec6a7227942463379090a0970654825503f832640fa7fbc1951fed3f562818fd4828b151c0a2416f8a8e05ba8cec0f70245466e1e184e4a3330f0424183f6a32f003c08250c78212431a8cac6a70dca1b028c9d1070cfd4646018807aa31f1af421e513f8936195c89f506d8ce641b28c6c6a720a5462e07b9164a2e7197c87950858a860f042724795856639aa38dc539210a1e543c887970f821f1438d84f900c617148b9518987e60fc42c685ab0bb5153e29c854ea30f13e403185c5024a4144341518588fa10d28c1c6970d7e16e42fb8638a30314fc084815ca2ff1db41b9517da0c20de2816c0f1217d1dd68168774a2f71d4c1bb51798d561aa42bd51778a5e1b123b5c7c10ed545d627b8124a2e7458c09251198a7a1a9488c51718d061eec3e7c7d10a7a1f3c366516f8d4a14f41a286650d99426684c916d897a12ec7e750b58c6a110c2fb90b4a2d713c4352834b213145a63318682a0a7151c1b190528953126425444b1896242f41d68600a2cf45341bd51658c9a41ca88bc53f222d1c8e29f83790ea61d5c3e887c10e461efc0ae9163898a1a0a8b0c5e522090f7e1df83dea2bf03c425ac4ff0969457637291378cd21a6a891c39d07b944762a286e522391be619f865f0a7e042427c913722450006000878b0df1437629f90dca2b70c640a68d41832a35028acc1090245455e0a684030a613ee629f83511f7145562a2911ca2a714fc1a68fb8a28b45143e151518fa21dd280cc1952031453e3a08752a29b048c8a5d0d30ead12d624d84b4a17b126c85e505d893641728a4c799228f1d741bd51458c7a1ece3da87b2a2871344271869aa2831704341513f875a12c289ec5450dca19a436e4ff58cea3fd4860513b84e20cf41bc44b58caa12d289cc75306f144de3e887530f761c5c1bc868303aa049289ac75d06f1419629f9064a2670cc4084913186ea418c83d512f85163c6282ac54106be1b9c82a4ff58d620d7c0a48ff5225544b61a58fcf8a7a3f3a16bc4f905ad447e887867ea10714f4841435986b2447a895c547023605240b7512987fe14c2893c3fb0a6143fe87f867ea24b02a40ab50f389e243ca891c7230f9e057428e86cc85af048c828867e85ab0b5427182d6a24304248394fcf9f9e057288fc6752143151437490a0a23b0d7c82a511b8f9e1f443a98fc6a233197c1999082a22f057488ad06306f1444e22980c0a22341841bb510f8b921ef2886c13b2219400e24d9002a21b0b0418587430e9b1f343a6510b89320e742535109a2120b023a0c7d10e8141f624c85331f76193483e5109a05a1d02883d08d0f75441633786730af5440e2f291018b26180287fc2b10245)) (q (ReplayFast.packedGroup 6 0x4b545c08a2715422e1c8b2c53302124592864c66323ce4ba487990c8a5d34c045e151e78cc60d141a891e721e62a9a96ac65f25aa4ba297ed2fd26124c1c75582391b254c2610c822f045a3662983c221044636ba97ed2fd1ca235ec1138e38a5fb4bf46bc82331c7d4c1610c8231045a3b52981c221044a3c4a97ec21d04363602975cf171b76089c75b51978006465a96dc03f2557166c809526da4da0d4c1a48a92a4db2a141a58afaa1b343641a28351150d43661a68341069e2aba5c6c005002a0412320d0ad0d4e4284361864124d92d6e97e8a9f21b24aaa54fcb5b171a2a7c1a592daa1b3139c97690d9253228da86cd2eb068a436297ecb851782313414792ed255944862999120a5d32d7432f92fca5334a6409152dd80ee0fca864cb81177a2b5c8648a6ea0f3479c96292e90cfe1eec84690790d4a4b7283ccb8720f24c061a18adca5bb14f48b792d586964b528f3d2c525d22d5c5198bb715522f0c32692dd23cd4bfe27892e8a5ab2a6c96a8a98a5fb2d5c96a8b54a5f702b40b152f98cc64b1c962865f16ba431c55052f782124bd68559180a5e7010481252f1a56a19945e4cc4d25d62f2295ad2db1709349e3038a2e93e34bc44f88a99143e431c5aa49f1a5e24ad49798a6f13e245bc0868d270fa94bce08590c721da2b5c3a287d522dd4ad69788bbd256a28c2978c4f125a94ad6278810b256a1f543c8853d25df144c2a752b589e24ad286cd2ed051e4bac33286a521b14bb6086810b13ed4bae57090c914f541e656e8bc3021a43b43a1873f20f14ba627584f914d14b9e29b84aa87c70fac1f184e48b5716ac2d484e4a5cb14cc2555079864e41e2971ca6d09e63102970d2d90d861b1c35492df8b36196296ec51324354b6e5ad8a9f218e289286dc28f13193d16110822d1d713a4e7498f4521b63cfa7a2c2a505523a0a749ce931e8a3e5296ac64d25a94a7e94f854ca5b3165c80952d394d213e45bd8bb725a6042c95752d78cbe198c4c952d58a66486a969ca6916f6042c87652d18216048a960c2e106fe0e3496052cf89d64b36326853724354b2e8c9853ca593197c3318b80a0cf19fc833854ca58f197c3318a26a58b197c3318b86a58713e43cd90d30d06131409152c18286433c356831d257f190c6c252bd800a084a95dc6ad0d86406419052b98d5a0c8295bc5150a263f3a7a2c2a11e89436686c853c8e931d243ed52b5a1a6048a959c10b05ad4ac61a290eca55f1d1c38f8122a20f4684883916ea5572eec9558a6ca55b45bc332834521b14aae5bf8c47255345bc1a292a782160a3c33290d9a1b21f52952c337021a1f041ba52a3828649a2950c3af0206417a94fc7cf0f194a7684e9280a5370ff4059920aa533434c3c88fbaa4fb0d4c304927d23014a462df9290a1bf0b9486f52978c121b4294ac06f003d4a4e1aa8390a52309a431f528fa4121122946c6a5069214f2697d0cf0d860c742c98d2ea517023410952899f7647be8f7878ca50f0b043a08716a32301548c852859b0a0a6c0ab8015000e02aa693c74521d90d5e85686e90d4e1b0c2c9854502860d5c693831f214217940ca84d5203a4412941d0b11f754a06299854ca4ff42747dd527d9f9a1b4293dc5d30b9e45e293ccd37245547fe1a491fea4ef14c418f92758bea025c10952739c720e3c72650fb8e8e1d1483487d521f5426609d834b0d4a4262938c03b202549be32f867e8bab17442ea857aa2c342b435386e90d86164c85091610dbd42b637490aca4db164c32c51378dda44da935c5d507520fba933c00524cd49a6358831ca4cf028c80252658bae1a7a90cc13b243141162008437086a054482252638c2618442bd52618b2a0ee23bec6db0dba180c195877d0891471608691c4a4bf182c31d477d8efa1cb40af47898f121f1292ecd3702bd496e3759136a4b31cb43e352578f8a4956858854ea4a71ac43715251a42e055a26fc4df07ed493e2d58fc8a49b0f0422d524b8b821a12340d0bf0966192c1cd8680a4931e6c3b58680a48f14b421c52458b320eea921c0b9003d473e8e784aaa4830eec2ca8438a47f0d7c371523d8dca1a9c91dc6690db548e614a8648a46f13342708132a46b174c2bd52338c96433a918c59d204948be33190f2a45b1de43c950b588d242d220cc39b083148ae1a1813b234d48a6356912882b7181c22484470986146c0ad52278c061b8a912c34321d9488e2f28600a4430e6c32590b2a43f1b9c8c6521d8a561b1290dd11f095548661a59180a42f00f41dc5215888643bc36552138a5610ea2dbc1b50cee16da908c67506c61b8a907c1430d5a480a8e2c13b238948361b086b10db9482e36e86db0656180c0b0844724131de4394520781ee41ca902d1790a61480e36186c10a62164c2f48600a40310c405551ff8c121b3a8fec12323f7131433f51f9880215ea8fbcfc5080210d28fac5190d9547ce28e853ca3e3022c05551ef9a6e423487dd0fb1f7147b632680f705ad47ae27d8558a3d3197c36551e7a10e441c8d051e5829205ba8f1c6b10a61478605191d4a3bf02446a051dd8bee18ea8edc6a523b3197c29e502d8c9640b22f6c5ed08b2102a8ebc3c108b947562018436823b042c0924117823a045a8e9c5050dde15628c7d0bd074e463a8e8c5cb094d473e2e4878f0a9d470629991c08df7) (ReplayFast.packedGroup 6 0x1da43835327a64e386c1568e60a64f0a8c1508e049e5f18343674e6d877e11b42224e259c4a39b41538f2e984f4c9c600846d184d2ff623b8bfca65311ac2378bfe97fb11c423c8bfca64f11a42398c0a8f9b13fc3e653258b16164c34b532389de0e8a95bca3b217a28f28ffc6a523fd492627a85bf24911b2e23886071ebe1b2c25d84c10a9a48b42214f5f8fae1f643bc90b1088612e42a64f5d9b5e394411e8f129dff3d7c77f862f1eb945862f590a18b2e18026bec0ff09651906374913d0c8215146be91610732428426a86a70a620e5426792b6a2b713c48ad83a2a61b1ecc3c9515b988e1e4a6bec5750ace1a9c3748d7d0c021b0a6bec1950322065c8ad930d1af94c862ca85990d8d38ee71d8f191cbe08e46de4e3b9c763a0c1178dda9c7708b41198d8e9b8317fc3614d7d9afa370475e82391b29370611082231b8135f671d8e63044e35f2989d3131c9a36a411c8edaa6274c4c11382211b1d4c4e9898e82a63f4c7c73c82231ba14c7e11382211b0d390e7688d9f0472390a978d31f25e236641128d80a5e308ac978531f9baa39f41118ed4a63b4c7411382391c8d4c766d182211b15399673283011c754c6e1158f80a0cf13c423b9066a6331a9c3615317923216fc473530f8862124a729cead1ca60884785530ba6164c3c474847711c14c3e23c847311e94c2e48a88e708de23f28dfc4e7237d4a76273929ca56f053c259515b8302428437486a70dbe4c3c146915b0d86133c89e864101864adc911930d262e4c2c76d86e90d4e1b7c36185e5032a085400c9160a62f0bfc181931704724b846cd5317a5c2390298ac47d0ab14c4e6ed931184463b6a987c6e9051a456c89e864126221a9c85084d50a8a053c2988399261d4c4685084cf09660e54987c7e922c14c3637486a70d8644f432090a109aa133c2a284332066054c259530b860a373411582231ede4adc73a52f1847a38fa976c03b033d456e37486a70dbe456c18e52b78bca165c95b90129cbb086410f821d1cc23cc44fc8dbe8187195c06190b29c97392c747821f1cb94b862f88210a59707b40cf52b5827648941a192b4a593165c7da52c78b2e068295bc0090016441295ac7430e9a0c1a959c93b08ee24ca0fec3ef03fa0fc2958c4470a221532957c0f115a94a7e29a854ca4ff14d48e7c4770a99145e28b84c6a36700fc02184b2a34f15b42b98618a157158430c5073821a198c2788351256e41768f7854e9e4b3c9406e8dbca05b11941d14b858f36434c5c24fb989e211e48d990e69a5f13f485e905d0c9603c45c04c478f6618ea5e4c4f902452e1627c8b8523412eee28c8442970b40b40914b818cc64aca56dc49515aa124a56bc407003d2b5627e905c954f17a42054a9f89fa0fda54dc5690bb12a6601c803d096528be1068eaa944f1514353920280e3050409f807100d2007a4fcc03b25b127c604480be93db13cc2a7489f8d4a4a7a21ac52b08691ef693f91a681730f2405c845c85db227c54d82ed030a4bfc4f889ed0c9a14cc07b84ab0b921ef43c286fd23f927b654d89f10a66227c32682ed030a4bfc170930b153e1ba4963867f0f7a1f142e490b1094e15341cd8a2f13f22a645138175069627b2517ca3508ee11c45168a2f217624b254fc37f13e20bb444f8a9b05de0b8432092c721e50b0e13082c293f34b1c326867f0f761d04846922522de05d44fc4a99a58e289c50b86a5259528de2b8865893e30dfc4f84749821a1d224f8c2e1113e0bb40c28a9b13e20bbc51b4749a2de1d249584a3795aa05d46978a9f25fe2a6487b8a3695331eec3e28d37211a42c42a78515154e287c5aa8b8124322a62553cad7154e3ee45de4ad7a58245bc56b4ad58dd2190254fc65b21424b2251bcd2f071a1b0429786a902ae0a64749803b25c1243e2a787910f36434c87f489f85de0bb4170889f14da2dfc085890f122234bc0ba8bbb15aa0a3c91583430e4e1d141608665188e0dfc8b0489f85de34bc44f49f78a66473a44fca9b030a27c417782ed05c2227c5128a37051e05d497689f706860dfc1c6922b0c821c9c53d87450cca0b0244fc0f715b605d444f88a1256a2a7c195916095b705d408580f70a66139c1bf838d20e6048c320871717924bc43a08e2d054a0b0254dc18505de0bb41708a9b170a29cc62080f709da05d456d8d2f21562f028f3cebd2193086477c4a9b830a0bbc17682e1153628840ba89f3258234bc5194a9b830a0bbc17682e123ce34bc54d817515a12a6e54d930d261d2a6e07b92ff255e4c3409187170e8205d454d8aa9219243b2986c10b02ea2a6a957c0f70c820cac1ad8a9b1552042c95790eca3cf0bb40c292ff05de0b840ac810926164c3432680f720e6048c28a8717261e34dc8c0832b0c82479a987c38123da196c85092c4a61b2dec9608bb6a6170bbc697c37f071a050c3568d2ea613171c03393078e0a1e8a229c45309254c061fe8446a5f3192c16b52c1a44a4b049154115823204523c4c7890d054ba630186daa5ab1e6c341511fa23e129a912c10d24494b4e2b88600a58341a43a3528fa51e058a855c13b068641e608690ab234d2d6e10792fc93e34b0417680f105de0b841bf838d030a05d432091e716b64be44f88b5b23ce4b4c3269078a3cf43245e48a9f17092f265e4834506a22ab2864d0c925fe))) (q (q (ReplayFast.packedGroup 6 0x4fc2557c33706622d72550d35515422abaa11c60b283e1bec31d5421a59a13148c5539784ea197c304833d272d507e3059300a83b000c00280bca0ff140c240907ea8371d5c3ac879b0f6619fc31d92e98cb64ba2a0cc379229f453c16050ff8212197c19f90ff281b34dc846940ca10f0cfc832851d210541e6085812320f21c5c28e908d210d505e1929132a82b04ec1989116a8270a7416f50ff8ea643fc1ba518b8a6e462aa08c0fb0206007a87fc4f90f761c5c87f540f8cbe0cfc1bc91170f9f1d4c28e87cea52b1754281848107820fbc1fb80372529503619f940ba3b214748c054098666501e8be90f4a80b3e442ab8f80a8070cc4084937d1fa6416aa00cd37211a057c28e91d8a42b13e43414f4184f63fba79cc6e723693b761fe83bf24293afe72d92e31d650bfe17f8edd1e820c0c7b742ff9e723b5417f8ebe9e730c141808f38a7ff08542b09012a7fb0e5c24e84e4a7f717ec31d510f89d6443a9fccd7d0a02472c8574f5b9eb63da420a8dca9c97392c9fc823104323bc29fccf29044a3ada6ddcdbb094a35c2087c10f01dd39567868e5504763c7a9fbc5291fba13942b783cca7eb4b1c0d0859b0d7d3d8e7ad8dcb08223d8a7b9c19703260b6a7b6cf0d1e2e129470b4e2d9c5a3db42528f7295430cc455053f380a200c403f49d189d643c22fcc47708d627421cfc4750bf20e7c20b467d8cfa12ec34253f18a6e13ac9f851458c9a13ac13e85c1228a492a9f8c5bf073a443e8878684908320fc420801ea7df0cc419b8982a23f13d429b839d0c9a447a51bc561146d4fb624191d6a42b197c352860724294b3627c80f725994fae9f589a30672260a9f5c32d0666264a550c32d06662a829a9c39b27ad3d960c993529dff3d9477f52b5851e4ad2873c4ef21cd46c627791b0a6e717ac300536581ca4dca9a7c339269d4ca61a99364984f2ff4613530388e24ca2399c58d0e653f463328fd0a37f14cc8df52e384324c0a936d2ff25c5436693686c921b14fa627c9168823b13e408e53df8a8a4f7a91ac599246946460f19190a7cf169c82752cb806a4b2a9f2c091041d496e282925a8c8f03dc279853309561dfc69b91808c8b19142b8856b0c32191c37153c589f612ca89fc4fd227d43d6352833323b11f4e38b90d30dfa42343ab87c70da243d41bc474f86161d3c3a690690fa64f1256bc72b02bd0f26230845f07922b5a2a5c54b08f21e4c3d9863e9fc3126c7f053e388da0efc22153e1893617b629880930bd94f7e24e83970a1a19a427246cb8d4a1b2a9e9c395072e15b42b284fd27a54f7627984ed12114f6e109831ea7b33d9c7a582af1cdd46161ca839923094f5e27d90b2a7970e642b983970ada12149e553d5872a0e5c2b685650a0612349e9c3ef07e201dc2ed42f185e219a437682bea7a3122403a513785e2143489b53cf872a0e64053843aa79b150c9db51c189e247029e5c61708b54f262448436a78f185c231531f83da409a833c53520cd4c5e98b89149c874c7c72153c582764f0e1a593c18a7a4efe262815ca77b0664978823b26390c461888530a7771ab436150c9a192398a9dcc545093a0e5c9d4c67527514ede1cc849d276b050c35685309afb14046be53b38d4e15141cc849d276304f429847738ee61e4a03ac395072e01d428583f0a75f07bc9c153ad89fe12ca9d5c50d093a0e5c33693a98226139294ed29d02b94e9e47c88ed073a244a9c7c08d04294e3605b840708b948d625783ba8613195486743078612147418350dd8b9e48d2663d08f22dd3236289851d21b932266468cc7195a08b46444cc784364e3a646ccc1191a08846524c9ba71a326c116823b198d326e646823519350ef601e859507794e9664f8cf9045a332a9d1c42d20214e8664b9375996208846724cb99972088467c530f8a8615049874d078a8615046838d0d261e31c263bc20f042200149c44c6d8166183463b4c59a6ea318c62c823b18d94e7e6868cf90476327a9cec24b063d4e6e1098320a733065c0ca83208497023480c418d831a092a8c8c0d723214e5e1bc90610da14e563e08378a727023495d5391832a08542b9801ea71f0864649538d99da33041188c92a71700ec81453898ac2409a9c3c0db03154e16046820ea707164401d9026a29345247dd41b98b5a06e29c0d37f18be318c1168c58a6ff4dfc646823319254dfe117823919814df609d9180a6f316449bc537b859e0db29bcc1f503d300d4813405583d201529bad375047a08e467653778ad218029bacc93047e326a9b9c1fb05154dc62d6904ea6df16b40de536d8dea1b029b5c95726d30cc44d1534ba6962ada9b3c34b16a101562d6805503794d9619f835115f94d8e2208fcaa6c301540dd535f80aa4d762d681baa6b7347499f51c58cca47129acc3cf081a123a9abc4ef179d4d5619f833906662a4a9a9c1bb002615ea9a8c53321314d3e1a8834515454d36025933ca6970d0c5ce534983c64d1e02a93458b6206ea9a1c6292683167c2e3533f809a098499ec5a3035d4cee0488216a6731e34940c4e725014cde0d793358b8e1e2c39b53338a86151430d4ff98b623fe2780c5c104e63c0215fc50d0d3d0af615f84c50579400601683932002027202bc05d00ae1172998c5eb207543162f285b121894cbe80883b9006e0822996c0672657) (ReplayFast.packedGroup 6 0x45cc77f92a1015545ce0a181570cf245ca912c197052606da8b9d285248600ec01892a122e5392e0a1815703021034a2e946b0c010b4e72582d31f330dfc320441f8dd21b0a20dc41b0a22107a725c2d31c960dbc08e81811dc20e341bf85fb1f313da69628f690d4a47643ea879b0e8a19fc91284f914413da69608b869eaf42348ec4f539ea60d2c1a18b869ea72f0c1a88b569c970b4c0c0838d06fe3b847ce8e350ca2392c7a98d2d1eab27e40ab4f539eea38d41568e849dc326741a589e49c973dd41518f4299b3468492c922a85a70dbc08e81811c960b4c66c86571dc13bfe24b85df1dfd3b861b7811d034217ec7704cd9a8ba10341b7811d0c024b1c2f5946b25fa055c1c780ed1ec51ee651992c1144118c635b849b081a51247aa8cd91dfa14c431886251ea61ee47ab4ee19c4e3d2c1568e6e9c973b84206818106de047433c85fb1ed20e3c72581570a5e04fc3628fff1c4e3d2c1518f309c97392ca36c03b2026195c2ce84b69c97126c64d8e4b007a00c495081ff096d392e055924301161adc7254ee183023b82169d00305a53d8e7158f5105463cd2770d45d081a0dbc08e86010bd651ac7b192fd07060e3c7704f63a8ba10348098043254212dc24b86bd1ec53ebe2df8faea8d717a435585f70936026c0a885310996150c85f85f90d7a341a7e4cefb05463bda104d12d16ad07fe10481ff0b5a3f22804c3e7201151a69519279032e007a169c40d092e0b4c7b054678bd60852a32c03f020945ce0ff9173041101be1e2806f07e9518e08482d6a8c33d3c1568e7085a711d44dd42d185a60b44272545f899614c2a2ec5930b2a12da608c4eb09ea30427afc3fd08d218347af86d0a53f11a494f4fd3821a2f0c9158fd3179141e627c835120f1490e04680aa816f02dc921545b8f22434c8ac54598b36409aa24d44906960d4c5885449a8922f0a569d00315a5515e76d8eb9045a3932a2ad2cb1d05514e0c08938a8a3197c9aa544f8a860f047f04ee1933a25ec10683471dc1513696689d8a89750846215449868e2d2aa23c53524ad4746278853523a151161a3937ca887192c8c9539d8d5a055c9ce86c2a8830d2c8ed543d8f6a260208ec11d02ea04740b989aea86711a45f351d18c9a4742163c4f10a9e1e443cd90d323f9047608e82c727d305ec4d747b9889a124a08ec2c717e613c429a8ab5081a19e4522810928761e343c88d370f36434c08e8b67284245640928bed01e201849f48bd328661bd45fc865f0f7219fc9198b98a86711cca108bed093613c4a1d879121a64564078878f0ee214d4a1e864b096e0e6ca19543d88e613c4a1d879121a645640788109024a1e6c3c787710a6a19f41ec9433a0ee2e643da8b20a0ef1a9c2a2814302ae41dc29853e989362fcc55a8a4509e213f485f864b0cfe19f432d865f0b722fe4a1e86a70a8a050c1af831f0a62062c93c86e30be24664205411d858e291455a8bf328761e44869879b0f1e1dc43c68d37021213c429a811d23424fa482e922b22b2018432585b917f22e6407886a702861b140ab818b0bee026c06e943317a60fcc1de84fd170950ce29a8473286550f65cc937d068e2c82979c59525e54e361e0938ca873198c33f51d188e60e748e8854ca86f0f04842942da71a045aa14c45f08c60f0424b542794220d1c164539381e2456293cc5450d623fc418f5173836a3f22569d011096d0b1e0be82c6952311cc4de47a78c9643e238dc13b16b10b1e1638ad90a6a27d427c871b081a153c3c68791211a1e6c8698ad315561e9c54e835915be197c54847a789f2153c3c8879b23421e9c32590ad15bd2b4e27c81430d5a0d5c56f865f24f22a741aa831f22e619fc569864b227e4dcc36252798d5a050c08591a11792192c07890cf0d8a055c1c3939c858f0b1c9c98a710a6a29c42788a232852153c1ab878d24f228d29c9c2c7286e0d5c9c9942d18954e4ea1b86ad0286042427c865f284e2e0c87d8351058241e414680f106420c740ab83872725509e32f943b20e61e34846943106a62c1a163c2c7287204241ac942706b214d4a1d878d1a6e4234a1e865f0f7250c41a98b12a87b2f1c9be834716993e6e19382c9841a0c32163c71b28721ab40a18355063a0a54149831f06b250f46259421187e126c950913f09fa510416382c9210a30ec5a3861b06a618341c68f9aa88324540ca8b4706a6336429885f5012e06daa1ec359287a50fe0c089e8a87b50ec3c890d30f3613e4356814306aa0c7c206865f22b219fc32590cf0d8a0e348b08794a8731c6c538853506b229e432f84f10a9e1e3469b908d28722842258c4fd096150e61a9853d0da21474301860d02be29940568fd9090624ea38dc71b0302254aa19c3d9083d2a469468a90a863323429e471b8e3650c4a199437a86e42b4320864b065650e4a1d8bbf25822e0aa1dc53513d950e63c687911a6e1e6c9be91a116b150de084942d258a312c8968bbea86b166c3625433946a4b0451154318e360d5ca16942f83022782a16c181285727a4839898ea85329c453c90731445509e62591ab177d227e1a5889ea1ab43544f6471b830226f40c0871b08e6278238dc40d0302125c1ac84f513c224ec4f485350e36042432f8967121e0b847a454258a3a057aa11c0b328454fc61919118a6ab04248964b5d8c9a)) (q (ReplayFast.packedGroup 6 0x50c20692030bf609bc77d8263050d0e7e3318109073e0ac4152928717910e7e3318109234241e4a3142638d5a050c77d8f4b01b61af48b981570c6203ce6c2832081632d9458f834d0d5a050c0eb8bf4815f0cec19b8b04800303d407684550d5a050c2ae835f063e082c538867524a6180c5218829104a0ae4507839f067609d497f8a690a6e19341bc87530eaa1d5c39e85c90f36099413184a725ce19f492580af01620e8407991a900021cd22aec0ed08aa290c53a8a71272e283a28cc33f0cbe1eec3e38d37211a1d7436891d906f2094ca12445589f203d422a942121fe14641af86750aba494a2dec27b0b770ca465f455d8d5a050c18f8109073e30fc59f833b04ea0de43ab90d3024603c482c81568a3303b433c8c4b0dea310c867864b1696042419d827506f227943a9875722a21e6c86982170cfa416c61e85b90b7e018460e84fd2331118619d8b4a88ab03b407a845509f2047458f846106be0e7ca2644618cf22fd437a865f0c12433ca2186d088ab03d4076944d06562c7c1a98bf5073f1ab40a1831f0a8a126c120d2790635075e32f810909f204dc3dd87170cfe048c32580f11ea61b1209bcd37211a502a07ac0ed01ea04dc5cb8a3316ae042419b8bbf0272067613d83788273198c27c87530eae1d043cd90d3058246841558122826f03d43dc80f501da505c9608b6481eb4b140ce8a33162203b45cb90ff178619d4353854528422edc24d810909f222cc45b8bbf04ea0de488b899d0ea61d543ab8759026a145428d8137027234dc8a887710f36434c3d9853102c2085c09180ad01622ecc07a80010482075c5d1829189063f620ebc39f21d2075c330865d0c0a1572120c407116a22e4301845503ae2e8c950945c83af16fc23a863c833b075c1919417258a283c49c8a7104ea0dcc3a987550eae45442e4879b042e298c0ce92ff14d214dc3268b5d094e492c33e8a51073628042dc848325b906760eb9417141e4b14538941702760c8c412882904ea0dcc3a9874b0eaa1cec3b887590f66128c49c908d23fe29d42a2867522a2085c53184610bf608343d793fb04820c1c18685bf0b7616f4302819d0522144c28c855d082e1d9c1d24461904e20ac232847514a20f04950942d1fc1085e23580b3283d075e0768a43021213e409d92c503ae03c497a41d781da4b14521944b02b2062c076813b02122c7c08e925917ca19d42a284f9042e075c5f5864d16ba03dc9738bd10efe0f042418d3725f611820ebc0ed0276042408e925917ca51ac3d88af50b8209cc0ae87250e4e1ca43a6879b0e724b0c3d9867d05620acc155863d03ae096418347b181da04ec084925917ca4f1c3d7c5fb064e0834137863f0f5a1ebc3d8874b0e761e6c1838241055219f2a35c8d311a2119423a8bd1249a0f04950840728bb045c7f0421781da042410b944da8422faa10bc0ed02762c7c08e9259042e2f9292cc46b0166058c904941e842f126c35385450c22085ca2686d7081a17ec1068ef328ba180210bc21724b2514e0a08530a89b0c9c1068ecca78f16e42df93c717a1512e521810923562fd29e3c48309fa0f0403b83f6a58b03b496253278a5e055a962d2c525a70cec1988b10a58b2e5c928c347163d48c608b83c4a4374c9c7358f2d054e388a896c5650ada1762884c56d072e15cc1cc93c681db05f407650fb89d6486a81ac089206941e61519108a06b014405e40ed830a03b27f9d08d0da13f4e02192309f3b14dc1ce85c50c9a443a7b5c65f0d4a0d2c8b84f69807e409a7adc59326e503b607694529eb343ec1a882c085a719fc3dd8d37211a47cc8c040ed85a603b40c083572896197ca264ee185820a3419042d383020b4c1ac90ad0c96267466c898c85a703b4a25865f021250848968bb681db0614169864b01da3b8430e4eff807a055a770c0ed02860b4c325840d0d5a433c1c3831f0d5a18c62f58601042616547f990b2841303ac14e40ed83020b4c325840d01da42b43638ee10c960e340c08ad30f2a18c2076c2d30c961034076838d215a1b0429786a91ea603c408180fb04120a7477f4f53896e400ca2e92509dff3a4c170902881db0b4c32580ed215a0604770c0f10c63512449c84f90212048c38b8d3726fa2672076c2d30c96103485690bf096e400c569945d099e134490b81570a5e1b041c380ed0f2a0822076c40d01da0b62104c631258a0424770907904113b867e98b868e93159c2ba86008c6329d4519874914410b4e0c282d285af13ec85f91cb2789054e0a9853085a70b4c16b818101e218c26a6d08d1fa118c61ab89e50cbe518c49c42d78c620b4c0c080f106b21ee408482d70cc62632318c2d3020603c40c08f530c620b847708d4d071a0dfc7ce4d4d9a9a51641c6837f1d0a3bfc7ba463185a6040c3188f59071e3daa7accd4d0cae0e3c8098f351ea20a847394f53a58a518c7a98f69146518c6169840d206a18c436381550d423d6a318c387206a0604169836f023a053c3188f58a06b40d41695259812e08521e2c3c51fc13d66a248f58a06b040c96c8155206a1aac10892fca2e7158c9695035893605540a792fd27023d0e7fb85309dff0a847a14e71845a3a42725c2a11ce103b607690351a590b4e169814302ae06041b7811d081a19e472586ad0d8a1b0c328838d070e0e3c18e831f011a) (q (ReplayFast.packedGroup 6 0x2be417b89d90a6e13ac5ae80ed135a193407c8965078a26741af89e124a609f42e0924b0c06443c3e191450f66103c31b43c595f20bdc4ec864d01da0e7c4d640f98cea1ff461e82e701f203f40a7897b073e0cec4ce835f19ae2d9217bc00116ba2be407689ad01ea19e46be80ff083a25947fe83c5131a0bdc3318337021a486c4f0828d04fa50621e2c50b215e1944325913f2542126c35387fd0ff6151408986751fc20f141e18fdd073e15ec298899d0bea0d7c18f441d81da2be44d6800116ba142c857864b1afa0e6c07f849b01ea1a9c2a28c3d131a0cdc08692c1133a050c5bd853113c2026c1fd897b04ea0de488b87550eae14543b8879b20ee1074316867c96bb2be407689ad000210344dd8b5d12ca2edc7ce89d8a05f16541da4bb78a0203fc9fc8a9916f628544ce4b5d95f203b44d68001081a2edc4dd89d916ba27825dbc9bb09ea140407f90af27f2192c54c87c91fe226343318337021a19fc3dd874121da2eda7f8c11305ce04ca7f6d25317d7416418f4b65836651a228cc3650db903d65b2800101da2be44f2865f17d603d44ec89d10a3225ea07ac9e527e2267435681430a16197c0ac80ff215e192c7f6898d021a03d27f6c65f187a25944bd851904e219fc25e940e987b044c03c82e71fbd2fd613b896497d7279432f840d1376447c4ec850101fe4fe454c93f1176f26745bdc14302ad2d9607689ad15f305ec0004a158a0242bc325839e8fa7192c38e439f82760cc4191839f097a41923dcc6e70ab10e7e198813b06463f1c832839f0ead0b5e51492c1143100060768001015e1ee416b8183126a285449d846b0dce1a9c36189290bee1f4a573c0b31251289e37b870c8fa709d4a1142d7815e10340c1893b0fa624b416b8a15815e060c50a893e9443192c33d4a15815e060c49d939712511f4e3e9893f0dce285449b8b5d0ede24c250ac331027613ec8f5846509020c8c7e3893120ca1d5c27a85bf098620a23e9c331223643d23dcc0ed000202bc3d8c183125d1dd609d8331222a057a3b7c5030902156239cc5c10cf91c767f6867e84c70cfc13146858d6249e418f86058bea102a1cfc79b23f5098e19d8a14815f098c057840d05af1b9c86786b10d86164c2a08601241e179426a86da83af17c431890590426126c5c68156815f103413180af05ae075c3ba818302120e7c4c0833b04ea1a141bc864b0eae1814801468582120cec13a83790ea61d5c8a8879b21a6085c33e905b0e72275a0ebc6ad0286042432f833f05a650340eb864b0f761c5c86786c5242a416c5e485570b72018407883f3077a055a2f0c397205d0b5e3dc82630d5a02bc0a1810909f2103416b865f067e503c169940d0fa6075c32587bb0ede2f2436290e9242a060c07885f7137218cc0ab84a50136106a16bc7b10f72098c0a1810909f2103416b80f117921c7437e85e10f8e060c4e085bf08ea43a434284c10c964d4c1ee48b784f60ca41bd47b9815e43fc3ba47b183060e7a3d7c33b04da0de23bac18313d10e7ea1089de815f098c05781830a060e7c37390cf0ab2192c2328481135e042445b8971135246843ba8216873f0e7c0c18a20873f02bc950849b04c6050c2a0840d0cf21ab49db913f273214c41cf81d706560c7c18e80970bea102c99482950526489494a82fa873f060c4d940af84c6050c05786b127321504206867920aa4edc0c186e705f2433c3618cdd1ea2164c29885e9220a3ce436d832b0f5e50841cf8b628f5f1b9c8f5844d092102be3d78183015e26945ae89aa815f1034131814305ae03c43d78183021226cc4d2865f21d202bc3e247af830626ba16bc15709f62a6416b42d186a625c2131c4f905a2289c57382630306140c3d786e70d4e156436086c308ca192c2fb87b928361ec41bc47b984ea25ba3d7c18313464e5c4b742638f5e1b9c35386c10d86164c0c186a70dce10343dc91eb0ca212443f487eb24c6098c36d867513051ebe0c187ae95cf060c4cf4a698c963362513d41705a11ce62dc806120fd0b46168818313290b461688738916f1a9c3738985135219d41fe88b685a3060c1688a21a84226aa168c183144226a437386a709f6030c8f5849b0a821fb43f792c1130a19d479c86db08a2498c16886510c91288637391eb08ca060c353810907fa4b044c28675116f482c05989708e7304240c1873891671c2c38048298f361dac342922107b90b4e27c865f067e0b4a412c33f06762c523dcd42113351ec619d896e8f5f43fc4d1473b8e764df23bfc6750db51cee1a38b228e7326548d589b28e3f182c58e44178736105a330c3531611197610c8e828c633fc418d4461831a012c397445584f609b45a343a187422d1c13e8ae6874309c413a8af885870cfc23040b18a5a055a057c71f1791000600080af144203b452186630cf20be40588a0e81eb0db48668f588163043449c8337065209b484383751e8e3d4477d8a750ea61b5c06787411e9a0b0c6fd40af800219e407682f901ea02bc0584263866e1152057d0ff284203b405783a108aa098c5bd460581e215768698bc884c7126c0a1840d04c6289a22ac10902720e7c1ba4263881a2c145c1832904da17ec131898c874305645c3836d073e3d1a058c0ed00022d9433192cd17d603d433c82f9081a2c7c1a680b10a8a04741cf849b0d5a) (ReplayFast.packedGroup 6 0x414408484f10a9206cc32f902d21d6489493e8497136a14d423b890f1f0a0e347a4527d89e250f44ba52258212060497c8972a05b197c27893c724fa510c3ec41b386aa050c0c084f10d5a0c7c18e90eb0526270495081b3139a52043c890d322b203c49218b7a836743ac4e092a1100e201408484f10e724be456a83a712d6196c07882e10366456400f90d323c21e448165051a97e489239cc4f115aa42f4078864b22b2414439c54bf821213c432f91ab21d6265c97c94cd287b520483387910c96434c9c99002a5f32b5485e80f125f1489608484f1134643ac4e09225299a14d423b943ca44b2b54078915921aa1c5c1a38d37297d43ae27885bf28de11e43c8922521d55306a60841f030213c4a6b949513be197c33f87bb211a4f1c4bc54d782fa192c35686c502860d5418f94d58bd6092c1098b8d16f553060c0841f02125254a6054d3930e41cc4e054d1931641cc4ef54cf886210ac22d54cba99614d449954cd933246ac4e654cb927e426449654c99fb61762a63c52d02a210eaa62c4f122b1530e9968392a983277c8d5899aa97f260490c896e9e131d8c3cf4a698bd610ea20fc35702fa060420f892d06b24b04495441f8302107c4cf8359215a29a44c7441f83023c241ac86e90d4e42b4320841f0c960e0c66c896d0aa608341378eb89e130604374864106fe0e0c4b7826f1e1152f61ff847b24990fe61ff861307f152ee36d86dd0c060cac958815f0a2a146c2a6922d088d0fe62bd83f921c952e628a854ca96f0e9c56a8155086d4ac63948d370ef21e3495854b596c24b045c844ab894e12ac1cd80f1016302c421b54b393f22dea20cc41920bd52c651d8bcf0212462a44fc4f10cbe1b4444f8609140903be14980eea95f47045f6549188f2524238fc4f517da2f8c2df83bf07ba0e6c38f853aa95b11c45e654ab96c248bc5ed54a98c9650e27afc5351ebd50ce23b9432a94f16e431a51698b8245a2a4ec4c50cc652740ae54a58c96419a95bc40d21ee4ada510ca210d81528e0598a06a90b52140ae54a197e22fb432f927d1639527e2fe8212a93b2d441a38afc97d32fa48d58b92a937281c1a3815d02be041c0599085147d47de2448077217a0e9c32883f30ba247dc2ea4b2382124b34a10949a8f6b1ed4591549b97e246ac5ca549997ae46ac5c75497971e0d1c58b54958a6603dc32682c6a92711e423b8bcaa92311b45f3548f971e1ed458b548d8b2a4092891cb5f22462d8aa45c11d17bd52260a19398a90f180c91f5163a2c652161a38a06a90729145fc9451173148fe33a923ea46b010491a5481a876000251cd115147151fe53c93f1146951f6a0b8bc6a8f70c9413d8376a5eb51ec26281091f7228d45db832302760cc43a987bf0e96144c97a547b89ea5054a3a947988f24c8c3cc94778eba22daa3acb1306761f043d754738c9a1e02a38c27b04da2842a35c47928d551be23c83a2a52b19fc3e2c7bb252a1f12a35c78d2645435697b91590a2a43523a8c7510e6d12ce25991cb217d335e09d833119ad458e3c687911a6e1e6c8b1815ca4af49543ad4cd786463f1c8328cd70ead45c632f91710d06144c92b51718cbe45c2a34c03f033d518e7e286c49eaf1eec2898f56a8b313c4a2c545da1263eeaa2cc7530eb64a5684690b1252951360cb819305bd2bee19b8afaa89709c41bc4aaf867e2abaa21c51524a950b63289238a84f07249a6514784fa17048a351158f321d745db474789e20cdc9529115054a1d1aa12c775015a3f6aa11ca05283628d231ec5c104fa18f2a0fc03f28b1506e19d90a2a83309d4504540d941202cc52646fb88de0efc059860b0df5502e08491eca5bb11bc1df80b325b91e2627c86630f11410e23f9042a78f197c1a99430a713286452293678cc63ee29a9c5bf0b8a2bda8a9d15316314ca6994847908da2ed2994cb9f08e22e9261cd32908f211b461c5329982611c460352fb95e61ce45f652f58276509a96ec3470c164a3a96acffd0875471e1df91c6a59f14b47ee83b3086d4b3608492c5972246ac5f052c38f1a34dc9be834716314a5697791d8a483490421b5287807602349c482128e9f04ec3a74afb86762bea93cc3b1096d2d565aa8ad516a648c623c90eaa44b03c4961522184ee09ec4b35203815a057a8a5d14b06f51f2619d8b448817022c2054045875e1f2454c91b300891cae395815c95af0cec059827515ad47ee49482751275470e278833f0cbe0424a068c8d21db1e348768fcea3530e9c6be4b3986762ce28cdc3a709fa178403583f0a28f45fc33e5145874e2b548f0910ea23f1efc13a8376a23709d49ca510fa54248c4a0847478cc604341608747216241a488751178eda0dd288ad4390f761f1469b90b1221f3ef4876c5150a9d4336326839ea15f193433e46fb8c7a1bec224507f83f2177a83cc33b04ea445a83bc73904fa416e8a387c69f3b24c423789349dff12f48fd4cd7898a4b52414c5bf09ea1e6c41484c121d12ede1988fc696cb11a48e140ed89e24a92000c00102fe03b25aec4f50b7e3daa57cc27512f11f0e1a89366883b35f49fc80ff1dfd0f1633b919a85ef140407f93f915322dea07cc7c9026503d633a835f24a503b657c80f5131a043407689ad066e198c17b89d913a24b3c3dd87c70e821d7416082a306e903d607a86750002))))) (q (q (q (ReplayFast.packedGroup 6 0x127c1f783f1053a4dc409782daa08713c44d78e6da49625725f5c1b30f1a14ec0bd829316052f9e5f8944117292e3e24f8658960742344ca944113650a4e03c853b0226050c35693990526151433a835f247e4edc951831f052a17c433d8b7b02560b7439cc5b11fce3f1438fc57b07fe1b142cc843a8cf71ab491f835f0cf50a4e0a186ad273206cc29d817b0d0219e42a4829316f603f437a86c3219e370496c86590ad6127c2bb86431fc60a1c9c086308527050c35681b30a7605ec34086790a92028c37a90cf1b82196432192ba821f0a4c08746819afa0e9c4d2467b82862faa29dc7930f661e443cd878d22a234dc03c81b309e215240ac818b014e2c0c33a87390d4e1a0438f9051027641cc5228a410c9a16fc23c92490cf60e6c26284c12176057451f832b244e14ea38fc0a70d4e15143c987b30f221dac3c6915102862dec1af93b727324a8c0788b8d232e0a4c00f8041217652448e0871e8d032c0c0d9807902b215240c587390d4e15143c6915109362f9c5c790a5148a1a040a7853107f60ffc51f94a31cd91a0623c85bf02761e443b5879b0f1a34dc2788681099a281c1a3815f015a02cc8218a3ea14b1e3469b937d068e43ac5904be7893615140a1923f0a62180c1fd83ff27c62f9c8758a3e8e7305642a481b30316029c3c890d309e21ce48a090a527262dea8a0c0a70f1e17242788a3b14821224299864d095542960d9873920a241ce3c68d3726fa0d1ca4a8b1c8e732c0c0d9879121a61a9c03c86750a8a05642a4818b014e1e6c278849b0e7203c40a785310732100c57990bd221e192c8fe881495e713c48ac8a3a8e731e3469b8ad516f61ce45794b0383661e4486984f116062924a4a8bf122b203c456a8bd721d62fe2581c1590a9206cc0c587910f361e34846807909e25104581907320a21ab450d85bf148a52545f65073836605642a4818b0cbe01e4581878d211a51043c8879b09e219e437a8b8f21ee433a5c7ca2921d62e62581c78d211a510432f87910cf2152437a8b0320a2050c35690cf1b821b0c9cc86590ad615dc14a94d51fc52c0e05390d30f362c0a510c76b0f3614043404a1b8cf21b2432f86f51441285e1ff80b9259d1ce651d949726f901e639c87470e7206cc50d807902f6029c5c78fbb20e6290450b92c101e22dec8285073943613c40d9873900f205ec5c783a308e251bc0539073093642940a7912913fa34bc51f512997ae2f342a286a7225142969608af2971f029c278878d0f2234dc3cd90d324564d9c5c7905116f603c48ac907d95d62902828cb95292a28a25c7c0a70cc62c0e2788af301e2456495b4af395aa2dec5c74079943606cc27880791f760e8ca378471134a26ac4fe89a880f305642a481b30316286c39c84f10f221e6c03c80ff15d626aa03cc6631f7213c43c8879b20a245a43c68d37245601e4575c64d287101e63318b9515e62f3ca1c86ad16f601e4341864b0b721b14219843107e5286e39c90730cc606cc2788bf90a8a4b048798b9917da050c358849b0a620ffc4d7817b014e29146978bd316f65244078945b0745285e278915921aa434c1a687911f762c7239cc1b309e245040bd8a1701e2053c39c8aeb14362c0c3c787910b92434ca1f8a1f16e314cc8524b55887a10e4257921c943745040bd8a17029e06cc078873915d619e417c80a709e22d5413d8329116e3d4477d875b01ce42c48c7946f14352d560d9914102f6285c0788739029e2baca1f90d316a71d5c45b4aeb81e213c4511907d24fa43fca1f90d5093603ec5c590d3065615143588791254614c41d1903707fe42f45bc846d16e11ce65b3888f111a28648b290eb16be47dc39c8aea942f06cc8a0817b2886029c278948116a62c0c3c8942b16f6285ca4a8b5496a713c456a93c728de2dec5a953c789461e44a158b7b278d52065bd927ca8872d9c50c949516c62b548758b5e960713c42a78fbb0a2a287c0849079160550fe0848bc8a2cb28648b28b62a87b1e4486994c496a72d4ca0b8a1aa8571e643ae833128f54f1e2788b54a4fb49f4511913316b141f6278907d16f945068a081590a9206cc0c584f1131e22dc3ad90b11f7651bc4c591a9130d4ace29984a695f70cc457d52af8942127c14f527d864a2d628c3c6ad20661af41438cc8a28306cc4c25051a95243e2214c49b085235f2816d0d519ab03c40ab4ae795ce24d220fc54322510b869578ba8836705f40c081b305c224ea1e8d2d90d890b860d9841f030250ac2a4836f036604740c0902d021246ac32f84f10a7e267c4e48355292a276c97c89bd230e259c170897d278e0d4c3ea8cd522e2434c26383d1024940b60d9841f287d27f61ff847b296d1e5e8a089fc836706040be841f03661e5c49f84f1205a24c4a3784790f221e4c3d9879b0b7e1ab432f818102fa19ec32586c50bee18d43048928a05b06040be841f036640b449f865f09e224a41a986090da21f6485883a308ca11c495994b707fe24d23cbc93f0cbe13c449694cb0d4a0d2c3cb8f6b23b202b42df87d9126242c47ed83a308e224d2816c93f0cbe24dc7dd878d211a24a41a992968367107c0c081b3205a4142912d0330d8940b608492d721d6534c27e92f9244a41cc816896ca44b04244c989cd170a1e44a4050518366107c0c0949529a106ce0c0841f2982) (ReplayFast.packedGroup 6 0x15140a8842913352c0e170807902b215240d9818b022601b43cc875d16060554095814f025a4ee456d87398cea3dcc353835f247e0c7418f829505ba17c439c4b0380f201b417087990eba19ec56dc96f2836267a33dc67b16f528c62018098944343e456d86bd0871285e28590848d030c9434049fd8a9e3eec28a890394622ee4587810920f1235651a8b1306764602461c49d2039227e1138eb88e3f0424a0a468184da0dda170c06d036619e42a482e102f61a0438f86f5113e277c86689a28e3f1a04170817b00da06cc33c85490cbe0cfca2c86f5113e3f1c38f489f82861ab486786c31b8217f432c849f0c860c8414382130c62092c0028c7125b24dfa38fd0f313351a06170817b00da13c48d4868113821c7ca3789e88e3f46a487c864b0d0227046be839b0f221c7c4f4479788522dea38fc47924911a0687c864b0b8b13c4256c65f067e4a52170c06d036613c433c854902b2062c05386f505c212b42e28a6f1f761e3c2e486351471171627885c50d023eeca378a6a8d030cfc053878d0f1e1e4484685c90f36476487a85130d461a0451a8479113d1a0627885490c6a286c2df8a6a8b8b0cfc32f80a709e217142a78fbb074614542898a6b149e11c429e8a610fb20ffc9f690692405171619f865f09e21e343c7908d2802172487a86d1015a171431a8a2b146a3f6c693463596f6433c078864b25c917165358a4f0c0e3f6c53044ad836601b40ac854903160b848e1810909e212b42a78fbb0a2a311483c8b44895b029c33c85490dea17148e181090f1a34dc25645c5a3862dec86780f10c9650fc89090d316a631121d8cff30f190b860d986790a921bd40ac818b00da13c41d882e114f220dc41a806b14ae51bc3c8879b1472433c32591b080d7122427e83a715aa42f48fb91e1231201aca0842e1836619e42a486f5076205640c580a700da01e42e282e121d651f2170c07900da05642a481b30316029c33c86f50b8a04241d884f105c2153c1d1851508ca18d44fe94b727a64be4a3e851f0cb611c448191448c6b04246109079165d0b86084878d0f2234dc869907b05c250fa2e2c4f116f603c4255943f08ca46ba1d8c49b02b215240d9818b00da13c48e1865f067e17142a783a30a2a144c232853d0fb241a40af80ad0c6a51bc236882f105a29942a190bb07fe02e41d883b308ba3f741e392048c6b01b419f865f09e206cc0ac8549031617142a785130a7a1f543cd85151f9e51648e18bb70c69171619f865f238613c43c687911a6e42343cd91d921ea14740ae86350b8a3ee451a46358b8a28d451588130f2e20448fb45c5a19e192c77f44ada0f652545de442596aa055a0ffc33f06e901b60d984f100da3eec1d1842503fe1514278806d074611947dd8079036619e42a48159031612b446688cf17da1a9ca378471179e2f8c85d83ff017249341d583a91fba439493144ad8a8a1b241d1846509361a9c29d84ad28de524446b88d521760ffc05c83b31fba14c229dc6a70936029c33a8545231e0e9c4fe93d30db641148a2856f0c3112b624d80a708ca23144618bd308e22f3450b912883ff13c403683a31f7606cc0ff842582f601cc8d489aa83ff01b40d981ff09e2153c28a8fbb294229020ffc1b300da19e42a486f503fe13c41d1846500f212ac212946f290512ae0a184aa884b13c403683a303660a4c4fe842508e2520a255c157020603ec5aa849b0d5a433c9cc8651095e12b421b91e10a3e0e6400f81171f8a19dc1e584e4884b28fc0848be8852728ec084949883ff13c403683a31f7606cc053815500e62b544d540738d022692036c06d16060a4c29d817b0f2201e40d984f10d0207fc85281b30f2214ec149817b0f36171427881b300f21e4429d8293160601b40bd868103fe1c7c1e787930f661e3c2e4854902b20b9c4d5853325664b94255839b01e212540ab83ff0282531c2fb8553050e4bf496c800300e602f491b84630c0626bc1e6c5bf0c6907fe2808d7d01fe0ecc51093b902ae16fc9a98141027e23547b0406d96061a9c2a2871f05260f3c29d817b0f221e6c03c81b302aa054405180a908521a04036864b0d8a27e4218903320963254098cce3044232ba036c67920861a9c33a854502260b9c7b982871a0e1b148a090730a620ffc21292ab03fe3894098806d0c86139432c855f079941ce26484a11ec341cc00f4d079a0a10c435e8f6096071c7c29d817b0f1a06cc5814beb9f1e3b6410f8f168e3f0a4c03c853b022605ec3c987b30366050c356939917d6151433a835f247e4edc34092a3063e180c2f882950cf62dec07880ff025652bc16e85bf0c6a16c47f385f70e3d2fae356814305260f3c29d817b0f261ecc3c8879b00f206cc33c85490dea1a0486786c30c9617dc5f582e71a0a2dec078812901fe4b240ff9291295d34162fb809b085610c46838d050a61171633e85c512b945062b285770cb141ce0368ff097d74d4c33e468188f226ba149c53b02f61e443cd878f0b9201e40d9868105262fac4d29073214b19344d5507389e241cc97d92e501e213c483984f102ae14b40a092fb25660e6c21d85ff0bfa085414581a125f941ce61e80f125ca26aa5f5cbeb0d4e01e433a8545052606cc29d817b02261e443cd867902aa05444d2850b187a410c32586c5086610c481984d30942)) (q (ReplayFast.packedGroup 6 0x1e6c86983d1291611dc2568a4123821934078867d25662dec2dc839b01ba1cea256c35f02861a9c33a94c501e23fb45bd43d189e219e417c83d120fa28621e8c4f1292a53145b180f128722dec3258795014a0f421e6c293036601b404d85490d4e13c420b85352962153c23987910f261dac3d9948b1f7216fc9b385fb0982448ca4383cc882f28f4a4a8bda852706cc036809b0a92050c3538545276e13c424d853129160fec149853508ee153c3c787910ee21e6c8698241095a13f420c80f122b22864a1c864b0d8a42cc2fb8416883310645bd42418a8a050c353849b06be090418f44ad836601b404d81590a92062c2a293b70286522c14984770a6a19e417c84ad271228ea256c4f10a9e1e44869854900da06cca45810921d653145af80f10cc62dec48780dd1e910a4e2a286a7093614c49cc8a3d21d62f2c89f829316c20d7c33a923f0d0a50b49314293a1d62f2c27e810909e22e1439387910a9e14548a9409b80da13c4149809b095a1ce40bd88250a6a153c3cc875d176e268a412cbb1073e192c32690f9185d1ed684983a28e7312b404d829300da13c439c85350a9e1e643ae88a909e214d42a7878d1a6e28e4084907b10491ce65d8941714bd12b614981b309e219e42a4865f067e1f1433f864b095a14d42a7878d211a4764351936c895b01b4149809b095a197c278833f0f8a05ec33f864b21f2240a256c33f28b2197c8e184f1083645c41bc85350a9e1e3484686d10c5251fa20dcfc71459026e149806d036619e42a486ad0e7205ec37a90cf0d8617dc2c984ad0f6a13c46be80ff07362dec04d89cd0a6a153c3c78771083611dc4f444ad89e219e42a486f5219e192c25647c589e21f1239dc0d507e51ce6149854903661ab403684f10cf21bd486786c30c96171439c85350a9e1e643ae873b11530ca41ba473b8d5a050c195831f04c6092c16380f116f51ce661a8a5f02122ce43e088b6852701b40d984f1052605ec39d8a05115214d42a7878d0f2242343cd8be70c9a1ce2502c4f121f2192c50285350a9e1e443cd87398e7219fa502c4f117222f8432f919328811cee149817b00da06cc33c85490d5a522c37a90cf0d8617dc2c9873b0f6b45cc32c473b89e235f407f839b16f6026c4d3853508ee153c3b9841a8e73197c4d94661935647444d2429380da06cc14986610e7214d439d8a292132292239dc4f10a6a153c3c6879121a61e6c69b8b23298a13f407890bf0c9619fc32f873b173919860ac85490366062c03684f10cf2522c37a866106561ed451e8a490a6a197c2a78a070f1a18247f947b580da06cc278813717c211dc86a80f11429198686786ad0d86164c0a19373063d0a4e0d9806d140a1ce4149853508e6198484c87b5149119865ce8a290cc204da502c1590a9206cc0c5806d09e219e4356948b0dea524c1d187910f36434c50a80f115e628142df8a1b1491285635686c316f6026c06e80db13f23c947c2822d1d15281627885492916524ca1e83a2826f323408484f10cbe04dc87649fd86760cc45864903939a27142999099133101e629a854f0f1a34dc03c48d589064e32454cb9117c24d445ed4739a59a28f229dc03b2485134619d8160868f134416f42e185560b02096d18b163903f61a38b5080f32614915899480db13c403680fd02f604b4078873902760cc497b807905c23eec1d18a6b141a11c423c827514c2509452742e180da445439c407989e201b439c813b025a03c419892f705fa0b840a786a701fa05ec2a280790cf2126c29883ff222a0e8c232853b28e24bd4529847114991ce6170812d01e203f40bd806d00f213c4454867b0e7227f233dc17b029e19ea454c2e1025a053c07886a701fa05ec2a2806d00f213c433c849b0a620ffc33d87390746119429d93288e731e443cc90d30eba50fca11467b8d4e15140ebc35f247e075c18f412d80da0b8407e817b00f219ec39c8331027613c44548ad5025a153c7dd8513282e2edc50687530e963e6a454c331027613c488a854f0a26505c5db94710ea64bd43a58f9b14111ce60538157026a1ce448190f3292a1314502907914691ce62968135014e13c456a873907461194994843701720e5496788bb28de22a239cc4f10f1a1e443cc8d370eba2354918941b16150f2e084872a825b445403640fd80f20b8433a854500da06cc278854902b2062c08986a70e720f2c0aa80ff01fa04ac0a7812d1ee64ee488a8fbb0746119450a83ff0a6210e4920849f0bfe498ca5e4a1592f2056406083231bf602cc4e7442988e2273a1e5c4f116060e8c7dd873900f205642a481b30316044c170867500da10a40ab8529050e0f2c50a89db28de285c4dc43cb85fa11940ab852d0872154c2fe8437022619d42a483cb187230f41d5819f25f90f2e1ca852d0a521a9c2a2850123520ecc51084e527ee1b6c1e58618885313c458183a31f761ce417086a700f205642a481b30316044c33a854500da0544214828712f2276ca37827508e226e44e783250a1632fc8424b0380da445439cc07902b215240d9818b02260b845818fbb1626055407f812b029e04b49dc873913352c4e03c82e102b215240d9818b16063eec27883a30cf62c4c23281570a5a10e421b8553050e266c87c83b325564bf2589c07905c205642a481b303162c0c7dd867b0d4e) (q (ReplayFast.packedGroup 6 0x12b439f85d3127d1cfe0a183550d5a1bc418f94d50d85174e35686f12732433c361864f255617f44f68d050336174c23c87df124e24c47e290dd05de142431ac66b0d3d174e5359289144512b650582b7830201b449e42b5863a12b41c193808067050c2e982b503020adc35684ab01e218d4336814303021ab42558719273203c427981090e7e1b1491c8fc502464354869832b0f220c747dd83a301d62fb42328479020a2f3c01980410b9a0fca39fc6ad0302050c25580f109e6042432589f717da048c86a90d306561e4418e83a301d611c40828be3008242ea38cc01d00160412100c5fd1f8a43740da820101c2081231ac7d70a6604b2255c49b0caa1f3485e86c5085a1c8496485430836340c67282af192d0ade0c0815509e6050c036854917f61bd41e882d70d5a2da45f786c3093612ac96480e708464e9429842b58ba618d40ac85490316055407884f30212050c35686f1219e192c327812321aa1c64195873f063a0a346c282b7056a0b9411c8dca895b050c25683208c6b174c502815509e601b44ac878f0b9227f431a89dc94171bc41844a0581f6055407884f30212050c09190d521a60cac3c883a308ca1ab418e89fd219e12ac81b49fd8d5a25740ac8549031605541c3838f2702050c35684ad063d257696d92c90d89240e07b90d68ba7174c414c0a716f5174e0a1806d0a9205640c58157015220a4481895d0ba61ab437886c313da0ab467c8cf5206527b664f8c9d2065174e0cf92ab20260bbc2e986f10d31257635686f1190a320c81986c2920713cc08489590f22434c481812292b33eec4ee490381ee2772414c1590a92062c25a814302ae02a4463806d120620a44ac895d07120e343d7c7af1e3125767a88e6b071e08c477d4959855a08d4487c90f07120e3472f490f9ce60e3c7274829921e20a425b843327b20e347c84829893625641c68f9119f220a24accf510d7a3d2a487c2b1055a243c25b84331d1d243e24d890f071a3a4464f8828921f39bc35e8e729207126c25184f302864564869879107461dcc4ea85432451231e9559279202520a63569032904b0e641ca843a8faf2d8c1e88bf08f5f08c4741477388da277456a89be8ee3128424f829a8e77134c22e415b8c1202cc238873b0fae1f643bc906902b51cee36786d10a3a1314260928e8cc333543304739a27a29b238bcb7901662c1a342c59103be438a330c4f3066e4352268c0b309a118f627992a487f71c5c8698d370f220fea222d22d08890f1e1e3845c8b9711c4059860b25620582256c6310942126c2928b8d020a084c0208a688837106ca488bd2883711e4a56441986a6182464686cf0fb2105e858906907f727b428a918087a313cc08483510cca417464685151f9d0f3627382d79f76172c31a412d89e6516c4f6412589fe42fa039c01300320e5c05e845c80db13c4036807300f205ec092812d0a6a153c3cc875d176e2b6a096c9fd05ad0496036809b00e601e40bd81250d4e13c491f82410c060f3429a854f0f1e1e643c985c90eba1ecc1fd833b2836512c4ed896723a204b41e889bc87f725f44bc84770c7a47448e0895912e60f460788c3c879b0f347dd89c4879b1e643ae89752836272216bc4f105ae1d5c3ad87c10f3642c477f8fbb0c9643e44e242d7976e2662092c74709e2262429a854f0f321d744b6941b131d01e6039809b00da13c40928675052601e416b85350a9e1e643ae8bb728450b5e27882d714ba28b4505813b0662335c83c83cd0b7e041ca278a4a879b106c5168a0b14b21d4c09d80b324b901e62788109282e01e4a1d87990eba22dca3a4079961a01e45d742d785ae296c8668a2c85af5254a0b8bac8527049404d81d78d4e15140a181d6825b13c45b8412580e61d1c03684f1024a14d42a787990eba22dc3d78b06824b13c450e8b7702122c0403cc33b223501ce03681b309e21524092817b00f20b5c278854921f203fc32589a70a6a153c3c8879b00e630f4736948a80e714042a489a5291601cc4144079836601b404d812502f604b42788079296904b62788549025a0a4c16bd48b134e14d423b854f0f221e6c33089ab0c9a470492580f1187a2572149c4f1295614d42a787910f3626ac5758984825b050c353854509e2152424d82f701fe14c4a4583fb134e14d423b854f0ee61062092c06d036613c4149812520a204ec20b85350a9e1e343c88d370f3604b4520864d1dfe5212096c10928761e3469b94450259049614981b3013601b4278849b079a13f416b8675024a28f451485350276153c3c68d372935049604d81b300da1a9c14983cd05ae19d427e81590a92062c278810907a250ec3c687911a6e45443cd90d3298a0494a4580f100c2400c325867f0cfa13042dc9199095a51149be832b0dc6180c85a8b1a895b2e4c10b8b0887a3026c0d9806d05260f3416b867509fa4a8424d81590a92062c2788b911192231c96183a308ca522c238943717b10b5e16b84f1296a14d42a7879121a61e6c3c68d3709fa04245c294c516a203c409d9003293a43da1e6c2930a9206cc03684f1079a28f451d8a290a6a522c09d854f0b7e458a1e6c1b300da152414983cd0a6a522ca4990eb291d0f360d9806d0a922f2c875948a852705642a481b30316026c353806d09e20a4c1e684170a6a153c3c787910b92) (ReplayFast.packedGroup 6 0x45ea5a9c33d12f12d4620783d5072501fe006800500fd2d365a98b4d16a20abc1508e1e96a72d4c5aa8e810556398a5aac2a30562399a5a9ce031c0e0a947044b51969a38741548e30969b0acc15682a71e792cf6006800500f52ce6978931d047e08a46bc4b2f8a5e05ba591c0b3021a058258ec5030ab12c4e24492a115aa0e9c8f080fb233650421adc35b0c812c3609e816e960f19947ac4b039c560a9c79a4b01a1b62672579caf31602382c1518e6896030ab41508e2095e73a0c71982a71e7d2b6e6ae83d91ef92abe00c800b01552a8600b8009015529ee2cc921694df1424282849694db10142314a6992fa09f44b8400f801e005405f4a67a6560e4a530c74d060d297e321829882c704ec086834302c5292e0248a498046019a520c57f0b420f6c31685c6947f160c0c68a39872628663b187308e7f286439f4a2d82921ac486091df063d011627e80448be717cc10a4a299e66392c7a74a25841a0c9c1478ebc9443288484790f4944313c41d14447a2a242342234a1f8bd6179c18f4a1d8a1a1a6a50dc04d049a06ba50cca19143608b41178dd4943728646dc82391eb9286611d823d046236ba39fca190e7e35ec11f8f5c8e7f08d439f4a199cb6362c1198e7c942f1a9c37386c08f5b17cc10844438f5a1edc8a890b10aa20e8c28884b90885285619e92968da70cd485144498cea1b8a223c449088e13048fa415f82c2057c26184c50a36147422590ef0da5284e1ec83929417388c71482af1c092816356927693fb04ec198815e84030cfc10049ed822619b44f649f786ca44f24f6c2eb1ee5275e09d86a522da0e8a100d08d1a6e080225ec16102be12f4a5c49778e524ac43bc84b9089125660088017017920a68d6937c8faf2abc550414b89ce4b92087c14b021d1f3e33892388f9313c46084773818e4fca2decd2d25090afe27f82be85af0e9c3e642bf8de2195486f415b8276423469b86a5278500ce019815b0a8a19ec9db81430d5a4e640be817b05ae19a488e913d0dca0afc4c2832b219e370436d89af135604344b8864f24c6139c2e589a885af00cc0ad85450cf605ec03689dd1f761e643ae89e702fa22dc4d8415b80da00cc0bd817d0ee60ad4356814302b6107c16b87c9050e16f22ddc97904ea16ea3e4c97d050e0ca41368cbe85af26cc4d789ab12e20b467dd83530f9d056e036803302f605f43b982b505a21f240ad89d7139e0b5c4bb8fbb0f9f18244ac415b806605ec036817d0ee60ad416887c902b2030430d815b1f761e3414383cd130209ec059860b1bf10f3619f86070da1056e4ef83cd02b625e23e4c9e913a6276c4be84db867e3eec30689588957050c356939909aa136c33586670a624edc7e2840109550b4615a89b3135e26ac4d486071f761e3416886d08ee71ab40a185490ee627542a1841f0cf6127c37a90cf1b8219623b9c9eb13620cfc3b9878d0da218344bf47739f76277407f91a90ee64c8c4df47978ee24aea1fcc54507f10afe2a293b702861ab49cc817d02f619a437290cf0d86193c7e2906d057e0bcc0959221230e2dea39cc545276e050c356939909aa19bc3398fc50d861b5493b467b8d5a050c07f87968cc316c482b44aba0d61b121e6c33f0f910b5e19f833b16790ad607f84b484c73f6c4dc420182be058428e84be83af13bc2738c06833b02cca5d406b81ee46fa019c54902b200cc1ab818b014e01ac33d8b7a80d701b4019806b033a05642a483570316029c358814316f62e340eb84e724da1b9486786c30c9e17f46c2939a83af075c1008fbb05ae1e64372875d116e29da100c739143e0cac08687c128e20de20ebc357148e290437283cc833b01ac019806d033a060405381d70cf620a20ebc4f30212050c5bd80f103ae198410081230656434c3c88fbb227a2dfa0ebc4f30212075c89e832b21a9075e279929917dd01ae01981d700da00cc358826306ae05642a4818b02864e6403586e5061101ae3588357014e0ad40a18545093614c41ff88c300d629dc5338a2514aa043419b84ef0b96284a15ac143148e12ac5bd42638066050c0ce80a704020cac0eb86b10286151424d853107fe20a495186451b090676019854902b20d5c0c54033828601b42a4815900660dbc0c582b5033a29ec53c86ad0f9e29bc7dd87990eba0ca413d826306ed1f3e24d86550f9a42f43628a57085a1c8423c832919c9067601981590a920dbc0c582b5067e06743eb84bd0976139c535832904f61cac3e7837692b31e34368cd37211a1b3c368851d277d067601981590a920dbc0c582b5028601b424d819d0fae13bc35686550f9a1b1485e842d0e42294c2a18329149a11c467247d780660cfc2e988a8833b0cfc53b8833106201ac52a84ef033a174e19f87530eb61f0484690b1095b4bbc25f42b785d21a7215ac0a702860424279820106760cfc41480f10246434c3ab88b716990806279902c8067050c036854902b200cc15a818b102e292440a8a47014e29143568b7b095603c452084e70a663eec82e89f70f1e1e4c50c864b0b921ecc33692390d8a12a42fb92c9073642ec51f860708e218ec13c89ff05d2080215ac033056e174c25682b5171a050c1aa86ad0de21b0ca4f831e856b05540a186ad0de21b0c86792c90c9e361415a473f846e36022e9c033056e06040a181570152)))) (q (q (ReplayFast.packedGroup 6 0x6264bc818913ba276c0b1898b0fee02bc4ec80ed0b76271449b84770cde46920c4c9db02c6262c3fb80af13b213c40c4854e82c7276c3fc878d211a058c4ee82c713be197c14542c78ff21e643ae82c7126e25e40b8941b129d0b1e09084ab13361a9c214832b0892180c2a2816313ba1fe43cc875d0fee02bc4ec836f01da2be40a189c525460dec23b915b0bee062c362912b0c96467c22985ed058e0ab464a44ab895610a639187f882c71fe43c68d370852277c35386e5227a44740b190530656266c49b937d129d10a65a980af08511fe63fb80af13b2276c2a884770d311fde05789d90a6a1a623e9d25706ed1d3e25d92548da713cc84a854e8ce70ccc1ba466fa1261b4a255c32f12f102be0578177129e05fc5af40af933612ac4ef905513161b9c4ed8541277617dc33790cb12f2180c13a8177129e0dbc076817f138a24dc05789dd0da6474c3ac8465188d19be3fc87f709aa19bc3398fc5241d12ae4ed8af913b605dc4a7833f06f212ac3a946ed8da21d4a34cc0ed13890bc602e81ba83131e643ae86d312f1058e0b185bb1355058e0b183591315058e0bc894f05e244dc2c6906f13361bb43fc87f70cd2432c32781890c06498c4ed897913b2273c23880b312ee058a2ddc17f13b21fe43fb8171129e1a644c585bb00661ac44e286e5219e4eec91d864f0ca617dc30189db24c62be423b89cf088618ea34cc699223a266a34cc2eb0a1a1fe43fb832302761a9c372915d2476193c329897913b6498c56b89ce8b77253c19b810d13360c8c8984447888e1e32214c9d9085224dc0b8894f0b76276a2e9c7530ba61efc8468667897647ca2ddc0ed138a14d423b85510f1a12ae368860912f110a64ec80ed138a14d4279854f0f321d742dd89da8533276c4c589d901da271423b8535053213cc49b81710aa247bc4a7429981da271423b86650a6a15343c6908d051728544bc40ed81da277c4ed84ab135609ec14589dd0cbe10a449b84f92812266c33382990dea262c86783390fa5199e25589ab01da277c333833f02ee253a333c28b13ba12ac4d58429126e276c13d80ed13be0de45b08756885303b44ef84ab135610a40bf866688530cfc2144667895603b414586f513be276c4d589dd13b2199c4cd90cf0c9613c432f827b0e39199e199945928f50a2e25589ab0516262c07689df0672276c13d83790ea642347e8897885170a2c4ed84ab135609ec07689df053214143778177262a253c4e786070c930ca45aa4299926e276c25589ab01da277c4ec8299129e0cfc64684170fb2427c4bc4299895626ac49b89d909e603b44ef89db027a0a644cd86ad06ba44ac18f91df116e1d6c858946f074626e423894bd139d0a664d5833328f60a643a9428b89560a1c255828b13b626ac13d83291df61a3c179912e8517276c25589ab04f603b44ef864905d60bcc4c5896305160ca40cd833906e639443a992c7211a18748b7899a8c93143407689df13b612ac4d586490c3a1b144cd86a30d561aa419983250cce1a7432d853d0fb61d74a3d466793b626ac13d87f90fee43741458efa8c9305fc4ec850d13b612ac4d5827b01da277c3fc87f70bee17fc2d486b90d323f143338649051a05c44a7833f0066266c35283250e9d1a664ec850d0cd61a742dc85cd137213bc23c863f0f6e42c4a3745a98d821a6434d85a922f112ae0be8937095603b44ef8b6313360d2c3da4b6382ea253c0c2803313b112ae07689df095627740ba894f026e275e0c289d88957276c07689df030a27642798b63137212ac4cd86a513ae1e341d18471139e52f430186cf16d31f6420b87b4895714244ed86f10ff21fdc35690cf277612ac6e0864f0bfa15ec2e6869f05de258c9fa82790336243a5b1c9db01da277ca37878d13ae266c0ba8033129d275e0ad87b582ea253a3bacf911d061ce61128eda8e471e643ae85bb95f20de214cd08d23fe25e2131c9d702b61e32079c4f30f6a0dd2076c97901e6266c106826325c20a644d5826d01da2774372877481e703b44ee86e5053226ac3538545028645549dd90cf13b60a1c2dd90330c9e18c4079815681db0a644d5897904c61514076898b0e461ce40a1835f140a276c14385ba8e7325e44d5826d13364b84106873912f226ac1368775850e3ae239cc6d7050e3ab2391c7f7065e0cec4cd8ff5129d03b614c826313560ca44bc826d066a0ae433c82871e321b9c36b89d91dfa03b417c842982e2253a14cc97904c60d6c1ab90ad06b2253c4cd898b25c2083414c89dd08030c9c95a42999316266c32782991449098e3fc87f704c61a9c3748b690bfa1b0a131c40112f21a9c4d5873913362d8c37386e513b227744ed84f1085248444a7813b04ea0cbc19187750e462b5c05685bf04c6273a214c40113561ce45b186e70dca27744bc89db13b2262c33184f10da63ee43ad89b9216252f421483a296c71a9c2a290cb0dbe135433a93b106c910063fc87f708022d8c5b4c6a70dd2370488290ca96c726ac39c8b6313351ce635380f50e72262c36d90c10dce1b944a789d90e8e27725b1c3ff139e25e44ed860b0806100417e821513b626ac4bc8275050e083475a4b619356276c3cd84f90cf21b2432f92150cfe192c5b0817713b21bd4867899b281218cc5104b61935643fc4a74b5fa82e24da5aac33f0da2) (ReplayFast.packedGroup 6 0x450c410864b09ba22bc09d834b0c8e23ba26ec27f09ba4eda13fc17911261bc433682e517c622bc1aa929305ba09fc3fa4be38de205e44498be30996437c3258bb111f619b45f088fd02ea214c1ac890502760d2c323817d10412f8e5d888fb02f2224c3368be111fa139c0ba885306b224149d5882101ee4edc457813b06964bda5f0c5410a0a4ff213fc56d002609fa481c17d0e3105e60bc88ef830a23f20bcc01d0aee0ae414d8bb111f6002c477890520de22bc14781791042041407b8f991c3505e6477890520de22bc5d888fb02f24f7c429810702760d0c471929c91df2ec4481882111f614cc273905d02f2214a471c8ff08ee11e447788e327a21fd2481c90311f509fe13f81ba977b19b45de4bcf872a0d145d68bcb9afa20825dec54702364ff25ddc1b302ea214a58acb4b065e2f0a12dc25b16292ede1988bc695d713ac5754bb1872a1f325d7c64505352e0e13a8b82895b13cc1ba87530eae1d6c84690d3216212b40914bada54e45ba5ced2830fb11e563ca832097270fdc1f983ab0bc12e461df846f0c0e2eec8f442d981e250fa14ac671052a0b625c5cd2d02ad2a1e54390889713042c27983a301e61e343c8874121a60b0415192d0970b056c8bd4b83a2221b3a5bcd1b325551d0e5bc874296ff496423584c30ef9282e0148a0a96fb0d345914b798b92052a5bbc06322e92dc674c8df704ae3aaa5b4d2c71ac61b1a5b3c06128052d8e1968f3696c30a3c8864b5f8a621a9c7f24b598b1e485a3cec59f0b8e1e7468e825903192a16003829c836307342d083d90052161c51f818d0bf64cd2093c04b0b4207340d8407b8b2249c2029c053024e01ea1f4c1c70b42013499b407d87d22a1403e4b5583ca438a5a9c0df050d2c262a085450de92bf601a931e95f700dc9304af9804610445054ad383d64b1a565c41113692a762cb8fb515a5273630086ab0115240e276810b12063eea04dc9cd153a026c5654a9d82e6273209cc10b0271026e04d818318652a4e0858b8485930c941644a87867e1b42542d3f9076d288e284866d05d249924c7d4110969227608a84e48e3719a48ae86a7247a1b94327869f0d86179486e44478c1a111c94045398cbe2852263c539216a4ba4263471788fa10da34dc5d715091a5e2d585dc8187030c4c745198286407c9dd40c382e62a7406181831705030e06182d30cd22a1a169cb8b0186196c5498b670a322a7419f86970e362e241698b7d1f761e3484694310d350b4e38b82d314451c6e03686979706060c4c74673867a3d7a28cc173131d030e4c780c302e62a72184d45d064619ca061c0c317061c6c28c8b7d0e2e288c34b8b8b0d4e1b741958a87061212d45ac80f1218d1a5e0618b830a322df438b8a2315262d9c8e1869717111c5e15a8a868a33030c5c1806d1712146438b8b8a8a331c6c28c90cf0c961ab436e832b0f021a6a44dc0f725ed14660618b830e362a4c5ac853302b242645c586a70a311c6e0618b830e362e2c3728a868e37030c54986c90dea1c5e34b869b944605ec4c7469795262d9c19f80c317060b4e27983fb22b203c407b84b516f9030e5498b6702fe288c0bb8a9d01862e2c16986ef21fe2e22169c177153a2a4c5b380c317160cfc38b8b7d09f605fc511889b113a0b4c5ac93f11712195434d86c10d2e49ec17a42d395262d9c18490cf1712192c169471782fe288c3c080f709da51cc32592f7171204ec37790cf16b1030e0bf8a2302ee2a7479c86e70656030c5be878101ee13b432592f7219e1c6a061c177153a1b9c79c86a70db605fc51181091526150444d889d093613ec36091eb01861944232926306ca2de438b8143224e482a56bc109281d2a4e0c0898e950f01b45c44a858a120fda509c19703260b52505c5831425277e0a486b106c20c7a1f2c4d9099a138426985ab03f60f942ee49dd9dd6095c75249db9dc60f6469d49d980523492376c6090dda506a4ebc361227926e603680008a7f3e4c76d82591d45145e32f89b888971ca43bc87270a7e0efc05985170895273e3b88530938b4f7c46f4681865e1a024dcc64d21f526ae7fb85eb209208524cdc49f0539262e4248001119125e613a897e92c709dc5744093812602fa4a7cafb129e2a4c1978a84929f0cb419a8a86926f0f6480047f98a8a4ea23fbcb0915120d0c57e47b58cbe27423cac143062618c2391c64b0f011a668aa87ad25c21b6a337c5dd0bb619b482346238cde188c7bf86211f0119be7c18f890c5a3e322ddc5bb260a4b8c75545bb9ca239f410f8e3e8b5313fc2d444ab94161e54a304429855e3982163c2a514510a6673582a91e590a4e0f7900a82c7079c9b740ed82c606244ee80ed015e26ac0ba894f0526275a145c4770aa1062605789ab03120a644c5828b13b202bc4d580ed20de277c0ba83d1129d0a6605789ab0f6a02bc4d580ed06aa0a6407881430de24e7214cc2990f22434c084828b13b213cc09142998d320a2ca1d89d881db058c076899b015e26ac1ac89db12f202bc4d589df13ae0d2449b80af13562da48ff418982fa24da076c163133606244a7898b068604ec49b828b13b246042798d370f1a03b44e28535239e276a145c0af030a26aa0c4c98b126e042c4cd828f03124ab44ef4189815e0d6c4d54163815e05f44d540af815e058c0c4829913bd)) (q (ReplayFast.packedGroup 6 0x181c9d344f7904602bc1ee8075225a05e42b9856d0a96239448685bf0f12185437a84f712251e2641180af07ba152c9d9890900da215a2a5c823015e0f740bc854b11ce23a4238878900da21323c4d2810f1a423487a854da76623b22a5c0af10460f743e4807502f21c9c299846d0a9a1e3484690f50f12224c2a588afa7662482449d12d092a4ecc37a8faf12411e2641180af07ba05e4393846d0f9215343cc875d0f121f8c198947b0ffd1e26036885f0a9716fc9e785f704f6152a393c0af00ea44b441193170e4e4ecc42d87fd02f6505c41547278ae615b448a8179123a185437a84f78c0e3eca1eec07502f2246448f891108e24a043c68d37211a1fd449193b310c627f40598886830f042c3c440af82ee02bc411807507ba217c48f892121ea1f648349219105e061c3ff43dd815e208c03a817907ba248c43187f50fb241a490c8833030e200a1eec5730ada02bc30a8075225a05e41ee884d10ce11bc2df86071dba3eb4428848b0fc50f7641180af07ba13d42df81831ed6201a1eec8ed21ea1f64834921902fe206a057c82302fe02bc40d93b3282e2132057c823030605dc0bf807502f215041cc849d0d4e14c409a87df077e0e5427b87e3066242a4393879b0ed6200c3ff92f70b7e11bc07883dd0cfa4f1425280ae911f046c58648699db63c6410f8f9085930cbc16448238fde208c0c188d2904701d446d81730a211b2e09d92dc8a2301b442442d382f215cc2b686070c2a124c7d8407585a61b2c28880750fbe05e426387fd09e61ffc23883a30f1a34dca2287e48d970604169c6cb05a6214c46f4817872a0e649e446cb85a61b2c3f7881702e6212240bc07505a61b2c40b851110d2234a365c6cb104605d441e482390461b2c288888110d30d2c09d91811a6e1cb43c687db02f221e447148238d9601d440646cb8d9215b42b9861f02f218341a4857305fa006410a820d1dbe0e1c77a44c782ea1f8a24cd3bd167110a65148429053101d60be807505a61fba03ac51105a605e40c0807482230e543e6885680eb0e5446987cd119e126427385330222231403a93d108ca232446b83fd0d964a044e288df0f1a1e440838113227a1a9c372874122a2131c447832b09823f0a088c8d3072a1f34467853310d234dc846811110462122088c50d177a0444447916f138921a6469846d2672233a411d22b2132223c08989c48a230b4c0c281830fdd0b4e16985111046060c3ef482382fe144628889150a220b4c4158869104604ec1988893113204341919064912714340bc8573093a0e5c2b687f927560bac48e86150c0e336a434c51105a605c40bb882a9047144442d82d302fe202a288c17911de0e5428887cd10ae3eec3c6908d10be1fd4433913d0656224a3fac33310f114460bc8823072a1fd443493df020e41ec3948d370ef21e347dd85110aa21f344574511872a144429a8d7d01da23c491e93d10c064f8c47247f5866205e4131909908e214cc3fa4869866221a4449c323212d208e16988ef10160cc40bc839511261f341318823106e139c33486e50d4e067440648efa76623ba47dc3951af923be1698179072a1f340b8883710461a94199889325021e348468f2f1019224e0bc8471105d1fd61ca87cd1219137633484dd17c10b4e44983330d4a505c0bc83950f9a0b4c42b87f510b63eec3c6908d1e5e20f23fac3330016007400c80130fea2eb442047f58dde0e543e688570242002c00e87f5020a03dc71a82cb1c55238e1ca87cd1f762432169c179072a1f3444983330d4a0b4c47188ef11ca3eec3c6908d1e5e21d2477c3950f9a05e40bb93dd06661a9423683a30f1a423479788791109238e0bb88cb82e61ff2169c3950f9a05dc9ee83330a122ef41698bad11310b4e1ca87cd066605e442982d30fb242c47dd83a3115f11c448642d3a2de21e41694893a82e214c4338173100d21e635286070d9d21a61ca87cd12251ef609d87bc90a715cc2b6861924792086a0b885a8c8f0d8c89e40bf86c60064009811b017d13760b5913c85db15040a188c282f30bb42a0864709ba20840bc88cb10d2505c429486982ee0bb23fac66d17c106f635681bc85db1fd44828179119623f417688af10d20c2447d486982f2232c3fa890505da22bc1ca87cd27e22402176c7f5120a13744108179119623f427983950d5a06f4429833f21fe435448080f705d91fd62a287f50c8d02fe0b980bf16191fd63fa93b310a51fd626e882102f2505c4654647a76e22ba26ec4dd02fe23f226ec4dd120205c4036885289bb13740b8885289bb14341ca8d7d11f6238c940878d1a6e1374482817911962a1c47f860910f113760bc88cb093a0e5c2a293b30ff21a9c4618853112604d47de42ed8f9a23ea0dec5470292230a0bcc179120206f413f8bbb11f909fe2a093b6837b22bc0de88fb04fe224c1ac8905072a2f2c0bc89010cbe05d49aa885284ff05e448092c110a60d6c5e78904837b00742bb829d115e05e4480856d0026128c326914104fe224c1478f3305da21a40de8e9d035621e213fc01d0aee0a74457817909464504005801d0aca09fc17682e3204e04145a6427f86b224140bc84a322822404326817504fe214c379935111f909fe3638a290d8227e4481932682f32ec447d817911260b943788359120a05d4429827f0226) (q (ReplayFast.packedGroup 6 0x40d2039c39900e505e6359817887e3442403a43cda79601d21d8c0970c090e468c2807485db18441fc41b7942606da170c4f321a909fe0868b06842f005c933407380e601d20d9c4ef28dd0626279915882f319c4a16415f867e1f0a088c6b30f9d02fe01e83bd08662a7c93040af88d2274a03ac075015e085c03a86ad017e0bb448a40bf8ae615b430a8217022201d405f817902be181c13f891c82bf0b8433c8b09276d044605f815f036604442b9856d00ea0d5c30a83910312061448e4391830a24520c4c075031205e2088c15f017e1bcc0d981810ff901d603a8217022222e210bc0bf00da057a0dec7770faa2e420afc15f037a01d40b987ea82bf057c0bc885f0ae601d4422856d015e219c30a81898c0e0b820afc075108a05e40af885f017e19e40c480af10ce1bd430393b7071a336a0c4c57300ea21142b680af0c29057e03a827f108904460c187ea817f02fc03a811104fe1faa088c183017d03169db886e817f02fc03a88b9018a02bc48e40c58d9202fc088885b00ea22e40bc8573003215b400993b71102031430f8c6c822302fc0bb8075037a22e205fc18902e606241f880bf0222085c43b817911ea11c403a88ad0c16057c8d388f9016619a407a925311220cac1c84217817e0fc40c48853042d0e464bb8b22842f05e42348111042e24840af8884842f05e4088839108d214d42a8878d22a2085c1d883cd11110ec623485350aa21e348a8821710e50e462b9856d0c2a05e4234853502220e442a8878d22a2085c444439182f2181c2a4817908d20e541cb86f108863ea47d880e301ba123c6f68509082a529c1fa411180ea05e42b9856d108a217c088906f0c2a219c30386f105c3343c9db4111803a002c009801902222104428817905c2214c43342e188d20ec2088c5730ada217c0bc885100ea211417088490c3211a407a88670c0e0444940878d22a242d4260867310790b862b9856d10be05e42348075108a0b941aa906f0c2a219c30386f105c20e420c4c0bf07e20622169c33506f106260c487fe82bf02cc306835312ee057a0c4c1790fe611a42a483950f9a0624429880705a6111c37887ee888f11a4940878d22a2181c85a84c10ce61f921f8c0bf07e21f941f883950f9a062440987e30fea05e405984db0fde41bc4038817088d136e1f888130fc605e41ca87cd0312206c26d8806903702bc3fa4813837a1fd61f880750fd50fc60c083f100ea229c1f8807502f6204c3de88ab26524c8c3c687f50212203e0b988448feb34dc03a817902e62114268886e87e306f40578179072a0e640c093cf014e17dc21b803308ca219c424885f0c0e110c1f8863a87631994424885f02220ce430383b125010fc613a883c817f01d445f80bf037a218a170c0e71f6102fe05f880300ea22fc0c18033123102fe401817b11ee05e403a88bf100609fc48c883309e606040b9929f11b6218c3c681091a6e134444340af8286151435888c280eb02fc03a80af0302200a05fc3f105c202fc057806d10561f9e08491ab123a42b41ac864b19b222621f8c185015d0f762bb85650cb242b205fc0bf015e06043f142e182fa02ba05fc175015f02fc1ee80af104601d417083f11196216a1f8d3d502ee1f8a170c395072e0004170850327aa1fcc243817f07e22d9c3ef42e18ffa1ef447940bf87ba208c0bc84f1017e1fd440b82e102e20e8c3c687e31a6e48ac3f342e1902e13c41d1878d1a6e0b84854922b101d0b8651082e10016007400c801310824ecc45140bf87ba02bc4118179017e142c9dc817b102e288440340bf8fea1f7c1ee84f1104605e440b83a30f1a34dc51090a9017d205e23887fe817f02fc3e4c8af10bd02fe1ee84f1104605e423883a30f321d743e4883d10460f74278817908e20e8c3cc875d0f9202fc44447f587ba13c441180af00da1ef40b9885f10a249fc3cc875d107a1f2619790a28f7b029c40b42e1865a198c27883a314421e343c88d370e821e6c869922b28721c9c08582e125a11c9e40593b3106d153640393b30fc513de28587f887bb01d441184f7123205e405783dd12223eec3c6908d0a9a248c35283331e5e221a2a6c075104613dc48c8179015e153441983dd12223eec3c68d3721521c9a2a6c3dd1222142c48f891908e24a043c6908d0fea248c9dc88a10a9a1c9e9d988628a9b0cb43de44f780ea13dc05743dd87ba246427bd3d510050f761ca8d7d10660f740788323282e218c9d98923095b0ccc25643dd872a417a057c82300ea05e405783dd09ee153448c88eb09de23ec419946f0f1a34dc84690a90fea218c9d989228a9b0f7447d8823015e0f742a687268f13216c00088f28a9b05e403a84f709e211c41d1817900ea13dc3c687911a6e42343cd90f50a9a206c41b8789098a439a3c4d07b2766202a2a6d0a921d6152e2a6884c89ef23a448f891509ea11b447d882f14420e8c490878d1a6e42a49d9885e87bb02bc27b882307ba152c4748915121a474447a454b815e13dc985848f10460f7403a912d02f2152c3c4860b10ea0e542df8f9f10ee0e7443e478980ea4c2c247912d0f1216fc8d38fac8f134c2c24788e711ca2384940878d22a205e498082fd0ae600642b68013042a21d430c832f042e27747cb884d06c606fa2a5d30b091e05e41ca85730ada185437a8fb11f46) (ReplayFast.packedGroup 6 0x2c4e4c1832f12d9030693180c0857b0af41218306960f039421e4b03a6522efc9948ba3265211bc5d94a5388da294a56ec33519852b2e1ed89629593122c2ac47558eaa0dc2554c0b316fd2a7ea5e83c124d6498a547cdc3071a376a539c52b0d811a7e2d3869e90ef0cb4191828f06e621dc1854a1d85d619b450e4a61a0c2422a392d22b041a29843924a5b8166471a302c26d0c09166e2c8859b0d3928fe71d8a2d84961972514c38d1e31288619c84f306ea284c84049fd93fa286e0c080ec8da30d4c30486d09427144c92b49fd97b627f4564817301d927f66158b3313fa057461749fd93fa30a4615884d14b6042450984f3185a44f419587c128362cca509c12100f127f60c180ec93e345f484549dda70a1cfa43cc34b10f1024e02c84d30a62115c049450f896e143a4eccd5d1d06074c7c549c58322065c5a6499b9c2a3c1c1558ef692ef4b6495586c692c7012c2d0930892bf257c15391e692bf385c10c8e10929f088411682ad1c19248676b82531be9227e4788f19113e36f248aceb11b6e089c78849139e1a36cc1138eae921b08741198ed291e323c476d82331b511976a2b890d0cba3c62486cf450436397a484c3970732116c03a45bb8b762424486821b046a391a486ce5b045238e2484c5bb260a08ec75f490583e64e0a481c903120a36b411a8dc4920b08fc1198f0292073bec6e182371e952406046904b11ff17cc36148fd8d5a1eb229bd2bd204d13a629b84e891f7154c3d686c291f31aa432886c091ef1f1493748ed91da5124547834915b923d697588f51bb2087476c48f58466086c6d348f39f923852478c21d0436376a3e7c7cf1982317c1138ca48f9f1f3c656823318b51f3e10e821b18c51f0e3e188f111e608743e748f391e23b541198da291e308d411b821f1b3123be1268e948ad715ac33b941291db512455448eb8a02238e2f788e291d3087470a48e79c1e3b241558eba91cb08441078561202d238e5bc90b291c32c0c73948df8d52468c2f948d78b3649c2467c1df2015176e2c885da84cb050c18f420b815a082c13248cb92ce11dc4af48c988e202cc4bb48c58d4e1b94361460584f6258a0a6c21324ea08440a6853081fb253c30280fd06820d3455140fd81fa2a522f6c5ed02dd230e2ff843a915f04ec19887bf06e905261b08148805b161c016839291571c04453c70b0139228e2af937688c3008c2304899819627c231cc7b30c71224e27f84e485970b2c27245dd8b2207bc2ee489183be3fe2012c04b031a0f6c012872e911349b497f84e709da29ca443c4ab04120a62442cf751e7e0c1476d488193da225a0dac1b505b921f614c812b1699069601f81a490ef1d2c3a947bd8942266a3a7c6a506660dd4841874f0eb51bce37987bd1a0121d611b8cea90e7320468484a519fd20f60e5883c90df126c26984c9291a40bc01b83f68de71044379485383ba4d82428cf090b8d1d462948527093e12843a8831f06420a6c1628ca88fef126c25080350fed1d46655849f09420a746538751190e126c65482a3054a214463d8cb5007e041417992de90a31d4464382a3054a31eca0f8cb4909b05ec076483d8b42286a41bc585038e16842e347f580821fd2417c0e7092d208e31385c69037012c033424f849e509a3a8c751055e32aa284c3d90a111d4665a87510d7a32da3a8c7511955205e29481569027179430c480d8092019a3ffc1e326bd1fde09481048feb149424d9241076d1d4611d82211965183e264945e8b47168c99f87510c1d1fce22087e5a67e1cd438a80b48f9f086c6ea47c38f861f3c6c982291b5d1f3e11f822b1d551f0e6dc8eb3044e3c4a3dec41519f91dde2af85610c2d1bce2098cfe8ddb01b455c46b3893614c234cc013003202f2274c4e9221519ce4da84771375187e1ea8aca88af150c26984570a61137604d8c36894f0de483086ce890b0d943bf836a858f05542554299858e0a6451444298706033c14342c7858e10a2189c00d002e0064044900486230c4c18844818dea1a3436243cd92f609d44f0439d9b7636ca0a4c14924d1057619f86ec820f498c91e40c580ea0314083887708fa0e541cc8437072e3fac064817700e5041e1e680c5110a01d42a183950d4e1b9c46181350c3e19a491e91d30a0a13743e6913d17c2180c2328485090220f443e832b020e21d429b84e902ba0e7439287290b921ecc253864b24b6460c7cc860a8c3f0f3406286e7110a15b42b288870ce621f434c85590a06187a34cc8870ce621f4062888500ea15b42b284810c3f21d42ec85bf073a187a339c0750a8603141e686a711860e540a793c48c3f0f3406286e7072a3e9a1e6c0c5079a004c00c83f102ee02f2062c88500ea0e642b983970ada22043f2861f10e6031430b83f11112116c05680bb090620f443a820128d5031644087e50c3e21cc03a8543072a031405680bb107a19cc40690bb276e21dc437943b213a27f2339c17b0fc903163f280c502f62032062c8850fca187c4398881276620f403a839927da21d40d9878d1a6e150c85480c48ce30f646b0461f83021f92308d3cd00e9182e3f787ff04ea1f921d2c3d90749174e19f85d28c0b253c3fb455186c228b2284c029147d098e198826289b719d434c44c18b0e2d42223c7bd1625085e00c821687f301844ec40c7818e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd061e9840485770d046ed809b0a9210547c282bb08251056072849688270384166440588220f1e2c19000874315fc20a89368683026c2a48341105e3e121a0cddb068202141d08f8b1aba026c2328c2707b60f1c23b8411137a3df42ca909b02ae14b4067922308bd0f1e1ed802318020274313870d1f261d9457c8f7d0b2a488a042c0850106041c76d43a18b164dcc76d82231146177474143419aba376c04d8f9106820e840738f8487433e4420983a11f1618b41ed8c008743026c61384651f224eec11e822b1d063b6c2ee93e51fee0f1a1a0c549092e3e1420982cd939211e44da42cb8b2a485a15dc41308223e4457d8f7c84e3357474189d9038a162c5aa8ea2837f3c6467a8cf91f2221a411b81af863602346ed416d86de09c20b4c4ed2371013e2d2804f035d041e9988e008137041c04d414587422bd45f98273163d041e67a8cf9241d026e0838177013504669818c0908ea309204dc09b068205cc083409b820e05cc4f0809b1f0a06fc0a283c102ea26b408c83cd0b663c647ba828914460ddc0b687531c023f6422e908d080a3fdc0b486171db616c452f41bf837e271a0a2c11902ea05120dfc4750ce505ae23a89c68137125c08c817519ea051408d8171013619b453790848137051424b83c119f226b41e685b306ee3dd43a9908d02d205ac0df85391ea20b347f08c432842026a0dfcb85178105ae51991ff14e905a65a58b1121ea2d220a2c3671eea16cc1658b57163d04664f08175028a04644e38f8508ea26b433983cd07823c647a8828903ee1a6a08cc1450cd233d424b8a6f210a046c0b58169023105160b88175188e0d8c7ba89ad133a0cbc4bd41199eea2c3436f8e01028a138c08c86130dba06fc3578ea3053e097c15d8f3e868327842498f850bf2271a165cbc3170e0d045a5410788a2141c396872b03060b2c08386bf15be31b235fc1830d7e24eca0b899e8d7f285c32a864f0c9644f4195818301da1e0433485050d4e1afc91e818312661f7c3ee892d24c604ec49a8aa91251041e1658107030626cc4ca834b18d9041e165850503061a9c3348a170d7e193c3d88109135e44f419589a70fda26543f78971020e04ec92c89a88597060c3ed82cb12ae32044a342cba47a23142f28a17227a19a4282818319ea33e43f087e320d630a42d782cb1ea11f6e0c189488e571144283872d0e561f6c4bc8183147a2c04a0b89a0948f04ec5ed4a3d8002137432f8b010212421a4bcca3d0212060c4d8800125891f6e3ed818312f22b845568c6c92f3255c88c89468fb72adc551836b15120d247ba472b88a2141c39687db148e04246418183162a321c4d0813b12f21caa643d13313722662641c5070e5a1f6c0c189b11372269a623c2f91ea1291e39687db03062c0251eca3d0002291a580c93d000224ca3edc18312921a9c61491b70efe180c3ed895294bf095c75147db86561a9c36185f7142e192c1ba87570eb21e6c3d989550eda19f431d87db08ca2c723edc94b12aa16fc4a9472d988e1a9c36186c10b2630a4911877e8a0f06142838451030223b44a889e1127227944ce937d0e5a1f6c8ff897a8a0f06141ac90ad14be3cfc0c08b0088a305fc228817d188d11460be86a71906141c2ac86c319ea30a43bf87f90b5e1142614c0fd1851320e641850d247a19a435386c3264a488a641cc8302f6278c642c9b9138d320e0bd895099030ccc63644518bca114263dc32f12852ede199894695bf0cfc9b44aab955631ec5db8bf895572ad456f8333155531ee19f834b173131b61b58f74988f0dac6234b058b2a2c1262dcdc31cd6088c7614b058e42316a15dc2bb1609317e73f8dd704463b5a62dd0210c0130de62d837f186d316e7a883871e8d311e4768f749873361495c4c37871a3dd25abc349069e2d5a617d08d23fe25c2616d08d1fa225c2615c381070a3bea5f3cefb045e39aa0dac67703691db64a1827512a517b62a385ec8abb0dd43b68757098a157205dc07501760fc20a3c14702dd2c4e5f38b12857b0af43dd445188a21862614c3651ee930469cb894297f7198c38e4bf1867a0ccc4b74befa2fe50e25b0d05b0cfd09c61388a68962b0cac8db93ee89f709d450a833d22210e4627d839500ea0e4485986bd26291db61ba876d1f7d237e4bc89b0879324241e44317862e237a189c00506250e962c183a48d6b189c35a4a41839a2902016c4150059130601484c0842f003410b40d381a6444a1a1c34316c116a632a85a8940b050c502479d839a1e7244dc4ed113516ce2d98b1487d316141f446b584ba4d8a28cc6b50a312fa62f083f697cf0cb419a896e97c71c849eb48799f9a21e25f0c41f23792f6e198872a970b31245c28c4c979f3d34761825d1bf52f2e19d911e93e30ce44f84bbd801e05125ddd08306ea131425d914c975b117403a4b858d4a2d42556c333067e2ab25c1c33b04da1f4a536c33f17090bc617882dc8b670cf45c1449194da12421d4c43d08720ea48fc42f189ca16cc1784b9184ea26025c1c33316212dfe6638fba96f30cbc3e94b678b162d525a8c609067a2e0a15ec7410e960af2554c6dd06562aa24bcc97913cd2ce64d0832f12fd296e2378a5a9667452c9684b2f8b2a0fca591c67506c61b8e35386e28dc337dc8618eaa8dbf1b8436f84e3165d1afe99286530d7d) (ReplayFast.packedGroup 6 0x2ac9a641078046041a127c59f1aba103421884331f0a3df456d86270b06214450541e380aa3e2c027809b00a21054016840d03b24e2c7fe81bf9bb63df456d8085078d0156027829300a3026c7c9802d1d0601547c580511d4606fc70093311db6088c6ed8431086600bc7c28f7d0ece189c1e987a3106d06fe74180551f16014475181c701363e4c016840d267e1cc43858763005e376c042802b013900be2c2840d086210cc7c28f7d005e141a028cf9300aa3e2c2cf8e830b0a026c027802d081a06fc76d82231bb610c42198f851efa189c01783d307261d843b387870f461ad42e38e0100a227620dfc0551d06026c7c9804f2662380412592751bb6061c0f193610b6a118c0d78f850882066c0708960835f039414241879f1600b42068d5d13b201941ed8adb085a3e1202ace8301363e4c027802d081a015475181af1db614fc1118ddb086210cc7c28f7d037e35740fd8186837f162401781c500960f5451c933c835f00b4027809b1d0601547518f93081a4cc4700804d04c206bc6ed80850056027438687090dee1c3c99f80b51ea207142208d5d1f0a0e249b241af8496026a02ac58b1f26103467a8cf9207e07942d68b551c020f3ca5e8075035e3b6c111825d010e376c21884331f0a3df4220802f0b120e4c3b0870f036235741f280552322044c33741b1809202d20d7d0410b5a07940c9858b0bd61b347b281b920d604420c3c0d70509026e0278f910136061c76d822528a9061e9658f9119ea33e4741823d035d026e7c98f91009e00b42068d5d035a061c76d822b1bb600ec9d78f8b0afe18840d88673013506c69d78f8b1ffa10bc0ec8f851d460f6c3ce41879aba013c016840d03463a8c0d88f8b039a16cc6ed8023030e33d467c834083630a4c02741ad9d063e441128edb047a16cc6ed409b9aba026c7be405183c6014444c94bd0ee5023e046831a809f013c0df81ad006a165c04741ad947e06fa0c3ce010106041e99f80ab944e0272047d02703e23d4203fcffd1ef9013e78c802d081a357403f80ab020e3e140478ddb11e217ac0278f8b03aa0f6c20280658046020c4558a4a809f35740168f1900fe02ac0838f85011e376c01188f1081a33cc67b85b903623a8c02581c9049e3e4c8ef8e0101d2020c126809d0e1a1c2437b87030e1e013c0d68a4900ca02d40c3846f08da279c8e989e0849f00b40478ddb0046103412787310e1602740409018836317ac2cb81df0a6d023e219938b1efa070401483d5011e3e2c319858312c614e2083c02d081a10b42188f7d1bb623c401485eb03623e4c8ef8e010092020c04e870d0e121d943878a0b1f16041c2d38ea3049a073e05a843f0c3106c601684311bb610b47be8029081a104c7c588cf1d46012c0e4824f0e621cd43858705013a019c04083cf28ce1ab43608f5103e61a442ef41078b4e179444881df214e037e7ed861881573c647c880ab046e376a055cf9100fe3c6443490591f2617bc7be85871aba00b4206807b1f16075404dcadb14163c242d2408f920a3d4203fcd5d005a177471d8f191d06073c013840d086210cc7c28f7d0b120f541c9865d0ed21c1c406810680733a0c1188f90805b026c01681b101be0acc01c8e8303da4e2a01cccf919ea0acc06f803101ae02ac1d28f8b011e02240a092431db600e47c2807f059a228c8eb8b5e80ff16147c28e011f26189c22085e304ba3f2c3d487a100fe070459e812f1ea101fe2cf85a30b8e3a8c1e781e300fd0e962c589cc8567037c06a80df0566165c0188cf519f20e92159c0df01aa037c01892430cb9037e67a8cf90d7e0acc01d938b275e165c0e081d91f16488c7c980df1f0a189c06d8f931d4600ec92180ab1db614fc04485e31c0211042d140df81be0e964e680aa85671afc6ae8e83004e0acc7c286df1f1627641ed85850e56032c700804900ce1c0438387630f160e947be859524463e4c2cf8822874b0f6c1d28fc10b8e156c2cf864d1f26440c7ca472b8dbe0acc7c28cf519f22abc55082cd07e600f42ca80bf23e20f0c8bc46df99ea33e436f904c85673a0c01cc6bf0a92037c24988a30072179491185930d821a9c30b40398e56164c7ca86c10a5650a404480ab00720acc719472b99ea33e430086df82a2408235fc9f914591abe01485830c2720349839342836300b40d8861325963a0c7c8803101ae490c39c45dd8f5e3e420d8c02d0bba06c430946738382067a0d8cd5d01b63e449d78f8b0076490c0558edb011238043398ea304ae06c43d28f7c8ce700ec055800d03b2409c2af81ba8c2700b443493bb120102be05789c88bbb00b47c88e83044a3b6c2d9c08d19ea33e418d45a58c424d0229ccf5103b63a8a016c02d1efa17bc29c434181220c6a016cddb005a14e401a83411e3208dc96c8f90882b165c57e43418a724b2c01642bb81060d02016cddb082a14e40168ad31ea100b629c8d5d1bb60aec1e78f910b0e00b43b387690f461c1c1158edb03463a8c2d285b31f1607342d08a4b0b8e380431091df1f2516ce0f780e7050916961cd829307e514e66ed8cf519f23a0c29c8f9104463b6c90785528a7308f4741450787a60e4a228c1dd268d0aee6ed82bb082b3c6411b8f911c764584478441383aa087476d85eb07b2160c9a187a30e0a292c202d03b1c010b3616684771521)) (q (ReplayFast.packedGroup 6 0x3caa3a2c2271d5903e628080f88e1327742dd40f9820203e234fc70914ed1a5e34986968cd70e5485d8074859b120c9e9416b859a26ec0b589e08b5719ac34f45218a4e14842d59178869f0d3c3a2470da8a2267a34cc70d12c9047608e89e68183256434c80c08e730d54132463588ee25d214bc299052e12aa1a9c5cf0c690d3e39c8943069e0d4a3a2c99312ae0d344c0473986a20d4a396c5350a6627f208ec11d13911cae642895080af1a9433280568e1b25ec13989e086a725b41a989448e13047452e43f18d320fc2381c2371e1d1c066158f508def15b42b9861712111b8632e89011c751b7e24d841e8d6b2ef45d7446d88da11c4529446d94ca11e45264415882a11dc35a441594ba11c452c43e58d1e2bca08cc389145101f62368414806f00dc03e40cd82320f92044c0cd011104fe250813e808f075402342cb88660b2a1d4c825075111ee23d8a9e8d9b253c4af41cd839a258a049c4d9012511860e68460804b073401246bf86462d8a35ac46914c91a2e7fb85530d151abe3a687548d1708441079385012a10ec2b080050d660eea339c4f31665174e19f85d28cdf434c3a2862d85820aac5e44147a7ca051c10745d38ea6174c69b908d0a2a144c9e042c98a2a144c16446199c323c7c2528f2884f309bc13c8ae48c1b139c9ab45e3865a0dd22eec7530b731454289874b059116d61b1888e8b67083420045a58d4a2eea2d1c17712a9146e086851b2415167e19f91170f6915fe7f5941d2481156ea0b8ba482bf1f5c0af44878a82121a186c6a50619121e24391448a7f158454d415f82be4d2c5b545379366105620a894882bf057c29b453990f2486229bd34f1529141ea0d906309a111b619f8bb688cf505c4d1445d8cca421a210c109148d10561a5899488272c04492440b88ee269a1e3c58b2446169ca648812835b06b41e3440599124082057c0af13c10fb66fa82231bdd0e961d28d1487cb309c60c8c3108ce30ea09fc13f0a610f1e7bf8d5507b23dda08ccbfd02310e9669a82231a450e8610e8dd087270e5c1cc8bac80ff17ac03f422f992232fc1178c60811302249004343a64e1b021a0cd751b9e12946ec42b38012006c08242718c9e438212ece7b1ba6088c769424f9cea3b341118dcc8373055c09e818a80bb077c2c8805b80b606e2028c0510dc1016e2d6935d00ba016a124c97d13a618344f442439da24c6c6e840c7818e2dc20f1c04b149106be93a861b20ae477c0d741c78342067c2b092bc80b7016c33741bf8b22408a0d7c5af08b906b60d68f7907b6354a0d6c3d307aa355a0c7cdfd1ad608f46f7418d8936224a0c3cf811cf208f46e8416f81060e820b6c96702da26ba083c5471139037e08a816e8197102c01740c7818e37d41218df2818f091c477409b8106041a042c4d50a4e1b6a02bc10d068501564a0896500da25a2029ccf119be129463f4051924209241238dfe809f08c47c3404787b21aba017c1510a6100b6027805100aa00bc20a85971aba0a4c7c5802d038207348138ea300064d12016c04f00a2015401782931f1610546ae802d081a014c6ed80850046011c751804b00ae10b47c283db013a22cc0334057805a10340278055005e10541498f8b037e014e9c581eb1ea100be028804f00aa00b467a8cf91d0600bc0e08f5100ae35749a48ea3038e3e2c2c583e5214e4f9c1f6868b09ca026c76d81ad0062035c02940579d06179403081c513b209c475185a7207e037a017ce8300aa0144027802d00ae357404d8edb035a4d247518e8301ae031c70080cb1f1616840178a19031d032e0fd8284818f035c0f180c680af3a0c02a802d00c2015c75180cb1f0a061c76d818d035b088c6ed418d8096009c20684331efa16241ea94c2830f01540288cf519f20654998824b203249d47008ddb003202540c3858b0b4e4812065ce8300aa00b42188ddb2622026e02a80510bca33d467c807f8aa61ab40a6405780c2014402a804f005a16c440983ff00fe015c0dd81e11ea101fe027805500a216c4409802d0862431423d8ddb1c022d9c0c3405580a2013c0168f9101363e2c02a81ad00fe0704069804f0196357403f81c1035d032e03f81ad005a013c0288f9101363e2c02a8ddb039a3a8c0d1825c80ff06b4016804f00a23e4404d8f8b00aa01fc6ae81ed0196034e7fe843c819707b40d7407f805a013c0288f9101363e2c02a8ddb0afe008c03f8ea301963e143168aca8197026c7c5807f1d461684016804f00a23e4402a8ddb0046103467a8cf90196380404183a1013a3df438684210dee06340c7825f1db63dd418892e08197013c028802d1f22026c7c580551bb6477c12e407f805a013c0288f9101363e2c02a8ddb035a07647fc81a31c023b6c04383a100fd015602a8e83007619cc02a8e8301964b2c6ae40cb80aa3a0c20680471d46032c0698f848197416476d840d085e3df4284825701963802069ca410f3e1d8c50585ef1ef9032e06580d303c705d4143404780c216c40ec81bb1ffa011c7be8adb141600a4996409b809e014404d8ddb1f22078c741859103de093c12ec22b1db5093e2f8853683c7013c028809b0157376c11e8f9081373e449d78e8300ab416439c4051809e00b42068f930136014420a8d5d00aa3e2c0f18ea3039a093c6ed80850046041c70093310a7e) (q (ReplayFast.packedGroup 6 0x2ec0788b4d07ca486a1c0c255059a0c640bf8269018a20441a4c32314d90c6600982ff059a09540ca819702ee219418c88c102864ae218cc8dd04d20c8c09d83cb02fe20d217fc2cd002606540cb832b06320bfc46e88c1066205dc43242ff832a065c195831900260bfc452834910e10bfe0ca819706560c6419e833310d90b3600988d112360b3419e887e859b004c468891b04aa09a417f837d059a29841b942cd8026234412a826912360b341bec323018a22d2166c2ff06e61d4c84682cc85ff1a8c352948911690b368ec89171102209c5dd80f101ee12d4483429f82aa030212ac0c102aa06440ca85bb04aa1af44e242558322065c5794225832203040cb8155243503060ca819125f9004e060819503220894134838506fa004a112c195032216ec32e8191032e0e0416640c58d5a5222060c641032a065c18c80c1018a089410d82210322243a112c8bb118215d40ca81910ade065c30b886d0c1239241508ec0818b06540cb83191176190446085750ade185c43680c50c123b5a062c195032e0c6445d88c10aea064c2b7861710da18247b882551d4103060ca8191032e0c9c06080c5053e398c11282ff110a0e2c166c6bd05310a7e0628327060a3d1c1c58f74818b0c9c0ca81971d860e2c44240c1864e06540c8819725fa030471f81550d9903060ca819101820c1472982191ce903060c88197219102ee3ab90d30ea6423469b91810cce456203ac4f305a6284c4f840738abe42aa00ed2c7033e00ec3e1401984723912009ce730e020884765400b80260604005801d07e1002e2b2800b0026404c30886e90c820e0c3704013803a0064009851101890076009817502e61fba00cc013003205dc0ba88d28033004c05d83951afa18440628019105622e442d87e711a5006600980c501760e440c2898a8027184406280bb00e6004c45c839102ee22b40008844802701d403980c110420e5405d93d70c964f1407880c50016007400c8013282e0c8c9f8855d10ce0cac19691b71081030603980c5276605dc9f8891c80eb01cc05d83951afa20ac1c88177018101ce03a80bb072a35f4062807300da4fc4393407380e601d4062941727e21532039c0c500ea01b403993f1017603142a590eb0f9101d630880c50fd601b44074073817601cc1668074818b02ec0398395018a24640c288db0c2235f40bb88bf1066505c43140c5817601cc1ca86111afa22fc41980c511b6505c4318173100503160398611117e002c2bb801d0032004c9c8839312460d6406288a1053e28921c9c07301760e546be883309e6184445f86a502ea218c1a5815b082e1e343ec83a30d9e11943018908817b0cfc2e9837881770e4c05d80bd07e10e6618f8397871e16ea1c9c1810cd6184405d80bd00e6060c0bd839711121cb42a7878d072622fc036884487274234039839310c6212487a8866872701cc036815b124502ee05e80bb0c22056405e80731006201c07687eb09d60e4c8ed87d50f361e7a1c9c333098e1fba09ac33d23b102f61c980bd0d4e01d42a18399093a18449d98531026a0f7433580c5072e19ac39680730ada218c424885f108a13c419782750d6d15b6039806d123e22fc46d832317950f7605e83930ffa0a1c1ee80bd0c16004c00e86110032002c9c893b30d4e01d42a1849d073214c41ca856d1092215c4228325005e053c7b685738d7a1f0a2b6c3dd017a182c009801d0c22006400593910d4e1fbc03a8543093a0e64298861100e60e54017814f00da1f0c48888bf0d7a0c947b643dd8d4e01cc8a086c0872f01cc3c48918872701cc8a08a16818301cc40f88330002202a05ec3dd00e701cc05e80c101ce0e4a060c0bd019e01ca05ec56500e619ac2b986010ae6006410980730f860374064839280e72ec403980bd00ea15cc2bb83970aca15b430086110e2e10c4a67839323a61fbc3fe86f72766030238bcbb1017a15cc2b2856d00e6180438b871903711bde30580ed0fbe201c3f5853309da0ccc35bc3250fa515b6039856d050e01d42a1800b0732127400e801900261f0c9da93908adb2ec403986110ada1fbc19287ea8adb01d4016860b0a860e541cc849d02aa00bc35b82871eda03b214ec23b1cbd01ce14e8aaf0ada10c403993b30ded15b6462817507e10a7630886f1072a1f3405e800b0aee007400c85650e320a748098b5b0712238205ec17102fa184403a854327560e642b98397003215b400980bd06ca118c89e86168e2f01d41ca83990e2d1dce3b988691d7208a479547b18862156215ec28f0646193457582bd17dd178e278830b865a178c14787530eb61d2c858830b0a9d1e5635881430a8a1e5495145d18caa46522dbc5d10b6d1ebe090818a8f531d5c16947a5821646720ffc5d303fd1e8e35686550f9a1b1481e92608f4319543e6813d0a8e126c30e86ad16091e7e32f90f08f3b139c299854f0f22434c0b447878d4a0c8c84045a9872a1bc499085a886171454289830a8eeb174c7e3477390d2086c11a8ef2863f1dd418f8e910452393218fc22104763bca171cb9724a22aca080c31f058a4ae2050c0a1200d03e6080850115322dec089817b01f20b9c17191b3000a0a045ad47678ece359c11f8df08ecf08ec11c8d6c8ec7086c6b784a51b391d8611982271c1a129475747558472089c939474d847e) (ReplayFast.packedGroup 6 0xfc40b584970bd63edc72145db82da0de22eac6f127d116c60b8817b12a515ee1f885110d3915e65588325154908663a88579043608646484579997e0884645456783d60e342b34577846a379a2b7c563054638341138d708adb0a8c6b7456792ee001401d854d113d067e6b1819e8acb16b42ed45638ac636ac10d8d948ac708cc1138ea6894b1294119821b1a2115762ae8233044e3aa22aecdad0436365a2a6d46711fd129668982271a65067e5b492c725da067c63b838f0f85067e0cf8007000a06842b18561258e45dc356855d05360d549ed439d8a9a0e7411982351bc237a42528d768abb1ab49cd434191ea15747b68341043a38442528ece873b186411f839c8abb1d843b1839c8a9b3db41a082371c5e3dec2528f8e838f071c00e45219f0239e41188f0e8017002c290454b8016518a243c00b090d041e005810681bf002c06f447b801611ea288c00b21a1131e005871a816f002c05b41158016045224ec00b131d0bb600582ec80e3002c038446f8016443a230c00b2821045e005811687e3002c86e43e5801648121eec00b0ba90e5600592628727002c8bc4391801641aa1c5c00b220906de00581b6870b002c802438180163f721a5c00b1fc50cb60058fc48633002c2bd401f8016007a101c24b1a79061e0c38203047608fc6c340d781ae2c1a027c3191cf6013c7884319863208b411d8f2686333a3411a8e5885ff3c9c788823f1b6d0b9e36b877685b72b440008c4085af3bec78382af1c9d0b366a08498857b106c5e88be508de2fca159c50d0d39004e47382b30556004a159c8e91ae50a7e2d8881284ab392411c8da4815702ac7418d8f047e3a42055c0ab047608e46f542039d1208e46f2419387b21182057ce271e620aac7b3405783ca016a01bcc95192e14c2009ce5d1ded004605785f9002211c44e340118bf2270a004c0130012064c0048013018a229414f801111b200dc02b88cd056a095202bc8a5111a015c15e888d021a22941018159051e06540c88197056623741b486651cca0abc3a182c0857b056444688a5051e06540c88197057a0ab41b28e64857b229444680578566015c46e42b382b227da14fc01300120a7c06288a4853f00240098193006e0024009801111b227b412ac815040604ec863889b01e20aca101c32b069644f446e40118012004c008803700f2064e42381730fd900460b8801300120044423401ba1f203b2008c06d006d002600d8011001200dc009819306620ccc43241938a920c8c0c881970326080c57982ff0d1e1bd2101c1950322055424c86bd0059064e1918191032e271443e80f1053e09a412a86a514da2eec404401b8022002401b832d018a230442180178ba622da008c01100120314460832d006e005c2898171102213cc2a7886d0f320cf413a9134802f004400480c511820cb4436833d04ea18242534011802e002401b801102e20e0419986a506461d3c84b8375210614d43ab875b098a12ec86990b1003612d40788123105a20740d982d71031006e4858b5110f5005e00493f1002305cc4024009806e0c6410182bd00120c8c008885d060e178c0614011a82e0e7c3d3882c80130af41018319059a00dc0098323070a002403685e3107e19d40088323101243ac42590bd109e11dc079832f1075004619186a70a9206540c8864b073e2024875884b00220cac36e86bd0b764e1c24c401181e6157423b80f115aa213a004c2cd0632080c15e83850646064c0cb90f90c960e7c004867502260b6ca2682e70656451c41c4009806e0c6415e864b073e0c8c278801b0012005c008830b10810e16191830702e2004c17c82ff032a06440cb81551ea20a6435e8498857b00dc18c80c500da210c0b987e884070c6415e86c9006e0314458806d108648bc101432d818a22ea15ec037063213c41c2890b064614cc457885d060e030c19682bd11050e1601b83850a2a144c299827b10ee2254183806d10a90e16191803709e20e14183839107160c2c44a4391865a0cbc435438ba12e00da1c2c323115e13c441d827516f10c661668381063221821c0c17310010c6606288bd282e20c40bd8800859b00dc89e832b06320b3406285d1117622c413a84e70a660ca43e9437d841a0c9476d4319818a21b4166c3230dca00b212ac8650e3e20d2101c8c1060e222a01bc037059a0df412a86a7291222d41018897060e2164899882702f61fea183c6750326065c1b1811b05bd080e01b8203002609543539489116a0b341be81950326065c1478ebd1d363cfc35f900f1e76096443f42258d5e0c1a101c03704aa1a9ca4488b5059a0df40cb86e50406209c440828f1e7d080e12a82cd006e1a9ca4488b50ff6505c0b98858806f095450b86e70306192c98c831902fe0b342bc856707020e1432c91eb071600dc134871f0fd100de0c18013032200240c9801101820a7c1128431278a0bec804803704050e2e408839f10610e161c08255142e060c325817f227a174419587dd0f0203b21c0c18302ee1f8218cc6b129110bfe0c8819724350b3600987ed0026060c46842558026095416681830fd90ace25a88cc84ab095416682ff063205dc1c082b302fe2022159c2690322065c09080c51086501c43086ef15e63a4c32a82b287030c6417f825504d20e04062871f21fe22f40c8819706f2)))) (q (q (ReplayFast.packedGroup 6 0x58610c89f90ad102ce1fe8469067602cc2588161097a130c222428b8a6a0a2a0e6c009039904062d487cc81f71ab40804029805203ea2f1c4ed0f490c1e1838ff4811300ec0444197832e190c18c45db870214c22eac3330d4a03dc1918bba8ad31d442b4821b045233122b4ccbf043e33aa1d4c1950ad215c42f583a88ba71f0c96492fc80bf017c00f45b98b72322c64c8235192116e62dc822d047633122dccceb046232fa26ec00109b916c62d88f228b4b16e42e985a51a3d174e11882351a4516e66a48d29045a35622d8c23b1cad169611d8d3e8b07379411a8db4868f133c1a3457b8d5a4892185c323061515ae5cd8b9700da2a8a28ec66d056512e699880e8896334dc3c687290ef24a7c25c8b6484b33c1475482591d2d0b7e33a82de88bb26bc22cc9ad08e226a222ac00f28662f7a21ac13b06621a043a985b90f7d106e53186fb141d0b6e16d89fc8037006c4964401866241c21e4c5ef0875051e09e85471fee14c426b8146874713cc414434b8f4e03b216cc6ad04c90a3e63782331991092631f930d07450736264849f0af506a67fe9027086a50d20becf0b1b9a087476640fb8b060f640e6407980f205f44fa407981f629e403c80c3035229141ab8641146a28441958327051e1c920d4c2d906de01e406180fb14f21a9c0ac882d0e8e29dc91e86e5227a17443348a6b09ce0d9450890cf2776164c327839514ca02cca5d8033082901e607d8a7906b229140d48a35064601e453b85d114d609240078533115d01e603c82d9801e09260c1893a835303ec53c9055223a003c03c8a7681f709240be89f505b203ec364814303510b6651a817d13ea471407d80c28493092451a80fb01860d141938c36849320b40a182d904921bc40c090cf277609c43298601114617ac50f834b06aa16f2124c2490a920dbc34f42d982ea27d40198248823b152413340fb823a1b2401882d901f627d216cc6c9006205f60b9893a823b1b2413340fb823a03ec0be82d90f3a2fb216cc79d02b631120bec0fb023a00c45228a6b09ce14cc1948b83142103ee07d811d006205f45228a790ba601b40198a77096a040c3d18a03227628420bec0fb023a0b64036803317ee05f45ef42d981f6056c0368033189e30d40bec4b50a6a04b6078812c82b7174c16c40fb823a05640188aab02fa03ec5cc8bc7146a470c1fd8bc522be062207dc031023a05f40ac8aab00120f24a0b84f30212323420b8bf9135e46ac84c815b0fb22fdc29a878d0d9e12d432a8bdf0746180c07d8103217a119405b841a879300c408e8159155629143ba8a7882fb05f41e48a7926a229aa1e4d41717f24d445f6417d97721e7451a411d823a05f40c089e901da0afe9a8899e82fb047401882bf030224ec4f4870d13cd0476018817d057e0dbc2a48181006604720bec18100da24ec07689e701ee1eac3789232806305f49f4817f06520f2437a82b50b62003c22a803101860cdc2004455879216c400786f502b22aac15a84550ba60ddc1368b410a6642640bd899e88ab05ec4f4440186ea425c2e98c4487970c8c01643c9a7d20ca401643718dde47ac25a86550f9a1b0436380410d5610b4258926084cf0924007826703060dc205bc0b707910dc60bf89e9135e24ec0bb8953067e0dc405d80f101ee0dce25a80ec86e326bc0bb895305b30cfc45442678492099c4d789e913ce003c0bb817f12a643fc49d42678306003a124c185001d089648093bb219e228c8b985eb0b260c62100c3271db5003ea17800e8353030c13f828d06da45aa007cbf30652003a099c75721a650fa007cbf3168e003c56c833b035211540998c4900020dcc618875721a627840bd80a714e20b645bd400f83522fcc22a8547001e05cc1ae8169850e32fc502400f826631245f98b47018605a45df820d0802003c56c416997e62d1c06183350266312422a832906e61d5c3cd8aeb187e126c0b48ad90a8e05c450282f906c21bd47a8416981862fcc1948133189211545a3833506e61d5c3cd8aeb187e126c3a987410cc6056408681690582312c146879482d32b64061810d08ba2fca099cbf306522d1c22a813315b205a41124133968e2fcc1248c4b067a04cc10081a8849344f4323832b026505a65f9833b06e21d5c12490d3189605a42e88c3e84032fcc1948455223a312c1008a7104922b642a3817306ba0a1c6618a0484930dcc3ab90d3079605a428e8bbb22be30fa0d4cbf308aa2efc0d4871f044b29c4100c17b13c104ce061813302e229c2099cbf3024204cc61f87a117e611545a38329177e0834147822483532b640078bf28273433c9dd859324460214907400f977e0c8c0b88a7102e60f345a3832f06e2003c061813302724aa461f8c490ba2312a007cbbf064605c45388173079a2d1c19783710eae434c3cd8753211a1cf409e85470236080461f849b0492312487a8c4b0d4e0d8c90886b3161a180c2f68459015a099c5f0800f035215aa124c647096a312c07885a4840313b407b8123098a27449468c490c8e312a099ca7101ee13b45a3817325a20f3486987a8806305ec37282b50dde1bc42d885d501da143408989ed05d605ec4f4833f0ba6178c7dd878d040202b4543860302aa00cc08781330062176c61e8497079209222f1cb7b006603c43d5864b0f96044430e85db207a) (ReplayFast.packedGroup 6 0x24943ee806f125e082c036893d0de2066c08080ed0a66426449693bb006604620cdc06f125e082c0ba892500da24f4378837f05de0b940cf89271256066c1a88e84841701bc4978185127101be0ba892500de24b403c827b069101be0ba8925041624f40368175082601bc1b780788417050c356817506520c3c49c85410dde474c9dd8cf50fa2483a0bac175125e24a403c833d041609d44958d4d22710dbe49a89390a820dbc3ee827b085224fc35386e70d8637047ea85fd12623e741c583bf1e7210ec496832512521a2c1438a2e887724d40bb835f124a24ac573851b0ef910a613d89350852181c324892480df10a449286c91272099c2a0836f07fe11f413d8349125a4ed426991c91fd610ec8ef82871262086428f806e887724e423e8429124a1b24133827b23a624f419f85bf09ea3fba214c1771271082e49491fb067a182489c873d211a47fc496835d2256082c16c440f82e2251a1b9c0f106e50fd62ea80ec863b1d7c076430f8a920dbc0c5429b89e20cd422241a389361284a32405f8ad2017c1c78cdc80bf017c24d81a301b603b20d1c49b0ace403402f81a30a4a10ec4fe80990de63194635840f18cd068e29492c91ea904a606d82868133039c143405f8132017c2948f5481334b2402fc5690322127c24d84a109aa135c18e83f5007e0414104829b02aa04a402f81a3061e0b7202fc5290a4e149413282cf0852026402f43f587ea126c2b3900d102e235c93880530ac208a4945875087eb0c7424d8567201a12841fa88731ffe235c5bd43f58936159c8068cff0a4a128401f810502aa04a40bf817b087631ac62a861f092e340218ec3f506390c86a0f86c4863b205c0c885290a4e00ec2b692cb06420c740d1808d0852017a2b6c56d07eb4b6c1fa456d8ade1d4401d849b0ace40342b692ab10e515b6114856c8adf00ec0c881a3011a4e3c9f2856115fa017a2b6c03b0936159c80692ab00a515a62b4828183d60e2406d82808ad3126c2508817007e40e228fc49b0ea215a41de851e8acf17bc03743f58a4e1b121f7c3ef18c231ac11a8c5c87df0fbc43a8cbe87df08cc11f8cc487bb159c685406f80de14a40ab84d3099200fc3fb83f50b22404a037c4d3099201bc9d792cb07e901be26984c900de01ec1fa406f80de134c264937907de036429d816080df064425084c907ba00ec97692710b2201bc37b43dd8322149424f84d3099210ec96c92c7006a0fd42fe83dc8acf08d466445638ea2147e28f8c610436317228fc227043a32fa16ac617044e1a8a12dc25b1c8208e438c42258aa60e5c9894119823208941c78f5b219e154a112c11922c20b54112851e869f159c11742d5823208941c691611c7507669938b7b02ae14a44d54119844a076497e82d525b64c9c1a785d30ac604642b685d303b20b5411292fd25b64c9c1a782330add174e08c8edb071a3b0a08cc2250232174c10d8a8e8ba704640ec822525fa0b5496d9327069e15bc6d7434f9aa21ce480d4119844a076497e82d525b64c9c113821d02323c641c382651aa223ca16ac1d9044a174c11281d925fa2a747e983411435004e00988e705aa087478342d58026372212dc24f044e1c620ecc34f044a1ca41c1838902ea0e3c32082d90e8a179c2f287430d824c4c6a881d905aa36a46ee90d90d3e0c0412d4745844a0e3c3a24743844a1d0a1a7c225071e0d3c36086ab0e8b4284989434f87060b64394834f033e09a43aa434f87060e3c1128729071206040ba834f1aa24c4a1a7c593244646ec113931303b20b541a78ec48e87067c9894729871e00b2393c913043a08cc76746fb8df61d12392c91304363672316cda10c5a374a38dc17d0df636c238cc24f1b3608846c1471798de01fa333cc9d193e14c22b3cc5d045a315a28fc51f17ce08e41198e4e8a3f36b46e1822d1afd0e8676883a11e1d095662f8255044e08846c642c78ace067a112c2250712092c4fc8225071a1972112c9f9058e1af4112824b03021aec0b0851f23e200ec32e451f93f23222112c6bb0d7a036c0a88aa1044a27e4333851f0a621c3667a87510442327228fc5430a46147c2a08011261e339401b822119610b4614387091d7226b44d782d10e1a265416c89df06ba26cc37a89850f423f445ce80ec85a30a1c3848eb9135e25244d6818b00da26c437282b513660b44076470d8e120a1c1938eaa8e1309b413789ae8df708cc10d8d9a872f0e5c35e86fa8e03408430086b920651bee1c792fd071a0b1a37bc0a3003d185e30b8dc28dbb1ddc91146cd9e9608ac6e146bf9aca355c1148d3c879349d430583c88d6f158493846af919625922f9c5f30a61017e26b84d30942017a347cde5044e3ba21f6c3ed0d1d19ae2cb8f6884bb09746d0823f1ddd097611482271bcd006612e8019044e19aa351ce3d1b2e08e4761469f9e9a089c6e3468f9ad2359c1108d6a8cd708846c446678bd244045394665a4ea0c44308463f8c1e1562316c21b1b6d18661148dc48c2f365c1108d7e8c2349d43d69049041d006600c8da0831f1d9c0c7446988d21972305d019000a4b622fcc5530e1116a678c874d1b79130e47e86c2897b007497e44b18d5a273c8b544698ee627e444f444582160de45fd87530eae1d04869862c86730ce41bc87530eb6423485892ef21150ff630185f722b5)) (q (ReplayFast.packedGroup 6 0x82c21884d5241d059e04c85eb23a6147c32986010846182c0c285410aa64ed414381668a3f026437783710a821b047eb817f171a0762105d1d30dde023428f820b0ca617ac21886008a3f474c37785050d8e1b04218932511460e4a04cd1d3030a026437784688723059c03f435386a60e421bfc37f0b51090e121868f047e08a46cf451d83e207a228dcff70be50c663288657063114261198d1a89db08d411f8d12896f08d41148e0c895312dc25444e59c26086c70c44bd9e263e1c3148f8c89532fac2548f28896f2fac11a821b1de112a61148eb688b318b44868914862b0c544fc8316862b0c5c9648459062a055a22cc31725921af41c781810bde12dc1a080ec82fb05f437d871a862f0e5c18b84590bd60e3c125938102ce053218ac52f0a4614a418a89aa894302348ea4459871e16ec39f808d06b110ee01a92d8856f13fc15b422b9a7208ac68b41078126041a214c41301850d6e0bd835a882713cc185440b85d61472108c981065e268a093c5710421012e025872f024d102624d8b8e878b28cc521832f141d0aae0ef8564815f02bc155823713350aae1558d72877f1a5483f437f86fe08dc1198f9086ff37ac11a8dda86df16ec1accc9b0b720c6a155cdc9055636fa16fc1f320150abe07b806e8553050420486b2822f045c16f412982522dea12dcac90c01093e12d824e85430a846918d2b054a3482150c2a11a9e0abc6a542a185420aa46ad4351832206542dd434d8a4216c411a822d1d1106f60de89b1069a0d4409b434d930a052c0bf834d00dd0b562f2838a837b26140a5811f135a174407684e7135e06f489e86e50d4e0d94360814b023e26b491e87ed0c96194c327839508ba01ac168c17100dd06f60a5913d0656047c4d6923d0dca1fb41b090cf129225c4329864f021a172c1ca89a88297052c16a80ed05a206f216ac36f029626b47dd878d136605c41ac8948829706f40bf8371029506f60de89a713620d4416a8177026d06f64d789b31362197c1a8836f00de04dc07681771292042497c81bd1349052e0a580ec837b26cc5ae89950b7e13d432f81430d061e6c0de89a90d5a1b7a1a7d3190bca0e421a6c6630216285c187864b069e03c40bb8949069a1eec8d0434d8d4e34dc3a0922b132a050c5bd897104960d34770434f942e192c5c04137935e01bc27c89ad026e2614085866321e603b41a780f11f722f244d290d31a5e1e4493f89a6869f26b403786631f7226946979003294a269a09bc13713661a9c2a289ad135e19d41a7806f0fda525407690eb134a2b54237814108061aca1a7c13713661a9c4d689af00de269c145878d1a6e5254076849b048226541a78949027a0d8c1a2cb23023617b209bc679135a26bc03786c90cbe1bd41bf8995068a0efc4a48537026d0efe4d687ed0a8e04f408d836f01da126c47c8fb9134a44fc27e83c507260c6436185e90d650d1632f8985021645bc1a291070cde1f521bfc9ad00de4eec867864b06fe0efc4c291a1185a1eea1dfc5470b26192c35681430cbe1b243f6835d22560dbc80a82d9143e02440768fb920ce065c24d89a5134e19dc390846f20bd0dfe4d6806f129210644b8436f9366052c4d8865f00de0dbca05894886df052c4d8806f02ee52544d6435b93620d460b8817f129201b44d6414b80de052c4ca835102ee047c4a485370276226a1a8c14b132a01bc4d6818b0a6626bc1a886a70dca191c36089850c96042c9034351935a14cc03784ed1366153c617878c829701bc276814b02ee252407b83510f0a1bf48ac4359935e1b444b8414b80de13b44d685330a9e1e3c2e4806f01ee13b40a583518d5a050c2a085050dde474c36093bb0c964b9c4d387b10fa2108c5bd8c6f19ea4b6c11c8666829701bc07b89ad0316052c325861d1f761e4486985e3130a44ac1ae933105b10b4625a82b50ba205540c5854705a2275c4d989ad00de13cc07887a101da14cc3d58fbb0c961e3c3c9861d0b921ecc2fb84a9135e0e6c4b887090c1218ec2328459216e102a168c971135a01bc27989b3132a0b442a7878d211a47fc4d742d192e2265410689ad0a6603b424d861105a10d3ea228970861f1b9c98c42f38a56117a177c7270e490b96993826485ab25244dc89b0855b0c9c194856a80fb01f49b585368197408481980ca847733d464e823b1a150a9e15382ad1d8e08fc6cb42ad844e1862153c6cd1d85082e9dd854c84030b5462d41a98c3a4b6c5bd419f807606a208fc185023e060c14341018202067c63e82ad191d067e15182a118f105be69f816f1b5d047e08f88c482df3c4c7888df702de3c320cdcf0d1a7e3c442848e9882eb01bc084810b1289047e37585050cd24c9450b80090a8a1a9c89e923d23a6193c911832d0f6216ac2d7811f00fe182c0b3c34f045e08cc11c8c8a823f12f497e82e905e625dc00180070ac61f442728167023d04066668c91054e31fa037c06f127e04040ba86e7031601bc49f8101050e24a4497807904f61a9c2a2813d03360c94496830713be0d844958add0c61066e080892f027a01bc49f8287125201e413d86a70a8a32fc3188eab13be08344964175820224bc194892904da0a1c78c410180de24fc3748357125224b41068101127a48f49708200820301bc49f835b124a0d644958357125a16cc494406f82ea) (q (ReplayFast.packedGroup 6 0x39614380cf0b69037e14380db040103660a08a30810f0fb41d28065088236646c88087013903261af829481371a4434a86c6812b0b94571408fa626406404a855324ea1ab4333823918e21c5a030c36101bd017690484d0809b27ac26e895680473e440268022804f1db44a440238046009c789870912fa09ec4b8405b82fe01e2026c38d1e9500ae22081b0804f0a1c011c0c91bfa008c0138dd5011e39f40158f870b0a01340308d5901ce3e041ed8a4b0e0e1e2c02d8f8d0c464d0202dc023011e039c013849924ea33ac67682cd25c206bc04a91e2809b00ac7c3808f1cfa008c0e9805c8057009c04784990046026c2af85610b1a00ac74f81e50376003430e82148057008c0648dfd004e37540478e7d0056026c2be858f1ef601346ac81c500b602d61ea841114ce292a026c04d1f1a03647a5404d819237f401187ff1d3e01340728f810136163c06b81fb1ef615f40138dd5011e39f40158073087e02d412f8f6f05ce3e4205ac41101062cdc05a87130eca3f0459a81850505036604d858f1ef6009c6ea802301ca3e0420887ff1d3e035c0648dfd0c0609842208b3105220efc7c8409b804e023c24c802319d633b402b8e9f01b207040fc809b1f1a169c1668fe911aa17647c8868d27b1026e0648dfd004e3754041809b00450366011805d019237f46768ceb0046015c74f808f1cfa009c6ea8083038a03647c6809b8136016a06cc08f1ff63e44399869527b1027602682610fc9026e02682610fe5023e0118729050607ac7a5406181c2008a02ec0e11ab1016e0738f80804f036c011cceb19da009c011808f0b75009629f82128047016c0e0802500463a7a013c0251d3e016c0e08060804b016c22b805d1ab2016c0e080c91bfa3c4c0128f8d1cfa16ec39f8027011a026c7c380470b0a3dec30983cf07b63e0421792170ac2084a04dc05b03ce3d2a02ec05b03ba0b4a02dc0c91bfa3c4c0128f8d04a6016c7c384bd15d207440e581d51cfa3a7c6ac8f4b10a6157c28e405b9e26016c74f805d1ab2026c0e193791cf9026e02e8d59019237f478980251f1a094c574862b1f020364030c0230e7d01760648dfd009a3c4c0128f8d04a601840e4934d15d21cc439a862b0e161c1438a809d1f01016e6758ced0b5a06ec02d805d001a158410985ba804703246fe804d1e2600947c6933f0e621cd438587050e2a026c31584bd1f02064c9c180e30045064e7c081f5013b0374011cd591f0203246fe8f13004a3e341298dd50106008c5259405016a0f3c21f809d091d026e0648dfd004a3e3499f87350e2a013478982530326375404180b508823e0404d840501c6356204dc0c91bfa00947c68f1304a6013499f87350e2a375404180b508823e0421f870526f23564525809b280a4d620c9c0d5032624147a54193880a35620a6cbb506622b3a012cceb19da009474f814d00ba05340128e9f1e2603246fe8f87030211446ac81d5032603a43e186611fce120c23f8f9120221b5c7bd8f6f07b2094458b827b1655064e0648dfd20b2037476a8f81048e18cc267414d8b76416439f4025804a169c0648dfd1e260934026814d01ba37543e180830be2064c37f870f039d064e012814d01ba1cfc6ea80e31ab2008c78981c9019237f440683cf04f206fa0a6c0250192053407493790e7d05360a690590b75053603d8025819237f4789824d1f0e20f42d081cb0e6e1e2c0a687c30b76035406e8d591f0200941ed86331c5e09b42e3414d9f0e064c6ac85f1019237f46758ced01c603547c08dd50e7e0aec7bd859d1ffa147403b932f205605320c9cf13019237f441e87350e0a1cc438581cb049a0fa46ea873f0046020c5258193079e3dec808809d881a02721f4c0c91bfa20f439b878b0396168412680dd1f02009431983db1c5e0fa42e38e7d04db160496d8f8e819303447c080c91baa12447bd8411087a06040678f1304da2cdc13d8b1884db03246ea8491087a06040678f1304de3e047bd841104da2f7a267c45715d1124606780c908bf17bc39f445b863616ea0b3d0111fa6059c7f0445783b63d2a202cf87005217bc7bd42d381aa1cfa13cc1f31e9509ae1b084d709aa15448f24221821609d41698335229d04c626c854319ca1a6c0664101a5b6040435e8e3a82031af496d8a2c805f086401740a58c0a09e4590826b15ed022605285fd023217ac06e8151261e40840448b530431022626985e50112159c24840a582aa27e405240b782a218fa052c0b7014a179c2f285e908ae15040a88101019502de05285410bfa04642f585711a5a40840c18287043102962fe85e90bca1584052924d24e217ac0a880b70022036c10c8404816f17a42f585e7006e04c49ba9020814b27e405b85fd0aea17942f385e90ac217ac26f813f014a133c0a88701006e08843a840b78bfa15d42f285e70bd215842f584df027e0294671802e814b02dc052816a88af117c22d815108ad02de06680b702d5137e2a08543091e033493893a0899f3a2c7c282211dd910c601d93ff11ae187212dc61d041d049e29481430c2102be80581ef0f86049c0f7825b015d0abe2a2861084b71644542901284170abc07641f18dba107c30d412f825e07c417d4167899e137a04cc6ef0132130c04c86ef0a0a00242f5820b0a3e059c329825a8417474c37785411202) (ReplayFast.packedGroup 6 0x13c4867864b24de1f1419e8b2a80b300e436486f5219e192c0fd80590b8a307a02cc0390d9207ec37a90cf00b204cc0198c0305161e343688b2c80b3192c2e289be803f44ac08d85470cda063402c8143024a03bc18993ad02ae007c0548a7a840305ec4df41fb80722f441028ba3043e2afc10081fb183600045ff81d3031507ee01c89bb044a2f440fd8208844b00e4594820517462f444eb911d0dca2afc0078b6f023204342838188843f05cc4dd420593760814104c173157d081601c8bd10402505c528420182f626ea0fdcc1d04ce057459441d38066003c0198b290066050c0bd8a510212029c0ab815d0a0e30740c486b1217611fc3fa841e8267056433c806d02f6000452881d3282e2e8c0a18157165203c4099941a83ef05cc183899683eb00e414341d7954a0cbc5454189936e06240c18c088313062455d8173136d06260fd81d7181e06240ac81f483af00e45e68189173e505c526935127e2301c15a8c0c831300e45e681f7149a075c60791c3067e30341fd879d0312457c60341d783ae07ee0368c0c83ef05ec4db41d783f6075c0fb8a4c83af050c605913d06be2c945b68033007204345e68275083a075c9ca41fb807207ec5e641f780722f340fb81fb86762c920fbc039021213cc6058bcd0f82506c59241f580722e7c5e686e50386136c1be8b24829700e40a541f186ba09920f3c13d0a8e48449f085b483cb00e44d841798d5a12d43e680410caa19b40bc82b70f46173c2a541e1821a13cc9ca41dd84ea497a0eacf0f1a7e0f5478641d3814e060c60186ed17fd074601c818a839f00e414141cb8dca04620e4c3292291070e01c89f682df00e417a412981ba038c068816e822f04a408b8022837f0c8c7a341b786760cfc5a7806d058506be626800113ca30cc053817b02ae29d4078810909f2459a0b4c32b0676197c194816900da2d2a0b4c0390a8205a20c2c185035d06c6a638156835f38ec35e873e832f0a3c67a4185879215cc234418183220654003415f8a8a021436d90210715046691e86a726321b042c9864f00120e52081c0090d4e1b0491e850d0b560d3a075c009001a00145c68384816f123c0688462815700e41b2408d8c721e0a01cc181036200e418b838d071e06fa01cc08d071206c471d808d071206c401c824b0155023e075808f19f102ae0d8808d07121972046c1b1016e0c7c05581b1016e02349cf823b0635040656a905f075e490a055c0ab016f061405b40eb800e01fc0478cf4816f06bc0af80b7023206c40a1815706ae1ab486785ff0bfa001c0808383202a03ac95f8643032e102432c841f020612bc0db84a122ae0a140f8849509b216da05bc1190362092c0034039838600e405b8e7083873c6405b8f2a835f06bc0af81b10de24eec37881190bfa001c0ca90cf06a61324265807e835f057c0d882850de206bc26190cf049604045bd41bfa4360a640aa81010e7d02ae05581b1836206fc0e183870392072c33283dd19e9072e6658cf9046a34320e4c1b1037e070c1c38772836327e40d841c3870606fe0d8815f05b2023435b82128363057c0a181b1035106ee1198237004506c608c92c9224a4b620afc15f11f6057c0d8800702320c7a0d8c15f12ee0b1c01d803f068635447b141af8b76001c08c415f871e057c2fc839682bf0e341c7815f071a0e3c4818119062a4b242fe86bd042e0854009415f93f2055493888d70ac24e3c254815f0562064e0c98f4a82bf057c0118e11043e385a0c9cec3043e3bea0afc4b709c9054e2768d48825304a43818dd0825308fc2c141179e4608cc6f240fb8d8a4b6c0ab40e59ba608dc17f40b7846a0a72043c40328a5012e331829a805f17348184007810e00bc05381830096001c37a92fd01c202dc34a8200816f00bc053804b25fa02dc07281e10505039605b802f014e006424c85fd0306012c04380070dea00242ff85110d721af40b982b30d3a12ac14c84ff01d6465c5c6801f008242e4072937b04c9039697e8499053e095414c8297059e093c55586270173039c72140b7805e029c02592fd016e081414140b7805e029c24c81830096021c00386f50d724bf40b980b701720ba414140df95da29fc4ff8af5057a0e8a05cc15f06d2093a05bc14304ca03ec1b64087816e00be043865d01721ae40438c89005e4bf206cc7cd27ae1bd205cc5bb010f0a1c025c39900961ab435c86e100960e2435686bb0d52221a025c04b010d02de0539312810f16ec1c786c28097012c97e80870449012e215804b072e148c65c8666810f0e0c132404b814610ac017838f009609940a193b506aa1e5a025c42b027e00bc1c786c107123ffc90d870d02a500be215802e800f001c32083830095001e003804b8b764bf410c85450d4e054481940218d4e1b9c05b4007800e05cc1434007850e036c003817b004244f4372836504e204a40a18c3880430be41004007850e0a0c0e080df03f207dc0f082e901b6039c06780e50306390c00c8499081a001c1af82c526261af436b8255055a0a841ed8086800f036424c85ff1c86006433a82b90d4e00248da844905b2093c35e8021022e0d1c848800717260e5415e8b0305420cbc19883db1515008616c87bd004219141048b8a8043390c3538009081a0ffc20f80b90702008415683a507da0f6c032804b1b21))))) (q (q (q (ReplayFast.packedGroup 6 0x7c092801f00662ea403a9417033901d600f818a8067067408c81fb00ea016400f80331841046602c80b3830626f2019cb2b158200cc60080b3031201b40e58c1e80eb05cc02c89bc80b7198c1104059825a016c02c8119033a01d408f81fb026644f44eb81cb065628ac581832901e504ce0ce8119023e07ec13d812d0ba2072455e4075833a09ec099812d023201d44f78ac309f2198c0e98a170c962a2c19a871c83a707ec0968ac3033a04cc13d804b151501d608c854500ea0d841358a0480eb06740bb81fb026609ec02c8ba71456012c585405980b207ec0bb8074823b198c2224059833a01d402c813308260b4203ac059025a252a02cc11d025a05cc03a82fd0232070c561819d02662a2c13a804b00b227ba099c075025a2a5c0b98075130d04b603a812d130e047403a812d00da2dcc0ce80750232072c462923d031217dc3018aff08e2110c0ee412d833a04b43a38133040204b409981d3023206740e588c5247a06242fb860308e2110c0bd81dd1411074e0968119039648f40c489730c0623245be4133825a067419b827b03c104b608c81fb023e06740868159025a141c0c48183137e000401089b4825b07ec0c18972823b060c0fd4119803e01d45ba819d04f604745628337023207ec0f0812594ae05ec4e0411d803e049203ac1d70306007c03a811d1752075c0b98ac5033a07ec0e98133180a308c29a817b14ae1e740968c1683af007c03a89c0823b007c03a811d03172b14092c1731381047603a801f1382067408e81fb066201d400f817b14ae105c3ad947a823b01d408cc01f0306270203ac03900ea047408c87af0249056e19883a2824b046403a811d02b607dc092411980ea04740fd8119031601b40bd89ef292a090455e418b8232447403a811d03f62b0c1208c150f3a089208cc075023a06740fd811900da075c10f4119823244f40c5411980ea04740ce81fb0656087c08c8603247a082210fc19d03f613c40368a8b154a09d41bc87530eb61d2c85882c90a9d046619581190dca062e03a811d033a08240fd411980ea04740ce81fb0316087c08c827515162cb458581030746282208cd3190bee01d40fd863b0f6e110c8588189239a0464112c17b14a9087e0ce847103120464104cac3165a10d45d3418b80ea04740ce81fb0d4e15140368a8b154a09d40c5847715721a2c1be4075a43e41540c1894b00ea25cc0ce82750e3e265a0fbc103137e0474104418b8d4e4c641fe877e824b07ec4f7806d024a50320adc11d0cea07ec0ad811d02f6252c0fd806d020626fa0adc9ef00da1a9c52a81250ba21b940c4846d149e139ca5d412583962952081c2eb0dca040a08ec17102e604f40fd893109e604747dd927f239a03b44da84710d4e1b7c0c4411d833a05cc4b982750f321d740fb832f06f103be01c836680b705c402cc17b1295007e0ce8059003e016c054cac102e626f202dc27503150166054819d00b2056c0fd405981de016c0ce833f00b21ab437783710d821c8c60940ef833a09ec00f40a9833a016ca0b833f00b2265c0c181fb05c21e7407884b51741016e0ce80a900b607ec07781ff06462e92054c19d023a07ec0ff8323015204940bd899681530674a0c801f803e02a40c5ca8b02e625ca054c01f0152062c504819d00b20cfc05e837903f602ec1b880f7164d062e0ce817f024903be0c5819c803f02a40ce801f01de016c0c5c12500f104760c1807582fe01ba00fc19d067a04740bb81fb09e601d400f81238c120de450984a6803f05dc0fd84f3033a0024054805906f21d4c3ab875b211a434c858854f1f76144c25f812301e2030c00f8c12823b0674077811d03f602f4560411d8d920472077c19d067a182407786cf142a144c25d818b0f32153c0fd815d0449062e89a819c81df067419e917c815306740c5832301de02a2106c5f70d89062e0ce80a902ee07ec0c58b0b04662e920c5c19d015205dc0fd81730d4a0ccc1bb87530e96423429e84bb0fa61454186820d12e502a60ce80a902fe07ec05e80a902fe07ec552818b157a3eec3c68ac1211a47fc545418b856a0162054c039033a02a40c181fb03162b042bc82331515062e0ce818303f60d245d28a2b08322c2a054c03900b202640c54059848e01640548ac3049a087c11d424d849a02a602c8247033a02a40bf824f27e22a92127c19d21fe28ac191840080b3067402c80a902fe060c112819d21fe01ba02cc05903f609360c189be80b3091c0ce854900b1091e0ce817702e602a44df423b833a02a4100c20114a908ce19e84fb16a209d425d85130fa508960c181771295087e0ce9417174d067601c819d02e626920cec039134a00e4558819d162e00e45eb8039043e05ec51d421f8072087c0fd841917a504b609684b4833b00e45588b170072087c0fd806d17aa19a42e886a70dca04643068189057a067210fc03903062692010c3ff08fa060c373931523d60084266857e824b04940b88059056a213202cc0a900b22b0a092c1fb0d9200c40b8817b1f761e344a586d112e502a6054817b024a08260fd806d1295081603681fa815300e4054818b024b02a4092939712e502a60fd806d27e205cc01c81fb09e219e43648aa501521ab437a86c10c9649bc0c6d4770f8d049633c80a927e203be0b98996815300e436486f503f6) (ReplayFast.packedGroup 6 0x3c461e820a81e7048c085814b066606cc23c878d04c642348ff8943064603cc168412382161a94046814b06462d444bd40ef80da103a02cc0590296042c4b79397133d0166077810a8037006c0b88059033a052c046807d83160ca47a8401b80b2005c085808d029601f40918947133a256c37c84f111ee1f1432587b50035048e0858059002e03be9f8814a817b47145bf89508177042c046894513064d444c640598176052c02c93eb0216023405e894513061dd44c640bd821602340a58787128e267413f81ff07a20a94151806f0f560ad407640bb80b203bc02c817102de052c03793eb021602347a38323130626744ad899f09e609f419c405980b205c402c80bd01da052c04280ba817b151c24d87cd096a3ff411d815525fa01fc39f40bb829601bc085808d0baa26744ad8fbb0f321d741bc827d133d016604680bb01da016409140bb856a074202cc07d017a042c046814b0946016413e812d05d601bc10585d506f202ec4a3412d8cda0744089840b143a08ec2868cbd05ae32ec2cd9379034a3f7c34b41238216023400782bf12a502f6091806f05d600c40b8865501da042c046814b00fa016413e812d128e02f44ce412d831206fa091c1210caa03b4325808d0416048c3d5899c82471954076810b0baa052a085c14b13460234085832313ca01bc4c080850da61774340410b821605c44ab410b811a268c4f2814b15be048c037810b002e0c8c1cf90970695042e04689a3024601bc0a58adf13ca0ad407689e90a66139c1918b910fa502360a5817f00de023408584668247505c0a5410b811a05fc037854904ce052c04c801704f62b5a046c177128e02340bf806f0296042c00b837107e9042e0bb808d0a92099c608814a811b05dc4ab408597e2084202ed0fd239901664b2895b12d64d444a0402180b207ec010826f02590166010827b04da25f2010ca17061e164c2fb864b02ee1b9c195817f00de150400b805d0c0601640fd8201025a0424042820d021607743b783950042007c32882050b7e03b423a808d09d1042e09d81fb0d96496400f8fd50409021682a81bc80bb1a9c36d808504a214641c5405982fe01bc0bb832b00b2254c084897d0d4e1b9c36c805d0a061dbc7ea855913a62724232929a80bb0cac02c897d02ee254c0bf806f002e017438f899e80bb007c301817f00de05dc4a98109142e0c3c2c984f920aa030c331805d13a60e5401086511392462c076405d8896134202cc17f00de005c27c830f0bee285c32586e70e3a0de432d87570eb2432c3cd87b30c0619f431d85bf08ca2c7400f401783ca005c0bf806f00ba27ac02c810b1342048c1b18955048e1c7a091c05d13d6005c4008242821701744f5805920aa005a02cc991002e05fc03781e5045609ec02c89a1064a10842d14059802e05fc037810b00ba27ac1158541100207940a186b102ee255450b830f0dce164c09c8fd512fe057c176801f00b22752080c0f701270ca48b3405d802e168c00b81e5045605744bf401793ce079419480931342048c02e806f03ca264413d801713c618f4339837b22922554078875b01da277c0dc90b1020206cc00f405d83ca09ec091806f002e278c0f089a1064a10844aa813d16460d8c2da86a70c06477c0fa805d1e1632fc75589cb083e0c1400389d51df23544238844323ba1b120f0c123002e0c1c0e8409393c6048c03781e505fa024c20989908127005c0f089550d4e04f42a281e513c6046c33a85b5048e2ce404990fd03663eec00f8fe101d90786091815982b20742091c17112aa278c0f087990eba0794091833b12fd07860d98fbb03c1048e123837903c9005e4f589e313ce0794091806f02e2005c4aa41e181da007c14591a91395048e0c5812103c227ac0f28123067e09044aa412393c613cc09189ea848307944f184f3048245544f5897f067a048e4f3812303c909060f289e309e6279c4d0918d13d60ccc091c247024625fa0f0c06f03ca278c4c881e1082626820f0c99103c2074403781e513c613cc4f3825d13d64834951865b051a08844bf41e180de07944c889e309e6078412089a106c227ac12ec2470671090620981e483c30cac03781e51322278c4aa824703c105b60e0824104e605b2121c30f142e164c3738f3905aa46ea115c54904ce047c4f340a5835a090c12e83d307b608ac6af403980720292013c039004d037e01c80de81b300e406c412f807204ba13cc03906b509c601c83c484db00e4384407d807201f209bc039026d06f601c81bc84d700e422a426580721172130c0390579097e01c82e2837300e40dc425380722aaa0a2c039028905b601c816c81fb00e407e425180721212127c0390901093601c8b08848f00e446f4241807229a211dc039051108ce01c8bd8844b00e45ef421f80722f72106c0391329082601c89ac840b00e44d34201807225220fdc039135d07de01c8b1a83bb00e44d441d780722f920e9c0391729072601c8af6833b00e417d418b80721bd20c4c03906d504ce01c8ae4825b00e44b841258072281a08cc039156902ce01c82f8815348d40ab40758bde4bf202ec47727f64c34145405980ba296a019c37b0eae1d643cd87b30cfa18dc325820c803f01640548059016601640ac801f006601d403c8205183e040c0e14075833a0164019855a803f)) (q (ReplayFast.packedGroup 6 0x4a841c5810700c100c60008149051a016a013c00102920a3409b806f0062003c0138307131900c600f813700de525407690eb006200cc00080c302920d8435681430d6a25f436f833502d62e22019c307000100c60008663060e030a013c663044225ea00dc01b0cf21cac4a881d104f2009c00f803113ca06dc27a800f0b7e3d02018c0010a8a19ec00780ed0b7e42bc3e3875d283625ea013c67903a209e400d89510e5646a4076864d004e2634331810d066e2bac3dd87c71a6e1d043ae8fbd05820dd428a82a321f5009e0e8801b0e5646a4076850b0cf209e44a88001018a044c01380f1025600cc1af80f5019200c416c81b508f63fa2019c64d09d619e44f281b70a2e3d5c93740318002151433a835f04761a6465d82f0804f46a40768679000203140a18217224a043c61e832917ea0a142f08cbf0b3e13dc0d7401b8cf2074413c80010d5a01b400d80270062198c32f894512ae03d461e860312a625042e0827d065200ca018c4f121e603b487c8ad50c962534a23867e8037007c036867903a209e4000802700360bdc4a691d101d9009e07880ff0639006e33c800116f6006c0768d7d0cf651b4165824d273d006e19480272291000601d806f00b209e401d806f00ba05c4025800100b2005c018801b06461cac278806b01da126c6be90f90a0201b4325830b12a6251483b80f90ff2015425983e11fe101ae02c80170002012c01d806f02e200c4191872b0a6622bc63d909680bb00ec03780ff01da03c4025800100b2005c0b8875f0e55012e01d806f0002016400b803104f205c402580f101fe03b4326875f073e2542025c01b00b21a9c2a2804b000e049c10b851b09360172025c21700b2006c353804b010a055c035828128da01740b040858036016401d806f04f200c400b8323005a1a9c296815111d601742f780ed1186531c32681a10d7a07ac47a404b842e016401d806f04f200c4191801b19a201ac0a88059007601bc13c8031002e0c8c00d8f510d4e23ac02e80ed00960a9a035c6a70a8a055c20f80cb11ae1b1202ac03b00de05c4000805900a90176a338215146e1b12025c6bd0c9a3d3a01dc0010062006c35385450242021409e8087011a064405d805d01e6012c298803b022a101c008849301dd00ee01f803b037101760468087010a04f400d800102421a9c2a2853b0372068c7a1404b8176048402c80b30242016400b8001026e02ec0438103162601ac025863512f9012e05d8059002e048400081370062012c13a8428809702ec0438059002e0484000813700960172035c103017a048402c80170002006c03581370176021c0088b1302d60f042a2808d08ca0f344bd810b023607b40b383f28237000402c8017024204dc01883231df5042e0f781df1dfa1b5c12c40bd8242016400b8001026e02ec0438b13011a08ec357816d017a01740d5804b1d2e0aac0854103803615143538085027a00c4000806b010e023405d80f30a62016400b8121026e03bc24b8493089e11345868b130daa513c07683230205042e000823b00b2005c007897b1e022592081d09712f601445e781eb047503be05d8059024203bc0598f4881e7159c3a892af02d6125c667830319c502ee0468087010a04f400d800100621a9c1b1811b0b6a48442f6933b08a6159c0b580ba80bb030c4c4898d08ee0172046c1f5011a021c042813d00b2005c090800100d604dc97e85bb0d7a03bc079832b02163d4c07683bd0205042e046815525f9040e7b69097079903ce000806b0d7a021c042813d0242016400b801b026e1a9c0aa8f5301da0ef47168053068a2c4a02dc97b00b62632077c00100b2005c0908137064600c205ec059002e0484000813709f204744b640bb8ea233ec1808ce2811b021409e801b0d4e15147fb853103ea154c2dc408780360004043800f010a04f402c80170d4e1514a4a80ed0d663fdc003895d224a231a043c12100b2005c000813700620c9413d80870242016400b8001003604dc13d8031064a103404286a7016607d40ce83631e16051c1978007025e0b7c2f781db0335021e0fa8efa810b04840e8800180b2005c00d854902ee00843f0818100021fc2035c059024201ac00d86a700620c8c7a880b320a60742035c059026e005a02cc01b0d4e1b942e881cb023e1b04076864b00b2099410481bd020601ac037405980361b941e5803180361a9c018806f00b2005c37285d1023e1b04076907513390166018806f00361fa433c8021133a0164a4a898301da267c875801f09fa34bc54989990f220a2a02cc01b0fd219e4010899d006201bc35385450cea0164a4a894701da126c0f3899f010e43ac00f846f15a9016600d87e90cf20084018815880430084121403182fe267401880ef002d00c600d810302e2070a00dc059002e006c01882b501da02ec046899d0216052c0b88947150e18244b7401b817602344ce814b00de006c0768533010a0ca4369401b8036016400b80bd0176052c046899d0caa267c81e9479003d02f605d814b011a267408589830652288205dc059002e042c046814b01e602ec03783232552048c4c640bb81e6016400b810b011a0ad40b880ed017a02ea079c059002e042c046814b01e600c4191806f001e048e1848373095903ce02c80170036048c079801f207a192c32a80ed0f56) (q (ReplayFast.packedGroup 6 0x5600080330052002c053801d2022005400d40338016029c0058029005a014c0c1809f008a00cc2dc845a8067159c019831b03250116098824c806717bc0f9801a803b007c00585a5069a00741ed8b59009d00a606e800a803b1694011804d03a9005603d800a80271dec10a400b80ba002c39f8015003a004c010848f0a860fbc3e181a90c21008690981850d89007600a801f0026002c0118061022e07541ea82371b9d005600580150026008400d40158026002c01180610002120c00a801d00431cfc16f8902803b008c07287c301a204a411b80291b9e35ac6c880471fce375a00ac00b0e7e071c000848300161cfc3e18023002a07cc01085f1042601cc80b40158016008c2fd8001005a12243e184830762004c00a80211fce081a00ac3ef0e7e1f0c2c885d71f6a404c1268005008a27f41ce8a37276a0852009c45f0017005497e8013003a4e8c00e801f002a002c22c803300ea0f6403e401d802a004c97e85970ac61f3c0008489090612349118601005a17a435e902100d6014454e802725fa3f4c0a7834102f605cc00e923d010901ae00980d10001002e009800101a2004c000800b005a01b400a92fd07ce0fac47187cf00d6158c81086bd0bca01440b9848d091200760a783411686007416d406d8026002c1f3801525fa0fac00088e30f9e01ac2b19021005a1af42f485e50906175c91e86890cd60f8c1a080d100a20594013817b0109002e009800101a2004c00a92fd0b2e158c3e780010016155401686bd0d721a4c29f8601085a1f440bd814f0a1d002e000801500264bf434280c702e6165c2b187cf001614fc300848b085a061401688e30d721f440a7834116862cfc00ec06d1519002e000801525fa05cc2cb80c1003a138c344868700161b0200ec01525fa0074009801525fa1a142cb8563000203040f985cf098e021c04486010bd2026405b84e1004e062416e806e8113005400992fd0d0a00042cb85cf018207cc26380c70ac61f3c23f842d08460f940c288e3004e05ec0a783410109021e2f2861508fe488a042cb41168a28345468b3b0a722c3a009c01525fa17bc009801525fa4b240584013802a4bf42cb80130bce180203ecd15043a34d203acdcf043a3b3a009c01525fa007403e8075002a4bf42cb85630f9e03040f9860122e617a4298802d0d7a176c01f8d2d002501f600a92fd0b2e000c80940758036005403a406f81fa02ac0be4015800212e400a800100de10b4244801f00fa01fc6748ce107b2314a03ecc5119be0f64673406fa2c200c200ac5eb0002005400f84b900d7162c2448600802b162c2f5800101820f3c99880e90c02108c01680150a8a0e2c37285df0bb2169c3718553062200c40f98cd0802b17ac2c5860109160614211842d0316036434a806b042a0054002821702f60412035c5eb0b1618040c28b7b004e08bc0e6866a804f4ed401393808043008478a862f1f1100ce69f80331e2100a66e780291ba5018669f82371a2901760c1800080b3033c000405583161a9c362405381aa036c029805900ba16ec644821902a24084004805480bb3ff402dc0dd0035016606d805300b64a1c02c405b832a17ac825814300ab029c0aa80dd003602fc16583bd07860c647a94053a706014c9c180a700aa016664d85b9013e0c6a02ac58b26e5014e2dd8c89043205442c58700809b0d3411883d51ced012e0e28ca080770224300403387b23c32010c6250c423c4200dc3f3035a007a00bc3d9003d000600086ad028607d400b801b0042235c0d44021993616ec2dc863080371af40138a3e802f006c00b81f50042026400081430c3a45cc01380310112092c30092b905b2162c2de835d08160742018c03125f9009e356803a8043000400d80170d5a07d401080270c3a00cc01dc95d296500ce003824b00634e041c840278ca61af40c280a324e20d640034021a19e4eec51f89f90309006e00d817f00de19e400080c5004215240bb8027003e00c401990bd01da00ec96b817523d900ee00d85490cf20004062802102ee05fc0378027003e00c401990cf0aae140c133814b04f6150435681110a960f0c85e80ed000218743568143065219346788f171e9e1c840fe82848067099c0a5827b0cf200ca018c6790002031400d80210a92099c0a5827b02fe01bc0bb80310067013456b8c108063192c00d867900020314010854904ce052c13d817f00de13e4018832916c100c6013801f0cf20004062801b00421524133814b04f605fc03784f90cb6131496b8487020203b2013c6790002031400d80210a92099c0a5827b02ee16fc013865f12ae00c4325867d0f8e1d740b48378806319e400080c5003600842a48177004e197c02685410d5a050c30e803109362f8a018c01b000219e406280210a92099c0a58027098a09ec0bf806f09f203b40188b7b01e2024a018c0010c3a19e4062801b004215240bb814b0cbe01342a0814302aa10cc2bd832900a5009e33c8001018a006c010854904ce052c0c690e8803719e400d8171004e052c01880b300f900c6013806f0a8e0004356912b03e2024401880ed09360c6a018c14b292a03dc4f287b50a2e1eec289908d026a25ea013c06f0a8e00040a183610292277c09b8027006612c43b880970bea00ec07694950062003a01dc0010d5a03140a184fd227e) (ReplayFast.packedGroup 6 0x96c7eb86c30d1a0092006c0a7007e1ae4232800d011d00fe01a8465007e03840018183001a001c998804106520982020c41f07fe1cea01fc1410046011a01ac1f5006a11940068007014e05ec0ca844701d600d4232800d000e029c1d48212806b0014000846501c200d414985ef07e500d600080e1019e00fc24c9275000203840678034807f0004232803f0bd200d201fc601209a2cba01ac00303064fb401a832904d611c4235821e806b0ca4135823308ee075a019c033006a06ec786403b85fe06ec2bb8dd28073000c01a83d5006f054c2768508806b00cc0dd823f1e3d00ce6d98de1046a373a00bcddf1a32378c1f98016805f0f5472a82351caa08b4743402d9f5619c47d0402b9aca0f547d2402987b60f4c6af82291a7100866338239006d006e1f980a5003d0046053801100163ff40d892130641002e006842d0046122400580a7003605040a19467004200a425280028053000c177801f0d0a0f6422c40218036050c0a09467029e0034008817b004611fc24484650016060c0538173004200a42528d3e8053051400f93230f22434c0148079005609dc08c810916ed00a600f93230f221dac2778029005e091404a8a7d13f6056c09940298b8609f413983df03ed008600d81430282519c006842d002205ec01181830912007c23f8465014e05cc010802d005200bc031827d04e60492017c32b04f6037a014c01f005a0cac2fb8029005e037c5008aef0e3e2a02017c0630b86106c4f9402d80f2018c015402989de09241ec89128043006c0a1814128ce003421685f70022008c0c18489003e119400580a702e60084001803905de05f41eb83d911da092412940218036050c0a08023001a14bc0538183091205ec00885f7003e11940b980210892180c0148039005a018c03c82710b8613bc124402d805618ec3db90b10366097c9698a808057003c03c8a830392056c5784029a8ce05f2010c1430282519c01180a702e601ba00dc0a7002219ac0ab40118046029c006800b0006006c244801f0bde008421192c902ae14a42918011094a0bbc1ec845903e61572011c0e70019006e00680e7001a029c1bf889f032e108c01388fa801b029c2f7800c80333c6c1ec8f20801b02c401f92d90879002e0c88035001601c48148191001601c429680a725a9002e01a8191014e055c07192d9087a10e47fe840300ee01a4230900c8007000c005800581b60002001c003000a00641fc8023005a01040068e771bde00a471f802f0036390c2c5803b1c6e095c01982550822020c01588a70e2100ee00c8003001a00bc011801b0b1632446498057001500a60118019001a3244649807e801b00ec001800b001a00a4011800b007649d42f58003209a039c21b4029801600a40168005008200641f680010446000c767858907f2002c05a80b880830164005402d801600b402c8d6a8067001c911402d8016000407380050032000c6e7802307f2002c00d8dd107aa007c2c58049015a318463181cf00ae07042eb8d9100ce0f1c37f935b1bad008e002800300320fe40058023005a00bc00d818709820f543b48707006601040c780490052019a020d03f039e36440e0881a8067008c26087690e0e0f5411e8033031e40fc0e78e370382078a019c587005202d2017c015001500b66e7823d1ced00a60e081ce8033002c14980030016006c00ac0e703e9001601d8005074a000c00580e70526006a002c00518a6314403f40118d7200a2002c00b03ea002c68a802300060014006c0e700350016005823d0526348a001c00100060034002803d0082010c24c8b7b041d0036001800b001a004400a8fd3204a166436280db11fa126200ac489014e10e4923902b01f649d40034011a01a0edc922800704b6039c050400d8006002c00680db01ce033c0c1802d002a404424c8011030d0056923842480230ee48e580cd0abe1b1402a81cb20ae0bca006c003001600b406d85ef03060e9c1d6849918b2039c00680550d42049c0ab400d801213f432a86c5005e0e4a001c00b0b2a00cc008849b001a00ec00a88a30e9218041c985ef074a011481082a90006498401686bd029e400a001c003075e127400f80e70a7e006200ac00d002216541d980148033390c1ed8018801b00442ca9373074e10b40064029a76a26aa006c02d003e17ac0059331032a126c0e7821300fe154c0e0800d0102314c6729333005231d4677824d07b602740bc8ce91946058c66940118b2a004480683bb076a0014023d019000d0046005801103ea039c005404598c632b41118c92807707d40054015a026001a008c011002a00ec0a0814328ce001a01dc02d0d7200cc2f784270c1e00b420683cf000e065499880450e42134c24f8c511922318463983f7065a00ec032404589b209341fb869519a500ee2d6804a80533394677844118e900561d585952025004601985950016488c451860126e64bcc7e985e904aa390c926802d0d7a005431380190022474c82781f909550046008826902e62dec0bd80cf07da110401481d7159a2ecc2108a62805311dc20a8233158e10845d540159c86002c1348015001e0044135872d02e62dec0bd80cf082a0fb42798441029a1f4a00ac5490a061ee4133400b8016005401480338866165401d4029802a002c000801d0b16016a00ec0a70075)))) (q (q (ReplayFast.packedGroup 4 0x6642f7800d034e006411a802c801b001400f80130bde10c40064013869a16941ed804e8023005c00f80050022037406a80a700062d64009834d005e1692009c07b0023005c00f8183000a0d4439f87c303520dfc00885ef26f200e408b80d1091e004c462868d0136093c05786ab0d520fc4a34401380aa14fc9278d310025005e0c1800506a2005c00d83ef0e7e1f0c0d4837f0b220abc127818b0b9a0e4a00dc017000a01ec04f836e802f001400b80dd01aa027c1f985ef06dd005e002873f0f8606a4472401587a60f6408b80e3006e000a007c4fd11c5001e03b81e8800b001c0028017001e0054721400f83ea005c0028007039e07bc0f685ef01ce0fcc007801e802f49d447e81f5000a001c00b801b00be06a407d85230c21006e0738186802f001400380e701c2000c00d801718d208e464b401b8046458200bc005000e061c0ec814f0a620084671400f8006003c00b822713b5003e7bf8de3044e3b9a003c00101c2000c0038035003e060c00d800f08e60ca4112401b88ea11e4194821e801b000c01486bf00560f541148ee4800f00d4232800d0142001c12d80a7248e02a421e4007804a11940068035000e006c0f680db000e007c2f780a48037001c7fe819f01ae006a012c465001a028401a8025000e07bc9d780d2804b) (ReplayFast.packedGroup 3 0x461e983db1a85003e1f98015003d001e002800700620032003c00d0b2e004c0038013001a0014007889f002212248b0400f801a1af400180130ace165c00280110912458430087cf0bd240842f7800f004e053c1a083270652074a008c01307e60e6c00840159e42351c1ea8f1c8027004c006800b000a458422c4013801a002c00f800500260f4c1ec8015002e458425240178876003200ac00d0b2e0014060800301c607a46728ce31f0a0e8403886b90c61004e006843b0023003400585ef000a000c8b082ee801b001400b801f0022003439f803b0bde0054019400d8022005c00f800501ba035404f80030026)) (q (ReplayFast.packedGroup 2 0xef401e8595017e21bc26c83c10786002427e839301162fa4553813e801f001c06a8003000a0374007821b07e6007c0068011002600541ea824b1dcd00561258ee480270354001821b0405004606a8003043603741f9801f00220f4c1ed824b1a71004606a80dd0496276a007c3f3003e003c00880191a89) (q (ReplayFast.packedGroup 1 0x240028031001a4b1c0068009000a00c4004800d000e00149bc81f30016000c8b0855c8013001c006858b0039001e006800701ba035400782cb0866) (ReplayFast.packedGroup 0 0x1001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32721 : (runProg 6 (evenMask 217) (s32721,get4 s32721 0) p32721).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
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
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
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
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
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
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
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
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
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
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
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
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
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
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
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
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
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
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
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
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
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
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h26 h28 h64 h78 h80 h87 h90 h94 h120 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32721 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4038 u8 8),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1037,Z4947,Z1037,Z1037⟩,⟨(R u109 Z1924 109),(R Z5792 u120 120),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R (R Z2783 u86 86) u120 120),(R (R Z7144 u64 64) u94 94),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨Z194,(R Z4404 u87 87),Z194,Z194⟩,⟨(R (R Z1248 u86 86) u87 87),Z5203,(R (R Z1248 u86 86) u87 87),(R (R Z1248 u86 86) u87 87)⟩,⟨Z2080,Z6218,Z2080,Z2080⟩,⟨(R Z3076 u28 28),(R Z7459 u94 94),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z500,Z4664,Z500,Z500⟩,⟨Z1468,(R Z5524 u87 87),Z1468,Z1468⟩,⟨(R u107 Z2272 107),Z6658,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3352,(R Z7647 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),(R (R Z4825 u8 8) u87 87),(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨Z1658,Z5697,Z1658,Z1658⟩,⟨(R u49 Z2524 49),(R Z6937 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3708,(R Z7783 u94 94),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z35,Z4096,Z35,Z35⟩,⟨(R u22 Z1100 22),Z4997,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1970,(R Z5813 u120 120),Z1970,Z1970⟩,⟨Z2841,(R Z7247 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z277,Z4504,Z277,Z277⟩,⟨(R u26 Z1312 26),Z5257,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6366 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3104,(R Z7536 u94 94),Z3104,Z3104⟩⟩,⟨⟨Z565,(R Z4720 u120 120),Z565,Z565⟩,⟨(R Z1517 u94 94),(R (R Z5547 u87 87) u120 120),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2320 109),Z6782,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3439,Z7673,Z3439,Z3439⟩⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R Z4856 u8 8),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z1749,Z5719,Z1749,Z1749⟩,⟨(R u49 Z2579 49),Z6966,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3795,Z7819,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4208,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1117 22),Z5015,(R u22 Z1117 22),(R u22 Z1117 22)⟩,⟨Z2006,Z5854,Z2006,Z2006⟩,⟨(R u113 Z2921 113),Z7415,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z350 u87 87),Z4550,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R Z1383 u28 28),(R Z5281 u120 120),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2222 43),(R Z6460 u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),Z7585,(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4768 u8 8),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1583,(R (R Z5573 u87 87) u120 120),Z1583,Z1583⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6821,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3572,Z7708,Z3572,Z3572⟩⟩,⟨⟨Z989,(R Z4875 u8 8),Z989,Z989⟩,⟨(R u107 Z1815 107),Z5744,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2646,(R Z6983 u94 94),Z2646,Z2646⟩,Z3861⟩⟩,⟨⟨⟨Z141,Z4242,Z141,Z141⟩,⟨Z1167,Z5036,Z1167,Z1167⟩,⟨Z2047,(R Z6066 u94 94),Z2047,Z2047⟩,⟨(R u43 Z3007 43),(R Z7434 u28 28),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u80 Z396 80),Z4592,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1444,Z5311,Z1444,Z1444⟩,⟨(R u107 Z2239 107),(R Z6576 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3262,(R Z7611 u64 64),Z3262,Z3262⟩⟩,⟨⟨(R Z749 u16 16),(R Z4792 u8 8),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1614,Z5664,Z1614,Z1614⟩,⟨(R u113 Z2507 113),Z6870,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3632,(R Z7757 u28 28),Z3632,Z3632⟩⟩,⟨⟨Z1020,(R (R Z4894 u8 8) u120 120),Z1020,Z1020⟩,⟨Z1867,Z5767,Z1867,Z1867⟩,⟨(R Z2680 u120 120),Z7018,(R Z2680 u120 120),(R Z2680 u120 120)⟩,(R Z3982 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4054,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1041,(R Z4970 u87 87),Z1041,Z1041⟩,⟨(R u109 Z1936 109),Z5797,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2796,Z7200,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z221 65),(R Z4420 u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1252 u87 87) u120 120),(R Z5225 u87 87),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z2088,Z6300,Z2088,Z2088⟩,⟨Z3083,Z7475,Z3083,Z3083⟩⟩,⟨⟨(R u43 Z519 43),Z4676,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1488,(R Z5532 u87 87),Z1488,Z1488⟩,⟨(R u107 Z2276 107),Z6694,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3372,(R (R Z7651 u28 28) u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u80 Z822 80),(R Z4841 u8 8),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u80 Z1668 80),(R Z5702 u120 120),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u49 Z2532 49),Z6941,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3722,(R Z7788 u94 94),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4103,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 Z1104 22),Z5002,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1976,Z5823,Z1976,Z1976⟩,⟨Z2847,(R Z7255 u28 28),Z2847,Z2847⟩⟩,⟨⟨(R u78 Z291 78),Z4518,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u26 Z1316 26),Z5263,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2177,(R Z6410 u28 28),Z2177,Z2177⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7568 u28 28),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R u80 Z602 80),(R (R Z4737 u8 8) u87 87),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u26 (R u22 Z1530 22) 26),(R Z5554 u87 87),(R u26 (R u22 Z1530 22) 26),(R u26 (R u22 Z1530 22) 26)⟩,⟨(R u109 Z2324 109),Z6789,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3464,Z7683,Z3464,Z3464⟩⟩,⟨⟨Z936,(R Z4861 u8 8),Z936,Z936⟩,⟨Z1769,Z5724,Z1769,Z1769⟩,⟨(R u113 Z2603 113),(R Z6970 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3821,(R Z7831 u64 64),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4216,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1152,Z5020,Z1152,Z1152⟩,⟨Z2021,(R Z5863 u120 120),Z2021,Z2021⟩,⟨Z2942,Z7420,Z2942,Z2942⟩⟩,⟨⟨(R u80 Z381 80),Z4560,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1390,Z5286,Z1390,Z1390⟩,⟨(R u107 Z2226 107),(R Z6490 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3211,(R Z7595 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u109 Z660 109),(R Z4774 u8 8),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1587,(R Z5578 u87 87),Z1587,Z1587⟩,⟨Z2435,Z6825,Z2435,Z2435⟩,⟨Z3579,(R (R Z7735 u28 28) u94 94),Z3579,Z3579⟩⟩,⟨⟨Z995,(R (R Z4879 u8 8) u120 120),Z995,Z995⟩,⟨(R u107 Z1828 107),Z5751,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2653,(R Z6999 u28 28),Z2653,Z2653⟩,Z3866⟩⟩,⟨⟨⟨Z173,Z4288,Z173,Z173⟩,⟨Z1201,Z5042,Z1201,Z1201⟩,⟨Z2051,Z6080,Z2051,Z2051⟩,⟨(R u107 Z3031 107),(R Z7443 u64 64),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z402,(R Z4608 u120 120),Z402,Z402⟩,⟨Z1448,(R (R Z5336 u87 87) u120 120),Z1448,Z1448⟩,⟨(R u43 Z2244 43),(R Z6584 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 Z3294 126),Z7619,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4796 u8 8),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1621,Z5669,Z1621,Z1621⟩,⟨(R u113 Z2511 113),Z6888,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3641,(R (R Z7765 u28 28) u64 64),Z3641,Z3641⟩⟩,⟨⟨Z1025,(R (R Z4900 u8 8) u120 120),Z1025,Z1025⟩,⟨Z1876,Z5773,Z1876,Z1876⟩,⟨(R u113 Z2713 113),Z7032,(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R Z4006 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4078,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1090 u86 86) u87 87),(R (R Z4975 u87 87) u120 120),(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨Z1956,Z5802,Z1956,Z1956⟩,⟨Z2827,(R Z7218 u94 94),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z232 65),Z4484,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1261 26),(R (R Z5231 u87 87) u120 120),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨(R Z2098 u120 120),(R Z6314 u94 94),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z3093,(R Z7485 u64 64),Z3093,Z3093⟩⟩,⟨⟨(R u107 Z545 107),Z4684,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1506,(R Z5537 u87 87),Z1506,Z1506⟩,⟨(R u45 Z2299 45),Z6718,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3384,(R Z7655 u94 94),Z3384,Z3384⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4846 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1673 u94 94),Z5709,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2552 113),(R Z6950 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3760,(R (R Z7793 u64 64) u94 94),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4110,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u22 Z1108 22),Z5006,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1985,(R Z5828 u120 120),Z1985,Z1985⟩,⟨Z2856,(R Z7263 u94 94),Z2856,Z2856⟩⟩,⟨⟨Z317,Z4530,Z317,Z317⟩,⟨(R u26 Z1326 26),Z5268,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R Z2202 u110 110),Z6428,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u109 Z3147 109),Z7573,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u80 Z609 80),(R Z4742 u8 8),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1575,(R Z5559 u87 87),Z1575,Z1575⟩,⟨(R (R u109 Z2328 109) u110 110),Z6798,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3500,(R Z7693 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z960,(R Z4865 u8 8),Z960,Z960⟩,⟨Z1774,Z5731,Z1774,Z1774⟩,⟨(R u113 Z2614 113),Z6974,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3828,(R Z7841 u64 64),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4224,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1156,Z5024,Z1156,Z1156⟩,⟨Z2028,(R Z5994 u94 94),Z2028,Z2028⟩,⟨(R u126 Z2978 126),(R Z7425 u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u80 Z388 80),Z4570,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1398,Z5298,Z1398,Z1398⟩,⟨(R u107 Z2230 107),(R (R Z6534 u28 28) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3236 u64 64),(R Z7599 u94 94),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z699 78) 80),(R Z4779 u8 8),(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨Z1591,Z5653,Z1591,Z1591⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6842 u28 28),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3613,(R (R (R Z7740 u28 28) u64 64) u94 94),Z3613,Z3613⟩⟩,⟨⟨Z1002,(R Z4884 u8 8),Z1002,Z1002⟩,⟨Z1847,Z5756,Z1847,Z1847⟩,⟨Z2664,(R Z7003 u94 94),Z2664,Z2664⟩,Z3881⟩⟩,⟨⟨⟨Z179,(R Z4382 u87 87),Z179,Z179⟩,⟨Z1206,(R Z5047 u120 120),Z1206,Z1206⟩,⟨Z2057,(R Z6100 u64 64),Z2057,Z2057⟩,⟨(R u107 Z3041 107),(R Z7451 u28 28),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z459,Z4628,Z459,Z459⟩,⟨Z1458,(R Z5369 u120 120),Z1458,Z1458⟩,⟨(R u43 Z2248 43),(R Z6594 u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u126 Z3303 126),Z7628,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),(R (R Z4816 u8 8) u87 87),(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨(R (R Z1646 u16 16) u28 28),(R Z5676 u120 120),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u113 Z2515 113),Z6905,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3672,(R Z7773 u94 94),Z3672,Z3672⟩⟩,⟨⟨Z1029,Z4931,Z1029,Z1029⟩,⟨Z1885,Z5778,Z1885,Z1885⟩,⟨(R u113 Z2720 113),Z7078,(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R Z4018 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4086,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u22 Z1096 22),Z4992,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1965,(R Z5807 u120 120),Z1965,Z1965⟩,⟨(R (R Z2836 u87 87) u120 120),Z7234,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z244,Z4496,Z244,Z244⟩,⟨(R Z1302 u90 90),Z5252,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6334,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3100,(R Z7503 u94 94),Z3100,Z3100⟩⟩,⟨⟨(R u107 Z556 107),Z4700,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1513 u94 94),(R Z5543 u87 87),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2309 45),Z6725,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3433,(R (R Z7659 u64 64) u94 94),Z3433,Z3433⟩⟩,⟨⟨Z883,(R Z4851 u8 8),Z883,Z883⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5713 u120 120),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2556 113),(R Z6962 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3764,(R Z7814 u64 64),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4190,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 Z1112 22),Z5011,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R Z1993 u110 110),(R Z5839 u120 120),(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨Z2863,Z7411,Z2863,Z2863⟩⟩,⟨⟨Z333,Z4536,Z333,Z333⟩,⟨Z1360,Z5277,Z1360,Z1360⟩,⟨(R u43 Z2212 43),(R Z6448 u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u126 Z3186 126),(R Z7577 u64 64),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4746 u8 8),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1579,(R Z5565 u87 87),Z1579,Z1579⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6811,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3510,(R Z7701 u94 94),Z3510,Z3510⟩⟩,⟨⟨(R Z984 u87 87),(R Z4870 u8 8),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1780,(R Z5739 u120 120),Z1780,Z1780⟩,⟨Z2628,Z6978,Z2628,Z2628⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4234,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1161,Z5029,Z1161,Z1161⟩,⟨Z2038,Z6044,Z2038,Z2038⟩,⟨(R Z2996 u90 90),Z7429,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z392,Z4578,Z392,Z392⟩,⟨Z1409,(R Z5303 u120 120),Z1409,Z1409⟩,⟨(R u107 Z2235 107),(R Z6540 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3255,(R Z7603 u94 94),Z3255,Z3255⟩⟩,⟨⟨Z724,(R (R Z4785 u8 8) u87 87),Z724,Z724⟩,⟨Z1605,(R Z5659 u120 120),Z1605,Z1605⟩,⟨(R Z2482 u110 110),(R Z6852 u94 94),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3617,(R Z7746 u28 28),Z3617,Z3617⟩⟩,⟨⟨Z1016,(R Z4889 u8 8),Z1016,Z1016⟩,⟨Z1853,Z5761,Z1853,Z1853⟩,⟨(R Z2675 u120 120),(R Z7007 u94 94),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3885⟩⟩,⟨⟨⟨Z187,(R Z4396 u87 87),Z187,Z187⟩,⟨(R u22 Z1214 22),(R Z5053 u120 120),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2066,Z6174,Z2066,Z2066⟩,⟨Z3052,(R Z7455 u94 94),Z3052,Z3052⟩⟩,⟨⟨(R u78 Z486 78),Z4648,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1462 u90 90),(R Z5408 u120 120),(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨(R u43 Z2252 43),(R (R Z6600 u64 64) u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3325,(R Z7634 u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u80 Z809 80),(R (R Z4820 u8 8) u87 87),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z5689 u120 120),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2519 113),Z6933,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3684,(R Z7777 u94 94),Z3684,Z3684⟩⟩,⟨⟨Z1033,Z4936,Z1033,Z1033⟩,⟨Z1889,(R Z5785 u120 120),Z1889,Z1889⟩,⟨Z2746,Z7115,Z2746,Z2746⟩,(R Z4028 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4040 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1038,(R Z4948 u120 120),Z1038,Z1038⟩,⟨(R u109 Z1925 109),Z5793,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2787,Z7191,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4406 u87 87) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R Z1249 u86 86) u87 87) u120 120),(R Z5204 u120 120),(R (R (R Z1249 u86 86) u87 87) u120 120),(R (R (R Z1249 u86 86) u87 87) u120 120)⟩,⟨Z2082,(R Z6230 u64 64),Z2082,Z2082⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z7460 u64 64) u94 94),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u78 Z503 78),Z4670,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1471,(R Z5526 u87 87),Z1471,Z1471⟩,⟨(R u107 Z2273 107),Z6668,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3353,(R Z7648 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),(R Z4838 u8 8),(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨(R u80 Z1659 80),(R Z5698 u120 120),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u49 Z2525 49),Z6938,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3712,(R Z7784 u94 94),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4100,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u22 Z1101 22),(R Z4998 u120 120),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1972,Z5815,Z1972,Z1972⟩,⟨Z2843,(R (R Z7248 u28 28) u94 94),Z2843,Z2843⟩⟩,⟨⟨(R u78 Z282 78),Z4512,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u26 Z1313 26),Z5258,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2155,(R Z6368 u94 94),Z2155,Z2155⟩,⟨Z3105,(R (R Z7538 u64 64) u94 94),Z3105,Z3105⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4728,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u26 Z1520 26),(R Z5550 u87 87),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u109 Z2321 109),(R Z6784 u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3460,Z7674,Z3460,Z3460⟩⟩,⟨⟨(R Z932 u86 86),(R Z4858 u8 8),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1754,Z5720,Z1754,Z1754⟩,⟨(R u49 Z2588 49),Z6967,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3799,(R Z7822 u64 64),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4210,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1149,Z5016,Z1149,Z1149⟩,⟨Z2017,Z5856,Z2017,Z2017⟩,⟨(R u113 Z2928 113),Z7417,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z351 u87 87),Z4554,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R Z1385 u28 28),Z5282,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2223 43),Z6462,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),(R (R Z7588 u28 28) u94 94),(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4770 u8 8) u87 87),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1584,(R Z5574 u87 87),Z1584,Z1584⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6822,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3574,(R Z7711 u64 64),Z3574,Z3574⟩⟩,⟨⟨Z990,(R Z4876 u8 8),Z990,Z990⟩,⟨(R u107 Z1818 107),Z5746,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2647,(R (R Z6992 u28 28) u94 94),Z2647,Z2647⟩,Z3862⟩⟩,⟨⟨⟨Z161,Z4244,Z161,Z161⟩,⟨Z1170,Z5037,Z1170,Z1170⟩,⟨Z2048,(R Z6068 u94 94),Z2048,Z2048⟩,⟨(R u43 Z3009 43),(R Z7435 u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u80 Z397 80),Z4596,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1445,(R Z5329 u87 87),Z1445,Z1445⟩,⟨(R u107 Z2240 107),(R Z6578 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3263,Z7612,Z3263,Z3263⟩⟩,⟨⟨Z750,(R Z4793 u8 8),Z750,Z750⟩,⟨Z1617,Z5666,Z1617,Z1617⟩,⟨(R u113 Z2508 113),Z6872,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3633,(R (R Z7758 u28 28) u64 64),Z3633,Z3633⟩⟩,⟨⟨Z1021,(R Z4895 u8 8),Z1021,Z1021⟩,⟨Z1869,Z5768,Z1869,Z1869⟩,⟨(R u49 Z2694 49),Z7022,(R u49 Z2694 49),(R u49 Z2694 49)⟩,(R Z3984 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4056,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1042,(R Z4971 u87 87),Z1042,Z1042⟩,⟨Z1939,(R Z5798 u120 120),Z1939,Z1939⟩,⟨Z2797,(R Z7201 u64 64),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z225 65),Z4470,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1253 u86 86) u120 120),(R Z5226 u87 87),(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,⟨Z2090,Z6302,Z2090,Z2090⟩,⟨Z3087,(R Z7478 u64 64),Z3087,Z3087⟩⟩,⟨⟨(R u43 Z522 43),(R Z4678 u120 120),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1489,(R Z5533 u87 87),Z1489,Z1489⟩,⟨(R u107 Z2277 107),(R Z6698 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3373,(R Z7652 u94 94),Z3373,Z3373⟩⟩,⟨⟨(R u80 Z828 80),(R Z4843 u8 8),(R u80 Z828 80),(R u80 Z828 80)⟩,⟨Z1669,(R Z5704 u120 120),Z1669,Z1669⟩,⟨(R u113 Z2549 113),Z6942,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3756,(R (R Z7790 u64 64) u94 94),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4104,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u22 Z1105 22),Z5003,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1979,(R Z5824 u120 120),Z1979,Z1979⟩,⟨Z2850,(R (R Z7256 u28 28) u64 64),Z2850,Z2850⟩⟩,⟨⟨(R Z296 u86 86),Z4520,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u26 Z1317 26),(R Z5264 u120 120),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2178,(R Z6414 u94 94),Z2178,Z2178⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7569 u94 94),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R u80 Z603 80),(R Z4739 u8 8),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1572,(R (R Z5555 u87 87) u120 120),Z1572,Z1572⟩,⟨(R u109 Z2325 109),Z6791,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3465,(R Z7684 u64 64),Z3465,Z3465⟩⟩,⟨⟨Z941,(R Z4862 u8 8),Z941,Z941⟩,⟨Z1770,Z5725,Z1770,Z1770⟩,⟨(R u113 Z2604 113),Z6971,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3825,Z7833,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4218,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1153,Z5021,Z1153,Z1153⟩,⟨Z2022,(R Z5865 u120 120),Z2022,Z2022⟩,⟨Z2946,Z7421,Z2946,Z2946⟩⟩,⟨⟨Z382,Z4564,Z382,Z382⟩,⟨Z1392,Z5291,Z1392,Z1392⟩,⟨(R u107 Z2227 107),(R Z6492 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z3232 u64 64),(R (R Z7596 u28 28) u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4775 u8 8),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1588,(R Z5580 u87 87),Z1588,Z1588⟩,⟨(R Z2456 u64 64),(R Z6830 u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3589,(R (R Z7737 u28 28) u94 94),Z3589,Z3589⟩⟩,⟨⟨Z996,(R Z4880 u8 8),Z996,Z996⟩,⟨(R u107 Z1830 107),Z5753,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2654,(R (R Z7000 u28 28) u64 64),Z2654,Z2654⟩,Z3868⟩⟩,⟨⟨⟨Z174,(R Z4374 u87 87),Z174,Z174⟩,⟨(R u22 Z1202 22),(R Z5043 u120 120),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨Z2052,Z6086,Z2052,Z2052⟩,⟨(R u107 Z3033 107),(R (R Z7444 u28 28) u94 94),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u65 Z440 65),Z4612,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1449,Z5353,Z1449,Z1449⟩,⟨(R u43 Z2245 43),(R Z6586 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3296,Z7620,Z3296,Z3296⟩⟩,⟨⟨(R u80 Z756 80),(R Z4798 u8 8),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R Z1622 u87 87),Z5671,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u113 Z2512 113),(R Z6892 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3654,(R (R Z7768 u28 28) u64 64),Z3654,Z3654⟩⟩,⟨⟨Z1026,(R Z4902 u8 8),Z1026,Z1026⟩,⟨Z1880,Z5774,Z1880,Z1880⟩,⟨(R u113 Z2714 113),(R Z7033 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R Z4008 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4080,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1091 u86 86) u87 87),(R Z4976 u87 87),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1959,(R Z5803 u120 120),Z1959,Z1959⟩,⟨Z2830,Z7223,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z233 65),Z4488,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1292,Z5247,Z1292,Z1292⟩,⟨(R Z2099 u120 120),(R Z6316 u94 94),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z3095,(R Z7488 u64 64),Z3095,Z3095⟩⟩,⟨⟨(R u107 Z548 107),Z4692,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1507,(R (R Z5538 u87 87) u120 120),Z1507,Z1507⟩,⟨(R u45 Z2300 45),Z6719,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3385,(R Z7656 u94 94),Z3385,Z3385⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4848 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5710,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2553 113),Z6959,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3761,(R (R Z7795 u64 64) u94 94),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4112,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 Z1109 22),Z5007,(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1988,Z5831,Z1988,Z1988⟩,⟨Z2859,(R (R Z7264 u64 64) u94 94),Z2859,Z2859⟩⟩,⟨⟨Z320,Z4533,Z320,Z320⟩,⟨(R u26 Z1327 26),Z5272,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R Z2203 u110 110),Z6434,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u109 Z3150 109),Z7574,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z615,(R Z4743 u8 8),Z615,Z615⟩,⟨Z1576,(R Z5560 u87 87),Z1576,Z1576⟩,⟨(R u45 Z2330 45),Z6806,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3501,(R Z7695 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z970,(R Z4867 u8 8),Z970,Z970⟩,⟨Z1775,Z5733,Z1775,Z1775⟩,⟨(R u113 Z2616 113),Z6975,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3829,(R Z7847 u64 64),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4228,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1158,(R Z5025 u120 120),Z1158,Z1158⟩,⟨Z2032,(R Z5996 u94 94),Z2032,Z2032⟩,⟨(R u126 Z2983 126),Z7426,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z389,Z4572,Z389,Z389⟩,⟨Z1399,(R Z5299 u120 120),Z1399,Z1399⟩,⟨(R u107 Z2232 107),(R (R Z6536 u28 28) u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3237,(R Z7600 u94 94),Z3237,Z3237⟩⟩,⟨⟨(R u78 Z702 78),(R (R Z4780 u8 8) u120 120),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1592,Z5654,Z1592,Z1592⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6849 u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3614,(R Z7742 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z1005,(R (R Z4885 u8 8) u120 120),Z1005,Z1005⟩,⟨Z1849,(R Z5757 u120 120),Z1849,Z1849⟩,⟨Z2669,(R Z7004 u94 94),Z2669,Z2669⟩,Z3882⟩⟩,⟨⟨⟨Z181,(R Z4384 u87 87),Z181,Z181⟩,⟨Z1208,Z5048,Z1208,Z1208⟩,⟨Z2060,(R Z6134 u94 94),Z2060,Z2060⟩,⟨(R u107 Z3042 107),(R (R Z7452 u28 28) u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u26 Z469 26),Z4632,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1459,Z5376,Z1459,Z1459⟩,⟨(R u43 Z2249 43),(R (R Z6597 u64 64) u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u126 Z3306 126),(R Z7629 u64 64),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u80 (R u78 Z805 78) 80),(R (R Z4817 u8 8) u87 87),(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨(R (R Z1647 u28 28) u64 64),Z5677,(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u113 Z2516 113),(R Z6907 u28 28),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3675,(R Z7774 u94 94),Z3675,Z3675⟩⟩,⟨⟨Z1030,Z4932,Z1030,Z1030⟩,⟨Z1886,(R Z5779 u120 120),Z1886,Z1886⟩,⟨(R u113 Z2725 113),(R Z7086 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩,(R Z4020 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4088,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u22 Z1097 22),Z4993,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1966,Z5808,Z1966,Z1966⟩,⟨(R (R Z2837 u87 87) u120 120),(R Z7238 u28 28),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨Z247,(R Z4498 u120 120),Z247,Z247⟩,⟨(R Z1304 u90 90),Z5253,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6336,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3101,(R Z7513 u94 94),Z3101,Z3101⟩⟩,⟨⟨(R u107 Z557 107),Z4706,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1514 u94 94),(R Z5544 u87 87),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2310 45),Z6727,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3434,Z7667,Z3434,Z3434⟩⟩,⟨⟨(R u26 (R u22 Z894 22) 26),(R Z4853 u8 8),(R u26 (R u22 Z894 22) 26),(R u26 (R u22 Z894 22) 26)⟩,⟨Z1731,Z5714,Z1731,Z1731⟩,⟨(R u113 Z2557 113),Z6963,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3773,(R Z7816 u64 64),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4198 u87 87),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u22 Z1113 22),Z5012,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R Z1994 u110 110),(R Z5843 u120 120),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨(R Z2864 u64 64),Z7412,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z335,(R Z4538 u120 120),Z335,Z335⟩,⟨Z1371,Z5278,Z1371,Z1371⟩,⟨(R u43 Z2213 43),(R Z6454 u28 28),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u126 Z3189 126),(R Z7578 u28 28),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4747 u8 8) u120 120),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1580,(R Z5566 u87 87),Z1580,Z1580⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6812,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3528,(R Z7702 u94 94),Z3528,Z3528⟩⟩,⟨⟨(R Z985 u87 87),(R Z4871 u8 8),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1781,Z5740,Z1781,Z1781⟩,⟨Z2633,Z6980,Z2633,Z2633⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4236,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1163,Z5030,Z1163,Z1163⟩,⟨Z2043,Z6052,Z2043,Z2043⟩,⟨Z2999,Z7430,Z2999,Z2999⟩⟩,⟨⟨(R u80 Z393 80),Z4580,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1410,Z5304,Z1410,Z1410⟩,⟨(R u107 Z2236 107),(R Z6560 u28 28),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3258,(R (R Z7604 u64 64) u94 94),Z3258,Z3258⟩⟩,⟨⟨(R Z746 u16 16),(R Z4788 u8 8),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1608,Z5660,Z1608,Z1608⟩,⟨(R u49 Z2490 49),(R Z6854 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3618,(R (R Z7753 u28 28) u64 64),Z3618,Z3618⟩⟩,⟨⟨Z1017,(R (R Z4890 u8 8) u120 120),Z1017,Z1017⟩,⟨Z1856,Z5762,Z1856,Z1856⟩,⟨(R Z2676 u120 120),(R (R Z7008 u64 64) u94 94),(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3886⟩⟩,⟨⟨⟨Z188,(R Z4398 u87 87),Z188,Z188⟩,⟨(R u22 Z1216 22),Z5055,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2076,Z6182,Z2076,Z2076⟩,⟨(R Z3073 u64 64),(R Z7456 u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z492 78),Z4652,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1465 u90 90),(R Z5521 u87 87),(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨(R u107 Z2269 107),Z6606,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3337,(R (R Z7643 u28 28) u94 94),Z3337,Z3337⟩⟩,⟨⟨(R u80 (R u78 Z814 78) 80),(R (R Z4821 u8 8) u87 87),(R u80 (R u78 Z814 78) 80),(R u80 (R u78 Z814 78) 80)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),Z5693,(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2521 113),Z6934,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3686,(R Z7778 u94 94),Z3686,Z3686⟩⟩,⟨⟨Z1034,(R Z4938 u87 87),Z1034,Z1034⟩,⟨Z1890,Z5787,Z1890,Z1890⟩,⟨(R u22 Z2750 22),(R (R Z7128 u28 28) u94 94),(R u22 Z2750 22),(R u22 Z2750 22)⟩,(R Z4030 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4046 u8 8),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1039,(R Z4968 u87 87),Z1039,Z1039⟩,⟨(R u109 Z1930 109),Z5795,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2791,(R Z7192 u28 28),Z2791,Z2791⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4408 u87 87) u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R Z1250 u86 86) u87 87) u120 120),(R Z5223 u87 87),(R (R (R Z1250 u86 86) u87 87) u120 120),(R (R (R Z1250 u86 86) u87 87) u120 120)⟩,⟨Z2084,(R Z6232 u64 64),Z2084,Z2084⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7467 u64 64),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R Z509 u90 90),Z4672,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1477,(R Z5527 u87 87),Z1477,Z1477⟩,⟨(R u107 Z2274 107),(R Z6670 u64 64),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3357,(R Z7649 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z4839 u8 8),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1660,Z5699,Z1660,Z1660⟩,⟨(R u49 Z2526 49),Z6939,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3715,(R (R Z7786 u64 64) u94 94),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4101,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u22 Z1102 22),Z4999,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1973,Z5818,Z1973,Z1973⟩,⟨Z2844,(R Z7251 u28 28),Z2844,Z2844⟩⟩,⟨⟨(R u78 Z284 78),Z4514,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R u26 Z1314 26),Z5259,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2175,Z6404,Z2175,Z2175⟩,⟨(R u45 Z3121 45),Z7554,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4734 u8 8),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u22 Z1521 22),(R Z5552 u87 87),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u109 Z2322 109),Z6786,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3462,(R Z7677 u64 64),Z3462,Z3462⟩⟩,⟨⟨(R Z933 u90 90),(R Z4859 u8 8),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1755,(R Z5721 u120 120),Z1755,Z1755⟩,⟨(R u49 Z2591 49),Z6968,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3800,Z7823,Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z87,Z4212,Z87,Z87⟩,⟨Z1150,(R Z5017 u120 120),Z1150,Z1150⟩,⟨Z2018,(R Z5859 u120 120),Z2018,Z2018⟩,⟨(R u113 Z2934 113),Z7418,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z352 u87 87),Z4556,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1387,Z5284,Z1387,Z1387⟩,⟨(R u43 Z2224 43),Z6478,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R Z7589 u28 28),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4772 u8 8),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1585,(R Z5576 u87 87),Z1585,Z1585⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6823,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3575,(R Z7732 u64 64),Z3575,Z3575⟩⟩,⟨⟨Z992,(R Z4877 u8 8),Z992,Z992⟩,⟨(R u107 Z1819 107),(R Z5747 u120 120),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2648,(R Z6997 u28 28),Z2648,Z2648⟩,Z3863⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4250,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1172,(R Z5038 u120 120),Z1172,Z1172⟩,⟨Z2049,Z6074,Z2049,Z2049⟩,⟨(R u43 Z3018 43),Z7436,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z398,Z4600,Z398,Z398⟩,⟨Z1446,(R Z5330 u87 87),Z1446,Z1446⟩,⟨(R u107 Z2241 107),(R Z6580 u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3291 126),Z7613,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u80 Z751 80),(R Z4794 u8 8),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R Z1619 u87 87),Z5667,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2509 113),Z6874,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3635,(R Z7759 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z1022,(R Z4897 u8 8),Z1022,Z1022⟩,⟨Z1873,Z5769,Z1873,Z1873⟩,⟨(R u113 Z2708 113),Z7023,(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R (R Z3996 u8 8) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4068 u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u22 Z1044 22),(R Z4973 u87 87),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1943,Z5799,Z1943,Z1943⟩,⟨Z2807,Z7215,Z2807,Z2807⟩⟩,⟨⟨(R u65 Z226 65),Z4474,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1254,(R Z5229 u87 87),Z1254,Z1254⟩,⟨Z2093,Z6304,Z2093,Z2093⟩,⟨Z3089,Z7479,Z3089,Z3089⟩⟩,⟨⟨(R u43 Z531 43),(R Z4680 u120 120),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1490,(R Z5534 u87 87),Z1490,Z1490⟩,⟨(R u107 Z2278 107),(R Z6700 u64 64),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3375,(R Z7653 u94 94),Z3375,Z3375⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4844 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u80 Z1670 80),Z5706,(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u113 Z2550 113),Z6943,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3758,(R Z7791 u94 94),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4106 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u22 Z1106 22),Z5004,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1981,Z5825,Z1981,Z1981⟩,⟨Z2852,(R Z7257 u94 94),Z2852,Z2852⟩⟩,⟨⟨Z300,Z4524,Z300,Z300⟩,⟨(R u26 Z1324 26),Z5265,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2197,(R Z6416 u94 94),Z2197,Z2197⟩,⟨(R u126 (R u109 Z3141 109) 126),Z7570,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R u80 Z604 80),(R Z4740 u8 8),(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1573,(R Z5556 u87 87),Z1573,Z1573⟩,⟨(R u109 Z2326 109),Z6793,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3467,(R (R Z7688 u28 28) u94 94),Z3467,Z3467⟩⟩,⟨⟨Z957,(R Z4863 u8 8),Z957,Z957⟩,⟨Z1771,Z5726,Z1771,Z1771⟩,⟨(R u113 Z2605 113),(R Z6972 u28 28),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3826,Z7834,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4220,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1154,Z5022,Z1154,Z1154⟩,⟨Z2025,Z5867,Z2025,Z2025⟩,⟨(R u26 Z2962 26),(R Z7422 u64 64),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z383,Z4566,Z383,Z383⟩,⟨Z1393,Z5293,Z1393,Z1393⟩,⟨(R u107 Z2228 107),(R Z6498 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3234 u64 64),(R Z7597 u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4776 u8 8),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1589,(R (R Z5583 u87 87) u120 120),Z1589,Z1589⟩,⟨(R Z2457 u16 16),Z6833,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3591,(R (R Z7738 u28 28) u94 94),Z3591,Z3591⟩⟩,⟨⟨Z999,(R Z4882 u8 8),Z999,Z999⟩,⟨Z1833,Z5754,Z1833,Z1833⟩,⟨Z2662,(R Z7001 u94 94),Z2662,Z2662⟩,Z3875⟩⟩,⟨⟨⟨Z175,(R Z4378 u87 87),Z175,Z175⟩,⟨(R u22 Z1203 22),Z5044,(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨Z2054,Z6088,Z2054,Z2054⟩,⟨(R u107 Z3035 107),(R Z7447 u28 28),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u65 Z449 65),Z4620,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1456,Z5363,Z1456,Z1456⟩,⟨(R u43 Z2246 43),(R Z6588 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3297,(R Z7622 u64 64),Z3297,Z3297⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4814 u8 8) u87 87),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R Z1623 u87 87),Z5673,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2513 113),Z6897,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3656,(R Z7769 u94 94),Z3656,Z3656⟩⟩,⟨⟨Z1027,Z4925,Z1027,Z1027⟩,⟨Z1883,(R Z5775 u120 120),Z1883,Z1883⟩,⟨(R u113 Z2718 113),(R Z7035 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩,(R Z4010 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4082,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1093 u86 86),(R Z4978 u87 87),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1962,Z5804,Z1962,Z1962⟩,⟨(R Z2834 u120 120),(R Z7228 u28 28),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u65 Z237 65),Z4490,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1293,Z5248,Z1293,Z1293⟩,⟨(R Z2100 u120 120),Z6326,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z3096,(R Z7492 u94 94),Z3096,Z3096⟩⟩,⟨⟨(R u107 Z551 107),(R Z4696 u120 120),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1509,(R Z5541 u87 87),Z1509,Z1509⟩,⟨(R u45 Z2301 45),(R Z6722 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3388,(R Z7657 u94 94),Z3388,Z3388⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4849 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5711,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2554 113),Z6960,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3762,(R (R Z7796 u64 64) u94 94),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4118,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u22 Z1110 22),(R Z5008 u120 120),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R Z1990 u110 110),(R Z5834 u120 120),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R Z2861 u64 64),(R Z7271 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z323 u8 8),Z4534,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R (R u26 Z1330 26) u28 28),(R Z5273 u120 120),(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,⟨(R Z2204 u110 110),Z6442,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u109 Z3151 109),Z7575,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z618,(R Z4744 u8 8),Z618,Z618⟩,⟨Z1577,(R Z5561 u87 87),Z1577,Z1577⟩,⟨(R u45 Z2331 45),(R Z6809 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3505,(R (R Z7696 u28 28) u64 64),Z3505,Z3505⟩⟩,⟨⟨Z971,(R Z4868 u8 8),Z971,Z971⟩,⟨Z1778,(R Z5734 u120 120),Z1778,Z1778⟩,⟨(R u113 Z2617 113),Z6976,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4230,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1159,Z5026,Z1159,Z1159⟩,⟨Z2034,Z6014,Z2034,Z2034⟩,⟨(R u126 Z2984 126),Z7427,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u80 Z390 80),(R Z4574 u120 120),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1407,Z5300,Z1407,Z1407⟩,⟨(R u107 Z2233 107),(R Z6537 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3244,(R Z7601 u94 94),Z3244,Z3244⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z4781 u8 8),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1599,Z5657,Z1599,Z1599⟩,⟨(R u80 Z2479 80),(R Z6850 u94 94),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3615,(R Z7744 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z1008,(R Z4886 u8 8),Z1008,Z1008⟩,⟨Z1850,Z5758,Z1850,Z1850⟩,⟨Z2670,(R Z7005 u94 94),Z2670,Z2670⟩,Z3883⟩⟩,⟨⟨⟨Z185,(R Z4388 u87 87),Z185,Z185⟩,⟨Z1210,Z5050,Z1210,Z1210⟩,⟨Z2061,(R Z6136 u94 94),Z2061,Z2061⟩,⟨(R u107 Z3044 107),(R Z7453 u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u26 Z473 26),(R Z4636 u120 120),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R Z1460 u90 90),Z5377,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u43 Z2250 43),(R (R Z6598 u64 64) u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3315 u120 120),(R Z7631 u64 64),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R (R Z4818 u8 8) u87 87),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),Z5679,(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2517 113),(R Z6908 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3680,(R (R Z7775 u64 64) u94 94),Z3680,Z3680⟩⟩,⟨⟨Z1031,(R Z4933 u120 120),Z1031,Z1031⟩,⟨Z1887,Z5782,Z1887,Z1887⟩,⟨(R u113 Z2726 113),(R Z7098 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩,(R Z4024 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4090,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u22 Z1098 22),Z4994,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1968,Z5810,Z1968,Z1968⟩,⟨(R (R Z2838 u87 87) u120 120),(R Z7239 u94 94),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z4500 u120 120),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R Z1305 u90 90),(R Z5254 u120 120),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6346 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3102,Z7520,Z3102,Z3102⟩⟩,⟨⟨(R u107 Z558 107),Z4708,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1515 u94 94),(R Z5545 u87 87),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2311 45),Z6758,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3436,Z7668,Z3436,Z3436⟩⟩,⟨⟨(R u26 (R u22 Z900 22) 26),(R Z4854 u8 8),(R u26 (R u22 Z900 22) 26),(R u26 (R u22 Z900 22) 26)⟩,⟨Z1742,Z5716,Z1742,Z1742⟩,⟨(R u113 Z2558 113),Z6964,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3793,(R Z7817 u64 64),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4200 u87 87),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z1114 22),Z5013,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R Z1995 u110 110),Z5846,(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨(R Z2865 u64 64),(R Z7413 u28 28),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z347 u87 87),Z4542,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R Z1381 u28 28),Z5279,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u43 Z2214 43),(R Z6456 u28 28),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 Z3195 126),(R Z7579 u94 94),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4748 u8 8),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1581,(R Z5571 u87 87),Z1581,Z1581⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6813,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3536,(R Z7703 u94 94),Z3536,Z3536⟩⟩,⟨⟨Z986,(R (R Z4872 u8 8) u120 120),Z986,Z986⟩,⟨Z1782,Z5742,Z1782,Z1782⟩,⟨Z2639,(R Z6981 u64 64),Z2639,Z2639⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4238 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1164,(R Z5032 u120 120),Z1164,Z1164⟩,⟨Z2044,Z6054,Z2044,Z2044⟩,⟨(R u43 Z3002 43),Z7432,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u80 Z394 80),Z4586,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1411,Z5306,Z1411,Z1411⟩,⟨(R u107 Z2237 107),(R (R Z6566 u28 28) u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3260,Z7608,Z3260,Z3260⟩⟩,⟨⟨(R Z747 u16 16),(R Z4789 u8 8),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1610,Z5662,Z1610,Z1610⟩,⟨(R u49 Z2505 49),(R (R Z6855 u64 64) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3619,(R Z7754 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z1018,(R Z4891 u8 8),Z1018,Z1018⟩,⟨Z1858,Z5763,Z1858,Z1858⟩,⟨(R Z2677 u120 120),(R Z7015 u64 64),(R Z2677 u120 120),(R Z2677 u120 120)⟩,(R Z3974 u8 8)⟩⟩,⟨⟨⟨Z189,(R Z4400 u87 87),Z189,Z189⟩,⟨Z1219,(R Z5194 u87 87),Z1219,Z1219⟩,⟨Z2077,Z6190,Z2077,Z2077⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7457 u94 94),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u78 Z496 78),Z4656,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1466,(R Z5522 u87 87),Z1466,Z1466⟩,⟨(R u107 Z2270 107),Z6630,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3339,(R Z7644 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R (R (R Z4822 u8 8) u87 87) u120 120),(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1656,(R Z5694 u120 120),Z1656,Z1656⟩,⟨Z2522,Z6935,Z2522,Z2522⟩,⟨Z3688,(R (R Z7781 u64 64) u94 94),Z3688,Z3688⟩⟩,⟨⟨Z1035,Z4941,Z1035,Z1035⟩,⟨(R u45 Z1892 45),Z5789,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u126 Z2768 126),(R Z7141 u94 94),(R u126 Z2768 126),(R u126 Z2768 126)⟩,(R Z4032 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4048 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1040,(R Z4969 u87 87),Z1040,Z1040⟩,⟨(R u109 Z1931 109),Z5796,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2795,(R Z7193 u94 94),Z2795,Z2795⟩⟩,⟨⟨(R u1 Z206 1),(R Z4412 u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R (R Z1251 u86 86) u87 87) u120 120),(R Z5224 u87 87),(R (R (R Z1251 u86 86) u87 87) u120 120),(R (R (R Z1251 u86 86) u87 87) u120 120)⟩,⟨Z2086,Z6298,Z2086,Z2086⟩,⟨Z3080,Z7470,Z3080,Z3080⟩⟩,⟨⟨Z512,Z4674,Z512,Z512⟩,⟨Z1487,(R (R Z5528 u87 87) u120 120),Z1487,Z1487⟩,⟨(R u107 Z2275 107),(R Z6672 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3359,(R Z7650 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u80 Z821 80),(R Z4840 u8 8),(R u80 Z821 80),(R u80 Z821 80)⟩,⟨(R u80 Z1661 80),Z5701,(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u49 Z2528 49),Z6940,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3719,(R Z7787 u94 94),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4102,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u22 Z1103 22),Z5001,(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1975,(R Z5819 u120 120),Z1975,Z1975⟩,⟨Z2846,(R Z7253 u28 28),Z2846,Z2846⟩⟩,⟨⟨(R u78 Z288 78),Z4516,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u26 Z1315 26),Z5262,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2176,Z6406,Z2176,Z2176⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7567,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨Z599,(R Z4735 u8 8),Z599,Z599⟩,⟨(R u26 (R u22 Z1524 22) 26),(R Z5553 u87 87),(R u26 (R u22 Z1524 22) 26),(R u26 (R u22 Z1524 22) 26)⟩,⟨(R u109 Z2323 109),Z6787,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3463,Z7678,Z3463,Z3463⟩⟩,⟨⟨(R (R Z934 u86 86) u90 90),(R Z4860 u8 8),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z1768,Z5722,Z1768,Z1768⟩,⟨(R u113 Z2602 113),Z6969,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3818,(R Z7826 u64 64),Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z88,Z4214,Z88,Z88⟩,⟨Z1151,Z5018,Z1151,Z1151⟩,⟨Z2020,Z5861,Z2020,Z2020⟩,⟨(R u113 Z2937 113),Z7419,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z380,Z4558,Z380,Z380⟩,⟨Z1389,Z5285,Z1389,Z1389⟩,⟨(R u43 Z2225 43),Z6480,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z7593 u28 28),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4773 u8 8),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1586,(R (R Z5577 u87 87) u120 120),Z1586,Z1586⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6824,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3578,(R (R Z7733 u28 28) u94 94),Z3578,Z3578⟩⟩,⟨⟨Z993,(R Z4878 u8 8),Z993,Z993⟩,⟨(R u107 Z1827 107),(R Z5749 u120 120),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2651,(R Z6998 u28 28),Z2651,Z2651⟩,Z3864⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4252,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1173,Z5039,Z1173,Z1173⟩,⟨Z2050,Z6078,Z2050,Z2050⟩,⟨(R u107 Z3028 107),Z7442,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u80 Z399 80),Z4604,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1447,(R Z5335 u87 87),Z1447,Z1447⟩,⟨(R u43 Z2243 43),(R Z6582 u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 Z3293 126),Z7618,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u80 Z753 80),(R (R Z4795 u8 8) u120 120),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R Z1620 u87 87),(R Z5668 u120 120),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u113 Z2510 113),Z6886,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3639,(R Z7764 u28 28),Z3639,Z3639⟩⟩,⟨⟨Z1024,(R (R Z4898 u8 8) u120 120),Z1024,Z1024⟩,⟨Z1875,(R Z5770 u120 120),Z1875,Z1875⟩,⟨(R u113 Z2712 113),Z7027,(R u113 Z2712 113),(R u113 Z2712 113)⟩,(R Z4004 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4076,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1089 u86 86) u87 87),(R Z4974 u87 87),(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨Z1955,Z5801,Z1955,Z1955⟩,⟨Z2810,(R Z7217 u28 28),Z2810,Z2810⟩⟩,⟨⟨(R u65 Z227 65),Z4476,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1255 26),(R Z5230 u87 87),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R Z2096 u120 120),Z6306,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z3091,Z7484,Z3091,Z3091⟩⟩,⟨⟨(R u107 Z542 107),Z4682,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1503,(R Z5536 u87 87),Z1503,Z1503⟩,⟨Z2294,(R Z6708 u64 64),Z2294,Z2294⟩,⟨Z3382,(R Z7654 u94 94),Z3382,Z3382⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4845 u8 8) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u80 Z1671 80),Z5708,(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R u113 Z2551 113),(R Z6945 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3759,(R Z7792 u94 94),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4108 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u22 Z1107 22),Z5005,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1982,Z5827,Z1982,Z1982⟩,⟨Z2853,(R Z7261 u94 94),Z2853,Z2853⟩⟩,⟨⟨Z314,Z4528,Z314,Z314⟩,⟨(R u26 Z1325 26),Z5267,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2201,Z6426,Z2201,Z2201⟩,⟨(R u109 Z3143 109),Z7571,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u80 Z608 80),(R Z4741 u8 8),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1574,(R Z5558 u87 87),Z1574,Z1574⟩,⟨(R u109 Z2327 109),Z6794,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3498,(R Z7691 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z959,(R (R Z4864 u8 8) u120 120),Z959,Z959⟩,⟨Z1772,(R Z5728 u120 120),Z1772,Z1772⟩,⟨(R u113 Z2613 113),(R Z6973 u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3827,(R Z7836 u64 64),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4222,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1155,Z5023,Z1155,Z1155⟩,⟨Z2026,(R Z5870 u120 120),Z2026,Z2026⟩,⟨(R u126 Z2973 126),(R Z7424 u28 28),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u80 Z387 80),Z4568,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1397,(R Z5294 u120 120),Z1397,Z1397⟩,⟨(R u107 Z2229 107),Z6510,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z3235 u64 64),(R Z7598 u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R Z4778 u8 8),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1590,(R Z5585 u87 87),Z1590,Z1590⟩,⟨(R (R Z2458 u16 16) u64 64),Z6837,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3595,(R (R Z7739 u28 28) u94 94),Z3595,Z3595⟩⟩,⟨⟨Z1001,(R Z4883 u8 8),Z1001,Z1001⟩,⟨Z1837,Z5755,Z1837,Z1837⟩,⟨Z2663,(R Z7002 u94 94),Z2663,Z2663⟩,Z3880⟩⟩,⟨⟨⟨Z177,(R Z4380 u87 87),Z177,Z177⟩,⟨(R u22 Z1205 22),Z5046,(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨Z2055,(R Z6098 u64 64),Z2055,Z2055⟩,⟨(R u107 Z3037 107),(R Z7449 u28 28),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z455,Z4624,Z455,Z455⟩,⟨Z1457,Z5368,Z1457,Z1457⟩,⟨(R u43 Z2247 43),(R Z6592 u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u126 Z3302 126),Z7623,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z776,(R (R Z4815 u8 8) u87 87),Z776,Z776⟩,⟨Z1625,Z5675,Z1625,Z1625⟩,⟨(R u113 Z2514 113),Z6904,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3671,(R Z7772 u94 94),Z3671,Z3671⟩⟩,⟨⟨Z1028,Z4928,Z1028,Z1028⟩,⟨Z1884,Z5776,Z1884,Z1884⟩,⟨(R u113 Z2719 113),(R Z7073 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R Z4012 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4084,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1094 u87 87),Z4991,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1964,Z5806,Z1964,Z1964⟩,⟨(R (R Z2835 u87 87) u120 120),(R Z7229 u94 94),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z239 65),Z4494,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1301 u90 90),Z5249,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R Z2101 u120 120),Z6328,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z3099,(R Z7502 u28 28),Z3099,Z3099⟩⟩,⟨⟨(R u107 Z554 107),Z4698,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1510,(R Z5542 u87 87),Z1510,Z1510⟩,⟨(R u45 Z2306 45),Z6724,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3432,(R Z7658 u94 94),Z3432,Z3432⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4850 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5712,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2555 113),(R Z6961 u28 28),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3763,Z7805,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4120,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 Z1111 22),Z5009,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R Z1991 u110 110),Z5836,(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨(R Z2862 u64 64),(R Z7402 u94 94),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z330,Z4535,Z330,Z330⟩,⟨(R (R u26 Z1331 26) u28 28),Z5276,(R (R u26 Z1331 26) u28 28),(R (R u26 Z1331 26) u28 28)⟩,⟨(R Z2206 u110 110),(R Z6446 u64 64),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u126 Z3185 126),Z7576,(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4745 u8 8),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1578,(R (R Z5562 u87 87) u120 120),Z1578,Z1578⟩,⟨(R u45 Z2334 45),Z6810,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3506,(R Z7697 u94 94),Z3506,Z3506⟩⟩,⟨⟨Z982,(R Z4869 u8 8),Z982,Z982⟩,⟨Z1779,Z5738,Z1779,Z1779⟩,⟨Z2626,Z6977,Z2626,Z2626⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4232,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1160,Z5028,Z1160,Z1160⟩,⟨Z2035,Z6042,Z2035,Z2035⟩,⟨(R u126 Z2989 126),Z7428,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z391,(R Z4576 u120 120),Z391,Z391⟩,⟨Z1408,Z5302,Z1408,Z1408⟩,⟨(R u107 Z2234 107),(R Z6538 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3246,(R Z7602 u94 94),Z3246,Z3246⟩⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),(R Z4783 u8 8),(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨Z1602,Z5658,Z1602,Z1602⟩,⟨(R u80 Z2481 80),(R Z6851 u94 94),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3616,(R Z7745 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R Z1011 u28 28),(R Z4888 u8 8),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1852,Z5760,Z1852,Z1852⟩,⟨Z2674,(R Z7006 u94 94),Z2674,Z2674⟩,Z3884⟩⟩,⟨⟨⟨Z186,(R Z4392 u87 87),Z186,Z186⟩,⟨(R u22 Z1212 22),(R Z5051 u120 120),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2063,Z6160,Z2063,Z2063⟩,⟨(R u107 Z3045 107),(R Z7454 u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u26 Z475 26),Z4640,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R Z1461 u90 90),(R Z5378 u120 120),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u43 Z2251 43),(R (R Z6599 u64 64) u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3322,(R Z7633 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R (R Z4819 u8 8) u87 87),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5683 u120 120),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2518 113),Z6913,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3683,(R Z7776 u94 94),Z3683,Z3683⟩⟩,⟨⟨Z1032,Z4934,Z1032,Z1032⟩,⟨Z1888,(R Z5783 u120 120),Z1888,Z1888⟩,⟨Z2734,(R Z7109 u94 94),Z2734,Z2734⟩,(R Z4026 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4092,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z1099 22),Z4996,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1969,(R Z5811 u120 120),Z1969,Z1969⟩,⟨(R Z2839 u87 87),Z7246,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u78 Z275 78),Z4502,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1306,Z5255,Z1306,Z1306⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6348 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3103,(R Z7535 u94 94),Z3103,Z3103⟩⟩,⟨⟨Z559,(R Z4712 u120 120),Z559,Z559⟩,⟨(R Z1516 u94 94),(R Z5546 u87 87),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2319 109),Z6781,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3437,Z7669,Z3437,Z3437⟩⟩,⟨⟨(R (R Z930 u86 86) u90 90),(R (R Z4855 u8 8) u120 120),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨Z1743,Z5718,Z1743,Z1743⟩,⟨(R u49 Z2576 49),Z6965,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3794,Z7818,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4206,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u22 Z1115 22),Z5014,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1996,(R Z5853 u120 120),Z1996,Z1996⟩,⟨(R Z2866 u64 64),(R Z7414 u94 94),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z349 u87 87),Z4544,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1382 u28 28),Z5280,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u43 Z2221 43),(R Z6458 u94 94),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u126 (R Z3205 u110 110) 126),Z7584,(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4750 u8 8),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1582,(R Z5572 u87 87),Z1582,Z1582⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6820 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3564,(R (R Z7704 u64 64) u94 94),Z3564,Z3564⟩⟩,⟨⟨(R Z988 u87 87),(R Z4873 u8 8),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u43 Z1789 43),(R Z5743 u120 120),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2645,(R Z6982 u28 28),Z2645,Z2645⟩,Z3860⟩⟩,⟨⟨⟨Z139,(R Z4240 u120 120),Z139,Z139⟩,⟨Z1165,Z5035,Z1165,Z1165⟩,⟨Z2046,Z6056,Z2046,Z2046⟩,⟨(R u43 Z3005 43),(R Z7433 u64 64),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z395,Z4588,Z395,Z395⟩,⟨Z1412,(R Z5309 u120 120),Z1412,Z1412⟩,⟨(R u107 Z2238 107),(R Z6574 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3261,Z7609,Z3261,Z3261⟩⟩,⟨⟨(R Z748 u16 16),(R Z4791 u8 8),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1611,Z5663,Z1611,Z1611⟩,⟨(R u113 Z2506 113),Z6865,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3620,(R Z7755 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z1019,(R Z4893 u8 8),Z1019,Z1019⟩,⟨Z1862,(R Z5764 u120 120),Z1862,Z1862⟩,⟨(R Z2679 u120 120),Z7016,(R Z2679 u120 120),(R Z2679 u120 120)⟩,(R Z3976 u8 8)⟩⟩,⟨⟨⟨Z190,(R Z4402 u87 87),Z190,Z190⟩,⟨Z1244,Z5198,Z1244,Z1244⟩,⟨Z2079,(R Z6198 u94 94),Z2079,Z2079⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7458 u94 94),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u78 Z498 78),(R Z4660 u120 120),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1467,(R Z5523 u87 87),Z1467,Z1467⟩,⟨(R u107 Z2271 107),Z6638,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3351,(R Z7646 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R (R Z4823 u8 8) u87 87),(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨(R u80 Z1657 80),Z5695,(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u49 Z2523 49),(R Z6936 u28 28),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3707,(R Z7782 u94 94),Z3707,Z3707⟩⟩,⟨⟨Z1036,Z4942,Z1036,Z1036⟩,⟨(R u109 Z1918 109),Z5791,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u126 Z2777 126),(R Z7142 u94 94),(R u126 Z2777 126),(R u126 Z2777 126)⟩,(R (R Z4036 u8 8) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32721 ok32721)
