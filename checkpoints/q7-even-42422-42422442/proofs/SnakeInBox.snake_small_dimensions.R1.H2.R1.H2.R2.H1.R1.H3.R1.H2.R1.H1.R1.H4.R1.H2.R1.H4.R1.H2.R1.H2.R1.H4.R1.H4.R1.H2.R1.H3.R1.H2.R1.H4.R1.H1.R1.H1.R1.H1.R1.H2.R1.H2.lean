import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s31066 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195205) (lf 828740400788733966) (lf 57349)) (node (lf 57727649128487) (lf 819734300642885648) (lf 57727649128487) (lf 57727649128487)) (node (lf 7822338331541218279556) (lf 1080980466318344232) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449927719) (lf 950349690858405902) (lf 7449927719) (lf 7449927719))) (node (node (lf 7379382255801213173892) (lf 3228021) (lf 11945869362) (lf 7379382255801213173892)) (node (lf 25841409253391) (lf 9297870665461944008728) (lf 25841409253391) (lf 25841409253391)) (node (lf 12322785372643846045710) (lf 1080963973643681838) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 9298240007367613317292) (lf 1004410480183771174) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14026940559) (lf 102265520603176) (lf 6494019617145101828134) (lf 14026940559)) (node (lf 16443138197) (lf 1008889887468552216) (lf 16443138197) (lf 16443138197)) (node (lf 102762089264516544363790356) (lf 1135007169977974838) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13724936103172250566740) (lf 129757338239036) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 3959676955) (lf 927853686511222860) (lf 8781587024572645507120) (lf 3959676955)) (node (lf 1126002723126591642) (lf 954849990474891294) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1126021966727823514) (lf 8855365006862502707272) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3293443) (lf 6789167505832317108232) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1204363) (lf 3440975) (lf 6494019607249497178132) (lf 1204363)) (node (lf 1400875) (lf 7379535378184181071888) (lf 1400875) (lf 1400875)) (node (lf 57729259986953) (lf 1080958476085477420) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807456308923179341512744) (lf 1004399483859370004) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11476885643) (lf 3473791) (lf 130854635290686) (lf 11476885643)) (node (lf 26941189333009) (lf 7527046284777389129752) (lf 26941189333009) (lf 26941189333009)) (node (lf 53331750412361) (lf 927851479636181038) (lf 53331750412361) (lf 53331750412361)) (node (lf 1974385) (lf 1062972119015325738) (lf 1974385) (lf 1974385))) (node (node (lf 1220629) (lf 94568939716652) (lf 936839987327369254) (lf 1220629)) (node (lf 101717107859607) (lf 774706000413687838) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827033) (lf 918836586618650682) (lf 1827033) (lf 1827033)) (node (lf 8121032761) (lf 1071984269629177960) (lf 8121032761) (lf 8121032761))) (node (node (lf 1288063580369010710) (lf 1135030262339436640) (lf 936853181466918972) (lf 1288063580369010710)) (node (lf 4228341815) (lf 94566053412904) (lf 4228341815) (lf 4228341815)) (node (lf 123709958062288) (lf 8855392030659290234956) (lf 123709958062288) (lf 123709958062288)) (node (lf 3473689) (lf 828737102253850632) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1351813) (lf 3391835) (lf 93469628776486) (lf 1351813)) (node (lf 26941055131685) (lf 7822320286348798918672) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311039013001) (lf 8855301941074556616748) (lf 119311039013001) (lf 119311039013001)) (node (lf 16846266603) (lf 1728572) (lf 16846266603) (lf 16846266603))) (node (node (lf 17043571204107) (lf 79172890550288) (lf 8707610890496253411364) (lf 17043571204107)) (node (lf 91882494582086001678942224) (lf 819738703118647320) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 101553901283135817486237712) (lf 1135020364117164078) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129722499121) (lf 1071979318672736304) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14295408773) (lf 138551552344110) (lf 801734196187250730) (lf 14295408773)) (node (lf 66524816023607) (lf 1008893184392413214) (lf 66524816023607) (lf 66524816023607)) (node (lf 5973385289) (lf 8265042170506912530496) (lf 5973385289) (lf 5973385289)) (node (lf 139105067245805) (lf 91268592222216) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1400995) (lf 8264825971336519286800) (lf 1071986461069115452) (lf 1400995)) (node (lf 105015844192414) (lf 1135007169977434152) (lf 105015844192414) (lf 105015844192414)) (node (lf 1892515) (lf 8855446078252865290324) (lf 1892515) (lf 1892515)) (node (lf 3211559) (lf 8707745983091911983112) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208417415) (lf 3228009) (lf 107763548586026) (lf 11208417415)) (node (lf 11879686309) (lf 8265096187314162008080) (lf 11879686309) (lf 11879686309)) (node (lf 59928820162629) (lf 927836089292013612) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016824881924623630434348) (lf 1004403882979688484) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 927828394321764490) (lf 89620399194136) (lf 801730897652367396) (lf 927828394321764490)) (node (lf 63225878470707) (lf 8265042148516679974936) (lf 63225878470707) (lf 63225878470707)) (node (lf 132506252353681) (lf 8855301946572114755638) (lf 132506252353681) (lf 132506252353681)) (node (lf 8892402629997261095088) (lf 1004407182856798264) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 13745439023113) (lf 954870336271843392) (lf 9003074050948594499626) (lf 13745439023113)) (node (lf 33539064487979) (lf 7600923336363444011038) (lf 33539064487979) (lf 33539064487979)) (node (lf 761883) (lf 8855392024062220468288) (lf 761883) (lf 761883)) (node (lf 925793) (lf 6789140484234552836104) (lf 925793) (lf 925793))) (node (node (lf 88859811120685952419553314) (lf 900799095143464976) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953518256) (lf 927851479636181032) (lf 12953518256) (lf 12953518256)) (node (lf 7852564549) (lf 1004396184519131144) (lf 7852564549) (lf 7852564549)) (node (lf 3162419) (lf 130851414065166) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 155655) (lf 3342661) (lf 1044913185855340558) (lf 155655)) (node (lf 31339370061861) (lf 918813493921431568) (lf 31339370061861) (lf 31339370061861)) (node (lf 1630279) (lf 123153356161064) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 1004399483456716814) (lf 16040911015) (lf 16040911015))) (node (node (lf 900803498022609028) (lf 3375481) (lf 12348522552) (lf 900803498022609028)) (node (lf 61026049810447) (lf 837753097467265048) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405666967695) (lf 927843783054671918) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856700463) (lf 1062972118746890278) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 11879456905) (lf 112163272884264) (lf 6567833615037838524454) (lf 11879456905)) (node (lf 16443023509) (lf 1134990677303558168) (lf 16443023509) (lf 16443023509)) (node (lf 1098997070630109380) (lf 7822284280641524072506) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1135041812513980628) (lf 134155384815676) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1269907) (lf 1135019269370642508) (lf 9003074054247129382960) (lf 1269907)) (node (lf 1423172670715281452) (lf 9298167906335885885470) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 6241820749) (lf 954873080219074632) (lf 6241820749) (lf 6241820749)) (node (lf 3547567) (lf 8560054936911655288840) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3244369) (lf 8707655917696434176020) (lf 7158066364012550996100)) (node (lf 90067113590792198824411146) (lf 837748703581650960) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729796874249) (lf 7527091331768779194412) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789388489) (lf 1044957719029415956) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1417355) (lf 13086605347) (lf 129756331606096) (lf 1417355)) (node (lf 35737416605737) (lf 8855211858086892765208) (lf 35737416605737) (lf 35737416605737)) (node (lf 53331750412305) (lf 109959216431150) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856946225) (lf 1004400585250062384) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1243039678052057092) (lf 107215269134382) (lf 1098969576328626214) (lf 1243039678052057092)) (node (lf 135802505322675) (lf 7379472335485979164702) (lf 135802505322675) (lf 135802505322675)) (node (lf 1728711) (lf 8855392020763685584954) (lf 1728711) (lf 1728711)) (node (lf 1007675) (lf 1099008065611399276) (lf 1007675) (lf 1007675))) (node (node (lf 105014031999119) (lf 131954482544752) (lf 1098982770468175932) (lf 105014031999119)) (node (lf 34638307647519) (lf 109955994992680) (lf 34638307647519) (lf 34638307647519)) (node (lf 876647) (lf 1008918474770874444) (lf 876647) (lf 876647)) (node (lf 3408159) (lf 9002839845076273135624) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221798021) (lf 3318163) (lf 11140562982) (lf 13221798021)) (node (lf 59926403964965) (lf 9298059812248247402512) (lf 59926403964965) (lf 59926403964965)) (node (lf 7969930299079227113608) (lf 8265042159511796252716) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040943819) (lf 14966980688) (lf 16040943819) (lf 16040943819))) (node (node (lf 43433863553039) (lf 1134996725959720976) (lf 765702100633337892) (lf 43433863553039)) (node (lf 106114751766673) (lf 8264979098121896673304) (lf 106114751766673) (lf 106114751766673)) (node (lf 132505178595529) (lf 1135023662652096558) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192107241) (lf 1004403883919212594) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3691241495) (lf 1080971125167358006) (lf 9002839863767970807850) (lf 3691241495)) (node (lf 35737953443865) (lf 6863008537417445982238) (lf 35737953443865) (lf 35737953443865)) (node (lf 8120967257) (lf 7600977398250670227520) (lf 8120967257) (lf 8120967257)) (node (lf 139105000128748) (lf 101164197019656) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 10773348923201055662114) (lf 711647908646338576) (lf 8560226103384309628990) (lf 10773348923201055662114)) (node (lf 4362592317) (lf 1080966172666970152) (lf 4362592317) (lf 4362592317)) (node (lf 1990851) (lf 9298239993616737894484) (lf 1990851) (lf 1990851)) (node (lf 3457321) (lf 9003056017858387312648) (lf 3457321) (lf 3457321)))) (node (node (node (lf 40133852209157) (lf 3178861) (lf 130853293113386) (lf 40133852209157)) (node (lf 1062946280693907620) (lf 8855446040869469945872) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12249124504285802504266) (lf 9298113870836938735660) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 139104396091621) (lf 950373881590972452) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 26939175854089) (lf 107212987236382) (lf 9002839860469435924516) (lf 26939175854089)) (node (lf 11289920815357025861650) (lf 7822338305145354944536) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8855446076609906966672) (lf 8855355989767643299894) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1990771) (lf 1071979319209607224) (lf 1990771) (lf 1990771))) (node (node (lf 10330573028832560988180) (lf 1080971125838446656) (lf 8560118009296671146032) (lf 10330573028832560988180)) (node (lf 94905178124558541550665754) (lf 864777997927317534) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 614427) (lf 1008911877701107776) (lf 614427) (lf 614427)) (node (lf 8389599329) (lf 8707601867903835865096) (lf 8389599329) (lf 8389599329))) (node (node (lf 127005875298439) (lf 1008885487810969616) (lf 127005875298439) (lf 127005875298439)) (node (lf 1630403) (lf 109959216431144) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 1004403881100640264) (lf 16443580645) (lf 16443580645)) (node (lf 3408183) (lf 7674584203072756809742) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138821) (lf 3457353) (lf 8781587005880947834894) (lf 1138821)) (node (lf 57728185999397) (lf 79172890640400) (lf 57728185999397) (lf 57728185999397)) (node (lf 15503794375) (lf 138546787581992) (lf 15503794375) (lf 15503794375)) (node (lf 1908841) (lf 122605076447246) (lf 1908841) (lf 1908841))) (node (node (lf 5033517067) (lf 3539321) (lf 12751192124) (lf 5033517067)) (node (lf 61027123585039) (lf 927825091356852248) (lf 61027123585039) (lf 61027123585039)) (node (lf 8781650092566125297806) (lf 1135009369000722478) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192090831) (lf 1004399485335765034) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 936845489248256136) (lf 131954482479144) (lf 9002803832771928522790) (lf 936845489248256136)) (node (lf 134152365310100) (lf 837756396002148382) (lf 134152365310100) (lf 134152365310100)) (node (lf 729159) (lf 9298023806540972556346) (lf 729159) (lf 729159)) (node (lf 16577880247) (lf 1071979319612260414) (lf 16577880247) (lf 16577880247))) (node (node (lf 10671579275) (lf 1135020368882270286) (lf 882806686598266936) (lf 10671579275)) (node (lf 1564735) (lf 94561087356968) (lf 1564735) (lf 1564735)) (node (lf 1827023) (lf 9298239987019668127816) (lf 1827023) (lf 1827023)) (node (lf 3440913) (lf 792708305234821128) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2483200005) (lf 3473749) (lf 93469494558756) (lf 2483200005)) (node (lf 102815948431499) (lf 7600923328666862616592) (lf 102815948431499) (lf 102815948431499)) (node (lf 99135754527527676485861384) (lf 819749698234925100) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 128108541542600) (lf 14966636582) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1417361) (lf 878304191582781456) (lf 134155988795496) (lf 1417361)) (node (lf 62126769446957) (lf 918817891967942680) (lf 62126769446957) (lf 62126769446957)) (node (lf 44535388905489) (lf 1008918473160097838) (lf 44535388905489) (lf 44535388905489)) (node (lf 7584211025) (lf 122607358148656) (lf 7584211025) (lf 7584211025))) (node (node (lf 14295408787) (lf 116561319460910) (lf 792726996932493354) (lf 14295408787)) (node (lf 9076653869361651925158) (lf 8264916051025648255006) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2023647) (lf 1008908579166224442) (lf 2023647) (lf 2023647)) (node (lf 16846315707) (lf 6272532570977943535624) (lf 16846315707) (lf 16846315707))) (node (node (lf 999903581552427150) (lf 6346364587667236257808) (lf 1071964470836232252) (lf 999903581552427150)) (node (lf 106115691405495) (lf 123151745138728) (lf 106115691405495) (lf 106115691405495)) (node (lf 1892581) (lf 1135019264605880396) (lf 1892581) (lf 1892581)) (node (lf 3522847) (lf 1044909887320457224) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617368583) (lf 3473761) (lf 127554489745446) (lf 2617368583)) (node (lf 59927477755949) (lf 8855355968876922372112) (lf 59927477755949) (lf 59927477755949)) (node (lf 8560262142083443753096) (lf 7600977387255553949740) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9224444023324234301610) (lf 15973736558) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 87420906365063) (lf 878304192119652376) (lf 8707628904894762926116) (lf 87420906365063)) (node (lf 105564995944592) (lf 7379562404179991855128) (lf 105564995944592) (lf 105564995944592)) (node (lf 123709085556937) (lf 131949449314350) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192074417) (lf 950373882530496562) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12282175639) (lf 1008913531397734458) (lf 1044928579018129450) (lf 12282175639)) (node (lf 12953526455) (lf 9297978755151535980574) (lf 12953526455) (lf 12953526455)) (node (lf 8120901657) (lf 918839885153534016) (lf 8120901657) (lf 8120901657)) (node (lf 1720442135784570942) (lf 114358336749576) (lf 1720442135784570942) (lf 1720442135784570942))) (node (node (lf 11611185285) (lf 7822131135164449013776) (lf 8781713142954398154832) (lf 11611185285)) (node (lf 4362575929) (lf 918839882200645672) (lf 4362575929) (lf 4362575929)) (node (lf 1876069) (lf 1135030259722158176) (lf 1876069) (lf 1876069)) (node (lf 3260715) (lf 93468018163726) (lf 3260715) (lf 3260715)))) (node (node (node (lf 40134926082057) (lf 3309933) (lf 11811651632) (lf 40134926082057)) (node (lf 61026184060971) (lf 9298239956233342550032) (lf 61026184060971) (lf 61026184060971)) (node (lf 14027432133) (lf 1080958476622889004) (lf 14027432133) (lf 14027432133)) (node (lf 132507057627309) (lf 1071979317867429924) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1225005488064806920) (lf 927848736225869854) (lf 1044925280483246116) (lf 1225005488064806920)) (node (lf 12550824083) (lf 8855364980474223640600) (lf 12550824083) (lf 12550824083)) (node (lf 1745107) (lf 8855392018564662329398) (lf 1745107) (lf 1745107)) (node (lf 16443662515) (lf 122608297689148) (lf 16443662515) (lf 16443662515))) (node (node (lf 101715094462601) (lf 918844288233209928) (lf 936845484885508144) (lf 101715094462601)) (node (lf 138001528610995) (lf 9298059819944828796958) (lf 138001528610995) (lf 138001528610995)) (node (lf 2056415) (lf 1135012667536113728) (lf 2056415) (lf 2056415)) (node (lf 8389402689) (lf 6789149491433807593480) (lf 8389402689) (lf 8389402689))) (node (node (lf 1035927981061849222) (lf 774698303832293392) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 55531042086981) (lf 1080976068271767592) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676933) (lf 1004417075240370184) (lf 15906676933) (lf 15906676933)) (node (lf 3391803) (lf 6789167509130851991566) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138823) (lf 3457357) (lf 9932603412) (lf 1138823)) (node (lf 57727649128457) (lf 8264961079325340647440) (lf 57727649128457) (lf 57727649128457)) (node (lf 1646665) (lf 918828887084220460) (lf 1646665) (lf 1646665)) (node (lf 62129453998121) (lf 1044957718626762766) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1663115) (lf 3359103) (lf 15838576700) (lf 1663115)) (node (lf 26941189365801) (lf 1134990677302902808) (lf 26941189365801) (lf 26941189365801)) (node (lf 44535523156041) (lf 1008911876090232878) (lf 44535523156041) (lf 44535523156041)) (node (lf 1080995317913796814) (lf 1004410480452206634) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12013707411) (lf 918841537910636588) (lf 8560118003799113007142) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 954849988058611742) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 974919) (lf 900822188109135930) (lf 974919) (lf 974919)) (node (lf 8121147497) (lf 1062972121565462608) (lf 8121147497) (lf 8121147497))) (node (node (lf 1269909) (lf 1080987066810892384) (lf 1071957873766400056) (lf 1269909)) (node (lf 4362592303) (lf 927836086473162792) (lf 4362592303) (lf 4362592303)) (node (lf 123709958062288) (lf 8855365009061525962828) (lf 123709958062288) (lf 123709958062288)) (node (lf 3293461) (lf 8707655911099364409352) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10000343173) (lf 3424599) (lf 104464611000356) (lf 10000343173)) (node (lf 1053936882281627786) (lf 864770301345923088) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128107132035269) (lf 7379562415175108132908) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976939) (lf 14966718512) (lf 7449976939) (lf 7449976939))) (node (node (lf 1679493) (lf 927848735286345744) (lf 6494001601647080685604) (lf 1679493)) (node (lf 62125695639569) (lf 1080947480969199640) (lf 62125695639569) (lf 62125695639569)) (node (lf 62128917192777) (lf 954876376337989678) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722695761) (lf 1004417077924724784) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14295441557) (lf 131954482479150) (lf 8560081977201117233194) (lf 14295441557)) (node (lf 9076653868811560468630) (lf 819741997224280094) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023575) (lf 1135009369001230394) (lf 2023575) (lf 2023575)) (node (lf 8389566573) (lf 8559928836122088685576) (lf 8389566573) (lf 8389566573))) (node (node (lf 352291) (lf 7379382255796850196496) (lf 1098992666072973372) (lf 352291)) (node (lf 105565935583414) (lf 864791188308672552) (lf 105565935583414) (lf 105565935583414)) (node (lf 1876131) (lf 1008919574282502222) (lf 1876131) (lf 1876131)) (node (lf 3260709) (lf 7231979435594699227144) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355786375) (lf 3195235) (lf 97867943788586) (lf 13355786375)) (node (lf 130304007577771) (lf 8265069165716397735952) (lf 130304007577771) (lf 130304007577771)) (node (lf 15772278987) (lf 9298077842039919706156) (lf 15772278987) (lf 15772278987)) (node (lf 62129722466349) (lf 1004396186398179364) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 113810124955783) (lf 927848735823216664) (lf 7010555471708161441828) (lf 113810124955783)) (node (lf 131954281685136) (lf 8855301930079440338968) (lf 131954281685136) (lf 131954281685136)) (node (lf 132505178579089) (lf 8264979114614571089974) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507057660081) (lf 1071979318806954034) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12282224791) (lf 900825483422752832) (lf 7231979454286396899370) (lf 12282224791)) (node (lf 105565532897432) (lf 8855274911780210950174) (lf 105565532897432) (lf 105565532897432)) (node (lf 15101272265) (lf 8855365002464456196160) (lf 15101272265) (lf 15101272265)) (node (lf 1024065) (lf 134149546344456) (lf 1024065) (lf 1024065))) (node (node (lf 30239724216359) (lf 9297870661063897497616) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115624272048) (lf 1080969471201902632) (lf 106115624272048) (lf 106115624272048)) (node (lf 7047258149) (lf 9127485448) (lf 7047258149) (lf 7047258149)) (node (lf 3178801) (lf 107761669537806) (lf 3178801) (lf 3178801)))) (node (node (node (lf 84122371432581) (lf 3342703) (lf 127555160834096) (lf 84122371432581)) (node (lf 34637904994319) (lf 7084261376612771282968) (lf 34637904994319) (lf 34637904994319)) (node (lf 1695823) (lf 864791188308672558) (lf 1695823) (lf 1695823)) (node (lf 9298240007368016167084) (lf 1004403883113906214) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10035389090457605750792) (lf 1080971123556745246) (lf 8707718976887310499876) (lf 10035389090457605750792)) (node (lf 12416606357) (lf 8855392002071987912728) (lf 12416606357) (lf 12416606357)) (node (lf 1744981) (lf 1008906380142968886) (lf 1744981) (lf 1744981)) (node (lf 68727597867093) (lf 122609505796156) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 972878684850667668) (lf 109959216431139) (lf 1098975073886765104) (lf 972878684850667668)) (node (lf 855786745484361882) (lf 8855364983772758523934) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1728667) (lf 8855355999663247949896) (lf 1728667) (lf 1728667)) (node (lf 14167657960940944228416) (lf 8707610875103090622472) (lf 14167657960940944228416) (lf 14167657960940944228416))) (node (node (lf 22542605918217) (lf 7600833256674315042832) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115943859833552900) (lf 1008919572671741992) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369543845) (lf 1071979315988381704) (lf 15369543845) (lf 15369543845)) (node (lf 3277117) (lf 6789194530728616263694) (lf 3277117) (lf 3277117)))))) (node (node (node (node (node (lf 90117) (lf 3227973) (lf 855761998687207438) (lf 90117)) (node (lf 31338833174537) (lf 837748699420803088) (lf 31338833174537) (lf 31338833174537)) (node (lf 8412634141899923931268) (lf 116556286296104) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040927463) (lf 1004392886386851854) (lf 16040927463) (lf 16040927463))) (node (node (lf 900799099506311300) (lf 3277173) (lf 104465550524466) (lf 900799099506311300)) (node (lf 61026049810471) (lf 774702701744554008) (lf 61026049810471) (lf 61026049810471)) (node (lf 12322920481182758551566) (lf 100063611633710) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1957999) (lf 1004417077253636134) (lf 1957999) (lf 1957999))) (node (node (lf 97316511015049) (lf 107214866432040) (lf 765703200144965670) (lf 97316511015049)) (node (lf 12416491669) (lf 9298167903037351002136) (lf 12416491669) (lf 12416491669)) (node (lf 102762974726248130400632852) (lf 7379562422871689527354) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980549875) (lf 130856044576828) (lf 16980549875) (lf 16980549875))) (node (node (lf 3959644179) (lf 1008918479804039244) (lf 8707908134668730171440) (lf 3959644179)) (node (lf 35738222026797) (lf 9298113863140357341214) (lf 35738222026797) (lf 35738222026797)) (node (lf 6510321749) (lf 927851482454802504) (lf 6510321749) (lf 6510321749)) (node (lf 3318163) (lf 765686707470549000) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335435) (lf 3457359) (lf 765693304540315668) (lf 1335435)) (node (lf 32438747504683) (lf 7822257235954015617040) (lf 32438747504683) (lf 32438747504683)) (node (lf 57729796874309) (lf 94566053429292) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751488355205487591464) (lf 1004407180440879124) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 13624500363) (lf 3506559) (lf 127556503011396) (lf 13624500363)) (node (lf 35737416622097) (lf 7600833261072361553944) (lf 35737416622097) (lf 35737416622097)) (node (lf 62127843434569) (lf 954873077803057198) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856946281) (lf 1071979318270083114) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 46730922074131) (lf 107213927415852) (lf 1044926379994873894) (lf 46730922074131)) (node (lf 135802102669479) (lf 6715389548831227346974) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777863) (lf 9298077849736501100602) (lf 1777863) (lf 1777863)) (node (lf 113643491687329514818043960) (lf 1099005866588143720) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1288063580369010702) (lf 1135030264486920288) (lf 1044939574134423612) (lf 1288063580369010702)) (node (lf 34638576082975) (lf 100059182383144) (lf 34638576082975) (lf 34638576082975)) (node (lf 843877) (lf 954875279242330188) (lf 843877) (lf 843877)) (node (lf 3490073) (lf 7231952413996934955016) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1613957) (lf 3440987) (lf 96768163708966) (lf 1613957)) (node (lf 33538393350187) (lf 8265042144118633463824) (lf 33538393350187) (lf 33538393350187)) (node (lf 128107132035209) (lf 864785694508711980) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726091) (lf 1826876) (lf 15906726091) (lf 15906726091))) (node (node (lf 17043571204103) (lf 89619862323216) (lf 8781397866791225835556) (lf 17043571204103)) (node (lf 91882494649641645491191824) (lf 9297978751853001097240) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 123709085573325) (lf 1008922871206674478) (lf 123709085573325) (lf 123709085573325)) (node (lf 7584161873) (lf 1098994319367241776) (lf 7584161873) (lf 7584161873))) (node (node (lf 1237015) (lf 927848737836482614) (lf 828755793951522858) (lf 1237015)) (node (lf 31339772715033) (lf 1080950779504082974) (lf 31339772715033) (lf 31339772715033)) (node (lf 8120901717) (lf 8855337980866691924032) (lf 8120901717) (lf 8120901717)) (node (lf 139105000128748) (lf 93467615510536) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 1466531) (lf 8855121781696298680336) (lf 1099008059235991612) (lf 1466531)) (node (lf 1581121) (lf 864793387331960872) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 1008922872817385556) (lf 1990891) (lf 1990891)) (node (lf 3227943) (lf 8560226073697495678984) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13356032135) (lf 3260777) (lf 114360618450986) (lf 13356032135)) (node (lf 130304007577765) (lf 8855391997673941401616) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947140) (lf 9298086849239174463532) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104396091627) (lf 116009483075620) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 927828394321764486) (lf 107212585238552) (lf 828752495416639524) (lf 927828394321764486)) (node (lf 11289668611578869858322) (lf 8855337958876459368472) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8855446076609906966728) (lf 8855337975369133785142) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1085498367919390896) (lf 1044957721445335096) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 31337759285257) (lf 1008911880586788928) (lf 801737494722134064) (lf 31337759285257)) (node (lf 33539064422427) (lf 7822284265248361283614) (lf 33539064422427) (lf 33539064422427)) (node (lf 1007699) (lf 954868682172563520) (lf 1007699) (lf 1007699)) (node (lf 925761) (lf 738665109706276872) (lf 925761) (lf 925761))) (node (node (lf 88859811084653856798556166) (lf 918813493921382416) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1597507) (lf 954873077803057192) (lf 1597507) (lf 1597507)) (node (lf 7852564517) (lf 1004399483054063624) (lf 7852564517) (lf 7852564517)) (node (lf 3195187) (lf 134149948997646) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 155659) (lf 3375433) (lf 1062927584633257998) (lf 155659)) (node (lf 26940786647049) (lf 954842291477266448) (lf 26940786647049) (lf 26940786647049)) (node (lf 5302198343) (lf 1135030259721961512) (lf 5302198343) (lf 5302198343)) (node (lf 16577781927) (lf 1004400582968360974) (lf 16577781927) (lf 16577781927))) (node (node (lf 1138699) (lf 3408249) (lf 127555697705016) (lf 1138699)) (node (lf 34637770711055) (lf 864774695634141208) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405532717199) (lf 1008908577555300398) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449960527) (lf 1071979318001647654) (lf 7449960527) (lf 7449960527))) (node (node (lf 14026940553) (lf 116561319460904) (lf 6789194543922755797030) (lf 14026940553)) (node (lf 101167016476820) (lf 774706000279437342) (lf 101167016476820) (lf 101167016476820)) (node (lf 972894631594852500) (lf 8265006138411358617658) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 991351) (lf 1004417078864248894) (lf 991351) (lf 991351))) (node (node (lf 1269899) (lf 1008919579315667022) (lf 828760191998033970) (lf 1269899)) (node (lf 11658900736126696767532) (lf 1080950780041494558) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 8389369941) (lf 8855446071655795523656) (lf 8389369941) (lf 8389369941)) (node (lf 3293449) (lf 8707628889501600137224) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1089541) (lf 3375445) (lf 855765297222090772) (lf 1089541)) (node (lf 90068884532267570048622626) (lf 9297996761853464100880) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 99135754527527676485877828) (lf 7822239236948668891180) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1080992019110461640) (lf 1062972117538930708) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1679499) (lf 878285499884830736) (lf 130855843250256) (lf 1679499)) (node (lf 26941055115281) (lf 774702706844860440) (lf 26941055115281) (lf 26941055115281)) (node (lf 62127843434513) (lf 1135017065582231598) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584211049) (lf 950360688256548912) (lf 7584211049) (lf 7584211049))) (node (node (lf 1243039678253408260) (lf 109964249595950) (lf 8707908129171172032550) (lf 1243039678253408260)) (node (lf 135801968418983) (lf 7527046288075924013086) (lf 135801968418983) (lf 135801968418983)) (node (lf 2023635) (lf 954865383637680186) (lf 2023635) (lf 2023635)) (node (lf 16980599027) (lf 1099008066416705644) (lf 16980599027) (lf 16980599027))) (node (node (lf 999886538786652302) (lf 1135039060579942512) (lf 936856480001851452) (lf 999886538786652302)) (node (lf 4228309039) (lf 112155286683688) (lf 4228309039) (lf 4228309039)) (node (lf 942183) (lf 9298167931624653324364) (lf 942183) (lf 942183)) (node (lf 3440927) (lf 855758700152324104) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1105927) (lf 3375457) (lf 104464745218086) (lf 1105927)) (node (lf 59927477723179) (lf 7600977371862391160848) (lf 59927477723179) (lf 59927477723179)) (node (lf 8560226109437932765320) (lf 8855337969871575646252) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943787) (lf 15570985064) (lf 16040943787) (lf 16040943787))) (node (node (lf 43433863667727) (lf 1135014318145765392) (lf 7010528450110397169700) (lf 43433863667727)) (node (lf 132504104607917) (lf 8855274908481676066840) (lf 132504104607917) (lf 132504104607917)) (node (lf 132506252353743) (lf 1080987063388209198) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192107217) (lf 1004407182454145074) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10268893331) (lf 107214598504502) (lf 855777391849996330) (lf 10268893331)) (node (lf 66524816023593) (lf 7084369466302363254814) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510288921) (lf 7822338327135587500096) (lf 6510288921) (lf 6510288921)) (node (lf 16980541676) (lf 9127297032) (lf 16980541676) (lf 16980541676))) (node (node (lf 88255274378863047984037892) (lf 6346391609265000529936) (lf 8707908145663846449220) (lf 88255274378863047984037892)) (node (lf 35738356228145) (lf 102262634922024) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990819) (lf 1135023662652391508) (lf 1990819) (lf 1990819)) (node (lf 3162411) (lf 666610814203101198) (lf 3162411) (lf 3162411)))) (node (node (node (lf 22541666230281) (lf 3195245) (lf 134151828045866) (lf 22541666230281)) (node (lf 26941189349415) (lf 1008885489422041104) (lf 26941189349415) (lf 26941189349415)) (node (lf 12249124504285802504260) (lf 8855446056262632734764) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 132507057823917) (lf 1044957720103157796) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 44531361898505) (lf 878304192522305566) (lf 855774093315112996) (lf 44531361898505)) (node (lf 12550856883) (lf 8855355973274968883224) (lf 12550856883) (lf 12550856883)) (node (lf 8855446076609906933904) (lf 9298077847537477845046) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 7986913395) (lf 1098994319904112696) (lf 7986913395) (lf 7986913395))) (node (node (lf 84628054252196339615170568) (lf 105564055994432) (lf 8707691961886615994416) (lf 84628054252196339615170568)) (node (lf 94905178124558541550600218) (lf 9298023791147809767454) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1007643) (lf 9298167925027583557696) (lf 1007643) (lf 1007643)) (node (lf 8389599297) (lf 8781388844198808289288) (lf 8389599297) (lf 8389599297))) (node (node (lf 100066766635142) (lf 1080943082922639376) (lf 100066766635142) (lf 100066766635142)) (node (lf 1663171) (lf 1135017065582231592) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 116007604027400) (lf 15638241477) (lf 15638241477)) (node (lf 3424567) (lf 8707601871202370748430) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3375437) (lf 9003074035555431710734) (lf 1204357)) (node (lf 57727112224777) (lf 1134986279256440848) (lf 57727112224777) (lf 57727112224777)) (node (lf 13490512007) (lf 819749693805674540) (lf 13490512007) (lf 13490512007)) (node (lf 66527500738601) (lf 1004407180038225934) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1171595) (lf 3187075) (lf 13153894460) (lf 1171595)) (node (lf 91277957943850287122169870) (lf 954846689523728408) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8781650092566125265038) (lf 918839882200645678) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192058063) (lf 1004403883382341674) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1204243) (lf 13087211560) (lf 801731997163995174) (lf 1204243)) (node (lf 134152767963284) (lf 900806791724859422) (lf 134152767963284) (lf 134152767963284)) (node (lf 974937) (lf 7527172404258653405242) (lf 974937) (lf 974937)) (node (lf 16577781943) (lf 1099000917376532542) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550660251) (lf 1008922877850550356) (lf 936849882932019256) (lf 12550660251)) (node (lf 35738356244511) (lf 819749693805658152) (lf 35738356244511) (lf 35738356244511)) (node (lf 1826975) (lf 1135017065582624840) (lf 1826975) (lf 1826975)) (node (lf 3457297) (lf 7231916385199915925512) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630683653) (lf 3539285) (lf 96768029491236) (lf 4630683653)) (node (lf 129205167038635) (lf 7822284257551779889168) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107132035271) (lf 7379535393577343860780) (lf 128107132035271) (lf 128107132035271)) (node (lf 131957033582792) (lf 14161362986) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 1679505) (lf 878307490117713936) (lf 130857722298476) (lf 1679505)) (node (lf 62125695672337) (lf 927825091356901400) (lf 62125695672337) (lf 62125695672337)) (node (lf 62128917192781) (lf 1080976068271767598) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584210993) (lf 1004407182319927344) (lf 7584210993) (lf 7584210993))) (node (node (lf 10268876933) (lf 123156241842222) (lf 7010555475006696325162) (lf 10268876933)) (node (lf 9076653869361651925142) (lf 8855211861385427648542) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826967) (lf 9298167921729048674362) (lf 1826967) (lf 1826967)) (node (lf 16846250171) (lf 6493893499862860808200) (lf 16846250171) (lf 16846250171))) (node (node (lf 8191210140077751713934) (lf 684626311284719632) (lf 1044949469739221052) (lf 8191210140077751713934)) (node (lf 106115691405471) (lf 131948911902760) (lf 106115691405471) (lf 106115691405471)) (node (lf 1925349) (lf 8855392031758801862734) (lf 1925349) (lf 1925349)) (node (lf 3178789) (lf 1062924286098374664) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9597689991) (lf 3514795) (lf 129753513033766) (lf 9597689991)) (node (lf 59927477723173) (lf 918813496874467344) (lf 59927477723173) (lf 59927477723173)) (node (lf 1663051) (lf 8265060173910305767468) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 16376389748) (lf 1941613) (lf 1941613))) (node (node (lf 113809185431687) (lf 878307490654584856) (lf 8781415881189735350308) (lf 113809185431687)) (node (lf 131954281685164) (lf 7527136356769936703512) (lf 131954281685164) (lf 131954281685164)) (node (lf 132505178579145) (lf 1135039055815114798) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507191877809) (lf 1044951123972915250) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10671546515) (lf 1080971125435793466) (lf 1062942977796046890) (lf 10671546515)) (node (lf 12416639129) (lf 7084387480700872769566) (lf 12416639129) (lf 12416639129)) (node (lf 15101272277) (lf 9298077853035035983936) (lf 15101272277) (lf 15101272277)) (node (lf 1024121) (lf 127552476479496) (lf 1024121) (lf 1024121))) (node (node (lf 15369347237) (lf 8264852992934283558928) (lf 8781713156148537688168) (lf 15369347237)) (node (lf 4362575921) (lf 927847081589604392) (lf 4362575921) (lf 4362575921)) (node (lf 7315726437) (lf 1135039055815180400) (lf 7315726437) (lf 7315726437)) (node (lf 3326251) (lf 96766553096206) (lf 3326251) (lf 3326251)))) (node (node (node (lf 79791760605864921497911300) (lf 3342701) (lf 104465416306736) (lf 79791760605864921497911300)) (node (lf 34637904994343) (lf 1134986279257047056) (lf 34637904994343) (lf 34637904994343)) (node (lf 15906513101) (lf 9298239971626505338924) (lf 15906513101) (lf 15906513101)) (node (lf 139104127590573) (lf 1004396186532397094) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1225023080250851336) (lf 954870333990141982) (lf 1062939679261163556) (lf 1225023080250851336)) (node (lf 16308986035) (lf 927825094175735832) (lf 16308986035) (lf 16308986035)) (node (lf 1728707) (lf 954863184614424630) (lf 1728707) (lf 1728707)) (node (lf 16846315699) (lf 116011630624828) (lf 16846315699) (lf 16846315699))) (node (node (lf 101715094446217) (lf 927851487487967304) (lf 1044931877553012784) (lf 101715094446217)) (node (lf 105015911211163) (lf 7822338308443889827870) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826971) (lf 7600977402648716738632) (lf 1826971) (lf 1826971)) (node (lf 8121098337) (lf 747672308961034248) (lf 8121098337) (lf 8121098337))) (node (node (lf 1035927981061849222) (lf 7084324422609508073488) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 46734412128261) (lf 112158239719464) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906676901) (lf 1044957718224109576) (lf 15906676901) (lf 15906676901)) (node (lf 3440955) (lf 765690006005432334) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204359) (lf 3539277) (lf 127553281785876) (lf 1204359)) (node (lf 57728185999369) (lf 8855256889685120040976) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120453701) (lf 927836086473179180) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500509225) (lf 1062972117136277518) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10403045515) (lf 3383707) (lf 15972810812) (lf 10403045515)) (node (lf 35737416622125) (lf 774702701878804504) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750412365) (lf 1080969471201902638) (lf 53331750412365) (lf 53331750412365)) (node (lf 131957436268750) (lf 1004417077522071594) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 12013723795) (lf 1008900885470511148) (lf 8707691956389057855526) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 1080950779504033822) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 581655) (lf 9298059835337991585850) (lf 581655) (lf 581655)) (node (lf 8121131113) (lf 1071979320820219984) (lf 8121131113) (lf 8121131113))) (node (node (lf 1261716) (lf 1080987068958376032) (lf 8707908139066776682552) (lf 1261716)) (node (lf 4362592287) (lf 954857684640038952) (lf 4362592287) (lf 4362592287)) (node (lf 123709958062288) (lf 927853681478058060) (lf 123709958062288) (lf 123709958062288)) (node (lf 3375385) (lf 9002803816279254106120) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11074084997) (lf 3473751) (lf 114360215797796) (lf 11074084997)) (node (lf 8633913990596238000266) (lf 9298023783451228373008) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912455598217) (lf 7527136367765052981292) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742763) (lf 14966734898) (lf 7315742763) (lf 7315742763))) (node (node (lf 1679533) (lf 1008895936393117712) (lf 6789149506826970382372) (lf 1679533)) (node (lf 62126769446929) (lf 83570937151512) (lf 62126769446929) (lf 62126769446929)) (node (lf 53331750363153) (lf 1008919572671741998) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129722695729) (lf 1044957720908464176) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1220741) (lf 10939727918) (lf 8707655929791062081578) (lf 1220741)) (node (lf 1515577) (lf 837756396002197534) (lf 1515577) (lf 1515577)) (node (lf 9076798002143725928598) (lf 7527172407557188288576) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8389566525) (lf 8781289765007005958152) (lf 8389566525) (lf 8389566525))) (node (node (lf 417827) (lf 7526956208386795044880) (lf 1062977062656868412) (lf 417827)) (node (lf 864796144299327646) (lf 900819985864507432) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1925351) (lf 1080977168320561230) (lf 1925351) (lf 1925351)) (node (lf 3309861) (lf 8560145008904202862600) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10134610055) (lf 3309923) (lf 101166478721066) (lf 10134610055)) (node (lf 11611234469) (lf 8855364976076177129488) (lf 11611234469) (lf 11611234469)) (node (lf 13893197963) (lf 7822347323339725979692) (lf 13893197963) (lf 13893197963)) (node (lf 68726792233005) (lf 950356289404665892) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 711647915559436422) (lf 954870333587488792) (lf 7674638258362913259556) (lf 711647915559436422)) (node (lf 1080969475564863632) (lf 864774699392434200) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 132506252353737) (lf 8855274924974350483510) (lf 132506252353737) (lf 132506252353737)) (node (lf 132506789224625) (lf 1098994319501459506) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12282159239) (lf 900827140743299136) (lf 8560145027595900534826) (lf 12282159239)) (node (lf 1531963) (lf 9297996769550045495326) (lf 1531963) (lf 1531963)) (node (lf 15101272217) (lf 927847084408291392) (lf 15101272217) (lf 15101272217)) (node (lf 991345) (lf 6125057697579801018376) (lf 991345) (lf 991345))) (node (node (lf 30239321546759) (lf 774698303698042896) (lf 30239321546759) (lf 30239321546759)) (node (lf 106115624272048) (lf 105561169854504) (lf 106115624272048) (lf 106115624272048)) (node (lf 7852630117) (lf 14966390792) (lf 7852630117) (lf 7852630117)) (node (lf 3211569) (lf 114358739402766) (lf 3211569) (lf 3211569)))) (node (node (node (lf 110511187370117) (lf 3482023) (lf 129754184122416) (lf 110511187370117)) (node (lf 61027123601455) (lf 7379409281792660979736) (lf 61027123601455) (lf 61027123601455)) (node (lf 61028331806735) (lf 927841584031383598) (lf 61028331806735) (lf 61028331806735)) (node (lf 8855504637150434525356) (lf 116009617293350) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1225023082331250696) (lf 107212987891742) (lf 8707908128071660404772) (lf 1225023082331250696)) (node (lf 16443187379) (lf 954846691940007960) (lf 16443187379) (lf 16443187379)) (node (lf 51132995510293) (lf 9298167919530025418806) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724936103172250681444) (lf 127557509644348) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 972878684850667656) (lf 109959216431171) (lf 7674728336952530599984) (lf 972878684850667656)) (node (lf 1126004372998078634) (lf 927828392710619166) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2056395) (lf 918844283200045128) (lf 2056395) (lf 2056395)) (node (lf 3162371) (lf 8781397851398063046664) (lf 3162371) (lf 3162371))) (node (node (lf 57727112241189) (lf 8264916043329066860560) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111747322053) (lf 1080977167783411752) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892455) (lf 1098994316682887176) (lf 1892455) (lf 1892455)) (node (lf 3326269) (lf 792711603769704462) (lf 3326269) (lf 3326269)))))) (node (node (node (node (node (lf 155653) (lf 3260741) (lf 882783596854083598) (lf 155653)) (node (lf 57728185999399) (lf 864770297587679248) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412670170696942895236) (lf 1135023662652096552) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577798375) (lf 1004393985898496014) (lf 16577798375) (lf 16577798375))) (node (node (lf 900803497552822404) (lf 3309941) (lf 127555295051826) (lf 900803497552822404)) (node (lf 34637770743823) (lf 83565971046424) (lf 34637770743823) (lf 34637770743823)) (node (lf 12322920481182758518798) (lf 1135007169977434158) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7584211023) (lf 1044957720237375526) (lf 7584211023) (lf 7584211023))) (node (node (lf 114908697059465) (lf 107215269134376) (lf 7010528451209908797478) (lf 114908697059465)) (node (lf 16443187365) (lf 1080947481506611224) (lf 16443187365) (lf 16443187365)) (node (lf 102762974708232082422267924) (lf 7527136375461634375738) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16980549861) (lf 130856849883196) (lf 16980549861) (lf 16980549861))) (node (node (lf 3959644171) (lf 1080976073842098252) (lf 8781695110963702595632) (lf 3959644171)) (node (lf 68723839311931) (lf 8855446048566051340318) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510321741) (lf 9298086864632337252424) (lf 6510321741) (lf 6510321741)) (node (lf 3350935) (lf 7010528434717234380808) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597579) (lf 3490127) (lf 8707628896098669903892) (lf 1597579)) (node (lf 32438613270539) (lf 8264979093723850162192) (lf 32438613270539) (lf 32438613270539)) (node (lf 44535120437257) (lf 1135001672419229740) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751488355205353373736) (lf 1004410478975811604) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1187979) (lf 3539327) (lf 129755526299716) (lf 1187979)) (node (lf 62126769446959) (lf 7822194189957278826520) (lf 62126769446959) (lf 62126769446959)) (node (lf 44535523123217) (lf 1008916274136809518) (lf 44535523123217) (lf 44535523123217)) (node (lf 7584211053) (lf 1099000916034355242) (lf 7584211053) (lf 7584211053))) (node (node (lf 46730922074117) (lf 1135014320024813612) (lf 1062940778772791334) (lf 46730922074117)) (node (lf 105015642841255) (lf 6862963501421172195358) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023641) (lf 8855364999165921312826) (lf 2023641) (lf 2023641)) (node (lf 2056315) (lf 1099005867393450088) (lf 2056315) (lf 2056315))) (node (node (lf 1288063580368977934) (lf 131949449314339) (lf 1062953972912341052) (lf 1288063580368977934)) (node (lf 4228341807) (lf 102258474074152) (lf 4228341807) (lf 4228341807)) (node (lf 876645) (lf 9298113888429124780108) (lf 876645) (lf 876645)) (node (lf 3522841) (lf 8560117987306438590472) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11074183301) (lf 3473755) (lf 97867675353126) (lf 11074183301)) (node (lf 59926672416811) (lf 8855337954478412857360) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107668906121) (lf 7600959372857044434988) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726059) (lf 14966833214) (lf 15906726059) (lf 15906726059))) (node (node (lf 25840603766799) (lf 79172890812432) (lf 6494019616045590200356) (lf 25840603766799)) (node (lf 91882494649641645491159056) (lf 7084387477402337886232) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 132505178595533) (lf 1080980466318344238) (lf 132505178595533) (lf 132505178595533)) (node (lf 7584161841) (lf 1099000916437008432) (lf 7584161841) (lf 7584161841))) (node (node (lf 2080579607) (lf 1008913531129298998) (lf 8560118005998136262698) (lf 2080579607)) (node (lf 66524279136297) (lf 86869472034846) (lf 66524279136297) (lf 66524279136297)) (node (lf 5973385241) (lf 900825486644019264) (lf 5973385241) (lf 5973385241)) (node (lf 16980590836) (lf 96766150443016) (lf 16980590836) (lf 16980590836))) (node (node (lf 1351717) (lf 684626316250775568) (lf 7674728344649111994430) (lf 1351717)) (node (lf 35738356260921) (lf 900822184887795752) (lf 35738356260921) (lf 35738356260921)) (node (lf 1925315) (lf 9298167936022699835476) (lf 1925315) (lf 1925315)) (node (lf 3309863) (lf 8707908112678497615880) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7305658333200028598407) (lf 3309929) (lf 127554758180906) (lf 7305658333200028598407)) (node (lf 15906250925) (lf 954842293893496848) (lf 15906250925) (lf 15906250925)) (node (lf 12249052440094493458500) (lf 8855392013067104190508) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 139104127639757) (lf 122606552842276) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 927828394254614662) (lf 1134996726496591896) (lf 8560118002699601379364) (lf 927828394254614662)) (node (lf 11289920815357227327522) (lf 900803496411463704) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8265082710607389065360) (lf 900819989085880374) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1085498367650955440) (lf 1062965522885083192) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10330428896601853558792) (lf 1008913531800387648) (lf 8781451916583824146480) (lf 10330428896601853558792)) (node (lf 67624059232299) (lf 8265006123018195828766) (lf 67624059232299) (lf 67624059232299)) (node (lf 679963) (lf 9298113881832055013440) (lf 679963) (lf 679963)) (node (lf 794689) (lf 7010501413119470108680) (lf 794689) (lf 794689))) (node (node (lf 88859811120682653817520134) (lf 927820693310341136) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 565315) (lf 1008916274136809512) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 950357387037261832) (lf 6778560549) (lf 6778560549)) (node (lf 3227955) (lf 6272631653468280750094) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408201) (lf 1071934784022216718) (lf 77978150488493595035746308)) (node (lf 57727649128485) (lf 1008885487811018768) (lf 57727649128485) (lf 57727649128485)) (node (lf 5302181895) (lf 131949449314344) (lf 5302181895) (lf 5302181895)) (node (lf 15503777959) (lf 1004403881503293454) (lf 15503777959) (lf 15503777959))) (node (node (lf 2885804043) (lf 3449251) (lf 129754720993336) (lf 2885804043)) (node (lf 61027123585063) (lf 900803493189976088) (lf 61027123585063) (lf 61027123585063)) (node (lf 8781650092566125297862) (lf 1080966172666970158) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449731119) (lf 1098994318696153126) (lf 7449731119) (lf 7449731119))) (node (node (lf 14027202705) (lf 123158389325864) (lf 792724797909237798) (lf 14027202705)) (node (lf 134152768077988) (lf 86864505929758) (lf 134152768077988) (lf 134152768077988)) (node (lf 1098997070630109332) (lf 8855301948771138011194) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8121147447) (lf 1044957721847988286) (lf 8121147447) (lf 8121147447))) (node (node (lf 1532059) (lf 1080977173353726030) (lf 7231979458684443410482) (lf 1532059)) (node (lf 1423205656064114732) (lf 9298239963929923944478) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 8389369933) (lf 1008916275747618888) (lf 8389369933) (lf 8389369933)) (node (lf 3375377) (lf 8781415865796572561416) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483101701) (lf 3391829) (lf 936830091722719252) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 7379562399781945344016) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99135164195684672269221896) (lf 8264961094718503436332) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 131957033582820) (lf 14161313828) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1187973) (lf 878288798419763216) (lf 129757942218856) (lf 1187973)) (node (lf 62125695672361) (lf 9297933715856727310360) (lf 62125695672361) (lf 62125695672361)) (node (lf 53331750395977) (lf 927853678659469358) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856913489) (lf 1004403883784994864) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10268876947) (lf 112163272884270) (lf 8781695105466144456742) (lf 10268876947)) (node (lf 135802505322663) (lf 7600833264370896437278) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728663) (lf 9298113878533520130106) (lf 1728663) (lf 1728663)) (node (lf 16980599019) (lf 78074452492296) (lf 16980599019) (lf 16980599019))) (node (node (lf 999903581552459926) (lf 138551552344184) (lf 1044942872669356092) (lf 999903581552459926)) (node (lf 4228309023) (lf 113254932529192) (lf 4228309023) (lf 4228309023)) (node (lf 942187) (lf 1080976068808933452) (lf 942187) (lf 942187)) (node (lf 3473695) (lf 882780298319200264) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1006706695) (lf 3408225) (lf 107763280150566) (lf 1006706695)) (node (lf 33538393350181) (lf 7822338300747308433424) (lf 33538393350181) (lf 33538393350181)) (node (lf 8560262138234951729288) (lf 900814491527741484) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846250155) (lf 15571083368) (lf 16846250155) (lf 16846250155))) (node (node (lf 87420906365067) (lf 878288798956634136) (lf 7674611236765148987428) (lf 87420906365067)) (node (lf 132503030833297) (lf 837753101628162072) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709085573265) (lf 123153356161070) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507192107185) (lf 950367285460631602) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10671562903) (lf 900827140340645946) (lf 882798990016872490) (lf 10671562903)) (node (lf 66524816023577) (lf 8264961087021922041886) (lf 66524816023577) (lf 66524816023577)) (node (lf 8120901705) (lf 8265060184905422045248) (lf 8120901705) (lf 8120901705)) (node (lf 974959) (lf 104462731952136) (lf 974959) (lf 974959))) (node (node (lf 10773348921001831055364) (lf 7084261372214724771856) (lf 8707908152260916215888) (lf 10773348921001831055364)) (node (lf 4362592305) (lf 1135009369000722472) (lf 4362592305) (lf 4362592305)) (node (lf 1597603) (lf 1080987063925211232) (lf 1597603) (lf 1597603)) (node (lf 3195179) (lf 90169483231246) (lf 3195179) (lf 3195179)))) (node (node (node (lf 40133852274697) (lf 3244397) (lf 97868346441776) (lf 40133852274697)) (node (lf 34637904994347) (lf 9298167898639304491024) (lf 34637904994347) (lf 34637904994347)) (node (lf 14027432139) (lf 1008900882584829996) (lf 14027432139) (lf 14027432139)) (node (lf 139104396091597) (lf 1062965521542905892) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 44533509398543) (lf 900827138461597726) (lf 882795691481989156) (lf 44533509398543)) (node (lf 12282388627) (lf 918817894920978456) (lf 12282388627) (lf 12282388627)) (node (lf 8855446076609772716176) (lf 8855364996966898057270) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7852679219) (lf 1099000916973879352) (lf 7852679219) (lf 7852679219))) (node (node (lf 10330573028832560988168) (lf 107215269593152) (lf 855780690384879664) (lf 10330573028832560988168)) (node (lf 94905178124557991190806554) (lf 8855337962174994251806) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12765696388744587329562) (lf 1080969471739166784) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 8389533793) (lf 6272640657369000624136) (lf 8389533793) (lf 8389533793))) (node (node (lf 126456052375714) (lf 79172890591248) (lf 126456052375714) (lf 126456052375714)) (node (lf 1613893) (lf 927853678659469352) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 122604673794056) (lf 15638241445) (lf 15638241445)) (node (lf 3473719) (lf 747675607495917582) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1335429) (lf 3391821) (lf 91269397528596) (lf 1335429)) (node (lf 31339370061833) (lf 6863008529720864587792) (lf 31339370061833) (lf 31339370061833)) (node (lf 15503843527) (lf 837764092583591980) (lf 15503843527) (lf 15503843527)) (node (lf 66528037642313) (lf 1004410478573158414) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1269899) (lf 3219847) (lf 13959299132) (lf 1269899)) (node (lf 91277957943850287122137102) (lf 1080947480969150488) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8781650092016033906830) (lf 927847081589604398) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1080995317913796814) (lf 122606955495466) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 3422724115) (lf 138549404860456) (lf 8560090982201348735014) (lf 3422724115)) (node (lf 1499191) (lf 918821190502776862) (lf 1499191) (lf 1499191)) (node (lf 729111) (lf 7600959380553625829434) (lf 729111) (lf 729111)) (node (lf 135805928259766) (lf 1062972120760156228) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 12550627475) (lf 1080980471888609364) (lf 1044936275599523896) (lf 12550627475)) (node (lf 4362592315) (lf 864785690750451752) (lf 4362592315) (lf 4362592315)) (node (lf 1843297) (lf 7822347340931912024140) (lf 1843297) (lf 1843297)) (node (lf 3522833) (lf 7674638242969750470664) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630814725) (lf 3359063) (lf 101166076067876) (lf 4630814725)) (node (lf 837764100167843978) (lf 8265006115321614434320) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912455614601) (lf 8264979109117012951084) (lf 114912455614601) (lf 114912455614601)) (node (lf 131957033566408) (lf 14966669354) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 13758734481) (lf 900827137522073616) (lf 134156257230956) (lf 13758734481)) (node (lf 35737416572945) (lf 954846689523777560) (lf 35737416572945) (lf 35737416572945)) (node (lf 53331750395921) (lf 112158239719470) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856716849) (lf 950367285326413872) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1253525) (lf 123158389325870) (lf 7231916403891613597738) (lf 1253525)) (node (lf 9076626847213796245654) (lf 774706005379743774) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023623) (lf 1080966173204283450) (lf 2023623) (lf 2023623)) (node (lf 1135045111048913082) (lf 639585917903945736) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 303139) (lf 6862873421732043227152) (lf 1062963868517138492) (lf 303139)) (node (lf 106115691372703) (lf 8053440552) (lf 106115691372703) (lf 106115691372703)) (node (lf 1990885) (lf 954876378753957966) (lf 1990885) (lf 1990885)) (node (lf 3195173) (lf 1071931485487333384) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134560903) (lf 3539297) (lf 134151559610406) (lf 10134560903)) (node (lf 97318390292645) (lf 9298077826646756917264) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302231115) (lf 8855355984270085161004) (lf 5302231115) (lf 5302231115)) (node (lf 68727060930637) (lf 1004393987374891044) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 113810124972175) (lf 900827138058944536) (lf 6789194542823244169252) (lf 113810124972175)) (node (lf 131953275011216) (lf 7600923333064909127704) (lf 131953275011216) (lf 131953275011216)) (node (lf 132506252353741) (lf 138546787581998) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057856721) (lf 1044957721042681906) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12282159251) (lf 107214866939962) (lf 1071950177185005610) (lf 12282159251)) (node (lf 106115288719513) (lf 7379535385880762466334) (lf 106115288719513) (lf 106115288719513)) (node (lf 14564368585) (lf 7822347334334842257472) (lf 14564368585) (lf 14564368585)) (node (lf 1024113) (lf 129751499767816) (lf 1024113) (lf 1024113))) (node (node (lf 1026915284114751620) (lf 8855148803294062952464) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4362543153) (lf 954868679756480552) (lf 4362543153) (lf 4362543153)) (node (lf 7852597349) (lf 1004380791356112904) (lf 7852597349) (lf 7852597349)) (node (lf 3457327) (lf 97866064740366) (lf 3457327) (lf 3457327)))) (node (node (node (lf 84122371432583) (lf 3162479) (lf 107763951239216) (lf 84122371432583)) (node (lf 26941189316623) (lf 711652306692849688) (lf 26941189316623) (lf 26941189316623)) (node (lf 15906480325) (lf 1135001672419835948) (lf 15906480325) (lf 15906480325)) (node (lf 139104127393965) (lf 1004399485067329574) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10035389090457605750792) (lf 1008913529518686238) (lf 1071946878650122276) (lf 10035389090457605750792)) (node (lf 8929061901273685835922) (lf 9298086838244058185752) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1990867) (lf 9298113876334496874550) (lf 1990867) (lf 1990867)) (node (lf 9224480056519836713138) (lf 122608700391484) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 119309428007049) (lf 1008916280780783688) (lf 1062946276330930224) (lf 119309428007049)) (node (lf 138001528610987) (lf 8855355976573503766558) (lf 138001528610987) (lf 138001528610987)) (node (lf 1728715) (lf 7822338331533634011208) (lf 1728715) (lf 1728715)) (node (lf 8121098305) (lf 7010510420318724866056) (lf 8121098305) (lf 8121098305))) (node (node (lf 26940786663461) (lf 7379472327789397770256) (lf 26940786663461) (lf 26940786663461)) (node (lf 97926681079912863791333380) (lf 1135019264605519912) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 1062965519663857672) (lf 16443547845) (lf 16443547845)) (node (lf 3178813) (lf 8560054940210190172174) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 1335431) (lf 3359055) (lf 129752305074196) (lf 1335431)) (node (lf 89462576903014139050622984) (lf 819734305072136208) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 57729259987013) (lf 954857684640055340) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751488355205487820872) (lf 1071979316391034894) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 11476787339) (lf 3408255) (lf 16375513148) (lf 11476787339)) (node (lf 26941189365777) (lf 6715389545532692463640) (lf 26941189365777) (lf 26941189365777)) (node (lf 62127843434573) (lf 105561169854510) (lf 62127843434573) (lf 62127843434573)) (node (lf 131957436235982) (lf 1044957720505810986) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 12013756563) (lf 1008913530458210348) (lf 855775192826740774) (lf 12013756563)) (node (lf 101717107957927) (lf 86869471985694) (lf 101717107957927) (lf 101717107957927)) (node (lf 12618104419557378146326) (lf 7822338323837052616762) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 8121131065) (lf 1062977069569114216) (lf 8121131065) (lf 8121131065))) (node (node (lf 1302559) (lf 123156242038880) (lf 9003074058645175894072) (lf 1302559)) (node (lf 34638576148527) (lf 1008900880973791272) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101313240) (lf 9298086866831360507980) (lf 15101313240) (lf 15101313240)) (node (lf 3408153) (lf 801715504489578504) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221568645) (lf 3539287) (lf 127554355527716) (lf 13221568645)) (node (lf 1053944578863022218) (lf 7527172381168909221904) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 128106595131529) (lf 7600923344060025405484) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960491) (lf 14161477688) (lf 7449960491) (lf 7449960491))) (node (node (lf 918828891648376964) (lf 1008913528579162128) (lf 747687702123823140) (lf 918828891648376964)) (node (lf 91880723694654925561987088) (lf 1134990677302951960) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 62127843385361) (lf 1080977167783411758) (lf 62127843385361) (lf 62127843385361)) (node (lf 7584194641) (lf 1062965522348212272) (lf 7584194641) (lf 7584194641))) (node (node (lf 14295408773) (lf 13087211566) (lf 8781442906086034505770) (lf 14295408773)) (node (lf 35737953558569) (lf 864777994169073694) (lf 35737953558569) (lf 35737953558569)) (node (lf 1777753) (lf 7600959383852160712768) (lf 1777753) (lf 1777753)) (node (lf 8389500989) (lf 666607515668217864) (lf 8389500989) (lf 8389500989))) (node (node (lf 1351843) (lf 7600743184681767469072) (lf 1071984262045827132) (lf 1351843)) (node (lf 105565935583390) (lf 1080963973643681832) (lf 105565935583390) (lf 105565935583390)) (node (lf 1990887) (lf 9298239990318203011150) (lf 1990887) (lf 1990887)) (node (lf 3326245) (lf 8781505937789120135176) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208351879) (lf 3178857) (lf 11408998442) (lf 11208351879)) (node (lf 130303739125925) (lf 927820696129224720) (lf 130303739125925) (lf 130303739125925)) (node (lf 8634004080183119200394) (lf 8265069181109560524844) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 110016824881924623630630956) (lf 1004399484933111844) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 7600770206283894702214) (lf 1008913529116033048) (lf 8560081973902582349860) (lf 7600770206283894702214)) (node (lf 1466419) (lf 9298023787849274884120) (lf 1466419) (lf 1466419)) (node (lf 123709085524113) (lf 837769594302578742) (lf 123709085524113) (lf 123709085524113)) (node (lf 1085498367919587536) (lf 116010825252920) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 6715326495144419672198) (lf 918841539252813888) (lf 8707718980185845383210) (lf 6715326495144419672198)) (node (lf 34638710399027) (lf 7379562407478526738462) (lf 34638710399027) (lf 34638710399027)) (node (lf 14564270233) (lf 9298086860234290741312) (lf 14564270233) (lf 14564270233)) (node (lf 991329) (lf 6272631650169745866760) (lf 991329) (lf 991329))) (node (node (lf 56628540153895) (lf 79167924535312) (lf 56628540153895) (lf 56628540153895)) (node (lf 12953567416) (lf 1135012667535654952) (lf 12953567416) (lf 12953567416)) (node (lf 7315693637) (lf 1004392885984198664) (lf 7315693637) (lf 7315693637)) (node (lf 3244337) (lf 127552879132686) (lf 3244337) (lf 3244337)))) (node (node (node (lf 110511187435657) (lf 3178869) (lf 130853695766576) (lf 110511187435657)) (node (lf 61026184060943) (lf 8855148807692109463576) (lf 61026184060943) (lf 61026184060943)) (node (lf 61028197523471) (lf 954863182198259758) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298240007368015970476) (lf 122606687060006) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 9731956873) (lf 1135014319085289502) (lf 8781695104366632828964) (lf 9731956873)) (node (lf 12013838485) (lf 9298113859841822457880) (lf 12013838485) (lf 12013838485)) (node (lf 64327135043605) (lf 1080963974181027894) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724918087124272316500) (lf 127558314950716) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 972878684850651272) (lf 109964249989192) (lf 8560226095687728234544) (lf 972878684850651272)) (node (lf 1126004372998078618) (lf 9298086841542593069086) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1663131) (lf 9298077857433082495048) (lf 1663131) (lf 1663131)) (node (lf 3187075) (lf 9002758780282980319240) (lf 3187075) (lf 3187075))) (node (node (lf 31339370061863) (lf 8855211853688846254096) (lf 31339370061863) (lf 31339370061863)) (node (lf 117111478853765) (lf 113257751363624) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449944167) (lf 1099000913752653832) (lf 7449944167) (lf 7449944167)) (node (lf 3350935) (lf 9002803819577788989454) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90119) (lf 3293509) (lf 936826793187835918) (lf 90119)) (node (lf 57727112241161) (lf 900799095143514128) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670172895966150788) (lf 1080987063388209192) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257831) (lf 1004396184921784334) (lf 15638257831) (lf 15638257831))) (node (node (lf 900803498022609030) (lf 3252619) (lf 129754318340146) (lf 900803498022609030)) (node (lf 61027123585067) (lf 819738698689347608) (lf 61027123585067) (lf 61027123585067)) (node (lf 114912858300559) (lf 864793387331960878) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584210991) (lf 1062965521677123622) (lf 7584210991) (lf 7584210991))) (node (node (lf 114910844559503) (lf 109964249595944) (lf 8560054953404329705510) (lf 114910844559503)) (node (lf 16443187349) (lf 9298239960631389061144) (lf 16443187349) (lf 16443187349)) (node (lf 134704470204565) (lf 7600923351756606799930) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980549845) (lf 134154579509308) (lf 16980549845) (lf 16980549845))) (node (node (lf 1302683) (lf 112163273244748) (lf 8781713125362212110384) (lf 1302683)) (node (lf 68723570860077) (lf 1008893186003435550) (lf 68723570860077) (lf 68723570860077)) (node (lf 8389402717) (lf 8855392028460266979400) (lf 8389402717) (lf 8389402717)) (node (lf 3514795) (lf 7231889363602151653384) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 3539279) (lf 792714902304587796) (lf 1597587)) (node (lf 58827831877675) (lf 8855274904083629555728) (lf 58827831877675) (lf 58827831877675)) (node (lf 57729259970569) (lf 7379517379178834346028) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404873) (lf 1004417076045676564) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11611021451) (lf 3178881) (lf 130855037943876) (lf 11611021451)) (node (lf 62125695688721) (lf 8264916047727113371672) (lf 62125695688721) (lf 62125695688721)) (node (lf 62128917192783) (lf 1080973869248479278) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946257) (lf 950357389721616432) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10182981044251920580612) (lf 107214866432046) (lf 1071947978161750054) (lf 10182981044251920580612)) (node (lf 105015642841239) (lf 7084324430306089467934) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777815) (lf 9298086856935755857978) (lf 1777815) (lf 1777815)) (node (lf 8389615675) (lf 1071986468652433516) (lf 8389615675) (lf 8389615675))) (node (node (lf 10551816850382935736334) (lf 131949449314371) (lf 1071961172301299772) (lf 10551816850382935736334)) (node (lf 4228341791) (lf 105557411610664) (lf 4228341791) (lf 4228341791)) (node (lf 942181) (lf 8855446073854818779212) (lf 942181) (lf 942181)) (node (lf 3359007) (lf 8707691939896383438856) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221666949) (lf 3539291) (lf 101166210285606) (lf 13221666949)) (node (lf 33538124898341) (lf 900799098364952592) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560262142083443769540) (lf 7822320301741961707564) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846282987) (lf 14966882372) (lf 16846282987) (lf 16846282987))) (node (node (lf 43432789811215) (lf 107212048367632) (lf 6789167521225479897124) (lf 43432789811215)) (node (lf 91882494649641645356941328) (lf 7379535382582227583000) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 123709085573321) (lf 116556286296110) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129454063665) (lf 950360688390766642) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3691192343) (lf 1080963977066709046) (lf 8707691958588081111082) (lf 3691192343)) (node (lf 66524279136281) (lf 1134993975837835294) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510288969) (lf 9298059838636526469184) (lf 6510288969) (lf 6510288969)) (node (lf 16980590828) (lf 97865662087176) (lf 16980590828) (lf 16980590828))) (node (node (lf 10773096719422698307588) (lf 9297843639466133225488) (lf 8560172060188781084734) (lf 10773096719422698307588)) (node (lf 35738356260913) (lf 1008908577555300392) (lf 35738356260913) (lf 35738356260913)) (node (lf 1925283) (lf 1080980466855444564) (lf 1925283) (lf 1925283)) (node (lf 3326247) (lf 8781695088973470040072) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1122313) (lf 3342697) (lf 129753781469226) (lf 1122313)) (node (lf 15906218149) (lf 9298113855443775946768) (lf 15906218149) (lf 15906218149)) (node (lf 12249124497688531386436) (lf 954857687056285740) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 139104127639725) (lf 1004407181514620964) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1187857) (lf 1135014318682636312) (lf 8707691955289546227748) (lf 1187857)) (node (lf 11289920813158002606098) (lf 9298059816646293913624) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8855378520966094717072) (lf 9298059833138968330294) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1085497268139327664) (lf 1062972119954849848) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10330573011789929414664) (lf 1080969474624847936) (lf 828759092486406192) (lf 10330573011789929414664)) (node (lf 34638576115755) (lf 8855301933377975222302) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007691) (lf 8855446067257749012544) (lf 1007691) (lf 1007691)) (node (lf 8389599345) (lf 8560027915313891016712) (lf 8389599345) (lf 8389599345))) (node (node (lf 88859811120685952352403462) (lf 954842291477217296) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1614019) (lf 1080973869248479272) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 1004400582565707784) (lf 15906709733) (lf 15906709733)) (node (lf 3359031) (lf 738668408241160206) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1106053) (lf 3424585) (lf 1098956382189092878) (lf 1106053)) (node (lf 31338833158153) (lf 1080943082922688528) (lf 31338833158153) (lf 31338833158153)) (node (lf 13893181639) (lf 1135039055815114792) (lf 13893181639) (lf 13893181639)) (node (lf 9076870068535266164902) (lf 116008006680590) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2885902347) (lf 3473785) (lf 134152767569976) (lf 2885902347)) (node (lf 61026049777679) (lf 918817891967893528) (lf 61026049777679) (lf 61026049777679)) (node (lf 8191291231262545068174) (lf 102262634922030) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 110620845065368920025317422) (lf 1099000915765919782) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 114910844559497) (lf 131952334995496) (lf 8560081975002093977638) (lf 114910844559497)) (node (lf 134152768077972) (lf 819741997224230942) (lf 134152768077972) (lf 134152768077972)) (node (lf 1098995421161226388) (lf 864793391090106426) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 974903) (lf 1062972120357503038) (lf 974903) (lf 974903))) (node (node (lf 10671579283) (lf 113262784872526) (lf 8560145031993947045938) (lf 10671579283)) (node (lf 1423205656265465900) (lf 1134993975838441502) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 1843423) (lf 1080973869785677896) (lf 1843423) (lf 1843423)) (node (lf 3408145) (lf 6567833598545164107784) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630585349) (lf 3424597) (lf 91270471270436) (lf 4630585349)) (node (lf 90068884532266470469812234) (lf 7527136352371890192400) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 99135754527527676485877768) (lf 8855256905078282829868) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1080992019110461640) (lf 14966620196) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11611021445) (lf 107212047761424) (lf 130857453863016) (lf 11611021445)) (node (lf 35737416605713) (lf 900803493190025240) (lf 35737416605713) (lf 35737416605713)) (node (lf 62127843418185) (lf 954875276826345518) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856913457) (lf 116010288382000) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1220755) (lf 113262784528430) (lf 6789194546121779052586) (lf 1220755)) (node (lf 7010591510958326464662) (lf 7822194193255813709854) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827015) (lf 8855446063959214129210) (lf 1827015) (lf 1827015)) (node (lf 16980598971) (lf 6051171642093026263048) (lf 16980598971) (lf 16980598971))) (node (node (lf 999903581552459918) (lf 684626310882066448) (lf 1062957271447273532) (lf 999903581552459918)) (node (lf 4228243487) (lf 116553870065704) (lf 4228243487) (lf 4228243487)) (node (lf 106994141370981130044981282) (lf 9298239989218691383372) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490079) (lf 936823494652952584) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617319431) (lf 3440993) (lf 114360350015526) (lf 2617319431)) (node (lf 59926672416805) (lf 8265060158517142978576) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560262142083443769480) (lf 9298059827641410191404) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15772246187) (lf 15839518828) (lf 15772246187) (lf 15772246187))) (node (node (lf 113809185431691) (lf 107212584632344) (lf 8560054952304818077732) (lf 113809185431691)) (node (lf 132504104607889) (lf 9297996766251510611992) (lf 132504104607889) (lf 132504104607889)) (node (lf 132505178595473) (lf 1135030259721961518) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192074449) (lf 1004410480989077554) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10268893319) (lf 927848738104918074) (lf 936842186350624810) (lf 10268893319)) (node (lf 66524279021593) (lf 819742001653530654) (lf 66524279021593) (lf 66524279021593)) (node (lf 5973286937) (lf 8855355995265201438784) (lf 5973286937) (lf 5973286937)) (node (lf 909375) (lf 107761266884616) (lf 909375) (lf 909375))) (node (node (lf 10773348923200854310916) (lf 7379409277394614468624) (lf 8781695128555888640080) (lf 10773348923200854310916)) (node (lf 35738222010417) (lf 900825483422728232) (lf 35738222010417) (lf 35738222010417)) (node (lf 8929278100447367282850) (lf 9298240000213807661152) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244331) (lf 91268994875406) (lf 3244331) (lf 3244331)))) (node (node (node (lf 40134926016521) (lf 3260781) (lf 101166881374256) (lf 40134926016521)) (node (lf 26941189349391) (lf 1080943083460100112) (lf 26941189349391) (lf 26941189349391)) (node (lf 15906480331) (lf 9298167914032467279916) (lf 15906480331) (lf 15906480331)) (node (lf 139104396091565) (lf 1062972118612672548) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 44533509398537) (lf 918841536971112478) (lf 936838887815741476) (lf 44533509398537)) (node (lf 16308953267) (lf 9298077831044803428376) (lf 16308953267) (lf 16308953267)) (node (lf 696403) (lf 9298086854736732602422) (lf 696403) (lf 696403)) (node (lf 16846332147) (lf 116011227922492) (lf 16846332147) (lf 16846332147))) (node (node (lf 10330573028832560971784) (lf 1135014321366990912) (lf 882802288551755824) (lf 10330573028832560971784)) (node (lf 105015911276715) (lf 900806794946347038) (lf 105015911276715) (lf 105015911276715)) (node (lf 1827019) (lf 9298239982621621616704) (lf 1827019) (lf 1827019)) (node (lf 8389533761) (lf 6494001586253917896712) (lf 8389533761) (lf 8389533761))) (node (node (lf 126455045701766) (lf 1134986279256391696) (lf 126455045701766) (lf 126455045701766)) (node (lf 46734412161093) (lf 1008918473160097832) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443613413) (lf 1004407179635572744) (lf 16443613413) (lf 16443613413)) (node (lf 3506487) (lf 8560036925811680657422) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597573) (lf 3440973) (lf 93468420816916) (lf 1597573)) (node (lf 57728186064937) (lf 7822239221555506102288) (lf 57728186064937) (lf 57728186064937)) (node (lf 13893165191) (lf 900814488306303020) (lf 13893165191) (lf 13893165191)) (node (lf 66528037642281) (lf 1004417075643023374) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1400971) (lf 3416479) (lf 15570108476) (lf 1400971)) (node (lf 1450033) (lf 83570937102360) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 954868679756480558) (lf 1712209) (lf 1712209)) (node (lf 131957436268774) (lf 1004407181917274154) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 10134659219) (lf 138551552344104) (lf 828753594928267302) (lf 10134659219)) (node (lf 31339772796967) (lf 927828389891735582) (lf 31339772796967) (lf 31339772796967)) (node (lf 680007) (lf 8855337977568157040698) (lf 680007) (lf 680007)) (node (lf 8121147509) (lf 1099000917779185732) (lf 8121147509) (lf 8121147509))) (node (node (lf 12550627467) (lf 116561319755860) (lf 1062950674377441336) (lf 12550627467)) (node (lf 4362592311) (lf 900814488306286632) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401323098192) (lf 8265069198701746569292) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3277077) (lf 8560081958509419560968) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1122437) (lf 3408215) (lf 11006345252) (lf 1122437)) (node (lf 1053944578930204834) (lf 8855301925681393827856) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 128106595147913) (lf 837764096744439852) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925227) (lf 14161412144) (lf 1925227) (lf 1925227))) (node (node (lf 1417349) (lf 918841536031588368) (lf 6272640672762163413028) (lf 1417349)) (node (lf 62126769446953) (lf 1008889885857529880) (lf 62126769446953) (lf 62126769446953)) (node (lf 62127843418129) (lf 1135019264605519918) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584194665) (lf 1004410480854859824) (lf 7584194665) (lf 7584194665))) (node (node (lf 14295441557) (lf 131952334995502) (lf 7674638261661448142890) (lf 14295441557)) (node (lf 9076653869361651826838) (lf 9297933719155262193694) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1630359) (lf 9298239979323086733370) (lf 1630359) (lf 1630359)) (node (lf 2072701) (lf 7010402333927667777544) (lf 2072701) (lf 2072701))) (node (node (lf 319523) (lf 7084234350616960499728) (lf 1071971067906097212) (lf 319523)) (node (lf 105015911309471) (lf 138546786975784) (lf 105015911309471) (lf 105015911309471)) (node (lf 1876163) (lf 8855446074954330406990) (lf 1876163) (lf 1876163)) (node (lf 3227941) (lf 1098953083654209544) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208302727) (lf 3162467) (lf 96768432144426) (lf 11208302727)) (node (lf 11879686315) (lf 7822347307946563190800) (lf 11879686315) (lf 11879686315)) (node (lf 13893214411) (lf 918828890037256236) (lf 13893214411) (lf 13893214411)) (node (lf 68727060930605) (lf 950352990869733412) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 113810124955787) (lf 918841536568459288) (lf 792723698397610020) (lf 113810124955787)) (node (lf 1080969475564863632) (lf 7822284261949826400280) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 123709085556881) (lf 7379535399074901999670) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507057856689) (lf 1062965522482430002) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10671546503) (lf 900825483422728227) (lf 1098971775351881770) (lf 10671546503)) (node (lf 12953526425) (lf 8264979101420431556638) (lf 12953526425) (lf 12953526425)) (node (lf 14564368537) (lf 8265069192104676802624) (lf 14564368537) (lf 14564368537)) (node (lf 1024097) (lf 130851011411976) (lf 1024097) (lf 1024097))) (node (node (lf 1368103) (lf 711647914015047696) (lf 1368103) (lf 1368103)) (node (lf 106115691389105) (lf 1008911876090232872) (lf 106115691389105) (lf 106115691389105)) (node (lf 7047258181) (lf 1004384089891045384) (lf 7047258181) (lf 7047258181)) (node (lf 3522863) (lf 9529950222) (lf 3522863) (lf 3522863)))) (node (node (node (lf 110510650499207) (lf 3285391) (lf 114361021104176) (lf 110510650499207)) (node (lf 61026184060967) (lf 6346391613663047041048) (lf 61026184060967) (lf 61026184060967)) (node (lf 1062963875027697860) (lf 837769590141796398) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 9298240007368016167116) (lf 1004400584578973734) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1225023082331250702) (lf 1080953531370700830) (lf 1098968476816998436) (lf 1225023082331250702)) (node (lf 12416606373) (lf 8265096191712208519192) (lf 12416606373) (lf 12416606373)) (node (lf 1728659) (lf 8855446061760190873654) (lf 1728659) (lf 1728659)) (node (lf 2007157) (lf 116012436029500) (lf 2007157) (lf 2007157))) (node (node (lf 828746454143238280) (lf 1080973874818842696) (lf 1071953475719888944) (lf 828746454143238280)) (node (lf 138001260109995) (lf 918821193455861790) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056403) (lf 8265060189303468556360) (lf 2056403) (lf 2056403)) (node (lf 8120967233) (lf 8560036922513145774088) (lf 8120967233) (lf 8120967233))) (node (node (lf 31338833174565) (lf 7527046280379342618640) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681115941660810297348) (lf 954876376337989672) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 1062972116733624328) (lf 16443547813) (lf 16443547813)) (node (lf 3244349) (lf 8707628892800135020558) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 1597575) (lf 3408207) (lf 747678906030800916) (lf 1597575)) (node (lf 89464347826477860678582280) (lf 9297978747454954586128) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 40136939708425) (lf 1008900880973807660) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807751488355205487820840) (lf 1004396185324437524) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 13624270987) (lf 3441023) (lf 127556100358206) (lf 13624270987)) (node (lf 35737416622121) (lf 7379472332187444281368) (lf 35737416622121) (lf 35737416622121)) (node (lf 44535523155985) (lf 1135012667535654958) (lf 44535523155985) (lf 44535523155985)) (node (lf 131407344877774) (lf 1062965521945559082) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 7748434236364146507923) (lf 1080971124496269356) (lf 882796790993616934) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 1134993975837786142) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777875) (lf 8855355991966666555450) (lf 1777875) (lf 1777875)) (node (lf 66528306077753) (lf 1062977070374420584) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1288046537603203086) (lf 123158389522528) (lf 882809985133166652) (lf 1288046537603203086)) (node (lf 34638576148511) (lf 1080958476085461032) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101313232) (lf 8265096220299510841420) (lf 15101313232) (lf 15101313232)) (node (lf 3424537) (lf 7010564463514253410312) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1220741) (lf 3359067) (lf 129753378816036) (lf 1220741)) (node (lf 1417261) (lf 7600959357463881646096) (lf 1417261) (lf 1417261)) (node (lf 128107668971721) (lf 8265006130714777223212) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040960235) (lf 14966784056) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171471) (lf 1080971122617221136) (lf 8560036937906308562980) (lf 1171471)) (node (lf 91882494649641645491191848) (lf 8855256894083166552088) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 62128917192721) (lf 113257751363630) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584194609) (lf 1062972119417978928) (lf 7584194609) (lf 7584194609))) (node (node (lf 1745045) (lf 138549404860462) (lf 9002803834970951778346) (lf 1745045)) (node (lf 35737953558553) (lf 927828389891784734) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510288981) (lf 7822320312737077985344) (lf 6510288981) (lf 6510288981)) (node (lf 68727329366077) (lf 90169080578056) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1368227) (lf 7822104113566684741648) (lf 1099005860212703292) (lf 1368227)) (node (lf 105565935550622) (lf 100063611633704) (lf 105565935550622) (lf 105565935550622)) (node (lf 1892547) (lf 1135020364117508174) (lf 1892547) (lf 1892547)) (node (lf 3162407) (lf 8560172030501967134728) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355835527) (lf 3211625) (lf 104465013653546) (lf 13355835527)) (node (lf 15906218155) (lf 9298086833846011674640) (lf 15906218155) (lf 15906218155)) (node (lf 1679437) (lf 8855364991469339918380) (lf 1679437) (lf 1679437)) (node (lf 110016382146554406048989228) (lf 1004400584444756004) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 927820697673220230) (lf 1080971123154092056) (lf 8707655926492527198244) (lf 927820697673220230)) (node (lf 32439284424723) (lf 7822320290746845429784) (lf 32439284424723) (lf 32439284424723)) (node (lf 132505178546321) (lf 9297996782744185028662) (lf 132505178546321) (lf 132505178546321)) (node (lf 1085498367919587504) (lf 122607895019576) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1253401) (lf 927848738507571264) (lf 8707908131370195288106) (lf 1253401)) (node (lf 34638710399019) (lf 7527136360068471586846) (lf 34638710399019) (lf 34638710399019)) (node (lf 761931) (lf 8265096213702441074752) (lf 761931) (lf 761931)) (node (lf 991297) (lf 6493992579054663139336) (lf 991297) (lf 991297))) (node (node (lf 88858040197222780681601030) (lf 864770297587630096) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953567408) (lf 918844280247222312) (lf 12953567408) (lf 12953567408)) (node (lf 7315693605) (lf 1004393985495842824) (lf 7315693605) (lf 7315693605)) (node (lf 3326257) (lf 129751902421006) (lf 3326257) (lf 3326257)))) (node (node (node (lf 684626317392527492) (lf 3195253) (lf 134152230699056) (lf 684626317392527492)) (node (lf 34637770743847) (lf 711652312061558808) (lf 34637770743847) (lf 34637770743847)) (node (lf 12322920481182758551622) (lf 1008906378532012078) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 9298226494919463764140) (lf 1004407181648838694) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11879456911) (lf 13086605352) (lf 9003074047650059616292) (lf 11879456911)) (node (lf 16443138213) (lf 8855446045267516456984) (lf 16443138213) (lf 16443138213)) (node (lf 102762974726248130400632900) (lf 9298239977124063477814) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13724936101522781798484) (lf 129756532932668) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1269787) (lf 1135017070347386952) (lf 8707800048277673082928) (lf 1269787)) (node (lf 1126004372998013082) (lf 8855392005370522796062) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2056347) (lf 8265069196502723313736) (lf 2056347) (lf 2056347)) (node (lf 3252619) (lf 6494019600652427411464) (lf 3252619) (lf 3252619))) (node (node (lf 26940786663433) (lf 774698308798349328) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670172896167502018) (lf 1135020364117164072) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047274535) (lf 14966439950) (lf 7047274535) (lf 7047274535)) (node (lf 3547567) (lf 801718803024461838) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p31066 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e742c78ba125861d6c4ed8b9f018a16742cc855b0b3e2e5c0438a83099601b40708f2c865f0cbc29c8330973b4b445ce52f3826e0544978c55702f11436383850ca52b164c94a4b95972a1d7c5d052ef8ab64bb60a8835325d704d40bc52e38b1e4b8a960c48901c101e62c792c080eb01e403a8028a5d30b3c1f0520f89e2483a3f8c8970fe14b9e27783ef09fd4b9601b80bc8fcf226c3f352e38ab61672970c18d255e4b7e183819aa5bb04d41ab92dba58a04240bb52d9826a4b5e0c6819a97272e845c9870d25a22e742c7859f0b3a14f42ac85530ab62e5c5cd8a8309de051c1a38b98a5ab01b47a94b998b1e2e84961875b13b62e7c03684cb02da2e643cd92d3881620d644d88350a394b463ae8ba08b33163c26d85590b314b3e090819aa59b2284411c87b10454b2e036816ca5931c1c3a252c786ae05da962c35707c14b0e5d0875b173e4b06270859ea53f061c94f52bf812a00a295ec72b0e894aee28d8166a57301b40b347438cc61cb43a152b58b264ad295bc5310a724ad61d991d88f631ffc3d852b38afe1d123f5c88d0fd5213e427879f911a1e7a958c13100514abe397874491031bec3fb888711014a8e0a3839f255d4a860c085971096226c0a283a325411e9e95187a6a55f152c0c09291a5220682956c28922ed4aae278850c8a1313c42845291914605a2044c1452521021e043800f01114aa6036842ca54f0bac1bc52a585d60df2951c89b10954a863d381a0a53f164c1da8159035903460ab80d0819b064406681aaa5171514277928a9133226c44c529d8e5e4a6e3368746a53304d40cd5297826e066a94ac3b702b24762096c133025a00a2949c58f0b394a461c9818103414a3e218882d905a4a3644b880c905f2234417528b8a0605a4944c82d112e1e72429c14d02f11ebe42987ae8b37163c2cd52878a96165a942c1910359072e01a81caa5071554285528187f6142a340c0970d01182e306860b0a7549fe3258696a4fb175438d861e83e306fc30681f0a4f7171c2dd805703dd1e8e42987a2a4f3179c31652778bd218b293ac5e70cf549ce01f8028a4e3191404b825f047521ce43987b48f97181c3e5526f8c121a5a936c0a10b0149ae3228236a4d31b5c2f392658c0e18b23e6c1c3064a181c0f647bf8c7a0a24046822c8f6f181c90345a380a20a040da87b703c6168c2d481c924ba49923dbc1b50f7e1f0444988950f661f340e485a524c91dfe3bf87b6a4cf036c02d853a8ff321dc3fc5265811a0a04116526383860c940f652618e7a0e2a92fc09d0471497690987b2900f2124403525ba4561eca0e7c1b5039d11be2378580a4b3095c04b8234a4af18142e7525587ae0b62929c257047549163519244a4a31cfc32e48578d46215a927c413005149361f284fd07ed490e137808d2485492e0e185bb0b8607cc00d82f4a493070c00c802103e616f417a5247836a178c0e452458c721972921c1b5048208a2920c5550a7507c603181f0a3eb011c8fa4861910e21820cbc63f0cf106560cb819500511f2e02e81f28efb1f2c3be83898fea0e2291fc5c30d2d1dee3bd800ca47b09ec15f523b8352036a91cc6af0c3d48de32685808fc321fc44a885e880f0f9c23a840687f30f942f084fd07f11e9644987e08f131e243d252358dfe04a43c1888490af18e42fe865d0b5e21a44498856a4670f9c20352318c061a5a317c6030c5d48be301862ca45b2014441c87711051dfe3bf87f7071d21ce44a87da8f0b1e14439522b91261efa3e1c77f0f8548a631d822aa44f19043218580a44b1efc44987d8a4470f4c15f5221912a1f32908c1bd243e07542d885b32421487e007801103de16ec11c521d8fc2224c43e521b8c8a08e290cc11505c5485e0c6837ca42b06f40ea479987ce01242fc84028f071e0c3cc521391261f2a3f1c8950fc511460dd8205062e114400482e6a42307bc00c8238a41f15542864803910e200a906c1bd009217e40ea520b90da482644387b6a40f01740f752058c9e028c11d46818c9608e22cdc5530b3519f633e85b30d01480e0dc80510502078a543c78d0697226c3d340e38a3a1eac446883881c3038400c80e286830d2c1a0834d150d3ea638d8fa8a403013c2ff81e2a3ff2e8430c8c4c9f7b303c60686f918013ea635b87391ba53e36290851f03163cee05185809e6f1c8438d8fa89e633cdc7988f3b050a3e32798c291050e3cc279bcf851e6e0a247de51fd8c1218fc34f46358c6a2c4c5b7861716d9204643d8810a3f7163c2ac84dd0b35034606891ea8c6b18d458e8615163518d630c861b171518ce31a85b10c6547e610081f51ecd47ae0c381aa9d6f16448f54eb59d6e3ad429d51f78c9a08e2399c7330e62173a228c5ff03c9112e2288523089547d61f385070bea101a8f9c6490c8e16028f8c189031600a28f7c84d0c4b225c41646238c4a168c31151ed88aa1192412c45b09291e1e3c38824a3d7103c24951e98b1e13442cc51e788ae11da8f2cf491e820c5c7a3469d8c9608f234dc69d0b761a6a8f1c16d11471e9c44d879a86f71ebc42988a282fb08d411c818d0c9a193c2c0417782fa149c0bb437986f615fc1bc51e18c7619728efc5bb0b62477605980b10cf5476e33386730b9d47660c981aca3af061c0d640998292068204ac095013216028eac1b50395) (ReplayFast.packedGroup 6 0x10029c7c53902f14e3606381a2a403102c900538b8e3e42329c4d30d03354e1e8f8819aa3cf13148f353858f4e165a9c1c5f924654e0625a8596a6ff146c2405305a60a11a204cc39f030202629bec569033d4dee31f867aa6f3154c94953778e5e1d1a947c3ef0b124a3c2805375874e4c4a9b9c6f70a054dc60218402a6874d0c450536f828a031c0b3932f8f3e4cba9b6c0d9187d4dae04980bca6d3132499e53658816031c9b2932ea6cf056461f5365901e10ba95dc431085e13f495d53638ab24a4a9b0c51b02d94d6e0c6872f26b54d7e0298080a6bb208c3d6535b8e8e1d142c085ef0c8619ea9acc47301794ac637b92b0a6af194c23553558b3219b494d93230af64d4e23b804308094d462fa874aa69f4a240b2534d8e220bbc37a534b812a02f29a4c51d102210ba9a3c4590d2212329a2c85910bd4d0e41184828367064c0d953418b7a1c22416c43105db20b427f415582aa0bb2997c7ab10424cba99fc037017a006404051f38aaa1432245d1f30916117299ec40f091d40460649010a677051c1a3816ca673102c240489b82b6226a99bc5230b414cd691985f10bea1d22995c66d0dcd11fe966847ea6370fbc280930388c64be640c8830a507034408080a5015a4a0a950c58907de4c6c280528d827e1c22942c42b251a118a941cc3f24e3054c014526ba126109c84b525f8356064c1dc52539072227c3a842ed85da047a922c5f5080548a622b848ca43f475443982c6a437054c08f45af801a16ba90cc5590b4148462f58402a40f1c8421852058e5e0df2900c45508fd47e6175832ea3ef1a1423f4b9d881e111a5ccc3432655226e0aa8028912f127432a889588c611fc5d0881282fb07040be48938a824c0a446c70f173121fe2a592a085530aa45ce41cb8bca072a43dc5d3248921e60e0926a90ef0704929487583fe47e20ddc1bb243121ae1039200837306e491448678382487a0efc1b703bd0b9e0dd82e685cb06ec17242e983760ba2171c1bb05c5078e0db81e283cf06dc0f341e1836e0782116c1b9045908a60dc8228845f06e4117422b837208aa1fac3e507e90fde1f283f68a0b13bc28241c9836a0722281c4ef0a0513fe27784fe839b06d40e641c7836a071a422c8951089216e44a887e9003225440047b5912a1ed242cc89510d5206643d88188f2721ec3c947c990f61f2241cc88d107120ee44b883a902b225c40a483f913620fa3fec7fd10f121263fe886690131ff4404478b90921e2a3cbc8770f2d1dee449877a908f224c43a45af90b616ba422c8590b5d15b6423856c908721142b64841908615b241fc83f0ad920ee420856c8a3b20ec28e483d907a147241cc8390a3920de41b851c83cb06dc0f251eb830e05340d651e98b264a128ecc4f125050fe601983f88f9706fc3e547bf83721efa621c1c124bd31060df92068d03070434040d18b26034261fc59323d530f60e091f6904b1644412469d83821a721ffc3e707fd10161f384048deb13d437a411f89ee047a0f9c1bf03e508d60e082348b3f163c2cf41ef837e07ba0f6c1bf03d907ae0df81ea8a1f13c4287450b89e2142a22ec3eb08b910061f3840088070f9c201448f8b22123a2d0c58f0b4108f60e0823c846f070411b423b838208ea11cc1c1047112462c88490891b164424644938b22124a24ac59109290bd60e182f48363164c0d841ab8b2606aa61dc59323b106b62c981ac835f164c0d74c39838249c23dbc1bf0f6d2c9e0e0920493e70954908481d8ab247a22cec331187e163c6218c410b3230e403c89f30b3a167c293849725f2132c26a921b101630f461d8b271136102c22a91eb103a02fc240530389624c0a620cc430eb631020d9c5930365475e2c991d6a667104429d53318b26034405280fd0052054c8f5532f833e4cb62b48480a657051c4275329a60210b2427c54b02da213c9435327806e01fa61fcc3f0eba310a992c147063504c60cd813d02624c7a286c4f1027e1432991c6690e0a1d2a990c19b025e04ec98fc0a5005103362c980cca5170d0c0a3928aa63b102c8f6842d251b4a3440a531b905a10aa98cc56d1016226c41f5317898611da98ac35325e54c4e0a281a0a6231e7c0b6530f8e5a1cac2e7530d8afe1d22407c88d101d4c263349308a61701c44fa53098cc6173a443c75f0eca31b23f2c8870fc94c1e336874aa60b194c3a353038c3601bc1f78430a6032e84405450189de140297fc6170c36312a97ec40b085d4bee5d0878ca437125c2cc84cb09aa4be461c8c3d1876202c063840b08aa226c90d52f98b32132c61c8b9518794bde2f9874aa5eb06f418641d5861a075418747818f561fac18d400d801a21243c052d183ea41ba961c06b02d94ac627781210a05075602281d4a5030ea404c47ff90221e823cac7ff0f293dee0b2879f0f213dae7e38f6b03f63dea90dc81d09012e8644d881c973f1cbc9524b9d856e0ad44fe4b9b80d601bc54f416f8382486a0b2c16f0a2a05925ccc3ab17212e5e2789280972b186c2a6806f081612942174b938e0a1d223ebc7ff0fad2e460ec831a9617132475b47d590f61f520a0c14125612a0e37b874a93b7115c2c04331972a2e4c94f8b0b173a163c5d0859d0a7a15642a9855b0b3e2e5c5cd8a8309de051419883dd06761c2c5cc433197262e545c883b51616)) (q (ReplayFast.packedGroup 6 0xdf41758b0d075e0eac2c98b0e961b164c5d183ad16192c4658883af17492c46a388593162151c61d28ba49d6b06d429785310a6614840e581c7248e3ad40188ec508ea47d47104ba58b262e941d38b0c9e2b06d411f81cb038e072401680310bb2178c2ef94c304ca38ae6fb8e2b1e563c542839470a98f01440f154c58b221b3434d54c384ca3c7aa60c0ff01c152fe2c78d6f0eae359aa5ec60103c552ee2c886c90d3552e6a4f83bca96f164c5a44a038b22164c59d8c89018e280aa5acbe517c2126c5ef54b381260372a58ce531c5d52be3ae8c0aa95b1d746e754ab8eba2842a54c5912937192ca4d54a78b22192c301869ea94b0d4419b54a3813a1a725f7c5910b1e2fe424f8beea91f16442c789e513d2523c253867113d5527e2b98571293d52860708e16a76314fc9d8549f85d60e02a4ec5910b262c340638baca937182434f549993d21d5c4f7549785fe0ccaa4ac621292721243e3549180a60372a47c5910b1e27a44f2849b13c5522e12d82611d21394e11f825b04ce098471a8e4f1c8638e4a458e3f079e394c7288e39291e390c71f83cf24a30f845d34e538c7609c435482bf0fb21f6c909885904560d8471d82ff1ca6176c928548f84de09ac6ff8e31291b1824620548b9c86393c71a85730ae20bdc1828e3b0702394c3a483610e7e2f32a43c5910b26521aa44c5910b2609b413c8ea31c3a521e04e948580ba0392a41d4831dc63ab41068e60a907520c75d82111cb9520e10482171cd552067598e91050e3b02592c3a5075e2c92a3fc02d23a951f6031805d091d51ee3228259188551e6905865ea44b09d4160922503c551d6a3a8d79094236626b9c4b31ae551de24e84a31aed35ce25384b91ae551d624d84ad1b0151ce3498415091951c621e85eb007a10129d0c5412741215e2e988568f4f144428d85970f4e0682a37c70d0c361c8aa36c097047951ae01e85eb087a100a859d0b320fa1aec857546986ae0f72a33c1370a155196a3190e5217e080c7b35463a8c607dc1078f76a8c73e940fc9118a8c30b3c1ef53518be24d42a03c4ad280d5136a26820d040208647ad544da89a084c0fd8f6ea89b51347af5139a2724544878824122e544e689c8243049a433a89cd0dd048e44e2a2fcf5320a207e481e51ff86624bfc8ff8c70a8bb0c4ca2dc11905e9516607f810d091d515e0fd820121ad45b63649278a26711cc27450d9a2664364123916ca8ab17cc90a53d38a7e4f4aa29c4c30b4151469e4862ca89f192c11b544d840e42e2a25c55f0b2d512606c80d700514cae269932aa3b7476c3a3544788b600a25cbc555172d5116321845ca887155422754418472192c32286e2a87f0eac23f543d807e010c285447f8d1a102c22a847f0ea11476411851c826347c4098543b8126037a998c111015a4cc2a1cc621286f21243de543587660f7aa03c3ef0816160ca035433a0da41c4a18c36120ad50be2bd8476a85b064c0d740d3882e034c247542b8cb64262a14c39107bd4c7e056931ea84f20241fa521b831e486aa12c76715fd508e0c3819aa84319d43a3541f8ec22c12a0ec62100e61e2c432541b891213a2a0cc4550905505e3b98b06a82b1d6c57f54138eb629a2a08c66f0e8d4f7e0a393dea4e3055c93851f7895e115420591f6a81f150c2a68adea81b1a347f0540b8ea63642a04c7530eb629c2a03d1ed273e205ca02c80f28071c6c215534988164d22a00c4d70b3d4ffe2e1867a8f5f1ebc3f753fda3c602629fdd3c3034d4e862c483ef27414fe60748fe2a6df102c9b753f78ea61d7469953f58eba322a89fd13f0e3644e28a9c241049e09348a94c77848e09248ba4b49a7ea31dc1d783a5169131de59c83a718ed4fd61d583a1075a2cea57bc75b16d915263ad8d2e8843152457b441d89de107441588330c4a20d43c4888b02d610843915291828a4a429f9c0472465494e26486e49123102c929441d89de14149f9816b0f361e2441a889108394fce20f8427106a2224391536f80da4dba9f8c149028e29fa23ec1a708fa1d4257bc5430aa22bda9f7c5890a0510ce21f84330a754fb62c1850295c34fb49f585490aa2153457053ed8a7e15142a08ae0a7d72bec2a58dc2a5f3162423492f90a054fa63ad8cf6a79317a49e453e78cda19bc05e53e58b260f020b4c14702d114061f78500a7c71d7453653e186fa30f41bc53df828a2d3a9eec3ef273d4f6e265859ea7b3097c0b753d789aa167a910c75315f547663a98acc87fb48843ed413d87fa04f48ec53d58d061b7a609c3ad075e304a9e9c7a727614f463368476a61701ac98553cf8eba27fa9e6c8a301314f2e0088080a637150498d53c98bce1d2a9e3c2a701f14f163258238a7874d7424253c18eba2aaa961c34f25854efe3ae8c56a77b1d7461153bb812e08e29dcc7e70f354ede02b9326a7670fac2c04c6fa76631ba9dac5f70e1131be637875318d94ece3ab875d18e9107620e8722a75b0ebc9d653b18b06165a9d7c3a9275b03140d253ab8746068a9d4c3b1031a2e7a9bec0c726fa120a9d3c0c7033d4dd60c09374973301ac5cc480990121ef29d2c5f108054e8e0639338a74313fc97c846aa73f16248f692f909fd4e7641f8812a73720e444f537fa6fe067a9ccc5f507fd4e5e207848ca72b115441f53938cda136437353918086) (ReplayFast.packedGroup 6 0x3c441e585a70d421aec3608f211e36110c08584ea8b4f16442c982c707ef03140648b168797164c1e183cf077e0c7c7744009812e376c34e835b0c96164434f85fb0d361a84a5494a7012200247028e8904f2177c73f836f1cee0f2c17285ad17490f2e2c98315077e0f0c930400986b609d41398e1b1c2638642ef836f0c42382c20c83cb03ca002417143cb8b260c5418b83bf1c1a0f0c1ab82c701ce021a048c5910b2602420f0c5910b263c146f694a91cfa09d40488e10805708fc01580e7058204a4728402b847e16442c7802b057e1a840948df91e4e1aec3608f211e36110c27541298d42164434d408f9d0a531c70c408b8d4216447808f050d76192c34a86031df900ae01585930b2203841e1823f0b4a1ecc722922b077a0efc11983151ca252a434d869f0d4217ec16081e107ed00ae1e38e4280072c34a58823f0b22164c715800304be00ac094808b01c2023a045c0e701160b043548df6811f08fca588b0d1c56000c12f802b02520f2c045808f0b4a1ecc9158f151bfd16960da81cb038e072492380310bb2177c5d144e39c9203b46ff408b81ce042c04582c0811f08fc58694b11c56000c12f802b0252023c1e543f7a93a38121e5cdd51bee1aa4a4e82c0811f08fca588b0d1c56000c12f802b02520f2c15f808f05810f2e2c8858f0d421aa4357808b09d6110c78f408f847e52c4586800304be00ac094949d011d0d961e383cb1dbd023e70883c7011d04a613b827d0252386c70885df0c7207243de878528e104a62c8859301c2521c07e8dde8057097c715823f0b22164c015827704fa09ec047812901c2039c080808b058d04a601681c70f7a1e1470d8eb91c21023e2c983c3011e38447028e13079e0efc18f8e0c811f521c718402b84be38ac11f85910b2600ac04582c101ce03a407794a081171ad43548f18805708fc01681c70f761e2c12f8e2b0056106405d808b01ce040416080730d52013470d408b8b22163c2c984e90d420afc16080e907a60384708402b847e02ec2c8858f09ca0fdc2714003a9622c3471582971ca608fc1348e2500561ecc3dd922b2426201c3c580030252179401a808f06ca169c212808b08e61692045c5910b263a6c31e87bf045a385c0458007297a521474145a79c4a16442c983f508be16942d380e701d203bc70b809301ba012c02e94bd1d05169e16080730d6a001c74d863d045916962c8858f09c6169c1fbc6a101ce0b021b2c0670b2214bc2c785210832112422684730daa13a4073810100e601346ff408f847e04a401a85e50ca638ac1b284191d4a023a1b2ce25047e0fdc1fa86710d6a0d9423980b50b4919c611f83f71c4a16442c782c101ce169c2d284a5097636dc3388d968b4f16442c7847309c916962c885930b490fde71285910b1e164c22f83650582039c27283f70b4b3a6c6f8863d0f7e08b470b808b29210fde2c8858f096a127c2588d7e86cb38942c8858f0b261a8435a84e31d3637c431e87bf045a385c045809181fa5242047c12908320fdc1fa84ef0b12117c71285910b4e18f43df822b045a022c048808f0b4a1ad42348813107e0d947088ded01fa014c06f45a58582169423488130e5220fa2d3cde11d3a110c74d86b50582169625a8bee825337f431e8e98800700ac02184750be2101c201841902523a94001402b838e00ac0e440039c4a17c402184750806169431e84070f661ee49098797045a000c2d3813f1bad04a671284191d4a169431e802d025249740e345a59d3a38542d24ea58bb21abc2fe9439039104a620c8e25005a071c3dc87bb0f7a1e5c3c5884902521764714c6af1c4f17f43104e258b22164c138827704fa39cc7038e1f80ba024c072412982523a7470ac4391d361ad407782c08253106427c822d0252001c03980ef027e38a421c8e269bfb16442c98e9904e21efc1168e150116001ca5e94851d01169e0218475080e100c27c85a504e204a22d2cde1087a3a72094c22d001604a2015c5e30bb217942d385a50ba200ac0018005005a00c470f8271045a1f3c3f28dfd1dea389478b83011d9e0d841744dfd88ea100c6eb91f51e4a51ac6fe4dd79bae10f47144e2b836a08fc3ee87d92412484c0e581c70392000c01680310ba216942ec85e30bbe2e8c12f8e1f04e208b270fce991c3e3a9423a850727e52e8e7158f1e961b2e8c12b8b0c9e2b014414794bc961b52c45d18f150f7a1e143d99213161a08fc2c8859329723a5c77882651e1e177ca658f110f7e530470954cb8b221a6c350873d23c152e6a588f150f7a1e143d992130b22164c75a82c905960384a5c94c98d363942a5cc23f297218f43df8e1104ca386c2ef9470a97308fc74a82651d423ae62ef863928e13ad62c994b9077d2e8ea588e53047e16442c98ba304d23a4475a87b30f7a48ac90988491d723b043df8e090126039402e804b1cea0a0ca5e4eb98b22164ca5d863f0d3647f434f8ebb0d421b2c73a85fb0bb2188475c85a3085238246f194c381fa03825d1cb0d296208fc12f8ebf0bbe07243d987a51d663ac42c994c307860efc1de83151745530e75f85df03921ee43fc80971d622c3c75f85df03921ef43c28eb128da1a7431b8ec128e31a945d2c73d0cb92e8e1ad836f1d5206ec1728e210dda3b1418383d11d592c3e1ad9260961b15cc2b883911622))) (q (q (ReplayFast.packedGroup 6 0x8fc2b985711dce0dfc13c8e231d663ac474894b706be02343f1822906ca1df2711c1bb1dce09e42b9857106fe388ca5b87e306ca0f6c1dd4e238376000c7788e231cfe07f40fa8ee11cce0c147654e2383763b9c74b8ef1000608fc9238f110f7e1f3c3f28e231d971cec7894e23a4ba38ac733830705f608341058e231d963b1408a8361062a0b8a92ec5310a660c1417f83332485491e77880030b2214c42998e0b23fa182478781ed0e7e3c4c182949684f3491c13c826f1d2d491e75982851d21490e7598ee103fa085410b92239d8a39fa773c1bb017e000c12a8e0b011e38962c787570ea63332710c58f03cd1f8e1a88dfd0fc63acc75883c9077537f62b9857125491f8e3f18df78ea632723f1c3cd016906ee001858f0b2637dc1df83bd1d6a0c541ad82eb1c4a0c7c12a8dfd294e3b9c78b81bb1cea3a2c1e9827d03cd06ee2c781bb04ea0f4c0f3c757193106ee0288ea91d8237c41478601060e079c71087c10fc606ea78bce651d6207d473e4ee79bee3a6612b8eb49bfb37f412c8e151e2e07ec74c8efc9c4b37dc7128eb504aa3b9a899d1330436083c73551339be608446ee4ee79d6a000c71582590b260efc1de82eb0a6614c419a8f170422083c7674e258b2637dc1df83bd05d63ad4712825b0615389676f80031c4a38ac12e83091dcd389612c8e249dcf3bb439f8ee69e570c947624f198c0e13aa767cddb1ca63932715d4831c563b3c75681f7041e3caa715d483226639726fbc0031c563c646fb829729063b3c899ce6103fa085472a8e531bb93b3e0fa8209041639e47298de89bef3c64715873700063b3c6fb8e3f1c5e000c0fb820f1e560b247188f25864a0c2c18685ef1bb6015c01c81ef1e4a01fa795d4831cea394c6f14df78006389478b8df70592385c7584df79c3e1cdc0fb820f1c2a0c941858df700ae00e40f7807f0b623c962de81390e1137de6fb8dec9e37015c0f74ecf9c7e38bc10881f7041e3b3a712ce251dbd3c66715800307ae0d447848e389e2f399439e8e6e9e1338bc0fa820d04163b3e7188ec583da07ac30380571be53ae602b81ea9d4b0e041e04e2b9c56390a74dc1fd1cf938ae133873d1c9d0956001825d04aa38ac70a8e1f060a39dc70b8e25042a085c6fb805703de181c74cc73d1e3d37de39e8df69cef3ac476f8215042e37b477e8e5380ae392630381ee9c3f387c78487391e0138ae7158eb11e0207f439c8edf060a3c22715ce1703fa387c1828e258e7a3b9a70fc73d0e763caa70bc73d1d7d37c66f88eb09c2b39f439e8e889c17382c13494a7295237f2705c591297647f46fecdfd1c1639541068e849c1708040fa8e6a9bfb397475d81fb1ce937c639d8ec49baf15c4a084bf997f21d5c3a98c0897f352bc6084b17962e52725f7ce5504ee39c25d1cbb10eba2ed258bc5910b260fda587cb0f1c0e0a447514b0f850e0a1470e4b0d84fe52048fe8e748f731d4c5df43c5a4b63c521b2c3651d620f1475646718b260dbc1de408f8ce2023c13d81de811f023c75946719c3a3c4413c8ec08b531fd439d838c8b4f0f441e98eac8b4b390c1e98e388b47390c1e88e3e89d707bc00f85ce89c707a419a43bb8b26321c1d38b3c857b2f743ab8bd683cb013ca5e41df85220a3470494871ce9023e13e82771c26521c73f408b80ae00ae30481ee801316442c9810301c1000e72994b1161a000c004823f005a071c3d9922b24261ed43ed802b0f721fe42c8859304be025c045808f01ce0a8c07480e11c3638747088b0f0d39023e11f8b0d00060024a58802d038e1ecc91587b50fb6394c909802b04be022c2c88593011e192ca54869b0d3e1a842fd82c707860e6405a83bf062a04a41e98e7c8253013c0f240b587a63bc2047c0031ca1022e04782bd05820f4c045408f8b22164c07380e901c238747088129244500ae14b81b5047e09a401584eb0b46077ca5d80b5011e03a470c886b1c09023e31f94bb0b220b0435086950bf6023c4358e30816b52ec033823f0b2214bc2c7852109c60b0435083bb016a04042278e491ae651dc5fc43bba91e0eea271c5910b2607821ddc5930b22024c06e804b0c7e163c34a85fb03c63a0c239941a83bf16442c785931e0a3a2c02781df03c60c542d4822b06b60d7c78883bb07860af415f80e701de1a8427145a38b22164c70f85930b463c1470e80e924860af41ad836106be0f0c76c8f11064a0eea2d1c5910c7e182434a86a10d960b0407480ef1c2d13ae2c88ea329763a7443591fd1ce500ae2c8859309d6024c072805d1c6209ac71a400980062c3414b94b11ca616442c9800904d200ac2758093079603946f0805d04d6377a275c59109d647f42d18e0704d638122d1c26f04ea39ca275cea304de3872015c23f00563942271d1331e350f2e2c88593298500ae2c88593297600ac74e8df30796530c70c43cba97616442d191fd1d0900ae2c885d903921ed43ed802b1bc20f2c6ea85a323fa377a1e5c59107961a8434d43cb8b22164c16081e181ce0382015c5910b2600ac1e594c303c10f2e2c8858f08e61b2c08584e883c317640e487b50fb6138c16086c71d36385c2d18e82805716448fe400984be000c58694b1047e16442c780970b4a1ecc3dc87bd0f6a48ac3d287f90f0a21243ed802b03c200246fc8f270122387413a82791d16) (ReplayFast.packedGroup 6 0x35c26e7c1df1c892c367288b0d059a023c6eb8dd51b9e379e72183c91c8937562c88c9f0d1a35726e7c5930b2203841df831f1bfe38c4693c28f07b531e67188e2f03f2376a586c571161a09943a34b0d961a023c1ed86870b1e52fc59fcdcf0eee374a586ce990ae615c478881df06cb095c1bf41df86ca2c341d28396816b16440ef80b50596532205ac1df016a0d4404780030b223b0434d87d11cea375c12a81d907b51f4630481ec87b7163c66782798eba335212ac58f1a021d7467d42298b262d1c1d68c8483bf02d471c85910b260b2416583d701c237fc12a82911c8902d62c8858f016a077c7088eb105920b2c34d8f0504ae3a54144822883bf02d41e1808f000608fc0ef82791c1238ac75683db1d822cfc75d821b1bc6015c0f587d11d22097475f887b10de1fe41c74b3f84f20f6c76080031c5602d470481df0786023c11f860703da522c3e8c7bf0fa21fe41c5835f06c23acc1928ea887b709e405a8e0903be023c2c885930d3652a43048e9103da527c6eb83db064a3aa41b08d271922032c5ad427983be02d42c882cb0d362cfc13c82611ce109e605a81df167e000c12b82cb059231e430381ed293e375472c86f5051209e45018e6706c21f3472f4dd58c0e074c3164c79816a37fc001808f016a077c16482cb04ae2cfc6ea826318f2377e1448e3498f316442b88c790d0a1d1c6604dd59cb21bd46ea8e6a967f000c12b859105961a6c16481c50dea2ce459f8ddf0422083c74e8ec50512527c13c8a031e1a0d847958ed49bbf3a4c7718dd585121aac63c4b3f80061644165869b16720b2430381ed03de527c02b8b3f041e3a4c144827914063b841b087cd1d912cfe1648de1051209e45018def06c21f346f34b399dd208441078f211ca637e237ace0d1c0608441078e191ca637520efc0b507c21644165869b03be0b247288dff04ab16442c7822998f21a143b08cba83bf095c0dd8e1d1d160a0475141bb83760a3c1418e06837738141448e72816b16442c980e1059238e2047c2291c7216440ef808f0d3608a40dd80030dea02d459c8b3f1c4a377c12a83cb18f5377e6ef81fd04ee3ba26efce8b1cf209c410a8e731bbe024604e80909c2f38c40fe8e3e967f2ce400181bb04521bd405a8e0503fa07d470682551c052ce600181bb0452077c37a80b5011e15cc2b887e3167e2ce470281fd03ea52dc7068e0305ee0df259fc5910d3639fc59f8f1096731bd400181bb045202d43f185730ae252dc773837e8fc714c429994a48deb077c0478b3883bf08a40dd80031c223ac473b8e171c463bc437a81df0fc539de7588e771d363b7a70bc2291d6206ec708800306a21bd412a8f171be301740f546f5800615cc2b88ef1296e0df41bf823105ee521c0488c7a83bf09cc1368e7d290e3a52047c2290376000c2b98571011e02d40ef8df11c0a07f40fa8e0d1c060d4417b82551c260df4a5b425585ee0d442b985710b260f0412a838085e715c42988593269a1bd417983c09be30f2c0ef8003037608a404780b518f637c400181bb045202d42b985710a6214cc2c9825507b61cec70b82ff066a3a9270bceed03fa3a3a6f8c003037608a404780b503be31ec18282671c3d2cfe13b8e2483bf000c0dd8229011e02d473a8b3f1bc607e410181df1cb92cfe11481bb079638221e3c30507c1077e75683051be102d671c80b503be386430381ed03de0d4402b8e0d042a37520efc217043238346ea83511d7102d602e8c4103d6181c1a88e4d042e38fa047c22900062cfc0478e2303be3c4c05a8e171882181c30486e5020a38841e3839704f65222710cdef04323c3205acf251d2e02d41358e209e4b0f1c13983969c2f15cc2b8837f1ce6385c73f4f1383be023c00194871dcf0274048825518f53b2e75985730ae23a441bf8e1786be2c36586836587320d92586c593072e0ebc5a941df8452023c7118eb30b22385c1e48e2103be2c3474841df8452000c12a81df1c163b02711c2290006164c1de8eb50462521c0488255192b31ec73a8de303f2397263dcc7b03ea07fc6ee4c7b9bbe082c72a408f845206ec001808f1d6a31ec12a8e2a98f73ad42c983bf045206ec7048003063e381412a81f51c052cfe0dd85910b262cfa1ddc7571469023e7048e13078e31ec1cb8273011e52a470243978b260eec6fe839698f7384c2b985711c0e0dfc13683ba845306ec11485930b220b3459fc0e11bfd08a60dd8737000616442c9869b04522ce416480e11c22387439e8e1b04c609647018e07050e0a0c7098e0507ae3834108820f1e4a3b1259cc7370eaa1d64a5f42298b1e2cfa0ddc58f045206ec59c82cb167d31e62c88593141e2d0c0638cbc967f1d5c3aa8cca967306ec3ac8e208efb32540638a04837706ec3be8ef10452164459f8e9705120a047888e7f23fa2ce259fcb3f1de12d2e31c865e967f096459cc73d1e1d1df611481bb0b221df4148828514020b2c34d8f051d46096439e8f269403164c1cc83a5075e0eac5a98dfd16951df611481bb0b262cfc6fe877d072f280459e8397167128061cd83ad18f11df62c882c90efa0eb463d80c714011df62c785930ef92cfe2c7859306ca0eec1648a03074e1df63ab8b4086cb164c1ca839b167509e62c8859305920b2c501869b074e2cfc5a186851e0a0d7c75142298376)) (q (ReplayFast.packedGroup 6 0xcc42b7852f05023a4c1028e9c8adf38240458b0c8a5f15c43a3852f0a42483422385a71d123854741856f1d01169e2c88b36838b000c12a859d03aa164474b8ef1038a399c2d3828905023c4473f8b378c1207bc34f800f1bf1169e2c8859318362c8406389f1059e1a6c2d341c580062cdc787863b011a09542ce85910b2607142ef8c1318362c8411680c70fa627c43c282cf2996169e2d38c209827000c12a859d0b220a241408f111cfe1a6c30486d10d3e0cc493d87d106a22c3259bd4c5166e0a2478841d58006075432293ba966f53147888591183611ec3428f0b0db230820eac1d50ae21d1c59b85a31826384460a829105163c14a548e7c9827168c59b81d51826386c612829105163c9ca548e88984b15c43a38c159c4a08a2609c5a303aa2cdc59185710e8e000c1298c130e7a08a2609cc131c0627cc3408e05051a3872609c29105161a0473889f31d1508a62c98229168e37f41d38c90966f15c43a381d500063bc4787873d166e094c34085a31cce3c4470989f31a4e39fa59bc5910b2630946318b370d1a032c7888e13164b192c6214b238006164c5918b2118260e9c6fe8c149647000c2c983af164637f45924b238b262c841d58b229c1b16442c980c516fb03245be45a38b22164ca6041d58006025c9ec868104aa07541eb859d05a60b4408686dd1bde38320eac09727b215c43a380030472170c2d981c124b20dbc29081d50e1250f490a85a29c4737343ab8dd28b4707040018571012e49649ec823906de1d1c2d985c306164a34186425584aa168a70bc09727b138367218e4f04a638ba6f3c1c303820e0263ccc791d2a09247804c79848e094c75046518ca2173a5cfce391c860934717486b80a248922d2c1b710d5095670682550b4a000c63c8109173d376e6f68e6503f239f263cc5a50786000c1684b9f9c62376c63c82071bde393212ace0d0b4a000c1e18de705a2042470b85731c5e376c1098e4d0c0e07b418f8b9f04a9388617583be872f04249db40b5816a38e212cc39704b138662dd82389bc715cc2b885931bc60df270bcde7000615cc2b8804105ee48541c085b3277538362c78dce9bcf164c1e183bd1bcd382e7808eb1049e3992704ce091c1639ac0fb8e849c1708141088e549c1339e477181fb1cc1381e02094549bf316cc90a4df3812e08d26f7c5ed1bd3010490a4de3863e0efa6eec31f1bab181c0f642e98dda0ba26e7c75f0eca30226cec181262535f62a6940698f717b45f7c03b24292c368998e611bd2084c77146718b7619ea1cbc3971be6082c7354397841a0e5a05ace2f03ea083471880b51c9915be2c8856f0b1e125c23084771b3a36ac2508d7c8b4f1a1478844eb89d6169c72e820f1bc5169e10a82091bb913ae7568e61041637a21c5c44301050bce3ae89a284e71d5c6b4426d92de1d5c4b242599cba378c1098eba84ab1d646eb41d183a23ab472e81f71ce907460e88e55041239e20e8c1fd03ea398205ac6070123015c0f9408f8c7608b201cc5df039d000e00185730ae200e404880b503a2096417b808f03da07ac179860700ae38849f2825b0701023e0488259060a074405a808f000615c43a2825503b238c212cc1d1016a00e414b800304b2490c13d827304da0bcc73c8e8b1ce6085ca538e8485e709ec3e8948884b302d42c983bf00720a5c1f041d1816a024404785730ae207449f2825905fe0e0412e874707b50966047825883a3000c0478039012202d40e882970ae615c492194b704520df41bf82ff04ba1d220e8c30504b102d60018039016a0d440e88e3f042e085476742598ae21d141ed41d1800600e405a83511c2d044e2c793e314e502d60018039016a0a5c12c85a71ced02d612c80b5062a02440e981d1037a00e414b808f000608fc2c98e77161a0ef475a867106b608c411994a907161fdc3f2811303d213ac37482f305ca1c0c6ea8ed8822707bc2df86070052044c1718ec9042e3b52586c5310a6637f419981df05de3b8410b82151e1a37bc93d8f1884b302d404885730ae20bdc18f837d1b9d02d605a85310a660cdc19a86711d6902d6048808f0ae214c429982f7060a0ce475a825d0e92375a048c039052e000c7158e0b016a3c5c12c8351012207d45f783d30b1e2802048c00300720a5c715825906a202d463d8f171c16163c745809107a6280664c875d1939024613e82711c0a0244739425980063c2401c40b5816a07b40f5860700ae096473583978432377212cc20d04163b1205ac2971c560d4418f8dfd03be399c106820b140100e605a8b0d1bf23ad401c82571d5900e605a8df91d6a096c70380b51bf23ad41cb85330a622c343388335295207042c983bd046608c41ad8315011e000c11f8e2b06160c3472f8e7104b239bc7048e0d0b7e181c0f491331cd600e443d802910d2044c3d282e29c1b07bc27580570bd244ca704c7031bad381e58680b51bf23ad400181c504ae38aa6fcc397161a02d400185310a6637f46fc833703be3b847338211041e28067868e531bdd0e5e58680b50006164c1df8df91c0e38241e48a01072d382676f8e6503ee08441078ec51cf9381e7708e6703ee084410792229bf3098458680b500063ac4715825b1d952c3605a8e39011e16442b88b0d0d361b343a38dd78b1e375c3af87651ba1375e2c78d6b0eba) (ReplayFast.packedGroup 6 0x19da564c38715913f1e34680c928313dde04b80bc9ed718949b94f2b874e0ebc6454edfa41e3b7a793c5ef0e113c9678c8c0a9e431eac3cf8e749e334f3473a4f178ca64e82789c2cb0dc53c462be819a9e1f0e8c6ce4cd799ce01b450f4a1599ae01b450a4f0d83120552785c0c5053a03da784c18723ae06bc04981169de347cc12a844a9ddb04d49634ee98aba00dc1ec833702123b9e02b80829dc7124424a840f09d93b864f5806d17cd3b7e3cc850e9db31d1c13292c49dab06f41854ecf895a2912747c5571d1d3b2e8f8932086d7088c1b54ec98c2a185c4f04ec58d125062760c00f0022036a75fc2a9055e0cc275dc455018e067c9ae848085630adc15883309c13154c7044eb58aa61432759d0df18ee44ea756d1612386091c87f4ea9a0163fac1238ff6815f0fa4279853a814f029c05780289d4b49e42f386709d472e742ab92451d1d3a862d985bb0c61047e0a5811e9d3b147c29681789d3714949c74e99838606fc19a4e97a056467c27e91a89d2b014c01b80829d2706240e182f50b9247c2748c4b70966127452c442b89de162441d42ed85da10aa378c31306161bc417a4e8f826e4aaa745d35727113a260cd812f24e53a160c68e83827e066a740c559098e168273fc4cd0b42148c293848f0afa06aa280c5890a01045e0ab8117005139e60df8f189cef0d14a374e758aa24b0a739c541251d39c62a092a09cdf35cca3a4e6b894e51da63bc24118ed399e21093ea9cc305249d74e5f8aa24cea283c5f50a0d3976301916c9cb31544a0741cb813a08d20dac1b5039539560a692b48a17154c2854e518e5e4b22727c4930922105ca234e4589e24902245c581013e122a44ac4551129225e22a858d112d38d6189830b0de21c22428c4b508d621449d84e31832606aa715c06d278d38961f38e09827e142a570cae10b3e04341f04ae1a5d237f470580b3124a0f9c1f585c50b9217341f485bf0b6e0f84084810d28b251442258ae11c4a21dc4ca8977133638244d44e25930e1d744c14925826a4b6a48fc919124a262432c89aa9233246432a865b123d24664c28657123138761f383eb262d386e2a985089c070fac2e283e90b7e13347014e1587ce0fa42df85b70ab2137431684469a4f349c7b582070426430a709c7350b01382e09f870727113826a03898c9c0b47348be86a9239d380e34b848c9bff1a5c24a4dfd8b8a16dc8ee4de187c21b642cf4ddf8afe1d1a6ebc6850d1a24e2693cfc7225a07e487e4b2389be01f243ad44d164621d485f820b1eed213e035884e9a1715fc0cd4c9586e61602644c4b1274131e6a36826898c70fac2798b0e984b1cbc2c04c15874e4e32609c4c5173d26064c0849b095a25ca4c0c981094225c25cfc3e707d64f425cec55728cd214640c885080fb0f9c1f4807d0aba11220efc76503bd2ce6337874a964751347cb90dd03f2443a43bc76110ed2c469e981a0961f1cbc0c68580961b385c1c04a03874624d243bc5cf0eb6267a3f1c95d07de258237ac24f0492459c8a1845b812e21da067c0cf08b6123a2d3c4cd0b3d14c62648b9c8a0f141c20244eb8c06191c2e7425984b2306c06289f884b3032c06389f083a30c0c0cd40b5800602d41988009173d02d60048259038a07441a880b519290966004853104b2181c0e284eb0b470d440f6453180ae0714298835103d514c60048e2a880f003c00c80bc87b7382c1ed824d04a63afa1edce5d04a239ba12ac0430be2101a0e2c009000609542ce81c507b63ac472e824704a63a4470b8ebe87b7000c12a859d038a0f6c732824304a2396470b8e6e87b7002400182550b3a071412682411c16385c74a42ff946a3534177c4b11a8108a64b281df8eba25b20eacd5f0eba358a0e2c003008248542f985710e8e17dc70f8dd683772f6c5ea86f917b9044e685875d1a1d002600181130ae615c40ea839106fe077ca5b83510fc600240df85310a660ccc1778b23162206ec37a81c51d2639641078c790422378474e927b0bce3c620e2c5730ae20e441bf8b11050a0714114805703de181c17f835f0212280a17fcedf1dfa08447324229961a08a41238ded041e3b7a114c5911cca39c4125835f1cde322436b8685191906ee08985730ae207541c8837f0006077ca5b83510fc6002429885330666169c17f8b0f008248542f987491c3e08a2004c009162206ec62087b70b62485458641bb8b22164c007801101c9044e08985a31bfd044e0dd81d500060f6c0898ddf1671044e1ed81bb03aa000c2c885710d36531463c874718263a5474b8ea10e7a3ad470682cf0225304e1408c13049639f42d38e649827531474485a71cdd2ce67518f05048e092c7388e071e4d0f6e2c783db166f15bc590cccd127f1d6c665456f8eba1d8466843db84aa0f6a297c93f1282173a1edc58f07b60b3c50043db8b22163c2c983db0eba2d0450680c719750f6e2c88593197e2d140638a10838b15c4a6287471c4a0f6a0ddc1d504aa000c2c8858f0b2616740e283d70376306c5908c1f018e27c41678761184106ee05f85910a5e15bc14481bb1d262cdc74e87210d1a318259bc607166e07bc1988e5900ae083c6f0456f9d460a04745856f166e39c459c8330966f181c2f69215001e07ba2b7cee90b22164c790872118c2032c59a452f8b221a6ca6286d30da2)))) (q (q (q (ReplayFast.packedGroup 6 0x3d3a9e9c0c726fa4f4aa8ecf450d8a3d4a9a7d34f0a01546e09b92d6aa3310442265517804a005c05e55158046005405e45f58bea4dc2a89c45909290ade15b82b50572326a15bca0f056e2812a6dd4db0ec61d946e655118ebe1d746b354dba9b635a2a87cb870eb62e12a85d50b0ee61da4607550d97161db45c7550b981a1db460855098eae2e3aa83c7671a5d54165c287671711540e5c78b870eda2e2aa7fd4ff19f5540604e823ca9ff1da43b38cf6a9fb1dcc5c654fba9ce53e660687611811539e3ae875b180d5296a5294e6a9ef0fbc23254f5a59a1212400c5d70b4a0fd440087c0a9e740dc120905ca60f014c040801101bd3086383930693e31d6c4f88c20a9e304d4a1154ef830e3a0a4f8d3d713e153b69de8c1e8c9b193411d4133a846053409994e8961b063458653b38b26061c9d952f386aa4bcaa75c57f03124afaa74c18726d606aa14ac1d90529105e2468491082e036a86ad0d521ca080485d54e7a06640d410b903ca94f061c0d754a5a94a0834104908aa94b41e4108906e86371c3c18d4e7f8c9a08da715cba106964dfa60ec4bd1c5515ae25d94a68ac7035473f40e38ad6158c07181a6834b212c0d24c1b884e0fd260cc24b0371305e1b7869c93e3154460c807913e24a4c2cc8553182e4f6c60e83ef18361624036931c8c9f193c11c53b5a76a0c3aa4fd2b325314f860c680ab01764f8228acc13294906960d281a30a2a527a9becba106964df29f6c76d16094f369e687ac9d2706347494e778a9a39da925c53f27d914062a085009d2b03f474a4cd98c9e3362924c32506de4924925823c883b153c20e52bb8a9e4aea23fc49908fd50fe387943e826302b4098482d8a8220b298ec4992639512e3b68cd4982b1db469a47a7874e060406384a9182a1e9ca2540c38a8e030aa71c5190ea1030e25d80c729c5030606080c2a9cb031c0628cbea9c7102ca2554e1895253224f3c9e700da2f8aa6fc9ed00da2fa2a6eccd10d0a32faa6dc7611ad953663b087571add535e537876d14e553563ab8b08a9a70d0c44654d18eae2c1aa67c7570ec2374aa66c5870b06372a0b3c06b299901a6034812502cd53361a1816ca997007c01283e901b6123aa64cba10696031c996c1a50346146c99654c7828a069299ac0432669530e31494c2a98b0104a2654c38c4e173a9d9c4f32765530615780f6a76b4ed41855157a386455c1229178a97f19b426984769dab070c76a47978f2e2012a5dc2af056a0cc24edc59113b552e60658a5ea96f021c3198874a963200442f537d818e4df2a57c0e920013c360978f0ca6fb4df428d8484a953031471553ab83024eaaa53c06d01f152963368457098a479ca39929b26a24c3aa25c7ad0696208c425944b090152860658ff0a70316149c0549f8ac2165a9bfc0c726fd4eae06293aa9fef1c1c09f8ff70e955276313844aa57f14b40a792bea92f105429d437b86f6069aa47c5f12465379e0c68de690df1d745eb450784924172023c0470a0d1fe63fc886e8ffb1ff43e341e583fe0792765c0ad1d954a060e181c106f12e46205849908590ea60a483a917211e060a483a9250207643c047ff82d61ffc97e53fb8946102c06593faa917171c33c53fb87461a249fd419f828a478c0cf548986a20f82696c0530051346e68d8d2d1a4552165338a4907de29526fcc041012e096c6fc82389d7f2a1c07c4cc19982031c50942b1854603e2154c2a91d7e0ac44f5548384620e02a40c181182951de04a845ca8eb017406d538987de4e24900c499240151c6a388d790c362fc2a38c6170c2a2f7aa37c4c3266e48a28f9c4d723e54f461f693d0a7134e24a2a546787de51529f9c45527e551765e286171a2d51562a1858909fd4cce3899332a80f031c22a9406a89b096c7bb5447847e4d2aa07c7050e06173a9e3c4cb0b35206e25b881b278d501e0d2935d27e54ffe327845c8ef7127c8f640c381861dea9f9c49f09014fae25884552745493e1f4924ea7c712c407d481b81ee1e5440d53d98f1a03e29e9c78d01ed4f46090850aa79b03143c98e2a9a5b0fbc69653c7896e196423453b788aa031c24f8ebb033e145c41d87a89e773cec0be53af88aa10aa71ac3130bde38d2710c3811c420dfa9c7c4330c613b1624e80cb1d894e3624e80cb034e4d747625389904620c2421c82310854e0e30581f2a6e716dc2df862ca25743ec8cd81f722554d5e2df85c90e2a02ba709c5c90b8a0fac709533b8b6e16fc3154dff8b7e0fa42e283eb1bfd4c861e083dca62f01bc258861b1ce54b6e2dc85c10c594b262d893f2a58f003c05e52c381264aae02980daa54b2a4c03789be809301249c152a187de428a420c83910810ffe9a883fea51f00640c59320a4e716cc2dd862c9d17048437b8e8aa4c3110c319525da8ba0c3292cc09301b5491e2d985b50e693fde287920f1fee4dc2922c5b90b8e19ea921c1eb03da018430552418332160266cc0a3047911ae2da93fe88cf119c2af846a875b0e9c1d68cd8a44b01ac7a9521188724842911c2cb07c147f63778734a3e7133422e51dd818e12028e7c05300fd47362d985c30e1145b62fb913b84c237a2899d19b21ce084c7d3512d84ae3dda87fc5f5008648ca7f5cfeb1e4d3b7e1828edea1fb099433e50c38a4216027fbc5ef0be2143a7f5c5b50b86) (ReplayFast.packedGroup 6 0x302a2ebc5d7183531de63b84af093232f263bcca7093a328260fd15122460a048044b2183c6524c30f4a9b87360514a034a67a0ae41c4123903294cb19bc9bb43fb87f611da530c4ad2761295e3ab8a6a852b0a8414a414f829e4db21ecc2eb076247e41bc830d13e60f62519c01d0046037a4f8c14d187d24fe51c8d6d054e3272449ccd1054629ba156c76b13510aa6154859d055a2f6415989de855b0aac1568a369117186452347f3a8ee160204dc09b030e03720a5c14b257d1f363e68c1e82d3153c0b447cda5c62a6c4f88c228a0b14148a98c772261141686b90f3048a43221b4c15106ae4bb477685251dd10d16aa492d680f701ec666432f80d615148f18d9c80f701ec55b83450f9a0f5c3ad8ccb05960b3c5d88c1f141a38fc8448e3d00d63d24a95817d20b6091c8b69034826f0484a11407b80f653c45a0407b87ae04dc5d8861b194a24d449981350aba05dc0bc819b00f60c6629994ea826f0cbc63f870d02920d143e686f707ae0e4449a8933026e330c2a1872311121f9c18c82dd026a45b418541378aae04dc96b8b9d252e05dc0bc93e5007a53aa197c3450f9a1bdc385832f0e46150c9798cc2865f1d6c6658753199e05441eb832f194a1574975432f911618941658505141a1f3437b854d262a0da41978cc2868b0d145068505859e24fa1a2c721068906460c881aa868b28cc5d8834f068a2adc63f813506d30ec4645872907221c2c60f80e705aa295c3a8868307ae1f341da8b41262a330c3a98ccf0e0a14140c08151176224d4499830b02ee3a6c0bc83250a4615746528011046a4aac53083690c1e1fcc987880f2536224c6584a618db61b5c2498cbb018e1294754900704a63fa252bc3d70f9a1bdc1da8b410762322c98a8cc30a861d4c66787050a0a0604394815100122ec4073889d113e1fc4312880f065e05dc74d8e9d02f20da421985230aba1b446528011172a4aac2498cba865f048419793ef19610da60a88391061605dc0bc82dd064a15741b4836d0022092c895803727cd1416184850494670b2c49f47cd8f9a333451982cb04c6332c3a58a418ece333a519c3d714ae333460f8a3321161c6c8474a3394ae33345198a4094af1f3452b82cb04c6332c3a58a6094af37bc3e64a4d87660ed417a47cd949a1f3452b8a65183d1f3652687cd199a29063908a408f9b0f5c18687cd149a2ec459081f714ce44a2590ca4d21ee299e38e8ccc94c7083c10190bc94c31d546674a4d87ae422453183d7061a299460f873b199e299c530874b0dae24d44998a4c94cf1c6c6664a61a1ca091c129914514c2466a531c3d7061a43a45318a6585962c82531cc1f048e094c8a4919d14c30dbc43c4a5794663332526d3c90e8a4c3c8ef82d4946728cc5268c7e94670ec46458a330afe4a6455b834f176129361a28bb094831c748df4a33870e1d14667482da8f61d2a348c3ef105914161f0817705962fba199c691272d0cbe0908935126619b494e929b26461d2c64587250af61bbc396930f0dee0c1c1808ccd0e16150c5d8833309a652fca6186dd07da1a0c3048505105622643a8839107420cbc63f43338a861bdc2778121194a011c30d91e708ee32ec24b84d9081628340378b952692202c406881102862e84312888f0a0639dc2af8c7f23ba1c4c19983b51681288e13b868e942f05347184a0b881615449a4883d0e421e2496549d181a23b2a4dfca651446551c5199555137e1544aab839107620ecc5058a170e1627440a3955314ce1d6c3ae8a6314c216649aa8a41149a038c9ed8a56aaaf2994aa38a3314460f743a992e114cd555696c8a22aa970ecc1ee55498e5e4ddc95783011619288eaa58a612526551c519954b14c2554c5338a6514461564520954913a24a7c2cf8a17092e1ca43ad8a6327b64d5452b8a4d287e282aaa4d54b14c2167caa4955514995526aa9954914cd5556aa58a610ab229949718a232aaa295c265875b14c555564df81451482154438583a701c6282aaa9c75314c955460cd954f82763c221b5c727070e0daa071c40b0196038c23f554d8e5e0634aa75549aa9a5524531554f88de4ddaaa6d35514c2552e3ae8a64aa931d6c532535589aa4d52aa3c75f14c9536619d83e08ca313cc27a85750aee1942916c5e124594a96a6c8d670eaa35aa56fcadf13cf279c038806b14812b7e9528ade880b17ac202554588c210941fa41b9a42606e2aa1c55b0b41550611f867aa45b13f4926922d0e0154fe27e924d245a1bf2a9ec31d03d954ee03181eeaa7316cc34b44c18d4e11ec26044338db610cc31952358dda045491a55378a4e0c84a9b55118e721bea1b3d05f21220d741b3905ca9b7536c3ad9510a0bf0d741b0905eaa6f07c40f980610a75168e30385a2a4f31b5c93c525f976a2ec43b48bb6878b0f140e643bfa4be0efa177c2ef146954d62779348802300640088082aa6741c40fa9048aa632e1c3a98b88aa5f2c0c3a98b00a9ab1d74a6a552d8eba1d4c536552b8032004403f4b4b8d522d2a3e3c6a71695049e08a81268bc710fc31942e78dda0b9a116c5e300620732003c7c70fa6078c003822caa534b849744169867e05a2965c54f25954a1e2c284b5250d548ea918480aa4f1d54606552580a650eaa91c81f29ef2054a7b5521820a063e0c781aaaa3f117c27c83ef2722)) (q (ReplayFast.packedGroup 6 0x26c453b8b2f165a051c03895349363021c198814913622a944f38c5b1bb24d224d8cc5113622a8c5cd936498a313bc03893492a3e3142619ca9f1866311c4fa8b2923f3051c8f1c3a1065d4776a11813b29d141ae2cf8497252614f49b192e326f20cc42f192ff20d6130c80b84ef20b61c343ad8aa918be051c0389348a0d74d8c19892ff26f24e4480b905b254241863ad8c54a0b71d6c62550178eb63192747c3ef1f7e042c0434cfd87de3efa5ccc4b51731216e1a8885a910f2a9c4fd87cd028a3c849d648858eba2cc242dc85b0ebe167242dc85b06a62aaa42dc85b06a21674198833b0a1e319c2a28885166a051467e8c370726022419787ab13fe1e7c0b68071189a47ec4434cfd85d61cbc5869376910b0d442ce815f1246248419889d113fe52ec0358887030e056419891d7187e066c9b18885063e0b44983830319f9221694993db0b3e4d8c2f191ff010e3d4a441c0c726fa4f6242dc85b06a2167243ed28902d5219624b859e90c701ac0cfc181033d216e3ac875f18e920163ae8c3690031d7461847e18eba246a3c1c78318da1d8463847838eb61d7463546fd910e167237dc06d269d188e2c285968c3b01e44ff45f98c7e1b3433d45ab882e03822d2cc9b0eca332a283cbb7174e1dc45d8445188e24842008c5eb26e1001600880050496141c329823f237e483484943f98a760c8c9c142e78bfe1884a499202824f081c2ff8427005e177440085a50cb25252008c6530a0e46fc02080050496091483885dd047e37bc8b69097213a004480c803305ce422417b90810dda049c20c871b2a7d049e38d86ed006613f42ee83f90dfa109c4428f4b0f060424093815f010d0b9e84e84fd0e3e0fe420c84271e96042417343f980661774380922d2a7e201c32b85ab10ca1872173d09d0e3e020c04380571d1e41241028c028023092c122907122da427411f8041242a16c46f7909706060bf48449081002210642138f4b021204d404340118dda1c7c12580111e960b9c35b8623040a3c6c82442e78dda1c7c2ee885f10b65442008c71f0bba00bc10d801107ea196c32c86fb0fc2188a008c805100e220c43286fb0cae188a002c507047e40c400884190bf24184002905b20ba094482b83f90606405a002c5072062004420c85f920c217748ee906b047e41740208def04a21cfc90a906520ae16c438f83f9202e0bf482c86ed0df621f4442922b0f4a201c228904110c60fd4002802f05ce3d0c18a809090c7141c8188011083217e483085dd23ba41ac11f8def20ca1c7c82e873f0082094482b83f9202e0bf482c86ed0df6220c431845f08c219648318623021a086c05e8f43026a54aa1fccdef20ca00cc1fc51dd847e17dc6f44701806649322fcc507206204ae11f920c8023141c818823f002237bc832401180223d0c2839031047e48348308653084e04ac184906b0606417482d873f04361d2c5f5412b80223d0c2839031047e48348308427005e04ac80b83f9a41a41842ee916d20d613f492688051106417439f87010dfe1c7c376905b05ee4162008c0110257415c128905c8023141c818823f00762fbc2fb85f920d641840848011010e02f40af813508be405c1fc803309fa04aa174c05502e201fa08ac11505d146fe818903f049640da201c0430806483c9195067a0ce141e1298506a0cf419c1239098a33b1b5c93a4b218bfe2c828cdd0ad084e42928a4d0b5271642b2847d149211e1c8485851498e3a1c6c845512b8b8619fa533cff70f2f44ac533824329e504ae3cb812aa28b1064040512b9fee415c81890e9849a4172851c67d0cf61cb404a4ff7847e381c7f4cfe91fee419c12190989fef0944122905c9fd3415c83d824b20e13a8e27e8033246939de068931e9c633a8c2004cff903e1ea49964cfda08640cc0fc8f4499ef00dc0404c8199021402678c06d094a03ca676d2710a7533a620584a509091f5e3eb882699c73abc39f8ec299c31cac9a6450f8e0e04fc2878ff708ea1d2a66dc13525b24a64a4f81770afe062438280370e8e1bc41339214998719d49bb4c8190562e8490041a38a9a1be49ee40cd818a0ebc0d14075829a0334a908074977b4eac25a9384928f251c670875f19f91176324845c957f0fbc32d90a4943705141a4832e928f33f44a3875d19ed251e55f8a1b23f633f4671894719fe50049bc8ce907fe33c41f78bbd0c66186c8514abf957e045c1e08947068a33fa617c29729b12afe67e8cc3157e039c3ae8cf70b1e167c949936307be147c292852719c601b45de8433010e252630d8f52928f1d4c67e4117822e38c467b4117830e330c55f8947129233f43858fe919b61ca473b8ce9017620746178ce3284602ccaa880b90156286c1c8811700da320461f829d044602fc87488a1197633b43a850e9903a338c3c987d501ea0a4c2528ced8d0651bc6764e779cee3ba48eb4e77a6c632041c88949128e3fa466d872919fa1c2c6718e7708fe286c2b18cec9fd3061c1d995509cef061c0cd8ce31cee3ba629392929cef04846618abf00da12c467e85510e16251c4a492b5187e475c66d83910e52320423f8ced01ae03640a08cf107de14047398831102210b438d87210a361072661ccc31c631d7467e4cc3a5c633da65dc3a50d1a1ca43a84c8b89121a6a21bc53b086e05ea60dc7610eaa) (ReplayFast.packedGroup 6 0xe4405f82970e1e2ca43e64c1d892e16542b184d718c2315c3e6943f253e30c230ec3450b32313430e83450b2a21fc2ce87cd27ae315c2588c1d0a4e4ad461b8729253e4f6c618943f18c130769498344966b1c3c1d5847e96531a1c07a875111321e32553c40b0d0a031c9e193a68f070d143c1859909963112543c68d0f9921fe1a28b3510fe4de463348838a9e4ae243fc345150e31c49718aab13ea05142a29363092e313443f8c5709ae130c4ff8c6100da4d9434286c5110521fe5438c710eaa31d41a287630b3a4b8c949851f26c63134555858f0b2a04cc22f935b07ba30dc1c88181154e27fc43f87cc954f0d149718aab028a16542d38c61271a1f3254ec40b15352a1e54389ff068a4b8c9498aab0b324f6c2cf853d27ae3134630849718ae01b420593eb07de4ca2543c079068929de06384a50816051499792ca93f703847ec487f828a031443f81a693eb167c1a248018a9e01b49b24783868a312c7408c5e8dfb2ccc2cc8b2885db15041f7849908160bb21a2c6fd18de0d144fd8133258a29dc3c1880125d227d253bc31514ed27ee4fd8a7798de0d140998cda93f71bf453b89fb0f0604cc9744a77868a31bc09980e707c21e0c4fad2ed25323bb4004851f0afe00dc94d934a834b4144108902e8187031c06194e10349221e0a394d2868b31bc1a286fc910b160c9454345868a04cc4428aa7028e1e0c97489fb06621f34636806b29a61fbc3d18e5e910b1e0c0998345062a4ba41988a77277a0d0c0ec93cf00d620167a48eb9208d0d1654e8345253e22121a2c345100921fe5438c1c900b31b43c1813307c20b3c4438330868b0d14402875d0f06319c43f8e51186d21fe53b875d26ea0d2c425813325d227fc9438c21277d20163c18133184e160c29f8a7707c24ba49de8c2b0dee201409992e907c2160c29f887f1e1e125c3d48625249613fc09083ed033615fc0c5929b0e8e4f9c9df86d7006e2ef4256844b13e930ae099874b0cda1b5c9df908f186e2ef44ff4c2787620f721a2c345033a04cc99045d7a80a20820aec02f0bad02be00f802702ba02ba611d119041a442a598ca631ee52a9609a8ed4953f44347fd8281226126c61f7931c924340bc10690509237082c817488da20244341b0910890b70c7c3e8482d82ae30fa3f0c54b02cf051c0b347af85f620b21d4c14729a61ebc9d64133866226c40998c6d07522cc4490861718d62a943f083df059e0d5c44347e1936231bc42d83a9078230ac95743a9866226c442d8133185a1f344908c6d0c2e31ac30d8c490e322a94308833b075227ec16784df0dca1a0c1d583df076630d43948751113e1fac446814706ae2a9a1d4c33102661f3415080e71362216c61681d9124231b430b8c6b0c36312438d891d12362a943088c6f284600fc78483d718564cac88891dd00c207aa099c9b110b60cc419d8a9d0eba1c3c61389ff18460ea40998b3487530ea43d78e60826726c4637875d184e27fc54f87e110b62a743c18331284600fc7848c2b0e9619b49df81330b0a2e6453b4c27953e26c43f0885b0f0631bc552952913a20f04a304aa593621bf2490c9b10dfa26c4490891d153f1d744914921984e26c43f0885b153a24841988aa50f9a2a7c0ec8c33213e0f5c6148c2b255e1d2c3a28c3527ca0f04334866d10f215dc395930f189e516c37287d1224644541b09106986730cc36a86db0e9630ac1ef4c339baa1f34636870b186630ac8254c33a7921d2c3a287430cda1c942bd872b261e314ca619473189211fc62e4aa5984e26c43f0885b153a24841988aa5255e1d2c3a287430cd219b42bb85710e4a15ec395930f277e30cc1c883d707824ef40ec8c470daa530ca39875d0e1e318423f8c4c988f311c627c6cb2506477429385370a72490c3074c478dca1f448284c338e8a15fc0cd803f0e9619a4987857b0cda0cc4a3083df1e1202f436c86d729da221400c809328e607640f582591fdd2a9661389b110b62a744908c2b07be0c1c0cd857f29da1d1c1d58aa498570c1c614d2d728460f02613c9b118dd24864d88782910b221459a47e18fc224825cdc4c9272d2a9636b909e953f0eac3e64a9d900230b253bd3c1154d279e2f487090b7a18c24d8c85b06624b8c94993630b3e279c4d885e323fe29dca008087153e2a74554876715592a7e5558a9da6163d4a53bd379153e4d8c54e91ff0b3e4b8c198939114ee2cbc3b38aab154a315a597c33115523154552c0711d1d2a7e6338c690ece319254ecc4d189e1d9c6254a77a54231624d8c59f092e4a4c29e852726c64b8c9bc833127ae01e49ed808723ba26c454e8c2b184e30a4985951e93630cc453b8c67188e2cbc38689b094ef021c19884ef154a1c345cd8a9f136229da5cdc70d0662051c9858b9b18661d4c6274c338e1a0cc44d8c61b13612e6e5948b2d0c364d22552caab189a315c038951e93cf216c97192930a4e167c9b1937906620cec97089e718622aac6338c37028e2a9403c93d713fe47748f18b34954b319c2778c4d06622aac03881470a7a178c8ff8aa527224a8462b4aa5892e130c630870f2691279e971937925c24d8c42d89e718562a943ad8946954b0cc46138a9d00e201e49eb80872a3e30a24f3c59f092e4a4c29e852726c64b8c9bc833106761c34835807927ae4f6c8ee8c330c36))) (q (q (ReplayFast.packedGroup 6 0x25b2478c181028a3aea241c0c90905045e94f811691b3424482f9082910b031c39484ab110922e603a83de915745dc1b091648f5f05343d748a986160c3c8b683e0912f11540c088db115610ac3d49480912305149db48858f6222943d688230d0a0e9ca7184848f5f009400f87ae8c47126c311485380da0df2400c3e707d611da3ffc7ff12be1d7c4c747ff8ffe20044c88853131620de2c78c628fff20dc3ff8943129e0e844c7885313164b8c46c8551068e005c012801f2526167c293887d11e20604948875b024226340cd807927ce377a43ecc3f020250ea3ffc7ff1316214e3ae898e8fff4b8c1a887ff106f2644400c753131d1ffe94f88f111b2005c012801f15c24d8c45c80dd12e60204497806d018a3cb23e6c5bf003e07ba3d7c0df187d1d0e83391be8e0317242e685b70b8a16fc43b407d892e01f44c045af8aee15c429d456f8c72177c32e920b28fd158e7fa87211fe114263a1850907ce173a28ec145100109e62ea84270e0101ee20583ef112d01d603a807b04f20b86665875d19a109e63b0875b199a01d69b1827900ea01ec3ad8ca684f301d49b18ca884b31d54668413788aa20fc12c40d98986167a03ac51d09de01ec03a83b501b2251c507870f19a24b8c55c859f028e01b41a38497026e32cc2618a0b197904de0368137035103661da875b19061c3c13c87290a3a1504277937900f60e4497192931576149c2cf814701b2130ca6e8891197d03663ad8075157624ec49e854108320ed41708187187e477405480d91d1114769bc807b198a1d6c6634279876601ec646875b191d06a62a0887d0a0101ee03d93db030e01ec0d48ee9035506a603d88650a3a01d40d480bf00f64b8c19d937927ae16641da929323ba066c13c853d25be048459c85af0ac6089c50987531421158e2b1856f18fa328c65c8baf028e186c3ff456f8ade0df4739861b17591e0e7a18f4706c23d2a2d7ccb50ea632da2b7c7531955158e6548cc7197e15041be451d80f64f5c03a92930a4e488c8ee43e381264b1ca1d437d88160fbc22a8b912602120213ccaaf15622ad4559858908aa102ca914227844e2a140368ba8844f01ac0378aae83bb3d5439c8f5880f70ecc13c807b03b7053461f813506ae3bb4429855d1d2904e609c92f080f701ec0bdc17b199a1d4c667407b80ea0ecc0c39423007e076c03d8a0d156e0f8496f82f917622ce43a5806b0f9a21e49f382ab2a563e447c783611efd076ea11812100ea0ed4a77822703b61d7455d41dba956076c37b875d198e22145da41db8e9619b40ed85850b0632ba0edc75d196a2e645da407583ba01d41da81db18fd01d6a0091fb26f2158c03a83b5252601e429e859f092e0b844a38cd1197a33146538cb3028e1c3c277840b07de20dc41a86251016500ca3342e18eb6320c6548cb5197e331c0a3870f081647dc277851c80eb077403a8ab700f22aec3ad8ab883bb076c0ee42df860a4bdc90a41db8162076a0eec3b5044d01d60ee807484f34fd464741dd8ade0b3c962407580ea01ec962407583ba0d5c0a683b50b26156c9ab8074844f1d74641417b8eae09e203ac14d0ab605ec03a9542844b3d8c0ff90bc83b7076c4e881dd92761d743ad893300f224da0edc31501a207ac07185b7002e23fc90a83b3124e53c446780270b9229340c394ef1262076c1c3894103362b8418387830e95076e059892d0686009411a892711520f9c1f1837d05be0b843d790bd219243b40ee81db044e08941f983f10b5d1ebe0598343004a08d42e285b70f5e1bd4570867f232d1ebe1eb85050f0724f46fe807906ff1d7449a437da28243848c5824107ae458a0d7c1930e5e0ecc0d783dd06fa0dfc3d794348dfb4a4c29392b48c3b4f34730443383ee45a21ecc58108da4d2a1a2c70319c10cc61f792a884b3204c234413386a20f62071c133068a165430e80e30ebe1d6c2ce89f50f0611e419884d500f24a4c29383e123ba1b4c37e87cd01c20964a064331868a038c30e936320b5038e071834525c6167c19892930a4e106430e87530ebe1d6c2ce843313964f5c9ed89f900da477459680e104b2021c79649cb8c3a1d7c2ce87530eb610cc071834525c6167c1989379083227f480b8c5f00da130c4ff80872a3d0cc630e834515461d6c2658aa881c718741a2859502664b8c19880e315421d4c3af870b0eb62ab42ce89f515520f841ee86d907221f343a3872508fd0cc6432834481c70d1430e854d0b2a04cc19892930a4e2ca42ce87530e161d6c21989fd27ae27dc8ee83dd13960e443e6814501c510ce1a292930a4e149428f859f26f24b8c20c861d0b1e04cc03c9401202e31cc1f083ff086647fc5974b298ebe1872198c61d06622a1e036854d028a4d943908a76866318745438821101e2e541984a87881618741a28595150e1d6c59993d716561f343469200950f0d149498527187e02fc24283450b2a2a1a555c71b273d2a8630e834515562a843ad89f509aa2aa2555d2e3068927de1a2807927ae27da4ffd0610c3b0d14971834526f2319c55585450c3a1d8c638807927b64d8c9eb89ff18c2313462b89b180da21fe2c489b08c3b21fc55583450b3a187463889f52526149c9b18c4d256a30dc3948c1d13fe125c036887f068a4a4c29392b5186e1ca42ca8133253e475c61f83e11862) (ReplayFast.packedGroup 6 0x163c1f584f31849030e30c92fc80fb1d943ab896e80f701ec05980c280f701ec4c380c3004e25543ff807d133e163c2ad814912fa126407288fb029a4a549ab40e581861ffc0138955127a12842e280250b7e007c0ce80e51fb613844d486990d1105265918e1480fb1ffc0138955018601ec49e84a1130e0f9c012801f00fa05240728b9d132e3f649d883ef109625f45d084d4829339540a444a1817e032c50b88fa82931d944b6407b930e009c4aa80c30292267c250897d11c61ffc2a5862310962e8424d802712aa01ec26ac8fb01861ffc012801f127a03940658ec51fb6137c4d444a189423a144cb44a1930e0fbc1f384a1135a391c63144a1914a05264c383e70b8a16dc2c78c63016247ec4d68927124619fc4be8abf132d030e46387ff0b8a00942df801f127a037c34f80c9281901ee2c98c6309ad009e2e285c90b9a16fc2db802700f626a443b87ff004e01ec4d486850b8a16fc34a92e32526156499d897d26f2265c1f38017003e429c85783ef084e261c7ab9401010101ee01387ff09aa01ec3d7814911c6225c4cf854b07ce0fac1d393750696212c311898701662e7ca5f88c7092e030c4be414987ce4b8c4cf84a10292252c1aa8b9d124a265c46385830a7e1e9a0a4d2e3133e06041f3839f02922c445ce89968f5f009c47d87af004e13543ff88e3253e252c49e81470e1e32ec44f87eb29a6244a452c757133d01ee013807b133e135e3ab89ac80f74b8c01388e30ffe009c44b89a900f620744be84a30b1e0d6c2e285c909e616fc34a87351c261a149d9817f11f605148558aa709ae231a03dc027124e265c4d687ff0b8a16dc4c38677135219541f39363267625f403d83ef0d56472a44bc0270ffe21f403c859927ae25cc4be44a1895212844638b2312f9142637c899286d73f3c7e882831fc1009e26a87ff0b9216fc2db8509004e22a444b836b11fe249c9eb80790b3e1c2424b95170596488c1ef833b0c62145c1c888a511b6235445a832f828a0cba46dc40b0c36236c473898911e2232a46dc6f9216122964df88db018e218a28bc907121624240d1891686d7225c3ae89a30e4e009c46e88a90a12060426a835b0ffe280c98987a90f5a1ec43f8882306d6260c22a842b0b1a264c448856d1c4a22f428b8555059e25d424c9201127612021b5c0bb01c60dac49a48978a1222a43ae80270ffe229446e892727ae01e4394889711ad229626a88a9004e0d6c00b85c5004a16fc2db88a511fe167c11e869f11da0b2c36c80e3242a1d0a476c5bf0b6e299c07186310cde1b7a452c5090eba1ffc38593750f62229465d89349153250c01385c90b6e249c9b1933b010a22a438488cd216122a69b188a9119b233430a861b122123364bb8617120d22a626a8027124e14249b1933b010a06743ff8025003e42c44548ae101ba3f7406380cb115d22a684b835b05f64b7c8428ddf06c230e483240858b3e4d8c00b801f0dee1c6c0428f5311521d2c2398dfd09cd22a6429876711ce25fc038891690a7265437c89aa804f135496e88cd0a12067426a87ff0b8a00942df801f01ba1a5401392ef10a6031c6eb8fe0804f0d6c01385c905ea0d5c09a88a891d3031c7f148cda5c614240ce87ff004a007c46680dd10a61d7406383a70e524b8c1f38b9d03020d6c2e28025132623a44c180bb0476247447688ef8ea6268a476c66d000a3f7a474c0c708aa127c2158cfe919b4b7426a48538eba22f2284c50910a64b8c456429983b20a6488048538a1223e442980791159214e42988ad8eba23d2429c8ad119a0f9c2df85b710a6249c9eb859f11da23cc477806d11d218c430d8e8e91fb1d4c47e450991f221f428482f38ea60bca284c4d506b61ffc00b85c5004a16fc2db823d0d3e14244a7946101620b3c03a80e3044648543469155227a0934869498ba29e44dc12690cc929f2e7c00b802527ce3c4ca8b45098b7e171426a869f06b6009411e942310fa1ffc1f3801707d6253c61f94a70a4e01d428493e7131652fca8b82cb07c20c0c134498b802e00949f3874b0b8a0d6c11e942310fa139405d830913031d0c07145098b8a0d6c012823d276616fc2db80b309be02c408680e3044618c42e485cd0b7e16dc36f87410a1244fc14c890d1212242c6be8906929f009400f810101bd21f600f887c91f3007c4a188f910fb4a4c2cf852710f923e63ad88f88d131a247f049438b8a17242e685bf0b6e21dc4a0c75d13351ebe26a92dd0f5d13564a084d491ff47ec429c3e7002e0fa400f855909b6250a3f1c775135513563f1936310a6135447f875f135123fe3b184d490a7135447f894f00f24f5c42992e30ebe238a429c7ff10a61d7c4b9c40b130e231c47d849911e1214e2a787ff2526167c9bc8527092e30fc05f875f130e231c429899692bf19bc071494f92fa25063af84d492771714012823d126a0a2413e905691ff13543af87e383be267a26ac7ff07ce005c2df85b7003e25b4482893b116625044ad80830c62129430d806f1f863efc47f822909aa4de43f1494380fe11224a0c8ff03be16644b248638aa20d3c431493b83be2594482896d07ce005c2df85b7003e4b8c8fd940126f2234c4ad8631010a1f8c30d893780e23efa499c0711ea524c637c8960925f142c1848e1a925b06049fd49278aa6389247fc9690eb6)) (q (ReplayFast.packedGroup 6 0x2012066caa713f20f7408e83b505920b2c06692e314ea2a8458e40cd8c3a27e41ee811d0762033425bc75b1795033630e82cb150a06044ff875b019a1eb44428793149a1d6c5fe8bf325c63a0425b8a9729522fa2526c59f09862ff230ec2cb059227e430e8c070eba2a9208ec9f905920b2c553811d0c3b4b8c54a8aa1181904765538aa313f20f7416482cb150a1d6c08e92e326c6167c24b8b1d152e2fa430e8bbe823b1d6c34392e325264d8c2cf80870a4e2a5c5f48bbf00da3d5c2de87d1191647940d5811d14992ab60368b12955327ac3b089e8954f0b2ca738aa5859653e2551c2cb13fd2a863ad9363010e18cc7708f490e423d4a542c2c9059629964f5875b13d9285e607861517d5282e3ad89ea94070c2c378819b00363a4a4aac0d7104916f62de923e86cb063439783648cab27ac4f1865513dd236646c89eb0966278a46cc4bf096a2fc21b3c8d906ce25541af905893eb27d4607875b182127fe5d9875b176927f67708a94845308a43ab8c0e93f30b2416589f9181a539c16583d7059227e45d98357152a0d444a383ab252615644fb8ee11e9927e61eb875b06a22efc1ab8a9713da2ed434383ab0ec24284604869b1d0227dc5f4806d1e9927de1ab808693eb1d4ca9349cb891a123c34180bf06f61d424d5c18724e24db47444997a81e4c3c3a249938a9e203c3cf93610859264604e80de931f263c07680ef1e59263e7a280eb1fa50d064c78a8b06822a5a4c7c98f17720d1c5ed498f867e0d045df498d8bb2084c8ea46718b6219c24c1c0ff287525fe02d923a87fb0914074826f011e0ff416044219cce108429f8545160125d69f68b0092e70e745a04971a1321ce484e49699f6e1ce47d9495586ce42024a9c213206d2546a7e8b8e929f004c041494d859a038a4a5c2810512449a4a1c2690a0a038a49ecf91040e45ca49dc4c308ae4d4a49ccd6f0ea635b249ac5bb188124ae13e82c091d31d7c474471f9e3a3ca438f8ee484bb097407149298e721972492ce63041a3bea491c73f1e451f9618f8df08f9f1f3c3f28114923f1cfc6f5491da9621882485c73b0bc10c5e0fe8317177100f601e948e921317640fd85ff0c41241e2bc819a91ff106404341e584ee079247ec51f252522c618f8eb884e722c413948fb809a03a403944f3806e13cc27b80931a5923e647c8e6d0496395a47cc253048e3a7a47ac51f218513060758461098123ce3008f150ffa1a3a478c5b12a7123be25d84bf1af123b6278858091c7007c01280da916322c43ae88e291d7150497348e98eb21d8c6e94273916209cc6b848e38ea635aa467c8cf096e12cc52148cf947a12fc6bb48b18eca1d7c3ac8dd08c7b350c2588a36845718f4141822a905306d426a91ae90070dd464a44c1919a1094401882909811c46388925681cb03948c286b7230d131e66080c529710dfe49e84c706fd22be37c9466898f009c9ed84c68e0301b47df44c7804e1c041f483eb0b8a16fc34b848d098e24ac45888af11c6233c036801f002e020449c85b7127a18ac30a8f5291c74b8c380c70112711dfe3bf896912520a9c459477f8efe24e415188be8eff0a9415d88ae839f1dfc0e748db8dae43f246bc5d30bfa21ec9a2862091ab1b4ca0d45398a7254da32fc0350cbd17862f08ea285db162417648d18b0a2e62466c5dd2a89008e0128022811f091404748b786ae2a9222cc0fd25850cce22c83328f5f0fac3d748b59bfe009a458ce03004d22b61308dee9153099c70340a381464ffa327c0a30c9d225e70e802690fb304c013459d85460a742ce4851988216ec621481b8566206a37ac2530de920de2c2885080d31514034402380464a3a3ffc58926351ebea6580268f4f04fc76f4699a59a33a2344c3cd2479071e2ec80312872071a32fc5e5284e06d228bc4b1097a197a284c3b900ea0f0226bc04304aa11d4a2193a489ab177c8ea408f84de02340474433a1ca081c85d42299836301a0cec229033a43540fe820521b908a61148c23041208448874229a17642e410b90be833b07d40fd8432829b126c52d41498bbe51fa099d0b301ca1aa435790ac81cb41ec3519078815f539c606408587660354a16407b8a12268a013c22900f61d74013814d11de01ea013d2e3029a172403d85b7124e1c24013858f01ca06742df81330e2a02bc2ac808500f202c40598dfd2676247c46690ac810b03940ce807b004e17242df814d0b6e249c38481330e2a163c057855925ae1ffc00b8025003e0204042845f029202f42cf84e70c6207cc28b82cb24460c0c43a4085803e03940ce802501ba01ec01385c90b7e05342db89270e1204cc38a858f015e156429e92d702421ffc26a93d72676502404288e889ab22dc46b8971094a4dba114c14d00f6135426b414d804e053411484a194ca038a114c4a109aa05340138229047e005c012929d017908a6a948228829b128403d814d1281128641b802780f6009c250875d12a11286250807909421664072807b004e1ffc971894d1162129454388d08943009c4a9814d8eb601ea072c14d004e1284072887d12a10396250814d0b2601ec0728c6311dd039677480e483271d9c4b440e5829a064c072807b09aa4ad426bc75312dd13563af807a89431d7403d414d80f622b42c7802711d601ec63188fc8293127c24c88b481cb) (q (ReplayFast.packedGroup 6 0x217c91587b503c600048ea422d845a202413c4435864614ea087c6db0886043a1fcc2e9010610d422083f8871700dc085838a8cbf118432f44b3896623be25a88ee99474ddc55b414d829a294264ac1bd00ba1f2c511cf0d00511ff60f287fd144524ae074892a991f1a8c71344b98be6098c5f744b3897212cc767410f821e13b225cca51097228f232ac5f126e10aee647865505460aec5d94c8f87860a7c15b4c8d8c4a23aa63fcd4d1abe0fbc6a04c7d847e02f263ac037239d0b6e11f82da98e739ac6bf84af1b2d29ee2578a4e94eb26dc568806f151527364e68a7b00de29d2638ca0700e22772556c0c5044d27360358aac8efb27343be80c5019628c24e6c9cd16c2032459e489396ee224c5c04c6fa5324b74776857f006e4d2a41dc455107531b66368b67072a2d62636c39b074e3432635c26918f231a666c923698cf001480e4c659a12343c37c8d10907720ec3d4881f26fd318e002909898c316d48954c5f88e6377a62ecc5d0cae19646a94c5d9ade196c6a74c5b9a860fbc6a74c59854e0a846034bad8d0a2eb262bc6191ea5277e62b89df00e228b262bc06d00d62f3a552d09b05064172412c6831049035601380d5154a22d214dc29b055e28322ebd3890bae480262ac63322e5314e1518bb2977b1bdc78b48d78d46235a49fc58517790a96152893e9447180451148d59652393a260c02f0981041e08388d48a7314b429c4c51967e4a924c6c02d1319233601788cc88a3010c2284c4f8b1253da586c0a9214510de2ae84368a671064a8f414b8a66052a50dc72f1619068e24c81a287270e4c50d4c4d8c2e285a227d24f089d23ce23d828f11e52dee3b18b04968b53945a280c916f50bc6178921a98971d8c6dd4c49986a4bec6784c478eb22c225dcc68d177131162c88713292d30d622a8c34972f364c5cb8db095d30fa41f58ae8988746648a18289200130de0358f48986b126499c4c3380d60d240b642958d1a0a52615c94719960764603437d8a8212641be44e38ca6377a199c4c9066651cca07423398560c32118c2330462173c014871309c530c614b93d4985b544c2734c2ba5620c2a613c53b0c1654ea0cac15b11360654a414b3f8ec61d6459f489387de2dba152c2a51125309620584991ce11dc63b88a6a9847308c15182b51769308e508829f13d90a9615282bb1421188e426862296732ce40714c21a032424c27e909c84eb09d48244c1d9ff64ab4898429581920a52103c2072091306e60d9088964709a45914c1b87aa41c2251d46d1285030e25180c281f301b425280f898271dac57e4be5894a35525ddcf7b01e507560ea875f0eca370a5dcc0c919d12eb624e9418973f4fac9ae9480972b1d6c6c44b738f2603ea5abcee309d12cce2bd8744965f059c9dc88868d57330c071451d897a153c03680c70d56147234cccbb0d1a032434c46ab8d5612f42058ce91042209c4078795085e1b1407c4ae9892a009a55dcae91576367a596c26505a92ba65748da50ea6368a574cae91b452a1e2528a8695d34b8c5748b2f16e62cb46a58b331b420b9c4df85991aea4f6c2cf8d95092e2a1a599c75b1b452cbe6d18b2f0ebe352a597c75b1b4216646ba8079137e1c2c37e859f27b6347424b8d95081632bc65d868d019253d2596c75f1b45285e50b8c10962307ec7b84ab58146200a557c68d1f69030e2a7807101850af615e87590eca302a546c7650ebe33324c5c7650ebe2672437c86f17b50b9e16792c505cd19a655a81f503f22d5a18dc98b0636091c597431b966643ba173c0b105ce0104991921485cf0c6c17382cf20650c6e18d8b1105ce40c218dc0e305ce090c81b42e79622038c173824121d10b9e59682cf16222abc07191390bb21414334865327261a840738b9505ce2d5c0168b9f092e138426f84cf26e20f841ef833b07222a342138b9906352a368b7824722690c6e5f28be1151a2f7c5dd84550b0a051c23488130fce0c6a5cfc2cf16222abc59680e305ce2d5c0169139172a1764282866927261a8407386e5173e2e643e88ab4973f1064214842726e245ea5ccc04f0bfe5072173caaf16220b3c89c8b950a0a19a49c986a1021603f41f083df0dca216c55a90570bb2091c7fd8b2f05ce1064211937122dd2e5616781fb04262ad475c8b579f22091c7bf4b4da2aa09f47f94b418e5e0e02552c3eb15492cb66f78b2c9667262c12190da965f453c1209170965b0b3c58880e31656038c59782cf16222cb2597c2cf1622091c1269056965b40cc1219030965740dc82e824120e12ca61f483eb091a009a591c0e30a0b14145918b29048609448684b29a1be092c8624b238a0a454c1298eb28c9b30e4326874692e70eb45a6897316ad2c460589529156d2b862468b250c9e123a01ec03d088d2aee3ae8da291d716244754ab790f239fc3a343c58bca0f1255acab5220609048864ab5849a091c8804aa587d22a940134aa195423cac1d28b40956715eca39930e95631b9c36f85b10b66133c34f4aaf859e5222553c27522052a96267848e954700148464aa19e562d5a542c4af07de119a526c8f5252527e61558f44910b08d40e580a103551ffe22a87fe900b42b48528423215118762d89340834b18740d290468c3b187484581f7207918760fd82052069081ea2f81fb040e3cfa08ec06b0686) (ReplayFast.packedGroup 6 0x412415f900b235e3c5492d81b4857f09dc22885df058a06d4849414988a220247d68f35036a09f43da87db0d120afc7d583d51bba3e82039c0111286070415280731e023ecc0a48053012e0f14955414980223ecc029838b0dbd01ce00880730291073613b82c48293250c35981c1054a0f8c05b8149039a447c7b9843b090f38c49af41498bbe18e44a181c1054a08fc04b81b50f7a1ed43c287db0cba052473e8f732556061c0778c6a87c7025ca43947500ba0f1606f8487030e0704635819b286a200c3bf954e854b13cc6f540efa86a0a92039c6b300221b7c03980ee858b18e43de87b50f0a1f6c35440ef88a202dc4a18097038203bc7d6911f2556110c029827726be0dfc096942281df177c31c823f036a1ef43da87850fb61974077814984ee16ba077cf7308863a52039c7b70dbd013605d80e280230044026845f21ae45d48bb86390d4a01cc11f8eaf1d6203ba039c5df28f20522026c04d00e6398c07183db01df250c072c09702f901ce07183db00cf250c04b824f1dfe05f2026c0bb0021012e2ef8b4a80230044838903701c600b612790988023004411f80e50d66013403391c1236e46f487a85df029203bc214802d0f761ef490f8b990f1621241e683d5224e01cc31091a72332012c2fd831f03e5019e359823f058a43cc87890ef0ba610a471488d710921f7c03342c58d6608fc16291b5237610a42ec898d286e38a2162c23f0ade05243da87db00cf08fc03382bb81de4252026c011047e039436f804d21361acc0e6c2771765039686b917522ee45cc07285df0ade052439c87bd22f221246478419084e17d48b7404d847e0044026909b0d660734879900b237624ac439898c839b1acc0e690f11fce174c2fe892b0fba1f6c43088590c3e1d4c43d41cd8d66177c0a487bd0f6a21243ed892b201233046478419084e17d4802404da1361acc11f80110dbe40dc02691bb0bb217f44c687bd109238a493e8419084e470c2fa91ae809b412411f856f0e6e04044a1809700ba013406d40678eb20b1a026c2bb03d64a7c5ec4011a0e20734026806701c6013c37186b3162e07943e2878b0022093c31c87b321de23cc23c82c51fcd00468da90f301de00b40398419084a00448d742c583ca48ac3ec827701c60f6c4a1824f1cc643bc0778df3196631dc1f182c526b647ec59f4067809e1b8c11f806722e2435c8ba91770d4e00b40a485df0ade1eec3de8739100e1e2c3c29179119a1f1c2f4916f0086004491984190b3601cc25a87531b99019e02786b300ce47048db90f501de00b40a487bb100e1e2c466807323621064008406783ca09dc3e0922b0f6a1f6416080ef21de05248da404d839a019c4a183c522e2435c8ba9177221a013411f88511ff61f2c260916e809b00b48b881490f76201c3c588cd22de004420c87b71ff601340758072878b07344a183c501c6174442884df0d661b8c033811113d51f2e02181111eed0f1635981cd0dc60f1426f80b113d5137e07780e9200d0f161e287b7224d0f160e686e3128608fc35980b1078a42f48929121005a177c2b780ef0eb2487a1e2cb29012e0704303805d0f96036c94f859f11f631420e6d071039a114426f882907892c5e8e0824f21e920a6359845109be250c4148ca301c62fc4a158c0e9053250c08080970d4220a423c83e2878b2c5c80591c121e646bc01683c4962f038c12790369053038c4a187b323821ff431b82388f67093c87a86390ff9137e11f87b30d7e08fc26f87b3a38243cc0f2802d24b620a226fc23f09be43b487a85dd0c72079413b87c1245621643ec86a98cba16be3ac82be89bf08fc01688290f6648ac0f2909a839b250c26f85af01c607348ba91770d4a2fc432d8ca3181d073635985af01c6174426f894317e2073465190f30cb6303a2e8c5d1217916be26f823f198616bc11f86070d52435c8ba91770d4a15bc39c927722f11aa63598607047e02c44f580e91fce49dc66045afa21a449489386a90b5d24a620c862a8d671afc35991c091f74f249878746854b1d4c15244df9286137c07188fb21ae43cc87a90bd10a23f9c13e8bab0cb6328c5db48fb89be038c35085d120e20736071894310a223ec22881cd012e30f46ea8ddd1be60c7490b41cd805a038c074824f232e47048d783d504fa179416287dd2412073247dcffb049e402a2e8d10d049e449226fc6a1047e330c26f85afa21a42f489291271fda0524439892a89bf137c86b90f51fce03a413e80b113b9137e11f86a1005a23ec6ee84df0ba217a4a3f8cc10f7a1ed43c287db195e24a226fcdd50646181c0f7806100c632e458b863109b610fc26f94990b5e1d1a58bc0e9162e3abc9c74cb99c22383c9c748fb88a232e42f281b50f7a1e1447d85e9198232fc494d17522ee45e431c89289983402c6608739201d23ee3038451197206d43da87db198a23ec66cc4190c6123ee0da87bb0f1600b447d9070998b181c0f780611baa38447078ffb201a1a24801832d865a4e3a661c7b7209132fe0748cbe998340342b7900a997300b48d7919122de40142ef83d5197132fe0da87b50fb61794016892b243e0f548cc4cb981d2487a657c92b01d2469c1e6921e923b00dc08482e890bf192c42e415d923a057242ec2572775202602b838a8a771b5c2f38b0c84f317642ff890910ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a0d1c4c9004e530a003c041289a02f411f80070c221acc0de890517b22f44371845103462f743a587470e561c1c37b872d10de530c5ea84cb179e0bb45e941a397b61da45eb84cb09b638245e98bcf03462f52003c6b307aa3e848cc9197222e450c31c82770c02079400387590ffa48ac3c2865d0fb219842ee82c1093e464490891928007071c0008041289a1acc112807300060c143a581b10dbe09e450780730d6603a44b48cd284f33cd410c90088363000402081c700060c14112944d0bda0c0c20187a705ee023c2d1874b03620ad41e689bf1d2e0c7c1ac92e304f229cc3bb8a6c84f31dac3b841b18e9606c418f835925c6056c138c0e91e95056e1dd8a3a811f402c8028fcb201e3ffc39c85e080070104a26822500e61acc0e68def000608fc1e1808f24261f640ad82c2811f023c10a919922861efc800415b84e23d2a001cc1b00820894a268073056e0104a26822503621b8c0de80411bde51342f686070ca2000c0ad4271842a52ba0adc6071baa07bc0ad832c83cf079c64f41b18c0e01cc6ea81ef140a056c95381b1190e2cf41d3900301d23eaa112c6b304e20c143f2874b0f6e1b7c11283df04f1089615a83cd044a29c213cc6b30f6e1b7c51b82a1056d09c63db81cd839a3ec410a9194839b086410b8fa0838f0004020944d0d66071c36f81cd00e62eca0e6c1cd060a1f943a58c0f044a0f341ef8bd8844b46a439c91a4839b27ac1f08c5317b1071e02086b31bde02a40e38b290dc632544f580ed89be3cd40768f50838f37bc02080030bda51340de86070ca2071c6ea86070a720c8c9c741c78082513435981c70f6e05020e3c041289a1edc03981c683930f845ec41c787aa4942047cf831f66023c79a414987de3eb20a0cfa12002465c1fe914280e72d34138826f2019012e8a88fb123760ff48044001a0e200040258073206e07d40a08e530ba10506106824f237501ce02580010292082c81b404b81c602ec071804b206e1acc0008943041a08240fa807302823fb48919117224a51ac88f81c70dc644840768461016229420e3c10b0716110c02c808725c605cc0dac4e51e2212520a0c94300021acc0398209041a00dc02b8e530dbe46f480489251dfa465407291b308f603b405880831d6e296a072c057006e042c1fc40738412083401b809701fa014c03f95330f6e37c4a3a9195063e47aa025c001009643d41058fb48097000401880670c0e1edc02586e300e643cc8778f631fce130487685eb0c59019e0338f63043243c2033c20d04163ec2025c00100621acc02580e500ce43cc7b18fe70c72086410a80e904fa43c487184510c0e377487690eb0bba0f3416187db10b2197439c927721ed019e0008031041a082c10480671f61039600080310dbe03947b1821521c63774077c74f21d5039636f8001006201ce105820900cf3e846ee874f1f55012e00080311286025c08094751be201740f781590b7608f41db8c3a8063089410581f51ee500060009070805b10642734001928600040188e63005900c60338000805b0f6c008c23f01c900060268001005a40da000d0372136004403985f501c602c402586b3028200048da912520161804076886a800313cc31c85df006203bca3583e3058a1354000827b05821f743ec87c3108e52f4347847b1fd903be31c83c501de447c47990048063177c2799121200e014416281b509aa46ac018946b0399050602586e30d66250c0a091b5201609f413c4141806e025c59481c10bbe0504a3581c7054a09f480481c90bfa18e43de87b50f0a21243ed887b191e48e43b58517058d0a960e08097165200dc13c81c684f703b47eb42799966283c24f84b1197a3adc65341c78bbe015c803827d058a1354018902d025a01fa0a0ce5302822ecc13e9009087640120a0c5df2356401c0da827d0589012e4a181c1054a426c01b80fd0dc61acc02581c728d609ec0a091bb224a09e420c848684f709dc82441418bbe51ac07e82c509aa000401881cd028232ca0e6d1b3224240b459091f50e3646e20e3d099078a03bc88f91ab04ee05062cf85ae81df177c0da8461039a4482025c0fd0dc62ca435987b70b3e2ecc13d80ef057e17940da804b0f7a46d48dd8849084638a2077c943012e03f4a3a859f006e0704029802901de05042b791a081df250c04b80fd28ea167c0e080370f6e014c01491f10796038c1f090970bfa071c924921b23ea31ac3a580ef167e35ba0e3c03723d6553c040902b0832071a15fc56f2355012e2ef8639036a1ef43c288490096197423082bf236517d60088f4a828301740e09249063e486c0f98141259116be50784b5199515be46c89eb18b22eca21dc4230cbd01ce4a1809700e608fc1ed80671cc605f2033c3db047e019a1fac5e5006a0fd4a58890880e7013403943c5809621a4436922b241206d426a911f000209dca5e4073a1360044039810b1e9501ce008894300e6038c7bb803702933d8c1278fb280e740dc11f86b3002201cc0a486df078a426427985df058a10ea279c27704fa3fb221dc1b51e96424c21d939126f213b21f1c5fd0c02448a1e2c943047e052484c80970382177c11f83c5036a13540188bb304fa3cd48028fcb00ae10ec1f3814127210f1631c87bd0f0a212432e8bb304fa402415fc5fd0ea648e20a4c4510292) (ReplayFast.packedGroup 6 0x36fa137c0c51399078e0fc8f9080030004838400381d63fea000c00103c6000a136c75f181908a611481f5040243c2114d0bd041a448a0f1c74b0e8e191c9bb84a31bbe09f20d1ca8d1401001e05880e28007000c00088f103c60104003922f242a08a405882c1044a0f841ef859f0606216c1a881a325ae050428441e392861a0493f80b10c06078c152806713e908a635f86c52375078e112817b054e06d20e6d215241a07262d885b323ce1a7a0dbc1b702b616740f341b781c61d9414d41b18b2633b203ecc6301c500ce9388c3e805f01f44d1875904d9001e12d86808007000c9eb80bb01660b0a001c003005e00cc00180070001012e84b82012091001e00386e70346531402582a502f6022c0a0404b808206f402592930996148c29383e107be009c42d806523e20742025d4c5036a05ec02580e91fad068e960818703a20f82003c6030d9e001c9b181b502f60a840d180ed1e3653140a0c1411fe609ac7f641a38bda1b3c02083e106ae473c18283030f4e100c15d81b0828309bc553408f9c3e3834708404b9e6a09bc7c1403384e600040018599000e1b9c26580790d420004003827325c6021c3cc94c5006605040258359060a0c0c17b808f26ce0ef43be83cd1846468c38d91a88283010401381bd291a024c9608187252649c40cd852523ae0c0c17e8335077100ce0c6803301c20744025c1cd0282012c1ea872117b500ce13992e3252a0d640e68c1b17ba1d4c5ed40078c0617b431840038002250c04b80070006192c2c792930a3e4f6c1ef845d0472200c63c40039286001c325803307c2068c37381b7286a05ec96083df10b6000a0dbc0970d39068e4a180970d3a1b3c30189430c96001c01981b507c20704a1a818d036e068c31487af29861ccc27a80b5091609ec84a41b78d9e0aec96b81731e95068e0da808705763d2a019c097016208e2003c27325c6001c1ac859926f2250c325803313ce187437384cb0d3d013e1388fd680673c342cc92e300f2021c2c780970382167c2658027293600cc188813b113600a4949851f0a4614940328339156a528a019c2eb0d39001e13993791286025c32580070dce132c22e949b009e025c189830d033204bc60b92930a4a149c47a83370065013e30e869e80670ddc37982f4800f1b3c2cf400384ea3f5a000c1a30002000c0278033036e20748ba91770d4a001c62a41a38066013c0018001034606de3a585f7008202ec90a41a3834645d2019c04f000645d48bb86a5000200cc8b981e325c6001c0e4916707c21c841148c0c800f4b8c7d49179078e001c0db82298e4235b41a48b0483c745d4a6d81a303920f820dbc30522cd068e8bb86a5044900ce027803326c618ca019c003009e00042f691770c5a181c88691751bde096c898828303460c0c0198305080645ba0d1d17522ee1a941f085a48293226c19a41299b5a1d746d3404f80021b7c16280010dbe1b8c0019175009e04a43cc916f00670c0c0199026809f0f8436f8001058a00043718003009e0c0c81381c904e601e426d92e30f32021c8b7850b060a3e4456f84fd22f104a61819027087245bc019c5dd00660c1417b91790292458a027c6df0bda1b8c8ba91770c721a948b381a300f2136c971879922de177431880870bf6181c7c8910d04060d0418a81290f8221646f7804f047e1cdc32e404fa2ee443430081b7009e1e648b785dd07ca18e4020944d22620a0c0f187c1108a1ba4114892f0e1245e438e8cd484531d643a98d45147201b456d41a38dbe17b4371917522ee18e435281bd04e61cdc3a38def08a21cac396823f0162096c8b781a309ca44c42ee863108f247842fd860710d2443442382830d1d077e0ef89650ebe267a001c00100060b1c15480b30d6608a49bc8041017602ac18280e305be48542d9823922ae3ef4155940914dd08a635980410176038c16f81e5055608a2154c3e100060b1c05980bb0551046e08d82f4858f000c00086df058b02ec6f742c381c606d414e817a858323a449c42bf93da1d744f442b793ca26f40388a3e8547148c24a41b5aa5a295c53940598a8a26c2001c00100060164151810b165203f436f80410d6606f405880a52662167c90a85b30bee1d2c11c81b48547016400180010dbe1acc1518225054b4b8c9b18086836b11640398cd119961da466940598006000463d80b10006000435980590dc606d4151cddf0e9609f6184819a836b18cc9b1822480b30e2c221805900a6021c97181350369000e0008003005f010405892150b6602c407180a50472318a003cc0f17b21dac606400380060004003802f04f23ec41008f7284f308640ff9122805f0004001800700821acc01780492422143c371859b044900be0178f731f5a07f47d0830506060bdc4b48fb71e7a17847ce402f83fe0854892911f222e00bc2ee830506060bdc894901f2226052627e87392469001e020944d0d66001c0398bb313ba2eac37186df08a22e8c26d92e31c122ea41138149175d0726182874a800f1acc00381c90dbe0c143a58971181d09de534875d14dd08967118753295907965388a690ed229ba0e4c0070bda0c1418187a70806071e3a58971184230120d8cf3d12d23edc7d684fd1809001e35980070dbe27ac0e486b307aa0a8c7d09197222e46542e9804f0ebe2c82003c09307c2)) (q (ReplayFast.packedGroup 6 0x43d40fc8fb480b7016c8da86b72365016e35e86c32375011e02391b70d4a46d2023c6b10d7a4702017c02f0176011c269805b00fa05746f7920d0dba022c225407d80b600bc02384d3091602ac05980bb0d02328c11c864f1be60ddc42885b30b860fec1d8870902f606d4047817d1e06383c1488eee80b700bc02384d3017602e402d8def241a48540e486dc80b700bc02384d3091602ec07180ab016605749e28ca30472193c02d86dd0b66170c1fd84770e1210f40bd81b5011e128c14d80eb1c1e05f2023c001091600bc05580b3017202ec0238ee701de37bc1e389f322da483490a929f23ce16c42d98eed28ea1a7c3a581b502f6079c13790052012403c03e900a81df00bc000848b008e02ec0e680ef1be60ddc1d882eb27c103be05d80ab01c602e40598ee70946027407786d30c121f44a4682a903de4a7c19c842901d60aec5038a3f0196273a15dc45728f903be04e86dd098a11c421d82bb0672109c13d843904260f5c07790f484f72ea45f080c913c1073601780bb0156038c05c80b30002011c77384a3037e1b6c30387b7100223ec0e68ea104710736154833901d606d2023c02f017202ec02381cd0002011c42f815d805e014605d8980808f0004245802f016602e405d804700a237bc90692150dba05ec8f385b30b6a0024236885d058a036c07083b3030e1cd42c08e7b1c660a0c7814051800200bc24580470176038c05580b30d42014436e847102ba021c74a83c525b237ca0aec45f094605741e6817d1cfa399477a827b1df90f3673d8e631de63bec13dc42707e9014605d80e3016602e435086db00a2021c3a1864f1be611dca8d840480a302ec07180ab016602e43a182390c9e37cc61e805b0c6e11dc0c6840511da39f46ed8f051df223cc70840478176038c05580b30d42328c3a58ddf22da011c36e847102ba021c74a819b02e6071c028415d88be081c0ae84a2808f1d2c94d857b1bbe1b6c23b80470335014605d80e319460f3419c805104f50f3605d80e30d424a6c94e8ca30e5a0f9404e827b058a1c841fc8b2082bb027413d82bb07f217fc213815c838f071c1e6919503ee43c2251cded1bd605f4196448b805e000405d80b305a1121e87181f9222d11ee4f18bdf00da2a3a14dc29b22410eee1dd91bd20120a448d14479844e31c44d9443b80ba260a15dc2bb235d09d613a91ad08523eb213fc27f08750a16a5a8275884610947d8407d884e09d2017c001005e0a14165807c850b0004142802e87f3174c2ec90f2813b02748dd42cda36643bc1098fae851740dc82481fb212d0a16139874b22da0b3213fc2851fda09fc7f9428585160a1488142cd8e8e15c42bb9377059a0b3c165840700560b2c16780e3289e1b4c15486d101c60ff419c840707f200dc637807e87f3081c15f80eb065b3d8c7d982491f050b363a386470af61b4c196807d016e0b3436883f90796081c22c94f1239d0fe642f93771bbe1b441fc443ba0064474140914a87f30f2c0d18207183e0f341fc891d03f6440c7f68285223a06ac1de43f9a19242f41408fe6879b0f340e3407d90be01f2196c6090d3e51f40f7402f800200bc3a5916d005e1d1c9bb8001065a0b2c1fc80e287fb101c0499259017a00fca1143f99cfe318a154c2a923690cb6017800107fa1b741fc82cd0e8e1cb49bb845b016e02a41964439887243c47b1821b21c510e623c820f04223ec2201cba70eca2ec2196c1df0796068c20181bf08760cb421c4479a32a084c7d04439834610e41dd845da37a45441449008887715c42bb83971d723c6c02b808302a211049994439837e077c01983bc8807081c16382c487fb000401783f90e8e1cac396857b26ee1d2c6ef93c91cf21b6c166845b0152068c16280db077225fc0cd830107fa4b7c19a43fd965214d4388848d14650fe63a3872b0e5a4ddc55b82d1021a03fc36e93c91cf20b140d143e5a1c61bd48cb43e3a29643ac12491a4879b08140fd90e28797373c43743c783da07ac2d8800f242900be0178001115a098402086dd021a44b420380bd012648542d881ef078b0b140bd43bb8776084c7da8f3505223eaa1ddd0f51fce0a44875437783d607b400c8e1884f709ec892409da1e209248a8402f813a00bc03e4349898e2d1a19cd00b066f3f9c1248ff2805f000404e802f0596017c82e8fd70512426a0f3cf831f6a0a2479a405f83ce1d643b28cce805f017c36e810d058e02a405b82cb005e0cdc19c8341954a412219cc2070a0d036e19c80db224e09fc8aa4339a296469c141911c866f06fc196cdf100ba288a163ce95099254920e3d123217a084488b40db851a0a1c881409d8002095c6f9885d012e30f4327805f0dba04348968867000204340c6912d021a010c01b803f01b6139409e809c81b71644476809da39a081c0e3405f858e0b3c139405b8c9e072c04e80db00b6017c24692b501c10b1e1638273059601f2163c6db012e095c8968407006e0b1c4338df30c9e036c0da817b066e0a6c196900d01d63ed219bd1211ee603ac7f6432d851e3f5a06dc99101b6123429b92b4858f095c16842c5858a449c88182891fd90b16162894b05064032162d155051e3fca161ccad141212a465842bba1da09248a642a9a29e0924877429ba36e0a3c803427ba17a092488142758e361ce46c9427186fa) (ReplayFast.packedGroup 6 0x79c0008b2d000200c4170831b29f50dde70b807286430c8421a431b9152019a148c14d14d1079e018800111520c6c0848e1724d20a4436682cf03460a2422e81e704260f2a148c00100620c6c084926904ca22a4169837729f60a4459b431b800222a418d83f51c2e01cc1f286e50216019c20182e724bd0f96018831b00021b5430383e487f30f2c1738bf887eb000418d86cb006218241f2cf1b02210c6e0008e17006222d418d8073166d0f36652849b19410f162dd867e851343d47f3828921910eee8d89005051245321bbc63f24dd0ce63ae8d44863706fc31f860911e216f42e742a98cda4d2a145c49f096a355a030c0b300c1072612f82a8831f39bc6c58da7093236da0a5d1b31f5e109c8d541419ae631ca018c001006239740a094fb031e22a40a5418fa9b618fc0c782c90d361a5c20a867108ae51620c7d4fb1cba0b54131828a828300040a0866f00621b243668bf9009641c20a0c00102820ddc00080310d9a038c70b8b2a8283056c01880010d921b340e48bf9031e0b9c000866d00621b2436681c901c61b2c1fe8e1702820c6c5d88bab096a27720c7c001031e06de3378272831f063c00080310d961b243668b25067206dc1bbc5f317dd06de07186a122720c6c04980fd006e4f9c05e81b708be11d488690d722de108c1fa433980620ce400043419a161d1219cc6cd0d9207241e5418f800222a419c415382a6063a19cc0011c2e000401886c90d9a052c0a08402858b1da448940ef81de1d7c3b28da884f300649e5407d80fa1d7c13c42bd876208da154c09725c900c60008e17006109e63b28a6a8453099c04993588393072488681c90451079615481e4845309e47b940ed81da3e420adc8a9000102bea0a8b0080630004454803080c302c433e405f82b6043a018c05f0672018402f803105ce0b12030c2bd00be0d04030822900c22aa415380ae8683017c15e80010682038c3378bf886832e8c15f829d04510af602f8031057a0b3c19cc34100c10af602f8031057a033416a42bd8062017c00082bd058b0d0492f42bd859619b41fe82c51745017e02f8341166d09de3ae941e82b71d8413b410fa82629aa083c0ab025a4e1a02fc3392a6640da018d4db0796041c018815b021e017c07e814082b7041c087805f04520a7c150815a84534434898828322ed043e0008107021e05040d1414b84524434a2b91728063052c018910c821f19b433780e30126043c07e92e4821f052c33490bc820f041c1a0810e820f00041bb810707760af2103c265040d0eee337820781fe0b42083c0010dae0ddc103810305a219bc0834377858a0ddc087c5a50ec6043a1bbc4030673000436b828a81d703ac7a5432b8bda4992191c25b1be50b86303945080e701cc60e429b80ae0a6c993406780ce435c7c8821322e503b68b7842722e5000e07680031f210aee21c831f07750a6e1aa8eb8844b08947a540eb9fae03ac84a422592a6425a0f1ca110eba28320e6c06d1e95000e0019170809f013c838414182822a7a0e4c93d040207fc7d8414b8062078c86b410f8ec23262083c34100bd03be6a6875d1aa101f651c875d146901865d98761176100be0178224808f2c14583876915fd00be3ad94cf0eaa3742000c001008e02cc05d802f05a9016e96b8a02808f00bc0008047115a09848b682d50e96043402d8224808f01f402380ef0c1200bc087808b0c121f4447889f50c5a0d4421c4047820e0004023810d005e13a42c884ed01de01f416a80a9016e0aec5ab8ae90aea15ec3a3814b00c20a6a0a5c1bf072e3ae478d844102963112030c9f500c210e492a83ba80c3181c7248dd5087e49dc0308c2706460cac1864107805e01f40838609021e0722083c001008e043401780ef00fa0b5405482bb15d20b82023c07d005e011c1bb8001005e01f4077804706721f3408480ff0399011e023805b0f6e041a19cc02f00fa0ce41bbc609021e089219ccb2900fa03bc170c1bf005e000416a80a9016e0aec0e6839700ae3ae4041855d025a0d5444d8178839b00bc0e68224857737c494f9474839b00bc00082e1039a02bc148c3bb07ae10e20e6c1bf0c0e23ea0e3c109006e3b9a087c7470c8e1a5a083c6030d361a5c4788649267a18ba06dd143232e0924871407d81de00bc00080db05220aec14d810d038e0b54087825700fa041c0e6827e80fb01f406642bb8522011c02d802f11e248ba154c2a90ee61d9c53642a9a9ae29aa14dc29b2896333214dc773148107361eb81cc8523036c0e4c02f0449071e16a82570521036e000802f01de1d1c39680db05361d2c6ef937708b615ec2b88577039227fc15492df038d0aa60178001021e4f24917807c8537011c918805a81b700049bb87470e5a116c2bd85710aee1d2c077802f01b60b840e4c10d09d213b420782d5052202a405b843f27924b6c93b9373245e18140e48b5681b700049bb87470e5a116c06d80b11301036e00093770e8e1cb422d80ef005e0b8406d829185aa02a405b829129f609fc103805300fe47ac955429187ae071c06640db8af64f2416a8633245e4e5c06d82c507ae54940e6c08f019903be01780ef000107260d8926682bb12f446740ef85a602c416c408f811e2cc488b408f811e07e453190e2811f3d8c0fb8fa080fb01f435290f3224a07e47d9407da24e))) (q (q (ReplayFast.packedGroup 6 0x9a4174853901623a144df87531702331c1d48cf285d309a496c8e85244109a629c82e90a8a057c2c5807b031a066c09080bb0162163c19d83030ea64f7c1bf859927b64a4c152859f07be00c428f816b156a1e7413486250daa140c39d806686ff079c3aa894714de0ea466842e980f602ec05892d901aa0a142cc93db0ea600c45768ae5168a0df457941b19f221cec7cd4085810a27520abc73d1ea9035627689c6810b1d6c4eb407b8a6a4a7c1d98157256a395406a94ef036202dc2db85c9004e24344a288dd133e0dfc03d8709010a076445e82e900d63df229cc3b107bd14d605880d50a2e0ec45fc856f2a6214d429c817a8adf0d5ca974539836a1d4c1d48cf88a6f13cc67c4517a5ae0be428b83788a6b333c67d83a914d9145e12b83de858b23446d74143828a14e206ac33b0a2e02ec95a8143058a14d40d880d51196262429c89168a6b395447381b0858b14d428b92b5028602ec19d81b101aa0b1429b85390ed2089229bc753118d14d628b8e550ade50d20d8c0b7256a14dc2968527256e0ecc94080a90361145e28b83b1005e0b2c1ef451786761d5c29a851716a22f040a280bb19d614e40588a1e8a73161429c45178a6a1d5c28b8b47163e221c3f787a30fc202c44ec4517816206d40bd851717f115be165876d29a114e625a884e8a6b0d5ca6a4521859600ba28bc54b0a0f3984451816689eb0414106820b1ea513ce0f594fe844b1d5c6d841e783ce1d6c11244ed8ea62712272c8e31169137e30d945c8037006c4a744d58eba1d845c544c58eba5422260ca6123de23aa25dc1c325e9100e25d8769080512ee60a8d3883d7251c3b681ea89731d7450e449d8b2a4fdc3ab8d38872b1d5c1ca4139827205dc24e801b0de22fbc2da82f52769128e764888a893b05e42ae8083002600ec378449b8d464602246c1c30b7206f42e587090619122e3b0894683671d840d944858eba36fa238c4c90895118e443894683a716cc0e9866b18f1117650989ef110e287a21ec8d11a450ff629083fc87f7162434843f789320fda1fcc49d07f50eee24f83ba86d30fe4a7d418f89320da2081c347020505060a0818e82bb039c0ae4229820208a207ec0fd18e910ee23a865484630704118411d862a04721d5c0ab16190a561d5829483d71dcc68041b38eba34d20abcdf103d6055c0d94439895a28b2149c2930fae121221ac4531395103e44e8cba872b1d746804159872a056206fcc3f01be529a202c4bb096a34ea201c7731a6d0ff628f817d1cfe3e321fdc2b3018e115407b881b0f1a158471542bd9a8e28ec15e8adc87ef0fbc2a0840b0bad0da61f7858906d10fd63b58aec87cb4e6c65d43cd88aa102c24c88351026118a1e2c54110fd0eee06394c90f1a53021dac7551b1d0e5e24c9395102647b21bbcb7b15b50da6205889486371d4c3ad8dae85b3146c96542d780da4f8a142c2d7050a1d5458442d7850a2c120f3c1e717150b3653f876b15010b1e3af8c4685871d6c6a241b78d421d540db40f9818e0aec3c680f8857b35c46ae8a8716d50aee9be874f2991030e40780c285371d545c542898eb62b2a142c7530eb62c1a13aca730eaa29ba112cb8b0eaa2e3a103c7530eb636f20f3c7531719071e3858698836f35c43ad8d6e8117162c04541a9817a4d2c049852d187d003e007801f19ed003e67b8279001e0074029803282b706044484159874e0e9459e414b80e206a2082cf4520f2084c81941038e1a4c92075c4bd00da0b5c7ca40df82b20ee204fcf4520ea109c83c408b8b1a2aea039c0051ea900c6018806b00de2b92018ca4700e22712001d4df152d0006000800301d601cc081803105a206dc16c4031806203ac03980031e36183475c80010116040c06f86d9013d037e018800301d601cc0818f1b0c1a3ae404580df013f4a7c0709475013e123206fc031000603ac0398103005e000416a867529f6017475c81051e3612e43db84e909da1104622835101bd04160ac81511d8201fa06fcefb1cc6084476e407380e6000c000820701d501ce001800101d600c402e8073020a0b3c36686d9059631046f885b10b76183433f922901c2037c0ac83b523d104160178073800600040758105059e19b4039410582b6000c01887b7044a53ea075c0310006052c02e8e49291a03ac3728105058d03ae018800301d6536a0a5c03100060174724814b000222a41f2414b8062000c075c3e10fca0f7a039c66f07f900f613a814a800700f41398003006201cc75c927b000212e401e805703ce00bc0bd8bf9059603ac15e886706d201fa075c0571c92022c144845d05360844621403d8062000c02b81e7000201cc78d8eb91c921834075866d0cde1b641688397038e4bcc2ae803c81d701cc00081e7165901ce018800303ce000478d860900e60a6c1f0407386ee068a001c1e7000201cc00181b5005e1b640754003800201cc001837702f5078e2d883c4800701cc0f380310002182400186cd1659000e31f8697036a1b2c001407383ce00c4000831b0cda19bc03986d70d9a0b4436c8e171152101c0f781eb253e183424984d70896078c16182bb07760fdc142900685871b5c36c844b17460b3413a83cd0585078e15f82bb03c50f9603383ca80e7000418d866f0cda079c0188e171152101c72481ef00ce18240398ba28637) (ReplayFast.packedGroup 6 0x4a43b08b05028636b2094c77304ee050c094412586ae011c02f93792526167c05d89bf0ab2178c24b82a507fe299409281b194ca1d6c4e18a510b5e291438d807119f90496537803109450356a18906c813306cc2ce8d2e808f02c4023822501764a7c03d80d5013230445e68bc117ea1ca45db875d18164f6c2cc8bff166a2faa04cc0d5044a4a7c03d8047059602ec1ab80b729de08fc0e99233013204946d88b091a02335453988d1110e37443f793db0b321e1c6df8bb91b25049694f870b024a33ac6428729074a0e5467d93db0b3233bc23f8ce6824b4a7c385835729de1d7439481b103d601ac0929293054a0f7c2938075187e076415083a2824b01ac2a8814706760f0c6678dc503b20a8444380010fde1fb43d187c902d6087c10e81250c26073a0f5ca6d142611749ed87eb14be227c65d41b1957a54bc57793db0b322bd459a8ae681334a7c5158acf1922026403582a11a6616641528d1b1f250356112929f00f6011c16580bb06fe03543dc87270ea62ed45f9875718124f6c2cc8bfd166a2fa206ac0470596089405d929f06ae061c0f580d5052a22e43a98cf9143a0a9403582a103610a5603d80470596089405d835706fe07ac06a872729de061c19d942907be01d40ec8753075201ac15083ad1b52370c000870f110e1cec3f487ed0fd618943e487d5113e23ac10f82950ea236343088db90d06494a1d6c2a503634b7c0d843a9836a294c9ed859914ba2cd452343a39be23dba06ad29f01aa14d494f81872a5e4a4c1ef92df0a4e01d461f81d9054237c427a41eba53e16540da876903d50dfe94f8357030e47641bf82a525be0f7c28485930a2e01ac15081b086ff12741bf439d893a0ea2162c145093e5324a03879b0a2205b214dc351075a0792112c04705960f7c1a8807b078107aea6a839511a208920f2c1451cea228c0d041679a5600c42b7409999be2b3c21e8a2a808f011c0c3802f033602c418189f525c64a7c94993630a4e475c61f83d71be252da023c35101620a6c0f2804703d64de467c404783ca4de414d950300f60d5c14d82c527e2079419d80471ba234e453992a3013204843d5834b0f3e212c9659287172d011e03d835705360b1419d839d030202643d5879f008e29ac60481670a261e0466640478132152c2c3950b008e535a1cec4031a610b164ba8b08853702c40f2937909e607949bc82c52a0a0b1414d814700f60e743b38a69180e3c64697439d828e29b47928d32858b0a6c05d950b0ed21dcc1628a7085370d5c14d942516050a6e3b4941683cb02c41ce835700f60cec14d81e518222e3c69c8a731b9647e4584429b80f60cec50e8ac119e633745df8b4f065e0e8c64141e5873a07941ab807b06764fc41fd829b00f60cec2c8859f2526178c29e82a526c601ec19d85370b4a03342e8d4df2a39169601893fd0b49128e25189be8b4b315c68c4537959a0e7c29b459194de30345828d3523f2371a251ca53148e128c67e456f9a3214cc6904537952e271415c89f7006218cc2b78ae487f729ac5808dc3181234c48fc8b86873b02c40f28357073a14dc4a392930b3e4d8c15287670bc631346738bc112662b0a1cec1e506ae01ec2c883fb17122d6c4ec8b1f171a2a04949859f054a01ac15c86170bc63e5c1eb839d1f750fee3b389d516fe2e1458d8a7d00d61be42cf9363092e18d45b683fb01762dd22c8c33b00f60d5c14285a50ba202ec2c845d194e2372469b91f9181d16461ab81e5050a164460589ef2526167c9b182a50bc6313496a8bea8b230d5c0f2828500f60cec30b85d10b2237122e8d2930b3e4d8c15285e327224894a428937149116462c891f914d916963b3835703ca02ec2d28c0718022fc49b182a50b7b27f42998be68b4b1d9c1ab81e5050a16946e089bf2526167c9b182a500d6178c4a48d868b4b1d9c1ab81e5050a01ec19d86f90b4a167c9b182a5092e16bc0358f591e963fac0ab45af94a2291430d807107f516962c891f914d1168e03783fa83cb0d5c03d85a3016253342ca84212a16100c0f581e5008e0264a8640478b2a1eac1a5879f1096059c2cb84bf008d168e1ab807b067602c42ca950b0ed2100c0f58773008e07944a891f91b9116763ad8d308b231644698440fa75e103a2c9c75317951646a838d328b1726e44de82ed137515c630c8ca88adf18647dd83d71f2d14e63498494873b0e745a345358ea62b0228bc753145113d6888873b221913b69ba81451e410ea69fb8d3086ff1d4c6984105820a13d479f8219207901ee03d837f0a2e0ec461493770602286a1bfd2af00f5052e0a589c4815f09dc05742e9a02a080480d4165952e1d6c54a414b8eb6270a03dc07b0dfa01ec19d80b105d2052c0b28b1f13de27d49b192e327b62fac54c8a7717fd05960c6819b02420cec1bf81650ea62c720b2c1450ea627b45da93ad0f561e7c0b2875529be1664606437fa5c61d4c54b42e9831a066c1eb825704d30be41bc414b80f609a40a582e926f22e0a174c539029601ec058826906ae02ec0c6819b02420ba474289bf19920ea467a414b80f602c41348357017606340cd812105d20cec29c8545029627645a88b4700d6051c44393b902d5052e0a2837f26c6052c5248cab0752339a1bfcceb14aa0ea465b42e9938e2bbc584936326f22b9c98b8afc84d3)) (q (ReplayFast.packedGroup 6 0x25bc01a80d902ca4f5ca8b4165802e007c4b7803501b217142db8679112e545a00bc01702f2059c0b28767006a038c0b286570b8a16dc00f867901b2009c1f385bf0326133470a862b100a25f20c9c0d9112e00d4a8b4179802e24c44b6416781b200969ed8026802f005c06c8179003e17142db8167004a00d433c889682f34f5c012c753130d005e06c85c90b6e007c3848027002e0fac2e283e908be00942658167006a038c33f8ae10cb6485475641678ea625b2012c025032625b2012c5b7003e117c2e286770b921c24013801707d60fa4012803501c624648e1823922c2090c8c494590179059600f88531351036600f80d90eae0bcc4d640d9803e0bcc4cf408186a20bd200fc01f004e4f6c0ef801f10fa005c012803505ce02f200fc01f010226a44c2894101b2009a040c5bf0b9a17242db85c510ee009c04080d9130e1dd44ae4081804e169c00b8025006a167c26180bc803f009c00b85c50b92173401285bf0b6e117c0b288771d0218ac2d392e30ec6007c01a80bc803f005c00f808107ce25b44b0895b11a622cc30a83ef0e0105960b2802713362654740897707de16dc2df862b1352150c01383e7002e007c2d392e3117e020446f84b100da3efc38d872128aa20c441988110f120b6419841658b8a17242e685bf0b6e165443b875d1351052e2118fba82870f4c000413d827a2cec1cd8c86827b0ebc1cc8b52824b04fc2ab8b9d06ae22dca1e83e702f20c64741411d8696531a087c13d249e3912066c297019a03c2031c0630641040e081917d23061a9c8c2410382061ae435691868207126c8bf40f19c0a1ad436091d2819b1abc36391d08177092c7f240af815e0934129907a815f40cc128903e80f741bc10c8f48806b00d4164807a808f2ab44e64039828612cc5218a7b14d100d60239223021e02bc9718035008e143c1f0859f25264d8c14b80cd07ba02ec24b85272722021c3198031039e059c01c929f00ea30fc0a58261017e37c424480f51a4e1e3434387e708c500e608780af008e0f8413187050e064d8c31992e3010e4a4c29385250a4602dc054859f044a00e42728f0d1d3200a40f581e900ca4b0430740af808e488c01a804700be03c494f8b37019a040c12c81d9023a02ba078c12500be011c1f080cd07ba0a5c1c88b37018a040c05794c700d61eb43c980f0820709d40874039808e4c8201ac165021e1cdc023823f078606c4287803525c6167c949936307c203341ee80bb0a4e4e44319808702960d3c01c929f00ea30fc13282611be2322c8998d2702061a941c789470ff607643c2887b223100e61a78c37043d00d6087850f0362089439b8047047e0f0c000805f024a0e3c94f80bb28461fdc1f080cd016e06cc132826121fe04d490480af069e01ac01a807f239e20b201acf611f463e9c01a8038836708743a541b1821e011c0d992e30a1e167c9b180cd0176125c9c88633010e052c1a78c37036226fa0d9c10f00be089402380cd07ba0e4459b80c5036602bc13ad2990afe3b620d9c27510c606ca0e7c59f26c6139a0b3c633094629ba0a5c0870c66052c0e7875b02cd09d60f281810a91098e132874a84b3122c67c4225821e4ddc023826507c1087e3ad89d4843b098c0ae41eba61e476a0aed2bd24b9050e477815c821f011c0a19223021e03549719363019a0a941428633186e01ac1a78f531ba605ae30c8d92821f011c0b5814324464a7c0f3810f01aa4b8c2cf83e1019a0f740628285092e0a5c0358391033f3afca63415d82ba362c2588da682b734bc6db815b1b4d05ae0238143244605ac4a3819f02be4d8c06682a50c6607ac672803118ad07ae3b3834f0c2e335c7d2416b808e050c0b5819f019a0a941a18c3683a7031c5d641cf960a00c40e9419f808e050c91192e3050905ae023922301a9059602392228287148403d412998d208f2087c75304b1040e2438fa081ab502413a40cd819a01ea042c4370c6501ee1f080478162011c042818700f619bc96f874a80f7011c0429423024202dc05480bb253e01ec19d80d506ae53bc18382f906061d2c1328c3907be0e4403a81032526167c9b182a50a4e178c2738c3f091237c443a8165021e04a40a189ed29be0a9c7a2414394160a9c89f888d050622aa094c90f122226aa087c901120626aa081c421015e043c62c94fb020634c467c899f133a07640198df11119040e03593e9028e07640b593b9020503560428047284601ec2ca830705f21d2c1328c3907be01d40948001028603540d94143854253ea094c59500bd02160428047282219bc3a5872d059601ec1828c78824b1354a87408586ae011c05d812502524de4949859f0ab2178c15283ff0c6a02144e68fbf11261d6c57b8b7507de2dfa094c1252a1e1354092c0bb06ae01ec092812926f24a4c2cf853d0ab2178c1528143033e03340e7875b0ba22a5a0e7cc010b7a2fc20cfc04707fe0cec0e78031033e36b46e385331b1d067e0e9819f1ea603142b841d395da2bec572861919f9073e3ad84ed02cf2bac57c8ae300de186c67e4143828612dc5e4414382861d6c0b34143959634a468f8d1700d614ca094d4fb06ae049403d80990252011c19d814316020e9c0a2937500d60cbc3d58dc30f3e05b429e850c82870d5c092807b013204a40c0829b015d04a605d833b29f6) (ReplayFast.packedGroup 6 0x11b403a88f5017e322c3a5943b14660a7439686f70e0a0174179860f0c221c8c444888f11321e4c07a806d1b0232ec68b41af8b1e4a4c28f954d0b3e130c9b18b6d16f22d640e38b428353071c03a419d840e2a1ca0540d3960e01b46c84085805e0e94042803501c626640838dcd033a34bc069946915fe0f741ef83510062301c4a383a102b62e142768a690212332c6158223220a432c7c282e10426456a0adc2a72845034e0ad872d0afe15ec1c88dcd074a021401a819d1a5e143c6e085431b4e1624394870b0336048401f80d326d60ea4771868311e21d4433d889d1ed61d2a069c3a5010a00d40ce8d2f02b615fc94c8aff0af637344cc810705920ab45c281af03520e9401a80e3021a0f5c0698ccb180e36dc111834f2941056e1d28085006a038c0ce8d2f1b9a266408387470e8a19c416c864302b60b241568b85035e0c6408683d701a6332c7528db70446032c2b1431993320e940ce815b059206a20d7c0ff035352241e0415b874a02143a38035033a34bc3a289990ce20b6432185ef26f6369c2878dc10b121ca453484070352508c0cd8b85052200dc7768aff02b63b0477141a994d20e9401a803f026a0c249b58aff016a3b8c0d4815b170906764cc83a5006a0214083818d255e2d0418092d6820f2adc9bb92af0ce211ac32285ef04b102161d281af06ae0ebc4cc81351dda4a640838e9b1d3a015c02a8573010a00c40ce8c06835f0ebc1d2803501c626640d78d2f073e0b2405c80ab032629a4165831900ea221434d8db704460a74346913c873f2e140d78d2f15fe0e942878dc107aa0cec1a88c07128e0e7c19780b314d10f561d783e1074906be57f83af074a00d4071872f035e06349d480b31b9a2e144a38a6925c20d1c665829d018a3aac7fc89db01c10ebe1d2803501660b521d6c41f083603ea1d4cccb1b6e1a6c3468a691b6e13a40a69010874b359c1e194da820f02e40834191832200a2120ce33074a090c1208e62874b3abc1238e5a86d30c0c1b44127a23a3eac8cf91a3024e4692040c18d031202021d1c03f033211bc9a54031806a00c41848368873326d4544806f158d00c6454874a800700c4001428985122b321cac3090bee2fbc0bb438f821654ac05e4369833622a46f485f726190afe1b482be815f02bc84c9037049e41c21bfd4d52a5d08960598224802f005c73b41eb802e07aa199c0172891041e00b81068293005c0a44033802e00ca118c01704610c8600b8332832b005c0ca431b802e2aca18cc01713550bce00b899685bf005c98442d9802e503a165c01724e10b2600b89d0855b005c76542a7802e553a053c017014d0a8e00b8e888537005c2754131802e04c214ac017261d04b600b812c8523005c8f84275802e1cca12cc0170b9d00a600b8028844b030c3a9875d1b55030e12c94010186036408080790b1e4b7401a82252526167c28f84cd26b61d6c5768d9b16ee34840a2892d19690896a0080c301b21d5411240c381b21d6c06c8259018600d4071865904c6207c40683ef0a8212bc96e91f70b4e2bcc5fe861900e210c2131c8151509030e06c825904c64b749bc8afb0b4e36d48fb8c030186208212cc0d923f64de45ca80d90eb601e412c91fb04cb0ed46c9425981b204048fd940100f2163c01a80e32526167c28f8497099a4d6c1318d831af634645b786590e52060412c42638eb6036212cc58909de04da06cc10123f6500403c93790b1e4b7401a826301b22db46c38ae31b1e35e40a284ef0a8a1c2c2c484550ea64a4c6c8851f26b6345c1d38729030215b421588410f62227423e40d984c604049bc91fb28024e4403c858f25ba00d41328b051b5a2e2c6e3854f0b1211541f784ef01b24a4c28f8c0d26b601c469a8b910e52060498c40d99b5a12646e3803501c619f46e982590cb6036496787fe84cb0994432829084cb4de403c940104ca09d41318daf07ee1a346694291806a038c9bc80792802099413a826301161be418d828388aa23ac1f7865b260509d63a98dc884cb01e401a94010b1e4a4c28f935b23f618cc2cf849726f2038c056810d156e0f8416f85052272194c30d94710e364e846004101a526167c2938101187d098e03c940104c6169c6cc93791b660fbc6dd92dd15e247ec9c8859f0c662fec038861b02163efa131d1fb0b4e360212ccdd31b5a371c1f7865b235d08963ad8db0832f51bc4788197127505ae0b58dd30c3636420b5c61702d5087e2dc948a843b3d7485b8203218d07a612981e91f4e07dc7bc41e9841e07e488d41df9ec23e8412382531f02385c89941d983b243ec123915e83b3094c12590ce8367137c68c86191a6906c61b7830c833f00d49dd4193815602e40bcc01724e2475a0b3cac9160505360b3814d02f2127c2548da682f30a440b3ce9102ce129c2558a4e82cf3a4452584bf1b2d05366db814d096a36620b2d2930546073a06ccdd3070e063469a40a98e5e379a02dc0a901c5009e0a294c7033e1eac1ea9310804b1cbc73f401f86ae00d494c8eed026a15fc01b805b242a22a45c94017803e009400b89ac804b009417980178a1e005a00fc737003e0bcc012c927002d007e00b85c50b9217342df85b7003e26a44938876803f00944524017802e059c00f876f0559007e0b38017003e1f8c4d6401781b2009c2d3801f002e)))) (q (q (q (ReplayFast.packedGroup 6 0x3abc1228efe850f349c1438f651f7607ec7ba4287851a0a1c7b6434981ce10c41a4443797ca34fa218c4c716f9019603280288847304420fca99163e2a1c5ff441d93be29d206dc0db083a431c1299146883b091c12590e6849f093c72d8e6d04a2398a127c24f049a094c75e424f9dfe093c757424991f238cc77f82491cc5106e7438e8d0e7e39ea07dc5770aea03ec4918efa880f263c83b8fdb01d23d4200dceb700362352201c75f0eb233521fec24d1e5d0fe609d812f00510dae1fc83fd06d63d7a1fec24f04a23d8a1fccf991ed209347d9436b84a63e4217acf411e8a07d479f42e585ea0c42171d3370925002e90987a505c60b9400585ad045d0a3e049805d005103ee78f8f1d0b0103ae073814502be35b4159828f1a8a14746ad80fb1aa2115ca2984c30a4603ac24780b926bd03ee25e806d0566196407d878f0f2220543cf8a8508ce220c9e88d62851f3a0440e8d5b07f23542140c36b05020a3c83442ef85de12d421c42f1a402063c40f87391919055629f93af0c45040e254868d090503c617881550771033608180cd0d7603c21fdc4730b3d09de13b8ad90ebe2c121fbc3b3032509de13b8068847f4b8ca6d92dd006a0684962417f847e05fa083c23f020d0da611f8368874708fc1d143eb847e19321cac23f072908de11f8236871f08fc1c74025847e00921b2c23f18c1087e11f821e81c70d940714139847e04e201ac03501c5078e11f81e287d308fc9b543e7847e0ff2075c23f01d50f9611f8406855308fc15443d9847e37a21e3c23f078d08c611880e2832b0654071416f847e05ba1ead42101c50f1611f8ab6878708fc33843c1847e37ca1dac23f23390ebe11f937a875b08fc2fc43a9847e2fba1d2c23f23b90e7e11f8e7e839708fc0e54319847e193a170c23f2a290b56a0880e285a708fc79d42d1847e21e2156c23f08d50a9e11f9244851308fc7bb40a7814e038a133c23f18f5098611f8dee84bf08fca20425b847e4cfa12bc23f164d08ee11f8c3c8473199c071423584ce038a103c25b01c507ae13080e283cf097c07140b7816e038a0e7c25701c506be11f9214835308fc16841a7847e0b4a0d0c23f05a9067611f8234832f08fc33e417d847e19fa0b0c23f0475048e11f8238822f19cc07140f9847e05f206cc1eb01c50306229857b260902160348085018228dc3af8a6e81834b8c949940123f64de42d3853d0b3e03046b68ad91a9e350c6ac8d6101a71c2c05e40c1892e4e44160875f1b5a363c6e38dbb035e02c61f79093092e066c09080b1021a1ffc071825120e902f624c83ef0b1213bc1e291ed1026205c969882f02c21402034c08501b201a406a8069010a036401a80e325c64d8c2cf9379050a125c05e81e70182130c33e939101f236440698dc91b5e4cfc29940f98ea636b41da8abf1b8d03060ce8dd3076a36ec53b8c2f01f102f6949852725c60a149bc859f26c6036401a80e3001e475c61f92b523ba01d46458197017a374c6c88dbd038e34da05ec7531a6a0ed46dd838700da2aba034c0850b1e00d4949851f02fe167c24b936325c6038c08b81a700d22b8c68b93750f5a1e4c7858ca680d302140d381170b1e00d4949851f02fe4de4971806915f2371c69484ed180101a604281a7022e163c01a92930a3e05fc2cf849725c61cdc1e180bd160a1de44d289a7028a01b44538d3526ea1eac3d6879f0f26220c0348123018203ca0bfd54d26b502f60d381170b3e125c949851f01b200d42c781a9069602f40a28a87034205fc2b48181033604ec09083d911061cbc3ce8d25189e130c68f40bd81b2045c0d381a9055a2264949853d0b3e4b8c103870b10622064153859f092e4a4c291851f25c600d42c7845f07de073c9ad81af08ca0a240cd8567074e00fc3a880bd26d62092156cba10696167c24b92e30ac2157c2c481a115d6130c9d18af08343167c24b814500da06841c883dd07be0cec14b92cb16e61e820d4c1a7022e167c24b92930a7a202c3cd81a90b120a9c0a2806d11064b2c27d9206854f069c949851f0b3e4b8c2c78aeb098655345788289038e2ae20d4c82b252614f42cf92e30352081e10386f70e964acc0cd847302421404575420791d6140c575812118be066a0d4c82b0f361e34405859f092e4a4c29e814500da4b2c19d871d0e420f8427f842f052e0eb20d3c1170b3e125c949853d0a3e4d8c9bc92e301b200d42c789c314de26fc522870b028a13bc0d4935b14a2289c2c483ef0e5206041d381a7102620ac2808e8b11d5069e1a58899107e069c3a88453017e1a0c0b241a989de0514385858f0986553452d8a27081620e43d59374822f4a4c29393630b3e4de497180d9006a06a44e18a6f137e29144ea870b2846045c8ee8121028e0d1c2398a83083906a62cf84972526149c9b1937925c6036401a80e3035247749c88b7514fa23dc5c58b7f16da0fbc03681af0336041c99f81211f0e3eb4739824b0e364e820d7cddf177a4aca0d4d2930a4e147c9b1859f25c6163c261954d035e2c141448ae314fa2bc40d491d6835f163c949851f2a9a167c261853d0a4e4d8c9bc81af1716371c6c78dbb1a6a045c8eb84ef0816051c38783e500e906be2c792930a3e55342cf84c3092e14f429385250a464d8c06c803501c606bc08b91d7030e30fc385834708e6) (ReplayFast.packedGroup 6 0xf7c1c880211cb204dc09380a10ca61d2c0518bea826f4abc1d88cab17d62b9c5b8850719cd02861ef839100e24b8c9ed807901ea0cec2cc93d70142049e5aa8ac71a262f1468a806b05890286038859f27b601e407a859927ae00d409382ab01421b5483d412789de2f7c5898be10b121ca40c0816c81430f7c1c8807125c601e407a833b0b320284051cae7065e2dc2050c079054a00d41b4810480e3167c24b93790b324b8c72c8079054a4f6c07a802127ae00d44df80a10146194c36c86d500e2273c3a98a4925c228840c0812680e326fc72c861b00e23f2437c813680e326fc03882b71376096c22a840b0b124a1209bd3911f7e3ec47cb9485049a0da47b340a3806a4f5c2cc9379004201e407a93db25c639642cf8497137e028415293910e96028c09b827f138e52140388fc084ff186c37c81dd00e2162a09bc599004201e43a587531491028e3a580a31492196c51e40a38e96028c4dd8a5500e20772051c61b09de196c4e38a5f13b201c417681450e2e4d22050c4ef135e27844f289e313920fbc2c481450142194c32d874b13dd02862058455250a1c641e64021806a167c050802101461b64533412789de288451f8a3d0e52162409b40dd81ba32245478bed150e2c5206eca9316322a1c5fb40a39bbe4b7a050c07926f20a949ed80f50b324f5c9cc8305006a18748e689e701424b7c1a8830725ae062c0b083e5164603740f983d716920e5413f812681430d947934021a5264f6c9eb80a305c600843a080a111e9067618c839f24da0672010c6450551004e010801318f90e6e12690ca872b0e54125824721f10e56865825322b905de01b803f02ed0d367a182471e7d0b8e01a82dfa6ee0f120e6c5bb03990b5e148819a839b170c0e64289833600fc144428187ca4c9a0ebc1d7050105ae0b58a16858f0c141ca428f837e0a3a114c04104510aa6091803482db127c41d411d8552257a05ec0ab0a750226418881907de16243bd4027a7ae01e42cc875f02da0e6c163814505ae009c5238a530a9e02f452e811d01124c4c51485610aca4ddc2878653137e063c1f781ad8e9a0f3208ec75f02da0e6c16382d7004e02f403c8599148e4f5c5298a5d0816153c0a287ad0f62208c900874d107a13bc28789be817b01e446193d714a6166452384cb278e16844df8523268e4c8c18d82f30e8a1a4c37b82e311d602fc08e882a804f05b4163814507361d7c2cc802705be132c0d685a1298e14f43d5879f01790b7e3af8599004e4f5c6bd816d058e05141cd8d83093e532454d879b0a2202f66198be8804f05b4163839b0ebe4f5c2a7806d017a0b7c6cd80c7094a009a16fd3d70ebe02f4163854f02da05141cd81ad298e1eac3cf8c3317e506b60b68599035902f6163806d0a9e05b41cd875f0b3201e400684b1004e02fc06280bd16890b5e0b682c707361d7c3ac859900f24f5c5398d931b62153c03684b1153a009c0d68dbe858f4b8c163816d07361d7c971807927ae271457682d707764f6c57942d78ebe01e497189c50b322b949eb8aed11c205b416a84a112be15ec3968acd0e962e7c57984cb28e60b6212dc9bf13760fbc4dc416d8ebe01e400692e314fe096c287816d0ebe01e40068b8084b71d7c3ac8079001a2e3a0b6c75f0eb201e40068b8f09f20b7c3af859900f2003497193d707fe05b44eb806d055e0d3425883ef05ae1e444c983d104b63eb21a6d3d716ed05b63af8079001a275c4af874b0dee16649eb84f907fe0b7c2a7875f00f20034971806d16ee12c41f788eb106220cc4088789085a146c0b683d1010e3eb216fc75f0b3201e40068b6e839b0b7c14a8746835b02fc06280bc83072d1452e89d70196284205ec4cb27ae01e42cd85a10a46123c201857b16661d1c37b8653017a1d7c65a40bd8ebe32a45088c89198d0166036834d1775003600680f50ebe0162006d3d7284600fc9498527187e0fa405f859925c6003c2cf84970a7a4f6c9bc80f500b204840c18759001a06b452989c514ba230446283ef017a30943ff8c81273e1bac42b41ad835a2bb403681cd01e60f447bd400da7ae166407a805927b61d649bc92e32526149c61f80bf030613bca11803f07d2167c24b853d02421a846bd8a4712f225ec6c18d930b1211544af84a105aa1d2c0068d18835b14044158ba1186a2bcc0c2c06d0a65060e4df8afb1b122aec6248db481eb4f5c01a8ee9074901662cc80d301ea35149eb8d5125c64f6c9bc8adb1ab601646b140f58ea6060c385818501a6508c01f8599030e4f5c94992e327b64de4293853d086e2b5c55d8d551a7e30fc0d6806d0816115405f83e9072212044af82d51042209c4118725101e1e54450842f01ea1d443088c30830b4de46b241838a8613bc0699423007e04842cc93d70d4210f469d8d4712b2255c2c4929327b6167c2938d3d092e30fc22a80bf07d2257c25082d50e96340c006c7250dee4fbc9cf92f910560fcc1f88ba1272a4fcca0c8183030a1034345800d10e2197221ec0d3284600fc09093d725264f6c2938c3f07d210f46a4931717a510f62cf8497284604849eb843d1aa6128468281c7192510f62a183ef15563092069c59927ae28bc51c8a2d0a9a4b8c9ed9379136e28c406989be88731d4c6a244319a7a01b456a43fd87fa3cca146ce33051a090c1258ebc851b)) (q (ReplayFast.packedGroup 6 0x28419a80a31c66097477f8f291d7a3b941e781bb042e085478e8e531be9028e483830305fa028418a8077008a0c2405e80a31c7902f67618eaf1d4e0d8400585a88147241c17e80a1008a028c72040a79e0e13c40538efa81470c5405182351dad029e10b81ba81470f3c1b0800b0711028603b8045006a241c17e8309060615e42bb84f1014238cc1c082351dfe3ca475e8ee51dae0f3c1b08c64814301dc0228035120e0bf4181825d1dfe3af47728ed7079e028418b8e86814314a428f8dd51d72113203bc1eb008b026c294851f0142011414694c500ee042c130844c808b241c022809b0a52147c456844d088e04d41c740a181ea241a04ec05b005101de0de84f70a52147c224844704ce01dc053409b813611cc02684d109a602746fc828c813b15dc8b68749005d026e2ba85290a3e11dc224844704ce08d204ac5c702f901c60d78034807300d4454809502ca00e4167810d01fe065c15383c30146041c061809d0922096c0a092790896095426b8413026100e6454803500e200e428f857925260a2404d40718012025201cc035007202541eb810f007e06641d1912d244e01c41b282690e6901c604a8035021e00fc63e80bd225a0e8c01c83d70e5e1d0417c813f01424d8c03880dc827f00e4087803507461cbc17c809507ae00fc63e80bd225a0594454800103661b641a8813f06ae3bc40c541b380720be401c809507ae00fc8968098821f025401a803903364b5c61c83d7021e0ab41e1808124f2075c050936301bb0d9c06e81b31795075e01c8095006a066c156808125ae30e40d2c3d701330d9c04c410f806a0f941708039012a043c0cd829100860d0496b8c3907ae059445486d70db2167c000844b006a0d441ab82fb0e0e062e210834d06ce037412d839908f210a450a8a21165e2f12087d2d70072025401a81970db2167c70b836500260f5c454810f05f60d9c1ce41658072025401a810906ae0a020aece1714cd025670b8094824f302c1c38bc6821f0d441724095806a011e454879680730f8470b8047006a043c0cb83c30976028c3a282950be6179c2f880390212043407f80c3013a112c2488094807300d40878197008e4acc0cd803f07d212ec1e18745052a17cc0518e17013a00e2087d2e91c2e37844548035021e078c1f283e111b607bc0d28bf8821f00d41f28047255e22a4189815d061a00fc09a83e107ba01fc36b86d9064a0004778825b211e03741a681a508522fa2023c3e10bde00d41d680470e820f7470b8009021e508c0cd8579024e0ed4aa082e70db20f94a23803124b2167c6148177006e010c000844b069a11e418581d7064a4104123902e824f011c087819b0afa15e4a1180091c2e17bc01a83ad0e82198c09383e5288e4964020803982ca2d5c01c825a824f011c331810f033606240c5857d1daa385c2f78035075a042408680ff015a030c0188491012a198c2dd81270aaa0954939844a824f49e4227410f8012011c70b85ef006a0eb43a0803f03320c248fa810f0c86198c9138a4d11ea14a40008e33048e049c084810d28b211240a08e68824f0fa401c8b571cd1043e01a8309007e00240238e170e8217bcaa082e70db2511c2cf809b824e000204ac14104b5011e2f7803506ca4a342f7803502fa473431f86410c8619142e388a9024a53bc2788035032e0d940f180b5061623b404a8189031a0f849bc83dd0de2236c16786d904fe498c193841707ca026c993810f0002011c5fc94630422084c0ef4047810e00d40d2834d1f9a011ca4c4283a44e05f213fc3290e29037606e909684f70d2426389d8843b3f147d8824b1f1105368a481831fbd00e624b814d1d6e00e209cd08d20a604e410e81f704ce40fa137c5f307b1096e8319095048e40ea126c1351c6904e609c908c843b423482982031ea904e682982052159046e187811b02710196296852909ee01920f4c39507c502ee754833704a602ea047c0db011e07a4113821d0406092c86042279eba092c7b440bb81763aa20ecc005215905b69239446826f1d0c01a41279c66091c71640f58be601140d740dda0ca091c454903c8143030c05080c3006a299c01a83c1031a0a22051c1970c862ccc2f79540814300d401081a0813b23c41d7408b8632200c0ce4021806a4f5c01083dd07c20b3c949859f0db61b6404580a101b61c840ec809c81430a241b983e6811700841f0859f0db645b484740718b3e1b643a5402180424de42cc93d700f203d49ed92e30b3e0a9403880a101161b6c36c80a301c21d2c20f834900de186c79c408b806a022c06e82ab00de186c7cb86d504c20daa06ec035083e0da43a592b30ca61b5414480dc8117125c01a808b024e0774037806d15be11ec54886f90505049e36a80350e6e078c1a8865303da385c454887501bb44e438d80dc814301c403c9379054a167c97193db01ea008419d859927ae00d4050873701460f7c1c8813703ba1b540f1816d070e049c1d880e103da22a41fe887504f505b67d8871b1f6d04de01a8adf0df203841138047053a3ff2051c6d901c20774113826f15be1be4807873d20250286038859f092e4f6c03c80f50042166405082970db21d2c6c28b7119561a349e940a180e201e49bc82a525c6166401a80a117c62b7c4fc40a1a7ae166419d937900f203d49ed92e300e2) (ReplayFast.packedGroup 6 0x377c171874b006a01dc0cd40dd82ca08da04cc0990496090c8b54099a25e09448a340818062014604080b3044201341f080510cda0682040c0b30442013404082a5000605fc06e4081809a1e5c04081a504424b841eb819b05f20262040c1a50442013433692df0101069602687970442377c0bf92b305f615fc94d92e103490886113822129b5089e1fd804d16460884a6d940105b50886026866d164602cc0d442138ff20e32108c12d023d07ae6a48a2f1aa22d7c69d8a8715a5078e971827683af098410341d389c200020d7c0790001024601d80910b6206ba0e8c00f058106ee1848e170f2d06e686c8243073504360c68e171c4102c611c8665008e00e433182db0c8a299c11c40478c8a08e4058810d008d06de294863f0452002c61640b18b3e1994331803929b50196a7d803517f200c403280b1078a1d0a001c5950042000a0d9c09307f106b60d680ae836349041b78310835b02040d4419d9bee327a0b5c77d04f61dac0c140818e86025c0b58743012e0f0411d818f07ae020490b41998b56115c070418f83620f720c5c579031a067203ac07528ca062c5888f608317084c2194109821206a20c2c4c52a6105860b091fd04ae49b20bfc3fb00710536002814c82fb25343734177a7e61154421414b82963d448e284272391052e0a58fb90852471a0a5c425029505b68298251208505ae1ed824f01f105962d983d8826b0944125902082370f6409a82c70b6a046a0afc2431f15051e8128243205103ae02e925881030be401a92d7033608dc2e1808080eb51941088074816319b401c400f8d42536c3ad800f25c60dda007c6a129b61d6c0af80b10ec606dc6a8881d28020b0c00f806d001e2da4075804c801f500440e858f2846167c949800f009a02ac239851f02fe0fac0a3874a81631d8c35094db0eb6057c058801f02ca2da49bc93631ac60b0c007818481631a84a6d875b036e117c8fd85a726f2167c9c882c31ab6358c34280b109c6063a0b2c6a129b61d6c0db81651ab63a04161816d0ca605dc6b1816b0dee4abc687937504c61ea20b6c6a129b61d6c0db81651ab63a04161874b26ee1bdc68793750f521894475816c82ef1a84a6d8eb5036d05b675a8d6282d74de46448d6282cb05140e988270f624eb464e4147861203720a0c73b0e7a42d209fd1591f0a109c8ad4131837a0704591410f88e6065a083c027083903ee1ec804102d9032e8b6874a80fb03bc065807c81eb3cfc7a582531ea90376196822704a6091c7c540db85e605f2069cd3b093e34f2065c49f096a0a2c3af8db8817b01f425a84b105de029e3af8d8c81470ce46a040a1a6ee0faa04dc40505fd01d6102821b1eb501a601a83e505ad000e97193630005017e0ee816b0439012607e8032803f007c03e8595003e0124042802701a5012600f87630eb628e2010c75b004201a200fc01f006a01240da80d526c64a4c9eb800d27b6008429e855314a6275c52e89c5148e29cc4df858d0cb60fbc0a282f109de06b2024c04900be1654042875b00be167c2ca808500ea163c01a92930a3e05fc23980350e96377c0cd83c500ef0c243a14075a6c6291c2cf849726f226fc01a803914a61d2c32c86f727410126032804926c64f5c9bc800d27b600845238a53137e275c52e8a2907de162427781810e520e5a024c065003e00d402489c114d622ec51280a114320d1c04d89d302b6508c03a807701720f14055812f04460afc018866d00660a3c14c83d701b5026e024801f1382028450c8065144a0e840518a59028e29ac385809b1419028e45d851500ed028601a80650092289445d8a6b0e16007c4e0929f06a2274c1e28a0d1542051404d8a590a2a00e415f8031069e036a04dc1811976032c1bd404980ca007c01a875d138a28a42a587290a1e26fc2c1804909724a7c1a889d729560e9c0c0931304461ea43f8862506da0b74018823280931d7401a8065003e271403b929b0cda15fc3a583c5009101de01c8ddf0e9600d41448049a5be0afc018834301b5007e97181b50092007a032d377253a00e2024d2e3036a017c1aa8031006a012494c80b502ee15fc94d9446809315e494c4045808a17cc89d4045808a0bf44834045808a15e42bb8df9070101160f580491c660194184804504963902022c045115a15dc3a480491c663b5c38f8eff1e520d8439d8d3880cb01148b6830e809307ac02081bd13e6025c22d81cb0b660ea403240458af20742005c00b025613c40268048801715e42bb890706060c2417e8045006a01dc05180a101ba026c7578ea719c6081c719838106c234445e6838d067a002c3fa409b920e0c0c18482fd008a01dc05180a101ba194c2bc809b014e085c10a81fd01f6106c3038f1b123e37ea053c0a3008a00d448382fd061215e42bb84f1014e081c719838103762f0c78383611db5029e483830306120bf402280770146028407a80dc8137026c483830306120bf402280770146028406e8035040e38cc05380f517b9029e01a8217042a03d46a980a7017a3b347698de508c2110c76840a79de6029c6f5846108863bda07ac3cf1c81037676e8eab1dd63b1c39f80bd040e38ca05ec0350af215dc1108361070234445e6838d053e06e43fa40a3808a241c1848577046a1d22050c077008a00d448382fd06120c0c278852b0a5a))) (q (q (ReplayFast.packedGroup 6 0x26a0e2c00303d506ee00181d0821b000c086407d800601f205ec003017906d600181d48363000c21841ad80060af2078c00301e105660018158827b000c09e40df8006037a077c00301dd06a60018a00834f000c63641a580061df20d1c0030345067e0018c7e833b000c62d419980063172089c0030225065600183ca8327000c31e418f80060efa0c2c0030389060e0018de282ff000c4b3417b800625aa0b3c00312c505960018d4e82c7000c6ad4161800635520afc0031ab1053e0018ad4829b000c683414780062d8209cc0031aad04de0018ad68263000c6b1412d80063572093c0031add04960018d648247000c6b8411b8006354a087c00315a5041e0018ada8203000c56e40fd80062a2a07dc0031a1d03de0018ac481eb000c1de40eb80060ee206ec003193d035e0018c9a81ab000c5b440d380062d92062c00316cd030e0018b628177000c5a940b980062daa05ac00314f102ae0018358814f000c6b640a3800635a204ec0031ac102660018d0c812b000c710408f8006009c0ce4077816601da045c1310dde1b9c14d86e280ef04ac03b4081800609ca03bc475015e01d600181a880e7000c08340718012257c6ef406b8af61d1a022c01f008a000c3a586f70a8e130464b8b63127e4ddc6844045800602fc3a586f7003e170425685850a8e13042cb8c9710aa01143ca8ad70ad60a845ea40699e5a3f642138fdc807301e4006403180621d8c01c80310ebe363a02fc195046100e601880270071012601381e28063000c051800300d234ec038803125c62b4402f8b5d009228b40398d4700d61c943978d03030222442c48eb51a7d01ae001805f16ba01a469d80710062012451680d308aa031c0398d470576204c3c6806b1a861d1c3a282d50ca6119c07b846907da0a5c2c481bb0a1634fa039c003087101260018079009101c600180710872351a038c00325c62b4402f8b5d00e2340c0c0872926ea0e9c3d48049000601a469d92e315a2017c5ae814509964f1c6a285a11a7e1c2c2918435085501c6001805f0e5e04343a3406b80060b0a007c003001d01a600193d7009101961c3909880bf000c080800d0093003c6a1404593e2053ca1180d7025900e63b28003014e350201ac0b7013900c60018d3d006235fc01387631b0100c600187651a7900be2f78282804308dc591401d8e8616e404a401b828a4b2a004c00329b500160d38003803600240018005016600e49bb802e8037000c0048005016600e49bb8035059e5184052801b1646093c1ed801d063208ec0d8401b800602b416780b3007200d403882611561005604c8163028d002606180038036000c00483c50069002600192e10011000e00a80050036000c01a8e17035a007604b818d006a048c74191cc802b006c9bc859f25264d8c97182a50a3e00542c78003006a4f5c01c8289035a06348e68160802b000c01a8015021e03d200dc01b02fe006c01c800300a200bc00d8009000600d400e83d70f2d007601c93d7000a09a496b401b800604da004c01b003a00149bb801b0006002400e8005006a552c0da818502f62fe406280bb08b203ac047400987ba00740028375031a00840e0803500120a22010c01d000a006c9bb401d8036000c09b83dd0b1e00d447e808a803705fc00280390006385c02883dd031a3a0c246801b06e2002200dc381061a1cc47934009800a0fdc0558003006a00bc1f092d7003602d4004401b800a000c01a84f10036067c8e6818e803700041248e3308e61b340c281b502f6091c0cc80c51c0100260c682d308de0e0418081ac800700d41ec85b3033e000c97180351152000c1ab800907b9000e00d8035115200841ee8003001300141d883c7006a04e40324003803600841ee8035001201141ec85f704c222a40958031000624bc00e828126c608740ee80fb00be3cdc6d883b327b6372c0c182711b25008601a83d90bee098402088a9006206f41eb830305ee0de4002800300d2007640e93d7010e017a00dcff70069005606a801500da0a1200ac59500420992002c005002a09bc01a4015806a00543cb803505a2001200ac005006a0b4400080050072020401a804900e6005400e80b3005e0dfc5fc81b50db21b34035825b069a02e425480fd0036121200ec35700ed005601a801d0b7217040df80150b8e172c45b821f11ca245436682cf0dae01fc464852f00ea01ac1eb828680e701240008035070e001401c80810939012600080050072020401a8049070e0e72024c035000a00e40408001024e01cc1eb804900ef04941264049800a00e40408001006a049c03983d71a66059c4d0803908be00d46e8802f069e0894a9686d700d613b405580b903be0124a984073934234cc00080050072117c01a946907ba064c0b38351171237444b98181044a0794a96400582ca00d40af807305ee0c14181812b0002001463390a5216a242c843407381ba057c456804102ca01dc01a81a5059e04ac8b680731dda076c08d845925da157404183e523ce0532039d16d006a04ac16788ad008206f403982812a5603f48f38033029901ce456803500ca2a8c0ec821b00e504e60028138834b01dc017415f82ca04da09ac1352132408c1229026828f051c0af8f98828f092c1288f7e826b04d40a340dd806a3fa401a80dd015d05961e0803480ef) (ReplayFast.packedGroup 6 0x149c06f802880d70004006872f0e8a17bc0354015802a025c0b780a0802b22a400a406b87f606da00ac00d0022000c3a58309060a003c09a823f002a09da006c001001a008e00180231fd20b7c011c02302de22a4001879680bb2e2c3af80c4800b4f5c000400380ea000c002400d804e01c403593d70b324a4c2a983ff0a7a167c24b8031001a007c97193db00ee01cc0d8805d02c101ce00f807d00e604da03ed3eb1042203c2058a87066204c203bc031003e02d4061814700da06941be40718b32003497193db27ae01c2035d37900d501c601381c480d701ac2cc93d7272200c400692e327b601c4166807700fa01cc1fa8aee80fb2bd43b58af280e7007c063807280ef304c57d407387de27ea038c031003e043c0d68137029e041c04488ae80d74f6c00680e10b3200c400f806d0b3e021c0b58f2c80bb14cc1f78279292206947ec4047a31a3e7c213918e808b40cc79f80e91f99002e7ac93f920fd002603080f503710006040800900024a7439780ef255e02a49bb818d09421bdc2f786530cc6394406d81b5008a007c64480310c4e06143319335008e13243f9851f001654640e486d90481011e3138411293a111c01b851f023901169bb80a90e5e0b24086400180ba0204004807302264c8c287800102ce0734179804500060b2402380d31e5601ac34984cf0dca0f140d180f50c4e088c9c8819f22b101ae040805d00e6044c004850f036a011402380ef0002059c16480d30302028c03881a2808b01cc00080450272007c02e811301461c2c03e8081001219b403b806b297e00c40e381a280fb068c077807d01650116040805d00e6044c004850f036a13bc00087292646059c0e682f30d26105428a80ef0b120114069818101160fa4004808100e6044c991800102ce073428781b509de1ca41798693082a14540778589008a034c0c08ec1011702040048b0b092a02f4229939d01810116040800900ba01cc991800102ce073417984150d2614544aa818707ca0a8a000c75d0102017403981130012143c0da800102c6011400f84a92762212c5d0808b01de19b403b806b297e00c45dc81a28117115408181a2808b1ca4004817b0102143c0da82c9008e0354077818102a90006040800900ba0004039932302f60734179850f036a145420a80ef008a000c16484cf019e03d4030825f07b206e2022c4150d2614fc2c1801f096a4e04426881501822e6c24a8031008a0fbc329883680e70174000838301fd0176040800912be1d2c035805d092e01cc4c593230e06001c02681cd04b251cc03e407380ba125c040800912be01ac03985b10b664f249a8817d0dba007c026869f01364da4238853100a615749934073892e0204004895f0e961d1c026808b01de000c00f807d096a059c18d407182721c2c394840e80bb0204004895f0e961bdc03587470e4a1cb402680ef00ba054c70581b5000e007c5468195131601cc038803106421d942c484ef028600041e4875f1b721a3406480b30a3205dc1b1829280e31304037854111d60fbc2d1882b1062186c5d088110f262ee421682b11b72102405f853880bb0294038805c816711543468cbb01924d0a038c75d02cd0176040800912be1d2c038819b0602016c08987470e561cb405980d9047a017407a836680bb066c180815b01d61c4c0cd803f0596017496f8148816702049918008814b0294058c007003d0296004808112be382c0da817b01461d2c02680ef0dee01ac9d884c1109600c45d0832102c6115408181a880f31574018405d8356066c02e81b280e70b6459c4067812e061407c4003800601e40404003802e000c397818d012a000c9bb894d004605ba001c017129a03d41e280610006032c0f44003802e01844a680f50dae1b64001850f1de209540a5803080c3056409e40478cda01dc26c942f0e8d01068388f4b0432425a00ec0e70341004600e8005002100767a5807300010046008801d0be211d40db81c1002200740de843a807b1134018401d800200440208067008e179c00e85f300c202c48ef80a501ce16542c791fb23e6133401880850d2a0644076803d161e1abc61c913880cf06bc02040478166011c03040418382007c00880410386062c076916f006206f400881c322e6435c7c8806708e6065c05895410bde45e40e98c7d007e08b481341d3803e024c02741c388e6179c36a81b7aa8202c40cb4041802211cc02085f318fa06140e186d52a8206dc1d541c380220614239804118fa17cc00f818b01da3abc01883ab037b136c0004011830a00440de801f03163aba008c0111fd106f60de81c18b3e00020dec1d30002165407381d8832337ac77984271df5062e159829d055e035c073800127ae4f6c00683e52966013a0bcd26b1e9501ce03c859900e5054e004808112be4ddc07fc75f0eca34c2078cf4b1e861e0c7a98f591eaa18ec35d8108810f4b8c2cc84e1010d037e00c809302a5011e00380472a81034681b820d212d02b60cd8573031500f67da91b1084e46f200ec44b007a00c200bc0a5015a034400e817901e2005a00ec0b3000e06f40e0801d030e07040de81c3000e2d043cb80ff01bd03c60c383f901e1054e0a9819083b3003c04241d58ab200c20e8d219006104262ed873f04261972039d2e300e5000e001810882d7000c0b5409b8006)) (q (ReplayFast.packedGroup 6 0x5d401f8087002d009e00480250062007c0138175010e002401f8017802e0002013c02325a240d2012d2930001008e00e802320860824817402383fa07dc8194021801200c401f86e3000202142ad8086803f075c004401d8012394c00486071882002400f80230bda007430380250002336401040258bda0f6400382b90161007600480230bda181c00e80271fa6007c45483d903ae114483d905720ea02342ee81ed20ae18ec8388025045e1f4c19587850d422e92012d07120ae50cc1af832520e5008e0048607004640cc012906f041e3c6c7a24025804638dc71c80090c0e1edc6ea8f1b03de3d1400f8063004a178c0378048804700243038023004e3c6c00f40278f6e0022011c009004e2c8c2f386070daa001c49482b900460002002c005000d007e203801e804f009c0ae80ae804f009c00487b70c0e02c478d8045041608247a440278012181ca9e801d001237743db8607037e009c0c69217240a09d42f485e7015e02c402282b50542037410581dc804f00740048ddd0f6e30e405780b1008a013c105802d1e9900767298009801200ec02081050096248401a88b1004e00f401b8057037e2c8c04b802909ee00740158058806b00ec020804b124204140048e1714ce01741068e2f1c5a00dc02b81bf016200d4148807f02e6047c0ba8171063a4e0a02ec04114ce041401d804b1242015c0df80d1001241944588033004e0d7c01a800d02324b5a025c20103ea40f2016c00d06ba00b2020c8a900960194004805d008204cc42d82070065010602e804b00ca00240208207116200ca020c05d00ca00ec0048041040e0c140788219215a42c4842806b20c901760048303015a299a025c03b009622a402e825102da0804856405d801200ec03288a9060a0174025830305d2019c100904520a61aec0358207208101ae1b0863b0211019e8569051210a081c832826b06c21f3c60c406585ee002202ed055040242c201dc00920f200ec82181fb206622a40fd90331bf2415c533830520fe1754838907b0c761cfc17b906d28661bb4084838d0c2e220201dce371c72002401e803b063e00cc6fc810500ae00ac70b805981ca016201dc03d20e2002475c87d1020a41f401d88a91bf20c1483d8133286641fc31c8108807b002418e82f71d72041201dc1f1012204ac04f803d00f202aa004d4a51152002483c906f04363d14102904300ae00ac099800920f241bc10d8f45040a410c02b802b0dbe001a004c009042e080403d904700ae00ec015808300b100eea528009042e01ec01d8201208e015c71e8e3f00fe017403c80650012085ca52807b0402411c02b803b00fe017403c81f302a24baa004d4a5211608540fe8f5320a2015c0f7803b0c120164041860900b2015c7258e4d00fe017400480658c16054475c4059819a1b840034049810a0002019c36706f20032016c02d126a5402016c1bf005a015c01b83231872025c01480af010201fc058402d9faa41b47a380e9064630e405780b0804f427c81c820d20e500760c18e431c760d74006c001003a03ec006800f000d0036006803927b6004c05d814d150e005a00ec001001e009c0034017810a167a009c02103a1003600680010026012407b40138ec603da003c00103c6004c00b8007030e508c949859f26f2048429381d5092e475c0d5806d017e03cc02c878f0f22371c312879f0a0205a46d68947009a11cc1db81cb003a3fa2009c00111fa019c009800702fe005c0009423016e016c019812f06664a4c2cf802d03a9004e0098099000601ac03b8065024d019e033804d002602640018127070e005c06b801d053a088c8984013802e001c94a801280cf019c0264017802e001a009c00700e2059400092e32526508c9bc82770026075409086fb013901c603881ba8117039c8a2405d81ce0172016c0e7005901fe073807e8113039c63e408781ce23fa03ac0e700e9007e088801e810b138400f40838216007a00bc017003d02060c4821080fb000c071407780060662039c05f0e9501c600186aa80d7000c0cb405f8006257a02ec4190105014620c8400807f10643194031888a00c2012c43f0061006e22180308013110401840078376001c00180b0800f0034001804d00121cbc0d380e700ba09dc00380991b3a1c9405387a90302006c000882b1016051401281650a1e02749d7815f1d0200c40c9806d259623ac39092ba80130174003827700360004415814501ae4eb43d68823007e0024287809c807f000c1ea4009800e029c0b2800902be1d1474086f7033a515200dc277028a0d2c00d4025800e01743cd834b047e09dc0a2801ba75a035a003c007004a017400092e304ee1654042850f00360e4c13640258ebe34d200dc75f1b8d001e00092e304ee1cbc6f3818d00064ddc08b800706760cfc4a380b705d63c341a2805f0129001e00092e30006001c00f82770d5601743af8145000233446d693ad0f561eb43cf8823003600240188e811895008e01884dd003d008626d8030802b000c16a4009893e3f1a001c0030012377c3a3874b0e5a1cbc13e80208027251c13b833f068e029a004ce17001222a4028400da5c60002004c02300120f9400092e3264d002600a800300121d1c0128b228013000400a800d0022008c001806b078a01441f28013054e0024a119293007e) (q (ReplayFast.packedGroup 5 0x14003803d010e05e2003c0050002004c9718039003a007c0f08087009d001600280010006016c00e8009288a079c2cf8037006a00fc00992e3003e021c008937900524a4c28f80390b1e0784006873b00163c9c3779241000d002600880030002016c949851f002600e400e858f003e002400a80411a160c240128b2280130004971800908460024043873d02ae41ec03683d301f90046000801326f2000c014859f25c600e400e801f007a00ec0e780870022005c00a802d005600bc685813f06c20c04023401780024b8c043800d0e7a466c0ab40118002007401c801f002601040a0800d83c20d2403440078002004c971801f010e007401c81e1004e00c40118f310085000e000801325c6007c003801100ea000a003c0050035000e002800100264de42cf8497252614f4001800d000e147c971801f0e760e1c019819b0276022400c80930116002c00b8309015d001e0028001003a007c003811b024a048c096871d27b9003600280012526147c00e858f003e0abc838838307920f44013907320de0c0c0068796803f00040228020800b003c0024007803e001a009c013000d011604280068087023c003404180e6001a01cc039000d00fe02f8006802b0054003400d956a003201ec6db000d00ee36c8006806f1b2c00340358daa001a019c18d001900c61ad80f4804701b40378022805f4ddc006402da6ee03d2015c39100fa0182014c043009a0142012d3771bbe04a2011ca99070a03f200fd3db025a4b8c01c810114ee02e200ed3db000d006e01b808b0032022200bc003030a00ba004c01d002e299c00d801f0046002401281ff2092410482788a9060a414c17b90550d8201ac82240258036007c01183030049002600d801f00460c0c0048025804a009e96b800c804b005c011801b003e0bdca1940098036007c00e81ff001222a48294009803a002400d801f00460c0c80a80172082412418282f708a24154822904d0bb61cfc27e83610dda1bfc90e81148047006c00e802303fe0854823402380360074821820320dd006e00d8009007e006c00380250572008c04180270011009601180090036498483b8025004f00c42d08000804b006c003801714ce12f405840239e8a006c00382b9002e299c058401b803600862cf800080371a8400b80090d9e1b5459184510046006c1c5808300a60154043802500424baa012c2f706a6063c0194023802e299c591801d1e863d2c7a28f411eae3d547a7815703fa17748f08f4910d20bdc90987830455005e00e8009002e075c17a801f803e07e40ff9032803f007448d9042802f0074004801f004600940188027208e) (ReplayFast.packedGroup 0 0x1e000400992e3003e167c9bc80030052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31066 : (runProg 6 (evenMask 217) (s31066,get4 s31066 0) p31066).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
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
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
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
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h63 h64 h70 h78 h80 h84 h87 h90 h94 h110 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31066 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3633,(R Z7128 u94 94),(R u1 Z3 1)⟩,⟨Z996,(R Z4814 u87 87),Z996,Z996⟩,⟨Z1779,(R Z5404 u84 84),Z1779,Z1779⟩,⟨(R u49 Z2588 49),Z6110,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z189,Z3845,(R (R (R Z7344 u16 16) u80 80) u94 94),Z189⟩,⟨Z1160,Z4935,Z1160,Z1160⟩,⟨(R Z2018 u47 47),(R Z5528 u87 87),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2786,Z6376,Z2786,Z2786⟩⟩,⟨⟨(R u70 Z383 70),(R Z4270 u84 84),Z7489,(R u70 Z383 70)⟩,⟨(R u90 Z1343 90),(R Z5048 u124 124),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2177,(R Z5705 u124 124),Z2177,Z2177⟩,⟨(R Z2972 u26 26),(R Z6588 u94 94),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u45 Z634 45),Z4624,Z7675,(R u45 Z634 45)⟩,⟨(R Z1517 u94 94),(R Z5300 u124 124),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R (R u109 Z2328 109) u110 110),Z5798,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3325,Z6808,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3683,Z7215,(R u65 Z28 65)⟩,⟨Z1042,Z4850,Z1042,Z1042⟩,⟨Z1847,(R Z5427 u87 87),Z1847,Z1847⟩,⟨Z2651,Z6188,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z237 65),Z3884,(R (R Z7374 u16 16) u80 80),(R u65 Z237 65)⟩,⟨Z1207,Z4958,Z1207,Z1207⟩,⟨Z2054,(R Z5552 u87 87),Z2054,Z2054⟩,⟨Z2840,Z6436,Z2840,Z2840⟩⟩,⟨⟨Z459,(R Z4358 u124 124),(R Z7533 u94 94),Z459⟩,⟨Z1394,(R Z5208 u87 87),Z1394,Z1394⟩,⟨(R u107 Z2227 107),(R Z5729 u124 124),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u64 Z3070 64),Z6680,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4702,(R Z7770 u94 94),(R (R Z747 u16 16) u47 47)⟩,⟨(R u63 Z1585 63),(R (R Z5324 u84 84) u124 124),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R (R Z2486 u80 80) u128 128),Z5824,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3436,(R Z6839 u94 94),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3735,(R (R Z7307 u16 16) u80 80),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1096,Z4870,Z1096,Z1096⟩,⟨Z1881,Z5469,Z1881,Z1881⟩,⟨(R u113 Z2712 113),(R (R (R Z6258 u16 16) u80 80) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z302,(R Z4037 u124 124),Z7407,Z302⟩,⟨Z1224,(R Z4999 u124 124),Z1224,Z1224⟩,⟨Z2072,(R Z5570 u87 87),Z2072,Z2072⟩,⟨Z2856,Z6484,Z2856,Z2856⟩⟩,⟨⟨(R u90 Z505 90),(R Z4416 u87 87),(R Z7579 u94 94),(R u90 Z505 90)⟩,⟨Z1420,(R Z5230 u87 87),Z1420,Z1420⟩,⟨(R u43 Z2244 43),Z5756,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3189,(R (R Z6765 u16 16) u80 80),Z3189,Z3189⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4746,(R Z7791 u94 94),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1624 u87 87) u127 127),(R Z5361 u84 84),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u113 Z2514 113),Z5853,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3500,Z6865,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3795,(R (R Z7325 u16 16) u80 80),(R u65 Z128 65)⟩,⟨(R u70 Z1133 70),Z4889,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1955,(R Z5491 u124 124),Z1955,Z1955⟩,⟨Z2758,Z6312,Z2758,Z2758⟩⟩,⟨⟨(R Z350 u87 87),(R Z4110 u124 124),(R Z7435 u94 94),(R Z350 u87 87)⟩,⟨Z1267,Z5024,Z1267,Z1267⟩,⟨Z2095,Z5668,Z2095,Z2095⟩,⟨Z2889,Z6540,Z2889,Z2889⟩⟩,⟨⟨Z567,Z4568,Z7628,Z567⟩,⟨Z1471,Z5270,Z1471,Z1471⟩,⟨(R u45 Z2301 45),Z5775,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u64 (R u63 Z3272 63) 64),Z6783,(R u64 (R u63 Z3272 63) 64),(R u64 (R u63 Z3272 63) 64)⟩⟩,⟨⟨Z958,(R Z4790 u84 84),Z958,Z958⟩,⟨(R (R (R Z1677 u80 80) u94 94) u128 128),(R Z5383 u84 84),(R (R (R Z1677 u80 80) u94 94) u128 128),(R (R (R Z1677 u80 80) u94 94) u128 128)⟩,⟨(R u49 Z2530 49),Z5980,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3553,(R (R Z7065 u16 16) u80 80),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3641,(R Z7140 u94 94),(R u1 Z9 1)⟩,⟨Z1000,(R Z4818 u87 87),Z1000,Z1000⟩,⟨Z1784,(R (R Z5409 u84 84) u124 124),Z1784,Z1784⟩,⟨(R u113 Z2614 113),Z6124,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3858,(R (R (R Z7353 u16 16) u80 80) u94 94),(R Z193 u84 84)⟩,⟨Z1164,(R Z4941 u84 84),Z1164,Z1164⟩,⟨Z2032,(R Z5535 u87 87),Z2032,Z2032⟩,⟨Z2797,Z6388,Z2797,Z2797⟩⟩,⟨⟨(R u70 Z391 70),(R Z4284 u84 84),Z7501,(R u70 Z391 70)⟩,⟨(R u90 Z1353 90),(R Z5054 u124 124),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R Z2202 u110 110),Z5711,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R Z2993 u124 124),(R Z6596 u94 94),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4644,Z7683,(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1540 u14 14) u26 26),Z5305,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u45 Z2334 45),(R Z5804 u124 124),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3339,Z6813,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3691,Z7234,(R u65 Z34 65)⟩,⟨Z1063,(R Z4856 u124 124),Z1063,Z1063⟩,⟨Z1856,Z5446,Z1856,Z1856⟩,⟨Z2666,Z6216,Z2666,Z2666⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R Z3918 u87 87),(R (R Z7384 u16 16) u80 80),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1212,Z4962,Z1212,Z1212⟩,⟨Z2058,(R (R Z5556 u87 87) u124 124),Z2058,Z2058⟩,⟨Z2844,Z6452,Z2844,Z2844⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4384 u87 87),(R Z7537 u94 94),(R (R Z484 u14 14) u26 26)⟩,⟨Z1399,Z5213,Z1399,Z1399⟩,⟨(R u107 Z2232 107),Z5739,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u63 (R u45 Z3121 45) 63),Z6694,(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩,⟨⟨Z767,(R Z4712 u124 124),(R Z7774 u94 94),Z767⟩,⟨Z1589,(R (R Z5331 u84 84) u87 87),Z1589,Z1589⟩,⟨(R u49 Z2495 49),(R Z5829 u124 124),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3462,Z6846,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,(R (R (R Z7311 u16 16) u80 80) u94 94),(R u65 Z71 65)⟩,⟨Z1102,Z4874,Z1102,Z1102⟩,⟨Z1885,Z5476,Z1885,Z1885⟩,⟨(R u113 Z2719 113),(R (R Z6272 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z310,Z4042,(R Z7414 u94 94),Z310⟩,⟨Z1241,Z5007,Z1241,Z1241⟩,⟨Z2081,(R Z5575 u87 87),Z2081,Z2081⟩,⟨Z2867,Z6496,Z2867,Z2867⟩⟩,⟨⟨(R u43 Z531 43),Z4500,Z7595,(R u43 Z531 43)⟩,⟨Z1430,Z5247,Z1430,Z1430⟩,⟨(R u43 Z2248 43),Z5761,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R Z3209 u94 94) u110 110),(R (R Z6769 u16 16) u80 80),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨(R Z905 u26 26),(R Z4768 u84 84),Z7803,(R Z905 u26 26)⟩,⟨(R u64 Z1629 64),(R Z5369 u84 84),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2518 113),Z5858,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3512,Z6876,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z156,Z3810,(R (R Z7329 u16 16) u80 80),Z156⟩,⟨(R Z1143 u94 94),Z4894,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z1967 u6 6),Z5497,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2771,Z6326,Z2771,Z2771⟩⟩,⟨⟨Z359,(R Z4192 u84 84),Z7451,Z359⟩,⟨(R Z1279 u26 26),Z5030,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2099,Z5683,Z2099,Z2099⟩,⟨Z2893,Z6560,Z2893,Z2893⟩⟩,⟨⟨(R Z588 u16 16),Z4576,Z7647,(R Z588 u16 16)⟩,⟨Z1489,(R Z5274 u124 124),Z1489,Z1489⟩,⟨(R u45 Z2310 45),(R Z5780 u124 124),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u64 Z3276 64),Z6789,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z982,(R Z4794 u84 84),Z982,Z982⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5387 u84 84) u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2550 113),Z5992,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3574,Z7076,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3656,Z7160,(R u65 Z20 65)⟩,⟨Z1004,(R (R Z4823 u87 87) u124 124),Z1004,Z1004⟩,⟨(R u107 Z1818 107),(R (R Z5415 u84 84) u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2628,(R Z6136 u94 94),Z2628,Z2628⟩⟩,⟨⟨(R u1 Z213 1),Z3864,(R (R (R Z7362 u16 16) u80 80) u94 94),(R u1 Z213 1)⟩,⟨Z1168,(R Z4945 u84 84),Z1168,Z1168⟩,⟨Z2046,(R Z5540 u87 87),Z2046,Z2046⟩,⟨Z2816,Z6404,Z2816,Z2816⟩⟩,⟨⟨(R Z404 u80 80),(R Z4300 u84 84),Z7510,(R Z404 u80 80)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z5197 u84 84),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u43 Z2212 43),Z5715,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3041 107),Z6620,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u109 Z659 109),Z4668,(R Z7734 u94 94),(R u109 Z659 109)⟩,⟨Z1572,(R (R Z5313 u84 84) u87 87),Z1572,Z1572⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5812,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3394,(R Z6820 u94 94),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3712,(R (R Z7294 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z1076,Z4861,Z1076,Z1076⟩,⟨Z1863,(R Z5451 u124 124),Z1863,Z1863⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R Z6240 u16 16) u80 80),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z4008,(R (R Z7390 u16 16) u80 80),(R u78 (R u70 Z287 70) 78)⟩,⟨Z1216,(R Z4971 u87 87),Z1216,Z1216⟩,⟨Z2062,(R Z5561 u87 87),Z2062,Z2062⟩,⟨(R u64 Z2848 64),(R Z6460 u94 94),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4400 u87 87),(R Z7569 u94 94),(R u78 Z492 78)⟩,⟨Z1408,Z5217,Z1408,Z1408⟩,⟨(R u107 Z2236 107),(R Z5744 u124 124),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u109 Z3150 109),Z6735,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z775 u80 80),Z4736,(R Z7779 u94 94),(R Z775 u80 80)⟩,⟨Z1599,(R (R Z5335 u84 84) u87 87),Z1599,Z1599⟩,⟨(R u113 Z2506 113),(R Z5835 u124 124),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3467,(R Z6851 u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3761,(R (R Z7315 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z1110,Z4879,Z1110,Z1110⟩,⟨Z1889,Z5481,Z1889,Z1889⟩,⟨Z2731,(R (R Z6284 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z331,Z4080,Z7419,Z331⟩,⟨(R (R Z1248 u84 84) u87 87),Z5012,(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨Z2086,(R (R Z5581 u87 87) u124 124),Z2086,Z2086⟩,⟨Z2873,Z6510,Z2873,Z2873⟩⟩,⟨⟨(R u107 Z548 107),Z4536,(R Z7600 u94 94),(R u107 Z548 107)⟩,⟨(R u90 Z1440 90),Z5256,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2252 43),(R Z5765 u124 124),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u63 (R Z3237 u47 47) 63),(R (R Z6773 u16 16) u80 80),(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩,⟨⟨(R u90 Z926 90),Z4778,Z7837,(R u90 Z926 90)⟩,⟨(R u64 Z1638 64),(R Z5374 u84 84),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨Z2522,(R Z5866 u124 124),Z2522,Z2522⟩,⟨Z3522,(R (R Z7055 u16 16) u80 80),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z161,Z3816,(R (R (R Z7334 u16 16) u80 80) u94 94),Z161⟩,⟨Z1152,Z4899,Z1152,Z1152⟩,⟨(R u70 Z1982 70),(R Z5503 u124 124),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2776,Z6340,Z2776,Z2776⟩⟩,⟨⟨(R (R Z374 u6 6) u16 16),Z4228,(R Z7456 u94 94),(R (R Z374 u6 6) u16 16)⟩,⟨(R u90 Z1286 90),Z5038,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5694,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2928 113),(R Z6572 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z599,Z4592,(R Z7654 u94 94),Z599⟩,⟨Z1505,Z5283,Z1505,Z1505⟩,⟨(R u109 Z2320 109),(R Z5786 u124 124),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 Z3280 64),Z6796,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R Z986 u84 84),(R Z4799 u87 87),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1748,(R Z5393 u84 84),Z1748,Z1748⟩,⟨(R u113 Z2554 113),Z6008,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3591,Z7097,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3675,(R (R (R Z7179 u16 16) u80 80) u94 94),(R u65 Z24 65)⟩,⟨Z1008,Z4844,Z1008,Z1008⟩,⟨Z1837,(R Z5423 u87 87),Z1837,Z1837⟩,⟨Z2647,Z6152,Z2647,Z2647⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3880,(R (R (R Z7366 u16 16) u80 80) u94 94),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1202,(R Z4950 u84 84),Z1202,Z1202⟩,⟨Z2050,(R Z5546 u87 87),Z2050,Z2050⟩,⟨(R Z2836 u87 87),Z6424,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u65 Z440 65),Z4340,Z7526,(R u65 Z440 65)⟩,⟨Z1383,(R Z5202 u84 84),Z1383,Z1383⟩,⟨(R u43 Z2222 43),(R Z5722 u124 124),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u64 Z3057 64),Z6660,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4694,(R Z7738 u94 94),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u63 Z1581 63),(R Z5320 u84 84),(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R (R Z2482 u110 110) u128 128),Z5819,(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩,⟨Z3418,Z6825,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3719,(R (R Z7299 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R Z1091 u87 87),(R Z4865 u124 124),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1875,Z5464,Z1875,Z1875⟩,⟨(R u49 Z2682 49),(R (R Z6248 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z4024,Z7399,(R u78 (R u70 Z291 70) 78)⟩,⟨Z1220,(R Z4975 u87 87),Z1220,Z1220⟩,⟨Z2066,(R Z5566 u87 87),Z2066,Z2066⟩,⟨Z2852,Z6472,Z2852,Z2852⟩⟩,⟨⟨(R u90 Z501 90),(R Z4408 u87 87),Z7573,(R u90 Z501 90)⟩,⟨Z1412,(R Z5223 u87 87),Z1412,Z1412⟩,⟨(R u107 Z2240 107),(R Z5750 u124 124),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u64 Z3169 64),Z6743,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4742,(R Z7785 u94 94),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z5353 u84 84),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u113 Z2510 113),(R Z5844 u124 124),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3493,Z6856,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3767,(R (R Z7321 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z1125,Z4884,Z1125,Z1125⟩,⟨(R u109 Z1930 109),Z5486,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2750,Z6300,Z2750,Z2750⟩⟩,⟨⟨Z344,Z4096,Z7426,Z344⟩,⟨(R (R Z1252 u84 84) u87 87),Z5017,(R (R Z1252 u84 84) u87 87),(R (R Z1252 u84 84) u87 87)⟩,⟨Z2091,Z5658,Z2091,Z2091⟩,⟨Z2882,Z6524,Z2882,Z2882⟩⟩,⟨⟨(R u107 Z557 107),Z4555,Z7605,(R u107 Z557 107)⟩,⟨(R (R Z1464 u84 84) u124 124),Z5264,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u107 Z2273 107),Z5770,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u64 (R u63 Z3268 63) 64),(R (R Z6777 u16 16) u80 80),(R u64 (R u63 Z3268 63) 64),(R u64 (R u63 Z3268 63) 64)⟩⟩,⟨⟨Z941,Z4782,Z941,Z941⟩,⟨(R (R Z1672 u80 80) u94 94),(R Z5378 u84 84),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u49 Z2526 49),(R (R Z5965 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3545,(R (R Z7061 u16 16) u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z178,Z3825,(R (R Z7338 u16 16) u80 80),Z178⟩,⟨Z1156,Z4927,Z1156,Z1156⟩,⟨Z1996,(R Z5522 u87 87),Z1996,Z1996⟩,⟨Z2782,Z6364,Z2782,Z2782⟩⟩,⟨⟨(R Z378 u16 16),Z4240,Z7464,(R Z378 u16 16)⟩,⟨(R u90 Z1336 90),Z5043,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2155,(R Z5699 u124 124),Z2155,Z2155⟩,⟨Z2958,(R Z6580 u94 94),Z2958,Z2958⟩⟩,⟨⟨(R Z614 u80 80),(R Z4609 u124 124),(R Z7658 u94 94),(R Z614 u80 80)⟩,⟨(R Z1513 u94 94),Z5294,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2324 109),Z5792,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3290 64),Z6802,(R u64 Z3290 64),(R u64 Z3290 64)⟩⟩,⟨⟨Z992,Z4806,Z992,Z992⟩,⟨Z1756,(R Z5398 u84 84),Z1756,Z1756⟩,⟨(R u113 Z2558 113),Z6020,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3602,Z7108,Z3602,Z3602⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,(R Z7137 u94 94),(R u1 Z4 1)⟩,⟨Z997,(R Z4815 u87 87),Z997,Z997⟩,⟨Z1780,(R (R Z5405 u84 84) u124 124),Z1780,Z1780⟩,⟨(R u113 Z2602 113),Z6112,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3847,(R (R Z7345 u16 16) u80 80),(R Z190 u84 84)⟩,⟨Z1161,(R Z4937 u84 84),Z1161,Z1161⟩,⟨(R Z2020 u47 47),(R (R Z5529 u87 87) u124 124),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2787,Z6380,Z2787,Z2787⟩⟩,⟨⟨Z385,(R Z4272 u84 84),(R Z7492 u94 94),Z385⟩,⟨(R u90 Z1347 90),Z5049,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2178,Z5708,Z2178,Z2178⟩,⟨(R u90 Z2979 90),(R Z6590 u94 94),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u45 Z637 45),Z4632,Z7678,(R u45 Z637 45)⟩,⟨Z1521,Z5301,Z1521,Z1521⟩,⟨(R u45 Z2330 45),(R Z5799 u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3326,(R Z6809 u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3684,(R Z7218 u94 94),(R u65 Z29 65)⟩,⟨Z1044,Z4853,Z1044,Z1044⟩,⟨Z1849,(R (R Z5428 u87 87) u124 124),Z1849,Z1849⟩,⟨Z2653,Z6204,Z2653,Z2653⟩⟩,⟨⟨(R u65 Z239 65),Z3885,(R (R Z7378 u16 16) u80 80),(R u65 Z239 65)⟩,⟨Z1209,Z4959,Z1209,Z1209⟩,⟨Z2055,(R Z5553 u87 87),Z2055,Z2055⟩,⟨Z2841,Z6440,Z2841,Z2841⟩⟩,⟨⟨Z463,(R Z4360 u124 124),(R Z7534 u94 94),Z463⟩,⟨Z1395,Z5210,Z1395,Z1395⟩,⟨(R u107 Z2228 107),Z5730,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3076,Z6682,Z3076,Z3076⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4704,(R Z7771 u94 94),(R (R Z748 u16 16) u47 47)⟩,⟨Z1586,(R (R Z5328 u84 84) u87 87),Z1586,Z1586⟩,⟨(R u49 Z2490 49),(R Z5825 u124 124),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3437,Z6841,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3737,(R (R Z7308 u16 16) u80 80),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1097,Z4871,Z1097,Z1097⟩,⟨Z1882,(R Z5470 u124 124),Z1882,Z1882⟩,⟨(R u113 Z2713 113),(R (R (R Z6260 u16 16) u80 80) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z305,(R Z4038 u124 124),Z7408,Z305⟩,⟨Z1225,Z5000,Z1225,Z1225⟩,⟨Z2077,(R Z5572 u87 87),Z2077,Z2077⟩,⟨(R u64 Z2857 64),Z6486,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z512,Z4488,(R Z7588 u94 94),Z512⟩,⟨Z1421,(R Z5231 u87 87),Z1421,Z1421⟩,⟨(R u43 Z2245 43),Z5757,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R (R Z3205 u110 110) u128 128),(R (R Z6766 u16 16) u80 80),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4747,(R Z7792 u94 94),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1625,(R Z5363 u84 84),Z1625,Z1625⟩,⟨(R u113 Z2515 113),(R Z5854 u124 124),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3501,Z6869,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3797,(R (R Z7326 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z1134,Z4890,Z1134,Z1134⟩,⟨Z1964,Z5492,Z1964,Z1964⟩,⟨Z2762,(R Z6314 u94 94),Z2762,Z2762⟩⟩,⟨⟨(R Z351 u87 87),(R Z4112 u124 124),(R Z7444 u94 94),(R Z351 u87 87)⟩,⟨(R Z1275 u26 26),Z5025,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2096,Z5676,Z2096,Z2096⟩,⟨(R Z2890 u128 128),Z6552,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z579,Z4570,(R Z7634 u94 94),Z579⟩,⟨Z1474,Z5271,Z1474,Z1474⟩,⟨(R u45 Z2307 45),(R Z5776 u124 124),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u64 (R u63 Z3273 63) 64),(R Z6784 u94 94),(R u64 (R u63 Z3273 63) 64),(R u64 (R u63 Z3273 63) 64)⟩⟩,⟨⟨Z959,(R Z4791 u84 84),Z959,Z959⟩,⟨Z1678,(R Z5384 u84 84),Z1678,Z1678⟩,⟨(R u49 Z2531 49),Z5984,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3555,(R (R Z7066 u16 16) u80 80),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3652,(R Z7141 u94 94),(R u1 Z12 1)⟩,⟨Z1001,(R Z4820 u87 87),Z1001,Z1001⟩,⟨(R u43 Z1789 43),(R Z5410 u84 84),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2616 113),Z6128,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z194,Z3859,(R (R Z7357 u16 16) u80 80),Z194⟩,⟨Z1165,(R Z4942 u84 84),Z1165,Z1165⟩,⟨Z2038,(R Z5537 u87 87),Z2038,Z2038⟩,⟨(R u63 Z2801 63),Z6392,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u70 Z392 70),(R Z4292 u84 84),Z7502,(R u70 Z392 70)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z5193 u84 84),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R Z2203 u110 110),Z5712,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u63 (R u43 Z3005 43) 63),Z6608,(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4656,(R Z7688 u94 94),(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1541 u26 26),(R Z5307 u124 124),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u45 Z2335 45),Z5807,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3357,Z6814,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z35,Z3707,(R Z7257 u94 94),Z35⟩,⟨Z1064,Z4857,Z1064,Z1064⟩,⟨Z1858,Z5448,Z1858,Z1858⟩,⟨(R Z2675 u124 124),Z6220,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3976,(R (R Z7385 u16 16) u80 80),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1213,(R Z4963 u124 124),Z1213,Z1213⟩,⟨Z2059,(R Z5557 u87 87),Z2059,Z2059⟩,⟨(R u64 Z2845 64),Z6454,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z4388 u87 87),Z7557,(R (R Z485 u14 14) u26 26)⟩,⟨Z1401,Z5214,Z1401,Z1401⟩,⟨(R u107 Z2233 107),(R Z5740 u124 124),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u109 Z3137 109),Z6696,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z772 u80 80),Z4716,(R Z7776 u94 94),(R Z772 u80 80)⟩,⟨(R u63 Z1590 63),(R (R Z5332 u84 84) u87 87),(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R u49 Z2496 49),Z5830,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3463,(R Z6848 u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z88,Z3758,(R (R Z7312 u16 16) u80 80),Z88⟩,⟨Z1104,Z4876,Z1104,Z1104⟩,⟨Z1886,Z5477,Z1886,Z1886⟩,⟨(R u113 Z2720 113),(R (R Z6274 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z320,Z4044,Z7415,Z320⟩,⟨Z1242,Z5008,Z1242,Z1242⟩,⟨Z2083,(R Z5577 u87 87),Z2083,Z2083⟩,⟨Z2869,Z6504,Z2869,Z2869⟩⟩,⟨⟨(R u107 Z542 107),(R Z4504 u124 124),(R Z7597 u94 94),(R u107 Z542 107)⟩,⟨Z1431,Z5248,Z1431,Z1431⟩,⟨(R u43 Z2249 43),Z5762,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R (R Z3210 u94 94) u110 110) u128 128),(R (R (R Z6770 u16 16) u80 80) u94 94),(R (R (R Z3210 u94 94) u110 110) u128 128),(R (R (R Z3210 u94 94) u110 110) u128 128)⟩⟩,⟨⟨Z906,Z4769,Z7823,Z906⟩,⟨Z1630,(R (R Z5370 u84 84) u124 124),Z1630,Z1630⟩,⟨(R u113 Z2519 113),(R Z5860 u124 124),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3517,(R Z7044 u94 94),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z158,Z3811,(R (R Z7330 u16 16) u80 80),Z158⟩,⟨Z1149,(R Z4895 u124 124),Z1149,Z1149⟩,⟨(R Z1969 u6 6),Z5499,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2773,Z6332,Z2773,Z2773⟩⟩,⟨⟨Z360,Z4212,(R Z7453 u94 94),Z360⟩,⟨(R u90 Z1281 90),Z5032,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2100,Z5685,Z2100,Z2100⟩,⟨(R u49 Z2895 49),Z6562,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z589,(R Z4578 u124 124),Z7648,Z589⟩,⟨Z1490,Z5275,Z1490,Z1490⟩,⟨(R u45 Z2311 45),Z5781,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u64 Z3277 64),Z6790,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R Z4795 u84 84),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5388 u84 84),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2551 113),(R Z5994 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3575,Z7078,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3671,Z7168,(R u65 Z21 65)⟩,⟨Z1005,(R Z4824 u87 87),Z1005,Z1005⟩,⟨(R u107 Z1819 107),(R Z5419 u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2643,Z6140,Z2643,Z2643⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3866,(R (R (R Z7363 u16 16) u80 80) u94 94),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1172,(R Z4946 u84 84),Z1172,Z1172⟩,⟨Z2047,(R Z5543 u87 87),Z2047,Z2047⟩,⟨Z2819,Z6412,Z2819,Z2819⟩⟩,⟨⟨Z406,(R (R Z4304 u84 84) u124 124),(R Z7513 u94 94),Z406⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z5199 u84 84),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u43 Z2213 43),Z5717,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3045 107),Z6624,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u109 Z660 109),Z4676,(R Z7735 u94 94),(R u109 Z660 109)⟩,⟨Z1575,(R Z5315 u84 84),Z1575,Z1575⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5814 u124 124),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3395,Z6822,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3715,(R (R Z7295 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z1077,Z4862,Z1077,Z1077⟩,⟨Z1869,Z5455,Z1869,Z1869⟩,⟨(R (R Z2679 u84 84) u124 124),(R (R Z6242 u16 16) u80 80),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z4012,(R (R Z7392 u16 16) u80 80),(R u78 (R u70 Z288 70) 78)⟩,⟨Z1217,(R Z4972 u87 87),Z1217,Z1217⟩,⟨Z2063,(R Z5562 u87 87),Z2063,Z2063⟩,⟨(R u64 Z2849 64),Z6464,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4402 u87 87),Z7570,(R u78 Z496 78)⟩,⟨Z1409,Z5218,Z1409,Z1409⟩,⟨(R u107 Z2237 107),Z5745,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u109 Z3151 109),Z6736,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z776,(R Z4737 u87 87),(R Z7782 u94 94),Z776⟩,⟨Z1601,(R (R Z5336 u84 84) u87 87),Z1601,Z1601⟩,⟨(R u113 Z2507 113),Z5839,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3488,(R Z6852 u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3763,(R (R Z7316 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z1113,(R Z4880 u124 124),Z1113,Z1113⟩,⟨Z1890,Z5483,Z1890,Z1890⟩,⟨Z2734,(R (R Z6288 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z333,Z4084,Z7420,Z333⟩,⟨(R (R Z1249 u84 84) u87 87),Z5013,(R (R Z1249 u84 84) u87 87),(R (R Z1249 u84 84) u87 87)⟩,⟨Z2087,(R Z5582 u87 87),Z2087,Z2087⟩,⟨Z2876,Z6514,Z2876,Z2876⟩⟩,⟨⟨(R u107 Z551 107),Z4540,(R Z7601 u94 94),(R u107 Z551 107)⟩,⟨(R u90 Z1442 90),Z5258,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2269 107),Z5766,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u64 (R u63 Z3265 63) 64),(R (R Z6774 u16 16) u80 80),(R u64 (R u63 Z3265 63) 64),(R u64 (R u63 Z3265 63) 64)⟩⟩,⟨⟨(R u90 Z927 90),Z4779,Z7843,(R u90 Z927 90)⟩,⟨(R u64 Z1640 64),(R Z5375 u84 84),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u49 Z2523 49),(R Z5869 u124 124),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3525,(R (R Z7056 u16 16) u80 80),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z164,Z3817,(R (R Z7335 u16 16) u80 80),Z164⟩,⟨Z1153,(R Z4901 u124 124),Z1153,Z1153⟩,⟨(R u70 Z1985 70),Z5504,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2778,Z6352,Z2778,Z2778⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),Z4232,(R Z7457 u94 94),(R (R Z375 u6 6) u16 16)⟩,⟨(R u90 Z1287 90),(R Z5039 u124 124),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5695 u124 124),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2937 113),(R Z6574 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z605,Z4596,(R Z7655 u94 94),Z605⟩,⟨Z1506,Z5286,Z1506,Z1506⟩,⟨(R u109 Z2321 109),Z5789,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 Z3281 64),(R Z6797 u94 94),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨(R Z988 u87 87),Z4803,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1749,(R (R Z5394 u84 84) u124 124),Z1749,Z1749⟩,⟨(R u113 Z2555 113),Z6012,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3593,(R Z7098 u94 94),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3679,(R (R Z7183 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z1009,Z4845,Z1009,Z1009⟩,⟨Z1838,(R Z5424 u87 87),Z1838,Z1838⟩,⟨Z2648,Z6156,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z231 65),Z3881,(R (R (R Z7367 u16 16) u80 80) u94 94),(R u65 Z231 65)⟩,⟨Z1203,(R Z4952 u87 87),Z1203,Z1203⟩,⟨Z2051,(R Z5547 u87 87),Z2051,Z2051⟩,⟨(R (R Z2837 u87 87) u127 127),Z6428,(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4350,Z7527,(R u65 Z446 65)⟩,⟨Z1385,(R Z5204 u84 84),Z1385,Z1385⟩,⟨(R u43 Z2223 43),Z5723,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u64 Z3063 64),Z6664,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),Z4696,Z7759,(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨(R u63 Z1582 63),(R Z5321 u84 84),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R (R Z2483 u80 80) u110 110),(R Z5820 u124 124),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3432,Z6827,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3721,(R (R Z7301 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z1093,Z4866,Z1093,Z1093⟩,⟨Z1876,Z5465,Z1876,Z1876⟩,⟨(R u49 Z2688 49),(R (R Z6252 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z4030,Z7401,(R u78 (R u70 Z293 70) 78)⟩,⟨Z1221,(R (R Z4976 u87 87) u124 124),Z1221,Z1221⟩,⟨Z2067,(R Z5567 u87 87),Z2067,Z2067⟩,⟨Z2853,Z6476,Z2853,Z2853⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R Z4410 u87 87) u124 124),Z7574,(R u90 (R u78 Z502 78) 90)⟩,⟨Z1413,(R Z5224 u87 87),Z1413,Z1413⟩,⟨(R u107 Z2241 107),Z5753,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u64 Z3171 64),Z6745,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4743,(R Z7787 u94 94),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1621 u127 127),(R Z5354 u84 84),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u113 Z2511 113),(R Z5847 u124 124),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3495,Z6858,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3773,(R (R Z7322 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R u70 Z1127 70),Z4885,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u109 Z1931 109),Z5488,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2754,Z6302,Z2754,Z2754⟩⟩,⟨⟨(R Z347 u87 87),Z4100,Z7428,(R Z347 u87 87)⟩,⟨(R Z1253 u84 84),(R Z5018 u124 124),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z2092,Z5659,Z2092,Z2092⟩,⟨Z2885,Z6526,Z2885,Z2885⟩⟩,⟨⟨(R u107 Z558 107),Z4556,Z7607,(R u107 Z558 107)⟩,⟨Z1466,Z5266,Z1466,Z1466⟩,⟨(R u107 Z2275 107),(R Z5771 u124 124),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u64 (R u63 Z3269 63) 64),Z6779,(R u64 (R u63 Z3269 63) 64),(R u64 (R u63 Z3269 63) 64)⟩⟩,⟨⟨Z944,(R Z4784 u84 84),Z944,Z944⟩,⟨(R (R Z1673 u94 94) u128 128),(R (R Z5379 u84 84) u124 124),(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R u49 Z2527 49),(R (R Z5968 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3546,(R (R Z7062 u16 16) u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z182,Z3830,(R (R Z7339 u16 16) u80 80),Z182⟩,⟨Z1157,Z4928,Z1157,Z1157⟩,⟨Z2006,(R Z5525 u87 87),Z2006,Z2006⟩,⟨Z2783,(R Z6366 u94 94),Z2783,Z2783⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),(R Z4244 u124 124),Z7479,(R (R Z379 u6 6) u16 16)⟩,⟨(R u90 Z1337 90),(R Z5044 u124 124),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2173,Z5700,Z2173,Z2173⟩,⟨(R Z2968 u26 26),(R Z6582 u94 94),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4611 u124 124),Z7667,(R Z616 u80 80)⟩,⟨(R Z1514 u94 94),(R Z5295 u124 124),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2325 109),(R Z5793 u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3317,Z6803,Z3317,Z3317⟩⟩,⟨⟨Z993,Z4808,Z993,Z993⟩,⟨Z1768,(R Z5399 u84 84),Z1768,Z1768⟩,⟨Z2575,Z6022,Z2575,Z2575⟩,⟨Z3604,(R Z7109 u94 94),Z3604,Z3604⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3637,(R Z7138 u94 94),(R u1 Z5 1)⟩,⟨Z998,(R Z4816 u87 87),Z998,Z998⟩,⟨Z1781,(R Z5406 u84 84),Z1781,Z1781⟩,⟨(R u113 Z2603 113),Z6116,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3848,(R (R Z7348 u16 16) u80 80),(R Z191 u84 84)⟩,⟨Z1162,(R (R Z4938 u84 84) u87 87),Z1162,Z1162⟩,⟨(R Z2021 u47 47),(R Z5530 u87 87),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R u63 Z2795 63),Z6384,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z386,(R Z4276 u84 84),Z7493,Z386⟩,⟨(R u90 Z1348 90),(R Z5051 u124 124),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2179,Z5709,Z2179,Z2179⟩,⟨(R u90 Z2990 90),(R Z6592 u94 94),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u45 Z638 45),Z4636,Z7679,(R u45 Z638 45)⟩,⟨Z1523,Z5303,Z1523,Z1523⟩,⟨(R u45 Z2331 45),Z5800,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3328,Z6810,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3686,Z7223,(R u65 Z30 65)⟩,⟨Z1050,Z4854,Z1050,Z1050⟩,⟨Z1850,(R Z5429 u87 87),Z1850,Z1850⟩,⟨Z2654,Z6208,Z2654,Z2654⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z3886,(R (R Z7379 u16 16) u80 80),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1210,Z4960,Z1210,Z1210⟩,⟨Z2056,(R Z5554 u87 87),Z2056,Z2056⟩,⟨(R u64 Z2842 64),Z6444,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z474,Z4364,(R Z7535 u94 94),Z474⟩,⟨Z1397,Z5211,Z1397,Z1397⟩,⟨(R u107 Z2229 107),Z5734,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3105,Z6684,Z3105,Z3105⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z4709 u124 124),(R Z7772 u94 94),(R (R Z749 u16 16) u47 47)⟩,⟨(R u63 Z1587 63),(R (R Z5329 u84 84) u87 87),(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R u49 Z2491 49),Z5826,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3439,Z6843,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3738,(R (R Z7309 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z1099,Z4872,Z1099,Z1099⟩,⟨Z1883,Z5474,Z1883,Z1883⟩,⟨(R u113 Z2714 113),(R (R Z6264 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z308,(R Z4039 u124 124),Z7411,Z308⟩,⟨Z1226,Z5002,Z1226,Z1226⟩,⟨Z2078,(R Z5573 u87 87),Z2078,Z2078⟩,⟨(R u64 Z2858 64),Z6488,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u43 Z519 43),Z4496,Z7592,(R u43 Z519 43)⟩,⟨Z1422,(R (R Z5232 u87 87) u124 124),Z1422,Z1422⟩,⟨(R u43 Z2246 43),(R Z5758 u124 124),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R (R Z3207 u94 94) u110 110) u128 128),(R (R Z6767 u16 16) u80 80),(R (R (R Z3207 u94 94) u110 110) u128 128),(R (R (R Z3207 u94 94) u110 110) u128 128)⟩⟩,⟨⟨Z883,(R Z4748 u124 124),Z7797,Z883⟩,⟨Z1626,(R Z5364 u84 84),Z1626,Z1626⟩,⟨(R u113 Z2516 113),Z5855,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3505,Z6874,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z139,Z3799,(R (R Z7327 u16 16) u80 80),Z139⟩,⟨(R u70 Z1137 70),(R Z4891 u124 124),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R Z1965 u6 6),Z5495,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2768,(R Z6316 u94 94),Z2768,Z2768⟩⟩,⟨⟨(R Z352 u87 87),Z4114,Z7448,(R Z352 u87 87)⟩,⟨(R Z1276 u26 26),(R Z5026 u124 124),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2097,(R Z5677 u124 124),Z2097,Z2097⟩,⟨(R Z2891 u128 128),Z6554,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z586 u16 16),Z4572,Z7640,(R Z586 u16 16)⟩,⟨Z1475,Z5272,Z1475,Z1475⟩,⟨(R u45 Z2308 45),Z5777,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u64 (R u63 Z3274 63) 64),Z6785,(R u64 (R u63 Z3274 63) 64),(R u64 (R u63 Z3274 63) 64)⟩⟩,⟨⟨Z960,(R Z4792 u84 84),Z960,Z960⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5385 u84 84),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2532 49),Z5986,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3557,Z7069,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3653,(R Z7142 u94 94),(R u1 Z18 1)⟩,⟨Z1002,(R Z4821 u87 87),Z1002,Z1002⟩,⟨(R u43 Z1802 43),(R (R Z5412 u84 84) u124 124),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2617 113),Z6132,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3861,(R (R Z7358 u16 16) u80 80),(R u1 Z206 1)⟩,⟨Z1166,(R Z4943 u84 84),Z1166,Z1166⟩,⟨Z2043,(R Z5538 u87 87),Z2043,Z2043⟩,⟨(R u63 Z2807 63),Z6394,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u70 Z395 70),(R Z4296 u84 84),(R Z7503 u94 94),(R u70 Z395 70)⟩,⟨(R (R u90 Z1355 90) u94 94),(R (R Z5194 u84 84) u87 87),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R Z2204 u110 110),Z5713,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u43 Z3009 43),Z6612,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4660,Z7705,(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R Z1544 u14 14) u26 26),Z5308,(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u45 Z2337 45),(R Z5808 u124 124),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3392,Z6815,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3708,(R Z7259 u94 94),(R u1 Z38 1)⟩,⟨Z1065,Z4859,Z1065,Z1065⟩,⟨Z1859,Z5449,Z1859,Z1859⟩,⟨(R (R Z2676 u84 84) u124 124),(R (R Z6234 u16 16) u80 80),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z3984,(R (R Z7388 u16 16) u80 80),(R u78 (R u70 Z284 70) 78)⟩,⟨Z1214,Z4964,Z1214,Z1214⟩,⟨Z2060,(R Z5559 u87 87),Z2060,Z2060⟩,⟨Z2846,Z6456,Z2846,Z2846⟩⟩,⟨⟨(R u78 Z486 78),(R Z4392 u87 87),Z7558,(R u78 Z486 78)⟩,⟨Z1404,Z5215,Z1404,Z1404⟩,⟨(R u107 Z2234 107),Z5741,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u109 Z3139 109),(R (R Z6732 u16 16) u80 80),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4724 u124 124),(R Z7777 u94 94),(R Z773 u80 80)⟩,⟨(R u63 Z1591 63),(R (R Z5333 u84 84) u87 87),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u49 Z2499 49),(R Z5832 u124 124),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3464,(R Z6849 u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3759,(R (R Z7313 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z1106,Z4877,Z1106,Z1106⟩,⟨Z1887,(R Z5478 u124 124),Z1887,Z1887⟩,⟨(R u113 Z2725 113),(R (R Z6276 u16 16) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z328,Z4056,Z7417,Z328⟩,⟨Z1243,(R Z5009 u124 124),Z1243,Z1243⟩,⟨Z2084,(R (R Z5578 u87 87) u124 124),Z2084,Z2084⟩,⟨Z2870,Z6506,Z2870,Z2870⟩⟩,⟨⟨(R u107 Z545 107),Z4520,(R Z7598 u94 94),(R u107 Z545 107)⟩,⟨Z1432,Z5253,Z1432,Z1432⟩,⟨(R u43 Z2250 43),Z5763,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u64 (R u63 Z3216 63) 64),(R (R Z6771 u16 16) u80 80),(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩,⟨⟨(R Z907 u26 26),Z4774,Z7833,(R Z907 u26 26)⟩,⟨(R u64 Z1634 64),(R Z5371 u84 84),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2520 113),(R Z5863 u124 124),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3519,(R (R Z7053 u16 16) u80 80),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z159,Z3813,(R (R Z7332 u16 16) u80 80),Z159⟩,⟨Z1150,Z4896,Z1150,Z1150⟩,⟨(R u70 Z1973 70),(R Z5500 u124 124),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2774,Z6334,Z2774,Z2774⟩⟩,⟨⟨Z363,Z4220,(R Z7454 u94 94),Z363⟩,⟨(R u90 Z1283 90),(R Z5033 u124 124),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2101,Z5689,Z2101,Z2101⟩,⟨(R u49 Z2902 49),Z6564,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4580 u124 124),(R Z7652 u94 94),(R Z590 u16 16)⟩,⟨Z1492,Z5281,Z1492,Z1492⟩,⟨(R (R u45 Z2312 45) u47 47),(R Z5783 u124 124),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨(R u64 Z3278 64),Z6793,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R (R Z4796 u84 84) u124 124),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1731,(R Z5390 u84 84),Z1731,Z1731⟩,⟨(R u113 Z2552 113),(R Z5996 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3577,(R Z7086 u94 94),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3672,(R (R Z7174 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z1006,Z4838,Z1006,Z1006⟩,⟨(R u107 Z1827 107),(R Z5420 u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2645,Z6144,Z2645,Z2645⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3868,(R (R (R Z7364 u16 16) u80 80) u94 94),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1173,(R Z4948 u84 84),Z1173,Z1173⟩,⟨Z2048,(R Z5544 u87 87),Z2048,Z2048⟩,⟨(R Z2834 u127 127),(R Z6416 u94 94),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4306 u84 84),Z7517,(R u1 Z414 1)⟩,⟨Z1360,(R Z5200 u84 84),Z1360,Z1360⟩,⟨(R u43 Z2214 43),Z5718,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R Z3047 u124 124) u127 127),Z6640,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u109 Z663 109),Z4680,(R Z7736 u94 94),(R u109 Z663 109)⟩,⟨(R u63 Z1576 63),(R Z5317 u84 84),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨Z2435,Z5817,Z2435,Z2435⟩,⟨Z3399,Z6823,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,(R (R Z7297 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R Z1089 u87 87),Z4863,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1870,Z5459,Z1870,Z1870⟩,⟨(R (R Z2680 u84 84) u124 124),(R (R Z6244 u16 16) u80 80),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u70 Z289 70),Z4016,(R (R Z7393 u16 16) u80 80),(R u70 Z289 70)⟩,⟨Z1218,(R Z4973 u87 87),Z1218,Z1218⟩,⟨Z2064,(R (R Z5563 u87 87) u124 124),Z2064,Z2064⟩,⟨Z2850,Z6466,Z2850,Z2850⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z4404 u87 87),Z7571,(R u90 (R u78 Z497 78) 90)⟩,⟨Z1410,(R Z5219 u124 124),Z1410,Z1410⟩,⟨(R u107 Z2238 107),(R Z5747 u124 124),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3153 u127 127),(R Z6739 u94 94),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4740,(R Z7783 u94 94),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1604,(R (R (R Z5337 u84 84) u87 87) u124 124),Z1604,Z1604⟩,⟨(R u113 Z2508 113),(R Z5840 u124 124),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3489,(R Z6853 u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3764,(R (R Z7318 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z1122,Z4881,Z1122,Z1122⟩,⟨(R u45 Z1892 45),Z5484,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2748,Z6296,Z2748,Z2748⟩⟩,⟨⟨Z335,Z4088,Z7424,Z335⟩,⟨(R (R Z1250 u84 84) u87 87),Z5014,(R (R Z1250 u84 84) u87 87),(R (R Z1250 u84 84) u87 87)⟩,⟨Z2089,(R (R Z5584 u87 87) u124 124),Z2089,Z2089⟩,⟨Z2878,Z6516,Z2878,Z2878⟩⟩,⟨⟨(R u107 Z554 107),(R Z4544 u124 124),(R Z7602 u94 94),(R u107 Z554 107)⟩,⟨Z1445,Z5259,Z1445,Z1445⟩,⟨(R u107 Z2270 107),Z5768,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u64 (R u63 Z3266 63) 64),(R (R Z6775 u16 16) u80 80),(R u64 (R u63 Z3266 63) 64),(R u64 (R u63 Z3266 63) 64)⟩⟩,⟨⟨(R Z932 u84 84),Z4780,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u64 Z1643 64),(R Z5376 u84 84),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u49 Z2524 49),Z5960,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3540,(R (R Z7057 u16 16) u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z172,Z3818,(R (R Z7336 u16 16) u80 80),Z172⟩,⟨Z1154,(R Z4921 u84 84),Z1154,Z1154⟩,⟨(R u70 Z1988 70),(R Z5506 u124 124),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2780,Z6356,Z2780,Z2780⟩⟩,⟨⟨(R Z376 u6 6),Z4236,(R Z7458 u94 94),(R Z376 u6 6)⟩,⟨Z1306,Z5040,Z1306,Z1306⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5696,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2942,(R Z6576 u94 94),Z2942,Z2942⟩⟩,⟨⟨Z611,Z4604,(R Z7656 u94 94),Z611⟩,⟨Z1507,Z5288,Z1507,Z1507⟩,⟨(R u109 Z2322 109),Z5790,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3282 64),Z6798,(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩,⟨⟨Z990,Z4804,Z990,Z990⟩,⟨Z1754,(R Z5395 u84 84),Z1754,Z1754⟩,⟨(R u113 Z2556 113),Z6014,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3598,Z7102,Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3680,(R (R Z7184 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z1010,(R Z4846 u124 124),Z1010,Z1010⟩,⟨Z1840,(R Z5425 u87 87),Z1840,Z1840⟩,⟨Z2649,Z6160,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z232 65),Z3882,(R (R (R Z7368 u16 16) u80 80) u94 94),(R u65 Z232 65)⟩,⟨Z1204,Z4954,Z1204,Z1204⟩,⟨Z2052,(R (R Z5548 u87 87) u124 124),Z2052,Z2052⟩,⟨(R (R Z2838 u87 87) u127 127),Z6432,(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4352,(R Z7531 u94 94),(R u65 Z449 65)⟩,⟨Z1388,(R (R Z5205 u84 84) u124 124),Z1388,Z1388⟩,⟨(R (R u43 Z2225 43) u47 47),Z5726,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R u64 Z3065 64),Z6674,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z724,(R Z4698 u124 124),Z7764,Z724⟩,⟨Z1583,(R Z5322 u84 84),Z1583,Z1583⟩,⟨(R (R (R Z2484 u80 80) u110 110) u128 128),Z5821,(R (R (R Z2484 u80 80) u110 110) u128 128),(R (R (R Z2484 u80 80) u110 110) u128 128)⟩,⟨Z3433,(R Z6830 u94 94),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3724,(R (R Z7302 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R Z1094 u87 87),Z4868,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1879,Z5466,Z1879,Z1879⟩,⟨(R u49 Z2694 49),(R (R Z6254 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u70 Z296 70),Z4032,(R Z7402 u94 94),(R u70 Z296 70)⟩,⟨Z1222,(R Z4977 u87 87),Z1222,Z1222⟩,⟨Z2068,(R Z5568 u87 87),Z2068,Z2068⟩,⟨(R u64 Z2854 64),Z6478,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4412 u87 87) u124 124),Z7575,(R u78 Z503 78)⟩,⟨Z1418,(R Z5225 u87 87),Z1418,Z1418⟩,⟨Z2242,Z5754,Z2242,Z2242⟩,⟨(R u64 Z3173 64),(R Z6755 u94 94),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4744,(R Z7788 u94 94),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1622 u87 87) u127 127),(R Z5359 u84 84),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u113 Z2512 113),Z5848,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3496,Z6860,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3793,(R (R (R Z7323 u16 16) u80 80) u94 94),(R u65 Z126 65)⟩,⟨Z1128,(R Z4886 u124 124),Z1128,Z1128⟩,⟨Z1939,Z5489,Z1939,Z1939⟩,⟨Z2756,Z6304,Z2756,Z2756⟩⟩,⟨⟨Z348,Z4104,Z7429,Z348⟩,⟨Z1254,Z5019,Z1254,Z1254⟩,⟨Z2093,(R Z5660 u124 124),Z2093,Z2093⟩,⟨(R Z2887 u128 128),(R Z6534 u94 94),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z559,Z4560,Z7608,Z559⟩,⟨Z1467,Z5268,Z1467,Z1467⟩,⟨(R u107 Z2277 107),Z5772,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u64 (R u63 Z3270 63) 64),Z6780,(R u64 (R u63 Z3270 63) 64),(R u64 (R u63 Z3270 63) 64)⟩⟩,⟨⟨Z945,(R (R Z4785 u84 84) u87 87),Z945,Z945⟩,⟨(R (R (R Z1674 u80 80) u94 94) u128 128),(R Z5380 u84 84),(R (R (R Z1674 u80 80) u94 94) u128 128),(R (R (R Z1674 u80 80) u94 94) u128 128)⟩,⟨(R u49 Z2528 49),Z5972,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3547,(R (R Z7063 u16 16) u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z185,Z3842,(R (R Z7340 u16 16) u80 80),Z185⟩,⟨Z1158,Z4933,Z1158,Z1158⟩,⟨Z2015,(R Z5526 u87 87),Z2015,Z2015⟩,⟨Z2784,(R Z6368 u94 94),Z2784,Z2784⟩⟩,⟨⟨(R u70 Z380 70),Z4248,Z7480,(R u70 Z380 70)⟩,⟨(R u90 Z1341 90),Z5045,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2175,(R Z5702 u124 124),Z2175,Z2175⟩,⟨(R Z2970 u26 26),(R Z6584 u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4612 u124 124),Z7673,(R Z617 u80 80)⟩,⟨(R Z1515 u94 94),Z5296,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2326 109),Z5794,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3318,Z6804,Z3318,Z3318⟩⟩,⟨⟨Z994,Z4809,Z994,Z994⟩,⟨Z1772,(R (R Z5400 u84 84) u124 124),Z1772,Z1772⟩,⟨(R u49 Z2576 49),Z6024,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3613,Z7116,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3639,(R Z7139 u94 94),(R u1 Z8 1)⟩,⟨Z999,(R Z4817 u87 87),Z999,Z999⟩,⟨Z1782,(R Z5408 u84 84),Z1782,Z1782⟩,⟨(R u113 Z2605 113),Z6120,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3854,(R (R Z7349 u16 16) u80 80),(R Z192 u84 84)⟩,⟨Z1163,(R Z4940 u84 84),Z1163,Z1163⟩,⟨Z2026,(R Z5532 u87 87),Z2026,Z2026⟩,⟨(R u63 Z2796 63),Z6386,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z389,(R Z4280 u84 84),Z7496,Z389⟩,⟨(R u90 Z1349 90),Z5052,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2201,Z5710,Z2201,Z2201⟩,⟨(R u90 Z2991 90),(R Z6594 u94 94),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4640 u124 124),Z7682,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1528,(R Z5304 u124 124),Z1528,Z1528⟩,⟨(R u45 Z2332 45),Z5803,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3337,Z6811,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3688,(R Z7229 u94 94),(R u65 Z32 65)⟩,⟨Z1051,Z4855,Z1051,Z1051⟩,⟨Z1853,Z5445,Z1853,Z1853⟩,⟨Z2660,Z6212,Z2660,Z2660⟩⟩,⟨⟨(R u70 Z276 70),Z3887,(R (R Z7380 u16 16) u80 80),(R u70 Z276 70)⟩,⟨Z1211,Z4961,Z1211,Z1211⟩,⟨Z2057,(R Z5555 u87 87),Z2057,Z2057⟩,⟨Z2843,Z6450,Z2843,Z2843⟩⟩,⟨⟨(R Z483 u26 26),(R Z4380 u87 87),(R Z7536 u94 94),(R Z483 u26 26)⟩,⟨Z1398,Z5212,Z1398,Z1398⟩,⟨(R u107 Z2230 107),Z5736,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u45 Z3115 45),Z6692,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z750 u47 47),(R Z4711 u124 124),(R Z7773 u94 94),(R Z750 u47 47)⟩,⟨(R u63 Z1588 63),(R (R Z5330 u84 84) u87 87),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u49 Z2492 49),Z5828,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3460,Z6844,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3741,(R (R Z7310 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z1100,(R Z4873 u124 124),Z1100,Z1100⟩,⟨Z1884,Z5475,Z1884,Z1884⟩,⟨(R u113 Z2718 113),(R (R Z6268 u16 16) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z309,(R Z4040 u124 124),Z7413,Z309⟩,⟨Z1227,Z5003,Z1227,Z1227⟩,⟨Z2080,(R (R Z5574 u87 87) u124 124),Z2080,Z2080⟩,⟨Z2859,Z6494,Z2859,Z2859⟩⟩,⟨⟨(R u43 Z522 43),Z4498,Z7593,(R u43 Z522 43)⟩,⟨Z1423,(R Z5233 u87 87),Z1423,Z1423⟩,⟨(R u43 Z2247 43),Z5759,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R (R Z3208 u94 94) u110 110) u128 128),(R (R Z6768 u16 16) u80 80),(R (R (R Z3208 u94 94) u110 110) u128 128),(R (R (R Z3208 u94 94) u110 110) u128 128)⟩⟩,⟨⟨(R Z904 u26 26),Z4749,Z7798,(R Z904 u26 26)⟩,⟨Z1627,(R Z5368 u84 84),Z1627,Z1627⟩,⟨(R u113 Z2517 113),(R Z5857 u124 124),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3506,Z6875,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z141,Z3800,(R (R Z7328 u16 16) u80 80),Z141⟩,⟨(R u70 Z1140 70),Z4892,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R Z1966 u6 6),(R Z5496 u124 124),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2769,Z6320,Z2769,Z2769⟩⟩,⟨⟨Z353,Z4116,Z7449,Z353⟩,⟨(R Z1278 u26 26),Z5027,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2098,Z5678,Z2098,Z2098⟩,⟨(R Z2892 u128 128),Z6556,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z587 u16 16),Z4574,(R Z7643 u94 94),(R Z587 u16 16)⟩,⟨Z1477,Z5273,Z1477,Z1477⟩,⟨(R u45 Z2309 45),Z5779,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u64 Z3275 64),Z6788,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨Z962,(R Z4793 u84 84),Z962,Z962⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5386 u84 84),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2549 113),Z5988,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3572,(R Z7073 u94 94),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3654,(R Z7143 u94 94),(R u65 Z19 65)⟩,⟨Z1003,(R Z4822 u87 87),Z1003,Z1003⟩,⟨(R u107 Z1815 107),(R Z5413 u84 84),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2626,(R Z6134 u94 94),Z2626,Z2626⟩⟩,⟨⟨(R u1 Z211 1),Z3862,(R (R Z7360 u16 16) u80 80),(R u1 Z211 1)⟩,⟨Z1167,(R Z4944 u84 84),Z1167,Z1167⟩,⟨Z2044,(R (R Z5539 u87 87) u124 124),Z2044,Z2044⟩,⟨Z2810,Z6396,Z2810,Z2810⟩⟩,⟨⟨Z398,(R Z4298 u84 84),Z7507,Z398⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z5196 u84 84),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R Z2206 u110 110),(R Z5714 u124 124),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u63 (R u43 Z3018 43) 63),Z6616,(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4664 u124 124),Z7707,(R u109 Z657 109)⟩,⟨(R (R Z1545 u14 14) u26 26),(R Z5310 u124 124),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5811 u124 124),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3393,Z6818,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3710,(R (R Z7293 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z1067,Z4860,Z1067,Z1067⟩,⟨Z1862,Z5450,Z1862,Z1862⟩,⟨(R Z2677 u84 84),(R (R Z6236 u16 16) u80 80),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u70 Z285 70),(R Z3996 u87 87),(R (R Z7389 u16 16) u80 80),(R u70 Z285 70)⟩,⟨Z1215,(R Z4970 u87 87),Z1215,Z1215⟩,⟨Z2061,(R Z5560 u87 87),Z2061,Z2061⟩,⟨Z2847,(R Z6458 u94 94),Z2847,Z2847⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4396 u87 87),Z7568,(R u90 (R u78 Z491 78) 90)⟩,⟨Z1407,Z5216,Z1407,Z1407⟩,⟨(R u107 Z2235 107),Z5743,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u109 Z3141 109),Z6733,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4735 u84 84),(R Z7778 u94 94),(R Z774 u80 80)⟩,⟨(R u63 Z1592 63),(R (R Z5334 u84 84) u87 87),(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨(R u49 Z2505 49),Z5833,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3465,(R Z6850 u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3760,(R (R Z7314 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z1108,Z4878,Z1108,Z1108⟩,⟨Z1888,Z5479,Z1888,Z1888⟩,⟨(R u113 Z2726 113),(R (R Z6280 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z330,(R Z4068 u87 87),Z7418,Z330⟩,⟨Z1247,Z5010,Z1247,Z1247⟩,⟨Z2085,(R Z5579 u87 87),Z2085,Z2085⟩,⟨Z2872,Z6508,Z2872,Z2872⟩⟩,⟨⟨(R u107 Z547 107),Z4528,(R Z7599 u94 94),(R u107 Z547 107)⟩,⟨Z1433,(R Z5255 u124 124),Z1433,Z1433⟩,⟨(R u43 Z2251 43),Z5764,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u64 (R u63 Z3220 63) 64),(R (R Z6772 u16 16) u80 80),(R u64 (R u63 Z3220 63) 64),(R u64 (R u63 Z3220 63) 64)⟩⟩,⟨⟨(R Z908 u26 26),Z4775,Z7834,(R Z908 u26 26)⟩,⟨Z1636,(R Z5373 u84 84),Z1636,Z1636⟩,⟨(R u113 Z2521 113),Z5864,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3521,(R (R Z7054 u16 16) u80 80),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z160,Z3814,(R (R Z7333 u16 16) u80 80),Z160⟩,⟨Z1151,(R Z4898 u124 124),Z1151,Z1151⟩,⟨(R u70 Z1979 70),Z5501,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2775,Z6336,Z2775,Z2775⟩⟩,⟨⟨Z372,Z4224,(R Z7455 u94 94),Z372⟩,⟨(R u90 Z1284 90),Z5034,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5691,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2924 113),(R Z6570 u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z591 u16 16),Z4584,(R Z7653 u94 94),(R Z591 u16 16)⟩,⟨Z1503,(R Z5282 u124 124),Z1503,Z1503⟩,⟨(R u109 Z2319 109),Z5784,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 Z3279 64),Z6794,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R Z4797 u84 84),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1742,(R Z5392 u84 84),Z1742,Z1742⟩,⟨(R u113 Z2553 113),Z6000,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3578,Z7090,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3674,(R (R Z7175 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z1007,Z4843,Z1007,Z1007⟩,⟨(R u107 Z1828 107),(R Z5422 u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2646,Z6148,Z2646,Z2646⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3875,(R (R (R Z7365 u16 16) u80 80) u94 94),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1201,(R (R Z4949 u84 84) u124 124),Z1201,Z1201⟩,⟨Z2049,(R Z5545 u87 87),Z2049,Z2049⟩,⟨(R (R Z2835 u87 87) u127 127),Z6420,(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4308 u84 84),(R Z7522 u94 94),(R u65 Z434 65)⟩,⟨Z1362,(R Z5201 u84 84),Z1362,Z1362⟩,⟨(R u43 Z2216 43),Z5721,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u64 Z3053 64),Z6648,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4684 u124 124),(R Z7737 u94 94),(R u109 Z664 109)⟩,⟨(R u63 Z1579 63),(R Z5318 u84 84),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R (R Z2457 u16 16) u47 47),Z5818,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3417,Z6824,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3718,(R (R (R Z7298 u16 16) u80 80) u94 94),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1090 u87 87),Z4864,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1873,(R Z5461 u124 124),Z1873,Z1873⟩,⟨Z2681,(R (R Z6246 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z4020,Z7398,(R u78 (R u70 Z290 70) 78)⟩,⟨Z1219,(R Z4974 u87 87),Z1219,Z1219⟩,⟨Z2065,(R Z5564 u87 87),Z2065,Z2065⟩,⟨(R u64 Z2851 64),Z6468,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u78 Z498 78),(R Z4406 u87 87),Z7572,(R u78 Z498 78)⟩,⟨Z1411,Z5220,Z1411,Z1411⟩,⟨(R u107 Z2239 107),Z5748,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3158,Z6740,Z3158,Z3158⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4741,(R Z7784 u94 94),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1610,(R (R Z5338 u84 84) u87 87),Z1610,Z1610⟩,⟨(R u113 Z2509 113),Z5843,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3491,(R Z6854 u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3765,(R (R Z7320 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R u70 Z1124 70),Z4883,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u109 Z1918 109),(R Z5485 u124 124),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2749,Z6298,Z2749,Z2749⟩⟩,⟨⟨Z341,Z4092,(R Z7425 u94 94),Z341⟩,⟨(R Z1251 u87 87),Z5015,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2090,Z5654,Z2090,Z2090⟩,⟨Z2879,Z6518,Z2879,Z2879⟩⟩,⟨⟨(R u107 Z556 107),Z4553,(R Z7603 u94 94),(R u107 Z556 107)⟩,⟨(R u90 Z1451 90),Z5263,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2272 107),Z5769,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u64 (R u63 Z3267 63) 64),(R (R Z6776 u16 16) u80 80),(R u64 (R u63 Z3267 63) 64),(R u64 (R u63 Z3267 63) 64)⟩⟩,⟨⟨Z936,(R Z4781 u124 124),Z936,Z936⟩,⟨Z1656,(R Z5377 u84 84),Z1656,Z1656⟩,⟨(R u49 Z2525 49),Z5964,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3543,(R (R (R Z7059 u16 16) u80 80) u94 94),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z174,Z3823,(R (R Z7337 u16 16) u80 80),Z174⟩,⟨Z1155,Z4922,Z1155,Z1155⟩,⟨(R Z1990 u110 110),(R Z5521 u87 87),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2781,Z6360,Z2781,Z2781⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),Z4238,(R Z7459 u94 94),(R (R Z377 u6 6) u16 16)⟩,⟨(R u90 Z1335 90),Z5042,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5698,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2946,(R Z6578 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R Z612 u80 80),Z4608,(R Z7657 u94 94),(R Z612 u80 80)⟩,⟨Z1510,(R Z5289 u124 124),Z1510,Z1510⟩,⟨(R u109 Z2323 109),Z5791,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3283 64),Z6801,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z991,Z4805,Z991,Z991⟩,⟨Z1755,(R Z5397 u84 84),Z1755,Z1755⟩,⟨(R u113 Z2557 113),Z6016,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3601,Z7103,Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3682,(R Z7206 u94 94),(R u65 Z27 65)⟩,⟨Z1014,Z4847,Z1014,Z1014⟩,⟨Z1841,(R Z5426 u87 87),Z1841,Z1841⟩,⟨Z2650,Z6184,Z2650,Z2650⟩⟩,⟨⟨(R u65 Z233 65),Z3883,(R (R Z7372 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1206,Z4957,Z1206,Z1206⟩,⟨Z2053,(R Z5549 u87 87),Z2053,Z2053⟩,⟨(R (R Z2839 u87 87) u127 127),Z6434,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨Z455,Z4356,(R Z7532 u94 94),Z455⟩,⟨Z1391,(R Z5206 u84 84),Z1391,Z1391⟩,⟨(R u107 Z2226 107),Z5728,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3067,Z6676,Z3067,Z3067⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z4700 u124 124),(R Z7769 u94 94),(R (R Z746 u16 16) u47 47)⟩,⟨Z1584,(R Z5323 u84 84),Z1584,Z1584⟩,⟨(R (R (R Z2485 u80 80) u110 110) u128 128),Z5823,(R (R (R Z2485 u80 80) u110 110) u128 128),(R (R (R Z2485 u80 80) u110 110) u128 128)⟩,⟨Z3434,Z6831,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3733,(R (R Z7303 u16 16) u80 80),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1095,Z4869,Z1095,Z1095⟩,⟨Z1880,Z5468,Z1880,Z1880⟩,⟨(R u113 Z2708 113),(R (R Z6256 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z300,Z4036,Z7406,Z300⟩,⟨Z1223,Z4998,Z1223,Z1223⟩,⟨Z2069,(R (R Z5569 u87 87) u124 124),Z2069,Z2069⟩,⟨(R u64 Z2855 64),Z6480,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4414 u87 87),Z7576,(R u90 (R u78 Z504 78) 90)⟩,⟨Z1419,(R Z5228 u87 87),Z1419,Z1419⟩,⟨(R u43 Z2243 43),Z5755,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3176,(R (R Z6764 u16 16) u80 80),Z3176,Z3176⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4745,(R Z7789 u94 94),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1623 u87 87) u127 127),(R (R Z5360 u84 84) u124 124),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u113 Z2513 113),(R Z5850 u124 124),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3498,Z6864,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,(R (R Z7324 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R u70 Z1131 70),Z4887,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1943,Z5490,Z1943,Z1943⟩,⟨Z2757,Z6308,Z2757,Z2757⟩⟩,⟨⟨(R Z349 u87 87),Z4108,Z7430,(R Z349 u87 87)⟩,⟨Z1266,Z5023,Z1266,Z1266⟩,⟨Z2094,Z5661,Z2094,Z2094⟩,⟨(R Z2888 u128 128),(R Z6536 u94 94),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z565,Z4564,Z7623,Z565⟩,⟨Z1468,Z5269,Z1468,Z1468⟩,⟨(R u45 Z2299 45),Z5774,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 (R u63 Z3271 63) 64),Z6781,(R u64 (R u63 Z3271 63) 64),(R u64 (R u63 Z3271 63) 64)⟩⟩,⟨⟨Z957,(R Z4789 u84 84),Z957,Z957⟩,⟨(R (R (R Z1675 u80 80) u94 94) u128 128),(R Z5382 u84 84),(R (R (R Z1675 u80 80) u94 94) u128 128),(R (R (R Z1675 u80 80) u94 94) u128 128)⟩,⟨(R u49 Z2529 49),Z5976,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3551,(R (R Z7064 u16 16) u80 80),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3843,(R (R Z7341 u16 16) u80 80),(R Z188 u84 84)⟩,⟨Z1159,(R Z4934 u124 124),Z1159,Z1159⟩,⟨(R Z2017 u47 47),(R Z5527 u87 87),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2785,Z6372,Z2785,Z2785⟩⟩,⟨⟨(R u70 Z382 70),(R (R Z4260 u84 84) u87 87),Z7484,(R u70 Z382 70)⟩,⟨(R u90 Z1342 90),Z5047,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2176,Z5703,Z2176,Z2176⟩,⟨(R Z2971 u26 26),(R Z6586 u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z618,Z4616,Z7674,Z618⟩,⟨(R Z1516 u94 94),Z5299,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2327 109),Z5797,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3322,Z6806,Z3322,Z3322⟩⟩,⟨⟨Z995,(R Z4810 u124 124),Z995,Z995⟩,⟨Z1778,(R Z5401 u84 84),Z1778,Z1778⟩,⟨(R u49 Z2579 49),(R (R Z6108 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3620,(R Z7119 u94 94),Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31066 ok31066)
