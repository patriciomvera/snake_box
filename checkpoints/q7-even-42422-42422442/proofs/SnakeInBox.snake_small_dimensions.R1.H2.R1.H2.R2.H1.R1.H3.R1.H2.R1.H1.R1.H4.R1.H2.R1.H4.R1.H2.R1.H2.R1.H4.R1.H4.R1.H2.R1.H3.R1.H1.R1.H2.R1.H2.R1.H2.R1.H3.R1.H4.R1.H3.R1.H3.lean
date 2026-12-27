import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s34784 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490145) (lf 8781713122063677227050) (lf 57349)) (node (lf 8560118009301034107016) (lf 8855364983772758523934) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1663171) (lf 927847084676726848) (lf 1663171) (lf 1663171)) (node (lf 62129453998121) (lf 8560145008904202862600) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 92368171745412) (lf 1008898686447255592) (lf 8707908145663846449220) (lf 92368171745412)) (node (lf 61027123585039) (lf 1008898683830009896) (lf 61027123585039) (lf 61027123585039)) (node (lf 1062970472097464516) (lf 1144046255204171888) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 110620845065368920025317422) (lf 8781478918390379118604) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 450583) (lf 1144016568389754938) (lf 450583) (lf 450583)) (node (lf 101717107859607) (lf 100063880069166) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777875) (lf 116010289283114) (lf 1777875) (lf 1777875)) (node (lf 2007273) (lf 8707601874500905631764) (lf 2007273) (lf 2007273))) (node (node (lf 417827) (lf 9371702681051725103134) (lf 417827) (lf 417827)) (node (lf 4362575917) (lf 918834387863830582) (lf 4362575917) (lf 4362575917)) (node (lf 1843423) (lf 6124958618387998687240) (lf 1843423) (lf 1843423)) (node (lf 3424537) (lf 8560118002699601379364) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1335443) (lf 3162479) (lf 855787295105073212) (lf 1335443)) (node (lf 8633913990596238000266) (lf 7084324435803647606824) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8412634141899923931268) (lf 918844283468480584) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108474212521) (lf 792714907673067532) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11476885643) (lf 102259078152238) (lf 11476885643) (lf 11476885643)) (node (lf 102816619585683) (lf 7084369473998944649260) (lf 102816619585683) (lf 102816619585683)) (node (lf 1071978770998018190) (lf 950340894631034892) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7584211053) (lf 8781316789903305113614) (lf 7584211053) (lf 7584211053))) (node (node (lf 2080595987) (lf 1144024269602144328) (lf 2080595987) (lf 2080595987)) (node (lf 466999) (lf 1080969471201902638) (lf 466999) (lf 466999)) (node (lf 6510288981) (lf 122608298623038) (lf 6510288981) (lf 6510288981)) (node (lf 16846250171) (lf 1062946279015677972) (lf 16846250171) (lf 16846250171))) (node (node (lf 1368103) (lf 918821190502826014) (lf 1368103) (lf 1368103)) (node (lf 69823350956087) (lf 7600923351756606799930) (lf 69823350956087) (lf 69823350956087)) (node (lf 1876163) (lf 6125057697579801018376) (lf 1876163) (lf 1876163)) (node (lf 3227943) (lf 792727004045983782) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074084997) (lf 3441023) (lf 8707691962986127622194) (lf 11074084997)) (node (lf 97318390292621) (lf 92367298609192) (lf 97318390292621) (lf 97318390292621)) (node (lf 110514274869385) (lf 8265069198701746569292) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943787) (lf 792724803277864972) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 864791194952532022) (lf 1171471) (lf 1171471)) (node (lf 7852154917) (lf 8855301941074556616748) (lf 7852154917) (lf 7852154917)) (node (lf 794701) (lf 1062965519932293132) (lf 794701) (lf 794701)) (node (lf 16846348531) (lf 6936741461720796839950) (lf 16846348531) (lf 16846348531))) (node (node (lf 1548443) (lf 113262784905294) (lf 1548443) (lf 1548443)) (node (lf 94902964506261946789871642) (lf 1080977167783411758) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1827037) (lf 1098994319501459506) (lf 1827037) (lf 1827037)) (node (lf 17114816703) (lf 9002893894868871446548) (lf 17114816703) (lf 17114816703))) (node (node (lf 22542605918217) (lf 7084387480700872769566) (lf 22542605918217) (lf 22542605918217)) (node (lf 140200551866551) (lf 918836586887086138) (lf 140200551866551) (lf 140200551866551)) (node (lf 7047258149) (lf 8560036922513145774088) (lf 7047258149) (lf 7047258149)) (node (lf 3424567) (lf 8707709970787567370278) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355786375) (lf 954852741804097566) (lf 8707746009480191049784) (lf 13355786375)) (node (lf 130304812884109) (lf 864783495753891880) (lf 130304812884109) (lf 130304812884109)) (node (lf 13893197963) (lf 954876379022393422) (lf 13893197963) (lf 13893197963)) (node (lf 132507057823949) (lf 846773496364630028) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 106505) (lf 927843788759089210) (lf 106505) (lf 106505)) (node (lf 1499191) (lf 9371873825534146887724) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 950357388916310052) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523800679) (lf 8781478919489890746382) (lf 8523800679) (lf 8523800679))) (node (node (lf 10551960982613777399822) (lf 1144037463741677664) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 138001528610987) (lf 9371783759039157452854) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510321749) (lf 1099000917376532542) (lf 6510321749) (lf 6510321749)) (node (lf 3227907) (lf 9002776810074652622884) (lf 3227907) (lf 3227907))) (node (node (lf 128104984289447) (lf 9371810767442782191646) (lf 128104984289447) (lf 128104984289447)) (node (lf 175926223011896) (lf 7527172407557188288576) (lf 175926223011896) (lf 175926223011896)) (node (lf 15369543845) (lf 6936777487219280986120) (lf 15369543845) (lf 15369543845)) (node (lf 3227973) (lf 8707664936990316838954) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1106053) (lf 3195235) (lf 855781797546934322) (lf 1106053)) (node (lf 58827026571307) (lf 8855392005370522796062) (lf 58827026571307) (lf 58827026571307)) (node (lf 97926681115941660810297348) (lf 954868682440998976) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282128667113555558440) (lf 8781695088973470040072) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 109962438189190) (lf 864785697394393132) (lf 109962438189190) (lf 109962438189190)) (node (lf 132503030833321) (lf 1144006672785571880) (lf 132503030833321) (lf 132503030833321)) (node (lf 8707854107422429315212) (lf 950340894362599432) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192058063) (lf 8707709956493916209164) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10671546503) (lf 954868685058244672) (lf 10671546503) (lf 10671546503)) (node (lf 135802505322675) (lf 918836583665713198) (lf 135802505322675) (lf 135802505322675)) (node (lf 1777815) (lf 950362886877184042) (lf 1777815) (lf 1777815)) (node (lf 1908953) (lf 6936723450620822208532) (lf 1908953) (lf 1908953))) (node (node (lf 1466531) (lf 7084324430306089467934) (lf 1466531) (lf 1466531)) (node (lf 106115557187757) (lf 9371873831031705026614) (lf 106115557187757) (lf 106115557187757)) (node (lf 1843297) (lf 6789041405042750504968) (lf 1843297) (lf 1843297)) (node (lf 3408159) (lf 7010609514903689986084) (lf 3408159) (lf 3408159)))) (node (node (node (lf 872488965) (lf 3449251) (lf 1071960077219250236) (lf 872488965)) (node (lf 24741897609229) (lf 7822194198753371848744) (lf 24741897609229) (lf 24741897609229)) (node (lf 15503794375) (lf 927851482723237960) (lf 15503794375) (lf 15503794375)) (node (lf 15638012073) (lf 9002677717688710758412) (lf 15638012073) (lf 15638012073))) (node (node (lf 5167489035) (lf 109955995164718) (lf 5167489035) (lf 5167489035)) (node (lf 1089973376620322978) (lf 8264961094718503436332) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 7583948877) (lf 950352989259120652) (lf 7583948877) (lf 7583948877)) (node (lf 16175194349) (lf 6936714440123032567822) (lf 16175194349) (lf 16175194349))) (node (node (lf 3959644171) (lf 1008918477656555596) (lf 3959644171) (lf 3959644171)) (node (lf 532537) (lf 1008916274136809518) (lf 532537) (lf 532537)) (node (lf 794713) (lf 129756533489772) (lf 794713) (lf 794713)) (node (lf 14020088513050675347516) (lf 8707664924895688933396) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88859811120682653817520134) (lf 1080950779504082974) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 34638576148511) (lf 864793391358541882) (lf 34638576148511) (lf 34638576148511)) (node (lf 1892547) (lf 6789140484234552836104) (lf 1892547) (lf 1892547)) (node (lf 3195179) (lf 828759099599945766) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221601413) (lf 123156241842243) (lf 8707709977384637136946) (lf 13221601413)) (node (lf 130303739125925) (lf 9371765736944066543656) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595131529) (lf 8265096220299510841420) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792478765) (lf 792727002301153292) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 43433863667727) (lf 927848737836482614) (lf 43433863667727) (lf 43433863667727)) (node (lf 7852236857) (lf 7822320301741961707564) (lf 7852236857) (lf 7852236857)) (node (lf 925769) (lf 116010289053710) (lf 925769) (lf 925769)) (node (lf 2007157) (lf 8781415869095107444750) (lf 2007157) (lf 2007157))) (node (node (lf 1548437) (lf 1080980466318344227) (lf 1548437) (lf 1548437)) (node (lf 105016045559987) (lf 1080980466318344238) (lf 105016045559987) (lf 105016045559987)) (node (lf 1810587) (lf 950367285863284792) (lf 1810587) (lf 1810587)) (node (lf 140204578824383) (lf 6789149506826970382372) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 57727112241161) (lf 7822257243650597011486) (lf 57727112241161) (lf 57727112241161)) (node (lf 1144019871287689398) (lf 927843786141843514) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 7852564549) (lf 7231889363602151653384) (lf 7852564549) (lf 7852564549)) (node (lf 3391803) (lf 801737502104109098) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208417415) (lf 1080950779503992862) (lf 8781713129760258621496) (lf 11208417415)) (node (lf 8707709976289488486540) (lf 900812292772921384) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7315497029) (lf 9371954909019137376334) (lf 7315497029) (lf 7315497029)) (node (lf 1080994218402152652) (lf 1062946278478807052) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 12013723795) (lf 1008908577555300387) (lf 12013723795) (lf 12013723795)) (node (lf 34638307680295) (lf 9371900847131911159852) (lf 34638307680295) (lf 34638307680295)) (node (lf 134704738771093) (lf 950362886474530852) (lf 134704738771093) (lf 134704738771093)) (node (lf 2089207) (lf 8781496933888400261134) (lf 2089207) (lf 2089207))) (node (node (lf 12819095703) (lf 131954482577520) (lf 12819095703) (lf 12819095703)) (node (lf 9224227824150620029098) (lf 7822284278442500816950) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389369941) (lf 1099008065611399276) (lf 8389369941) (lf 8389369941)) (node (lf 3293443) (lf 882802294994272292) (lf 3293443) (lf 3293443))) (node (node (lf 128104984289445) (lf 8265042151815214858270) (lf 128104984289445) (lf 128104984289445)) (node (lf 12953559225) (lf 8855337980866691924032) (lf 12953559225) (lf 12953559225)) (node (lf 7986864231) (lf 7231952413996934955016) (lf 7986864231) (lf 7986864231)) (node (lf 3359055) (lf 8707691958588081111082) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597573) (lf 3211625) (lf 1098976177425383474) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 1008893186271871006) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713432342661) (lf 9371954901322555981888) (lf 112713432342661) (lf 112713432342661)) (node (lf 132506789404873) (lf 792711609138135052) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 2885804043) (lf 1008900885470511148) (lf 2885804043) (lf 2885804043)) (node (lf 131954281685164) (lf 918828887084220460) (lf 131954281685164) (lf 131954281685164)) (node (lf 100949364644899552838074382) (lf 122607358771208) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9372026984762366017742) (lf 8707718963693170966540) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 3825377289) (lf 1080969474624847936) (lf 3825377289) (lf 3825377289)) (node (lf 7010591510958326464662) (lf 1080966172666970158) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827015) (lf 1062965521945559082) (lf 1827015) (lf 1827015)) (node (lf 2056315) (lf 8560054943508725055508) (lf 2056315) (lf 2056315))) (node (node (lf 88255274378863047984037892) (lf 7822194193255813709854) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 105565801365676) (lf 8855446061760190873654) (lf 105565801365676) (lf 105565801365676)) (node (lf 1843417) (lf 8707502788712033533960) (lf 1843417) (lf 1843417)) (node (lf 3522847) (lf 9002857874867945439268) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409392645) (lf 3391869) (lf 1044942877501489220) (lf 1409392645)) (node (lf 59926403964941) (lf 9371720700947792756776) (lf 59926403964941) (lf 59926403964941)) (node (lf 15503777927) (lf 954873080487510088) (lf 15503777927) (lf 15503777927)) (node (lf 7315742763) (lf 6789140486433576091660) (lf 7315742763) (lf 7315742763))) (node (node (lf 11610988683) (lf 123156241842222) (lf 11610988683) (lf 11610988683)) (node (lf 4094107699) (lf 7822257251347178405932) (lf 4094107699) (lf 4094107699)) (node (lf 647241) (lf 950360685840629772) (lf 647241) (lf 647241)) (node (lf 16175194289) (lf 8781388847497343172622) (lf 16175194289) (lf 16175194289))) (node (node (lf 1532059) (lf 1080976073842098252) (lf 1532059) (lf 1532059)) (node (lf 12416639145) (lf 927853678659469358) (lf 12416639145) (lf 12416639145)) (node (lf 1777877) (lf 134154580000884) (lf 1777877) (lf 1777877)) (node (lf 2089087) (lf 7231952420594004721684) (lf 2089087) (lf 2089087))) (node (node (lf 127005875298439) (lf 7084369466302363254814) (lf 127005875298439) (lf 127005875298439)) (node (lf 69823216705567) (lf 7822320309438543102010) (lf 69823216705567) (lf 69823216705567)) (node (lf 1925283) (lf 8707601867903835865096) (lf 1925283) (lf 1925283)) (node (lf 3359023) (lf 1071953479478394918) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7231862348606289805445) (lf 89620801241118) (lf 9003074055346641010738) (lf 7231862348606289805445)) (node (lf 97318390243469) (lf 837761897989619752) (lf 97318390243469) (lf 97318390243469)) (node (lf 1044945627757707400) (lf 8855446073854818779212) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68726792429613) (lf 7010528436916257636364) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 927828394254614662) (lf 1080971125167358006) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 4093943829) (lf 9371846803936382615596) (lf 4093943829) (lf 4093943829)) (node (lf 1745107) (lf 950360686377500692) (lf 1745107) (lf 1745107)) (node (lf 8389566565) (lf 855780695753605134) (lf 8389566565) (lf 8389566565))) (node (node (lf 1810621) (lf 116561319788628) (lf 1810621) (lf 1810621)) (node (lf 103916399648923) (lf 123153624596526) (lf 103916399648923) (lf 103916399648923)) (node (lf 1728715) (lf 950363987596787772) (lf 1728715) (lf 1728715)) (node (lf 2089185) (lf 792727003911766052) (lf 2089185) (lf 2089185))) (node (node (lf 57728185999369) (lf 9371783745845017919518) (lf 57728185999369) (lf 57728185999369)) (node (lf 1144019321196298398) (lf 954865383906115642) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 16443580645) (lf 828759097586679816) (lf 16443580645) (lf 16443580645)) (node (lf 3408193) (lf 882802295396925482) (lf 3408193) (lf 3408193)))) (node (node (node (lf 73735) (lf 89620801880094) (lf 9002866895261339729980) (lf 73735)) (node (lf 25841409253391) (lf 9371864816135868874792) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939107644646129676) (lf 1008922873085821012) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1080994217999302828) (lf 6936777489418304241676) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 5704425491) (lf 1080966172666970147) (lf 5704425491) (lf 5704425491)) (node (lf 93696104730989123407757334) (lf 1080958476891324460) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8117540287063797563540) (lf 1062972118612672548) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577880247) (lf 8781713106670514438158) (lf 16577880247) (lf 16577880247))) (node (node (lf 1581215) (lf 6346436652957855711262) (lf 1581215) (lf 1581215)) (node (lf 9224227823600260169882) (lf 9371810780636921724982) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843421) (lf 792710509358055432) (lf 1843421) (lf 1843421)) (node (lf 3178765) (lf 1098975077108449316) (lf 3178765) (lf 3178765))) (node (node (lf 101716705222793) (lf 7600977379558972555294) (lf 101716705222793) (lf 101716705222793)) (node (lf 1581245) (lf 7822338327135587500096) (lf 1581245) (lf 1581245)) (node (lf 15638257863) (lf 9002839845076273135624) (lf 15638257863) (lf 15638257863)) (node (lf 3391829) (lf 8560136020396645777450) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1597575) (lf 3195245) (lf 1044936280431722552) (lf 1597575)) (node (lf 129204227498123) (lf 1144001175227432990) (lf 129204227498123) (lf 129204227498123)) (node (lf 125908377247941) (lf 7600977402648716738632) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175145189) (lf 8559928838321111941132) (lf 16175145189) (lf 16175145189))) (node (node (lf 13624254603) (lf 1144021519279570988) (lf 13624254603) (lf 13624254603)) (node (lf 3959873587) (lf 1080958476085477420) (lf 3959873587) (lf 3959873587)) (node (lf 131405532684431) (lf 950363984107126792) (lf 131405532684431) (lf 131405532684431)) (node (lf 1144046262788341966) (lf 9003056020057410568204) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 10330573028832359645192) (lf 1144019869408149568) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 9076653869361651826838) (lf 918839882200645678) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1630359) (lf 116010826203192) (lf 1630359) (lf 1630359)) (node (lf 17114816755) (lf 846773496901500948) (lf 17114816755) (lf 17114816755))) (node (node (lf 1026915284316102818) (lf 9371720695450234617886) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 35738356244511) (lf 9372026953419035902006) (lf 35738356244511) (lf 35738356244511)) (node (lf 106994141370981130044981282) (lf 6567707497755597504520) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309861) (lf 8707908128071660404772) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630683653) (lf 3539325) (lf 1071984266475061352) (lf 4630683653)) (node (lf 59927477723149) (lf 900812289283047464) (lf 59927477723149) (lf 59927477723149)) (node (lf 4899512329) (lf 9371954905720602493000) (lf 4899512329) (lf 4899512329)) (node (lf 15906726091) (lf 8707601870102859120652) (lf 15906726091) (lf 15906726091))) (node (node (lf 13758472325) (lf 13087244334) (lf 13758472325) (lf 13758472325)) (node (lf 4094058533) (lf 7527136367765052981292) (lf 4094058533) (lf 4094058533)) (node (lf 6510190665) (lf 1004407179904008204) (lf 6510190665) (lf 6510190665)) (node (lf 16175145137) (lf 8560036925811680657422) (lf 16175145137) (lf 16175145137))) (node (node (lf 12550627475) (lf 954876383787122766) (lf 12550627475) (lf 12550627475)) (node (lf 34638710399027) (lf 112158508154926) (lf 34638710399027) (lf 34638710399027)) (node (lf 1007709) (lf 1004406082942500914) (lf 1007709) (lf 1007709)) (node (lf 14093884494345342271550) (lf 8560136008302017871892) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 8486322021408760414342) (lf 8264961087021922041886) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 69823216607263) (lf 9371846811632964010042) (lf 69823216607263) (lf 69823216607263)) (node (lf 1876069) (lf 792724803009429512) (lf 1876069) (lf 1876069)) (node (lf 3391797) (lf 8707691956389057855526) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2617368583) (lf 837759151492251678) (lf 8707709980683172020280) (lf 2617368583)) (node (lf 130304007577741) (lf 7600923341861002149928) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893214411) (lf 9372026965513663807564) (lf 13893214411) (lf 13893214411)) (node (lf 110016824868412175078228012) (lf 8781415867995595816972) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 927828394254614662) (lf 1144021519950659638) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11363464596172407341076) (lf 7822347323339725979692) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 1744981) (lf 1062965520469164052) (lf 1744981) (lf 1744981)) (node (lf 134706416615636) (lf 1071953477867782158) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 990895282450497676) (lf 1080987068958376032) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 105015911276715) (lf 139646433460270) (lf 105015911276715) (lf 105015911276715)) (node (lf 1663131) (lf 1071972722408276028) (lf 1663131) (lf 1663131)) (node (lf 1974465) (lf 7010528450110397169700) (lf 1974465) (lf 1974465))) (node (node (lf 92919941079177) (lf 7822284265248361283614) (lf 92919941079177) (lf 92919941079177)) (node (lf 1441187619047702584) (lf 9371954898024021098554) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906676933) (lf 1044931879700856840) (lf 15906676933) (lf 15906676933)) (node (lf 3522881) (lf 1098975077511102506) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4899282953) (lf 774711505823563816) (lf 8781695117560772362300) (lf 4899282953)) (node (lf 61026049810447) (lf 8265096200508301541416) (lf 61026049810447) (lf 61026049810447)) (node (lf 130306960629957) (lf 1144030862041382996) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856700463) (lf 7010591487311040937996) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14295408773) (lf 102265521143866) (lf 14295408773) (lf 14295408773)) (node (lf 135802102669491) (lf 927841584031383598) (lf 135802102669491) (lf 135802102669491)) (node (lf 729111) (lf 122607359016998) (lf 729111) (lf 729111)) (node (lf 2023669) (lf 6789140490831622602772) (lf 2023669) (lf 2023669))) (node (node (lf 1335331) (lf 7527028273677414498334) (lf 1335331) (lf 1335331)) (node (lf 68723839311931) (lf 9371846809433940754486) (lf 68723839311931) (lf 68723839311931)) (node (lf 794719) (lf 8559919828922833928200) (lf 794719) (lf 794719)) (node (lf 3457297) (lf 8781451909986754379812) (lf 3457297) (lf 3457297))) (node (node (lf 8560118009301034123428) (lf 918821193724297246) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1581233) (lf 9371864829330008408128) (lf 1581233) (lf 1581233)) (node (lf 16040911015) (lf 8707709954294892953608) (lf 16040911015) (lf 16040911015)) (node (lf 3318163) (lf 8707718980185845383210) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90117) (lf 3514795) (lf 9003074050948594499626) (lf 90117)) (node (lf 1400875) (lf 927828392979054622) (lf 1400875) (lf 1400875)) (node (lf 1613893) (lf 9371873836529263165504) (lf 1613893) (lf 1613893)) (node (lf 13282160193960349040712) (lf 8707718961494147710984) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 109960357789828) (lf 1144021519011135528) (lf 109960357789828) (lf 109960357789828)) (node (lf 11142328850567594852366) (lf 9371954888128416448552) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 990904631520952460) (lf 950336496316022792) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 140203907735787) (lf 7010609501709550452748) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3691241495) (lf 900825489529700416) (lf 3691241495) (lf 3691241495)) (node (lf 135802102669479) (lf 1144014369366392878) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827033) (lf 122607359049770) (lf 1827033) (lf 1827033)) (node (lf 2007257) (lf 8781388850795878055956) (lf 2007257) (lf 2007257))) (node (node (lf 1351843) (lf 774706000413687838) (lf 1351843) (lf 1351843)) (node (lf 8389140541) (lf 9371864823832450269238) (lf 8389140541) (lf 8389140541)) (node (lf 1827023) (lf 6272532570977943535624) (lf 1827023) (lf 1827023)) (node (lf 3490073) (lf 8707691955289546227748) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597587) (lf 3342703) (lf 882808892869345340) (lf 1597587)) (node (lf 1053944578863022218) (lf 7379472340983537303592) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8412670170696942895236) (lf 7822347338732888768584) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16175145161) (lf 6789068428839538032652) (lf 16175145161) (lf 16175145161))) (node (node (lf 13624500363) (lf 107214866432046) (lf 13624500363) (lf 13624500363)) (node (lf 133603213631667) (lf 7527091331768779194412) (lf 133603213631667) (lf 133603213631667)) (node (lf 8781650092016033906830) (lf 950349690724188172) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211049) (lf 6125057700878335901710) (lf 7584211049) (lf 7584211049))) (node (node (lf 2080595979) (lf 927853678659469347) (lf 2080595979) (lf 2080595979)) (node (lf 4362543159) (lf 105561438289966) (lf 4362543159) (lf 4362543159)) (node (lf 5973385289) (lf 116011631509572) (lf 5973385289) (lf 5973385289)) (node (lf 1144052310303654074) (lf 1098975076034707476) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 30239724216359) (lf 927828389891784734) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738356146207) (lf 7822284280641524072506) (lf 35738356146207) (lf 35738356146207)) (node (lf 1876131) (lf 6272631650169745866760) (lf 1876131) (lf 1876131)) (node (lf 3326247) (lf 6789167522324991524902) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221568645) (lf 3473791) (lf 8781478939281100046386) (lf 13221568645)) (node (lf 130304007577771) (lf 1144006672784932904) (lf 130304007577771) (lf 130304007577771)) (node (lf 128106595147913) (lf 8855365009061525962828) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846250155) (lf 6789149493632830849036) (lf 16846250155) (lf 16846250155))) (node (node (lf 3154370575) (lf 878307492667850806) (lf 3154370575) (lf 3154370575)) (node (lf 7852154901) (lf 864785694777147436) (lf 7852154901) (lf 7852154901)) (node (lf 925773) (lf 1062972117002059788) (lf 925773) (lf 925773)) (node (lf 16577880243) (lf 7010528438015769264142) (lf 16577880243) (lf 16577880243))) (node (node (lf 10403094669) (lf 1144027568137027662) (lf 10403094669) (lf 10403094669)) (node (lf 94905178124558541550665770) (lf 113258019799086) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1810643) (lf 1099000916571226162) (lf 1810643) (lf 1810643)) (node (lf 17114783935) (lf 9003074038853966594068) (lf 17114783935) (lf 17114783935))) (node (node (lf 57727112241189) (lf 7379535385880762466334) (lf 57727112241189) (lf 57727112241189)) (node (lf 140200551866527) (lf 9371864826031473524794) (lf 140200551866527) (lf 140200551866527)) (node (lf 7852630117) (lf 792727002032717832) (lf 7852630117) (lf 7852630117)) (node (lf 3506487) (lf 8781496947082539794470) (lf 3506487) (lf 3506487)))) (node (node (node (lf 10134610055) (lf 954870333990141982) (lf 8707908139066776682552) (lf 10134610055)) (node (lf 6936768500368374268044) (lf 7527172394363048755240) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15772246155) (lf 9371900865823608832078) (lf 15772246155) (lf 15772246155)) (node (lf 132507057823917) (lf 855780695619387404) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 149534520999944) (lf 927848738104918074) (lf 149534520999944) (lf 149534520999944)) (node (lf 34638441930803) (lf 8265096202707324796972) (lf 34638441930803) (lf 34638441930803)) (node (lf 102762974708232082422267924) (lf 1004400584444756004) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8523800631) (lf 7010609502809062080526) (lf 8523800631) (lf 8523800631))) (node (node (lf 10551960982613777367054) (lf 131949717749795) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 102816351084699) (lf 7379562420672666271798) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321741) (lf 1062965523690389572) (lf 6510321741) (lf 6510321741)) (node (lf 3252619) (lf 801737501701455908) (lf 3252619) (lf 3252619))) (node (node (lf 101716168335497) (lf 7527172388865490616350) (lf 101716168335497) (lf 101716168335497)) (node (lf 12953575601) (lf 7600959383852160712768) (lf 12953575601) (lf 12953575601)) (node (lf 1892455) (lf 9002812823478508863496) (lf 1892455) (lf 1892455)) (node (lf 3293509) (lf 6936804527508742930474) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138821) (lf 3309923) (lf 882803395311206450) (lf 1138821)) (node (lf 58827831894059) (lf 954849990743326750) (lf 58827831894059) (lf 58827831894059)) (node (lf 97926681115943859833552900) (lf 9371900858127027437632) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282160193960348811304) (lf 8781713103371979554824) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 109962438189188) (lf 878307491996762156) (lf 109962438189188) (lf 109962438189188)) (node (lf 105564995944616) (lf 819749693805674540) (lf 105564995944616) (lf 105564995944616)) (node (lf 1062970472097415308) (lf 950349690455752712) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 140203907735759) (lf 8781496932788888633356) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12282224791) (lf 954870336271843392) (lf 12282224791) (lf 12282224791)) (node (lf 135801968418983) (lf 927843783054671918) (lf 135801968418983) (lf 135801968418983)) (node (lf 1728711) (lf 1004406082405629994) (lf 1728711) (lf 1728711)) (node (lf 1908921) (lf 792727002838024212) (lf 1908921) (lf 1908921))) (node (node (lf 1351717) (lf 7379472335485979164702) (lf 1351717) (lf 1351717)) (node (lf 12953559227) (lf 8265096208204882935862) (lf 12953559227) (lf 12953559227)) (node (lf 1585320401457348696) (lf 6936615357632695353352) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3440927) (lf 8560136017098110894116) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 1098981674983522364) (lf 1409359877)) (node (lf 59926403964965) (lf 8264916056523206393896) (lf 59926403964965) (lf 59926403964965)) (node (lf 13490512007) (lf 9371873840927309676616) (lf 13490512007) (lf 13490512007)) (node (lf 8855486620552901755048) (lf 6272631652368769122316) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5167489029) (lf 109964249595950) (lf 5167489029) (lf 5167489029)) (node (lf 1089971177395601554) (lf 819749698503360556) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 647245) (lf 116010289037324) (lf 647245) (lf 647245)) (node (lf 132507192107185) (lf 7010501416418004992014) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1302683) (lf 1008918479804039244) (lf 1302683) (lf 1302683)) (node (lf 466985) (lf 1080973869248479278) (lf 466985) (lf 466985)) (node (lf 729161) (lf 129757338796140) (lf 729161) (lf 729161)) (node (lf 14020088513050675216444) (lf 9002812830075578630164) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 88859811120685952352403462) (lf 86869740470302) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 69823216705591) (lf 9371810782835944980538) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892515) (lf 6936714436824497684488) (lf 1892515) (lf 1892515)) (node (lf 3244331) (lf 846773498109460518) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074183301) (lf 756694358199435294) (lf 8781496953679609561138) (lf 11074183301)) (node (lf 130304812884139) (lf 7084387486198430908456) (lf 130304812884139) (lf 130304812884139)) (node (lf 128107668906121) (lf 8855392030659290234956) (lf 128107668906121) (lf 128107668906121)) (node (lf 68727060930637) (lf 6567806579146423091212) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 113810124955787) (lf 1008906383028650038) (lf 113810124955787) (lf 113810124955787)) (node (lf 3825508373) (lf 8265042159511796252716) (lf 3825508373) (lf 3825508373)) (node (lf 925793) (lf 122607358820366) (lf 925793) (lf 925793)) (node (lf 68727329415253) (lf 801737500225060878) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1810581) (lf 1080980466318344259) (lf 1810581) (lf 1810581)) (node (lf 105016045559979) (lf 116556554731566) (lf 105016045559979) (lf 105016045559979)) (node (lf 1827019) (lf 1062965522885083192) (lf 1827019) (lf 1827019)) (node (lf 140204310388927) (lf 6936723459416915230756) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 31338833158153) (lf 8264979101420431556638) (lf 31338833158153) (lf 31338833158153)) (node (lf 9371810785588751548574) (lf 9371873833230728282170) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 7852564517) (lf 8560054936911655288840) (lf 7852564517) (lf 7852564517)) (node (lf 3506491) (lf 828759099868381226) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13356032135) (lf 1080953531370700830) (lf 9003074058645175894072) (lf 13356032135)) (node (lf 8707709974640019669132) (lf 9371846801737359360040) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5167947789) (lf 1080977168588996686) (lf 5167947789) (lf 5167947789)) (node (lf 1080994218402152620) (lf 1071953477733564428) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 12013756563) (lf 1008908582051905594) (lf 12013756563) (lf 12013756563)) (node (lf 93694038668630720082395158) (lf 8855446056262632734764) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134705007206597) (lf 1004406082002976804) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023655) (lf 8781505941087655018510) (lf 2023655) (lf 2023655))) (node (node (lf 12819095695) (lf 1144046257687216240) (lf 12819095695) (lf 12819095695)) (node (lf 9224227824150620029082) (lf 8265006136212335362102) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389369933) (lf 5239505895649074839560) (lf 8389369933) (lf 8389369933)) (node (lf 3326211) (lf 1044931881579905060) (lf 3326211) (lf 3326211))) (node (node (lf 101716168319113) (lf 8855337962174994251806) (lf 101716168319113) (lf 101716168319113)) (node (lf 12953559225) (lf 900825486912454720) (lf 12953559225) (lf 12953559225)) (node (lf 7449927719) (lf 8560117987306438590472) (lf 7449927719) (lf 7449927719)) (node (lf 3457359) (lf 9002839863767970807850) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1138823) (lf 3309929) (lf 846777896827060280) (lf 1138823)) (node (lf 90068884532266470469812234) (lf 9371954882630858309662) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 125908377215173) (lf 1080969472007602240) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257865) (lf 6789041407241773760524) (lf 15638257865) (lf 15638257865))) (node (node (lf 9597722763) (lf 1008913530458210348) (lf 9597722763) (lf 9597722763)) (node (lf 131954281685160) (lf 927836086473179180) (lf 131954281685160) (lf 131954281685160)) (node (lf 131405532717255) (lf 950360685572194312) (lf 131405532717255) (lf 131405532717255)) (node (lf 1144046262788374758) (lf 8560172032700990390284) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1261038683465875464) (lf 1080971125838446656) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 9076653869361651925158) (lf 102262903357486) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2023647) (lf 1071972721200316458) (lf 2023647) (lf 2023647)) (node (lf 8523849851) (lf 8707628896098669903892) (lf 8523849851) (lf 8523849851))) (node (node (lf 95119098552453) (lf 8264916051025648255006) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564735) (lf 1008906380411404342) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 8781289765007005958152) (lf 843877) (lf 843877)) (node (lf 3178789) (lf 8560145024297365651492) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483134469) (lf 3416479) (lf 1062957276011003972) (lf 2483134469)) (node (lf 33538124849165) (lf 819747494782418984) (lf 33538124849165) (lf 33538124849165)) (node (lf 8486430125394151096454) (lf 9371900862525073948744) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960491) (lf 6936714439023520940044) (lf 7449960491) (lf 7449960491))) (node (node (lf 13758472331) (lf 123158389325870) (lf 13758472331) (lf 13758472331)) (node (lf 3825623077) (lf 8264979109117012951084) (lf 3825623077) (lf 3825623077)) (node (lf 7584096335) (lf 950362884863918092) (lf 7584096335) (lf 7584096335)) (node (lf 16175177961) (lf 792724803412082702) (lf 16175177961) (lf 16175177961))) (node (node (lf 10671579283) (lf 112161125793868) (lf 10671579283) (lf 10671579283)) (node (lf 12953526441) (lf 954875276826345518) (lf 12953526441) (lf 12953526441)) (node (lf 15101272265) (lf 950360688390766642) (lf 15101272265) (lf 15101272265)) (node (lf 14093884496544902529118) (lf 8707691946493453205524) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 819747502366670982) (lf 7379517371482252951582) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 34638307647519) (lf 8265042167208377647162) (lf 34638307647519) (lf 34638307647519)) (node (lf 1990851) (lf 8781388844198808289288) (lf 1990851) (lf 1990851)) (node (lf 3457327) (lf 6936777503711955402790) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1105927) (lf 107212987285534) (lf 7010609525898806263864) (lf 1105927)) (node (lf 130304007577765) (lf 9371783751342576058408) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560262138234951729288) (lf 1008918475039309900) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68726792233005) (lf 7231889365801174908940) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 113259295359110) (lf 100066497888310) (lf 113259295359110) (lf 113259295359110)) (node (lf 7852236837) (lf 8265060173910305767468) (lf 7852236837) (lf 7852236837)) (node (lf 1728707) (lf 950362885400789012) (lf 1728707) (lf 1728707)) (node (lf 8389566549) (lf 882802293517877262) (lf 8389566549) (lf 8389566549))) (node (node (lf 12684796045) (lf 1080987063388209187) (lf 12684796045) (lf 12684796045)) (node (lf 138001394393267) (lf 1144037459110920238) (lf 138001394393267) (lf 138001394393267)) (node (lf 2056403) (lf 950367286131720252) (lf 2056403) (lf 2056403)) (node (lf 2089153) (lf 6567806592340562624548) (lf 2089153) (lf 2089153))) (node (node (lf 10920724715757726105608) (lf 7379562407478526738462) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1581121) (lf 9371900854828492554298) (lf 1581121) (lf 1581121)) (node (lf 15638241477) (lf 846773496096194568) (lf 15638241477) (lf 15638241477)) (node (lf 3440961) (lf 1044931881982558250) (lf 3440961) (lf 3440961)))) (node (node (node (lf 73733) (lf 107212987924510) (lf 8560172059089269456956) (lf 73733)) (node (lf 61026049810471) (lf 8265069178910537269288) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886871749) (lf 9371954912317672259668) (lf 130305886871749) (lf 130305886871749)) (node (lf 1957999) (lf 8560090967907697573900) (lf 1957999) (lf 1957999))) (node (node (lf 172037) (lf 1080966176089964602) (lf 172037) (lf 172037)) (node (lf 105015777091763) (lf 9372026947921477763116) (lf 105015777091763) (lf 105015777091763)) (node (lf 9003002018649834406036) (lf 1098994318561935396) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114783975) (lf 6272631656766815633428) (lf 17114783975) (lf 17114783975))) (node (node (lf 1843359) (lf 756691601904173086) (lf 1843359) (lf 1843359)) (node (lf 1548349) (lf 7527172402059630149686) (lf 1548349) (lf 1548349)) (node (lf 14832804045) (lf 6789032397843495747592) (lf 14832804045) (lf 14832804045)) (node (lf 3244301) (lf 6789203550022498926628) (lf 3244301) (lf 3244301))) (node (node (lf 128105521225897) (lf 7822338308443889827870) (lf 128105521225897) (lf 128105521225897)) (node (lf 12953526449) (lf 8265060184905422045248) (lf 12953526449) (lf 12953526449)) (node (lf 15638257831) (lf 7010609499510527197192) (lf 15638257831) (lf 15638257831)) (node (lf 3424597) (lf 8707709972986590625834) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204363) (lf 3244397) (lf 1062950678941237304) (lf 1204363)) (node (lf 837764100167843978) (lf 774711497971826728) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 117111747289221) (lf 7822338331533634011208) (lf 117111747289221) (lf 117111747289221)) (node (lf 132506789388489) (lf 8707502790911056789516) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10403045515) (lf 100066497314862) (lf 10403045515) (lf 10403045515)) (node (lf 3691405331) (lf 94566321864748) (lf 3691405331) (lf 3691405331)) (node (lf 1071978770998051014) (lf 950367282642059272) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1144045712696983758) (lf 8781713105571002810380) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1261056277933637640) (lf 927851487487967304) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 9076653868811560468630) (lf 927847081589604398) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023575) (lf 122607895969848) (lf 2023575) (lf 2023575)) (node (lf 17114816747) (lf 855780696156258324) (lf 17114816747) (lf 17114816747))) (node (node (lf 8412490009117514285188) (lf 837756396002197534) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 69823350956091) (lf 1144014369366966326) (lf 69823350956091) (lf 69823350956091)) (node (lf 1892581) (lf 6789068426640514777096) (lf 1892581) (lf 1892581)) (node (lf 3326245) (lf 8781695104366632828964) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630814725) (lf 3359103) (lf 1071986465498316908) (lf 4630814725)) (node (lf 11068532865973856059404) (lf 918826688060964904) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57729259970569) (lf 1080973870054113352) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726059) (lf 8781388846397831544844) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552835717) (lf 139648916504622) (lf 112711552835717) (lf 112711552835717)) (node (lf 4094058517) (lf 7600923344060025405484) (lf 4094058517) (lf 4094058517)) (node (lf 7583932489) (lf 950367282910494732) (lf 7583932489) (lf 7583932489)) (node (lf 1085498367919587504) (lf 8707610878401625505806) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12550627467) (lf 1008919579315667022) (lf 12550627467) (lf 12550627467)) (node (lf 34638710399019) (lf 1144026463994478638) (lf 34638710399019) (lf 34638710399019)) (node (lf 761883) (lf 950363986925699122) (lf 761883) (lf 761883)) (node (lf 115457101795695841518534718) (lf 8707709960891962720276) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1035927981061849222) (lf 8855256897381701435422) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 106115691405495) (lf 7600977394952135344186) (lf 106115691405495) (lf 106115691405495)) (node (lf 7315726437) (lf 6789149491433807593480) (lf 7315726437) (lf 7315726437)) (node (lf 3424565) (lf 9002839861568947552294) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9597689991) (lf 864780749256523806) (lf 8781496956978144444472) (lf 9597689991)) (node (lf 103915460010125) (lf 7822284270745919422504) (lf 103915460010125) (lf 103915460010125)) (node (lf 15772262603) (lf 1144026463994871884) (lf 15772262603) (lf 15772262603)) (node (lf 132507057873101) (lf 9002776796880513089548) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1006739465) (lf 864793393975787578) (lf 1006739465) (lf 1006739465)) (node (lf 11363716799950966112292) (lf 8265069181109560524844) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 64327135043605) (lf 950352990869733412) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 1098975075632054286) (lf 2023543) (lf 2023543))) (node (node (lf 1302559) (lf 123156242071648) (lf 1302559) (lf 1302559)) (node (lf 105015911276699) (lf 7084387493895012302902) (lf 105015911276699) (lf 105015911276699)) (node (lf 2056347) (lf 1098994320172548156) (lf 2056347) (lf 2056347)) (node (lf 1843393) (lf 8560054952304818077732) (lf 1843393) (lf 1843393))) (node (node (lf 128104447402149) (lf 8265006123018195828766) (lf 128104447402149) (lf 128104447402149)) (node (lf 1441187619047702584) (lf 1080966173472718906) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906676901) (lf 1062946278210371592) (lf 15906676901) (lf 15906676901)) (node (lf 3547567) (lf 6789203553321033809962) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4899282953) (lf 878296496611885096) (lf 8781713131959281877052) (lf 4899282953)) (node (lf 34637770711055) (lf 954855488301465640) (lf 34637770711055) (lf 34637770711055)) (node (lf 121509793800333) (lf 1080987064193646688) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826438324271) (lf 7231952416195958210572) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 116558232961156) (lf 102262903431226) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015777091751) (lf 954863182198259758) (lf 105015777091751) (lf 105015777091751)) (node (lf 778263) (lf 950362886608748582) (lf 778263) (lf 778263)) (node (lf 16577896633) (lf 6936714443421567451156) (lf 16577896633) (lf 16577896633))) (node (node (lf 303139) (lf 7822176178857304195102) (lf 303139) (lf 303139)) (node (lf 4094124077) (lf 7600977392753112088630) (lf 4094124077) (lf 4094124077)) (node (lf 778319) (lf 8707493781512778776584) (lf 778319) (lf 778319)) (node (lf 3522833) (lf 9002812838871671652388) (lf 3522833) (lf 3522833))) (node (node (lf 8560081976655523119240) (lf 9371864810638310735902) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 565315) (lf 7822347334334842257472) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 8781496930589865377800) (lf 15503777959) (lf 15503777959)) (node (lf 3375457) (lf 8560172049193664806954) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 90119) (lf 3539297) (lf 828760199782662194) (lf 90119)) (node (lf 32438747504683) (lf 9371873817837565493278) (lf 32438747504683) (lf 32438747504683)) (node (lf 46734412161093) (lf 8265096213702441074752) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282160193960349040680) (lf 8707745983091911983112) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 900812293645844612) (lf 94561087356963) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11142328850567594819598) (lf 1080956277868068904) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1062962225558880396) (lf 1004379691844468744) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507192090831) (lf 7231970430594467725324) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10671546515) (lf 918839888039215168) (lf 10671546515) (lf 10671546515)) (node (lf 105015642841255) (lf 864793387331960878) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777863) (lf 950357389318963242) (lf 1777863) (lf 1777863)) (node (lf 2007225) (lf 9002749779680795328532) (lf 2007225) (lf 2007225))) (node (node (lf 1368227) (lf 6715389548831227346974) (lf 1368227) (lf 1368227)) (node (lf 68723839311917) (lf 8265069186607118663734) (lf 68723839311917) (lf 68723839311917)) (node (lf 2089183) (lf 792711608869699592) (lf 2089183) (lf 2089183)) (node (lf 3522841) (lf 8781478931584518651940) (lf 3522841) (lf 3522841)))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 1044938479454978108) (lf 7158066364012550996100)) (node (lf 1417261) (lf 7527046293573482151976) (lf 1417261) (lf 1417261)) (node (lf 8412670172895966150788) (lf 8265069196502723313736) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175145129) (lf 6936642381429482881036) (lf 16175145129) (lf 16175145129))) (node (node (lf 7453250302387237781643) (lf 105564055535662) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133603213598867) (lf 7600878308063751618604) (lf 133603213598867) (lf 133603213598867)) (node (lf 5302231113) (lf 1004392886252634124) (lf 5302231113) (lf 5302231113)) (node (lf 7584194665) (lf 6272631653468280750094) (lf 7584194665) (lf 7584194665))) (node (node (lf 3959676955) (lf 927853678659469379) (lf 3959676955) (lf 3959676955)) (node (lf 3825655849) (lf 1144019866924613678) (lf 3825655849) (lf 3825655849)) (node (lf 729173) (lf 127557510234216) (lf 729173) (lf 729173)) (node (lf 68727329366077) (lf 6789203541226405904404) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 88858040197222780681601030) (lf 954849988058660894) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823350956079) (lf 8265006138411358617658) (lf 69823350956079) (lf 69823350956079)) (node (lf 1925351) (lf 792723703497785352) (lf 1925351) (lf 1925351)) (node (lf 3506473) (lf 6936741474914936373286) (lf 3506473) (lf 3506473)))) (node (node (node (lf 10000375941) (lf 3506559) (lf 9002839868166017318962) (lf 10000375941)) (node (lf 103915460059301) (lf 7084369471799921393704) (lf 103915460059301) (lf 103915460059301)) (node (lf 128107668906181) (lf 927853681746493516) (lf 128107668906181) (lf 128107668906181)) (node (lf 15772246187) (lf 6936723446222775697420) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301854223) (lf 918834384642424867) (lf 5301854223) (lf 5301854223)) (node (lf 4094107685) (lf 9371810775139363586092) (lf 4094107685) (lf 4094107685)) (node (lf 7584096329) (lf 1098994316951322636) (lf 7584096329) (lf 7584096329)) (node (lf 16846315699) (lf 8560054940210190172174) (lf 16846315699) (lf 16846315699))) (node (node (lf 12684845205) (lf 1008922875703066708) (lf 12684845205) (lf 12684845205)) (node (lf 94905178124558541550665754) (lf 1144027563506122798) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810635) (lf 950362887816708152) (lf 1810635) (lf 1810635)) (node (lf 17114718399) (lf 6272640672762163413028) (lf 17114718399) (lf 17114718399))) (node (node (lf 31338833174537) (lf 7527109338470707314718) (lf 31338833174537) (lf 31338833174537)) (node (lf 140200551833759) (lf 8265069188806141919290) (lf 140200551833759) (lf 140200551833759)) (node (lf 7315693637) (lf 6789167505832317108232) (lf 7315693637) (lf 7315693637)) (node (lf 3522871) (lf 8560145025396877279270) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11208351879) (lf 1008895937332641822) (lf 8781695115361749106744) (lf 11208351879)) (node (lf 8707709976289488486564) (lf 7822320299542938452008) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8634004080183119200394) (lf 8855446074954330406990) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507057627309) (lf 882802293383659532) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10134659219) (lf 954865381221548067) (lf 10134659219) (lf 10134659219)) (node (lf 31339772796967) (lf 8855392013067104190508) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704738771141) (lf 950360687451242532) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986798647) (lf 8560136005003482988558) (lf 7986798647) (lf 7986798647))) (node (node (lf 10671579279) (lf 131952335093872) (lf 10671579279) (lf 10671579279)) (node (lf 138001260109995) (lf 7527136373262611120182) (lf 138001260109995) (lf 138001260109995)) (node (lf 8389402717) (lf 1098994320709419076) (lf 8389402717) (lf 8389402717)) (node (lf 3260675) (lf 828759099465728036) (lf 3260675) (lf 3260675))) (node (node (lf 101716705222821) (lf 7600959365160463040542) (lf 101716705222821) (lf 101716705222821)) (node (lf 12953575601) (lf 7822320312737077985344) (lf 12953575601) (lf 12953575601)) (node (lf 7449944167) (lf 6936804508817045258248) (lf 7449944167) (lf 7449944167)) (node (lf 3342661) (lf 7231952432688632627242) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204357) (lf 3342691) (lf 1044932981896839218) (lf 1204357)) (node (lf 90067113590792198824411146) (lf 9371900839435329765406) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 117111747322053) (lf 8855446067257749012544) (lf 117111747322053) (lf 117111747322053)) (node (lf 13282160193960214593576) (lf 6051171644292049518604) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1006739467) (lf 954857689941966892) (lf 1006739467) (lf 1006739467)) (node (lf 1080969475564863656) (lf 837764092583591980) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1695823) (lf 950352988990685192) (lf 1695823) (lf 1695823)) (node (lf 140203773485263) (lf 9002857861673805905932) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12282159239) (lf 1008911880586788928) (lf 12282159239) (lf 12282159239)) (node (lf 105015642742935) (lf 954865381221548078) (lf 105015642742935) (lf 105015642742935)) (node (lf 2023635) (lf 950367284923760682) (lf 2023635) (lf 2023635)) (node (lf 1777849) (lf 6789167512429386874900) (lf 1777849) (lf 1777849))) (node (node (lf 3020234789) (lf 7527046288075924013086) (lf 3020234789) (lf 3020234789)) (node (lf 12685107373) (lf 8855392018564662329398) (lf 12685107373) (lf 12685107373)) (node (lf 15101305049) (lf 7010402333927667777544) (lf 15101305049) (lf 15101305049)) (node (lf 3473695) (lf 8707709969688055742500) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483101701) (lf 3219847) (lf 1062953977476120638) (lf 2483101701)) (node (lf 33538124898317) (lf 8855211866882985787432) (lf 33538124898317) (lf 33538124898317)) (node (lf 15503843527) (lf 8265096218100487585864) (lf 15503843527) (lf 15503843527)) (node (lf 1925227) (lf 792723703766220812) (lf 1925227) (lf 1925227))) (node (node (lf 5167751181) (lf 113262784528430) (lf 5167751181) (lf 5167751181)) (node (lf 1089973376418857106) (lf 9371765739143089799212) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6510207049) (lf 122607358803980) (lf 6510207049) (lf 6510207049)) (node (lf 16175194345) (lf 8560027918612425900046) (lf 16175194345) (lf 16175194345))) (node (node (lf 1269907) (lf 1080976068271767587) (lf 1269907) (lf 1269907)) (node (lf 4362543145) (lf 109959484866606) (lf 4362543145) (lf 4362543145)) (node (lf 15101272277) (lf 130856045117550) (lf 15101272277) (lf 15101272277)) (node (lf 14020088513050138345532) (lf 6936804515414115024916) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 100616656707719) (lf 1144001175226794014) (lf 100616656707719) (lf 100616656707719)) (node (lf 34638576082975) (lf 7527172404258653405242) (lf 34638576082975) (lf 34638576082975)) (node (lf 1990891) (lf 7010501413119470108680) (lf 1990891) (lf 1990891)) (node (lf 3326251) (lf 1044931881714122790) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221666949) (lf 774708756708950046) (lf 9002857882564526833714) (lf 13221666949)) (node (lf 130303739125901) (lf 7379535391378320605224) (lf 130303739125901) (lf 130303739125901)) (node (lf 1044953874296258756) (lf 954875279510765644) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 68727060930605) (lf 6789167508031340363788) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 113810124955783) (lf 1008913531129298998) (lf 113810124955783) (lf 113810124955783)) (node (lf 7852204069) (lf 8855337969871575646252) (lf 7852204069) (lf 7852204069)) (node (lf 12396716473472877428808) (lf 950352989795991572) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 8389566579) (lf 828759097989333006) (lf 8389566579) (lf 8389566579))) (node (node (lf 1548429) (lf 1080980471888609364) (lf 1548429) (lf 1548429)) (node (lf 138001528627387) (lf 1144030862041055278) (lf 138001528627387) (lf 138001528627387)) (node (lf 2056415) (lf 1098994319904112696) (lf 2056415) (lf 2056415)) (node (lf 9408965512754617893054) (lf 7010510435711887654948) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 57728185999397) (lf 8855274911780210950174) (lf 57728185999397) (lf 57728185999397)) (node (lf 1144019871287689374) (lf 8265096210403906191418) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 6778560549) (lf 8707628889501600137224) (lf 6778560549) (lf 6778560549)) (node (lf 3350935) (lf 846773498377895978) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7305658333200028598407) (lf 1080950779504255006) (lf 7231979464182001549372) (lf 7305658333200028598407)) (node (lf 8707709976289488437388) (lf 8265060171711282511912) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7315496973) (lf 9372026966613175435342) (lf 7315496973) (lf 7315496973)) (node (lf 1080994218401956012) (lf 1098975075497836556) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 7748434236364146507923) (lf 1008908577555374138) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855654) (lf 1008900882853265452) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704470204565) (lf 1004407181514620964) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023607) (lf 8707908115977032499214) (lf 2023607) (lf 2023607))) (node (node (lf 105014032031887) (lf 1144046259834699888) (lf 105014032031887) (lf 105014032031887)) (node (lf 9224227824150619963546) (lf 8855301946572114755638) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101305045) (lf 6051162634893771505672) (lf 15101305045) (lf 15101305045)) (node (lf 3350935) (lf 1062946280089419812) (lf 3350935) (lf 3350935))) (node (node (lf 128105521160357) (lf 900806795214782494) (lf 128105521160357) (lf 128105521160357)) (node (lf 12953559217) (lf 9371846814931498893376) (lf 12953559217) (lf 12953559217)) (node (lf 16040927463) (lf 8707691939896383438856) (lf 16040927463) (lf 16040927463)) (node (lf 3293521) (lf 7010609518202224869418) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1204359) (lf 3342697) (lf 855785096081817656) (lf 1204359)) (node (lf 102815948431499) (lf 1080950780309930014) (lf 102815948431499) (lf 102815948431499)) (node (lf 117111478853765) (lf 9372026958916594040896) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257833) (lf 6936615359831718608908) (lf 15638257833) (lf 15638257833))) (node (node (lf 10403029131) (lf 94568939749420) (lf 10403029131) (lf 10403029131)) (node (lf 1080969475564863656) (lf 954857684640055340) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 113813078204559) (lf 1004403881100640264) (lf 113813078204559) (lf 113813078204559)) (node (lf 1080995317913796814) (lf 8707908114877520871436) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1261056275651919880) (lf 105564056027200) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 9076653869361651925142) (lf 1144016568389681198) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826967) (lf 1098994318964588586) (lf 1826967) (lf 1826967)) (node (lf 8389615675) (lf 801737500627714068) (lf 8389615675) (lf 8389615675))) (node (node (lf 125905692598437) (lf 8855211861385427648542) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738356244535) (lf 9371954895824997842998) (lf 35738356244535) (lf 35738356244535)) (node (lf 876645) (lf 6051198663690790535176) (lf 876645) (lf 876645)) (node (lf 3195173) (lf 8707718976887310499876) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630618117) (lf 3441021) (lf 1071964475265761348) (lf 4630618117)) (node (lf 59927477723173) (lf 837761893560336424) (lf 59927477723173) (lf 59927477723173)) (node (lf 1646665) (lf 8855446071655795523656) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 7010501415318493364236) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552835723) (lf 131952334995502) (lf 112711552835723) (lf 112711552835723)) (node (lf 3825623061) (lf 9371783753541599313964) (lf 3825623061) (lf 3825623061)) (node (lf 794703) (lf 1004406080392364044) (lf 794703) (lf 794703)) (node (lf 132507057856689) (lf 6936723447322287325198) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10671579275) (lf 112163273277516) (lf 10671579275) (lf 10671579275)) (node (lf 105565532897448) (lf 1008918473160097838) (lf 105565532897448) (lf 105565532897448)) (node (lf 1843417) (lf 1004403883919212594) (lf 1843417) (lf 1843417)) (node (lf 14093884496544902398014) (lf 9002839851673342902292) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1035927981128999074) (lf 7527091324072197799966) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 69823216672815) (lf 8855337977568157040698) (lf 69823216672815) (lf 69823216672815)) (node (lf 1990819) (lf 9002749773083725561864) (lf 1990819) (lf 1990819)) (node (lf 3277107) (lf 6936804525309719674918) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1006706695) (lf 819744752982736926) (lf 7231970454783723536440) (lf 1006706695)) (node (lf 103915728511117) (lf 7379562412976084877352) (lf 103915728511117) (lf 103915728511117)) (node (lf 1044953874296258696) (lf 9371954907919625748556) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 110016824881924623630630956) (lf 8560054939110678544396) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 113260302033034) (lf 107214598537270) (lf 113260302033034) (lf 113260302033034)) (node (lf 7852236821) (lf 918828890305691692) (lf 7852236821) (lf 7852236821)) (node (lf 1990867) (lf 950367283447365652) (lf 1990867) (lf 1990867)) (node (lf 16443662549) (lf 1044931880103510030) (lf 16443662549) (lf 16443662549))) (node (node (lf 14832279693) (lf 1080987066810892384) (lf 14832279693) (lf 14832279693)) (node (lf 103916399583387) (lf 131949717749806) (lf 103916399583387) (lf 103916399583387)) (node (lf 1728667) (lf 1062965523153518652) (lf 1728667) (lf 1728667)) (node (lf 17114734817) (lf 6789167521225479897124) (lf 17114734817) (lf 17114734817))) (node (node (lf 97318121824421) (lf 7527136360068471586846) (lf 97318121824421) (lf 97318121824421)) (node (lf 35738356260921) (lf 8855446063959214129210) (lf 35738356260921) (lf 35738356260921)) (node (lf 15638241445) (lf 855780695350951944) (lf 15638241445) (lf 15638241445)) (node (lf 3473729) (lf 1062946280492073002) (lf 3473729) (lf 3473729)))) (node (node (node (lf 335881) (lf 1144003926154002462) (lf 8707746011679214305340) (lf 335881)) (node (lf 34637770743823) (lf 927833890537193512) (lf 34637770743823) (lf 34637770743823)) (node (lf 112713566560397) (lf 1080980467123880020) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574799) (lf 8707664920497642422284) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 696341) (lf 1080966172667043898) (lf 696341) (lf 696341)) (node (lf 101717107957927) (lf 1144008871808827436) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002017000365523092) (lf 1099000915631702052) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783927) (lf 792723704303091732) (lf 17114783927) (lf 17114783927))) (node (node (lf 1843393) (lf 6715371534432717832222) (lf 1843393) (lf 1843393)) (node (lf 4362575931) (lf 8265042165009354391606) (lf 4362575931) (lf 4362575931)) (node (lf 1810645) (lf 6936606350433440595976) (lf 1810645) (lf 1810645)) (node (lf 3293453) (lf 6936777502612443775012) (lf 3293453) (lf 3293453))) (node (node (lf 128104984289417) (lf 8265060166213724373022) (lf 128104984289417) (lf 128104984289417)) (node (lf 12953526449) (lf 8855355995265201438784) (lf 12953526449) (lf 12953526449)) (node (lf 16577847527) (lf 7231970428395444469768) (lf 16577847527) (lf 16577847527)) (node (lf 3490133) (lf 8781496949281563050026) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1335435) (lf 3309933) (lf 1071957878195994680) (lf 1335435)) (node (lf 1053944578930204834) (lf 6715389554328785485864) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8412670172896167502018) (lf 8265060189303468556360) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 132506789388457) (lf 8781289767206029213708) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11476787339) (lf 102258474074147) (lf 11476787339) (lf 11476787339)) (node (lf 7717969971) (lf 1144008871808188460) (lf 7717969971) (lf 7717969971)) (node (lf 999912930287337614) (lf 1062965519663857672) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1974385) (lf 9003074034455920082956) (lf 1974385) (lf 1974385))) (node (node (lf 1261056277933621256) (lf 1008916278633300040) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1515577) (lf 954868679756480558) (lf 1515577) (lf 1515577)) (node (lf 9076798002143725928598) (lf 116011094638652) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114816699) (lf 882802293920530452) (lf 17114816699) (lf 17114816699))) (node (node (lf 1026913085091496068) (lf 864777994169073694) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 35738356211759) (lf 7379562422871689527354) (lf 35738356211759) (lf 35738356211759)) (node (lf 1925349) (lf 6936642379230459625480) (lf 1925349) (lf 1925349)) (node (lf 3162407) (lf 8781713118765142343716) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9463472261) (lf 3383707) (lf 1099008063262589036) (lf 9463472261)) (node (lf 97318390292645) (lf 927833887449923624) (lf 97318390292645) (lf 97318390292645)) (node (lf 7047028745) (lf 9372026963314640552008) (lf 7047028745) (lf 7047028745)) (node (lf 16846282987) (lf 9002749775282748817420) (lf 16846282987) (lf 16846282987))) (node (node (lf 13758734477) (lf 139651063988270) (lf 13758734477) (lf 13758734477)) (node (lf 7852236851) (lf 7822284272944942678060) (lf 7852236851) (lf 7852236851)) (node (lf 630857) (lf 1044951121422778380) (lf 630857) (lf 630857)) (node (lf 16846332147) (lf 792727002435371022) (lf 16846332147) (lf 16846332147))) (node (node (lf 1269909) (lf 1080977167783411747) (lf 1269909) (lf 1269909)) (node (lf 33539064487979) (lf 954876376337989678) (lf 33539064487979) (lf 33539064487979)) (node (lf 1007691) (lf 950367285460631602) (lf 1007691) (lf 1007691)) (node (lf 17114816759) (lf 8781496937186935144468) (lf 17114816759) (lf 17114816759))) (node (node (lf 1384489) (lf 819742001921966110) (lf 1384489) (lf 1384489)) (node (lf 140200686117051) (lf 8265060181606887161914) (lf 140200686117051) (lf 140200686117051)) (node (lf 7852597349) (lf 6936723444023752441864) (lf 7852597349) (lf 7852597349)) (node (lf 3506485) (lf 7010609516003201613862) (lf 3506485) (lf 3506485)))) (node (node (node (lf 10134560903) (lf 927831144039825438) (lf 9002857885863061717048) (lf 10134560903)) (node (lf 130304812884133) (lf 8265006128515753967656) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758980235) (lf 8265096221399022469198) (lf 13758980235) (lf 13758980235)) (node (lf 132507057873069) (lf 801737500090843148) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 122893) (lf 900822190994817082) (lf 122893) (lf 122893)) (node (lf 11363716799950966112276) (lf 8855364991469339918380) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 102762974726248130400632900) (lf 116010289233956) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523800691) (lf 7010564466812788293646) (lf 8523800691) (lf 8523800691))) (node (node (lf 10551960965571011592206) (lf 123158389555296) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 138001528610995) (lf 8264979114614571089974) (lf 138001528610995) (lf 138001528610995)) (node (lf 9224371956932425629850) (lf 1099000917242314812) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 139654084690112) (lf 8707628904894762926116) (lf 139654084690112) (lf 139654084690112))) (node (node (lf 101716705222823) (lf 8855301933377975222302) (lf 101716705222823) (lf 101716705222823)) (node (lf 175926223028284) (lf 9372026955618059157562) (lf 175926223028284) (lf 175926223028284)) (node (lf 16443547845) (lf 1071953477465128968) (lf 16443547845) (lf 16443547845)) (node (lf 3178821) (lf 6936777505910978658346) (lf 3178821) (lf 3178821)))) (node (node (node (lf 110512261111943) (lf 864783498371137576) (lf 9003074060844199149628) (lf 110512261111943)) (node (lf 61027123585063) (lf 9371900844932887904296) (lf 61027123585063) (lf 61027123585063)) (node (lf 130305886822541) (lf 9372026976508780085344) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438094895) (lf 8560117989505461846028) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1237015) (lf 1144016568389681187) (lf 1237015) (lf 1237015)) (node (lf 105015777091735) (lf 1008906378532012078) (lf 105015777091735) (lf 105015777091735)) (node (lf 974919) (lf 950367284655325222) (lf 974919) (lf 974919)) (node (lf 2023657) (lf 7231862348601457147924) (lf 2023657) (lf 2023657))) (node (node (lf 319523) (lf 8264898036627138740254) (lf 319523) (lf 319523)) (node (lf 8389107771) (lf 8265060179407863906358) (lf 8389107771) (lf 8389107771)) (node (lf 1040479) (lf 8781280757807751200776) (lf 1040479) (lf 1040479)) (node (lf 3375385) (lf 6936804524210208047140) (lf 3375385) (lf 3375385))) (node (node (lf 8560118005452542083208) (lf 7822347315643144585246) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1614019) (lf 8265069192104676802624) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266164902) (lf 9002857859474782650376) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408225) (lf 8707746001783609655338) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162467) (lf 846774598292176946) (lf 77978150488493595035746308)) (node (lf 25841543503883) (lf 8265096195010743402526) (lf 25841543503883) (lf 25841543503883)) (node (lf 97926681079912863791333380) (lf 8855392024062220468288) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108807456308923179341512744) (lf 8707908112678497615880) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 900812293645844612) (lf 94562496659500) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 106114751766697) (lf 9372026945722454507560) (lf 106114751766697) (lf 106114751766697)) (node (lf 1062970472097464460) (lf 950337595827666952) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 140203907735783) (lf 8560136003903971360780) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12282159251) (lf 927848738507571264) (lf 12282159251) (lf 12282159251)) (node (lf 105015642841239) (lf 900822184887795758) (lf 105015642841239) (lf 105015642841239)) (node (lf 2023641) (lf 950360687853895722) (lf 2023641) (lf 2023641)) (node (lf 16443580601) (lf 792724803814735892) (lf 16443580601) (lf 16443580601))) (node (node (lf 1400995) (lf 6862963501421172195358) (lf 1400995) (lf 1400995)) (node (lf 8389107757) (lf 927841587118587958) (lf 8389107757) (lf 8389107757)) (node (lf 1826975) (lf 6567680476157833232392) (lf 1826975) (lf 1826975)) (node (lf 3359007) (lf 9002839860469435924516) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1089541) (lf 3252619) (lf 1062952877964492860) (lf 1089541)) (node (lf 33538124898341) (lf 7600833269868454576168) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893181639) (lf 8855365006862502707272) (lf 13893181639) (lf 13893181639)) (node (lf 132506789159081) (lf 8559955859918876213260) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1155085) (lf 109955994992675) (lf 1155085) (lf 1155085)) (node (lf 837769598262853778) (lf 7822239236948668891180) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6510207053) (lf 950350790235832332) (lf 6510207053) (lf 6510207053)) (node (lf 132507192107241) (lf 792723703900438542) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3959644179) (lf 927853686511222860) (lf 3959644179) (lf 3959644179)) (node (lf 4362543145) (lf 954873077803057198) (lf 4362543145) (lf 4362543145)) (node (lf 6510288969) (lf 127558315540584) (lf 6510288969) (lf 6510288969)) (node (lf 14020088513050675347548) (lf 6936777493816350752788) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 88859811084653856798556166) (lf 1008893184392413214) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823350956063) (lf 8855301948771138011194) (lf 69823350956063) (lf 69823350956063)) (node (lf 1990887) (lf 6567779555349635563528) (lf 1990887) (lf 1990887)) (node (lf 3162411) (lf 8707628905994274553894) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074117765) (lf 3539327) (lf 7010609522600271380530) (lf 11074117765)) (node (lf 95119232770189) (lf 819747499480105000) (lf 95119232770189) (lf 95119232770189)) (node (lf 119310502109321) (lf 9371873843126332932172) (lf 119310502109321) (lf 119310502109321)) (node (lf 1941613) (lf 8560036924712169029644) (lf 1941613) (lf 1941613))) (node (node (lf 5301985295) (lf 918834384642531382) (lf 5301985295) (lf 5301985295)) (node (lf 4094107669) (lf 7527172396562072010796) (lf 4094107669) (lf 4094107669)) (node (lf 794697) (lf 950352989393338382) (lf 794697) (lf 794697)) (node (lf 9224480056519836713138) (lf 8707628892800135020558) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220749) (lf 1008922877850550356) (lf 1220749) (lf 1220749)) (node (lf 94905178124558541550600218) (lf 1008922871206674478) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2056413) (lf 1004407182856798264) (lf 2056413) (lf 2056413)) (node (lf 140204578889919) (lf 792724804888477732) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 57728185999399) (lf 7600896314765679738910) (lf 57728185999399) (lf 57728185999399)) (node (lf 864796144299327646) (lf 8855364999165921312826) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7315693605) (lf 6936741458422261956616) (lf 7315693605) (lf 7315693605)) (node (lf 3359035) (lf 8707908129171172032550) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355835527) (lf 1008913529518686238) (lf 9003056044246666379320) (lf 13355835527)) (node (lf 8707655931444491223180) (lf 8265042157312772997160) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1679437) (lf 1008919574550937678) (lf 1679437) (lf 1679437)) (node (lf 130307497500845) (lf 1044931879969292300) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12013707411) (lf 954865381221621818) (lf 12013707411) (lf 12013707411)) (node (lf 34638441930791) (lf 954857687324721196) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311307415701) (lf 1004403882979688484) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023667) (lf 8707709957593427836942) (lf 2023667) (lf 2023667))) (node (node (lf 10671546511) (lf 131949717749827) (lf 10671546511) (lf 10671546511)) (node (lf 7010609527555859234970) (lf 7600923349557583544374) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6241820749) (lf 1062977069569114216) (lf 6241820749) (lf 6241820749)) (node (lf 3285391) (lf 846773497975242788) (lf 3285391) (lf 3285391))) (node (node (lf 97318121808009) (lf 7822320294045380313118) (lf 97318121808009) (lf 97318121808009)) (node (lf 1581247) (lf 8265042170506912530496) (lf 1581247) (lf 1581247)) (node (lf 7047274535) (lf 7010591485112017682440) (lf 7047274535) (lf 7047274535)) (node (lf 3391821) (lf 8560118005998136262698) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1335429) (lf 3178857) (lf 1062947380406353970) (lf 1335429)) (node (lf 90068884532267570048622626) (lf 8855446048566051340318) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 125907840344261) (lf 1008911877969543232) (lf 125907840344261) (lf 125907840344261)) (node (lf 16175145191) (lf 6272532573176966791180) (lf 16175145191) (lf 16175145191))) (node (node (lf 2885787659) (lf 954870334929666092) (lf 2885787659) (lf 2885787659)) (node (lf 131953275011240) (lf 864785690750468140) (lf 131953275011240) (lf 131953275011240)) (node (lf 7449731087) (lf 116010289004552) (lf 7449731087) (lf 7449731087)) (node (lf 140203773452495) (lf 8560145011103226118156) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 819742003734659206) (lf 1008913531800387648) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135802505322663) (lf 1008908577555300398) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728663) (lf 1044951123436044330) (lf 1728663) (lf 1728663)) (node (lf 1108019664322756792) (lf 6936741465019331723284) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 6778363941) (lf 7600833264370896437278) (lf 6778363941) (lf 6778363941)) (node (lf 12953559213) (lf 954863184882860086) (lf 12953559213) (lf 12953559213)) (node (lf 1843421) (lf 8559928836122088685576) (lf 1843421) (lf 1843421)) (node (lf 3490079) (lf 8781496945983028166692) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630585349) (lf 3375485) (lf 1098982774495150142) (lf 4630585349)) (node (lf 59927477723179) (lf 774711503206318120) (lf 59927477723179) (lf 59927477723179)) (node (lf 13893165191) (lf 8855392028460266979400) (lf 13893165191) (lf 13893165191)) (node (lf 7449976939) (lf 6567779557548658819084) (lf 7449976939) (lf 7449976939))) (node (node (lf 9887797121270128132100) (lf 116561319460910) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8929061901273685835922) (lf 7527109346167288709164) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7583948873) (lf 950357387305697292) (lf 7583948873) (lf 7583948873)) (node (lf 132507192074417) (lf 8707601871202370748430) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1269899) (lf 1080976068271767619) (lf 1269899) (lf 1269899)) (node (lf 12953526455) (lf 1144024264971190318) (lf 12953526455) (lf 12953526455)) (node (lf 14564368585) (lf 130856850423918) (lf 14564368585) (lf 14564368585)) (node (lf 14020088509751603462204) (lf 7010591491709087449108) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 127005875314855) (lf 6863008537417445982238) (lf 127005875314855) (lf 127005875314855)) (node (lf 69823216705583) (lf 7600959380553625829434) (lf 69823216705583) (lf 69823216705583)) (node (lf 1925315) (lf 8560027915313891016712) (lf 1925315) (lf 1925315)) (node (lf 3391789) (lf 1062946280223637542) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221798021) (lf 878296495940796446) (lf 8707718984583891894322) (lf 13221798021)) (node (lf 103915728511141) (lf 8264979106917989695528) (lf 103915728511141) (lf 103915728511141)) (node (lf 972888033719779464) (lf 9371900864724097204300) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 62129722466349) (lf 6936741460621285212172) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 86871016292486) (lf 1080963977066709046) (lf 86871016292486) (lf 86871016292486)) (node (lf 7852204053) (lf 900814491796176940) (lf 7852204053) (lf 7852204053)) (node (lf 696403) (lf 116010289102868) (lf 696403) (lf 696403)) (node (lf 68727329300565) (lf 846773496498847758) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1810573) (lf 116559172304980) (lf 1810573) (lf 1810573)) (node (lf 103916399648939) (lf 1080987063388209198) (lf 103916399648939) (lf 103916399648939)) (node (lf 1826971) (lf 1099000916973879352) (lf 1826971) (lf 1826971)) (node (lf 2089201) (lf 8560036937906308562980) (lf 2089201) (lf 2089201))) (node (node (lf 57727112224777) (lf 837756400431480862) (lf 57727112224777) (lf 57727112224777)) (node (lf 1144019871287656606) (lf 8855392020763685584954) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15906709733) (lf 801737499822407688) (lf 15906709733) (lf 15906709733)) (node (lf 3375425) (lf 855780697632653354) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1122313) (lf 1080971123556745246) (lf 8707718990081450033212) (lf 1122313)) (node (lf 34637770743847) (lf 918826691282436136) (lf 34637770743847) (lf 34637770743847)) (node (lf 59928551661581) (lf 8855446078252865290324) (lf 59928551661581) (lf 59928551661581)) (node (lf 1067481769849749676) (lf 6789203536828359393292) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1220629) (lf 1008913531397734458) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 9371954890327439704108) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834406084) (lf 1062965521542905892) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114783987) (lf 8781695092272004923406) (lf 17114783987) (lf 17114783987))) (node (node (lf 8191210140077751713934) (lf 139648916504700) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9224218816401005428890) (lf 864791192335286326) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101305037) (lf 6272523563778688778248) (lf 15101305037) (lf 15101305037)) (node (lf 3547567) (lf 1071953479344177188) (lf 3547567) (lf 3547567))) (node (node (lf 128104447385737) (lf 9371846796239801221150) (lf 128104447385737) (lf 128104447385737)) (node (lf 12953559217) (lf 7600977398250670227520) (lf 12953559217) (lf 12953559217)) (node (lf 16577798375) (lf 8781478916191355863048) (lf 16577798375) (lf 16577798375)) (node (lf 3375445) (lf 7231970447087142141994) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1335431) (lf 3178861) (lf 882806693846089784) (lf 1335431)) (node (lf 129205167038635) (lf 9372026940224896368670) (lf 129205167038635) (lf 129205167038635)) (node (lf 125907571875973) (lf 1144019866925105216) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108608430249) (lf 7010402336126691033100) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11476770955) (lf 1144008874291871788) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 1008900880973807660) (lf 1466419) (lf 1466419)) (node (lf 131405532717199) (lf 950362884595482632) (lf 131405532717199) (lf 131405532717199)) (node (lf 1144046262788374734) (lf 8781695091172493295628) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1261056277933637652) (lf 107215269625920) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 9076626847213796245654) (lf 900825483422728238) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023623) (lf 116010423550002) (lf 2023623) (lf 2023623)) (node (lf 8523833403) (lf 828759098391986196) (lf 8523833403) (lf 8523833403))) (node (node (lf 774711505958748292) (lf 774706005648179230) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 35738356244527) (lf 1080963974449463350) (lf 35738356244527) (lf 35738356244527)) (node (lf 876647) (lf 792714907404632072) (lf 876647) (lf 876647)) (node (lf 3227941) (lf 9002866882067200196644) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483200005) (lf 3506557) (lf 1062977067220303976) (lf 2483200005)) (node (lf 59926403915789) (lf 864783491727212584) (lf 59926403915789) (lf 59926403915789)) (node (lf 7047028805) (lf 1008916276016054344) (lf 7047028805) (lf 7047028805)) (node (lf 16846266603) (lf 8560027917512914272268) (lf 16846266603) (lf 16846266603))) (node (node (lf 11610988677) (lf 131954482479150) (lf 11610988677) (lf 11610988677)) (node (lf 7852204083) (lf 7379562415175108132908) (lf 7852204083) (lf 7852204083)) (node (lf 925775) (lf 950363984375562252) (lf 925775) (lf 925775)) (node (lf 16175177905) (lf 7010510423617259749390) (lf 16175177905) (lf 16175177905))) (node (node (lf 12550660251) (lf 1144026468625399884) (lf 12550660251) (lf 12550660251)) (node (lf 1531963) (lf 1080976068271767598) (lf 1531963) (lf 1531963)) (node (lf 1777865) (lf 950362887414054962) (lf 1777865) (lf 1777865)) (node (lf 14093884496544365527102) (lf 7010609506107596963860) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1035920284480454790) (lf 7600878300367170224158) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 69823216672799) (lf 900822188377571386) (lf 69823216672799) (lf 69823216672799)) (node (lf 8929278100447367282850) (lf 6272640657369000624136) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375413) (lf 8560118003799113007142) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2617319431) (lf 878301993499017246) (lf 8560136028093227171896) (lf 2617319431)) (node (lf 130304812916909) (lf 7527136365566029725736) (lf 130304812916909) (lf 130304812916909)) (node (lf 1044953874296242312) (lf 1080976069077368908) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 110016382146554406048989228) (lf 8707628891700623392780) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 113260302033030) (lf 1144014371850010678) (lf 113260302033030) (lf 113260302033030)) (node (lf 7852040213) (lf 9371864818334892130348) (lf 7852040213) (lf 7852040213)) (node (lf 1728659) (lf 1044951121959649300) (lf 1728659) (lf 1728659)) (node (lf 16443547861) (lf 1062946278613024782) (lf 16443547861) (lf 16443547861))) (node (node (lf 14832607381) (lf 1080987063388209219) (lf 14832607381) (lf 14832607381)) (node (lf 138001394393259) (lf 1144046255204073518) (lf 138001394393259) (lf 138001394393259)) (node (lf 2056395) (lf 1062972120223285308) (lf 2056395) (lf 2056395)) (node (lf 1974497) (lf 6936741473815424745508) (lf 1974497) (lf 1974497))) (node (node (lf 101716168335525) (lf 7600923336363444011038) (lf 101716168335525) (lf 101716168335525)) (node (lf 1441187619047702584) (lf 1008908579434659898) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443613413) (lf 882802293115224072) (lf 16443613413) (lf 16443613413)) (node (lf 3506497) (lf 1071953479746830378) (lf 3506497) (lf 3506497)))) (node (node (node (lf 598025) (lf 1144021518340046878) (lf 8707908141265799938108) (lf 598025)) (node (lf 61027123585067) (lf 9371873823335123632168) (lf 61027123585067) (lf 61027123585067)) (node (lf 130305886871693) (lf 9372026969911710318676) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826572574767) (lf 6936804511016068513804) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14295408787) (lf 102262903357475) (lf 14295408787) (lf 14295408787)) (node (lf 101717107957911) (lf 837769590141796398) (lf 101717107957911) (lf 101717107957911)) (node (lf 974937) (lf 950352991003951142) (lf 974937) (lf 974937)) (node (lf 16577781943) (lf 6567779561946705330196) (lf 16577781943) (lf 16577781943))) (node (node (lf 15033958558) (lf 6862945487022662680606) (lf 15033958558) (lf 15033958558)) (node (lf 35738222026797) (lf 900819989354315830) (lf 35738222026797) (lf 35738222026797)) (node (lf 1810637) (lf 7010393326728413020168) (lf 1810637) (lf 1810637)) (node (lf 3326221) (lf 8707664933691781955620) (lf 3326221) (lf 3326221))) (node (node (lf 6789194545579406164104) (lf 8855355976573503766558) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1581241) (lf 918839885421969472) (lf 1581241) (lf 1581241)) (node (lf 16040911047) (lf 8560136001704948105224) (lf 16040911047) (lf 16040911047)) (node (lf 3539285) (lf 9002857878166480322602) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1597579) (lf 3342701) (lf 1098979475960266808) (lf 1597579)) (node (lf 1053936882281627786) (lf 6862963506918730334248) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 7822338331541218279556) (lf 8855355999663247949896) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241449) (lf 6051198665889813790732) (lf 15638241449) (lf 15638241449))) (node (node (lf 13624270987) (lf 102265520603182) (lf 13624270987) (lf 13624270987)) (node (lf 92487031319406406267060242) (lf 6863008545114027376684) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1071978770998050958) (lf 1098994316682887176) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 62129856946281) (lf 6789068429939049660430) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1269787) (lf 1008916280780783688) (lf 1269787) (lf 1269787)) (node (lf 4362543159) (lf 1008911876090232878) (lf 4362543159) (lf 4362543159)) (node (lf 1777753) (lf 122608164405308) (lf 1777753) (lf 1777753)) (node (lf 16846315707) (lf 1044931880506163220) (lf 16846315707) (lf 16846315707))) (node (node (lf 1026915284114751620) (lf 900806791724908574) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 35738356211743) (lf 7527136375461634375738) (lf 35738356211743) (lf 35738356211743)) (node (lf 1990885) (lf 9002677715489687502856) (lf 1990885) (lf 1990885)) (node (lf 3211559) (lf 9003074047650059616292) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000343173) (lf 3408255) (lf 6936804531906789441586) (lf 10000343173)) (node (lf 103915728511147) (lf 1008898681950552104) (lf 103915728511147) (lf 103915728511147)) (node (lf 128106595147973) (lf 1144024264971616328) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943819) (lf 6272640659568023879692) (lf 16040943819) (lf 16040943819))) (node (node (lf 918828891447050372) (lf 837769597188259894) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3422855189) (lf 8265006130714777223212) (lf 3422855189) (lf 3422855189)) (node (lf 7584096333) (lf 1044957718492545036) (lf 7584096333) (lf 7584096333)) (node (lf 16443662515) (lf 6789167509130851991566) (lf 16443662515) (lf 16443662515))) (node (node (lf 1269901) (lf 1080977167783411779) (lf 1269901) (lf 1269901)) (node (lf 34638576115755) (lf 1008919572671741998) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007643) (lf 1062965522482430002) (lf 1007643) (lf 1007643)) (node (lf 17114816751) (lf 9002857866071852417044) (lf 17114816751) (lf 17114816751))) (node (node (lf 31338833174565) (lf 9371765731446508404766) (lf 31338833174565) (lf 31338833174565)) (node (lf 105015911309471) (lf 8855355991966666555450) (lf 105015911309471) (lf 105015911309471)) (node (lf 7047258181) (lf 7010510420318724866056) (lf 7047258181) (lf 7047258181)) (node (lf 3359031) (lf 8560136018197622521894) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208302727) (lf 927848736225869854) (lf 9002866893062316474424) (lf 11208302727)) (node (lf 130303739076749) (lf 8855301938875533361192) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772278987) (lf 8855392031758801862734) (lf 15772278987) (lf 15772278987)) (node (lf 130307900154029) (lf 828759097855115276) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 122889) (lf 918836589504331834) (lf 122889) (lf 122889)) (node (lf 11363716799950965997588) (lf 927836089560449068) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 102762089264516544363790356) (lf 122607359000612) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986896951) (lf 6936804512115580141582) (lf 7986896951) (lf 7986896951))) (node (node (lf 10551960982613777399830) (lf 1144037461594194016) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 105015911211163) (lf 837769594571014198) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810525) (lf 1062965523287736382) (lf 1810525) (lf 1810525)) (node (lf 3195139) (lf 8781415881189735350308) (lf 3195139) (lf 3195139))) (node (node (lf 97318121824393) (lf 864777998195752990) (lf 97318121824393) (lf 97318121824393)) (node (lf 175926223028280) (lf 1144016568390221882) (lf 175926223028280) (lf 175926223028280)) (node (lf 16443547813) (lf 6789203534629336137736) (lf 16443547813) (lf 16443547813)) (node (lf 3195205) (lf 8560090984400371990570) (lf 3195205) (lf 3195205)))) (node (node (node (lf 110512261111941) (lf 927848736896958504) (lf 8560172060188781084734) (lf 110512261111941)) (node (lf 61026049777679) (lf 8855446054063609479208) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960629901) (lf 1144037459111149664) (lf 130306960629901) (lf 130306960629901)) (node (lf 110621361578709332567834702) (lf 8707691942095406694412) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 253975) (lf 1144016570873266234) (lf 253975) (lf 253975)) (node (lf 135802505339063) (lf 1080963973643681838) (lf 135802505339063) (lf 135802505339063)) (node (lf 974871) (lf 1062965521677123622) (lf 974871) (lf 974871)) (node (lf 2023609) (lf 8560027921910960783380) (lf 2023609) (lf 2023609))) (node (node (lf 352291) (lf 8855193846986918133790) (lf 352291) (lf 352291)) (node (lf 68723570860077) (lf 8855355989767643299894) (lf 68723570860077) (lf 68723570860077)) (node (lf 778271) (lf 6051171642093026263048) (lf 778271) (lf 778271)) (node (lf 3408153) (lf 7010591500505180471332) (lf 3408153) (lf 3408153))) (node (node (lf 8560118009301034123400) (lf 8265069173412979130398) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1630403) (lf 8855365002464456196160) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 7231979435594699227144) (lf 1908841) (lf 1908841)) (node (lf 3440993) (lf 8707908131370195288106) (lf 3440993) (lf 3440993)))))))
set_option maxRecDepth 524288 in
private def p34784 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x289608d82c7022921ee2be86e3076e1cd243cc8790b0612d451348798776134443c887b23861bb429884d10c2610a428e8759021a28b43258a2522ee103407c808108a546be2b2872b106220cc3fe91b4a35728bc8df8a2b0aca1b5c36a853109a215f48dc86c910f221ec510838322fa46ac8d78831143a25c441986ed0b0e0efc08587fd0a3a162c2938a230852470e22b85b70aba19141b651c187b60e9450d51bfa37e05d451051bf945e1b248dec3830e2615f40b98971065203fc8de51b98d920dcc51791b9145605d40b98a2112e20ca42bf80ff0ea228c438991bd874e0f6c3e787d1107a20cc3c3883102be46ee29d872aa37314a451785650af20dcc364858b0ffa2004419880310621f5c3958715143e0e2c51091b786520f828dac5290b1546ce39a91b1907620f43e783daa35f0e9c2bf91938aca45f48c9883109ee20cc3fe858aa35b049438a857f02060a641d483450f9220cc3c4815ea3571b8c1d09192a353109c22a51a7a1621caa8d2c8331061465629284cf0ac246528d1c57f073204940af51a189c21fc441987890efe057406f8114a32b03d48ca519f85320b728cec7f5100620dc395519b8e5642c4845519985320d123f9c8290fe5465e2678521232b138485ad0b52115464e2be871322fa1cd44188833107d46462708117231f1fc4419877ea31b057c27f8734a16342c4418518b89a21b5c31e85b6a3130c7c1ed51878d921caa8c2c8030f1d460e1ed91818f0e45fe41e87cea2fb1c4c395517b88c615720c8c03b032145e6297857509e145de2b9840d09e1454e04b90cc8bf719043494303830a45dc181851d0bf6454a8bbc185036a44ae375912aa2eb16b42d880eb055945ce2d885a500be06da3c1c8030f0545c6050855ca2df14dc28e516d8c6e450a8b5c63b043945a62d6866a903f062440f51678c6a09aa8b2c63304f2024410851638be607848885161819e457e031851ca2bb17b4349515b812209c410851598d620f941495131860a44c28abc6ed22ab14dc314870ea2a701ac0db5151813a087a8a7c1f30525102e1fd846f081545363d38792a297062435f82aaa293062436282aa8fc71fe43f151478f3a1e4a8a2c1890b3e0aaa8a1c47708fe15720d5c26f0676083c1068597000a06aa8a0c47b0ab944fe3188658a27b17bc2db513b8482088289cc42b004944de04780aea26b0fec26d8408a267062400a82aaa26306242d285ad0376005415750878c66421a897c52f0a3944b634e8292a25717ec28e50b9809a42e2894c6350cd5449e09d8139004944963a48692a24716b434951078bda1ab4883475f8ebe001a890c5db0cd5447e321855c884b0ff423e8424a113060c844478588f211cc2ae476f8ede1e1288ec557090d06760c185d50339446e2ed91198306067288bc0670a3944561fe8424a22701ac28e511180ca06da887c5df0333060c0cc481f81ce43623b6c76d103d1e76415879ca21b060c02785e103391e8640b86568ec71d8c3d0480d8b321db4406510b892e1572884c3ff00ce12642fb8432a20f1d1434951058cd2440e31b86390ab9440631a8692a1ff055c2ae41b18b6e00940d885b7004a1bdc87ec10d063143ee00d82150559067e0c185df0d7e067c00682aaa1f31e7c3d4c82d0f51122e0ea818321f2066c2cd859d091543e6004800b036e169410f50f78c76087a87ac6b70cd51ed60c1800b033d1d9e3b387b4a1e704c41b550f18306067a877c7a70ee119c60c18670a1db0ff402785e1084143ae1fe804f0bc2108a874c1830baa06623d3c82b0f4d122e0db8013043d121624585450909439e1fe8425004a15dc22e8486a1cb005407d50e3a16e0562870c659015e20743bac7f90ee9437e29790dd8aea13ca86dc7730fc3209c3f050d98d7e0ab286bc08f046202ba0cbc183032d43560c1804f0bc2066a869c81b0f2f209c3cb50d18c8a028c11050cf813a4336320821e8ce30d2415382a9001a167c0cf466d8cda167433850c982fe016413881a681af20f43c340d581aa004c06b4c19a192306460f84ab184d306626184b71831432e0c4812d02620ab2864c4c9097a12c462150c780ae179c0d350c5825e430e051855ca183140c280809b217f027c2ae50ab813a18ec1114d9f8b021344296851c9b2b36546cf82bf1b69365616182c11b29429e2c090aa888b160c853443f888a10fc28e4cb98c821a5265bccb71972147285ec643043d42ee1b784578e421c7c2db4135826605bc09a802488a3115c2828450a1730ff427685dd084918fe0c185e1033d18f631f863d0ab942de096812f004942d63fe860d90661fc2305c60d0b26182a859c135014942c641987fca15f060c0c281fc8e7b161428e873d0ab91d1e2c2851d0e8e157227dc4ff09f61cd2856c583084e42ae22c849ca1531604853c4270941429622c8480a1471c7436282ac8d33190411146978d32169434b50a18f0e20f43be509f8dea0f3284ec73521371e3c4018844a1331bdc2db50978436087c098864306d319142ae436786d2156c1b346558c62195284ac5e50c661a02099c105026605ba849c31f072a0a641775091820203d408c508f85320dd416e508d8d461a8483b508b8af214842b0858a8133040c0af4095812a02642ae50898096067a843c17f04ee0cec107508581ce0aaa841c17b0321) (ReplayFast.packedGroup 6 0xaba155c18905550a9e0c482a685530624154480383124212400c3bf24151e9637791ea8f0306148b1458b830e4342245c23d091504ce2c3813283a7074c3ab8ac10b16132455b458b90f22b0414a858b065621e403a85711ba2130c25b8ab91576109c853845900b6020405c86018086120a2c5c879158201d414a870b0b162adc04486008b171c2c29a8ac1098612dc55c8abb084e429c226845500b6010c04044f38a6e188c38741d389e621e419581d282df161c0b741d3957e496443c80750a5215e43a78ac3158a15942c587fd10021ffc4198803105220c43d287810236044c07e84ff02020c4c55081d3098e2ada0e9c6ed07260c640d08ac30e9e2b1455f856510f201d429b924b05a2074a92cc4cb1581495607a8116943f161450f525388521472279cabf063a21e49298abd0aea134455f8529158615942bc858b0ffe20a43c09255063a21e403a811301de1c14279525788b2121a92ac531157a21e418e9253a11603d43ff88290f02494603a8112a49f00f4040524d8b06109c28e524b8e621c4c3ae872b0c461b243875249859e0b5c7be5247a30e1c3a922c7c90f11490e221851ca4830efc0858314a47f136c698523d8fb620da91dc5790b1548e62bf80ff02bd48de0778112a46b47f408d5233a2fe0f7a918c7cf07b948be8ff8112a45b1e0441487d307b520ee41e857d10761cd2915d1fd022548a638b857d07561b8c39a518da31a13e427b909c89bf133c26f5227a4420f82300c6011bb1437e2bf90dea44b154428e4a8f87722a3a3b4c0070ff21da2513c57f144d43360c390cca3df03fc08b50f780ea046a04cc57f076e026250fc4b509822aec50f8ab88feb109c8f747db90061fd23bdc7db0ef51fa641e87e8823b061c87b4113823a13e40895213876a484a911c7bf0f9d488608b921fa3fa1f4a90ec4f909ee0bc2277c4d109dd45de2689176a43720143ec83e0a4333e8475982791f6125c637a897123d1485e1d283dea42b1f3c1ef521383460bc23d9c8250f65460e2bf9182a4230e6407f91a387b646048d151df8afe030c8ef83dca41f46943e849718e3a0f0409b8971241548361d8909d8afa42728d9c57d2365482e2c3810b026e05ba8e8c4590ab9287605c8158862715e42b2871314390c46188851b0625427684e815ea397151c2a4836aa37b0de41ed50df82be43768c083dea19f45fc1ee4a3189a2437a3e4c8330f911efe41e87be945f1bbc37985b6945b47341ef4a2b89a24372514c53f10f51f663ed87d8944720041bc91ca8fd720943f54a2180ee046a50fc68b084e116424d4a1d8e6a471c2c54971a19e0db243cc97114561d5c0ba8a21052a28bc2b88535143e47445188879065246f41c186d31a32404c514814909e5286e07a811492e347445188a1d0eb228b451787130aca47843fd883d1076288c4b88a1b237315f41dc91b8a4130b3c08a4a2382e2287650e85371445481e19483dea3ef13542ae4a1d943e21e48fb8a1d0dda1c3c2658a2d0c46288e2638a22a3ef47dc510520589ae134407d51c38e2621ea8dac07702291e1e3e787d7107a200c3c388012386057a513d1b501fe20140af87918fb61e4250fd1d1146215f450f832f143a1b8c0ba8a2b145e1c4c2b291e10ff620f441d8a270e69480e17787c190521f02900c11723ff1ffc8fec8290f01470637586e70b6d287e51091d1146247044b883a7063a15f443c80ff145e1c4c1c183db0f9e1f443e987d7107a20cc41488031076287c418878110021cd429d872b09ee47843698117145628a407791fb8a6a47e62b891e2a383288418e8173145628bc8e88a310aca0e0c8f0880110061f5c8e051f7945e474451887130aca46ac8e391e0a307460c0af51cba3960f6a8fac83310621cb28f9c7cf0fae20f440187871002057c29d858aa3e30e848d891aaa2ff45fc41d51ef8d16126a8f6c71b0e3216da8f5c4d50e321b1a3c7c78f23960f728f4c5850e3a0f0c3a651e789a215cc27951e58da646528f1c4d109e513be20684eea3c315e48da51df8fae46140b051dd8b9e19aa8edc4d109dd47664018800a3af039c15350a1a142045a8eac109011710ac28e40898112002404551d38e3a0e428e8c74f0ea228b42658a2aa38713e42c5487990f228c48e187511455470e8e18565145d470e29485790b16200440187d7145e470c510832907060f828e1c8790ea628c28d0c561099e03fc294857f234146fe38a83790e55466e1c1919a90f321e451751b98cee1cda8d7c32105dd46362be918c943f15f450f519386fa1caa8c6c58b0ff620f450fc7871076463243cc879143e1b241be91af14420e6c8c991bf1455464e2be9192a35f21e450f837d0e2e15f43648175235e28aa3f8c3290fe121e68dc8a21065221e451491b91442470c4b883a70afa1b243f851918a4a133c8c847c58fb61f128e7d08b07b6473640091cb90061f5a8e4c38322f91fc6267852501fe03d408b877d0efe20f441987870fe2057c29d84e0a37321e45148175237228aa8e3c7fb238b20f441d51c3a38605cc51551c390f228a48dcc6c9232946ae2be86e307421cd2513c3b5143521e62ba8131235628bc8df8a2b0aca1c4c36b86d50afa46e436491af02e225c429480ff0b161fec3fe87ff107a20cc414883b10621e04393887b143a289403b88791445)) (q (ReplayFast.packedGroup 6 0x87a974cab90ff54b9e02f924ea5cb200c15581590036003405f52e38086445296bc4010ab94a2e96b81d302e24a2c3ac8ae515d6265407f875921162bcc3fd80d715324b861dc92d2a5bf1d6457552bf8d16126a945c1d302ea4a2a946d09b0e714a2e26581d3257e2b8c576928b159601dc0b8928d13254b763699192a5b7146c0b752d9875e49ea96bc75303a54b561d992d38186058a968c55d06da4b3e32280a3043d026607f80f50642045c8c8877d0a76035c04c52cd8f861f048c28a29908228a28c6c12507621c5c8c652cb808e43c2963c07f0049185e30b86210b6d4b0e31a85b6a5174a2c2658ae2a517074c95f83f725162bb42b0908b02e21ff43ff89970c1a47f407f80f509c2045c08a86c906564b0c43c528ba57e4a2a8c9c71523254a2e0e9928b02e24a144c987ef238a1d4c9638aeea58b002c96252c98e3a0daa963d16b152d4b162bb80b321c54b0e0378111253e484a960c5770ab94a6e092929aa2db116c2bb8483090204fc8b652bf8a4a14a4571528ba516422a3f2c7e50f354af6347868d0b6d4aee2ec8420a57310cc28e52618206498295bc05b01a54ad68ec923aa5671c743a652b1a5320562957c51708a94ab6213849aa557156424352a980921774211526ba4d613823d0c4230bb2121a2ccc5990f414a9e15186c6a54b1b8c93352a38c3e16da950c5e122294a7e20184dea53b017c0fc529b876248e294cc04908414a5e3628802a52b1374949d23d0e4d4a468738200a51f024c05f528d81fe492e07a924b25094a2e3fe860d250b15a4942528982161bd41e28314a50f14bc36b841323b54a1607a86d309c14a0e37a83c50e994a06314861f084149860929260a4ff016c041408b80c6022a93ec0f5232149ee33b8736a32f1c4c3994ac5808600f42424ac3a31e044a560c53f0af92af604a80be95771df455cc0d7238a28a65148098956f16dc550c45f0d0a126a50fc62f0b76181c405c657101620420e9ca1f0eae074a547c3650ab9262606183b902c6426c2be488b826e05ba444c03f0105074e4c48abd1582074c444888b0992130c55b91971571262650f817313122b0456184c9098612dc55b8ab91576109c85680c10a6615a429280ff03a618a43a8844d158a100c38992591542444436484dd0fde035c5478162a4f302cc93c5275813a433250dc525143549661db927110f52afe31e849708c9287e55f8a1f09822ae28adc1010642046a50fd259157e2b0c2b2852903a6222444584c7096a2adc55d862722b6287c22c8427157a2b1424d87130ce648ec3fd87fd238a183439986e3154214dc93a9110a2b715dc313840d0a5e456c228527988ba120a8cbc5310aee10348cb915ba2ee01fc03e814722b51dae302876b1021496692c8abea4ef175c33552758d92113420184dca4e7116c2ae508f821a423a938c84524df46140b1526d81ae1fec91d51c7a38e48ea935c60d0ffa48ea934c1050049499e389857ca42714dc314921308a549962ee8420a4c7116424d52618e2e0ea484e525f8b82420a92ec63d0d29496e31792558ed22022925d18f022943f60d690fca49303fc92a463f809e18fa909c5170e1d47ce29e872ca3ab0134210519b8cee0ed439c5197881a462e3148450a2d71c4c8dc515b890603dc22e8024a2771bb438750fb884e1132873c03f008613c2863c10d212f018428e50918832476a847c107004920f620684ef090a120c2eb845b0cd520ce02690e6905b1b548c5482b8aca466a2bcc57923e51e1e2bc8786835705f40d541358b0e04d2414c187212d209e37192128fe315848cb457f8afe1fc2412c31f211d208e292909090430b5492441918b9a064240cc58723a920560c3916a8e77061c89d473582fa456a205c5c50815138e00e90fa853f072486341618afe05820d2c17d034906060c0829e834f05f40d3421182fe0842106c17f0419084e0bf8212841f05fc107440787f6101a204c3fb0811133e26784e289c3133c27044dd899e13722bec57d0e6905762bf815c82c715fc0b147378afa1cda399c57d0e6515ee2be873a892315ec2484761904e1d823b5c82d0ed51d7e416875e8fbf20b43ef4795905a1e52405c82d10311de641287788f7720a43dd47e790661f9a3dcc8330f711ebe41987ae8f8f20f43e347b1907a1ec23e6c7cd10451fe63e688148fcb1f343f247ed8ff21fb22ccc82b0b31201e41588208b33201c2cc4809901616623b5c8090b31001e3b580068ecb1d9400347618ec2001a906c717024a4832905c5e7035305f40d451eb8206057e2bf815ea3af0d6410e85ad043645e600d82aca2cb1afc07482f7055513be297857309dd1ce62be8738a2c706248eb515789a245e28a9c17f22c945460c39150a2230cc48ab50d9830a4442868c18722a542ae0c390aaa17b062486c50a38bf232e2842c187217920c60c490a28d33061c34c441d87fa1072211c3fd08451b1e26a86c681db135c076419b8306066a0dcc185037106ee0c281ba8437061c10d41b7830a06da0dac185036906ce0c281b289eb134427a44f189a213c2232c40108c9107e1fe841e88430ff4210449d8b061272219c3ff0865088e0c38222843b061c10e4221830e088210fc187043d127e2c1849e8937160c24d44a18b061282251c58309451d362c2874c855b062415642af8312) (q (ReplayFast.packedGroup 6 0x1484369933509c150ce2989370a86314b42b691daa85f1c8c2ae542da6fe3cd41598f04a8571a4c251542983ce066aa13c6790cea22f20e5c1cb1f0150960929423876250862be941f89fe057aa0ec18b1cae08d471c435f86be1572a0dc22b203536e66dc8dd91ed607047d6530587fa0ffc982541983d24feaa0bc531209715d427850438a6213c27c2c10b06313de67bc90431f0a0ae482d504385660ac47c74f799ef2410c162904a8e77025c39d52938ad24a4c27052a38ada13c21a1c4ed08450d061a1853f06811cbe30a92a28e531ca429c872ea82b12c456554138a7214fc51354118f22211c39b540f9a3e337c1138d029a57347c66f82351a55109602485d90849503625e8be6a817031459f53ff875a2662678c21b043a002c9ff4cc3818e280a652ccf1196a329411a8cc2a81306240c3836e849b025c12654078b0616142c08c69098e30aa14fc17d053d501602f8080a7ef153c2a685850b0e4fdc1b55403a6a21812a00c3df22fe1ce29c6c04727194ffe2ce819aa7fb025c10d53fb8baa011c0cd53f9a436422a9fbc2fb079d4fd62f981b4a7e732b466f82331a3d4fc62c38176a7df049491c53ed8c4a1d729f5c5d503de01040cd4cf199e208dc1198d5699e333ac11c8cf0a7d31d7435c870ea7cf16142c086b70eb933e667c89e0a7cb0ec45ad53e396464f8660b867d18014f7e03281b2a7bb0ee45d553db8c5e195a84ac48f21294f6602f8a498be606da4bac97513020ecc524497587720ed44ba52618dc64982140cd2f050234829ebc3a707420e6c4d753d58b0a16043ae53d3876e0eac4e053d1879a0c529d6c057278133e61d48baa85030a0413e8ccb275a33e29e7c1df00be4f362fc81b6a797015c0d453c9887a181a9e3c5e50c0d4f1602c827f27814f0e13993c18bd6069a9dfc5830b0a161c4d680c516894ef686490f922a54ee632093b8a777027434c53b98bf21a6a9dbca5d14b2129c52b53b58c0e1fe43d153b38b0616149d8c69d0d2d4ebe2fc90d8a75b160c2c3809d00ca03629d5c2c705963e42176c3af0772261a175c2ed09fe0baa043c537010d4ea60169082a74f176c124866ea74b18ec1219150a1a7171c9d190d30cad4e8e01990829e4b4e8c79282d11ee54e8e15d82b91df14e8633e8736a73f0b2c15a8f62a73b18d433446898d1210b424d539b8ae61164330841909014e6606590b2a72f11242e9804308454b6638b92d8a72b15dc05e81589e9f39847b38237204d370610e8223012e09b26d7c22304c507160e58f811e9e07146d741cba72a06fc0e58dc0a72b37ac0e08fb69ceb09bc44f4db99cea073c0e18db89ceb39d46d25393a04a3dac1138fd2a723409473382331ed54e2e73988031c4d395e72b938b1c9e08ac719538b84624e2a72bce891f1a08a47f94e399c7208b41198f5c9c73395c1138e3882cb059404d80cea71f005c00c8a2ea71b176c0cd538b846e3d5a9c4c047032d4e1e26d8fe49ea7401480a833f1f9539d60e48f469c97079c0cb4e2f9c9638bc11582291ce938be7bb82311c5d392e7f08f53046e392a9c2cfc9201e08ac7b153838bb642229bfd37f27023dec1678ef6a7030b341658f2aa6ff411479282d71ee54df62ed8198a6f7189c8d45379819a032c01253778096013c27853758b5216bc34a53738b3a1a529b8c57523b54c4698892e9a5d248ea9b7c52f23514db63138454a6d744ac0dd536982664d9c0b781350ab210bc24e53678a32042424e846100494d96250849f0a3215640b751778a5e45da9b1c63908c94d862978454a6bf03b4012535d808a0124278529786da4a5c1b3535b8b9e07ea98cc04726314d6638a872aa6af024c06953558b3e0aa29a9c60726a31fe43cd534f8aae12029a6c6e3062546b61be91aca6971b4c3f8526b8ac249aa9a4c6e305dd4d1e15e82eea68b1f94203519181ea4642934c10924d14d0e03b8112a683192c38a872ca67f01bc2274d5d81ea35728f5c12d08ca15723e1d1850f8546462b49190a143040c85091eaa33b467427047db8e361d3216ec4e10fb60b7299ece6d04523f6299dc21b265d4ce63cb8772a66f14942b486d3250a4cd63f9883523254cce329872ca663098c855826ca65f4cbc9988fcd04663922998c22704523982997cf671c5a08b47a8532d844e08ac813532b81ca043a994d02b1cda08b47ec50e580124392993c04b264b177c87853238016006c07d5307a60e045a990c0ff214248e298fc04d22294c7629c923a8be3159c27045ef8be217bc28e531b8ac2138298cc5db04be43c21e8c5870b0a0f4298bc101022d48f691e917ca62b1b0c40153138d7e200a97bc36b210a0d9a6aec56925ed34e69898d5d19d60b0469c5313a626350c1698ce2a6270af415c8cf4849b093408e53118a7614e484e530f850e09b2986c2170b6d1f163e288468fb71f6c3de519f86fa467a3c1c783022d480e371920310814c2e09892c8a2af105407c9156a61301d443c5307a3fa1ffc84553058a6e188c22652f782021b4c97b53038be606ea980c2a30db14bfe0058082a5fb469439552fb8cee1ce297cc09d004901c64068071000d448631d9120a517074c0ba928aa5ef0c848c852f58e2e0ebc2be52f3a53604941d887170f121e2c3e491fd25e30454512811b056a0d12977c0f525db0c8408b52eb812e) (ReplayFast.packedGroup 6 0x51ce2ad855728e605629cdd39b2a612a8622c86890b06109c55091f70cc2103c85251f78b6e115c8fb559b8aee10348bb81470905550e0929542a57f116495f47f588b21fd2a89d513090503b615080ec895b1314256559989662f8aacbc67d16415656216851cab27085488c8262ab2347f48f744ad895a2ffaac7c5d9222950260989408ab1b0e9c1d18b56ab1701bc0ff547389120d0e0268342a6434c848f7853b28e556263e687a2ab0f13c493291e2ab0b4ad43eb55838096065aac0c189030a0c6a9ebc3a727ad55fe36491faaafb06240c38366aaf7012ca4c557987460f7aabbc5d90bae476aabac5d90cd555ce5f683b9162d0ea61d48a26aae31694335556faade13142568bc6aadf2ebc2598bb49847308c26284ad18bd308e61784b3184518062bb85590c0242daab6c5b10cd501ee03d8acaaad7397c1188fcaaaaf0e1caab556986fe1cb28cec5692339457e033915e944f159451354758aca51d2ab3c05b0049548e5db952317811e863d08482aacb0e7c08190deaac703145a15561883213d2a97d52f0ff9557e3ec83dcaabb0e141ee555ba43e0f82aacc09508c9555e32687288f1f0194067415f8f1e057aaaac37517ad554e285855ca7831d8c9e05551881a45dc93c94e2aa9f1e1c1ee554d86f21c54a35872aa39b4734aa454e3a2ae538ca2f554b8cca02f424355498aca48eaaa3c3e10fb21fdaaa2c0ff2321550e07f815caa83442428e53e5876e4f92a9fc6f724a554f612394a2aa770e340ac55398dea0f04959441d8bb21072999c56b070a4ccaa9bc56b237d54d627f8162aa671914232553188ae157289cc3ff227154be8d28728aa4303fca90552d8fde17c2a95c52d2a53052451555278bb2173c22655258ce6126aa91c40517a1548686e8b58aa3f1f4c1ef551d8162423aa8dc64b0e4d54661d68b24a33b03d48ce55178e261c545d550c3a18620a2a85c5472a1554561ed918323eb1f4429f91f4aa2715640ac5511886217f2a87c7e90921543634c94e50f7b04bc2ae47838f061ef2a85c55b02b154260239498a9c7423ca7155079e4a3df481f82bf1e5953262cd94c8a85f16cc2d78401285d50ae2d483ff0b5e1004a155505812654021d9c3b31729540e1288e4aaa03016c06754ff86320c4437882aca543013c95054fd80964462a7dd2cd076e0bbaa7cc3e7202953de061815ca9eb16742cf8722a957039c15652b18aea13d451894ab256153ce94e807d040153c607f8988a9df06cc0da94ed80d244aa8fcc52d23f2499495154eb836e01a418a54e982861572a73c0ad1cd153960518222a9c710ac89754e18c760882a6fc183030e098aa6ec2b91f0d536e0c482a10361536680982bb2009535e0618ed0a9ab53342ec855d0e4219a2a69c5e1211153460738314a99f04c438e836ca99b176431c8668a99718ec33454c98b4a19a2a63c63b0445531602580faa987142418a54c18d7a1c8aa5fc42b00fa114aa5ec05b010152ee129866ca97341741688f86a96f0c4418c8107055952d612094a2a96717740249114a9630c24183851ca95f1c543898bd8a95b140c2ae54ab8bae176427a54a98b3e16b433454a7885611529bdc52f26f552962ed90f0a1430edc85054a3812e02faa4fc0f701f209b41348195042e0854a4f945ea94308541b6549f83621bc487e549d8ca60e1c394549b835e07faa4cc5df2231523ea4783b107722c3aa47d48f17b1525e2ba9479946251e21d9c3b316a528a63c58a28a92b10bc25154938aea1572a48c583084e44baa47c3ad16a54a7694e8200a91b0eb45ac548b987e4a6c5db5489875a4fbaa43c07716ed2de603b8b78a90b42c48c954838cba16da94ed29d0105234607f92d2919f233c4688024a903176498f547fa73a1f6c334547d8b0a1c74861836c96930ee45a4547b81de47baa3cd0ed09e951de1028346a8eb47bca39d1ff23c151c629f8160a41b03fc90653d7873e0e645b049bfa7ae26fc4e8546f824a0de48ef546d87b2483c394546ba41e0f72a34c0090016033aa33c5332351437606183a321ba058aa32c3752421518e1c083e0a8c30e9c8c1853f23654286080811721421df429f91c510f5517e07b80f9004951763258728a8b73db49968fd4a8b33b9c75782271d8d413ea2c8ff9209e0cf48375459a8b23fcc19c8fe0a8b30cfc19d9048a8af0ffc269851ca3d7006c26b91eaa8ab3dc481e822b1fb1514e73684db1c41514681982311fa1513e0978461014951360c48185062d512e28684d528930ab418b5447a04640ac26d8f18937f0e644df54458ba64452a21c83f0f920d12a20c6f50dde0aaaa1fc64b0ca626524dfc395073626fa869c23721a546463699190a68315ac9a0524b8a4a492a92cc10324b120ae369882aa3bf0e8c8ef53d387424f4a8cdc6e323354e9e31d93a6a7570b3c9d5538185664e0296ac10325a9208e1908822868717741a1543d8e2646aa9ccc4612731392e0208e4aa877027410d52798aee49e2942c52525091fd62c287f4832305ec0c8440b806a102aa12c6c30b5a169c34a86c50e994a8e29692a28f970d143e587c9230a20fca12512f89a244baa1cc4d10aea2afe2ae809f157d50de374851ca86b14a42928946a66b4cd4a1a82c905a63e0aa1ad05920fa0b347c65335a0d63e7c162907ca33b1b4c8ce44e18ac2)))) (q (q (ReplayFast.packedGroup 6 0x4c42bb83e707f255f498484ef28660ff420c91ff0dda0a04390871f15ba564c0d84281a54e0a02984c4d109da1b5c36a82811713155c2414281aafa0dac1b68803042a085c5c494db0b0622e49ba8280907b051c2bb883d169147fe5cb8529290e57045ccd1ff02292e2696b855d08ba116c0d84809901229dc5bcd60316792d2e07a8c78967b132c640480994ee580c07f858902b605dc5bc8b3d101203d4aeb87fb01ae4b845a548098a5247bc8fe87ff10112cf62bb81310716056405c9395167a0b1c08882cf05962e241fc8f6697134c946fe8e4b20552cf61c58b8916792e362eb86d8971315dc098838b02b202e49ca9325280e0b241fc8f2296f345dc5a4c4c72ba92cf6a0382c507f23bd257cd3252ac243c253bc5292a921ff43069285234a1fec8e280d72c0603fc2bb858902b605dc1c58b4901de051ca3a832114ee584c18e85650e262e341dd86ed2afa12d459e84592c1a2a4e991960f0912013407d908f05420c5253bc52901de51d4195832102b616240bb8a9316f21b2416482cd28662be41f384d10a5203bca3a831d01fe55243ff91fd022a0e2c3fe91a50aca04c453b86470e5a1c441b68785049233aa57cc5292a921ff48d285650e262be43964b7981fe14a4aa487ff23fa03bc08a87fb01ae4c245c483930776058c58180c916f12e2607b80f90a5203bca3a831d01fe55243ff91fd022a0e2c3fe91a50ff6035c2b281312afa29dc32386670cbe1c9c29f871102ba0db41b580c1042a12d45bc82a32bde06c253bc1470aee2e642598b792c1e2e2453b95b325a301dc5354b89871655f49684b79971256cc5bc4b99871655f45438b9912da4b42984c5292a921ff48d285650e261c9c57cc64707ce14a40779475063a03fcaa487ff23fa04543fd80d7096a4b8457c52d1850e527a57cc0ff15f228f403b95b314712be61c5957d0a6213440a381310aee0a1c987819515f2160c22c95b30aba1224a3983fd15b92be6abe88ad293e2be2549c0f90a5203bca3a832b01fe55240a3815b0b1205dc1c587fd234a1fec06b856515264c2443c92d122fa1cac54e853f29ed4b4629884d1063a0e2c09885770d920adc166943307fa10648788f7519d60f9c0c48add25a14c260ad858902ee0e2c0a3852901de51d407f95490ffe47f408a80f915261ff48d287fb01ae159409893092b3a14fc388941302ba0e4c1b684c50b064efc34b83f905014c2607c81310e2645f439686c9056e0b343239433083243c46528e571eea0d942624a9386560c7429495490ffa46943fd91c5070e0b2415882c510f22a4c2658af2952714c42688565026215dc38995fd0e4e191c549858308b256cc2ae848928e60ff420c90f115ba06247bd4add8e3e1c8439784570dd61c3a549ca9322d62b725a4c15b0b1205dc1c585292a921ff43069285234a1594b018131272a4c2494583872bda58445a49613899631da5a4c5292a921ff48d287fb238a15949888713171a1cb41dd832f0c9a2d248295611870e0b3ca0355ed870e555c8be8c76a80f0fe478c53098aee04c40ad858902ee0e2c0ac80b9272a14a4aa487fd234a15942689177096a410c8f384750d924c248be872b0e22501c2ae5309a64a056c2c481770a5255243ff91fd01fe0e1c512806f26120ccc1fc95ecabfb15948be95fd070e12cc54c559d8e561cb4364864d09de5672b07c40107fa1222b06c6472c171c9c164872cac130a8ca6d56078e261cb2b02c42d24c54826904811a967b2cf49708c62abfb0ee4afe560382b616243ac817695f32be49708b88ac03135c26a82aaabff161438e92d7090e120c2ec91f6971b2bec8b58b8cabc30324af055fd8e264e84937884509f257ee8ec9548a4df4e8442280c924dd57d6386851cab471df48fe80d70ffe57d2accc42d0939209e3be811a864b0c94413549588b25252262c5772186135c2688551264603ec10f804d2b4512b626284ad17d1131626295988d9f01d436755f9877219dca098737108a57de8ec91852beb478429d9238a62314a407f83b70dc64c42af9c64d0e59479e29891e6abe314a4a3a55efa856250aaf6c70104012026aa495d68d9f0c9408d46cb8d961b3c40455eb8e421a14aa955e98032007c1ff80cf0939579e07f8162abcb14a4aa455538b061164aa99262abc7131c5f0461ba1ba2cea281c5010a06430a308c61b0c2154f6023953cabc30e8c0b155df8e3a04c42c2836d2186434428692b2a4db158c93694888c2318442db55dd88ba0292aedc665090e121422d94e504d609a4144910cabb30ddc1ee52d789a64b5aaebd08b099631d2aeac4cb1875574e86e8b2eaba312d45f155cf898e132c5f455cd8bee1a52ae5c37b175157262b2917cab8f177424455c582620562ae1c58902ed54ee098953aab8355242628b76a1631c542b2954921621cb2adfc56109b9128e22c9553094555a638a864d2ad156f61c283e0ab77116424f539b89a2160c22c8689273547462c191d0ab73106c27855b7a5aa2d82adac58308b21a2485286610cb647daad9c4592b3556c606183b90cee0a0aad7d2d516b156b659d9489178556ae2bb8559027e1222ad4c51700d9569e30384072b4b1f7c40855a38c761222ad0c577017a199c13685e1091118063008158958b2b14041559f88b24ab2acec077187954c62c1868923ed) (ReplayFast.packedGroup 6 0x40fab30c1e921d1597e012912729411a1634292acacbb05ac06a565b805616f421d84db08125966ad28608a28f00b49e591472105595e0988357218541360f2904cacab093c72554ef807e07c4a5e4301860253bab29c34f055959462e382372745593e19786ed06295936329864b15c90c4e2948312ac97166c2f995fb8db21c3a41bd5fb106d1f2e38b812507621f2aa21c299288648a2b24c71506fe51da93dc71324f54ad627b92b4ac8f1594b22c52929b7536c91d564389fa1242b20d2130f9d58fe93985b6ac7b01ac0db562b873a0f5c8c0962aa37b15942949585237958ee1cb83dcac73135495e51a386ea468a3c3c383231115e63e785790f0e4714560c4f7158158de07280faa5b74b6c3a65635874e484c91840bb8cc216da05ac0b501760092b19c7450d2d2b7603a8adcac63174c211430388d210e4203430186020c0ab17c5a50c55413612781989f23023c7bdc63104253cae5f384b117f9395e7bd8e57209a0b4c15c8f2a9ef758bc7bd8f9105863dd27bdc2bb05aa3deab17cef71df60af4782504d9cae3c9c1608f3e9caf0b5c16882bf209938e6009800b010138ae72b8e39047208bc71553db8d424f6a002c1a7000a0842b16c10b2802156c0b751bd864646f298bc323262d58ae064810302c528862958a20ac53016c9ab5627825605ba561c0f515864a1297ec53b25f953ee37194faac4b007c00880beac47007400780beac43177494c561f802a006c0695187a30e47eab0ec6bf0551552e2bb84592a95586e2dd85e7087a1a9430356198b7e0a7c20387df0f3d585e0f88080abe702741114f4f9e9e57caa6ec1370e3a47a493a836ca0bb190c1105045a0ba3dec82682c520894176a6e8f9105664172a6ec2b129b958562c3812b25ad584e27f883aac230ca48c8560d8936127c21780ceac07410c36c55fd8082067277ccef905863e1a7a7d5fd1cd208cc7a755fd846a08dc73055f39eda38b411c8f4ea57344ac95c42f18dc60bc2af7c643043957b626884d50db14bee1d292faabaf0e741ef54018dea1d323afc67d074a50020dcc00d00120aac2d381b881530fec3cf87df0ebe02a420355c1801a002c1a78245044216b415655bf8876101aad0c3590d3153ae12494a4a9cb0a9c15480150b4e06ea92dd5cf17ce13246064f2d9e5a3cd41698ef8a37b0e548de488787060e9c19483da910b1c4c442888702ea074c1c183a7065203fc1ed91b323061f3c3e887d309ee1b74370853b0242048c06b9213234a47f408d816322fa1cb48f7802b00aa1b4492d54658622169c37894eaa6134c24ab050918dae14c484853d7865251924dfd3d7137d533629095bea54f1bc495352e588e65332322c64529c9432e86592e4a6cf04149b340998a4a0262abad5750905564e03b92f0a67f10348ab91770a5e49e407780f722724cfc08a5561ac065584ac995a1024a03fcae084cb18ee422c3fd80d702ba030406290ad18d9570629484ef0d92132c64094858aca5214aa455a1a31a1c5c1d88565096a57dc26588450e6e19ccacf8c6aab27580cab095930996131c61e5593898e46342b295d4aac3580c14095612b26132c5ee559d8c52114aacdc6bf0db1564eac9828109962f3c84587fb107a2c42ac9c2812b66132c25a8bc6aac3580c1409560907b0ee441e4a4d80ea2932ab0c4cb098e2ed2aa1c5650a521ffc8fe87fd234a1c9c396960b05aa47ba87bc32b21ed508e09291c501ae1c5ca1154f7818a550aa38c10329ed20f606b94711079557e04e878ea8e3030ca3854f7863e4372935c521058e0b2493554dbaabe2012a61caad25aa2a72a4fc6190e1d521e9cb8043084617743875473864e0f82a03c6b309094efe098838d27294c76214844ca6370ca41908b6ea5fb14fc97e87d0a61f45dc219428185024c262c4815b0ea605da140c58902b60a0494fc3d302ed20ee41d87cea427035c8e287370e7214fca0f51ff8bbe1b622bcc3a70f9e1f5c2bc91c523b24c7427d511b8e260e0c5a4c31f23e12a4e198870e94ef09a488d826294830e1caf9483da38a035c1dc84fb25c120263699556898b008c00880fa8833039ca62428194ee580c59e880914ee580c140841901fe14a407795d70ffe47f408a806f23de0cac18e87fd0c1a1fec06b93232622056c2c481770292051c098857707ce0fe4abe84c5107a1bb452085570e421c7cad08a931692098c1b28311062a1424083870f01f617cc00885b69693012c12480fb05420d9a520c6ed2afa0dac1b692a701ce085c07d801100962d249708a4096931cbc10044c581de1b2437c84c52636012ca4c819512a22e3c84793010629106620c928a95bb01dc5324419a622056c2c4817701de14a407f95d70ffe47f420c91ee948f175484444198a5203bcaeb87ff23fa0454037832b063a1ff43068149028e15dc1f383f92afa10642ab8721148e20f43768a93270619ac99785cf06ca530c387483d8a52575c3ff91fd022a01bc3fe860d171e20f42b0929e948f03bc99384c4883304c41b5836d01ce03ec0258418907b291c90991fe898b1b24380931b040229ea20cd3f309890a060ad858902ee052407785290aee03e407b883d0a620a0499083932afa2d24acd9287081a13bc200845d08b61b542db91390c261132140c31d0a6203dc07c84d1262205240a380ef01fe)) (q (ReplayFast.packedGroup 6 0xff41e9840109a605cc09594330aea157436487110f6e4c6c4ae88d5104a14a43c147b78f6e233429483290f774804aa447b786f20c8c1ca919f05321edc3dd87c7106a46ec1a248e387fa412a262c4c512861d4447149078e3a20e62c0857102624b5a262c4c512811d6e376875a898b20e449c8713098a241c464c52510bf0e0c8ce48398e26238c262890707fa10042b694310d920e0c41c872b0e5215ac3238481124d20e6471852d098a241c4178839238a1f64a1e88c90dda5bac443885e927714c4376945691c7238c4a18941098a241c49d85292a921fec8e2943d119220143ec87fd0c1a4a14443893910be14c4b7648e3927646844a0885f01fe3cd4471871d0b0a1314483813125ae15d4b088938a34324ec79a88e31f0f1ba48f4874f26e93cd62628907003e006479a885f128246f4464810b078a3d0606996269e6b13149eb890692371c4c41548ada6fe50b415a82bf1f0d1d6e2c0853528ad131645684c50eb521fe0f795fc8eb75ba446485a10b6622b436c875b127624e44a086d3065e0ff400880f51e6a3d04195887f2222246c202892727023c148788171071e4e5442f811f23414e06b7488c9065e22b449c89410da616842d986d901ea3cd401182c527023cfc1c582acadd322b449c8d5d128151d6290930781ea04041909306a69b0ed49a648ad915a23240ba893b07fa250419085290aea410c07794752dd122b629886ed2dd6217c0ba893b12821d4c4a1856501fe47843fd80d725c222b2b76c6ed2dd7161c0859456add305c442f56e78aa6153428e56e59c6239341158e7eadc72d4c1cb8bd8adc30e2c1b34b25980619e459256df87322f72b6ec24f221d520e3319482adb71f343d656d9a206477201cc5bd087600e2b6bc5df2b35426635f961d217a52dc0119098adab05aca8056d381de4bb608092ecabaf0df49a04a3980ea01dc51c55a3aa9213dc933551fa2c658745155355a6aa446297bd2f7043e16b41555303a84a0aaa0fbc1f726060802990c3232bad487e91488410f820eac37191ae95e3040457850c787be2bd690f8a2095e301dc295832315db547c08d4ae781fe437256ac0ff2da12b3e22a8451082244e254dd0c721ce02024cbc1bf2031225644a96d315d9225644a8a9b03a522560b889970ea62bd4ad18171132e03fc29488950efa1fec260908b098e2b54573933f159d2a6e54d84cb15e146be0808299235d4b3637882a306292b7e0ba81d29557040c96682f095371d3c54d8af506524c8455583a10dc65b4c5768529098e1d7c1ef8acf15be1f4c29b8623235247f4037915aa6432a6c57a96d315da0e94b6a9321132d5b5657a83a50dda5b4c576810b07be1f5c8ec84b5098e422c56f8acf29222b9ab69c173132e03fc0ba81d315365b4619490dca42b0e8455c83232429568e41e8a9aa463508c91853218a524c8407a8ae701fe568c0778a21159e45dc2608ad4ad9f14c451556cd8a325a1ab65c71306f20e6cb64d0cf0e6d49261949248a36b14ac8da56c7a6ee4c92b15c31f2c554b8e2ee92e2ad8b145c3738ab6a573444c95c436986d20dc2b61c0932c195b06956809f2a010c960808324ad7f169c37b82ad06291bbe37782a8ab7f00bcadf410f8032008c0879456ad7b0ca456156bb807e03eab5cc10114415ade29486cf82021b3a9cdc57327351f0e08083250f864b82ad2c0d51d9d434e23690d28c0705cc4cc416d8b7e10dc35184072b4a180a04dc16d01365ad6b0680d4ad671794303880f0f3a09cc14f56ad844a5ab29dac1c90bce10ec01785c52c320a7c32793b4a26b011c0cbc225032d00e601c9134ad63089431f56af80ae179c0e481a8ad5b175496556ab844a01040cb56a9844a392ab53c05d01015a96024842114624452a14c04128515a8e02192baad4316b42eb83910db215d40989102ad3f16b436c569d8bbe089429890f10aea4ddab4dd5a50c1542262d6866e89cb422499286d92c0613949bb5699886a020ab4bc3532d2b1b14156569383e20222b48c525233951de1bb9476ad1f0e9c9094b6d96da426c8dc47e58b9a10243f2819080e713dc08d407180e601c2b46d2690a395a2e1d3942306f248c2b21c53d2c8547361bc91cd07b9493e02d924e951f0d8c5475689a43e044ab43c6292cf92e5e3749154972319cc39b4b7f89fe499a5b6c0c302c30ee40b04aff8a8614724ddcb9716fe2db41949687172205cc4dd80ff21ba2bfab43cb7f16da5a16194838324365792a8fd1fd2a3d5a0e27c9548a48b4914b245681824a289a5bfc171137605d45c8930909822dfab3fc537249959f629b8454862306240c28310ab7f16fcadf567b826e1c741e1836c800b17ac3198273000943263ce87a72192165c39a567983e618aab20c6772c8255e2b3bc5cf0cd159d62b9840d090159ce9f6870eace3580440186c50ab957661cb95d8a45f48bc91d566f871a0a42b36c3750706273ab35c0af21de0842b34c4d50559599e04f80d2a9730b948a350dba1b602ba783cf0b1e363c54a5c8f06ab9b08c47a855718b3655c2a5cc33f04de0ba457b4a978a3a18f4ae64885952e1d4454e8a9b02e622144c1532d8a564c5a8b7c62b0dda45ba846d08d20f21a9483d4f2d9ece4cb47e648219e5a2084a5c4f7385a63dcab32c2bd2089598eb3182b7059a3dd2b31cf7d0582) (q (ReplayFast.packedGroup 6 0x3f046fc907b1ce318cc139820f21f24eb2727c2251ce23fbc7278dbd2786371a727c0e11c8a393c13993ac8f531e543d493a90b2a084a738c79f1ce23fbe6fd80e11d1539c63d48e711b7a371c319820e9ce31e540c887a9275216542e58e710426083c0478e449ce33fdc7f790b91fc60b2c787420f84e6083a2c6d27107c60a4c0f481f303ea06f414882250f0259740b582430482163484f8645092e0d64738905920930acc8244e718b8e39c423692a29ce339146ba8e8b1cee39c42f594b8a547171cb28879b0eda4f6c7bc509f813a5834ad092a71a6e0acc6a2474ba13e0f1a2c6c16b013a59742a2960d0a8605ac04e80cf00c6019c1f1965d0b0617b42fd874b0a3a16340bb527187c60a4c0f481f51b564a8c93852a78b06125c1af93baa5470f8c14981e903ea36ac0f98f7d028e044477d527b82d60f8c0bb51258b0658342f6855d0c7a4492938c0e11c6549163198273248949be37686e9079d49169d690f904210d7e1b0835ea27b1bc489e5201a8a639928ddce5f1eca08a47e551a186620aa28cfc137259146760619562a2430e9cb2048b3916603fc89096d116b1448607f83a7116f0ca486348b39356285450c83a506520f7c86387cf09fe471497d48aba24222cc45b9305098e22aa890c757116f44843a888b6a24322dc889c019003e3cd40b980cea1ff14fc3259542a12305c44934fad804610041ff849c916f22cc26588b69f5310ec2044579874e15e27c3c3c329b93dce017961890bf00ec42f4cf1848a33c27b5c09d2da91f9601d87e486071714181495189ae254249dc01f12753d1e12491208d0b117c34249278802249a79ad42b00453bae12894189da3097c9c64ec3814654ca75bc57321212be686c85a522a106c618881b0944f1904a864997801253ca4b6c57315f1128e2c184a292d3040ca7d495d827651f24a8c50f289524ee00e92c4924f57a401149138ad24b72483c3a727c923be1e881bb00d2444a467c12529120eb492248bd8e3e4a9a45ccf0b04523882451c5770aea4452441c08f21b5217e2e69345032120e6024842508fa4d8495d43518b8e420a075c35101d642f2412cf8103923d223c1c5732b711d7e3c1875f1eca071c7b547839e8e3ea40e68fac8ebf070c4cb475b8b3a5a7a2d9c5c7275116a67208e6b04fe38422bdcfaf207609fc76b44c5874a49ea087c3b924dd036633e83a50e71008e011875f0af613143ab84b710dd008e01188250af5008e011857b098a12dc3c140238af60364011875712d1008e38983a70af6008c3ad80fd098a03140b18791108e1cdc3ab8f3481b312dc26240238af613140088023003e006406c8757096e233a06cc39f0206131406c810f117a22e4a1e8845230a03140b1410f8b66228c483857a81b300642d481bb003e1d7c06c839f07a615ec29a8581098a16bc0648839078e088c75b8ec304e63bac34d86e9021d20e626280c9073e0f4c2bd8907003216a40dd801f0ebe03642bd84c50b5e1a6c1e789511dd63adca138273034620e44b68ed11d86220c14490848af7244c2d984c511de15ec4b08a27125612a43a789588af724ec489885f121e16cc47789270e261d7c43384c512ba0e4c1dd88b3119a032408186e324e215ea4aec91312761cc43af8867098a16bc00f85a90032034406288b30d360ee4775493b9226131433e88b290bf244c3af8867098a25741d383fd0706217c4a38575208603bc07f8329110e51843e984f72b21217e38985690da6472441791c5274222ca3afcf73122605cc262895d1f0e1d3c4b0871310be233437183230ebd217e2c396ed021624ec28f885f128d3e1e0b98f7307a61d7448981730b663e1c4774f7382e6244c0b8890e9e6b19f433a88b69df319d4371873282c303240b04e2b8ae6410a513c71d0b0a100426981312581254633e83b51dd51d7e3af88b292871c5c1cd86752d9125060859626926f0e5ca3b48d9a5464c9ca184853878a58b22d9c4c5096a236442985b30ea6243a46cc4c510a6236425a8936927314acac9493790a616cc487817110a61c5c2628867076203fc93788b2924f2574489c4b50989236625a8960915b22b49bf82b705823be246ad41d1c5522be82288771ee6598a43bd0450592598a0a2c40109a6051487f48638d92464a429c5b3104b13143ab8175096e244a3c1c7510eae25b22d9c783098a22bc2d9887707361c54412885301fe04949378a271165214e38a839b10ce14a44299548904b134c45783370f0616042b8942f0a6a16cc1fe882527ae218c09e84f090ef4f5c43b45b38b661e0c19b85af115e1c8cb0a85710aee23544b08937237a2364b7685370972248246ac7830b660cdc2d788af0e4658542b888d51166131433e96ca91ab0e6c2d983370b5e1c8cb0a85750ae250d48e648af898a1e0c19b85af0b664f5c43987232c2a15c42bb895d094e24d2429c7fb238a4e8442947b78e2e19d439b4783a7ae1e0c3db88af0ea2219a457c71507fa159429495490ffa46948df86c92866232443147b78f064f5c43947838f6e1e0c45788d48f0720943c148e387fa10042bb8480915f0f1400f801902163d023dbc7830f6e209638a88c88f6f0e5419181730f0625741ba91ce8f071e0c3a88951128e50d41bc9549100a1f64b1d88ae8f071614374853128ae03f4b7588e301de) (ReplayFast.packedGroup 6 0x1344882420f841e597422c8d5900a60f8c0b5926f24f616443a88757079a0f3c1488293277e02f4198848306861c3a1a6c5d72bd9083e6ac83e302d60d341e783c7026205dcb2e8741092a1d140b5849b0aa2083a1a6c58d24f605aca34927f0b2204c41e08f6b00a60f8cb2e839301821d5c937829105260e3419890af0e1e1b241a680fd0a320c1c847809d013e0dbc24d87110ce61d2c3aa88b30e6e305425d8bf8916721148c281630f1f275426189dc8eab2f842618be88e971d543a58c3f065221da3aac8b30e970e0c1ee96c90f9e1f4406b91a502c61ca450b864b13f50d361f18293052204c41e08d592cba160c1a684950e961474af6859b0b3a1a4a1a6c38d1ab205ac7b5965d06c20d74b73834d062e10b40a381d5124e115a3a5d65d02d612543c788af062d1d262368d628b1b05ac1f183cd0b1a1d040b594692cba160c1f184d102ee47e409e820f1fdd16360bb816b07c60f343a087450e963564029874928d259743aa85910b1a0a44149878f24fe41140fe825101f6026c0ac85592c1941163a494690b060bf407d809b019e583403392248b1b05ac1f183cd0e821d146ac965d02821634822478f80ca1e3c0b2809f208b125424d4d5982d60f8c6ac4ff7898e132c60f4fef89a2524a7bcc16b02ed3dae00c801f019d3cfe2c9834911593c161f1829102d609acaaf8f049e7b03fc0b1878b23fa03d48da4f09a55a46a423095009e0b0f8c149829100a609ac7b581fc8f4315dc3d04e718986132c60e4e4f82a215724a8c5e72cb5249e2eb826a869b51a41ae834d062e026c3c744958b06142c24a855c915f160c45794b090ef0f7c8bf8736904315dc24340538d72014a3a1c1470b2720842c993ab1df60b3479f45978e86598c822405387c60a44029838d0b2d1ea625e8be88e93005400d80ce841f083c23080ce8b2f0f8c0b5965d079a16342cb850b1c9d165e0b5965d07c6014c2c683cd0b0605040a888768b1b05ac1f183cd2cba154423087a9019d014e1f1829303d207cc14887812cba160c0b5858d028e052c09e859700a60f1c3a4826b0b9e249c2a884592209249e1e6813d0296249c285849a924f160c43bc7410ab91d2609e814b0b06027411186450c8625442ae40538b1a04f40a5805307c60a4c0f982910f0205acb2e858310ee0f3c4938187013a0d841ac8217019e4b5c03183170e9244f2493c16b07c621dc2cb858d028e0a4c0f4829128d2597413585cf1ce204f40a58147240a0f8c14981e9052209ac2e785830aba126c493960d085a007422b4e7182d60f8c1e7813d28d25974200855708c2117c24a940906de423c89e80e702ee367c07d48778b1a04f40a383e3052607a4148965d07821c7443b826b06de39c422c845f2ced39c609e814b0b0659c2457c551093521de0b5809d019e019c1f1965d0b2e126c2a887a9841e05da3a4c1e903e617443a1d665115d083e03180670b22083a2cbc58d027a052c0a3805307c60a4c0f481f3052259742c1816b092e17b449385970bf61d24346855d281247dc2e785d104d60274ad08877115e0ae467245fb8d2617ec8b3459782d6249cb2e84970b1a04f40a5814707c60a4c0f481f30522160c1e383cd0e964eec738874904d651342ae85cf2c7116361f1965d02d6163428585510b2e393c1e6459782d60f8c2c685510a1659742cb8e4f079d165e2c685530aaa0f8c148854302b209041b7829303e6134402981e90c3e4c042c9458d87c605ac0bb85910b19164e41093ab058a0b24782458d82d651a42b8809b019e018c0338019002e0f8c14981e9052259742c1851d0bde1d2c098953b0482083c1e794b12176174472b420f8b061d0c28e409b8026007400f809321c5014e2c980532cba05ac04d96c30b2d026e2c6859302d60f8c1078337079a014cb2e85830e92026c2ae458d8f52164c2c683e3052607a4148814f0aee09ac9ce859681370f8c0b5820f066e0f340298745013539c628c8e4f8e8a126a3d4c59307c605ac029858d052607a4148965d0b9e09ac049813f029e44922c9c3e302d6083c19b83c7052607cc3c08950841f16341f1829303ea06f414882250f02083c2c98cfb1a1239c464b4593841e19cc2c985978b1a0f8c14981e9052209ac2e7965d02d6165c3d48583220a35662b881768f53014c2c683e3052607a4148826b0b2e173cb2e858302d615dc32f91d109360ffc2168067019e00748fb91ed0799165e1f1965d0b0605ac0b2813100ce018c7f74593841e19cc029965d02d65b0a107c20f1ab20f8c0b583c705c20f342c69271052607d40de8291044a1e043a28ff51bf63f0c745808f0f521e7c9e585930b2e4ea48a682129ab30f8c148858d041e0a4c0f4826b02d659742c181f300a605dc09885711c9e35642ae835d1ef1393e31a9106841f051c93883e3052605ac049814f00a607ccb2e813f224a35141658cd280a7163493883e3052607a40f981f5037a0a4411287812cba160c0b5855108b2118424a8497019e014c0318e4f0c8e09ac0a38ff7066e083c82d82cb1e79083e3178f091b7a371c107827327821eaa784c5c727521e4c3ce87a71e1200147f181111e1d3c267da82cb1e113fde1f18fef878e0f3437a87090a39393e1f1829303e607d40de82911c9e0cdc1e383cd0dea14742c881769c9f089472782591fe6))))) (q (q (q (ReplayFast.packedGroup 6 0xad480353c19e320ac478a53ad9a3e32b41168d02a757523c4e552fba5f63d929cfc4590d114e3678a8f23056e3c5a9c4ce2104623c823dac2cf205d087610e821b0b3a1ed29c0d1792b8243c29bfd6c723b5457631a86a722b94b26964937f046e57329bfce2d045639229bac6ed06314dae9b593751e2e0afc802537585960acc78a536b9eca4e7c77a4ce1856e338296ecccd25b945e62ce859f22f208829b0d05f1e5e0b5c7bf535b8bbe4b2a9a9c2a9054e16b400d8220a68b08ac79052fba8363f2a96ec0eb0ab9466e098836ca137426c97051238b4e448a8a4c36722920db279bc04b2956167c88c4a338f22211c8cd4975a0a63e244ba82cd059641c440f8f3692eb414c7c482b3208d25ce4ba8973146516662e18598a5af1c741b852c99eda3f541148e68a58b0f74961c7cf0fae47148ec95a29ca3087c967821d0276157271ad2c31ca23d641188e349ca308dc1158e50a5873a447ca82291ff14b06b728231046e3d5295ac21d12ba087a953cabf02dd4a8e95192a720220acc7b852a7859a0adc7b152a3a03e3d941609004a4ff12c4539519f8786467a93dc5c5006a101a50fc69f143d49c604e80d2a48b49141d283a7133d491659783a313dd4896358874ca3f317040e79082a2ff18cc1398210a2cf08a41168ce8a2b3023c0e08229248944f661a840518dd44b62e9843f0a3a44962988422a20f15cc8e850ab8a621472822c57324ad0bf617e851c8c5717540f4862a9e0b164ca5585969c9706bc18c4c8d8642323268ac40d21f50ea609283a89a27132c4dd4d0f801a0212686d46b0e5923be89588ee9a1317dc2194d078dae47ea682c06526d534062ed935a99ef55d43364cdb8f8e1f3a666c4d72cd1331e95c83189953507c9334c8d853240fa521c71707360f6c8d992b50fad0bb617693ff156925ce52183b712e5306e19b90aa8e9333646b484db1ac51076268850b0a02563c20e804308a9192623587488bff1c9464b45bd8a02143438741a989aa13448ff417b9a0205ec66d84d509ae06a41278d090b7a079468385ff055a0ac468245ff8c9232340bd8cdb03520944654824f0aaa154c663836c8b7b05ec66d81a9049e15542a984d509ae16f42ff82ad05560bcc1b645ff82f6336c0d4824f1a1234140bd8cdb05760af4666957b1a2916f60bd8cdb0352093c6848d070b7a0b2468a45bd82f6336c0d48251049e15542a1957b02b106a60bd8cdb0352443c3248c8d02f6336c0d49327199a07940888d06835319240bd8cdb1a2a17fc60d81bd03aa07940f48cf71a0e343c2de94d31a1e179c64680571a1a10ec304880f0f3a0c840d44c1b82f6560c66d45ff82f6336c2aa85431a26341c0f285ff1a1e17549fd904d02b117fe666817b19b6344c68381e521aa343426d8649191a142c28085ff0876114c60d93891951306e2688ac90aa2150c05380ad0906306a689c649191a0444666464982f6336c725817b19b619242aa854304a2093c0ac4649808248120bdc4d109ae05ec32496bb1999192601b86491a1e17040bd90451a0e34040f883f3011210d46898cf70386179c782879b0ff244b43034d1382f6411468381f1011219242858501280a010c22647078086563a324d0451a0e1924666870705ae3452324c64902f5344621a808882f73404646802d02f641146838d1307e60a4c0de81f303ba3c146878cf70f361fe4b0d80e11a2209646544d13805a1a7435b8d110b8e1ae468781cf1e0a1e6c3fc86b11a2617949e44f0582f608948228d072106172c2e08d150e0e343a365c5ed224905ee8ac8d0105221d5c0bd464989a2135cb5d417ba2b244f468090451a0e1c2c68791f9220e34440bd86a50d9622543928d090c92070c0e78cf7191a017c02196168d9745648228d071a021c2c68791071a221a940bd91f9227a3c1411b8d091952012432481c3039e33dc646805f2c2d19262e586ca82f7441c8228d071a0245643858d0f23f244f42e5817b1a1a00ec32446cba80645fa324cd0d07f63444687855109a2142c2a18501089a120421b846918422b1c2038c1b0c921f8c3655107a08a341c68091590e16343c88386b70eba19b48b38467244a34348228d071a0245648fc913d0b9649c43f188130c1210d421d9693191949c6adf8407191a10d4b4952259a021adc89e85530a1a176433586350e9a0b4c1608d09213e34128fcc5e70bca33dc68981dd0d620a328bfc2d72ca233340a98ca8a2cf456468081bd05193dce21d8f72a2b3340482283f31a0d44f689e8d14a29b15542a18158a27b41143828d06a24b135426985cf2585441e268803b006634342128ca8a1f318d434a50af83be4f62822c2c505964114684509f89aa135c1a482aca08b05246664cc781b6331c0298d009e1300f426984d70126559a677cf0519de08bc66d4f05846a089c6884d5999a6044464b49278a0252b2459c573090d1d562f593c52b121a023a5c74b0eaa39241178e608eab08e41188fcc8e9739a47ea822d204d1636ab5901a87c71794107c02d039e10f49a9908280a759741f1816b1ab2083c21380532b66567c35891590e8a0a44b4383cd017a54ec991950082cb14949494053acba083c2138d5900a605aca34858307c605dca338591089a3c2402d95052c2e52f40f386b10e8a059414883cd2a760e3478295272902) (ReplayFast.packedGroup 6 0xe6c4e6571d874e0ec45d3571b87620e9c5d45713874e0ec45cf511f8c8a447aa5cd71318f652e46295713ae262bac3258ad2a2d3167c8b457198c861c8a9a2cef5268a3c2ab8bce771efa08a47f15715844a0a42b89c64d0ca63142b88c6b7023a4cbab87d5772c815c363899690ae1719d459f5709831a3a9a844c59f21115c1e1da92a4a51b0ee40b0867d251941268248f8cae0b5c14326864f17ed5c16609865317e95c0e0c582d8ad7f0fdcb8154ffa9fe5afc0db54a1a24e009422b94a0ae070f9c8295701907a2c82b7fc07700ea2952acbd5970cee19d458d5597ab2e2ffab3ac4592ce9586e22b961aaccf1344b334e4b8de20a8c9204ab7956e524237bc6f71c954a9e2c392a6adfb085410b81b0adf742b459456f99ba6036c76756f7872a0e7458756f582ce1472b79c64724ad586e986836caa670e0c44a4aab876e2aaa8a3c1c1228d026e005809a9f5316fc7d450958d46425293dc1c92c3547e638e9532927700b48fc468b88de49ea181c02f06051a1e009893a8d071a1c341868b004616da054c0290151592e2d3964aad670724b5956c58dd65b12b2bc38d2cad5b8eadc96e289cb177c272509584f2425250fc5e5143d5bc689c8454adcb5b9450c55c1ab822d641cb8bde956f145c3788ab68eab123c13f8754addf04ec22e91f691b318fc46c550f826e1c744008abf2a710366063867d074a433c06c96c90f9e13f429e950eadd70ca408955958b061bdcaca5377a6ba4ddc133525da3a24972b74c39902bd5b9e2068484961b2c3458156e5a7ae2f7ab6ac3a51351527e29886d7293d5b4607f815ead972e4c9308bd6ac9b446c4dd554f8746553aa4ad4952c9a2252b63c3a123552a6e2688a9aad87587c099569f8c52519c636531d8a6a103427786d50e024c74b3254cb826e161ca655693874a4b12b3bc075065a046ab39d17718b5532e37694caacd3019c24c9270accf44acb32c4d11d6e15ccb1fc4572c7d49ce37591c108ae49cab31d1d10e42115c8e0959486031bb429884d106020c52ae0c3a52b8153ce3768531066259ca663c6ed0a6213441989111198d2c36a79839b161959761949221a3660f6c27f84f72441596e268957722090c0618d83310601488e911921cac870e54a7d4daf8cbe36bab20d1030cd5485e19680752d12485ab1ec6732c6948c61d39230ac730e941cd899aac5b20f4580561986960d3c18a55a38dd61b9ca414b03ab462d841cb8b02ab470e74ad1561587420e6c5ae560d897a314a867c3a507b9036686780d8917722ec4558024ab730e94adc53a1874a19f406c96432741166633d8598ac1709fc90c54cba9962002afed2e915ed57a6ae6831697e30c8c5f855cd8a3a44acb1e55c187362c4aadcc39b161d568e1ca8b14ab431b2488855938cee0e9438996c8ab2319dc1d296c8ab1319f41d28876ab0b15bc92b55758646556c98b556f82660aaaab5c1f303c23e1637a83c51f09559e8f483c30a36222aa99c3c3026e0dc20b6c5e502d9469e8d39548a07f169ca9942e9a07e3ed41749052aac744ac86c4cdb863e336aaafd56f17aa55bc5d9956f095e2f12a99c5ad0d29549e1ce8b4eaa1b17dc2fc851d0e1a0c62a82c39d07b953ee191922d262d34363258d0ca9e70e5c1d28bd2a9bb0e8457854d98e2e5b22a69c4ff144148d627f9234a99750ac28e487b8c9621eaa5cc64f112952c6214869aa95b523c24d5495ac9a193c63a54938b5616c434a525186564942a47c5570ab20daaa3ec6a32049317e1f38c5e99b70e541ba829919b60f62a3bc39b28b70de4b234cdb99b60d125c4c5471711510e02d9494a4671c5c38a8c7898bf0fe48104c4f896a317a05dc65b01752bee1d08afa989b17542ef870e98971ba43a64c49a69a2c7257dc3a515f52fc61d0852907b651ac5a44b338762049438b944293e7312c627945b189248cc5f8817113e603fc2948b33189a4b82a35c5392b09312e625875317e1510e1be9442a8b7516c0ba8bf0a8d314a48dbd549100a1f648db5233989648cc6274c4ba8b631243a784cb1895313606b87fb2a923132a2dd2330ea2313a919cc4d24662cca015c0ff074e1c4c44386cd0da20ca43e787d10fa646cc8c180d72d1e46948fe84f70dc2048409195e72c0e48248f7862f00aa00ac92a5457907a1fecad19549108a13e48c292e0a4670ca41d283df15ce1f3c3eb89f3238a4764ad18173189146ae8d583232465514e196807528970f748d987d309fe13dc91a5431a3b25792a17d42f28623e2c11c8e36a86308d411b8e86a85f3a547cc823320ed50b60e18dbaa68f09b4131957729950c3e9fe8f4e861b0c3418792b8a5234ddc948487b8e261b8c08183b710f620fc42091a50f821c9c396960b268d50ae033850b0aba1254b3354278306062472b541f846237b27ddcdf103923eea522c32906422912a0ec2c3200948be294922ea5834b047f496e504523e0aa0dc2d720215066118900f058640f2a02d3891e153f461138fd0a80715142a480a4a7ff3f4c733822d20493db68118e65045a3f427a8c3ff0802126c0114f2d9e5a4ffc7b6822f1ea14ffe796823528b54f968098e5f0472406a9edc6410d354f2604b8220a78b126c93a92cf09394eae9d5948f134e0ebc50953c39ae239040e48e66a7834f0c9e08f16a78753649e0d3c1058e)) (q (ReplayFast.packedGroup 6 0x4c7427f90c713d51d9ebd1802b81ae47149338ca909fe14ec0b180c5127e24f40154765829a063a302c12106e61d5c003838d2c9a181488d838d026215c42c08373029a05243b283a710ae21540c784c313691d9688d87130b020f74b6487cf0fa219cc8e291a51ea2499c27f87650a7615ac0af89b510aa063a3b2ca41230e1cac3698aa68c0b446c30283a7096e26da302d11b0e260f74b6487cf0fa219d406b91a5136e2a9491c853b148104860b98120824716942d38722824304841e9812307210bfea6987328247001c39887130ae20dcc0a6814102920bfc091839b27ae232419483db23661f3c3e887d309fe13dc8e291a523fa046c39b93410ce6288403a86052e4225e431494668c0b495cacf92632b76197c4f38495298247ea091c7130246232419489c907c247ec3e886c9234a517439496f313890bfe38982ff07364f5c464832907b646cc3e787d10fa613fc27b91c5234a47f43db9341023621744fe89f100ee4cfc4f242ffab26266c091c71311920e9cbc696d111ca239c091412182e6048216dc02b0a765b42091c53b00550486003875706e605241e987312dbe1c4c1ee87cf0fa21f4c8e291a523fa499c27f84f70242461c29d856b02be27dc435933f116e27aa090c1212d16244c5044121939a49245e7400782e6001a079c2250721001e3a8800701e6048450c83292a4104861c681310ae21d5c2c08373029a0484439887102465e9c0c7c45924ae120c8b4957119ee1764b1f86350303142c9314123940603644d5412186e60e9c1ee87cf01ae579c06f979481e75b94003837306520f843e791c500aa484496c89aa80ab0f843e780d7139e03fc1d384b72c6a579c8638bc90ce60304854948a800f15c43ab858106e6258c4b38a1501fe1d4464083a727ae2f6c098838d112a0ca4b68979f07b6518429f8121024631d43e787d10fa613dc36e86e30dc2488426880d72d1e1ee48fe811b01de03ccaf391fb1a0e015436487010e0a59043b28769000e1d9c409818105b6063c0c6880d0c0a18bc83142fd85fe0bf2bd3c4c313f15ba607f96e8956f104c55b499d875e2672bd2c0d70182579abd1c7cf110d5e361d387132da2221c29d978d0fa15e8673180e11ba95e7e1d3832901ea5b4429f9220af3b4694999579b8ad627cabccc0e11c21507e6b9941f1b895e5e41e87cf219d5e56194979181fe0e9c1ee87d323fa5e42bc9cd7301ba3622bc8c07328c15e3e13c827f1b6d5e368d29186af175e2c11582291d3539668008e59046e3d7abc5cf9d046238eabc4c0df01c238729afc0b1216e051c9af57818b365e02252c4a517e55e062d2866e89733b041148ea8894f5e046ba44a5894a12e42538be29f5300bc7d45787895613045fe5785ac6e1472bc1c0e9054d5e066e382291b555dfebbf8e60aa2715dca89577f81ba3b3a97fc01325fd5df600682a68c0315dc300577b80ea374a742ce251d0a136c74657799ba6038473044a597ce12945fe516782f6459c65957779f163a1c1148ff0aeeb130452b53f582b204ac0bb41db83b617548b7d16f27e95d3eba78dd2aee70ebc608516f8be62924035916eadb75b6c84a5771844a087aad4c51b2b51202e2dd927b0c62202ab4dc43b2d3656fabb7c25125955db6137906ea6a316cc9a8927aa0df014c837509780ba425abb5c0412931069e00081a6aed314c429b90eaa23b151c88e52ab8a924aaa8a0c475228152c629b967d235252c28b7c06922dd5d9e67d8d4505ca34da6accd591a893df67f1905904563df28b0d68d22c139c62648e70ae5f17840279119051243c27dacf7d03823ed27facf8f04563fd2839c0092e5d3b8ebb39073087a37d213ac2751dc5436e04790daaecf10dc21c8df6aebb12f42608a6684f75d7483b427584ea3ad41378ec084eb09ec13a8fa4aecb36ac6fc822b1b8d5d8e7938f75056a3bea793c2b305963c9a84cc18921313b8e7718fbd04e23fb2bb0cfed1f1208ac837575f9dce385411b8ea8aeab5d547e0575d9f1608ac7f8575ba33a26aabaccea904563b02107c5c1041d022e0459356a15713448555757966212d459a57559e9608ac7d25753a92a27caba8c46f21b55be6b7c8e60ae9f037c76743ab87560edc4e6574d981e2dac6ae8c04ad1b161cb46574ba4d205baaacc14f2ab25cea157c3650d8a0aba1b0c6bd06c25c62ba4c07718695d0605e93faa22f0344ba09116ae8f301c6ae8c12810f4394043574581fe01dc90457438c5e1d52ba0c06301a1334e6ad8d5309b6334a002c7a700095cfe2f285eb1f7d5cf621a8420ae77053c09f855ca26f08a489b53a38c824baa99cd13726724e8ab9cc43d2d655cde2bb91d0a26f00cc89b52eb84824baab9ac57710515cce05e90d0ae6301949384ff789823fdab97c59b036d4f1e34f93c6ae5b08f404e8828a1b700d486d8406a94b0894a52572b844a19b2563cac7183e193461057298bb24a62b93c2e7241555ceab989d2805700ac8be920f110d5c8e01e8158817f089405f570b80ea5c8a321c6432be55856b0a8bd9072a2e5233cc6790cee5c2a33ccc690cf22d4ab92c10106462bd657a83daae4701dc53356e9824a5ba22f8c0f50a4a17c2b8fc63b0c8a45c41115175a2ea1572b8ec56b2c0d5b7eb8f971d2dbe3052b90c07713c55c4eb898bf907322f0ab8fc9dd142e) (q (ReplayFast.packedGroup 6 0xe3452040c58ea205240b983f10796001c1b980c5099e0e3433a91fb0e02209c2618bf8904f209c5d489df0f96508c57080ff056a1df4a3391b517d5209e8fd86c9104e519c2618c62904f241c654467592c619d45d48bf713be30243e5942301ea149415b952c8ceb130c59244cf818a0fc43ab814d000e074c3369705104d0316062838d07e21d5c0a4814102e605342c885710796001c2c083730cea116492b84830806133c8fd86d51481133e1b9896313b22ea44ef8c090f96508c07a8525056e133a4ecc37312c6545c47389d9174604945b68b1c8ceb19d48bb84b709922f8a654c729105e12dc4eb9423174119d64b1867515c103161f88757029205040b9814d0b2215c41e5800706e6060418e85811c061bb465488d912ce47ec8bb8783018a1c04148929c99532b84601cca9096e300a483c64b096e2fba33ad5170cea241c39b8845230a39644eb929b1741396647389d929ee2e8a701c4b719f30c845b34b3386422dc2267c7ef099d26de84d916a933b37ac8328e7d1fce3e048ac8fb687971d441e54827852226da1e5c173029a0fc43ab899d2cde1d5c1e5800707e227746098c15174e33e459989bb0662297c07f920d00ea508c27b882699f3001c1f883cb0eae2e9c4ee8c1506e64984a1187cb13761df414b80ff241a1bb451084f717d2046c03a8a5f2d9a4f424cec3cb000e1d5c1f88c13182a0dcc4ce8705029247ec5dcd70d180d0f2e0b983ca94075e2c72c46758cea280a592c8e713e52b365638c16940b323c0708caa9357565c59243cb829a28141c689ab07e21d5c3858705000e0dcc0a491fb12c6241c566825d04ae5e841e582fb066233e2566c37323f6258c4838bb906622b3414989b700ea1a946ec4bb987962ee470180e10d4a3802701c6a51d1d33e66dc8acd959a2982502c14d14092f3eb8689d8940b001c1f889ab0eae1c142b88373028205248fd8bcf0cda06045028ae119535c3425b8bfa979f26ac1f887570e0a001c37f870b029247ec29a857109860e440628331096e2f3c0c7946718c713245f04bcf98022d9c6ae8bfa818b074c2c08295136e5c14326848524ae121c4ef8c0114c218fc2a8845d018a445cb844bb99c0603847484ae1896e30024dbce6901c2376a4d5c173029a0fc43ab89b713560fc41e64acd91ce296a4d5c17313552b1e5d4921f16dd27f690f8b68935705040a6859107e215c400387570b0227f426889ab071a074c46c8967154b595c96049ab87e21d5c4fe814923f61b543808591209605040a685710b020e444d58a4189a2596c32f87230f0926ae4d586a51bd6038473e49fd829a0fc43ab89fd136f0e344db4a05982e2784aa28c0a94072fecb868c0093fb05341f8800706e6258c4838de701c239e24dbc291133922de45b8cf916e126ae6f680e11cfd26766e880e11cbd25ee1d8899c92cf1344b874963982e239c605490791ca239cb8d89de91cf545cb4848e593b20ec45d148b7920e4f4c4d8486faaf24604af0415f8c9a5574437815e90e754d4933486f8a7647d2430c397135906062c0845924ae33dc31a81812205001e0b9800690130ca4b5c4605a8c6483caab412190122182003c6050242001c3ab875110bb05340a081490f6e1d9e3a8857106e60ca443783e10fa218348d292850ece45dc8fd86c90e52191c92b885d13de12c4502486f8ea20dcc1c6818f00460ca42c083e10fa218348d2928510de555c44b8ae115d212c498e8ad090df1b248fd84b718c51ede1b9886f071a130c3db486f86520f843e8860d234a4a144308ad715d255fca2e48618986555cabf89f290bb4f5c5e584b117711ede4fd93d717851d9e50693d717a518160b987570c0a04843a88765942e2bcc9eb838d17b918161e98007044a0e4409881210eae05cc302818f004616043a8896b142e31b407f84b12c2230f498e8c76831f04c42b8858108b2053492b848319ee0ff42d8818e8c0b1d5c00382250cda0f4c0a686050ca60a44a73460593ee0ca45738b3685b70e9c16d412182e6048400387570c0a1d9c17fc38d02621c4c2c083730f6e0e9c3b2802310ae21344c788c9065212a433a899107c2263498e87cf0fa6262c8e291fd05fd215e01187130b02232419483e10fa21f4c8d291fd2aae4ccc36484b710ba27f44f891fb263a03bc9a189e48ecb0dcc098838d0f6e0e9c38985710b02215c427884d06520f843e891a510c21d944c648618c965c7242bc38d026215c42c0837311920ca41f087d1234a555c99986c910ae11640a68149090647ec1fe8861031d215ea9589f28f6f0f743e791c524ce13dc27f87d323fa1f448d287130b021edc437884f109a232419488571322431ca2e898b263a2632437c8092aae215e3648329022e482486380ef00ea47ec4bd911113cd1ede1ee87cf238a1f448d280d70e265b24654853b0d42581a3b3c38d0262001c3ab87130ae216041b987670ed20e9c437886b132a0ca41f087d1234a4ccc3b289f68ed31c4c2c0876910de21ac4ca88c90652557450491b30fa213fc8d290c7266627ac98e89f68ed31c4cb1a83dd0ce61f3c3e887d301ae47148d291fd24ce32a427f84f70a76058cb03872b018256ec85487692e8a2b323b4d333158e0ca4510476782621d9c1d396d48ecf008c38985810ece21ac50088c9065212ac50491b313ee) (ReplayFast.packedGroup 6 0x2cec3ac91c326222cf28e1c5650a520ea491e4b3b8ea60a048e182810a524c44aa487fb01ae4b542608b3aa94f12d450041f7802a003404181f6a0cf02f48339394a78f4fbc9e38162a0cf19949554fbb9f76419aa50c3b929ad522e2d386150dd657ea88fd11f044551ee3529024a8cb165c8b18592a8c3523c9398366a8bb01f4a53544b82760a9622b9127004a0dac152961aa85755f40ca81932941463e8c791b49f6b3ed46f251f58a6e47d2a10cc7f2d9628429e9c64b20354f461be832b20250ece1d983b5076e269a1d9c3b314254f1e58780c313954da62b1856113e54d9e07a922ea6b32f5c5c9921f18fd48ae99b8b8a94534c445af47c58f8a28a415d922aa49313049245355aefa4d52921c5590a92120c12f8480a29303a4155413b8276006c8a441b5a50a2d1a0d9c1b50366169c89947c396a22e4c3e18c7e94ef54ec53b804b04c5480e03a922ea38714a492193110ac6316a3ddc52902624e5407787ba8f8b040c1db920323850c9619283b50f8a4a929a1c01f0026002c00d929c9ed7109ca56438982620e2462a947b27293cd67b58f34a67f423c37b961aa63b0a8ca3253038556165a97bd6092c9d46063769180a53b55f4b2f4b998a5203fc5cc91e0a4e712041268482a4bb20f458952538c6a1a42687c0151a1d492626589f6a48748ec3fd80d724864ba4ad75243ac5a2e6a91ed23b0ff6035c91e883d2b6d48f6afe8b14a32f19dc8cb5229877e55f2908c4c72ba1483e25a8bfe9b731c2c6dc52098dfa490a8fdc6450ab947d63759252a38f0cac03a8d9aa34f55f409b810524d2452610a9148a20f13448835187ad864c0a8c0c8e50631456697b914894eb12d453a49ab8d3a26aa854c6a32e713ede7d693669f033eb49b44f27858a3c9a748c5bb278d396623e97289c07160cb314d178216532a686c50d24e532a62b58d0c98c70074b774c038b024c72477c6eb2a190f461e888ee86d31c841b448838462220a5f0c34d2d412f3e375964a9773161ca874b258a2250aa570c3a7143524de38b929b024a1e243e489368af30e9c2bc4aa5a38e48a254ec07514c10bb61768a9c948312d45f7497b873625ea50dc3dd0af31f3c2bc80d7238a14ec29c9420919f233c5a749d98746536a4dfcf212066136c81e4963829a4b224a0c189030e47e446d4135830e4be409a49078aca469a41bc565106d239626885312b9920be092882e91b315dc92e4837906e4d6245bc4c709822f8242bc3c5128120be1d6964887970f2c96a47b7900255ba26ec56b09b91e3e38b92208a474f5c4f844dd880a148c369923d09b91da60b989c48b23215cade43cba30246220c7c7ef250906064df88b682430e6ca6c402b80c2429a003c7510302130c3b480ff031e164401583f1000e01bc5fc871302422e7cb89890682431644015818f07e20e340e98bf90ed206040a48121105e20f458c41818b2200ac0c7875707e22fd42b58c150e261da40c0837302920f2a0c0c18f0eae164401583f106e60604261878e8ed305cc0c787570ed11e3e5dc8c148ed300ac1f8878e8ceb15a4bcd418f8ae2001c29a818f21ce1da404186750df254aa0c7c751000e05cc3ab859100560fc4037837311b203fc3db8c071816063c38988e51746241e9f78125284648343c4877d09ee1f2497847b786e60fc4015859111b203fc3db8006831f0dcc1f8802b0b220e340c78c0291b32f3c4f047b780de492a3b4c14922ed164601583f10eae164460984c317ed164601583f1000e05cc4ef80ff0eae15c4037859102921d4460b87b70efa286c60487650ed11ede01583f11826508c25b8ba90f6e300242ec5812aa11d9e29690e70ecd1ede1c6818e80571d440154769a1ce45dc3b3c67501051d9637c91fa805700ac0b987670eae1da41f88391044a21743b2476782e61da4015814911b21edc3b4875711b205240a6813102e600ac3b348d9871a04c43ab87690a6a00ac2b8800700de160457983292d7a258c63b476980561da40b996e48ed31d5c0158571000e01bc2c0837302620e3444a853506520f843e991fd022603d44b18c78868f193432989f685ff1c5c1a340c5999e345c1618d3080ab32ac1148cdc805701540b9802b000e0dcc389806f104e1da202ac3f10e621d5c0b9802b000e01bc1b980c50e620bfc194805485ff1c5c1cd8768818b5b7c50a8bdb024a5b42015c00700de0dcc0b98757120e1c4c01589d9071a265417f911b130900ae2c081310eae0e342b885350056259c19488d88057241c3898173071a001c0378373005603144ecc3a70ed30ca4a2540c5ae1a2642015c329120e1c4c3ab8173071a04c41b980c5074e0f6c8d987cf09fe057c3b4802a818b241c38995bd018a215ebce87d0818b241c3ab8173071a04c41b98857031e031242bc8572e1a2822483c7570a6a05cc1c681310ae2001c037858106e62254194890712c7259c46cc38d11b215c42688581029a05248fd87051549241ebc88a0b28c603d4b444827874e58e233ac05d00c2367a267cc171752277c9308b6e83032fe4062d70d13e5001e00383f10eae03140b989dd02920dcc609818117ea15ac3a88c150e265c3460383cba30e5c044174181818a001c3ab83f1182605240a0814d0b2215c42c083730ea23054b868c07209647ec8bb86d517d212c45ff92570302)))) (q (q (ReplayFast.packedGroup 6 0x223454a83a506520f7c3e787d70fd247148ec93a1098e48ec2658ad91592157c9b48aa115c928b61d096c70a7228b491d4a7f912a14a4aa488050fb229dc0e99321152929de506817113211fd6558928b0fea0e5c54a47f58a5229dc3e787d7238a476426084cb098e48ec4f98ae5159212d429c8ad90fea567c5c88ae894ef0dd41ee4a33a2362252506c89501fe14a45068ae92a921fec06b92e1152928363a784cb15c9281e22084470a39273625b84b117d126e60c3930c935326a47a282791d4526a613f82731d4926964d290370d4240e24d2c6a50d4640ea252d211094911962d2959508c9265e1178ea49313262470682391d5d262611a82331c35260622d848690f708b47e7486d813a4b3c842855c8a070d8c281430f861e3cb231fc63f26fd21a64e59337140d219e36a88bc907f36bc13647c38c2a526a3ddc61503fd1e2ea838f27058e0ac477b46e18186502a30bc5c52ea116666ef82b91b510ece30b8201132e4b1a1d5c195032658221c7c2bd20090bbe51992d4850f3fdc143415d82ea1d640b882ef02ba28440b887ba85df1d640ae83ab05de05c44c042ef87f20bbc0b8815d07560e3c3a980bd0dda0fdc1d9897d0aee283c26484b713d227fcad991552b3e495c2eb91230db10ece4338865037a01d49e8832b13962b0c68d8dd1277e281c0448e3929c50eae0ae83ab02e249221d5c75302ba14a42b2923b0ffe47f43fe91a50c1a1fec8e2846702e23cd411284cb1352285c434886d0e2612d49428a0114120eac4e683af25ea0df4a4287370dc21b742cc960687573adc29884d110d615dc09893bf1c0603bcad980fd236a27aa0b2c0ff25e505760b2815d16a20e3c177875318fe0ee4061875918f6579c3c888470f1a1ecc96c91b92b622f5c38882030776466a143ce71186a12f462841b58aea02dc0a39586831f02dca8e41658eb20e3c3a980ff02ba05c40b293ab278e1e243c587910f9246948fe8847036a063c8b5828717aa31441be89a4831f063c58742878e261cdc339926709ee03fc087916b17aa319409292f12b3e5d220dacbd9031f0df462f416585de1d4c0b88f350dda05741fb8131107e063c0b285750a620eac07781b5050e0ecc59a8b4f147e192c25b807506562cfc2c1965b153637b21d9c71301fe262441e84f70efa045c195887a836b0eec1c783f703690eae298857507ee0eec1888131071e0eac8218a2b2a764c742ee80b70162586c84785a525ed06d62ba87c282cb1c4c0da8b35169e2d1c3258164836b03fc970883d0f221fbc423916b250a31ba0c7c83f07ee0bbc1dd838f0ea605c479a815d07f24efc05e831102621bb450680ef21ca4c8c06781b5169e31bc41e818e836b03fca5081b50fee1dbc25b83b3167d20fe3a981711e6a03fc0ae8b53018620fc1fc93bf017a0fdc17783bb062204c41c787530dda05c44dc8a0d9d6e03dc07c8a0d21fa517c94e821508ba0294390871f08ae035439781af2b6622240ff4a0d817a15dc98e96fd14ed26e663990e526461b4c9259191019e01bc03a8ecf1db62a0c158870104025b5c76549a58f965afc2b582b723250e260d080fd062d05760ae8529134a26e498487310712132c2b1875918ad26e63ac8281098226e23e1c14701ee03e43e149b998ae57e459c49a582ba1d4c5bc415d8ea615948f087fb134a55840ae8713231a20f458495430c961d64588415d8aca47843fd80d72b5a1d642b291e10ffa46940ae8b152bae2d5a0aec56523c21fec06b80ff018652240ae90ff17b926962b291e10ff60a043ac89a5107a132c2608b36934b1d6414084cb098231623e1c53106221bb49a38c4d223243f4012942b042a532413443ab8a6215d41888131208654ec5159621082602dc05886d5267d0e2691d87fb0712463492e438998b62d649368bde85df05d40b882ef07121d4c5c989bd2ac213045c0438985de1d4c1c483aa82cb1b4c07a816487572e544dc8afd0772030caf38791108e45ac3ac89ba87130bbc3ac8d1285df05c41d5838914220e3c19083ab0ea60e2463f83b72d7e040c37183f716a21f0c96a8a810f160a1c8fe87c114420bbc1788c3705760684314958b022521ee53f84c314d90e260b88388876746d4b7d43898eb21d4c1d58389134a0ecc4c087130dc60404a78909d169e2cd429d887a934b0e241d5883f8ea631542618c7c87130eac3a983b307120404952883f108218348fe89a5036a2d3c25b8321167e2884ad98b28934b1c4c37183f7064a53c44be8287064253e21c4c46702020fdc5098b53064246b496a8bd90f164efc8fe87c101de0e240898a2124a248740378c3915060684314828703fd260650784c313e90eae0b883ab16761d643ddc4cb14290eae59d87bb13021d640b887130dc60404294856506262a94aa483ab0ffa1ffc1908d5d234a47f426381171392270c07785750a6245dc8f189c50d92546a4c0c7bb16761d4c1c783f702e227446ae837d141a3234298951e8f771d644c08b3b0ea60e3c37183130a5255243ff91fd2d6e05c438987fb238a4d34080813107ee26a44b983211aba3be414387bb022e26944d189a101de13442ba90430b06192ca6a901a93031d643a98b3b020214a4098838f07ee55243ff91fd2d6e05c450b8981064235741438d1b0f7628344fd85750a62596c9e94b3b8ea6) (ReplayFast.packedGroup 6 0x2254aa487ff23fa4c5c07791771aba157a1ded3070abd0ede08092ee87530edc03d8529077a0ea454f9309154649b454543a980f64c2403d84c100f62abc1d48894877b05c414a83bc876f0a541db8171077b1d4c4cc43b7912a01ec29495490ffa1834942855f0aea04c41db83212be203bc0ac84a9077a577a254c89500f614a4aa487fb01ae0a54a6143b7852a1d4c5564333808e4d6c4b69496865f15e41d383da852b225403d83b70fd214a4254855f0aea55243ff91fd0a6218fc14a832f0d92478c077814924a2165c2638879131613bc88891550dce432a197c3b70fd201ec2948713120e1c9c40c8995130601ec1db87e90a5255243ff91fd0ff64714254855f096a465c4c784ff2b66289403b898a852b0edc3f4807b0a5255243ff91fd0b1205dc1978333052a261240cc4a90abe0edc3f4807b0a521c9ca42898702622134427939b096a263a393c07b076e1fa429487132a921ff48d285650e4e16240bb898d0eb250fa3f4c89500f61cc43f481d32ac201ec389856523c2550c3fd883d0eb220643258a98903320f454847e980f60edc2c4929e876f05c41db46cfaa9222521dbc89503a601ec29485652a921ff48d283b700f61594254855f0a62074c2ba87310b12478c07786cf29e621e419392028d9f01ec29495490ff64714a1e88050fb20e0c8678a8a895312a40e9807b12362252301d26b07bd12a626c8842813315848f087fd0c1a4a1444a407b80f62b7c2548603074e225444280c30131180e03d875700f605cc44a84a90e262654b6389850dda213c426860306520e0c46483e10abe1f4442e87e9234a5c744c64603932a13244c544a9912a12a43018ab5111e1b3a301c07b0952180c25488190abe0ca444a838301fe2114568955b14412116098807b0952225c44c8c0315ae1d5c25484c315e5206607f961111291b3e03d860309531d4403d42958d9e21e203dc8190952074c03d8ab3072a0a5455448198952074c03d8ab306ea0a541948aa907b6040414c87cf0fa61efc8fe91af05d6288427b81a1159653ec8ad86cf0a6e03bc07a806f10f2157c31485750c7e28c438281fc852b0a5425481d300f62acc4c9837500f62acc25481d3024a477c44247b3863e468a395c71706ea2d22254c07b156605c44c987530f662bba1dbc6c9239102661c183dd0f9e035c8e2887280f701ec04c875315dd02661c58171132603fc4228aa9076e0c8455c896915565afc3be81a105760af451090a10226494404c8acb0a3e01bc43c855f066618a42ba863f03f901ee448889303a601ec4c9829515520ca408084a915de1d3c37483c315d622546ae83830abe0f8426885310fa647f451084c315962b4c8bb881912cd12a60e9807b13260a545198aa8852b225414a880109521cac2af429582e2074c14a8ab28e5703d40b881d3065214941c185692d7a1b4cb86807505ba2bbc43c829706624a22254c10b0256161c448889309a215d43958ab30dda14c48558067112a12a456d80cb2b2a1254a2f84570dae28aa395c17103a60a561948294895305c40e984a915660e441bc8ab302e2074c442839701b22bbc1e290210e9e0a42254c57509a205c40e98891110a0e0c06c8aef12e22ee40a4917728290a5644a83790e2a0f4c19b8391052a2bbc1cd91b307b613fc3e887d3234a47f4489855f0a6248840778a2b0d9254dc510888d15a50a561bc93370abe1d3c29885750dda161c1e984a9066221e414a8a9b2ef512a6148901280f712a403d93d7156512a61e9815b15521cac44a407b826212a42c280ff02b622444499539065222544379611070626442af887909a215d4298882d28e618f48f188bd23b61f4c07785b723fa044c209807a89530f4c0ad8aef095222524c8c99327ae2acc09880ff06520f4c448889309521cacb088aef1552157c2c286e906620f04a9c85750a6243f44b38a2b105a21be347888510de2b6a4b3c57509a2517c0a4895c8e5712a4577899301fe074c191839f23220e0c2af83db230614c43e887d30a7614fc8d291fd2a2a1cac364874f145652e407784ef265a2b2a254c1d30952446c55444a98e26264c0e988c90952157a447c3792dd122368bb8aca908b12a4421c3d3251512a6254953303a6225407f875915d626dc44244bb9efe0b4c82f44a98a6203fc25481d3074e0ca48c183db0a7614fc3e89221234a03bc51586c923922252254c843095221143ac8131071622342c194330dae505c07c85310aea1344448889312ce12ec70184850166423a25dcaeb159612ec569488d8b060cbc29885750c7e136421a875912ce59d4a5c8f8d20b241d419587e4908b2b6c3ac84b715d512a64228adb09522b2c25792de89531d642068aeb09522b4a422c843071604c419785310aea18fc2c188450eb210344b394b9266a3e3482c84ed05963cea422d2df09922b2a421cab30f672254389929b0f22211c3ac8aeb237222121c4c53b0a720d12142c0c30cee45ac42188450f664614142838925c11fd68ab9139225d1fa6323864b131a10348bb81470909157e2af8ae30fd21d5c57247e98fea264407f88950fd22ba44db8a948feb157c0b98ae28fd3157c3a88ae28abf223450689910fea29dc0e9852914fe2a9c2af8ae912e20dcc8db88948abf28344c887f514fe2a9c40080c10a5229dc0e9812b111e)) (q (ReplayFast.packedGroup 6 0x6341f7886523f223ac4ad839911960e5414c871507ea0ca4424817919b60f6429d87cf0fa21f4c3df87c70f7246948fe82eb0682244c8df872d128a1b2436686d10c6215d429891e30e9e03bc08091af12aa0b6427b86e52ad2046440681c10f364ea21f7c329030e06249eb88eb02621c741b883c11162232c08190dc87331bd40c28189078a042c18d433f8ea2003a142c71d281109d60c18189067d06360d8800f0ea22432007c1b10b4206341f78399001e05cc1428274867f0cfca834285836205cc48a875710b6001cabe8189122222941e7926f05260cc41424275800e0f34452885b030e060c00e81850312005c06780c304ea3aac15c8edc8b430fbc1cc800f02e61684438875710d60ca41c183d90f9e471426288508b43003c1cc83ef000e0ca40c1818907be157c0778e570e0a541a1d7c3752461003e0d8891907320fbc010800f003a005c0b9887512de22ec1c1832907ae1f3c06b88d087330fbc00381b1030e06241c98367075e246447f839902e621d21d7c18703120fbc003839306ce06c42d088db075e22922d0c1870312001c1c98367074a0e6c44f43ef836224344af83ef074a22c21f7c1b1121a0fd41f7895e87eb0e0c4ad43ef86520f5c3e787d1238a46944ad871324ce13fcb489221128a03bc1f786c9239215ac4949177218e24720c6c18d07cb05240a382e8831b0f944af895b0e2606c44868383031a1c141f7d6912d9e25121f5c7051cad0f960c6800705d2051c3829426831b063400382e907ca001c0c18189028e541a1f2c18d000e0ba40a3833f83060624171c78b2ec506360d8890d03060cfc03d82e3064e06347b2433f8362061c0c1818503120b8c3ae875f0d661c04132826702a622b2174c1870306537c997807a84cb0994796807a85c7060c0c2888105c61d720d8c5b10b46057435581b107d60fbc0ae807b030e060c0c492fb270a4b240a982b526890b8e31281f88363057403d818703120f941b386e70b62060c2d186cf0362168419f8f75045643d482741b18022061c0c483670b6a16c40c18021001e00740c285a30b5e0fd44ba81b1117e0b8c17446e7870e0dec47c46cf830e060c0ae807b1e5a168c2d886aa87cb057403d85b1030e060c2d183e51e5a1aae3ac866a8b5f061c0c48367030a411c7ee8e751f650cfe2d0815d00f60dec0c3818906ce060c19f83f512e916860ae807b06f6061c0c181891fba3d5c15983f51fc5157e3e991fd0f9e471406b9239158247ba269c529264251acb6343ff8b364dca0b1c7cf0fae035c8ec968302c50e462a3934e843f00440c392f8804708cc7ad401f871a01ea00cc37f106d0046011801107fe0064848801f260a020c10f8391123e243c03b855f257e3eb447189611ea222ac35584d28abf087c1c8892b0722087c00f9305097a247a269c3a51ef237521c8c757003d087e2698391212214a4aa487fd0c1a087c2af88ab269a230cb768531250a242a2afd0912b85087e2698391043e22aa269c4d3003e4c14263892089a71d3c00f4391803e0e447a886a911c50e462608934803f007c3a8839088031c4ca084391a226007a0a2c4371c01007e00f8391028a25621fec0f52dd50516260814512610e462658391003e16bc2d081450cd10e4600f8391098624aa1c8c0bd072105161fe84010aee02f4241401f803e42440a2800709a6242c48780f52696245a269c145000e0dcc00f80230b06134c1ff855f128e50d407a83292aea0f8491388cd0fa603f437691fd0a3a044c29b8077123d157e00f814506e6132c4a685610a4a0ef6194921b247505162d785a10cd642440a28fad1ea20a4493a8268872315dcb07414591c6589200fd09107fa00442d785a10cd6505c8788145028e007a0a2c0230b06001c1c881450e3a1d7210fc3832d25007e2d7801f043e09aa134c74b04d201ea1d4cf631ee20b0c77a438997462e742028b9e84d709ac46a807a85db116c8818480852b0a544cd8b15074e2c1214ac29507464f7214ac9d1074a27020e9c39910c102661ca829907b61f3c3eb87c723b20e2491d407b85da01ec04c88950716074c1b9946881330ef43ff91fd0d9e0264ae1807a81330ea4176880101321b3c373855f0aea0a5403d85890fd203bc9fa8819098e2b4240cd15722ee4a3a3f4c3a905da1b3c0e9832901321b9c2af8575052a225c44c8131022601dc568852f0b0e042c268953f10021bb4855928708ae2c92373c1d3052a01ec2b0908b0ffe47f419480f5245e1fc492880770d9221e48888ad08d9f0a5404c8171133201ec98486e681330bb41d483c12a72533c320809909a21b3a04cc07b0132157a367c57525690bb636781d30ea60a5436781d302e2266455a807b112a0bb4b40472794465522367c329077a20143ec953307c10ef603d85290d9d0ea603d858907520ef40bb44a98aea20b451543bd87521c9c1de889503a601ec2949549237a201454687d926410ef609587270952161403d85290e3a59ec9678fef07791c9e44a83a903a601ec29495490ff6035c393898501fe2a2c1d192d28e4f01ec2548727153e1c740988585078659ec374874f1f0e26ecb13850f097e2a8c2bb90c28e4f0ea40e9807b0a522254aa48379100a1f64b1d8a8a89530ea414a8aad052a01ec25486e789822b5a254c29503a601ec2638ad10a52) (q (ReplayFast.packedGroup 6 0x445174845802247b240cc01121c5203600890b688af004422b47e9802242ea2dbc0110b6d009600880248f8b0e1cae446a78d4637da28ac5a32ad913be2778f99044e3ffa277c235045e3d6a0e5c1cb09de072c28d85150a1e14241c681310cda15dcb6c870e8bf7001c3ae44efaf060fba0e5c51b0bf651940e591e90b26165c40183630d4e04dc38f85a72952145428788d883970d8c27781cb0eba1a9e28d85090d661c3a0e5c593039600240b9932a8bf7164c0e58009265513be2c981cb008a165c401800b06c6057403d971122d10d8e2cb94650b26072c022826b06b20d8c00488030e3e169c28d85150a1e13bc03d815d04da4cac0b985fb0e9a489414988d9172e0a1a2fdc59303960114004932b02e613bc03d826d02ba142428d93e889df51942c981cb0b2e0024022826b06b2002c28d822509764acc7a7851b0a124cac0b8817327d1072e0e594650b26165c401871f0a2a039c07d81311fde1a9c0a392cf04d512ee866826a83970044353800f28ca164c2cb80e710061c7c07d85750fd2169c2cf851b02ba1d0c135826d06b2512c8d3806900ba13bc14492251086206435c84bb12e620340e544ef802251942c9859710061c7c07380fb026217ec2ba850f23a213bc00786a70e8609ac1ac91a702ba1fa43e28329139a33e23e2c5970b26200ca12881909760d1c26484b100ee26ec6368a010f8a31aa2fdc0110d4e164c2cb88030b3e519438f851501ce03ec0988fef0e8609ac761850926e2108400785a706b2512c02e91a704da15d40ae87e90a32115422286af0bf61d440bb48438656291240cce7701ba3b7a353c011001e51942c9859701ce200c38f80fb0aea1fa428a81311fde14249b885ad0b4e167c28c850f0f0a4aec33794a90d6e1d0c13183591d86512c222805d0d4e1152406cfb51f760b4c7a481c91b511fa600885150a1e018c89390bf00491ece4bd951913c112ee25d82c9058a3e5a3c7c0110aea55dc26883f1001e001ca0b92e50eba4f543d9838d0f1e587485e92dd020e1c6c3a091ed225642623c7c3f10aea55dc9ea878f0f672f84335478f84ae4daa256c4ad17ce2ff42578c0c8f17004428e968d02ce42ca3a5c5d72b351c9e7b28fcb202e407c72f85cb21b51b9e3738ce51a9a0b0469946e78dce338467946e785660b346a046ab8d564e32367cd23247e333a366cfdb1eaa0afc78646ab859e50722dacccd22e90d1e9229572865f0d1c19741b18b6a3f640d884db1e1516d611892008b5f16bc7e482b51e1516be9c48231056a39722d0c5ad282e1b62293c5270b424104161906a8b43149c16782b520a116269c48f128a4f3d0c79482b71e6513e629894172b0e110485543d9859e51521dec3bd1de50cfe19f8f60877b3c041188e1e867f3e7c1188e3c865f285432789f884eb0bac13a84ab096a3142175c4b70986132c620427598ca130462141b1a8a2394a0b1cfaf20663dcc81b4119a67a3dc2007c1b10232058c42d800f0a5224542b2818303120bacaa482750ffa03d48d289090a6228ac3649485128224648be8373058e0fac79242eb823206c40b1885b001e245407782758a5255243fd87ff238a47f413a92ed118109d60c281890dda0e640858919062e560418e839316fe045a0b1c1190362003c48a8565030606140b180ef2be22e6418e832b00de21f40fe86250c522444264890282c7245413a80ff232224242988a2b0d9214a42b2948511b60cbc46092e91232058c142839306e60baa197c6c90e0a14a40c181891e4a0cba13ac529122a060c0c4831d064209d445688c106e61b24197c31107260baea09890682330cfc08c417986e614a41de4163830e062409892d682330ca4007816306e604640bc88710e9e0cbc4b7417985d623e40b18373001e06140c4817917e2234c1df810b0dda0c6a175c16306e6003c2da85b10b56005c19b852927ae0ca404c887111a6161c095839902165704391896f239e1c5c9108a432366253c07785630db63fbc49990ab08b24c3a0b1c163067e23e417593d710e10bae0b1833f11f20bac077811906ea0f6446986ed0732042cac0896f06520e4c3c743d98e9e487c4b7433fad0a003a175c18303120fac13a4163801e0cfc0b1957d07260bac4388281098224ca19fc00f02c65024388957d072648a417591ab11a50bae1c192c482c70a14abe839312de058c43a922911ae0c7c1c183db031b50c43eb416387060ca41ec4119801e0cfc1758383023223cc194889f07ea058c42c818d073a1594259c3832c89058e2b284b32af20e8caa789d911c2058c29f8527018232a446e90ad11bd04660d8800f067e0e0c2c481190b421d740988565030e062414292d7071a0e4c03d815f09f2536a2d0c1190262061c0c488b50b424b5c1e094711375168645a83a3001e0cfc1c18a1b12d5046600782eb067e0e0c2d0886b116a5a4c08c45a18996003a1fac3a5236213121ecc3db2bee1f5a19fc33f001d0bae00782eb067f132c4b242eb87b2003c1bc85650a520ca45218727067e0e6417543d9a7ae0f621f7c14911590f6619b800f10e259b41948529237a55243938855100a0e4c18887d9066251cc425433f899625aa175c395072e226a16cc1030f65063647f8399117d05e60c3818923f225ba08cc187031225ac8fc88f2801f0cfc0c48187001e) (ReplayFast.packedGroup 6 0xa9403d498da48601ea4c5d06700f5261e998807a816b02d403d413b827601ea4c2d34300f505760ae807a93070894bc04975844a4a3a4b9c22522b125c61129570913f227c03d496f844a45a24b6c2252e69224e449807a92d34ddc03d488d911a01ea4b3c2252c810476112811c92cb0894a4a4961844a4f124afc22522f125661128a4692af08949ad421d844a08724aac2251ca1254e1129352929f08948ee494d844a4ff24a3c22519ed25161128af892830894a704935844a5b62439c87300f524ce11295829263089487444e5844a1392495c225285124861129660923f0894887491b844a4b2a48cc22523a5245e1128f86922b089482e490f844a57ba485d54b00f5242611292ce91ff0894b1148f9844a4c92479c22524ed238e11295de91c3576c03d48dfa77e01ea46ed53b00f5236e11290c291af08949c14815844a205246ac2252945233e11293ea911708949fd4863a72a01ea417c22524e920a611290cc8dcb08949be46df844a50ea368c225264d19c611290ca8cdf08948eb466d844a25c2335c22522a1199e11290d08ccb089486a44e389c601ea2c5c2250b15198e1128670833f08940cf465f844a421232ec65f00f5097612e807a84bf097c03d425384a601ea0c9c19300f5124e11290f084af095c03d424f849e01ea130c26100f5096e12d807a848f091c03d425184a201ea12ac25500f5096612c807a817b02f403d40b7816e01ea125c24b00f50926124807a848b091403d423d847a01ea121c24300f50906120807a842f085c03d423f847e01ea10cc21900f502c6058807a833308940cc419b844a066a145c22505150a36112828c851f0894147421b844a086a1e5c65d00f50a26144807a871b199403d438b844a19ba110c225044109b6136807a84cf099c03d43458cce01ea0cac19500f50c06331807a84c7098c03d4291844a19aa10ac2251051049e10a807a820701dc61d4071820601c40b88a0f18f6057403d812718fa2d3c1dc838718bd049e3a98070820701c40b88a0f18f6057403d838b119e2f52038cc0d068a26ec18f829118fa31ec1c18301079601c4093807b071a124c507810321ba2d3a249c6e90b0a59ec8cf83c323d2580444590532cd257d2038c345137601c463d43d790a228aa1e5c345137631ec1e5807197aa01c48d68a0e87970a4463e80fd169e30341a289bb063e0f2c1e190dd141d0f2e093807b071a0a4463e871d0262146428785090dd20d144dd8301181a0c7c63d83830b0a255498593432566414c074870b0e0a0aac838859f0b4e1b4c46c8c6f002250cc428833523aa01f4b3e434598f630341c1829118fa049c03d834517aa04c438e83c1071a0dac5a783cb141e0e8c1eb82f70652414a1ebc12700f60d145ea838d052231f41e08c7b181a0e0c5a783cb141e0e8c6a881310e3a0dac15194cf2a721bd42c288ef116232e446c8c5107ae3fbc24990aa87af354463786d320e21774381906d249a44f21e5c29118fa049c03d838d0782533ca9c86f50b0a303408588012cd223548558c6e868b31ec19b8c0d169e01c4a378a0e80e301c46064301aa4e3032148c7310eb9082e1d09348824f089409394b90cda31446068c7b070a0a440569027029a39a2094c39d0795049e0948225052215dc6068c7b070a049c3ae91d3041613442a88c6f0da634c4af6834d0bba0534244420b8dd216142bb8131181a595c8e8820b078647a48fc918711b2042c477420b98ca2d3c50780d50746535cb1583c1137504a611282910aee303463d8385024e04c45a78d1f1a3a1d7438e91d121863194b3d80c72b49049e5ea8c0d169e57646068bd518f62d3c3e787c7105e283c038cbd506ea0ca45a7839707ae1f443068c7b250a31bc2ba84d10f9e4714095858712aa254c4ab80711376042c093851f09ee14ac9338c3518fa54fc94386ed21560f144228b252c4d049e4ab8953169e2f5463d80711376042c1ba8329072e0f5c3e8860d250a31bc2ba87150fa647f48d287cf238a1f1c0958587024e499c63e86ed0a6242ac1e2962706022c9414b86c5068a52ac29d886323c5049e36d84ff218e045c61a80ef292245dc63284ab18a101c638a837506520e5c1eb87d323fa1f448d287cf0f8e1efc14c91af19b60d0427b86e50dbe14ec09381290416456c8c986d100e123561948c7b0706551c9424603900a536c3ec860291a721d438748cd86ee48c20a1c17b1a3a089c66e4045808a050c8a18abc9187057403d8f4f102a4cba460c22f1f9d22ee45d9036917f511c4df8239240122ee1178fd28a0b141428c85172bd100163ce800482ab0554a7448b58c8216da254c7130e2e2f5a008c0110951063e008818e876700441d943ab80220eaa458c01113710a9600882a4816b004405a48ab80224de209ac01102692176008885c914b004455b489f80224d7a44dc01122c11806008860091330044b46489780225d2a44ac0112ccd224e008961a91230044b1f488f8022318a446c0112b4522160088c0291030044686487d8022599243cc0111c0502ee00880ba90eb00448e048738022520a438c0112d8921be00892688c230044308486580225542430c0112b69216e00891f690b30044a98485580224e6a428c01128bd213e008908e8e5f0044397484d8022449a425c011257920b6008882c9093)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1afcb588848861b1c141864849a82e47fa0b1c0ad02c51ed66418c850ab913766488c8f0ab911966928d270ab90c3647c800b12ae0c342c683a9ad621b442ef85a12ee10c361a6814102a2139435e898f23a2169c2ef86d12d622ba41aa88f90082002c4ab891f0eb203cc241918b0a9604741b888f90012247c3818a45061a06ea1aad72b12de38ac5c642b38bda22d212bc1eb2d5502661ba8098844b0d5451841f783ee0b341598d4283ef33d415b8ce283970fbc2cb41079a9e0b04673402b80b600aa075c0eb03960f2c0fb82250d7e003c26e874f11b221cc3a58531069a0e3412b815d003e15d4b0e90bd02b6006c08384651a424b72075c1cb079607dc11286bf001e1d3c46c88730e9614c4075834d071a161c00f85751fde25ecb0e90bd23d611842324225844a2bca180c7b51e350976a8080d508c24ab497f42258b0e13740fb81cb06020f2c007801f025625ec0a4962702a2089442486a90e9a155c41888450d12587a112c1f7199a13740e58301071a0f2c12e8647001e001c0ae88af164a157404f9363111a286c28e967f0a3e1c341128adb0751089600382252dc60ca49b0422586e64da411295c12c89089691d87fd234a0dcc85882252c0e2f4a4bdc10b2f0522be36287228ebf001c5718b9289c3292c53084e114b5137626e874f039513760fb8349199a072c0ae88af071a0f2c12e8257001e0f241e682f306120c1c182858702561d7c0fc84dd0e961afc85e94c10e063fbc439801b08c913760e588af227613cc29881cb11de0e3426e48ef86e62994534970d14d513760038373098e29b45418a7909ba2a0246cc3530e4522be35981ca82db11ac0b6486982160efc18d47a1803e0f1a3c7d10911311c9e007888c89d3005400484e901f507de0a481f68d2b38b406e8ea68bf713042558ac8895b27cc26084ab18b90ea6af189cc83ef095c0fb825d05ef1c149b5426181ba35c20fbc25d04ae092a0adc2950f6625ec1cb815b1359072e12e8257039605240fb870504970ea41258f1505823c8a125c2bf283507de00f81490396097412b815d0e1a1c1451581f70bf60c74323814102a2092c17a833104c225f46dc806f05ee056c43442f7800e303c5618c0484c30dcc13082f702b62e8c5688c0885ef282c56889c884c30dcc84582250ff6201406b87d904c2277c5919489175109861b983e084970aa457794a883ef05240e5815d0e1a1c1451585fb0b0a1bfc00f8ccd04c2001c09581f705ee0bcc28e962702a22c942ab873f10620034b6192ad0f420a1a0fbc15d0292007c2fd812b03961c343828a2b0b0a1bfc3858ccd063a097412b800706e60cd4bc182a70552539400a800d0b4e1b14a5481fb0106119c46c806f2cfe1d341c98ad307c21f4c8fe81f707fa2b7c25b8c5c83ef001c1b98071239e313a0d9c2f50365072e12e81cb029214c43c78a2a839705742fd86e90b0a007c125825d04c2095c575874b199a2bcc09581f70e1e173c25684670cba15dc34a81cb054e0aa42f7851d002a1c648e88785086610d48aa88430e4d1a562c2800f078a042c34a85ef108a1572256c00729520a1c13a939d28fe0aa421388ae83ef14dc384850902922bcc12e8aeb0256007c666815d0bf6098412b8007050e197447784590d2a12b47bc83c506520a9ca7281f715f21d7c07a8c2314f123be2bb89270f42003441846958dd216142ab84590e9a461c4778694967736a46cd82d71be12be671180dd1d3d2bce0ae8aac95df33341e382a9284a1c648e84aeb84ba052412b936a8ee7333437345958066023c89b87730ee21e5c3d390830b2a0842574c6bf2c0521a6003886914212b962a9960106e12b8e9158b5c95bf191c1b984cb096a2b7c1c68abd003e2b445e34adf896a191c1b9801f188a2b445dd4adb89825032569cad915a6496a56cc4c1098601c2569cad315ae567c2658bf495af2b049074ad380e22fccacf8ac095a314a48584acb89a214c43c1889892fb001c4be815b14b92b260038c67178a4cdc62e4ac1899612dc5fe4abd896a31aa55ccf5b1e220afc7ef4ab784de4ed255acd951b4d0cbeb82815b065d2ace7f39063046239f2558c8512b0d2abe35985fa954f0104626849287a715d4553415b82b60f4c556c00702ed2aae29895289553440c2ec838a954f14c44168a2a954b1ba49594aa38bba521caf68a069543166ca454a9f8dd2042c1e2833122220c54b0f90bc95335ac4244478381f21e0a54ac3c30e8247ea548c5bb0bce07243034a8d8c820882545c5d51242246c1344a7f8bb60a42460d021118240b253bc3972399291e1108137112d29162ef87050e0207fc0208492946740b47d7826f1fa928c61b48954945f176c4c84a258b8a44fa511c4850906176c22d8290937f3f6481e82311cd906c60d889be943721d48554a0f8c4a1aea506c5d50d752806372848493c35ac424049d98b7e10dc2f295a6939b001c1b98bf3180a303c60884dd17cd26e660086d317f5266e85a94cc8feb21bc3fa4225a1161b4ca974045844a01124ccc225279112ee11284ba932b08949c04993844a5d4a4c8c2252251263e11290888a2b089428a4333844a0cca436c22510d90c3e112830e831f089499d407b831e01ea281c2250a050eae1d5807a916322c403d41b5836a01ea41fc83f00f518fe112863e854b) (ReplayFast.packedGroup 6 0x1ceca81814d06de0dac245809700a601b239dc1470e7605ec128804709a2114c875892b11f21d22495c251029a08bc55b473b84a2011c0c1848b012e1cec36f859d125601b255bc251008e134422990eb11f2334a532ca6504a207941f9c3f3051529960f284d108a643ac6818d0d049e5b74b2a8933126233c45328d130aaa154c2a884d509ae142c286850f0a86140465d8cf30f6a32f4b29834905560bd40bd8cb7156e329a532c4d108a643ac26a84d71ac633bc64e87491ace0aac17a843b19fe07245324d139a1a07941278197001641342ce82312ee205ea678c93309aa135c1568cf119de33cc118817a9a1b134426b94c52299340e372825299ef33dc6aa8231196533d6b58824e99c3331411c8d6888a7114c2688ce12d62093c886804f0bc2135426b86d92222580407d80c499c3114cb588453009e1344950855509ae03ec4314c9f89a205ec57c842519c117fe2ff8c9e8c2f33d46a98617196533d6286850f062e340c686872519fa33d46578d13194d33f669e8cfd1a270cf41728b5e9a1b359467a8cc49a0732c467a8d4899f332ac68e82391a5133de117822d198133d601a846f11061a2a673c0b10049333e6b287251aa5310e65987251989114e6218ce519ce010422988f904ae333a229cce508a610d426a84d70a8633d40d480eb048a05ec46e82ad19d233cc30b8cee99eb3394229914c999f346466782cf1a6133ce6508cc5058632ba677ccd91ad20b0c69f4ce99aca33541618d3c99cf1404285844e99cb134426b94c49887134426b94c50a161404621844e8c2f023c30b4c4388a615542a186f1acaa0562229c50b0a02051c3788eeb04a25aa422946f18a1614042278c430a0221fc378825b0306011c26b80b1004a52fca848ccf1a3a0b5469846f1aa7a05343784c438306135c2808c4319ca011c89a891b0baa52fc3704ce59886154428585430a021224a5286e500825672671c17b19c332ac1168d1c988715542a88543017a1224075886300961554902886297c32f841168c4293ff1acc3548ce1006a3f4c4ff8fd699c300d4116902913fe409266fc3f71cbe0b24661c2cf1c491aae355938d20220ad480f4cb99a06337c1148cac991b3234114822d1df5323678782331de53216005811c9907164c073859693ff11ac4ec49e189822a024d3c15d0eb25caa1aed4a513c101163ac89a707e20d741fc8b4f02ba23cc31b8143281e27fc022972b08fa25bc2eb960298fb1a8c7eb8c6f205131ee4ff896698df089c7b7435d87f20fc45a783f70e850d6e1ae835b228527fe23f972a934f0fe41f882648dc302cc01240c78dc2269c06389fe98db3b243518ec497c32f8473b4c0d8d4a1a8c6064c65a0b208c473b4a6b94d63792631ce071bee08bc6e54a9992122e6454c4c5f84ea11141434c519a262e4a626d0970101300e48a855c80db143c28584d700d92ee65dc976089df5164bac823509dd265e6d1822f1b6113be4cb9458897312e4601419b8bb6012c0cd4023aeee008c11684ee98873d5472682331fc530d6800907b044e3e72606ce9b20f608cc7ce4c039c1e38341138e1489df089c71b427b89de09ea5fdc22f1cfd2f8672682271c61086e484890f22e2086a011c0231ca926264c4975e97ab065c0cc800d22892ee65dc822f044e3e525dccf59046a3fe25ccc11d001653aa452c0972ee11d9e92b95eb07511bc60a1931915f1184634284d10a5e5244aca86f1114a184487d457dad120f7a039c0ff074e0f7c86f87cf0fa614fc8e291fd00e615f22b6c56d0ecd276635189d88b2b08a42ca4aa784ae2a9a5cbc229267114162888504836b02f40da432f87e20cba469c00f11a516862ce85a08a070d942814b919b820992130c0df04c12dfe0e39726876f14941db466d873219b2518c6c514610ace0c382b2932b265412241e383c64b9a5bcd2c904cd2d4e47980ea969f4cbc13142f985f24c5244fc1890d7e16da44ac185112920ce007883282bf0e140af4893816e227a440d57d1125144e289888096930e6c38b832901ea0dd4910426d9e9e09b2571cae304c516c622b917b0b6d168e2d181830b620e2c79642db87060b6a2afc3a70abd2cf658280c717412be60bd8d1d045e34a2579cecd01be3742577c1c31b7d2bae13e82771b6d2ba69978ae38d6e09aa2afc8870652157a568cad12eb52b7e34e8ec11dca3b3c35886b71dd23b9c328822b1d52079c0ea8adf2d663ad256fcd8b045e360a56dc26911ae4cba087c0ff021d2b468ce8cc280db01b40124a01a21a44d45004ac3817a0e342424a6b9bda08bc6e24a699e1a4e1c7f54a459efa29147aa82351fd12916113822f1f0528c61b29718941b337468e82351a51282e677817b1aaa08ac67449df97ee12f45f549ad9cbe0374766497d80b6087a45ac8891169236648482150a16258245ac2611b090d561aa81ed07161aea444c0df2f312166444972301050ea622c866110b10d562ed8a0c861b1b4447c891f2d6201041d4969d23fe0c340de8f2106aa263c34e862508ce22d2186c6d1123e5ac41d4969d2dae47fc18682b511b206f4807900b06aa263c34e862508ce5a6c80648d9ad3a5b5c47c80411b9d22d678f8d972d363c722d7cd3f056a33621d4c5af11f2002c1d4484986420ca498d8b332e1a2da22d7c647061a255c36885af0da2)) (q (ReplayFast.packedGroup 6 0x370c7d081ed12622f547e982e12d5d07b612b8dc32d6251442e481bd03da10ec7e9426f861a26fcb5881b11cd239247108e6512ca0b0c1678e5d0b1a0d2412b850d1cc635c4720826f1ee6399c293c1ed1261143617a81d717a90d361f6800707e203cc1a681310292054453f8a2f294a0c3437296b10e4218e402081bd0a4e1aac0f6850d220633a42328d2d09ba1b3c2f285be8a4f03cc0038349154a1d721a6d72b07da03cc098814d029205441a685271256046402a89670bb2092c1a991d124f222e4716869501c24adc6d248b985ae22e2495c3ed01e604c40a68151069a247e0a4834f0495149e003850d8b0a1d721a6d72b069a175c5a989670c7632e21f6c3ed2e2910ee21d850c8073400c7ae80391e2624ac4998ff3123e0b24293492ba00600e40a48f1280735ac47fe82cf05863fa47f082571b9a247c4988bd51ffe0b8417a80391f4e1f742f381c90f3a4f2a48fc1e51fa908ae72d822b1d3916fe21d85bf2cb23ea21a6c5512bda0d34ae3483783ae55ea02ac05502f51fae607970d180908961a5834f04491c8e31b872284c7098cb8f826c85730ae46d58db5057a369a15cc2b91bc60b4c6f042b985720b046fe438f871e0b2415b9006871f0e3c80944db8306061c13241c18382136a3ddc37d0a5220dcaa486c90ffe5b3c8fe96d28f470cc40d787bb05121d723cfc33122751dde2bb8a1c8edb001c1b98b952e1a2e2a3a4c70b0e1a550435d473b8ae25712378c07525a1198ea85919a895f30d4257822f046a3d7a327ca670982298a324d765132e08d41138dcc8c2f037c06e8d7b046a35b2304d50b21e517fe64193028b7b11ac7424491870212422d7cd73045a3712293c5270b5e3fa411c8e4c8b5f08b45fd452798ca3f8a0e0c5271f8a07047004527839e2bba26dc5271f2511ae23580e11be911ae070846b1bfa367426d89f28a4f3d340e48dac895f3fd461a429d97c25c5a14dca5d096a074492b8a58841315849b34207a4223caa0e8d77514b9071e07a9250836f0534014419f863a210c0859374832f071c0e88da082fb05bc3db897a80534b04559858d005205f4a0f9655032e39341178e76832f08c411c8fe282fb00a42c692c102fa065c1188fa303aa06642cd90d901b63afa0cbce4303aa0664839819682fb00a40cf802f07f616ec960817d0bce015c9da80a92d5e0b840db8e4d045e18c413782071cee39e4331829b1cdd06de014819f095e49ea0cfc58d2582067c11882391fca33d47f1419f8b1a4b0473d8e4d19ea08bc63240a98f461fe43cf87df087656fc3278a90805316349608fe91cfe05fc116808f20b2595467a941f20c210ec01483fb0b7e06dc83596dd0da207547998fb900ae067c3cf80a90fbe03c47d4419f80ae179c0bf96af053e0b84104819f20820a6e14d829d24a906de116905919ea41842df86c90b5e24cc0cc81971e66149c2cd800900722f543ee82e10f3a5abc0db8fb88b5f10ec0de81d51f7214362f38609095f20443ef80ad2b7d12461c395ca85c70b8ca83448b9966328c15c8cae89130e0c1ba8bb6888b32ac68e823319b90f563f58490871301dc5264317a8ce5b0422242e580b600920d4c3732cb901b603682512d5201b40a684d100da09440d4845321d615442a1814705ca0c5c117817b090254f218bc06d028e06a45328d4b193a044466c42e594ca3562036c45309a243ac0d4806d0aa2150c24489f30c9232ec2348cc080db01b40d4c2530a1a14045328921069a1c3a036c4d109ae531403682e509a2114c875831704a206a448d8cd30b3a08bc975817a862f4534036c2e500da2994268845321d6135426b850d0a1e093c0a69653213e0aac0bd83190462075465d8ca1123e136c66242e580da134422990eb19ca5b5c3a441a992ae0942036ca650352352c69f806d049e16bc15b86d11ad101b60d48d3f0a8601b42aa8d5505ca05ec0ac8a651a9608f436882b719c10b966aa8d3f14ca352c66084d108a643ac6b185510a8612242aa85530a16080c67b833d06de05741c483d51abe014c324849d175a2eec21b84af1ace1ae45df41a98aa2150c268845321d601b42448a650aaa154c0d481d5091605ec172836f19ee0c5cabd85bd0bfe354c69e82b11a9117fe0ea957b091605ec532803508de1db46a28a251a6d16f6268845321d617fa18bc48b02f607548a682e5849e24ccb6e823119e506a637881490b7a15442a184d108a643ac03684890aaa154c172823d02f60dbc0d483170bff32ec6598caf18860cf4a9143178aa6155411e836f02f614342878a65062e15442a184d108a643ac24485ff0c2e354c67e8d488c2f14342878317006a11bc3b69767170117fe2a98555047a0dbc268845321d629940bd86170bfe10e466742e58de214342878a65062e15442a184d108a643ac03684890e7624ac55b86d105ca1ddc11c8a25856e356a3bbc4d108a643ac65d8c43170210145bb45bd8de229940f385bc8edb023c86b87710eee1e9c3b68f7b144a0cf43928d408b7b55ec43f85bc8de3150c03685550de201b42a8854309a2114c875848916e6093c8a64b7394ca1434287831712422dcc07a8cd096e70c8465380f509a2114c8758cd519ae3224237843b16e5329e07a8ca0956f32c411c8d44925734dc11c8cae8e7733ec11c8ca680db060c2aa8553008e) (q (ReplayFast.packedGroup 6 0x3f4287851902d214342ae82a923a2121422e8589112e2b2c20883292abe0a341a691910a4a03d4b218c50869b308c21d42a984ea0a1c7c0844d008646a2146c0710256161c2ae91d108ba162455e8acb2c22313a06dc0070eba05e40a8812b06e605bc1c987410e8a317c56984a301b601c4b238abc81b7001c3ae8179007204ac0b7814d01e603ac0a8874518be121c3228551090a119c42b81490dd2161c08389a50526093c0de83d12d9e0aa4503834d01b60a3435185c11d362e5c80040db9d2a3bb406d8e06869b1a943508e9701c23822154c107134a0d340f885c90846003415382a909ea1a84bc445c9837a167c2dc91a105521a943508e971f362e5c55c434d915a0d34153859f001a108a1e8c0f3049e0a4c07580070eba1ba408387050e060f440fe8a07212e2b120bcc16702f11436003875d0aae1cfc48c849b01d609d405e911c87d327cc9428bf682f314340bc8007007203cc0758151029a0fa456c925717ea132c5f943e9800e14341f445bf974e304c99b8c068b132b5c56080708a4f14a48ca890718111436003875d007203cc075812b0dd2161c00785750a6242ac2868149029a28ac00886d70e9a155c422842d090e09d2286c7411649004629885f7002105e6003875d00720dcc0bc850d06520f84003832918e2149407a86e90fa647f41fe93170ebe05240e38077150230dc1988537153e3344926450d800e01c401c80f3065203ac1b98151029a0f8400383730fa218348d29285179a4d044f9843b896e495c56443ed80ea01dc53c9111185905e60a68151007203cc07583ed24ae4da40bc43ed800e0fa67bc814d029205443ae803901e604acb0f80eb0dd2161c1f683e90e9a40fc1ff82ad0db210ec24284870aa214743869769115910ee003827487d303ac00383e887db001c59283e9a23a09d21dec55515c90cfeade801e807300e400f40998a520262186c6f70b6d0b0e81782c3201102a617096b104ae0bcc2868163061a08c4a288fa11fa6370c0e480a8861b39049e18e671cca35c4054c0570152482a0b1d6b102c507b60f69405067e08c4186433f9fb20b0c7e441639cd2376c5198162861b397473682c31c41056e0ad819c831706740c58e2f05860ef2183c4f501c233ca180c27d04ee2bac0708e3e85835b8c58f977317490ade5d189fd1815062e0c58e2f0582067215ac1f105150aa615482b520a20afc7a142b585ae0b0479442a99f3e3c041618f76851b1a943518f9c84570dcc8c4414186ea4662083c7010e1605240838141056a22b2083c14d0282041c2938921061a2564355410787e205040078107155e173c359896f12e2161438580f32e561c043738157826215dc44841078e02055c0838141115a0aa4125415787e205047178b790d721c040ce82b7051a4b02083c15707e20504003822b0d720aa438086e7020e03cc3ae871d04490aa635c83f1051b07cc146422b8e16050438092a282830fc40a0419d867e08ac11482372005056e166815a833313048e789f2828305042c287090dfa066400f80eb06021d1415482550e7e0672180c2a90332007c3858141155a0c1c8b18300860f3e143c0885286031c04b6781410332007c154825501d61d3c153800d052618a4b18800707d10aa60a08199003e0c041838ccd0e9e1614380814d0876162415486c507da16343d045898282066400f870b0dfa003c2c487190e821c6c41894b70e5e0054524458982820c04003928302ed10fe0038ba5181e4cdc602430781d25e0c1838831280110ee38481492d9e4e5c0a680eb000e48241f4c485050d0c060cc801f199a03ac0a085850e7e0c040a68151144e2de2180c19904b6050439f874501d6007c37e87090b0a06760ce8aac83ef0fa4886419d999a04ac4bd851d2c4e05448848abf087e12120ccc1410e9e00e20adc2cf077905060038589155e1c040038141069e007c3ae870b0c3218940cc81f682831c2c0a08aaf0e02001c0ad80e722c6054c5bc804b1e6e53cc07d415b833a056c1e68301202905060ce87010e1605045188995199a10ec2e4419d8b7e06741a78ccd1462161c09585c98c8a393a2dfc0070b131ae43ae419d955e06740a68b78833b1c2c003887f0b12007c12d897b0eba18940ce935500120034a7f858d82d622d22c4c5d5000e4fb40cc41f796f2054c0fb44f5956a36546f182d71b3107de0fb92fa88770f340ad8ced1a8e0b346b04307860e5e0a1f6c74d28021bba1f4c62921d50f6601a85c508de438215ac24f07b23c5c12782b487b3093c15a824f203e093ca0e426f861a09bc2c641f787b24d12083c1f7020e34d21abd1092c4d0d3679f82a911590cbe0a7821485ef025c2c589152e7500e61f6834d00720cbc1ab803907da052417b435780720d341f6835701e6247c4b1435780720d341f683e925460cbe4b1834f07e203ca15ac32f059e0ad4808432f9e460adc78a426f937e0b3ca02403987e203cc1f6834d029a052418681512d6213d401c8357026209bc18696b109ea2a6419789930b0e1b3c46d426f81e60fb41a6814d02920c340a896b109ea00e41a781eda07a3c84161900e807303ccb58830d031626fc13781b10b1200e4a0c82cf0692406c12b850d1bb628cc293816283635ac4a28830d137e06c4118840b1e161f7416182cf0f3a3f242c682570a1a) (ReplayFast.packedGroup 6 0x9c01c810701fa00440a680f30a6244ec36a80eb0536042c3768587215601ac268869d000e0aa43c196e7010610cc68492b90bc61e8c18c822504165b741c9823f133a5e4c51c83890de25bfc1078717135221da154c53122761b54079829b096a13045dd8c4717de51dc622429b8dda527c2c3810b215615d429884d101d604ac007890b0c2256542db845f0aba5c6414d8327001a25a415682892bd10a6e0a99299282d004606d803901fa041c003814102b603cc075853122761bb42c3810b215615d426880270256003c0a4814d0022082c1128289047e2a6c28290bd001a0c9c13788652e165e4a137c007058209541158c6909563152115c007095208aa12ad78717e508ae003837328a628fcac48a72844b03ac35d406b802a01aca24420b9ef246041448a0e81fb056c0a08027000e036c01c80fd087e082c5a38007087e082c63980f306e6089448580d918b90896003843f041631cc5e6839b18e21c4c1b986752366553427f84f70d920fb4576420b800e06dc63f8b4917ad06de0038373295e5a420bcc37311cd03f60ad80f301d6036c0a086ed0216009c0958587020e05440a4814d02f206dc18a8ccd0552099cb6b913b2ed203f407a8a692696388c7998f31011e18c41ec40fd8072036c0a086ed021606dc18a815b01e605e40a680eb0b0e04acb13831902a2333415482672dae13cc083913b00ca009c1b980fd12164da42638c3317ca290c5d841b782f20534013816b135905e60a4815b01e6009c06d803906e60a240bc8393034206a407a820909c201bc8e341a98a52302c6048a5b2a920c4c03a92350ffd0686b2291cf0a72159463c945314f505e60ad80f3049e00e4144814902821bb408580270b0e0dcc18a83192c4e3334032956329fe1c0c29b8d0f16765bfc9fc8adc82b70504376810b004e04ac01c8587020e007c1df961902a205240a6826f0351050606d814102b6305c5b881791aba302a0bcc0db0282056c5b880071822305c01c8027036e1eec5d5415b8072036c013814106e605e40d08529036e0d840ad8ac6836f15d429884d10b0e041c00f863f2cae05340d4d1bb0d6e00a20d0c039004e0504083800702f215d42988b6b243e2e9400f863f0202303c2688587163e595c1da9707064a210452e87c105e206840fc86b7036d05e600383730fd605e45b79475181105e61b9970d16d214a46244141804e036c01c810702f2001c0a08c7f173606a4a3a8c788353001c63f852906e6131caba8c3f01de1304b394141820e001c1b981a9172a04041059615295e2f644648c730a6208ac3e787d10f7e1f1c8d2909302821b6c29d92468417001c0d48b950202007c10595bd0fa21f4c8d291fd144230e40a480072d9e45dc364949d18a9082e0038b951aba31ca0d4c3730aca5794b2288050fb20cfc581417986e605e43899691035215942949645120e1b245558afa83531c4c003837322361db4298820b16ba58541ed91b303521f443e986db09fe03bc8d291fd0e1e2884a0b86c916ea54dc2068b7c84171c4c095800f000e0dcc00f859116fa21545c280d915f905e62c3800706e605e49ac8b93003e04041d086e32e4a518c61b91f10f9e1f4c29b87110f7e47148fe820b05e21ce41db829718e213442ba863f000e2d44112827302921b320bcc37317e205e49fc8b8e82f30dcc5f88531098212d42638b81170e34545bb402781b6009c194931b16661c4c003837310920c845b5852902b7241c3648aaa804f041c01c80db000e009c1df815b0dda09540798329061a0a6c27994f302f212d44dc890b116d0d86a8b871717510a6e083803901b6009c1df815b0dda0954079824f032a03ac085812b0b0e003c36487032bda05e414d851c869b425c04143278aea042c4858611273210bc558430d81e6093c07586ed021604ac2c3800f087e42ac14dc14900221aea12ac0f3048a093c075825506520cac21f8a5b01ea138212ac5310aea527c4b4911882b7009c1df80f301d600e40ad828904aa0544195800706520a6a166c007276d065e0e281cd032d056e01383bf02b613443b986c901b605e61b98329087e149c8ca92331745056e01383bf01b605340ad416d8a6e59fc045415b81e603ac13386450256161c0a8855d14620d841f740278dda042c09580390b0e003c083831506320524b13806502a205340bc801f2c320a841a9826f02b62de402a91030aba027c012802702da0a34a0b80510e9613cc044428d8f0a2aa20b6c6ed021658645bc86a900aa0c541a982a1259a003c08386f704020ecc68b80bb2d461c0c08c82cf059a387c77f8f0302da3bf20adc0070dda042c01c85870d6e1ac41458b2502b6077cb438703065214742a8849b040d09be96686ed2c320c64272913b0a020a3413781d505150a3600791030dca176c186417981e605e4127828c82f3161c06d812b0dda042c18a83192c4e054466682a901e603ac0a680650072099c14490d911ca53fc8fa961f121605e445b84c7064e23ba154ca3123f50a3607980eb0216589c06d86ed063200e4083828d275e1aea146c6ed02160c5466681512c4e04ac2c386f7051a18f434d88af22150a3607980eb141d05e619489cc81fb5b0c06996972181036e3a7803982f2001c3ae86e90b0e003c0838373025600e407980eb02a2053442b80db0a12)))) (q (q (ReplayFast.packedGroup 6 0xe9461f4207800e1ae413d8759051606f434e8649087a182c40987ed0e9e0e1c10383e10fa2469410780df15bd083e003858702d6059c5dc851d02da019c59293570e22123499984cd10562bec6194179800e5804337813902f1081e003858704f6192421e80df09de059c0b68be51aba2d8a0f6cc0f098e2faa0b1c757000e09b4652826b0e9e1d6435886b9051607b415a833102c6395c15c820b040e151c2a9886d01be2622105c5490aaa04c410d4207800e0ae41358ca50296236c070848a82c72424518866f2c02254c0988fef0aba15dc10381770416006c00696c32ee24ab42ce842102c60e041c389de82c7001c23581631d19082e00389530cde0a2c0c382ab12e6167c009800b013a445409a8fb7231612b425283810b79081e00380e7264625ca0f6c00704d6242465285930b2e28c409e814b2ce2249c89d41c5800e07b2028c1c50c4a0fcc312888b000e099404b805083db099404b8118838b001c31281c511161d0a0e2c6251262001c35c826c810f00fc04341c18a6203ea0cbc197038a0704a168da88383073c41241bb9bda37a42378d72836f00f404982e483635b6c8a941a98d06212c85141a18a2217dc416419da8fa40a20cccaed2c260f7a0c5c507255d05e64a6809712e5058e71982d71c49056e35f94b72c3904e600d89090436197c09c855c82a718ec1484151800e164a043c531010d05361ab851c828b05146ff843d20fd051621c81448293061c2d141418b16300a08ccd2b141a25b2083c2391ae104161178f0a81fb51ec35288ba81e740ac81e822f1fb103ae7088ebd045a3b3a06dc57724e502ee35986a92a2202ea062c08326320112054d02110f6398a041c15d008a269c04196b111ae1b940de80a912de2e641fc815d000e4ca466f89ff1ed902a6022815d294a003446b8007055a0aac1dd866317320572041c6d10d7e47fcb588e2a80ab12dc0384045808a0574054815d00aa18ec4d3857707f2001c126808281530d944874083a7e611144aa405587f2001c132826d012e0574028ca0d1a560cba003c3f1000d00e636a96ce804f0104a52401f8a622a4a008c2230d321f6a003caad0072004401383350e0a007c079800706920d2c02886b703ca05340a4818a80a3007c079800706920044382814d0292092c0b582571169001e00f80f30022009c19a81bd0e0a041c0a88149029a001c02a805116f2501412b96b103ae058c4df81b11ae2399472089511ccd0146095802700221bfc386801f01e605443828149029a001c02a83bd0b0e00e419a808306a603142d3859f001e041c3549103051a02a40289097131e223c1d480d3023222e434a40c5801e0aac3db801b001a2c9444c4051801e07ec8c58051018a260c4c7913303750316095858722060ea493c886f257102a60078257294a22d41aa800900160ea4069408386e2092c1b4855704ae5ac40eb81ed1a02120c1c540558b0e0d3c0629656800f05340a48151003e03cc00880270e0a0cd42c381f103ca001c1a783072cad001e0418011004e0cd40ee81e503e200e4358801f0d6e05340a4815101e60154382870d0dfe04ac2c38007077a067471a818b14060d4c18080a926ca1254b7a40a9895a5d5c36984c116a1020e0088027066a07740f281f100721ac400f86b7029a054407980550e0a1c343a7812b001e041c00384870ece242422e96c3033a38d45018acf040e0c0403286d315f62d32035c90912c249c2032cb2d16022c8ca6e8b58803f004401380390e9e0cd4075801f05120f24032870d0dfe161c26b81052d8604cc926874880cb007c01382a7029200e4008874f066a0a2402a8705049609140eb83c91e0e0b0c07a8b0d056d015600887051555009e01380390022015403587050e9e1bfc386810b02560c742c38083155605240a8814d01520e4cb138b250a3a3334679831b00ca4364069859b001638e488c80e109e902a605483730342036a054c007058202a421f80750afa08ac07a8c72810700e4008805500d61c143a786ff0e1a020c079831d000e0dcc0a080fd058202a421f80750afa03d46398c710e26514a0a0c10b0b0e003cb6780f92156054c19340fd80720154079890b004e0044035874f0dfe1c34085812b063a161c07e83932c4e0544592851d0aa2333418d868921b103f61b9819901b706a40bc8a9d0411009e008806b0e1a1bfc01c874f00aa03cc08585870aa653d4ae6802704b6093c88c800d00825a5c2c6831a804f004403586ff0e1a00e43a78055020e1c14041831d004e0524b67810b0b0e154cae680f3000e0dcc06d890b249a02240b580fd0582130445b93f913e503f60e088ef098e02a206dc0eb0216587c0a6826700a65a5418d40278aae00e4008805500d61c143a786ff010603cc075810b02560c74003816f072605240a696cf04ce1ac424f911d095a17ec0138075041209ba013c00706e6009c1668a6f258a29b2041c0f3047e09140418a3101b5020e0798245047e042c095808302de0bcc06dc1490495020e32295f30b4a43640b580828153001c53c81b71501020e0858587063605442da406b8662004202ac0110662200400f8011020e0a2c38286ff0e1a01541a7894510d101560a6814902a2007c03586e500aa092c1a98d1680d7258c05481ec804f2a2453e933714a500460ad80db0282) (ReplayFast.packedGroup 6 0x3ad218cc0071b790c560038e608627001c6e9430f800e3b92186c0071c290c1e003836e8603001c1b342fb800e3fb2178c0071d810b3e0038fa4855b001c7f84287800e3f8a110c0071f9905560038dc6820b001c6c540f3800e3792062c00720a5020e003815d0152020c09880c507ee0f9c9f280f302960414879854d05e2012cb588155027203ea10ec7590a6e0a1a0aac6d12865041602580e701f6140c31f40f3800e04c4b5881590c1215dc2ba96d7117e27cc05680f3058e0b2471440f3800e330c0aa40c5800e05744d388d70eee5292041c00704d2020c1f396e08153001c0ae80c507f203cc08283f702e20f9c110821d01521d4c9d5422184ba088210ec00702ba269c46b86871281041600388c281e70874003815d018a09741fc93191236255c1fb859d1332051c08282ad01e509761c3837b17ad0316003815d018a0fe41fb821d04ba4c640a3891b12ae16744cc80f3020a0e1c156c2cf05ed0976003815d043a5ac41fb83f9070e08844d388d72a250886003826904420ab44af8492843b0fdc1fc815d008a0b9c0b140c5818a08749848759178212fc5ed421d8ea60f9c1fb83f905f6001c0ae837b04ba0ab410e829711821f2ca4642fba612269a062c0c505f605c4003815d139e0dec1fc83f704420ab424988f90b3e257c07994ab05ee0b3c08242fb818a09760ae83f902c503160628171139d03160ae837b02e20bec0ae83f907ee031435482e72632097217dc9a702ba15dc4b783f907ee031417385db11ae5ac4b0186aa84bb001cbbc825d2efd041600381051e310bde0039012820b04147904107820e376a178c00719f10ab611088f9000e0e3c0aa4221800e002c0068047009609a411085ad055a4f02173c00705c602ec2cb42e58cf201c216cc45d0f790b5e22c9598859b001c25380df09710b0e16382c51e0208bc77942b5825e5772154c4310a3a01a42fe42a7800e56ac43141a78bce1e5c3b181a724bd0a7e53a8a808537001c02d962924e209a2149c0071f1e41e49a88dfa84df001c6fd8d750c5e434a11fc71d0c8508ae1e188968393001cbaa41b78066497a01bc007204e0fe400381b7006e37e20dbc007039209ba01bc00704563b9c149803703e206da01bc007006e08fc83d4293800e00dc83d81e7047f1ac4149422b800e08ac0e4c1c9053e001c82c8251054d0726003803720f60724357914e8393001c14d8df905523e3401b907b27463fcc11f8fc120ee072414fd715000e00dc358907a8393001c0e4893b0f261e74864829f2eda3b9a154c1e505690a6e003803720f61ac4003971504a23e3414981f10535099e0968024847f001c01b907b279e37e42fc80e101be3a2477390d903ba099a01bc2cd000e0aa46fc823f006e038474483f9028e0a2c79d81e502224162154c23f2d5200da11fc007006e0b0c744823f01c2409c6fc81e7055108fe003823f0587001c01b8251204d0ad6145825085530104a5e4245ae760d9417b41cf809225d201bc007048a3e3433981cf1bf2016c15482c3059a0fe4a7781f1056e0ad479d9077211a00dc2e085e524be1e6c3fc8607086a10dc042804320e90b3600390268587001c8138007037a3e3415b907703863f049ef917305f60bd4927826b01125cc47b595f2856f0fe435c82928553001c12281cf1bf206de82c800700b63e3482482cb001e3cec01f80e7043e06dc13541cf800e09147c69027039e0aa43c0870b1f8241642f582b70b7217342e5907520fa412416586bf1e76207c40184ed26010ade003914705ce41ba154c0070ce641dc84685c107c5073e00381cf04df038474441cf800e073c385826784ce41620e7c007204e3e34122867320ee42342e085e5039e10f430388110fbe0fe4145826f1fe609ac8548fc103ba0a6e14d905884df001c1fc90771aaa355c04e866b0dbe5c54484859d0b5a0194b5a813710da1b6426c84eb1f5241d2122c007048a409a133c007022209ba122c00705523b9c12282411fe6454c3d687cd04f218cc1338df9091e425483b82b70d3a1a0485785eb1f810ade00382671bf2091415482411fe63b9c8a987ad0f9a425412d907685530fe400382671bf20ad40039059048a0a9e7c6829b859609be0a38f3a84cf01bc0038ee701be37e212dc1f504af0fe4149424f87f20a2a125c43506850916003823f9dce08ae06e8e88844b174444f420ba1da4a840c5912e82ab001c81540bb800e02ec3688b4f0c76175c1c5844527e615dc484820b11b6036c35e84ed171902ee00380bb0da20934b9588f3281e050c23b863702a9081e00384d50286061c31d85b68177001c36885d7049a503c0a1822b0716089423e85a70b561be438180bb24f2081a05dc5ab0b4e53b405d422b8c6e18e40aa4225800e1b441268143281e175c1c5847702aa1af4107c00f0b6d081e4288b8c83db5d7432784c714d905e63ac874f099e1d5c3a794210eb21d3c0c0817914322f7c16c8b9a82f305e44e7872b137905e65708375145105b61d2827d04ee19fc3178fa682c7001c1874065800e01940b1826500a2199c35d4065800e058c3a1800702c60c743ab874f0eb21ac435c870d0dfe0a2c15a833102ee051c0a7813f0b0e395cb67960102f209ec2578649087a081c0328b2303da46a49f04065800e161c06f84ef02d6059c5dc816d00ca)) (q (ReplayFast.packedGroup 6 0x1d3c02283412b9e01521a3c04517da274c1a0805517d62c5c1a3945686831d440228beb02e6274c3ab8be901fe2fb44db8b1685f74a6c1d8840085330dfc01b423babaa01520a6cb7702530c7c2948a2c81b3158406c41218e9e0154090812907061dda094c329078e27b2090c055024204a42b28713070620ac3b99644825330c42b080d916590486400810b0b0e1bb400780552156019c0768851019612d43b640ed9002042c2c386ed2156019c2ba81312d9e03b404d941702b2009405c962081b30e94290860321150156022805516ea2f9c06c8c392d8e1c4c61b4055808a2f9c06c8c3916520e9402a8bb30f3627a41df83290f46031419880892e160d4a06cc045186e2ca402a8bb30e3a2f9c098874f070601c406c89e90746477c094853f16ea32a41e08c1d096e0da42bb91d10ed90366022874f17ce01c461b838300aa2ecc38e8131078616b419483e10fa2183494284c3185a307426885750a62441c68b918680ab30dc0228be706f201544f4812523be2ca202ac04501b230e45f38c3700aa2dd43a7807105320e5418f83790e2a1e1c66d87cf0fa214ec3e387b9234a464c39695690682244c9a086c90c8e080c6168c1d23ce02f4077970304d501560228be7186e0de406c8c390b0a247408583c50dea0ca499b8c2d09a21d3c29890ab00e205341f094010fa246949a08c1d1d6e211421680550ed903660228be70e2e0e6c09089e902562ca41ba8b49065230b491085750a6203bc0ac80d90369048602293d717cd036602280a717ce0e6c19b89372bb208141bb894d13d21f4409080d905f61ebc339876d02d608ecadd8c370ca630723cdcc390f361e8e1c18c368f4302dc673479baf2e2ca202ac4b500a91e5e02297148f0756444cf4777808a15941a396448ee70e94593476d8ee630943b6817313c91db60228be30ee630943a88c2b0eae309c61480ff074e1db40af8baf02621ddc077867118311dde0228be30ee6309461487510abe30aa3b9c04517c65a14614476d808a4f5c5f147678256161c941943910ad1d7e36286bd0b451d6e136899904c91d661f582e283831c640a881c111a51d4e2bb81588dc304ac44b46918262123212ac04504aa1304520457987065552266c75102ef01140bb448f808a5d321fcc04517460df460443f7808a210a1e3c3a7078d0f9e1c08ae0878f15e41ef4335808a0cd2116c04527c5087608e97710eb601920cec4ef091e12ba0bac2d7220256ea0aec00f0026002c991849e810715640ac4047878e0116023804507ee0fe4041815c82e31674b1740bb80762762041c2e30396051c05d826c808f011c0ae8175226a020a023c3e7008d02a61168fd6808f011c0ba80a8808f06740ae891b0b3a011c4528300808f1d640ae819d12ae4c6448d859f0b3a166cb5696b10ea6011c0c18175029e05c409883f902ba0874b0084cd0722474434889a50ebe01c210ec3f705421bb489d90fd0dc208723afc1312c0213341c8828123a2529a3a9c19d02ba053c2c6419d82ea020e1fc8082800f001c0ce474d800e3b8a3a4c0072a2503f600380fc8e87001ca3d4119800e04620a4c007029103ae00380ea8e77001c6714739800e1dda395c00727fd136e00384da8e43001c63e4263800e098a2ffc0070bfd1c660038c828573001c15c4711800e3232222c00708891c0e0038a0c853b001c14e46f1800e327a377c00727591b9e003873a8dcb001c8794023800e008a367c00714151b360038af88d7f001c6314649800e1922357c007131112be00384ae8d57001c52246a7800e303234cc00710b11a560038a6a8d0f001cba744a7800e129a13dc00704f51a060038ada8cff001c5744679800e2b8a338c00710c5050e00381428cdf001c545466d800e466a335c00711c112ee00384ba850b001c1424363800e0d8a331c0070d4d193e00393f487d7001c1f542e9800e0ba20c7c007031d190e0038f048c33001c41f42a5800e0a92308c00728c1182e003898a8c13001c4c3413b800e04ea303c00713091806003977e8bf7001c8b345e7800e5be22f2c0070c01178e003973e8b97001c44045c9800e523a2dec007285d16d600393c08137001c04d4269800e09a22d6c007233d16ae003967a8b47001c72b4597800e42322c9c007122d09b6003826c8b1b001c4714589800e55f2171c00705c5151e003895c8a4f001c95844ef800e13ba286c00727e51416003940e8a07001c65244f5800e34aa279c00727ed13ae003939089cb001c9c944e1800e2e42267c007252d13360038670897f001c5a744b9800e34e2256c0070d0d1296003866c8947001c8e5449f800e2062246c0070fd1122e0038e4488df001c7a5446b800e33aa21fc007196910ee0038e868867001c7df4421800e3e2a1f9c0071d050fc60038fbc87df001c82a43ed800e408a1f1c00720510f460038dfa8793001c74543bd800e416a1ddc0071f850ed60038f568767001c71943a9800e3e22135c00704d50e3e0038daa84cb001c1324389800e38921bdc0071a150dce0038f1886e3001c68e436f800e347a1b6c00720410dae0038c9686d3001c6a84159800e05621b3c00706d90d5e003836a86ab001c8034353800e37ca1a7c0071bed0d2e00390248693001c82b433f800e3eaa197c0071ecd0c9e0038d74864b001c79c431b800e) (q (ReplayFast.packedGroup 6 0x13d4132870311b501f603e80188b27094c242454789ae22620a6c5ad01ce0a141e185870aea03e429885470fea0532256c2850b560f0c09588df0e7212b42c98a4690cb1c14b67486382c6242a42cc1730d3121560858587077e4602429c4ed0e1d0866213801880231b7c00882192be521260b1838c875f19341d7464fa3064bf41ed45bf817a4412299c533003102661918098853742b400c4067921602f42df82890c4a09a40339731053607fa033c09d017a0a24174890b0dfe15dc06980d50c9e019c56590e48b7f05ccac280d4808b01142df42c1808a0b021b0c04506c10fa602283e889230114248419f808a067a0e8c04503a1210e0228b3c8f6701143d94295808a0a52327c0450c9d06060228180908301144d5483f808a5b7a418c0452e8d20b6022970490570114a7947a9808a1ea2412c0452a2d207e02293d4903301149f344f3808a13ca40ac0451221204e0228a5c9007011448647f9808a2dba3f6c04517f11fae0228a568fd301145f747df808a27523edc04516c91f5e0228bf48f9b01145f947cb808a24123e3c04517fd1f160228b1a8f8301145d047bf808a275a3dec04516cd1eee0228bfc8f5f01145d147ad808a2da23d1c04518091e6e0228c008f1f0114609478d808a303a3c3c04518111e0e0228bf68eef011452f4773808a296a3b6c04514c11d7e0228a4a8ebb01145ad46cf808a2e7a35ec04517491a66022875c879b01141e64677808a2c8a325c045160914fe0228b188a7b011451b453b808a2c7229cc045163d14360228b208a0701144ed44fd808a277227dc045136113ae02289c0879f01141e744d3808a301a262c045182912ce0228c10891301145d54445808a2ea2200c045174d0c1e0228b6a85cf0114183836705460f3a0b1c1630a9215542a7855b07ce0b9c23e865b2d62255425f42e787ce0b9c1f5d6b104d90f9e0b1813f0d6e4aac0b142e7827e058eb58840102c619fc40a84010bb2196c0b186b705d20f9c33f874f14620b9c386870510ea1acc27584450a1a1aa423c8457055204e41f38a3107d6013407d840d003210f434c82b888035ac40b1826b121220821f3c50d04da11143c2436589da1b62145c5372249058eb58847d00ca1774145836509da058a1b2c47d00ca0a2c2ee86bd0db10a2e022847d08ea012423d892706ca142c26b84d107aa1c0c3678187012e01941458025255201f49b643d589a2114c875436588ea11ec3ab855d069b01149f841638ebe1534af686d90a6245dc0b186f90699058e0b1826506ca1d621a6c04500321ce4256828b12da189413d843d069a19221e3c50311b609aa1d8c04515990ebe1c28036873719bc1324347808a0a2c11e416188a20062087c6f90dfe21d42f087188193043c29f80c9021e0584946853d0f1a13f41ea4281a2ee006211dc45904574ab400c414d8786162409b878f0455045e13484bf01db176c33440558e8a0db200cc14d022e00641408bb500aa0e5c5954055803203b43a88055022e0a045da945b187505363a780ed81da0d1c0a6805481db03b411d4347803203b41cd414d81da0532140c0ed068e0a041d7874f13dd0ebe1d7805500320a041d895e50ff6035c07682ff165e1d3c14043b181da1d3c61f428180320ebc02a8347022e27ac1408b2b183e0e8c2b184b318750ebe08b80ed0eae1d4461e434782e6006402a80ed068e0e6eb428c3e868f00640b98055022e1d3cb428c3a85ff0e8c468414d82e627ba08bc117029a05cc07689ef047703fc00c83292ba506d63258036829b1d4408bc4cb00a903b600c81170d3a03b40a6899f02e60154b42823a829b03b400c88a711520b6c5964121865a01d40394117822e1d5c0768b2a822f00640da805501da5a140908b2a81db00641d282ff02e6015429484d301da19dc19483df28d621da076c17300aa14a400c800f036a0ca41ef87cf0fa61f5c96191c523fa476491d908b0a7213ec08b80ef024226ec0768c2e8243006402a812102990bfe0da801905fe0ca41a3805509a60f1c4f5812113650d1e00c83290eae2b9c4f542ff80320bfc26283e7224227b217fc019074a211c3ec9206836b00640da817300aa0d1c1d7839b07ba4b143e787d70f8e476429484cb2476130461d84b50a7630843b682ff165a081448543af868e00640da817300aa2edcb498b06868f122400c41b580320d1c1d789c3073606d44f5875700aa14a41d841b580320e6c38b837506522d244a183dd2442279c3b687d101de14c40da91a52d9e1b244f6953728da278c3239044875f10041d78019176a03fc5db8b070e5b426c262460381ea0ca42be43af875e0062200c0190eae01541e383e7865200621a3c019068e1d5c02a83e700320d1c3ab8055138614a41cd83b1a39a27b21a3c019068e2ed44e183a701fe057c5db43478032233400c83770e2e1e0c4f54341865249f200cc04517d601141a08055003215d48f28be4803301141a0805507622fb429495490ffe47f43fe91a50c1a4a145f2853100322d8c97680ef0c9e5b3c0da86c90f890066022834100aa0d1c29495490ffa18349428be50a62240c200864f2d9e03b40da86c900322e72200c045068201541d883470a5255243fe860d250a2f943ff91fd120603bc07b80f924a22954a7984b50d921db4a4288ab10022e721a3c3470763) (ReplayFast.packedGroup 6 0x81e4678453003215542a98d23086e11920fec55107aa12020fdc437087a37220f6c451003207b421b843d1bad07b622880191bb210e48184107820e008a0e9c4e5086e01047e88f6881b70f9c48480da831707a40f3817f804605fc35f818b087208bc7fd41d18702008a0e7c28b10a652020dcc52b231e137a0d8c589054906ae13286370c7216942ce82070a0a15720d2c2650b4a167425f80bd08fa081c282916c83373f2c7669019036240720c5ce07087242020bfc43d086e38141178dc8828b05140b0416d82da1ecc14a417182c62e220b6c82703a60a52096c8450d310446298915f10a100b613f8279059d008e096802d00461ae400640238222008c0b696b104d505b6088802d049e06f40118037025a1a7448481710d6205fc11b816d04dd05fe1d980e1071d05c60de81d503d2000a0b6c6b90d62000c21d843d0292006495697308293037c070830c822300b408883e70f2d0446b58804912ea2354011864901be13ba045c0370b2e4e8c352827a8047062c04584d102da05242ec802d2e5625c44b7829108f2103420d8637003204441a1819b02e2008c31581f302fe0a3409886428047008c0cd4111811605b4b95841b0bb2062c0a481110337124c2534111811605b4b95840d0032106c2ec89710316052401680230c560442011c493004505c600c866502e2008e21e8022831717640b68152811705b40a485d9011643ac211800b009a0474088c019005a129c21e8971004659e414e81110e220e220bfc43f06f608a4235412d8f2e00b2045c5d902da022c23c817f02a604b20bfc5530a9a156c4b3412d82da022c0a4802d025a20640bf412d882204bc096851522725a1c147417fad6217ec3c2416d8d6e00b20a4c47d011700b435b972a805b00b4002808b084a134472c847d00925cac0a4816d0d6620e20b6c5d911461444215880d1551022e006802d0b9e022c016800506de0dc409f8c7a81171acc0164057812e25b4a9e402d800a1a1c049814f005a1c0c27a8056805b0014b56802c80d7152c1ae4057842a0992016d6b1001900a639f86988013443413640038006003434380050092024c0048183005243b4950936f0a5e587cb784029801a001498c80370d3a119c0b1824706260d2c19f880b044100260018687000a024c3ab81fb00b21aec132874f001220a405e400983f6001402c82650c8252c40f640058626038418a40038d621adc3ab8009049e00dc0148435034a002412780370d3a037c0708003077610cc245831b0bc63a4450f80bd0482014c40784c1095607441f8880702da28fa001c0e100060f2412882928007038402b8003084210ec016835104821e4c00282ac80af4d4450f819b098209f451f40298012093c0d580188013003434e828907ce002400c90ed0052002c02486b7006e12ec2de843d011500a687692bb24ca0192004c00d05120f9c02b817f039e014c004937b0a5e105406a961f28ba059c09a86b704d607940144009839e4a840c580090016105c06984270d0a01ac1c5826a83174a84ac791150bba01920bfc00d05120f9c0bf92a103161094a59806483174a84166818b0d5e037c06e832683173214ac7417f83721adc006828907ce00dc358800d0d3a05fc0c59788837314bc22a851128ba003420a841309a20a241f388ff11462034554800d051206e40fe870500c906e6b58828880af0c7435c800d00ae093cb5881fc80af1ae43ab86b7006e1ac434e828900ae06ae21a81ed098e12c405e857724ae29ca02bc057034b0c641a783d11d22287c407846d000a0c9c120815480af015c1dd84331d220384408848b0f2a09442d9846e80af015c070843b0006051c21082cb0649015e02b8a91101e20443ce879516fe16cc0cdc0df01c2066c0d28053061906962dd825104820a4c85483b483370fcc12883a88317037c070831b061e0c342dd90a9009252d4178417f86320f44ba18104811709bc1c740898dbe09a40cd84be810f312c34c4059827e053c04386b30b9e207c02c8c7b0b9e1acc2df405980b20dc2043c087011614dc044408b810e022c04440f18dd21a62045c05906de021c01e808b089a145c2858c4c8117021c01e8147027e11f420e87070a4e1be46264087810e01641b783710a6e021c343818b2352022a043ce590019021635083e280b3093c12c4041869610dc1f6402f84160036228874d0031000e127823d04a239540018e190122094c74a910d1d2617141fd863102fe10ec0dc8e4704e2016439a87ab0ec61f840208d79035600bc006804b0ec2389c07882d50576102474c8e7300f2452c17081a48083094421d8cbf00da0104bb58e99057a0b2416a8e731cfa389c17c80871899000e12b869d04a244340dc8e4704a63a5474985c5047a395431884690cae205c40d87a70fc20c0c6bc804100b60ac40428f7b086a000c20342b184a208f472a82531d2a18c421d94991d321c942e18655102e1e9c39a87f51c3106e61278251056239cc21d81b91d320b2416a8e7d1c4e0bd4a7e859f271506e621d957b2932389c0dc82c705ea39f2158c43b05620af415d8e7d1d3220dc71341ab849e094421d83471caa094c74a91192932167c2dc8e990e4a095c34e865505920b5415e88171cfa4e2c739879d0f4e0bd417082f31c8e06ac74747f588760cec0298e8e8e73))))) (q (q (q (ReplayFast.packedGroup 6 0x6d21a5c57502b10d1e191810121ba2c3c0d4c39f06460f7c3e780d72bce040486e9565023e48540d4834701be15f21a3c0ef0ce2130c1a0c75117850cfe10c84a08353057c589418d89960112064c4d102210266108807184320062022c33f0d3201140648099078a26ec19183c307260cfc038834107be06345ed409983520cfc0388529008a12d404c834b178d02660228347067e01c426084c701321bd4064810b0352161c10c8797069e0ddc1b88342869f03243cb804502562f6c5df838524c60dc439f9736868f0cfc03884b50982032404c8857073206a42948045068e0d3c62b91cd072e2cda1a7c33f00e2032409580450ce20ca4b42837518d64fe406680cb10a231d21a5cb4114ee31aa1a3c33f00e20114b428bda8687084428e409983520cfc0388529008a26ec04c8bdb2a9220143ec93211621026602289bb067e02621a0c33f008a026604c807086130c8c080807515d90a0e00c944505fd06a606485ab0e3a0a0c94186410b5a0a8c25284e310ae0a14022833f00e2161cb428309150a0cc43978f850756428c0d4849706821b5c364919518e90d0689d81510a02052c5474309808a0ca4064812b067e01c42c38075096a08246358c75092e3fba141c0c9067e01c44dd80450b56080c55286732d0a01141918101067e01c42948b5526420e743e78aed0f62037c141414d86121b0c1554045808a134c3c7833f00e214a40a684012a9252143ff86c923fa5b3c077925125da131c3bb89bb04fa007a022c4d9029a011219fc1730191053619f814d019205cc0388529021604dc2c3871d0dea54e43c795490ffa183494284d309a214c43b38575220e2a5a19fc859019105360a684c5019226ec0b98071068215dc3c78343067e14a4aa484c70ffe0be48fe96d309e10cfe064817300e21e3c2698521067d0d0e28f833e86831f5c0648173098201c219fd34d0a19053638e80c90b560f0c2d681370b0e1ba46258641067e13440a684ad007250e43db433f906226ea192c2190939022e04582288233047408c410f8c2e008a010c021021d0c762cc80f285cf1c7c17340fd8c8e03f218dc5af00450c66036972c80d7150403541a78386069a0d4c18703510b662bb82d88273135c09c401f8dda007a0fec54303f90ad605982b4846308c47c843178e620d8218ac67f0cf10c3e21a8422861b10d420f401988aa0062181c44d00310bfe227801885f3103400c42f588220062178c44100310b563138018859f188c00c407f80fe0062166c40f00310b2620b8018858f188400c42b18c260062156c44300310a962258018853b112400c4295888e0062149c52f00310a462158018851f10a400c42118a6e00620c7c585152905962988894824b063c30c410389461842064c4cd01920a5450a40c9852a05dc147812500de01d40818a850c52519c0644125851e0494064c0c918d50496108812502ca0a3c148959f0ce65a3c3be83fc85230e9c14880c316a90a4679e8018819303245aa428f852a3202108c211137604946ae83b7142a2aec6404211851e01dc00c829102ca04941498295142a5684108429582ca04942b49611250a1b4c07f87f3142e20d48e44293824a03d40b2897f150e157c542428f82ca0ca40b281250a4a0a4c50b80ff02361df406b82ff051d0a4e0b281250a4a01cc1498a148523059403a832d024a14941488a15142e0a4e38996d503310a460b281250a4a03fcb3b877d01ae0bfc03a832d051f01cc5ab4165898a13f4092878f250a0a3c3f74125852213f426281250f1e1c4c14a877701fe13dc87b828f0ef9049614884c50f1e1c4c0bb84fd01fe134c40a8293080220fc09293ef2846483493087890efa1b6c27b89bb0f92059449c806f0032217431487d728ce12ac3e34293852213143c7871309fa0a4c4dd86e3052b53c4286429382620a44262878f0e2605dc27e80ff09a62054433850d0772032497087c70f22211c39b867305261f5c3d48629062d0a4e2c0960510f90a46148829318ee31d44a4894b05b50a4e14993d717b62f7447888f505b50a4e0bb852d09a203fc2b881312b1a0a4c14e800f06523adc44280190962288414a877d10f2116490985192a490a7614980ff06520a7400c8a210efa47f406b87d305fe221c5aa429d853a0e0c19480ff21ba2d5214ec2932b1a0a7419484272c6a0f6c33987cf2f4a128214ec293053a12ac14a429d925e24b416d8c56852b31ac49e893f05b50a4e0bb958d01fe32041c183290526316414a922d053a03bcb6786c90c9d0a76089925100de2a1c255969e852b03fc57a8018852725ac09880ff0ae23adc4428513003215b403b8a2100461df405e80d7064e0374af3429194120a4450a8a1702ee446c4dd86ed06520e0c389886b24420f6c8d980ef0fa21f4c27f96cf234a47f4364917d144215ac00c885d13ed0a46b6a8a16851f20f4286421181fe15fc1a083a70ace31620aac02302aa0964189415580460554121831282ab008c0aa8253062505561a7838f097e055412b8327006618cc0478023037a497c3c987a722a60844082827700a60d4a146c03704d61a7c0f4834e84ff155c2ac8ec306cd09f6314801884df51048f440c98cfa032211bc2371aee03746c6423781be038470b410d821a01ec24f42298e8600da110c54f02b1082e2c286f30a39) (ReplayFast.packedGroup 6 0x14c049962902b602fc0b18860871f1d5c3cb4389807a5a6400980be831707a40f3818b02c10dbe147801886cf1a743cb4351870e0e043cd421d812e5dc42ce891b012e1e5c32f8909129a04c40a78927043a036c9ae80be868f0cdc30443418a121464181431f897a131c3e6431784ca11f425f43098676004217ac291212e00620bcc01106620df40bc42ed85aa011216fc9e114dd0b06a9c801084434eec24d421b8d66253a0d4c9a50d7601120cec5410441057e19887c281130b3c022402d85620d1a008c0890022057c0168075033902260af802d00ea02243a88a530eae01140b9897701fe086c528415f835205cc016815f011206a43a88a5312ee01ce194807284371cb451a41a982be00b4008819d81125a14528415f8112057c196819d00e600441cf968504121bb44e78bd10b0e131c08590ab096a08645e4419d8022022426580450e9e5a145ef415f81120cb40d483df0fa647f41fe819d01de05cc3a88757008a057c26184c905022f0c03989c4835305cc184419d81120cb40b9875102da15f20afcbd300e62722044c0890d9e0c7c04481a90d9d05066888219297a020424e8551212d022604480110eae011425b87c10282132410c4141828202f404480110ea21d5c022802d096e1f04ac2853524c6429c26480bd0aee116424182f5297a457400c4141805a1d7c04480110eae011429a85810aee01d412784b7088a1f0432684c908b2086424d90a70282493c09f8c8f003224d46ed414188b21d5c1609584811314a40af84452a9220143bd802d0ebe093c2bb8075098e050426580e3008a029c0b1819d01121d220cecccb1992086c075415f8996011448583aa8283030414d8842805b0504022802d062d020e2a28082805b1d440a0804506a2057c01688fd11ee0e0cac9889c82bf240447d83832b262282016c351071200b41a08bc105b61da2016c141008a1324016817306a20674176815f0ea20cc40a0804505be12dc5e589c705b62f221a8c2ed02be0cc40a08045005a0e243678701096e13243e082df817a05cc00785350ea215c42c086ed08b2561410c8483068a429c00c83cd05ea0be4af6915f0bca057416f42ed82be14d419886ed028201140c0870e833b05040c6c1810089057e0a08045031a1d740af875102e62d844d780ff16be1cb457b415f873200420a0c02d071205043ab80111216057cb4283aa82bf00b41c481410eae004448583a882831b3c3ab836e805b0e241b3875700221d3c01686cf17862f041c29693161100b61b381630aee057c31283310dda0e3c108835122760c0c93c81610a32142c288828f052201fca26880d05da0504a608491154e19fc069869b228613bc0ce8a0f095e2c2c0ef802c875712d43e0438f86ce1d5c1c743a9896a2f221c7c4c700210d9e0228317008a057c19883890ea214d41c784450d9e209432684b70f82132413e8219060644ec20182f90d921ebc2928366871f0e241d4838f1782124402284b71792132410c817324c658f44e743a98a6a1d44022815f070a05cc1d4816d07b90ea632683310fa2469439486c922760606264827c82bf06343ae8b5f075201141cc80110ea205cc4d7818101fe057a1ccc18d07321d721d4c18d0eba1d5c1cfc011031a0e66b428b5e871f1d445ef438983520c7e260801083531d5c2618044831b063418f8173002214a422281a909124d3432541a98e9e06a218fc1a90e9e06342758489063e4c44008431f8eae06a20c6c1a90eae06320d4c1a9063e06343a88389223605cc4e843898352273c18f817303190c7e0d4804509d6132c18f41a9808a06a418bc4cb002106a602287510352122425b87c10992086418b92590182429c26186ce82e344740b8838c86df0dbc5e0437ba21a412cabd937084ef02f413b436fad0a00421b3c56925290d863ab804486bb01141678350869319c40958176863f05cc00843098ea205b216fc025109e5342160c635128d0a1e1c68044836b150c2aa8158831b06d41c18011031a04a43a78bde84ef0be424241b5802206343a7801117e22f7caf288050fb2541458a40c5817a5cf200fc74f00890046160874f008a1af40088b5d063e0c2408081b517ae15e48c883e1179a1f443e987b923fa202417c9417286603bc36482df0c0a1f9438283ee80230c24527833105821bd42c288eb0d7a0ca45eb857907c20bdc3e881772ad61834095810b078a215c9428011018a2c3c5e682870aea42ac00f827703420ef2184c6bd065a0c244e58ae7161d0c2609582c10dd21af419680750b0a0c245ae810b0e9e215c02280c106921f4c3ea835d23fa1de45e281130992038c10c80ef0422029c57f815886931af4196857907c10c2635e8b0f03470cb41ce93210346488c18442c18692293c35e832d17b212a403a82c103310d763e987d523fa1de408980e301de12ac0538753177906660cc83df09ee20ea1a8c21906050d3e144804486932f6447488ed0d7a0d244e582db17ad0d2609585870d7a0ca40de8bd911d223b44758bd7095215e488d88c916ba2f3419886ed021615d441590ab161e56e4364870103421a641fa91b306920ef417b946d0bd21b7433d82890ca21daa1a3c28f060506d60c68bbd008a0d1c4e5812b0b0e2c3cb7b932115e21f4c10891fd036a0edc5e641b5808a15d45eb965b0706)) (q (ReplayFast.packedGroup 6 0x116425b835080d301a408cc5a70012003c2d2872e80d301a4b588009032607f42bb80bd090e495c2a5811882cb22640bb41198b4a166c375828b11a607940f58269116a587c8af821e81d7151c01240e98a6614b418740698aee002402f80450b36003c07486eb01d616043a88535023202f4955848724ae05640cd85510d2e01a208cc581023211d41c7814704ca1c0c12285a281d7166c00480e900be0114075811901160e1c1c084cb0f1904662bb92ab02b216f40cd84bb0d4d03ae375857700be166c00780bd2556121c92b8159033615442a58177009a21bc1458a9700d103a62d381af0bf206a40ee85fe8013017c0748257001101a6026859b0bfa0aa403440e9817a2804059824f0232099202fc0e90d7203a402f814f0179017e24281630c1603ac07484852e5e09ac0b182892556169c2d2859b0336088c1b2859b009a0a2c37585a5001e070402f802509ae039c07284b90a3a01a61478851061d017e2cd828b0dd6169c21885fd00be06cc03484f302ca0c3c00c419b890a004c00d845d116620ca075c6b101d3169c2cd800f0c1e06a434185f50bee03a4242826d0012058cbb4804f03fa03ac1878573090e19ac2a5845d0a3a226442783cf22921722074c60f035203a42cd891b017903ae1088019060607ac17c8aa081d35ccc13240098012121206fc3750021037617182510b69031e3708176817f003c074884f2295025e0de8256810b021401b40918d3a095a01dc045099212dc261833f0186025c12b879703ea090412881a5007602440f081f3017e3ac477082cb028e3a8205fc6a11d8e09cc75d403b808a12dc26184c9067e030c04b8797034a094412081f504ae037c01d80bf018e1a8435182791ffd031e70586a51c1102fe0f081f32f1e37bc1e882c51b65025e02284b709920cfc06184c3099602fc06f803b1bba323c64886a10d46376c6ec824d012e09e46e140bf808a12dc264833f0186130c26580911db2332c66486a11dae09342e78ebd012e09cc90c827d22dd025e5988b3f0ae204fc49a80bc8123030c02280910d421a8c76a81f51dd9024606180451dde1a9476c81f51de100ee061804509920cfc26180c70076024469781a91a5a40e41268097206a02fc7688f6f0e42217c0e181cd1f62078c0cd40bfa06a01146968d2f037a02fcb95872122da29fa05fc25f10be3dba04bc0450986132c25b85d908fa31042c7813f2209024602282572a0607c40fa859701221a947cd82c520c902467ce82c520d100ee12d8045099212dc261803b053a00f42658091012e037405f88cf0231037614e9035048e3dbc42f81bd27b23ec40df870b203902466968d2f1fae09940ed81ef1f6209c406e403b853a09340fa83e3206a3f5c04880eb04be3dbc42f85cd007606f420393d90fba3ec43d3827104f60832075c3e3119e31ba063c0c3008a132419f84c3099612dc35086a3018e03ac0fa827d039107d63cb8258839309340038fd304f21f1459880bd070a2d0a075c24d067e095c76880eb09ca3f4c13c81a5817a2cc2075ced1049a0cfc9ec960b166202f40d2821a818f0cfc063825703520a7406e93d90af503765988b3f028e15c409f83912e821ce415340c7818e09f40d440c7837a1e5c0ef81f504823f1c1168ffe8187011426484b70986132c0e480c3018e037407586a10d46087474a825b1cd1087619f821d04ae399c6558cad053a0a942e7916f0b521f145988b3f147a05cc3a4916d134600fc0908081168a4e3c84b421d837a08dc733829d058e07bc73284bf043a38b211bc1bd0f2e077c12181f51c8e3954116c5eb277903ae06e83c91cd6095c0f381f11c760b1474040c7808a072406184c3018e387476c82570f2e079c0de81f51d623bbc35285c11de22e5c1218c6c818f01140e480c30d421a8c0638eed1dae07d415b40c7808a1a8c26481c90186130c06382571daa332466585cf22de3acc116815301d508b6708829d1da600d41168ea71e8e3af4319808f04e659aa116c85f037e1c2c4d640c7837a031c76a829d03de0b1c76984bf1d4e08760a9885e818f06f4022879703be079c12181f518da3ab470c80c71d710726022814901c2037c444978904ae1e5c35086a31c36386412981f31c1a0b1470940c3808a041406186a10d46072406e82611af635e412b879704a607cc6b682c51ae5072602286a30d42130c6c28d6b1b22363c12b87970486094c0f081bd043a35fc6c080c784e61652023c0c30d46132419f84cb096e1a7459f82e5008e0044ab380c71b0a363c13e8256818735f406e8d92808f0cdc25b84c9067e132c08281c90f761e6c2c081730ae20dfc3df80c3075a364c6438d8d0d4221040238d910e8208b4b8f821c83930cdc1cb8379046e319c0b981c884f71f141bc8b42845b12dc34e8105045a361412b81bd04f5041619380dd020909ee26184b7067a08b46c38d931b0a35ac18286a11b02364413982530b2a35fa116c0dd15a235f41bc82790f8908766b780dd1b0507263a883cc831713240b0414f829e1adc3cb414f849e053c312818c82b71324022414f843a093c0a796b10315053e10e827b06ce0114358874f095e053c0118649070e0e0421e80990459053e10e80450d6212bc1278147001e053c09f81bd007a077c0f886ab05c6054416186f9006e0724317875509de) (q (ReplayFast.packedGroup 6 0x447c0c1826a80cf15dc00d851b0a32143c284812b0b0e1adc0b8848505b20d5c026911f1132060c18a405f828e1e5c35b81630909016e0c1851504d500be0b3801bac4e001400d94ef2c4e001401f94bd003607ac02f805b2d32051c2c384bf043e135c10886ff0a3a0bc407c401b80be00bc00d405fac4e001402d803f2d3209f4a5e402fac4e001402d803f2d3252f4033814b028e05cc0958587030a07640ef84bf04da027410f8139298e039c1ab871f02aa08445e788728037589c002805b007e5a64a5e80670b0e00bc0f3801b00da032c10c805f12164a84076405f8296051c46c86808037019c01780052c4e00fc02d969902e65aec00d84d70422017c069c2192c3d017e0c180f1113100be0778173000a01bcb13803f297a07e42c381470296016c01780450996034c02f80f91156009493c827481f3589c002805b007e5a64b0f821901db0844181405fac4e001402d803f297a052c0a38587005e011426580ef02e6001403780d30b0e589c0a3814b007e016ca5e9699005e011414a806702561e5c02f961f12fa09ac32387070bb2197434c88d30b561b2400884b718ba319c29287152525017e01f805f1155034e2c48311100600444658323072a15f202fc2f109ae039c02f826b0e0e11cc07c405f82aa0d5c06f402f862a0a2404e821f11b2587a010c6f9027500360b08145001a0cec19c81fb1fbd001602f8021000a019c87293230296051c0b99627025603b4069826d097e531c017855306ae1d2c69882d319b900bea63815506ae474407392a7005d03b602f80672646052c0b996270256161c20c8ce501da05541ab911e81db589c0368ce500ce10640958173028e052c002802100be045c007858704d2440c180801106fa176c0b9812b0d3203b41fc878d2e6e49ac4228f53085a1c341054117a1ca4c8c2c380d306ea004434c8aa50e3a125c502855c80bf001403390e52646589c0b9805f07020e0c08b80d31216131cb06405f81de05cc033800521ca4c8cb13805f070e045c069890b063d045eb1380d302230b3c04c405f8f1a1e1c84585210ac249ac3f887ff245e1b248fe807700ea4bb416782110eda1e7c3fc402180ce439499196270042017c35c80d300ee026202fc06d0f2e095c0b986990dd2019c007814b028e589c095858700be013408b8495085a0864088884480bf011402f85010a16032202fc1730d321ba4b13812b0b0e017c38486150c3e1474422849481bf1914110406d80ce43949918f408043001403390e52646052c0a381732c4e161c069806d01be1e5c010871d0d310086010801081f31a64108873c80430114007802124ae2e2432e83450992086443a811681bf01b42ab806721ca4c8cb1380d3000a052c0a381730d6205c424d821901f20c5420c830101be0c7a07cc5570d12154c0958587223e0c6454788d905720a2438290d9033e0c72036c06721ca4c8cb1380d3000a052c0a381730256161c077849500da1ac435c95530936154407c911f11b20d5c14480e704de03ec0268161063e131c25e8a6d166a485c62a40f98d720c54336972f002205841ba831e80db019c87293232c4e034c002814b028e04ac2c3879704ae06f407c855d0f6a135c0368c8b193203ec0268c9b03221e643f18119274a19b4184817a8233326c0228c9d09921a2a07cc00502e6589c0958459092e0084008835701ce00be13786988043011456c84cb06ea1f32002c06721ca4c8c007814b028e05ccb13812b0b0e00141b5835301f2034c017855d092a5cdc24b845f07a200840228ad90d42198c26580370f022cd49d28aea8043439499180d30b0e1ae40068119009a008407d402f8046155c01786b10d72242c24d800d04320134186402f8aae161c022825702aa00bc09a86990e7e0f42017c28d04d60f440f48499104200ba0aac23f0d3104d61b581550d321c242f785cf108903e61898005828e001403390e52646052c0a396270b0e034c07c811900ee086208cc023022e003435c818d056d045e02680fb09ae1474108828b02230c341a2925681f3141c28b86fd00ee0062064c4c905fd027e04b8b968117011456c84cb1251019eb13800f0256161c033874f00d21ba4022809f21563fbc0648eb70115032603385870256589c034809f1fde1c6c37490ab013a1d3c0228531001e052c0a3965b022e09ac3cb8257032a022e42284c9051d019e007812b09a2052c0a381732c4e161c2988699019250cc0458eb71092058c033837b062a027488f851302210326b138173028e03dc007812b01f21a6429884d10b0e1b5c36a87050df2457c0648135013e0c547f786d122320a24134872310e61bdc267408bac4e05cc0a3814b01ee003c09580f90d3222ac26885872172022c08c8315013a447c547811102771bfc0e54119a172589c0b9814701ee003c07c86990a6222ac2688587221a5ac4b978195198e4a04b9e8d050232027409d8269002222340e781eb000a062e1ba837d0761046600784d110a2044403e86ff03fd022e761809f062a4d8cb97826880d3003c26886e90221017e0c580448013169c2cd80690db215cc00492ab090a13b40ac40098b4e166c03486d90a62002430a805f017a022c2fb814f0351022e02284c905f20c0a031c063019d01a608c8069090a017c022859b0aee02f4240891b0116) (ReplayFast.packedGroup 6 0x15741af87470095002605e85e1009e228c0c1849f00120c3c428845d011e0e34410408f82b60022046c167012d0016002818f0d31002602780bd0bc2228c0c1849f05f258dc046800904a61974047815d009e17844518183093e0be4b1b88b5012e03440fb8098812f05ac002408f8bc20f540c1829505e2023a032c58700c9023e43a881f0a39002602780bd0bc2228c0c1849f05f258dc046800924ae03ec81f961f0075023617c8419017a178402788a3221a060c144838d12160b5413481a91042002488e86410a9621d4363874f05161c149dc8aa303fd0026004848708b6083a02bc1ad035e2134458848d060a172a01ac269013a22d2019c8750a3900c61e08010800303cc6e880331be200d402b8253047a09446f68dc51ae6170c3928631011e0f646f482bd1bbe023400080310156366c32c8817221a1e743d381bd03d207541188deb1b760cdc90582e122c5023601a8dd100ae09446b982531bda08f46e28631006637c407987250b8602342368658811b374401a805704a637b411e8dc504a235cc047881d0eea11b4057406d806a374402b82511ae6094c6f6823d1b8a18c40198df101e61c9404783d92e5e37a202bc03300d900d66e880f3006a36a4119814f1ae500d66e880350d2a1adc01a831b0d2a374412781e901e252ea01acdd1192a03cc649809f1bda08e402b4033992a03cc64980971bda00d46e28033046a08e46d4805780ae35ca019c0351b8a374411e8da901e6039c01a8dc51ba208f401985dd09da0392019c0330f321f8c01a8dc51ba208f41208d73012e37b46f4840b09b20234072d59b063902362e8810e806700d46e28dd1047a36a41208d730066025c6f685c701e60b44b288d9b037a0c7412b869d01ca37bc31780f91bd206ec32b881b103a1f843ba840b015e1364046959b1b12166c2e890d9032d03e62ee84ed2b35039698981bd006a371464a8c9301f2065c08793cd0616092c27482f4806b045c07285dd006a36a407982d12b3613b46cd4117806a0c72072c701021d00d604b8ded01e608bc6e8825101ca37a40dd803481cb039404b8ded1ba2177c027973d29325cbc13e80450d4a37aa072cdd108ce00d46f480e52dae5cbc0ad82f881cb119c01a8de901e6177c0c182031bbe0cf415d80111b3613b48ff81310b4e123201ac0971bda03cc1178dd104a235cc04780351106435c205877109b21e9cb6b80e51ef5025e6e885d7012e094c04f976f063503c623e810e813f094c7a380db274d025e6e880f31b52025c6e28243046609346b94097863a37446d485d7012e03c435b8da91bd617046e880f3044e09646b9866908ce027a04bcdd101e6089c12c8d73011e18b431a8def022e36ec3808deb012e1e4c3d38213210e0cdc8988de6812f0f2c04b81b6822f18d46f780f3044e374412c8d73011e09cc8bf87ab034e1c046f540f19ba21ad40798da9044e09646b9808f0bae03c444f86691bde17cc2338dbb226e43bc8bf410f9bd637a421b816082071a4400840f18bda03c207cc5ed0c8203c66d480f305a60c741128df081cf0b446cd40e5867a377a043c6ad008901b66f880f305a636a2032c58102ed012e360971880371cfc09193da801b006c28c8065010e0044017800d0b921272006c12b005e052c0068187028e019400d810b01ca1464287858726260abc862886f009a012c01f80f100da143c1e380e681e3146428480c90089039e136836305120cd2043c01b02ce0cdc032801b0a320034322849c80db1aa4250400d80da00440b9800c80db006c085812b099d003619b80650036042c0079783028e4e64437804d009600fc18a84bf04d6095c006800f0b9e01b431a85ed22ba083c38087a480db173c30a812d010d0196033814700ca0c540a5806500da006c28480e706f618fc14440e7809658da036c14700ce017c00d851b0a32143c284812b0b0e0ba425f804b113201b40b384bf04d2176ca01910480db019c25f826900960ba402f801b0216146c28c850f0a1204ac2c381670f16155c13f80110d52180496d818a80cf006c08492710017006c02f814702121464284800b00ca019c85c88b5007e0204b4c82d50605019e032800b0036143c095805f0b0e052c0c3814702e6042428d85190a12019c01f889901025a6416a8601068201b41368aa9024e00441ba825480db07ac38740678016051c45a406580be05cc13a400b80be05cc13a801b0212017c0a3812b0a1e3b0c2c3814b0aba019c072810b055e1adc35c800b0512019419a81ca80cb006c08580e5055e42e41a08d110e0a0fdc03b831c8017143c10a80650d5e002c85c810f2d320d02033c509009608f4b5886d126e258da02fc01b02160394287812b0b0e017c0c4817302ce019c437804d12f605f42678577042a2b0ca12869880cf0b6415782b480bf006c28d85190a1e14242c3814700be0f94033804d11320b640b8801b0a12146c017814702e6017c033850f0a320f9402688990b0e0b64078869880cf49e4095805f07ca051c2bb801b0a1e161c437804b097e040c88f405f803600bc095805f02e6051c2bb850f0b0e019c12b806d0486440caee869901ce03c639f80c281cf0c04008850f0b0e1e140439493207e21bc397803f001901b60a385770036146c28c850f0a1204ac2c38485223a013416c83571132)))) (q (q (ReplayFast.packedGroup 6 0x17e00780a500b6017c0a280670246066c0e28067033604e444540a580b6017c0a281df00cf04dc2c38163000a011418b847508f6031c09a817a80bf016c2ce85d50ba2173c09385d303960544242805f049e02f202fc26500be019a02dc0e100b617b42bb80bd013a0464052813108b207240c440e180b6132411d803b01aa00bc0c2405b899212dc02d815301c20d9c08186670109040e081882f05360d42081c23b06a1038602d81530992121417c939706ce041c45a80e1105e39a43508e6a80b7040c02d81a50b9e06d40db83670e761bbc0ab41a584d6248413441038206053c1cd4103829e173c0e081b702b6069423b847f08fa132408c80b9020607540d5892700d607bc467850b05fd054e2e7815281bf14cc18140a3817a028a06ec69d24a502be34e80de808b037402240a58d3a02ba047c0a5008900a634e802880971a7404740118096004202bc057002101b603680448223044402241fb8cfe011202dc69d00b507e69cf804481171a7404540c38d3a030a01dc69d007505c60b8804481b7036c02241f790aa00420fac863008905b619b816c83e70cdc12e415782ae0042001c003008907c619b875a82c7058c02241ef86b600420bac69d02e90146028804482a71a740a941eb866e12420f4c33704c5079619b872283c71b9c00841e18dca00420efcac3008907762d8801083b70c5402241d98d3a28ba0ebc69d14fd07563368010839f0cdc54641cd8d3a5caa0e4c2850021070e34e899083831a7428a4125866e04920d8c1b1002106fe30580448377181c00841b78d3a25c20dac69d12dd06ce34e882c835f392c00841ad911e00420d3c69d2245069634e894e833f1a744a3419d917a00420cdd4070089065634e8934832721cc022419190e201120c7c69d2c6506369208010831716340084189abfe00420c2c8df002105f646e801082f7216c0084179866e19120b3c8010021059619b858a82b7115c00841558e3a00420a5c65b0089051635c8044827b1adc022413b8d52011209cc625008904de09b8010826b183c02241318d3a1a4a096c6610089049e30e804482471acc02241198262004208bc3590021043e151801082130a8400840fb8d3a1a6207cc3bf002103ce2c2943681e30da40bd833d1a75005e00b8875212d039e326829881cb204c4cd877281bf1524511898c81bb0e3405140d1800a164a063c217002102be1ff903f0bda0acc87c80af090902a60548e6a818b150c2a88482817f14cc17f40a381461212057c00504d502ae1f58484805b084401640a58d66501c0b180a3800a09b204fc73f22b9023e0ad808e813b15dc05e865d1301025e84b9698811f05cc11d80d500750236b52815880d3459437d851c80c721bc031402f82d600ba02fc26506b2138202ec1090f41013e268931f0369012e2ba88dd006700340bb401380920312002c0130eae44342f0804f00125cf400980052542228c1ea80b104a2097c16a81a9030601940bb8147027e21bca3c863d0342286a009c0050162094412f800925421784027973d0526228c1ea8183002600cc34c85850dd2012c034915f28f220340bb8899034206a2025c0330d32004c00280b104a2097c027818303521d1406340338bc2013c00483d511464a8400280130b0202c4128825f030606a40a3813f28f218f438281a1143602fc06e4013809e0024009401b8986132c62983830f9900160278009221a4a0400d80050012060c02785e111464a84b9e910d07aa00cc025880d069a4412025c293006900ce002800925421784027973d0526228c1ea818300ca00cc24f872705e900ce09e8009217200141e5801b04a64e9c0c1804f0bc24a84b9e8293221a06f41ea803306de22d4439808d0e9e234c17381d702f2000a019d73d05e205dc00681690065006e00280090306013c2f088a325425cf488683d500361d5c2c08293220a203401ac29100fa006200dc04f00274a0488640058036060c02785e111460024950804b2e7a0a4c88683d5000a5cbc11e81e903aa004c01a8275289e086401295a902c900d6149803501aa00640958519012e056201ac04b115605da009d10d000a07a400d800925421784027973d052605cc009807101a9004e004804f0bc2228c0c1910d25425cf400d8005047a07940f4804b006a004c24f90b9025e0a4c052846311a5012e00a80f7093d00d6149802505220062002c01b00124a842f0804f2e7a0a4c451910d07aa060c1348035000a05cc45a858100124a842f0804f2e7a0a4c1ea818322be035414880df042e21d2002c291009605dc009886f025600140ac404b85aa006201ac01b00124a842f0804f1146060c24f803510a1006e00492a10bc2013cb9e88a3221a0f540c181e703de01f417882690352127c42880650146049c04e90c5093a006a004d10d009e1784004804b0ce204ac02f807d00c201740bb830f0eca367a02fc0bd00be023c12988b4811f012c33880bd2555017e0258671025602f40ce80090bc2013c1ea818302ee03a48af92ab0cba21d2025c04b008a002487284c905f1012e004860b21ca0be42f0804f061e0e3405e910d051209a43ab8009002a012c4be808d02ed012e1c680bd221a0a24485800909ce09a43ab85e1009e228c1ea8183027a22d4030805d00ca05dc28e805f0096116c43a404b8a3a) (ReplayFast.packedGroup 6 0x6840c981a880230d840bb832900660d3c0158011005e219478b401180220dd41b981470c0100461b081770256003c01e839302de04cc02e8010807b0ca42be806f00ee22245798293028e1c14515403380560d840bb812b00ca15d4194838103a2518c03787d323fa044c07781590666053c01e8023065e0bdc03e82bf06aa1344b4c8293209628ac17880688057001c02c801f00c200cc4f9804900550186260802a80b704243d0402b803e01641b08c7f16a22b5402c836100562e4c02d8a81066231c45a883a514220ca45a480f501f20034797405b86c201646388b51074a01d4301402b80b20d8402d8c710a4a007c63f800707420d846298101064612ac63394dd00562bb202dc00700b214a49b4923b0ffe47f400f931702522d2a02cc05900b657943fd8805238a1f64a1e9321003e35745a6405b803e01646ae8361223631ca02cc0070cea0d84194838300b25a1400f805b13e631cc389859100c229e4a2983a5168d0186198834f05ed016e376838306520d8429296bd266e5c34b0880f50da601d454180ff05ba0cc45098297031901661c1968506c22e2c00f970d1729014e058889909ae1e82028cd110422161c006803f01025a9c00a806121ca0dec855814d0041012606c8b38808f13442ba85312866439c37c8096806b084401a404584320844088800900860162020c0070dda161c08590ab0a6215d4268812b001a05bc82196cf02b2026c8af85dd00925cf406980248067001c62d402d800e15942b18782805701bc0884023800e0e2200ec3870045002e298837a801308441ae4007800e007402f4007800e00741438009005a0114068826b030e1214201834f02e20d842c381f5008e06fc410800b01de01342a88179072605a40b38117004200a400b802b053e00cc13b82cd04220dbc0ab86c70d920e0c0724033898e49fa015c01d06c200ac2588079098e1eec196857c8057001c00e802d008a0d3c06880090422573419a81968053344414a8c4c803b00b400e84c9018608ec003804701a9007600e8029000e00cc1a4401d803a1d449d8401d8ade00b4003845909060014020805100560d1c029801c805715bc01684590906010c015969905350076016856f08b2120c0208043000e56141a280e90056001402883472c2e306c9d981732d32033c17c801d025e016c39f884b09aa1e1202dc0070cba0d149d98009034e05b40f288d30f0a566c07840518ade00b422c84832b0a0104021802b00a205ccb4c80cf05f2057202cc0eb019d0146003865d068a4ecc16b8175035a1d140d84041899200242998070805b001c05e40298e8a03ea003c00706ce058c00480db0052058409e817e8053001c12781e701b6053c0ed40078052001c0b18009005a0e1c020402d800e058c93c802d023a00b40038163001206a43338484805b001c0b1800903da00b4132800904220c0c28b8aa6805b001c0b1800903da009c003814b025a003c2bb802902c60024233850509ca076c09d847700a20dfc08c802d02f501461f68059065e0f8c0de80ba805315dc003836102c600240f6806f00521e340288c6709620d0402d84830e9215640778177005e05bc300839303e615f40b383231725016e0038163001201440f696290172001c0b1800906c200a40288c6709620d040f6806f00b6051c1b0895b101a1e34140817718e205bc1c9860280b7001c1b0802900a2319c2588163001207b403080ec80a3001c0b1800903da15dc22c90a5090602e402896990276510a028c577000e058c0284029800e058c2bb84c70052014611d813b214900a626384b5000e058c00481ed00de1e6c194946304121f4c63091fd246e0a02003c4c9001201440d480070cce001c00480510352016c024847b0d9a019c26d826500d600a49d8818f031500a623d8049059a0a6c10c80930232450431e802910ea14cc44d406780a2002407e8fd50452039c1bb82050ced016e0048051045212dc02d821906a10146003824d000e002423e81ed007a11fc0e081b700a2074c282814309ca1c8402d82910432037439f809504ce450a02dc00901d90146003800908fa07b401e847708fe075c035820722d9001e00480ab00a212fc39581d90d4602a40034051815615dc31d8909033d0026385800880970cb403a8000802f0524082400980b6002400b8090808f04ac0178670802f060402d4009802e016c03385cf0012070c01d401780b6012c033800902a607040238016809716042c280fa808f140428586f10e763c24064401780ce016c2e78009038615dc0ca812b01aa132411d400980ce173c2bb805b017a02741748875008e12fc00480af24f203145c484830e9247442a58709002e22d40179116808f02f417480670aee016c0288249008e160402586cb013e07a2023c087010a019c02d8051017a09242bb81251836028444484dd0052011a043c577017a0214241805b09920a72042c17900a1005e01f8875012e005c15688512f09019e051805100ce09a40b2882080cf016c02880b300ce073c0f5808480cf016c13281811115016e0288577028a048c04780bd02c6120422d81650cde07c2028c05b00a2017e1b0817680a3016c0a2805b024604dc02f80510306016c0fc85d502b607f4b9b405180b6021c02f805b0246136c1369263085e1c0402887190169)) (q (ReplayFast.packedGroup 6 0x1f3437a8585072e0e8c0aa89f504220cc413e810b0ece44ec04c8aa30605002600080070996130c26482eb166a1f3410c8009012208441d189f50036042c1b880f28013000400384c309962cd404880090582006c02a40098002001c26184cb0f9a0de4a37836d078a27d2002c00101f60004003800f099212dc2618173000a1fa43f687df0f0603fc00487eb00ea0044376800d00164834a1182fb09ee1df43398115045603bc041400b8016078a006c001000e132410c85330b020032008c0070002130c0084009800e000426484b7098600143f4821902e61f7c3f685710a661604007827d01320c0c03f800900231f6c177853e800b00040038571099214cc0b98581001e12dc2618005188e27ec10c80ff002209f404c830300fe00245c183230c3500460008007098600140b989fb01fe29c4196861a801b02dc03d81411b3e0a0a005c00700021bb408c84c9043214cc2b88581028e002c05f80990ba6013485c804f056244b40ce81dd109d002e01f81408013001c3768331001644ea002c001000e15c4264853302e6160400784b7098600144fc89f1223608644da86ed001225e413e833101320c0c89d807f001742e400a810d09f10026000800709861c4c196807503320e944d040058002001c26180ff02420014537872d147500160008007099214cc25b84c304fa001400486ed06621c3c85c80df04323114492892305b5002600392151702231c46282da800b001c0008571001e130c002815903c6047cb45871716da2ce2002c001099209f42b88533242a05cc2c084b7098602dc058813f001600142d28009000e00042648303222a023426883d30df21474031803a8017001c13e8533242a0e9c0b98d0713e6002400c806f0c050026003851904320a444498b7b0a46016a002c007000614642858219051e0a4444995590d8a16da001c01900de01ca000c36102ee001c00080030066001c0058009000214a400180050059002e0038001003e00a2004c0070002000c1b08587001a1bb4085800500260c7c10c8111001242ac00a400589820006001836100021e8c008800700060d8400087a301ea1f342b3800b001a52cc00b8503001203fc20281b880030d840bb8007001a1b5c2ba8005001602dc05880170b0600040018361100621bc0a3819109f1005600392e28017000c1b0805f00161e8c008c00700060d843c68017000201bc40187cd001a1b242f893370fee1dbc41183070dda059c06680cb063e0112005c00700be04ac00b8583000200342ba81592172011c0044005800e000c1b087cd0f1a194c000800d070e00dc2eb8027071618e431d8635095607ec3dd80230455000600183610f1a007400a800d00060d840058307000a204c195800080170054006832100031c14000400582720d3c006800b0dae14c436a857500060d843c688030662057c100929103fe16dc00280570b420df407b814702ee004445585e6802b01dc08880108017001c1b080030f9a005403b81110015005600683610e0a1c04001878d0f464a143fb876f0fde035c99b882300da0c1c1958813069e080429c91ff035e00aa006c00306c20054006848f000e000c1b08015001a1e8c3c686d30f9a4a143f98835293a0084409834f0fde035c99b80f50a7200ac0b3802f1e4500ae00183610a06007c07f92e1096500860018361002a1e3400687a3250a1fdc3b781c6801b000c1b0801510061e34010800d00de01dc03a8293102628ac17680f7003a0d3c00c82910f4205dc017888880430054001836106420cac1838813003e20aa006d433000e5b3c077800306c200543c687cd0ad6100c01581130efe1f9c8d2800d0ca60e1c05691f308e100361b08177000a139c07b84d10b0e00340b4803905720bc4010851c8073001c0018361029a147410c8254805b1f6c9a6853e8057001c001802a802b001c001801500570d8418f4015803e00f40038529000600b491d87fd0c1a4a1400a802b0072003c2a585510ff60844044913b0662012441e84b509821fa43ef83e904320bf402040498a52000c016923b0ffe47f429d853d2d9e03bc928403d800e000c0194039800e003c00180330a52000c016923b0ffa18343fd9285007220f49a684b50f7a13ec3d6846102220844b6783d700fa014201cc0070006130429f4015802a001c001802b0e2600ce26087828057001c014c00309821fb200bc00700060d8412a4015800e14a4001802d24761fec8e284c10f961fb429f8013107a0c9411587df0196033433987330db60112009c007000612d43f44011800e000c1b087cd001712ac3dd4003802600440158361001e05dc005875900060cd417980408007001c1b08013002200ac001857506ea0e040be800b0eb200e40bb80b7070607dc15582df002a0204025400386c205dc032812b002e05a4009802b0aea056400884d10a62505cb6788650df21c049ae8029009623940014017802600ac2ba836102ee04ac0ac80a700ca003c194801109a20f843ea8779002e093c05b80b10dc221bc060924f01c601dc03a82932ac60514001401790ca0bda009c14706c205dc003832901de00441b0800d072605ac2be806f00ea005c1c182de802300ac019800f06c205dc00880ef025615d40ac80b1016e0d3c26885310272505cb6780390df21b5c44c8013051e) (q (ReplayFast.packedGroup 3 0x5cc3ef80ff136e14fa005c001000e130c00281cd001606cc3c18387006d002e0008007000a132c26180090ea2314a004c007000207341d740058002001c004800509961324261800b05d6022c3e68b7d02ee08641918101025608443748b35073a4c840d187d314da47f413e803506060064021806f00a6046c2be852501de0d2c4f9400b8ea20012004c0050ea2001c00080050996130c62980070002132c26184c905d62cd410c87cd01161bd42c28009001600341bc946f13ea042c1e283690685003610c86f502aa0b0401881e103761a3c3468211066209f408781090b6e43f418182c90049002e0038b350432) (ReplayFast.packedGroup 1 0x1000e130c25b84c909960014005800d0012314c6228c5b0a6608640b989f9024229bc13e8002801b001c000800b0986132c3e687ed0f06)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34784 : (runProg 6 (evenMask 217) (s34784,get4 s34784 0) p34784).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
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
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  intro h8 h12 h16 h24 h26 h40 h64 h76 h78 h80 h87 h90 h124 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u104 := (R u40 Z2049 40)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34784 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3762,Z7627,(R u1 Z3 1)⟩,⟨Z1041,Z5294,Z1041,Z1041⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5772 u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2647,Z6858,Z2647,Z2647⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z4294,Z7823,(R (R Z188 u72 72) u76 76)⟩,⟨Z1168,(R Z5410 u126 126),Z1168,Z1168⟩,⟨(R Z1990 u104 104),(R Z5871 u126 126),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨Z2810,Z6998,Z2810,Z2810⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z4551,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1394,(R (R Z5530 u87 87) u126 126),Z1394,Z1394⟩,⟨(R u107 Z2226 107),(R Z6402 u24 24),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z7198,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5207,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u26 Z1530 26),(R Z5685 u126 126),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6734,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3434,Z7448,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3818,(R Z7652 u24 24),(R u65 Z31 65)⟩,⟨Z1093,Z5317,Z1093,Z1093⟩,⟨Z1780,(R Z5794 u126 126),Z1780,Z1780⟩,⟨Z2670,(R Z6905 u24 24),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z237 65),(R Z4379 u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1292,Z5444,Z1292,Z1292⟩,⟨(R Z2047 u104 104),Z6034,(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R u40 Z2843 40),Z7050,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R u45 Z631 45),Z4620,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u26 (R u12 Z1416 12) 26),(R Z5547 u87 87),(R u26 (R u12 Z1416 12) 26),(R u26 (R u12 Z1416 12) 26)⟩,⟨(R u43 Z2243 43),(R Z6464 u24 24),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3151 109),(R Z7234 u24 24),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z936,(R Z5227 u87 87),Z936,Z936⟩,⟨Z1579,Z5710,Z1579,Z1579⟩,⟨(R u113 Z2509 113),Z6779,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3501,(R Z7489 u24 24),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,Z7693,(R u65 Z64 65)⟩,⟨Z1124,(R (R Z5338 u87 87) u126 126),Z1124,Z1124⟩,⟨Z1867,Z5818,Z1867,Z1867⟩,⟨(R u113 Z2720 113),(R Z6947 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z300,Z4474,Z300,Z300⟩,⟨(R u26 Z1316 26),Z5469,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u40 (R u8 Z2064 8) 40),Z6086,(R u40 (R u8 Z2064 8) 40),(R u40 (R u8 Z2064 8) 40)⟩,⟨(R u113 Z2930 113),Z7098,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),(R Z4668 u126 126),(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨Z1487,(R Z5568 u87 87),Z1487,Z1487⟩,⟨(R u109 Z2313 109),Z6526,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u128 Z3241 128),Z7276,(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩,⟨⟨Z992,Z5258,Z992,Z992⟩,⟨Z1611,(R Z5730 u126 126),Z1611,Z1611⟩,⟨(R u49 Z2526 49),Z6801,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3575,Z7535,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4230,Z7750,(R u65 Z118 65)⟩,⟨Z1141,(R Z5380 u126 126),Z1141,Z1141⟩,⟨(R u109 Z1931 109),(R Z5841 u126 126),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2772,(R Z6973 u24 24),Z2772,Z2772⟩⟩,⟨⟨(R u40 (R u8 Z366 8) 40),Z4526,(R u40 (R u8 Z366 8) 40),(R u40 (R u8 Z366 8) 40)⟩,⟨Z1360,Z5493,Z1360,Z1360⟩,⟨Z2178,Z6306,Z2178,Z2178⟩,⟨(R u43 Z3016 43),Z7134,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z748 u16 16),Z4708,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1507,Z5662,Z1507,Z1507⟩,⟨(R u45 Z2330 45),Z6624,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3321,Z7421,Z3321,Z3321⟩⟩,⟨⟨Z1022,Z5276,Z1022,Z1022⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),Z5753,(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2558 113),Z6830,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3635,Z7584,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3767,(R Z7635 u24 24),(R u65 Z19 65)⟩,⟨Z1046,Z5299,Z1046,Z1046⟩,⟨Z1755,(R Z5777 u126 126),Z1755,Z1755⟩,⟨(R Z2652 u60 60),Z6875,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z4330,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1240,(R Z5417 u126 126),Z1240,Z1240⟩,⟨Z1994,Z5962,Z1994,Z1994⟩,⟨Z2819,Z7005,Z2819,Z2819⟩⟩,⟨⟨(R u107 Z556 107),Z4566,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1399,(R Z5534 u87 87),Z1399,Z1399⟩,⟨(R u107 Z2230 107),Z6414,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u128 (R u124 Z3095 124) 128),Z7206,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5212,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1547,Z5692,Z1547,Z1547⟩,⟨Z2435,Z6738,Z2435,Z2435⟩,⟨Z3462,Z7453,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,(R Z7657 u24 24),(R u1 Z36 1)⟩,⟨Z1101,Z5321,Z1101,Z1101⟩,⟨(R u107 Z1818 107),(R Z5800 u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u124 Z2674 124),Z6915,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u8 Z251 8),(R Z4387 u87 87),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R Z1302 u90 90),Z5449,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u40 Z2052 40),Z6050,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u128 Z2868 128),Z7073,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u45 Z638 45),Z4630,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R u26 (R u12 Z1425 12) 26),(R Z5554 u87 87),(R u26 (R u12 Z1425 12) 26),(R u26 (R u12 Z1425 12) 26)⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z6478 u24 24),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨(R Z3180 u64 64),Z7244,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z960,(R Z5231 u87 87),Z960,Z960⟩,⟨Z1584,(R Z5715 u126 126),Z1584,Z1584⟩,⟨(R u113 Z2513 113),Z6783,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3519,(R Z7502 u24 24),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3955,Z7701,(R u65 Z68 65)⟩,⟨Z1128,Z5362,Z1128,Z1128⟩,⟨Z1879,Z5823,Z1879,Z1879⟩,⟨Z2743,(R Z6959 u24 24),Z2743,Z2743⟩⟩,⟨⟨Z320,Z4488,Z320,Z320⟩,⟨(R u26 Z1320 26),Z5475,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u40 (R u8 Z2068 8) 40),(R Z6122 u24 24),(R u40 (R u8 Z2068 8) 40),(R u40 (R u8 Z2068 8) 40)⟩,⟨Z2946,Z7104,Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4677,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1493,(R Z5573 u87 87),Z1493,Z1493⟩,⟨(R u109 Z2317 109),Z6542,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3252,Z7401,Z3252,Z3252⟩⟩,⟨⟨Z999,Z5262,Z999,Z999⟩,⟨(R Z1620 u87 87),(R Z5736 u126 126),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u49 Z2530 49),Z6811,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3591,(R Z7567 u24 24),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4237,Z7763,(R u65 Z128 65)⟩,⟨Z1145,(R Z5388 u126 126),Z1145,Z1145⟩,⟨(R u40 Z1955 40),Z5846,(R u40 Z1955 40),(R u40 Z1955 40)⟩,⟨(R Z2781 u126 126),(R Z6978 u24 24),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u65 Z446 65),Z4533,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1371,Z5498,Z1371,Z1371⟩,⟨Z2197,Z6314,Z2197,Z2197⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7142,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u80 Z756 80),(R Z4716 u126 126),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1514,Z5666,Z1514,Z1514⟩,⟨(R u45 Z2335 45),Z6694,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3325,(R Z7427 u24 24),Z3325,Z3325⟩⟩,⟨⟨Z1028,Z5280,Z1028,Z1028⟩,⟨(R u80 Z1663 80),Z5757,(R u80 Z1663 80),(R u80 Z1663 80)⟩,⟨(R u49 Z2586 49),Z6841,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3680,Z7593,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3794,(R Z7641 u24 24),(R u65 Z23 65)⟩,⟨Z1065,(R Z5305 u126 126),Z1065,Z1065⟩,⟨Z1770,Z5782,Z1770,Z1770⟩,⟨Z2660,(R Z6889 u24 24),Z2660,Z2660⟩⟩,⟨⟨(R u1 Z206 1),Z4350,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1251 u72 72) u87 87),(R Z5423 u87 87),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z2022,(R Z5984 u24 24),Z2022,Z2022⟩,⟨Z2834,Z7012,Z2834,Z2834⟩⟩,⟨⟨(R u12 Z579 12),Z4574,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1407,(R Z5538 u87 87),Z1407,Z1407⟩,⟨(R u107 Z2235 107),Z6434,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3105,Z7222,Z3105,Z3105⟩⟩,⟨⟨Z906,Z5216,Z906,Z906⟩,⟨(R (R Z1567 u90 90) u126 126),Z5698,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6744,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨Z3467,Z7459,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3874,(R Z7668 u24 24),(R u1 Z40 1)⟩,⟨Z1105,Z5326,Z1105,Z1105⟩,⟨(R u107 Z1830 107),(R Z5805 u126 126),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2688 49),Z6936,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u78 Z281 78),(R Z4402 u87 87),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u26 Z1308 26),Z5458,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u40 (R u8 Z2056 8) 40),Z6062,(R u40 (R u8 Z2056 8) 40),(R u40 (R u8 Z2056 8) 40)⟩,⟨(R u128 Z2875 128),Z7079,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4636,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u124 Z1448 124),(R Z5559 u87 87),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6486 u24 24),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3211,Z7250,Z3211,Z3211⟩⟩,⟨⟨Z982,Z5248,Z982,Z982⟩,⟨Z1588,Z5719,Z1588,Z1588⟩,⟨(R u113 Z2517 113),Z6789,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3536,(R Z7509 u24 24),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z87,(R Z4198 u87 87),Z7728,Z87⟩,⟨Z1133,(R Z5371 u126 126),Z1133,Z1133⟩,⟨(R Z1886 u104 104),Z5828,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨Z2752,Z6963,Z2752,Z2752⟩⟩,⟨⟨(R Z348 u72 72),Z4500,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u26 Z1324 26),Z5480,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6194,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u26 Z2964 26),(R Z7110 u24 24),(R u26 Z2964 26),(R u26 Z2964 26)⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R Z4688 u126 126),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1498,(R (R Z5579 u87 87) u126 126),Z1498,Z1498⟩,⟨(R u109 Z2322 109),Z6570,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u128 (R u124 Z3296 124) 128),(R Z7411 u24 24),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨Z1009,Z5267,Z1009,Z1009⟩,⟨(R Z1624 u87 87),(R Z5741 u126 126),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u113 Z2550 113),(R Z6819 u24 24),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3615,(R Z7571 u24 24),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),(R Z4246 u126 126),Z7774,(R u12 (R u8 Z146 8) 12)⟩,⟨Z1160,Z5396,Z1160,Z1160⟩,⟨Z1968,(R Z5855 u126 126),Z1968,Z1968⟩,⟨(R Z2786 u126 126),Z6983,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u26 Z469 26),Z4537,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1385,(R Z5504 u126 126),Z1385,Z1385⟩,⟨Z2203,Z6336,Z2203,Z2203⟩,⟨(R u107 Z3041 107),Z7167,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z5193,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1518,Z5671,Z1518,Z1518⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6719 u24 24),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3372,(R Z7432 u24 24),Z3372,Z3372⟩⟩,⟨⟨Z1032,Z5285,Z1032,Z1032⟩,⟨(R u128 (R u80 Z1667 80) 128),Z5762,(R u128 (R u80 Z1667 80) 128),(R u128 (R u80 Z1667 80) 128)⟩,⟨(R u113 Z2604 113),Z6846,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3708,Z7600,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3811,(R Z7647 u24 24),(R u65 Z27 65)⟩,⟨Z1078,(R Z5312 u126 126),Z1078,Z1078⟩,⟨Z1774,Z5789,Z1774,Z1774⟩,⟨(R u124 Z2665 124),Z6896,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u65 Z227 65),Z4368,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1255 26),(R Z5427 u87 87),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2041,Z5998,Z2041,Z2041⟩,⟨(R Z2838 u87 87),Z7029,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u12 Z589 12),Z4586,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨Z1411,(R Z5543 u87 87),Z1411,Z1411⟩,⟨(R u107 Z2239 107),(R Z6454 u24 24),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u109 Z3143 109),(R Z7229 u24 24),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z931 u90 90),Z5221,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1575,Z5704,Z1575,Z1575⟩,⟨(R u49 Z2505 49),Z6753,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3495,Z7479,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R Z7679 u24 24),(R u1 Z44 1)⟩,⟨Z1115,(R Z5331 u87 87),Z1115,Z1115⟩,⟨(R u40 Z1850 40),Z5810,(R u40 Z1850 40),(R u40 Z1850 40)⟩,⟨(R u113 Z2713 113),Z6942,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4416 u87 87) u126 126),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u26 Z1312 26),Z5465,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u40 Z2060 40),Z6072,(R u40 Z2060 40),(R u40 Z2060 40)⟩,⟨(R u128 Z2884 128),Z7090,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R u109 Z663 109),Z4652,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1467,(R (R Z5564 u87 87) u126 126),Z1467,Z1467⟩,⟨(R u45 Z2300 45),Z6500,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3236 u64 64),Z7260,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z986,Z5253,Z986,Z986⟩,⟨Z1592,Z5724,Z1592,Z1592⟩,⟨Z2522,(R Z6794 u24 24),Z2522,Z2522⟩,⟨Z3564,Z7527,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4210,Z7737,(R u1 Z100 1)⟩,⟨Z1137,Z5375,Z1137,Z1137⟩,⟨(R u109 Z1918 109),Z5834,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2759,Z6968,Z2759,Z2759⟩⟩,⟨⟨(R Z352 u87 87),Z4512,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u26 Z1328 26),Z5488,(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨Z2155,Z6218,Z2155,Z2155⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7115 u24 24),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u78 Z722 78),Z4696,(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1503,(R (R Z5586 u87 87) u126 126),Z1503,Z1503⟩,⟨(R u109 Z2326 109),Z6590,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 (R u124 Z3308 124) 128),Z7415,(R u128 (R u124 Z3308 124) 128),(R u128 (R u124 Z3308 124) 128)⟩⟩,⟨⟨Z1018,Z5271,Z1018,Z1018⟩,⟨(R (R Z1647 u24 24) u64 64),Z5746,(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R u113 Z2554 113),(R Z6824 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3619,(R Z7576 u24 24),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4254,Z7788,(R u8 Z160 8)⟩,⟨Z1164,Z5403,Z1164,Z1164⟩,⟨Z1986,(R Z5862 u126 126),Z1986,Z1986⟩,⟨Z2797,Z6993,Z2797,Z2797⟩⟩,⟨⟨(R u78 Z503 78),(R Z4546 u126 126),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1390,(R Z5525 u87 87),Z1390,Z1390⟩,⟨(R u43 Z2214 43),(R Z6356 u24 24),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u128 (R u124 Z3079 124) 128),Z7192,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨Z830,Z5200,Z830,Z830⟩,⟨Z1523,Z5679,Z1523,Z1523⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6726,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3395,Z7441,Z3395,Z3395⟩⟩,⟨⟨Z1037,(R Z5290 u126 126),Z1037,Z1037⟩,⟨(R u128 (R u80 Z1671 80) 128),Z5767,(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,⟨(R u113 Z2614 113),Z6852,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3756,Z7608,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,Z7628,(R u1 Z4 1)⟩,⟨Z1042,(R Z5296 u126 126),Z1042,Z1042⟩,⟨Z1731,Z5773,Z1731,Z1731⟩,⟨(R Z2649 u60 60),Z6859,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z4312,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1172 u24 24),Z5411,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z1991 u104 104),Z5954,(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2815,Z7001,Z2815,Z2815⟩⟩,⟨⟨(R u43 Z531 43),Z4554,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1395,(R Z5531 u87 87),Z1395,Z1395⟩,⟨(R u107 Z2227 107),(R Z6404 u24 24),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u128 (R u124 Z3090 124) 128),Z7199,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5208 u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u26 Z1532 26),Z5686,(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6735,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3437,Z7449,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3825,(R Z7653 u24 24),(R u65 Z32 65)⟩,⟨(R Z1094 u87 87),Z5318,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1781,Z5796,Z1781,Z1781⟩,⟨(R u124 Z2671 124),Z6907,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4380 u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1293,Z5446,Z1293,Z1293⟩,⟨Z2048,Z6042,Z2048,Z2048⟩,⟨(R u40 Z2846 40),Z7068,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R u45 Z633 45),Z4621,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u12 Z1419 12),(R (R Z5549 u87 87) u126 126),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u43 Z2244 43),(R Z6466 u24 24),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3153 u126 126),(R Z7236 u24 24),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z941,(R Z5228 u87 87),Z941,Z941⟩,⟨Z1580,Z5711,Z1580,Z1580⟩,⟨(R u113 Z2510 113),Z6780,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3506,Z7491,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3884,Z7694,(R u65 Z65 65)⟩,⟨Z1125,(R Z5339 u87 87),Z1125,Z1125⟩,⟨Z1873,Z5819,Z1873,Z1873⟩,⟨(R u113 Z2725 113),Z6949,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u8 Z308 8),Z4476,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u26 Z1317 26),(R Z5471 u126 126),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u40 (R u8 Z2065 8) 40),Z6088,(R u40 (R u8 Z2065 8) 40),(R u40 (R u8 Z2065 8) 40)⟩,⟨(R u113 Z2934 113),Z7099,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 Z702 78),Z4672,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1488,(R (R Z5570 u87 87) u126 126),Z1488,Z1488⟩,⟨(R u109 Z2314 109),Z6528,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u128 Z3244 128),Z7288,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z993,Z5259,Z993,Z993⟩,⟨Z1614,Z5731,Z1614,Z1614⟩,⟨(R u49 Z2527 49),(R Z6806 u24 24),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3578,Z7536,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4232,Z7759,(R u65 Z125 65)⟩,⟨Z1142,Z5382,Z1142,Z1142⟩,⟨(R u109 Z1936 109),Z5842,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2773,(R Z6974 u24 24),Z2773,Z2773⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z4528,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1361,Z5494,Z1361,Z1361⟩,⟨Z2179,Z6308,Z2179,Z2179⟩,⟨(R u43 Z3018 43),Z7137,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4713 u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1509,Z5663,Z1509,Z1509⟩,⟨(R u45 Z2331 45),Z6638,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3322,(R Z7423 u24 24),Z3322,Z3322⟩⟩,⟨⟨Z1023,Z5277,Z1023,Z1023⟩,⟨(R u80 Z1659 80),Z5754,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨Z2575,Z6837,Z2575,Z2575⟩,⟨Z3639,Z7588,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3773,(R Z7636 u24 24),(R u65 Z20 65)⟩,⟨Z1057,(R Z5301 u126 126),Z1057,Z1057⟩,⟨Z1756,Z5778,Z1756,Z1756⟩,⟨(R Z2653 u60 60),Z6878,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z4332,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R (R Z1248 u72 72) u87 87),(R Z5419 u87 87),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨(R Z1995 u104 104),Z5970,(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨Z2821,Z7006,Z2821,Z2821⟩⟩,⟨⟨(R u107 Z557 107),Z4568,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1401,(R Z5535 u87 87),Z1401,Z1401⟩,⟨(R u107 Z2232 107),Z6416,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u128 (R u124 Z3096 124) 128),(R Z7215 u24 24),(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨Z883,Z5213,Z883,Z883⟩,⟨(R u78 Z1548 78),Z5693,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6739,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3463,Z7456,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,(R Z7658 u24 24),(R u1 Z37 1)⟩,⟨Z1102,Z5322,Z1102,Z1102⟩,⟨(R u107 Z1819 107),Z5801,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2677,Z6933,Z2677,Z2677⟩⟩,⟨⟨(R u8 Z260 8),(R Z4388 u87 87),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R Z1304 u90 90),(R Z5452 u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u40 (R u8 Z2053 8) 40),(R Z6054 u24 24),(R u40 (R u8 Z2053 8) 40),(R u40 (R u8 Z2053 8) 40)⟩,⟨Z2870,Z7074,Z2870,Z2870⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4632,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u26 (R u12 Z1427 12) 26),(R Z5555 u87 87),(R u26 (R u12 Z1427 12) 26),(R u26 (R u12 Z1427 12) 26)⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z6480 u24 24),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R Z3181 u64 64),Z7246,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z962,(R (R Z5233 u87 87) u126 126),Z962,Z962⟩,⟨Z1585,Z5716,Z1585,Z1585⟩,⟨(R u113 Z2514 113),Z6784,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3521,(R Z7503 u24 24),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4190,Z7702,(R u65 Z69 65)⟩,⟨Z1130,Z5363,Z1130,Z1130⟩,⟨Z1883,Z5824,Z1883,Z1883⟩,⟨Z2748,Z6960,Z2748,Z2748⟩⟩,⟨⟨Z341,Z4494,Z341,Z341⟩,⟨(R u26 Z1321 26),Z5476,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u40 (R u8 Z2069 8) 40),(R Z6124 u24 24),(R u40 (R u8 Z2069 8) 40),(R u40 (R u8 Z2069 8) 40)⟩,⟨Z2952,(R Z7107 u24 24),Z2952,Z2952⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4679,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1494,(R (R Z5575 u87 87) u126 126),Z1494,Z1494⟩,⟨(R u109 Z2319 109),Z6554,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3255,Z7402,Z3255,Z3255⟩⟩,⟨⟨Z1003,Z5263,Z1003,Z1003⟩,⟨Z1621,Z5737,Z1621,Z1621⟩,⟨(R u49 Z2531 49),Z6813,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3595,(R Z7568 u24 24),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4238,Z7764,(R u65 Z130 65)⟩,⟨Z1146,Z5389,Z1146,Z1146⟩,⟨(R u40 Z1956 40),(R Z5848 u126 126),(R u40 Z1956 40),(R u40 Z1956 40)⟩,⟨(R Z2782 u126 126),(R Z6979 u24 24),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u65 Z449 65),Z4534,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1381,Z5499,Z1381,Z1381⟩,⟨Z2198,Z6316,Z2198,Z2198⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7149,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u80 Z758 80),Z4718,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1515,Z5667,Z1515,Z1515⟩,⟨(R u45 Z2337 45),Z6713,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3327,(R Z7429 u24 24),Z3327,Z3327⟩⟩,⟨⟨Z1029,Z5281,Z1029,Z1029⟩,⟨(R u128 Z1664 128),(R Z5759 u126 126),(R u128 Z1664 128),(R u128 Z1664 128)⟩,⟨(R u49 Z2588 49),Z6843,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3684,Z7595,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3799,(R Z7643 u24 24),(R u65 Z24 65)⟩,⟨Z1067,Z5306,Z1067,Z1067⟩,⟨Z1771,(R Z5784 u126 126),Z1771,Z1771⟩,⟨(R u124 Z2662 124),Z6891,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u65 Z221 65),Z4352,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1252 u72 72) u87 87),(R Z5424 u87 87),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2034,Z5990,Z2034,Z2034⟩,⟨(R Z2835 u87 87),Z7017,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4576,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1408,(R (R Z5540 u87 87) u126 126),Z1408,Z1408⟩,⟨(R u107 Z2236 107),Z6438,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u45 Z3108 45),Z7223,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z921,Z5217,Z921,Z921⟩,⟨Z1572,(R Z5700 u126 126),Z1572,Z1572⟩,⟨(R u49 Z2490 49),Z6745,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3488,Z7463,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,(R Z7669 u24 24),(R u1 Z41 1)⟩,⟨Z1112,(R Z5328 u87 87),Z1112,Z1112⟩,⟨Z1833,Z5806,Z1833,Z1833⟩,⟨(R u49 Z2694 49),Z6937,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u78 Z282 78),(R Z4404 u87 87),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u26 Z1309 26),Z5459,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u40 Z2057 40),Z6066,(R u40 Z2057 40),(R u40 Z2057 40)⟩,⟨(R u128 Z2877 128),(R Z7083 u24 24),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4642 u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u124 Z1457 124),(R Z5560 u87 87),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u107 Z2273 107),Z6494,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3232 u64 64),Z7253,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z983 u87 87),Z5249,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1589,Z5720,Z1589,Z1589⟩,⟨(R u113 Z2518 113),Z6790,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3540,Z7513,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z88,(R Z4200 u87 87),Z7733,Z88⟩,⟨Z1134,Z5372,Z1134,Z1134⟩,⟨Z1887,(R Z5830 u126 126),Z1887,Z1887⟩,⟨Z2754,Z6964,Z2754,Z2754⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4506 u126 126),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u26 Z1325 26),Z5483,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6198,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u26 Z2965 26),(R Z7111 u24 24),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R u78 Z714 78),Z4693,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1499,(R Z5580 u87 87),Z1499,Z1499⟩,⟨(R u109 Z2323 109),Z6574,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u128 (R u124 Z3297 124) 128),Z7412,(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨(R Z1010 u24 24),Z5268,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1625,Z5742,Z1625,Z1625⟩,⟨(R u113 Z2551 113),(R Z6820 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3616,(R Z7573 u24 24),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),(R Z4248 u126 126),Z7777,(R u12 (R u8 Z152 8) 12)⟩,⟨Z1161,Z5398,Z1161,Z1161⟩,⟨Z1975,Z5856,Z1975,Z1975⟩,⟨Z2787,Z6987,Z2787,Z2787⟩⟩,⟨⟨(R u26 (R u12 Z473 12) 26),Z4538,(R u26 (R u12 Z473 12) 26),(R u26 (R u12 Z473 12) 26)⟩,⟨Z1387,Z5505,Z1387,Z1387⟩,⟨Z2204,Z6342,Z2204,Z2204⟩,⟨(R u107 Z3042 107),Z7189,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R Z5194 u87 87),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1519,Z5672,Z1519,Z1519⟩,⟨(R u109 Z2360 109),Z6721,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3375,Z7434,Z3375,Z3375⟩⟩,⟨⟨Z1033,Z5286,Z1033,Z1033⟩,⟨(R u80 Z1668 80),Z5763,(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u113 Z2605 113),Z6848,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3710,Z7601,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3813,(R Z7648 u24 24),(R u65 Z28 65)⟩,⟨(R Z1089 u87 87),(R Z5313 u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1775,Z5790,Z1775,Z1775⟩,⟨Z2666,Z6897,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z231 65),(R Z4374 u87 87),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u26 Z1257 26),(R (R Z5429 u87 87) u126 126),(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨(R Z2043 u104 104),Z6002,(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R Z2839 u87 87),Z7031,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4596,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1412,(R Z5544 u87 87),Z1412,Z1412⟩,⟨(R u107 Z2240 107),(R Z6456 u24 24),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 Z3145 109),(R Z7230 u24 24),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z932,(R Z5224 u87 87),Z932,Z932⟩,⟨Z1576,(R Z5707 u126 126),Z1576,Z1576⟩,⟨(R u113 Z2506 113),Z6754,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3496,Z7480,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R Z7682 u24 24),(R u1 Z45 1)⟩,⟨(R Z1119 u24 24),(R Z5332 u87 87),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1853,(R Z5812 u126 126),Z1853,Z1853⟩,⟨(R u113 Z2714 113),Z6943,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z292,(R Z4418 u87 87),Z292,Z292⟩,⟨(R u26 Z1313 26),Z5466,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u40 Z2061 40),Z6074,(R u40 Z2061 40),(R u40 Z2061 40)⟩,⟨(R Z2889 u104 104),Z7091,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R u109 Z664 109),Z4656,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1468,(R Z5565 u87 87),Z1468,Z1468⟩,⟨(R u45 Z2301 45),Z6502,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3237,Z7261,Z3237,Z3237⟩⟩,⟨⟨(R Z988 u87 87),Z5254,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1599,Z5725,Z1599,Z1599⟩,⟨(R u49 Z2523 49),Z6796,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3566,Z7529,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4214,Z7738,(R u65 Z115 65)⟩,⟨Z1138,Z5376,Z1138,Z1138⟩,⟨(R u109 Z1924 109),(R Z5837 u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2763,Z6969,Z2763,Z2763⟩⟩,⟨⟨(R u8 Z354 8),Z4514,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u26 Z1329 26),Z5489,(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨Z2175,Z6298,Z2175,Z2175⟩,⟨Z2999,(R Z7116 u24 24),Z2999,Z2999⟩⟩,⟨⟨Z724,(R Z4702 u126 126),Z724,Z724⟩,⟨Z1504,Z5653,Z1504,Z1504⟩,⟨(R u109 Z2327 109),Z6594,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u128 (R u124 Z3309 124) 128),Z7418,(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨Z1019,Z5272,Z1019,Z1019⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5748 u126 126),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2555 113),(R Z6825 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3620,Z7578,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4256,Z7791,(R u12 Z161 12)⟩,⟨Z1165,(R Z5406 u126 126),Z1165,Z1165⟩,⟨Z1987,(R Z5864 u126 126),Z1987,Z1987⟩,⟨Z2802,Z6994,Z2802,Z2802⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4547 u126 126),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1391,(R Z5526 u87 87),Z1391,Z1391⟩,⟨(R u43 Z2221 43),Z6366,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u124 Z3082 124),Z7193,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5202,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u26 Z1524 26),Z5680,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6727,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3399,Z7442,Z3399,Z3399⟩⟩,⟨⟨Z1038,Z5291,Z1038,Z1038⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5768,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2617 113),Z6853,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3758,Z7613,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3764,(R Z7633 u24 24),(R u1 Z8 1)⟩,⟨Z1044,Z5297,Z1044,Z1044⟩,⟨Z1742,Z5774,Z1742,Z1742⟩,⟨(R Z2650 u60 60),Z6865,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R Z190 u72 72),(R Z4313 u87 87),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1173 u24 24),(R Z5413 u126 126),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z1992 u104 104),Z5956,(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨Z2816,Z7002,Z2816,Z2816⟩⟩,⟨⟨(R u107 Z551 107),Z4558,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1397,(R Z5532 u87 87),Z1397,Z1397⟩,⟨(R u107 Z2228 107),Z6406,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z7200,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5210,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1534,Z5688,Z1534,Z1534⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6736 u24 24),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3439,Z7450,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,(R Z7655 u24 24),(R u65 Z34 65)⟩,⟨Z1095,Z5319,Z1095,Z1095⟩,⟨Z1782,Z5797,Z1782,Z1782⟩,⟨(R u124 Z2672 124),Z6908,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z244,(R Z4382 u87 87),Z244,Z244⟩,⟨Z1299,Z5447,Z1299,Z1299⟩,⟨(R u40 Z2050 40),Z6044,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u40 Z2852 40),Z7069,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R u45 Z634 45),Z4623,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u12 Z1421 12),(R Z5550 u87 87),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z6474 u24 24),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z3176,Z7238,Z3176,Z3176⟩⟩,⟨⟨Z957,(R Z5229 u87 87),Z957,Z957⟩,⟨Z1581,Z5712,Z1581,Z1581⟩,⟨(R u113 Z2511 113),(R Z6781 u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3514,Z7492,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3885,Z7695,(R u65 Z66 65)⟩,⟨Z1126,Z5353,Z1126,Z1126⟩,⟨Z1877,(R Z5821 u126 126),Z1877,Z1877⟩,⟨(R u113 Z2726 113),Z6950,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u8 Z309 8),Z4481,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u26 Z1318 26),Z5472,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u40 Z2066 40),Z6094,(R u40 Z2066 40),(R u40 Z2066 40)⟩,⟨(R u113 Z2937 113),Z7102,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u78 Z703 78),Z4674,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1489,(R Z5571 u87 87),Z1489,Z1489⟩,⟨(R u109 Z2315 109),Z6534,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u128 Z3246 128),Z7398,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z997,Z5260,Z997,Z997⟩,⟨Z1617,Z5733,Z1617,Z1617⟩,⟨(R u49 Z2528 49),Z6808,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3579,Z7541,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4234,Z7760,(R u65 Z126 65)⟩,⟨Z1143,Z5384,Z1143,Z1143⟩,⟨Z1939,Z5843,Z1939,Z1939⟩,⟨Z2776,(R Z6975 u24 24),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z434 65),Z4529,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1362,Z5495,Z1362,Z1362⟩,⟨Z2195,Z6310,Z2195,Z2195⟩,⟨(R u43 Z3019 43),Z7140,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u80 Z752 80),(R Z4714 u126 126),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1510,Z5664,Z1510,Z1510⟩,⟨(R u45 Z2332 45),Z6646,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3323,(R Z7424 u24 24),Z3323,Z3323⟩⟩,⟨⟨Z1026,Z5278,Z1026,Z1026⟩,⟨(R u128 Z1660 128),Z5755,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u49 Z2576 49),Z6839,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3641,Z7590,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3774,(R Z7638 u24 24),(R u65 Z21 65)⟩,⟨Z1063,Z5302,Z1063,Z1063⟩,⟨Z1768,Z5779,Z1768,Z1768⟩,⟨(R Z2654 u60 60),Z6886,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u1 Z195 1),Z4346,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1249 u87 87),(R Z5420 u87 87),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z1996,Z5978,Z1996,Z1996⟩,⟨Z2827,Z7007,Z2827,Z2827⟩⟩,⟨⟨(R u107 Z558 107),Z4570,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1403,(R Z5536 u87 87),Z1403,Z1403⟩,⟨(R u107 Z2233 107),Z6422,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u128 (R u124 Z3097 124) 128),Z7217,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨(R u26 Z894 26),Z5214,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u78 Z1553 78),Z5694,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u80 Z2474 80),Z6740,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3464,Z7457,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,(R Z7663 u24 24),(R u1 Z38 1)⟩,⟨Z1103,Z5323,Z1103,Z1103⟩,⟨(R u107 Z1827 107),Z5802,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2681,(R Z6934 u24 24),Z2681,Z2681⟩⟩,⟨⟨(R u8 Z263 8),(R Z4396 u87 87),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R Z1305 u90 90),Z5453,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u40 Z2054 40),(R Z6056 u24 24),(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R u128 Z2871 128),Z7077,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4633,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u12 Z1430 12),(R (R Z5557 u87 87) u126 126),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u107 Z2269 107),(R Z6482 u24 24),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3182 u64 64),Z7248,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z970,(R Z5234 u87 87),Z970,Z970⟩,⟨Z1586,Z5717,Z1586,Z1586⟩,⟨(R u113 Z2515 113),Z6785,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3525,(R Z7507 u24 24),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4194,Z7703,(R u65 Z70 65)⟩,⟨Z1131,Z5364,Z1131,Z1131⟩,⟨(R Z1884 u104 104),(R Z5826 u126 126),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2749,Z6961,Z2749,Z2749⟩⟩,⟨⟨Z344,Z4496,Z344,Z344⟩,⟨(R u26 Z1322 26),Z5477,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u40 Z2070 40),Z6182,(R u40 Z2070 40),(R u40 Z2070 40)⟩,⟨(R u26 Z2953 26),(R Z7108 u24 24),(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4680,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1496,(R Z5576 u87 87),Z1496,Z1496⟩,⟨(R u109 Z2320 109),Z6562,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3263,Z7403,Z3263,Z3263⟩⟩,⟨⟨Z1004,Z5264,Z1004,Z1004⟩,⟨(R Z1622 u87 87),Z5738,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u49 Z2532 49),Z6814,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3613,(R Z7569 u24 24),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z139,Z4239,Z7769,Z139⟩,⟨Z1147,Z5392,Z1147,Z1147⟩,⟨(R u40 Z1959 40),Z5849,(R u40 Z1959 40),(R u40 Z1959 40)⟩,⟨(R Z2784 u126 126),(R Z6980 u24 24),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z455,Z4535,Z455,Z455⟩,⟨Z1382,(R Z5501 u126 126),Z1382,Z1382⟩,⟨Z2201,Z6320,Z2201,Z2201⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7163,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z764,Z4720,Z764,Z764⟩,⟨Z1516,Z5668,Z1516,Z1516⟩,⟨(R u109 Z2356 109),Z6716,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3328,(R Z7430 u24 24),Z3328,Z3328⟩⟩,⟨⟨Z1030,(R Z5283 u126 126),Z1030,Z1030⟩,⟨(R u80 Z1665 80),Z5760,(R u80 Z1665 80),(R u80 Z1665 80)⟩,⟨(R u113 Z2602 113),Z6844,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3694,Z7597,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3800,(R Z7644 u24 24),(R u65 Z25 65)⟩,⟨Z1076,(R Z5308 u126 126),Z1076,Z1076⟩,⟨Z1772,Z5785,Z1772,Z1772⟩,⟨(R u124 Z2663 124),Z6892,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4362 u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1253 u72 72),(R Z5425 u87 87),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2035,Z5992,Z2035,Z2035⟩,⟨(R Z2836 u87 87),Z7027,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4582 u126 126),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1409,(R Z5541 u87 87),Z1409,Z1409⟩,⟨(R u107 Z2237 107),Z6442,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u45 Z3115 45),(R Z7227 u24 24),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z922,Z5218,Z922,Z922⟩,⟨Z1573,Z5701,Z1573,Z1573⟩,⟨(R u49 Z2491 49),Z6749,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3489,Z7464,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3876,(R Z7670 u24 24),(R u1 Z42 1)⟩,⟨Z1113,(R Z5329 u87 87),Z1113,Z1113⟩,⟨Z1837,Z5807,Z1837,Z1837⟩,⟨(R u113 Z2708 113),Z6938,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z283,(R Z4406 u87 87),Z283,Z283⟩,⟨(R u26 Z1310 26),Z5463,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u40 (R u8 Z2058 8) 40),Z6068,(R u40 (R u8 Z2058 8) 40),(R u40 (R u8 Z2058 8) 40)⟩,⟨Z2879,Z7086,Z2879,Z2879⟩⟩,⟨⟨(R u109 Z659 109),(R Z4644 u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1460 u76 76) u90 90),(R Z5561 u87 87),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6496,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R Z3234 u64 64),Z7255,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z984 u87 87),Z5250,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1590,Z5721,Z1590,Z1590⟩,⟨(R u113 Z2519 113),Z6791,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3559,Z7522,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4206,Z7734,(R u1 Z89 1)⟩,⟨Z1135,Z5373,Z1135,Z1135⟩,⟨(R Z1888 u104 104),Z5831,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2756,Z6966,Z2756,Z2756⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R Z4508 u126 126),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R u26 Z1326 26),(R Z5486 u126 126),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6206,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 Z2975 124),(R Z7113 u24 24),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u78 Z715 78),Z4694,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1500,(R (R Z5582 u87 87) u126 126),Z1500,Z1500⟩,⟨(R u109 Z2324 109),Z6586,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 Z3298 128),Z7413,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨Z1016,Z5269,Z1016,Z1016⟩,⟨Z1626,Z5743,Z1626,Z1626⟩,⟨(R u113 Z2552 113),(R Z6821 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3617,(R Z7574 u24 24),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z4250,Z7778,(R u12 (R u8 Z158 8) 12)⟩,⟨Z1162,(R Z5401 u126 126),Z1162,Z1162⟩,⟨Z1976,(R Z5858 u126 126),Z1976,Z1976⟩,⟨Z2795,Z6988,Z2795,Z2795⟩⟩,⟨⟨(R u26 (R u12 Z475 12) 26),Z4539,(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨Z1388,(R Z5508 u126 126),Z1388,Z1388⟩,⟨Z2206,Z6344,Z2206,Z2206⟩,⟨(R u107 Z3044 107),(R Z7190 u24 24),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z5196,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u26 Z1520 26),Z5675,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6722,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3378,Z7435,Z3378,Z3378⟩⟩,⟨⟨Z1034,Z5287,Z1034,Z1034⟩,⟨(R u128 Z1669 128),Z5764,(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u113 Z2612 113),Z6849,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3713,Z7602,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3816,(R Z7649 u24 24),(R u65 Z29 65)⟩,⟨(R Z1090 u87 87),Z5315,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1778,Z5791,Z1778,Z1778⟩,⟨Z2667,Z6898,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z232 65),(R Z4377 u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1258 26),(R Z5430 u87 87),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R Z2044 u104 104),Z6014,(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2840,Z7032,Z2840,Z2840⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4602,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1413,(R Z5545 u87 87),Z1413,Z1413⟩,⟨(R u107 Z2241 107),(R Z6458 u24 24),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u109 Z3147 109),(R Z7231 u24 24),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z933 u90 90),(R Z5225 u87 87),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1577,Z5708,Z1577,Z1577⟩,⟨(R u113 Z2507 113),Z6755,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3498,Z7483,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R Z7683 u24 24),(R u65 Z62 65)⟩,⟨Z1122,(R Z5333 u87 87),Z1122,Z1122⟩,⟨(R u40 Z1856 40),Z5813,(R u40 Z1856 40),(R u40 Z1856 40)⟩,⟨(R u113 Z2718 113),Z6944,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4420 u87 87),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u26 Z1314 26),Z5467,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u40 (R u8 Z2062 8) 40),Z6082,(R u40 (R u8 Z2062 8) 40),(R u40 (R u8 Z2062 8) 40)⟩,⟨(R u113 Z2924 113),(R Z7095 u24 24),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z4657,(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1471,(R Z5566 u87 87),Z1471,Z1471⟩,⟨(R u45 Z2309 45),Z6506,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u128 Z3238 128),Z7262,(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩,⟨⟨Z989,(R Z5256 u126 126),Z989,Z989⟩,⟨Z1602,Z5727,Z1602,Z1602⟩,⟨(R u49 Z2524 49),Z6797,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3569,Z7531,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4226,Z7739,(R u65 Z116 65)⟩,⟨Z1139,Z5377,Z1139,Z1139⟩,⟨(R u109 Z1925 109),Z5838,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2764,(R Z6971 u24 24),Z2764,Z2764⟩⟩,⟨⟨(R u40 (R u8 Z357 8) 40),Z4518,(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨(R u26 Z1330 26),Z5490,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2176,(R Z6302 u24 24),Z2176,Z2176⟩,⟨(R u43 Z3011 43),Z7120,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4704 u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1505,Z5658,Z1505,Z1505⟩,⟨(R u109 Z2328 109),Z6596,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 (R Z3314 u126 126) 128),Z7419,(R u128 (R Z3314 u126 126) 128),(R u128 (R Z3314 u126 126) 128)⟩⟩,⟨⟨Z1020,Z5273,Z1020,Z1020⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z5749,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2556 113),(R Z6826 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3632,Z7579,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z177,Z4274,Z7792,Z177⟩,⟨Z1166,Z5407,Z1166,Z1166⟩,⟨Z1988,Z5865,Z1988,Z1988⟩,⟨Z2807,Z6996,Z2807,Z2807⟩⟩,⟨⟨Z512,Z4549,Z512,Z512⟩,⟨Z1392,(R Z5527 u87 87),Z1392,Z1392⟩,⟨(R u43 Z2222 43),Z6374,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7195,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5203,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u26 Z1526 26),Z5682,(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6728,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3432,Z7444,Z3432,Z3432⟩⟩,⟨⟨Z1039,Z5292,Z1039,Z1039⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5769,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2626,Z6854,Z2626,Z2626⟩,⟨Z3759,Z7614,Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3765,(R Z7634 u24 24),(R u1 Z18 1)⟩,⟨Z1045,Z5298,Z1045,Z1045⟩,⟨Z1754,Z5775,Z1754,Z1754⟩,⟨Z2651,Z6874,Z2651,Z2651⟩⟩,⟨⟨(R Z191 u76 76),(R Z4315 u87 87),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1238,Z5414,Z1238,Z1238⟩,⟨(R Z1993 u104 104),Z5958,(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨Z2818,Z7004,Z2818,Z2818⟩⟩,⟨⟨(R u107 Z554 107),Z4564,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1398,(R Z5533 u87 87),Z1398,Z1398⟩,⟨(R u107 Z2229 107),Z6410,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u124 Z3093 124),(R Z7203 u24 24),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5211,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u26 Z1537 26),(R Z5691 u126 126),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6737,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3460,Z7451,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z35,Z3854,(R Z7656 u24 24),Z35⟩,⟨Z1100,Z5320,Z1100,Z1100⟩,⟨(R u107 Z1815 107),Z5798,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2673,Z6912,Z2673,Z2673⟩⟩,⟨⟨Z247,(R Z4385 u87 87),Z247,Z247⟩,⟨(R Z1301 u90 90),Z5448,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u40 Z2051 40),Z6046,(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨Z2867,(R Z7070 u24 24),Z2867,Z2867⟩⟩,⟨⟨(R u45 Z637 45),Z4624,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R u26 Z1424 26),(R Z5553 u87 87),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u43 Z2247 43),(R Z6476 u24 24),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3179 u64 64),Z7239,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z959,(R Z5230 u87 87),Z959,Z959⟩,⟨Z1582,Z5713,Z1582,Z1582⟩,⟨(R u113 Z2512 113),Z6782,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3517,Z7497,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3886,Z7697,(R u65 Z67 65)⟩,⟨Z1127,(R Z5361 u126 126),Z1127,Z1127⟩,⟨Z1878,Z5822,Z1878,Z1878⟩,⟨Z2734,Z6954,Z2734,Z2734⟩⟩,⟨⟨(R u8 Z310 8),Z4483,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u26 Z1319 26),Z5473,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u40 (R u8 Z2067 8) 40),Z6118,(R u40 (R u8 Z2067 8) 40),(R u40 (R u8 Z2067 8) 40)⟩,⟨Z2942,Z7103,Z2942,Z2942⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4676,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1490,(R Z5572 u87 87),Z1490,Z1490⟩,⟨(R u109 Z2316 109),Z6540,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3250,(R Z7399 u24 24),Z3250,Z3250⟩⟩,⟨⟨Z998,Z5261,Z998,Z998⟩,⟨(R Z1619 u87 87),Z5734,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u49 Z2529 49),Z6809,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3589,Z7557,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4236,Z7761,(R u65 Z127 65)⟩,⟨Z1144,Z5385,Z1144,Z1144⟩,⟨Z1943,(R Z5845 u126 126),Z1943,Z1943⟩,⟨Z2779,(R Z6977 u24 24),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z440 65),Z4531,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1365,(R Z5497 u126 126),Z1365,Z1365⟩,⟨Z2196,Z6312,Z2196,Z2196⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7141,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4715 u126 126),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1513,Z5665,Z1513,Z1513⟩,⟨(R u45 Z2334 45),Z6674,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3324,(R Z7425 u24 24),Z3324,Z3324⟩⟩,⟨⟨Z1027,Z5279,Z1027,Z1027⟩,⟨(R u128 (R u80 Z1661 80) 128),Z5756,(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨(R u49 Z2579 49),Z6840,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3672,Z7592,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3793,(R Z7639 u24 24),(R u65 Z22 65)⟩,⟨Z1064,Z5303,Z1064,Z1064⟩,⟨Z1769,(R Z5781 u126 126),Z1769,Z1769⟩,⟨(R u124 Z2659 124),Z6888,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u1 Z200 1),Z4348,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1250 u72 72) u87 87),(R Z5421 u87 87),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨(R u40 Z2006 40),(R Z5982 u24 24),(R u40 Z2006 40),(R u40 Z2006 40)⟩,⟨Z2830,Z7011,Z2830,Z2830⟩⟩,⟨⟨(R Z559 u76 76),Z4572,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1404,(R Z5537 u87 87),Z1404,Z1404⟩,⟨(R u107 Z2234 107),Z6430,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 Z3102 124),Z7218,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u26 Z901 26),Z5215,(R u26 Z901 26),(R u26 Z901 26)⟩,⟨(R u78 Z1559 78),(R Z5696 u126 126),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6743,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3465,Z7458,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3873,(R Z7665 u24 24),(R u1 Z39 1)⟩,⟨Z1104,(R Z5325 u126 126),Z1104,Z1104⟩,⟨(R u107 Z1828 107),Z5803,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2682 49),Z6935,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z272 u14 14),(R Z4400 u87 87),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1306,Z5456,Z1306,Z1306⟩,⟨(R u40 Z2055 40),Z6058,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨Z2873,Z7078,Z2873,Z2873⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4635,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u124 Z1446 124),(R Z5558 u87 87),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u107 Z2270 107),(R Z6484 u24 24),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3184 u64 64),Z7249,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z971,Z5247,Z971,Z971⟩,⟨Z1587,Z5718,Z1587,Z1587⟩,⟨(R u113 Z2516 113),Z6788,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3528,(R Z7508 u24 24),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4196,Z7708,(R u65 Z71 65)⟩,⟨Z1132,Z5368,Z1132,Z1132⟩,⟨(R Z1885 u104 104),Z5827,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2750,Z6962,Z2750,Z2750⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z4498,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u26 Z1323 26),(R Z5479 u126 126),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6186 u24 24),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2963,(R Z7109 u24 24),Z2963,Z2963⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z4686 u126 126),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1497,(R Z5577 u87 87),Z1497,Z1497⟩,⟨(R u109 Z2321 109),Z6564,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u128 (R u124 Z3295 124) 128),Z7406,(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩,⟨⟨Z1005,(R Z5266 u126 126),Z1005,Z1005⟩,⟨(R Z1623 u87 87),Z5739,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2549 113),(R Z6818 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3614,(R Z7570 u24 24),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z141,Z4240,Z7772,Z141⟩,⟨Z1159,(R Z5395 u126 126),Z1159,Z1159⟩,⟨Z1962,Z5853,Z1962,Z1962⟩,⟨(R Z2785 u126 126),Z6982,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z459,Z4536,Z459,Z459⟩,⟨Z1383,Z5502,Z1383,Z1383⟩,⟨Z2202,Z6334,Z2202,Z2202⟩,⟨(R u107 Z3037 107),Z7164,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z776,(R Z4730 u126 126),Z776,Z776⟩,⟨Z1517,(R Z5670 u126 126),Z1517,Z1517⟩,⟨(R u109 Z2357 109),Z6718,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3339,(R Z7431 u24 24),Z3339,Z3339⟩⟩,⟨⟨Z1031,Z5284,Z1031,Z1031⟩,⟨(R u128 Z1666 128),Z5761,(R u128 Z1666 128),(R u128 Z1666 128)⟩,⟨(R u113 Z2603 113),Z6845,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3707,Z7598,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3810,(R Z7645 u24 24),(R u65 Z26 65)⟩,⟨Z1077,Z5309,Z1077,Z1077⟩,⟨Z1773,(R Z5788 u126 126),Z1773,Z1773⟩,⟨Z2664,Z6893,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z226 65),Z4366,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1254,(R Z5426 u87 87),Z1254,Z1254⟩,⟨Z2038,Z5994,Z2038,Z2038⟩,⟨(R Z2837 u87 87),Z7028,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4584 u126 126),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1410,(R Z5542 u87 87),Z1410,Z1410⟩,⟨(R u107 Z2238 107),(R Z6450 u24 24),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u45 Z3121 45),(R Z7228 u24 24),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z930 u90 90),(R Z5220 u126 126),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1574,(R Z5703 u126 126),Z1574,Z1574⟩,⟨(R u49 Z2495 49),(R Z6752 u24 24),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3491,Z7466,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3878,(R Z7678 u24 24),(R u1 Z43 1)⟩,⟨Z1114,(R Z5330 u87 87),Z1114,Z1114⟩,⟨(R u40 Z1849 40),(R Z5809 u126 126),(R u40 Z1849 40),(R u40 Z1849 40)⟩,⟨(R u113 Z2712 113),Z6941,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4408 u87 87),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u26 Z1311 26),Z5464,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u40 (R u8 Z2059 8) 40),Z6070,(R u40 (R u8 Z2059 8) 40),(R u40 (R u8 Z2059 8) 40)⟩,⟨(R u128 Z2881 128),Z7087,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R u109 Z660 109),Z4648,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1466,(R Z5562 u87 87),Z1466,Z1466⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6498,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R Z3235 u64 64),Z7257,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z985 u87 87),Z5251,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1591,(R Z5723 u126 126),Z1591,Z1591⟩,⟨(R u113 Z2521 113),Z6793,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3563,Z7526,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4208,Z7736,(R u1 Z91 1)⟩,⟨Z1136,Z5374,Z1136,Z1136⟩,⟨(R Z1889 u104 104),(R Z5833 u126 126),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨Z2757,Z6967,Z2757,Z2757⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z4510,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R u26 Z1327 26),Z5487,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6214,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 Z2986 124),(R Z7114 u24 24),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u78 Z716 78),Z4695,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1501,(R Z5583 u87 87),Z1501,Z1501⟩,⟨(R u109 Z2325 109),Z6588,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u128 (R u124 Z3307 124) 128),Z7414,(R u128 (R u124 Z3307 124) 128),(R u128 (R u124 Z3307 124) 128)⟩⟩,⟨⟨Z1017,Z5270,Z1017,Z1017⟩,⟨(R (R Z1646 u16 16) u24 24),(R Z5745 u126 126),(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R u113 Z2553 113),(R Z6822 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3618,(R Z7575 u24 24),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z4252,Z7787,(R u12 (R u8 Z159 8) 12)⟩,⟨Z1163,Z5402,Z1163,Z1163⟩,⟨Z1979,Z5859,Z1979,Z1979⟩,⟨Z2796,Z6992,Z2796,Z2796⟩⟩,⟨⟨(R u78 Z492 78),(R Z4545 u126 126),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1389,(R Z5521 u87 87),Z1389,Z1389⟩,⟨(R u43 Z2213 43),Z6350,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3045 107),Z7191,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z5197,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1521,(R Z5678 u126 126),Z1521,Z1521⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6723,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3380,Z7440,Z3380,Z3380⟩⟩,⟨⟨Z1036,Z5288,Z1036,Z1036⟩,⟨(R u128 (R u80 Z1670 80) 128),(R Z5766 u126 126),(R u128 (R u80 Z1670 80) 128),(R u128 (R u80 Z1670 80) 128)⟩,⟨(R u113 Z2613 113),Z6851,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3715,Z7603,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3817,(R Z7650 u24 24),(R u65 Z30 65)⟩,⟨(R Z1091 u87 87),Z5316,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1779,Z5792,Z1779,Z1779⟩,⟨(R u124 Z2669 124),Z6902,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4378 u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1280,Z5443,Z1280,Z1280⟩,⟨(R Z2046 u104 104),Z6022,(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2841,Z7043,Z2841,Z2841⟩⟩,⟨⟨Z618,Z4604,Z618,Z618⟩,⟨(R u26 Z1414 26),(R Z5546 u87 87),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨Z2242,(R Z6460 u24 24),Z2242,Z2242⟩,⟨(R u109 Z3150 109),(R Z7233 u24 24),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z934 u90 90),(R Z5226 u87 87),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1578,Z5709,Z1578,Z1578⟩,⟨(R u113 Z2508 113),Z6762,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3500,Z7484,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,Z7688,(R u65 Z63 65)⟩,⟨Z1123,(R Z5335 u87 87),Z1123,Z1123⟩,⟨Z1866,(R Z5816 u126 126),Z1866,Z1866⟩,⟨(R u113 Z2719 113),Z6946,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z296 u72 72),Z4470,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u26 Z1315 26),Z5468,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u40 Z2063 40),Z6084,(R u40 Z2063 40),(R u40 Z2063 40)⟩,⟨(R u113 Z2928 113),Z7097,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R u78 Z699 78) 80),Z4659,(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨Z1477,(R Z5567 u87 87),Z1477,Z1477⟩,⟨(R u45 Z2311 45),Z6518,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u128 Z3239 128),Z7263,(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨Z991,Z5257,Z991,Z991⟩,⟨Z1610,Z5728,Z1610,Z1610⟩,⟨(R u49 Z2525 49),Z6798,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3572,Z7534,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4228,Z7746,(R u65 Z117 65)⟩,⟨Z1140,Z5378,Z1140,Z1140⟩,⟨(R u109 Z1930 109),Z5839,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2770,(R Z6972 u24 24),Z2770,Z2770⟩⟩,⟨⟨(R u40 (R u8 Z360 8) 40),Z4522,(R u40 (R u8 Z360 8) 40),(R u40 (R u8 Z360 8) 40)⟩,⟨(R u26 Z1333 26),(R Z5492 u126 126),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2177,(R Z6304 u24 24),Z2177,Z2177⟩,⟨(R u43 Z3015 43),Z7128,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R Z747 u16 16),Z4706,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1506,(R Z5661 u126 126),Z1506,Z1506⟩,⟨Z2329,Z6614,Z2329,Z2329⟩,⟨Z3319,Z7420,Z3319,Z3319⟩⟩,⟨⟨Z1021,(R Z5275 u126 126),Z1021,Z1021⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z5752 u126 126),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2557 113),Z6829,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3633,Z7583,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z183,Z4288,Z7798,Z183⟩,⟨Z1167,Z5408,Z1167,Z1167⟩,⟨Z1989,(R Z5868 u126 126),Z1989,Z1989⟩,⟨Z2808,Z6997,Z2808,Z2808⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4550,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1393,(R Z5528 u87 87),Z1393,Z1393⟩,⟨(R u43 Z2224 43),Z6386,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z7197,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5204,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1528,Z5683,Z1528,Z1528⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6733,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3433,Z7445,Z3433,Z3433⟩⟩,⟨⟨Z1040,Z5293,Z1040,Z1040⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5770,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2628,Z6856,Z2628,Z2628⟩,⟨Z3760,Z7623,Z3760,Z3760⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34784 ok34784)
