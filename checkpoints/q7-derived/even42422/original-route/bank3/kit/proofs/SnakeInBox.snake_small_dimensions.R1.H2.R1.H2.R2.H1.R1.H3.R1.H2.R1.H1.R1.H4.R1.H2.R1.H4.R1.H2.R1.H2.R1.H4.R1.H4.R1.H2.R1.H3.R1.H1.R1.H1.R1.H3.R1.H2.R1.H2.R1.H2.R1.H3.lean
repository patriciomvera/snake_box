import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
private abbrev L (a b c d : Nat) := node (lf a) (lf b) (lf c) (lf d)
private abbrev N := Store4.node
set_option maxRecDepth 524288 in
private def s25245 : Store4 := (N (N (N (N (N (L 3589 13770115026996 3589 3589) (L 29123087 7470929203451944 29123087 29123087) (L 115417 69640 115417 115417) (lf 66451187)) (N (L 37558923 17482447125582 37558923 37558923) (L 61993 7894516598079532 61993 61993) (L 62245573 22323153956 62245573 62245573) (lf 216367)) (N (L 15895 17477865592860 15895 15895) (L 5912387943877871624 8881054487193652 5912387943877871624 5912387943877871624) (L 121453 7331840713066534 121453 121453) (lf 207209)) (N (L 6587436553 8455815409192990 6587436553 6587436553) (L 15192072783 8741144315871304 15192072783 15192072783) (lf 16593398636720) (lf 13422887981086))) (N (N (L 68101 13769707917376 68101 68101) (L 15183667753 7050091124785192 15183667753 15183667753) (L 59095757 22048425996 59095757 59095757) (lf 17419646130396)) (N (L 53811851 17072526508099 53811851 53811851) (L 66415277 8950872402335788 66415277 66415277) (L 60657319 27961892906 60657319 60657319) (lf 206149)) (N (L 8141339 16518473613340 8141339 8141339) (L 28089931 8458018995867712 28089931 28089931) (L 34020383437 8601227433662506 34020383437 34020383437) (lf 213369)) (N (L 22726658697 7190002638284830 22726658697 22726658697) (L 59089613 8881057708419148 59089613 59089613) (lf 6705727163172169780) (lf 15419376713758))) (N (N (L 43330181 17068653080640 43330181 43330181) (L 24206197906 8880503120762920 24206197906 24206197906) (L 52837 8596687921632268 52837 52837) (lf 208131)) (N (L 46472845 11840967949340 46472845 46472845) (L 101059 8883527314632748 101059 101059) (L 31333388969 118888 31333388969 31333388969) (lf 215375)) (N (L 18979 17069842143260 18979 18979) (L 11688643994620996 7895893671979072 11688643994620996 11688643994620996) (L 33349199 8177094309748804 33349199 33349199) (lf 215423)) (N (L 54827 7472852006637598 54827 54827) (L 16797136956100 8459670142369870 16797136956100 16797136956100) (lf 8883537143507124) (lf 15419379335208))) (N (N (L 9293627404848132 14183643782220 9293627404848132 9293627404848132) (L 47539861 8883526777761832 47539861 47539861) (L 100003 31175790606 100003 100003) (lf 217373)) (N (L 47000211 14591099686940 47000211 47000211) (L 8036632797480068 8880229853466676 8036632797480068 8036632797480068) (L 8742248285049000 23665336356 8742248285049000 8742248285049000) (lf 212315)) (N (L 8034429471640226 17347405463580 8034429471640226 8034429471640226) (L 11759150178274318 7473132521691208 11759150178274318 11759150178274318) (lf 15195757105) (lf 27423184924)) (N (L 14642600461 8881051534403614 14642600461 14642600461) (L 102039 8954176305952852 102039 102039) (lf 31779433) (lf 14182429793324)))) (N (N (N (L 75397 14592731031604 75397 75397) (L 29117967 8878304097490984 29117967 29117967) (L 63051 22047377416 63051 63051) (lf 17488635880682)) (N (L 40705675 16521179750484 40705675 40705675) (L 31752745 8950047768608812 31752745 31752745) (L 60132005 31181557796 60132005 60132005) (lf 210235)) (N (L 77447 14180391872540 77447 77447) (L 31329718981 8881879120920628 31329718981 31329718981) (L 16806894157 31987391526 16806894157 16806894157) (lf 209261)) (N (L 14103629321 6345027946043422 14103629321 14103629321) (L 15192072777 8883531072729160 15192072777 15192072777) (lf 64874163) (lf 13216058474526))) (N (N (L 18092549 14182024780864 18092549 18092549) (L 50684589 8457466018824232 50684589 50684589) (L 66435789 26343409676 66435789 66435789) (lf 51304526958)) (N (L 14041895736452 17484854656096 14041895736452 14041895736452) (L 66152620 7895890987624492 66152620 66152620) (L 16270021193 87082 16270021193 16270021193) (lf 214345)) (N (L 41760395 14045636759580 41760395 41760395) (L 53843595 7262025213843520 53843595 53843595) (L 34019318445 26352846896 34019318445 34019318445) (lf 199555)) (N (L 31319216805 8456640042919966 31319216805 31319216805) (L 63283913 8881882342146124 63283913 63283913) (lf 34021435061) (lf 17068644167710))) (N (N (L 69127 17480969944128 69127 69127) (L 32527697042 7895890450753576 32527697042 32527697042) (L 124645 23927481356 124645 124645) (lf 200969)) (N (L 46471817 14039999593500 46471817 46471817) (L 11428729413 7190830224801844 11428729413 11428729413) (L 33481411273 125044 33481411273 33481411273) (lf 211285)) (N (L 85667 15420836846620 85667 85667) (L 29715958413 8951424842508352 29715958413 29715958413) (L 32409243343 31189946436 32409243343 32409243343) (lf 33337176099)) (N (L 16103487915146 8950595645378590 16103487915146 16103487915146) (L 16797136160916 8882982122217550 16797136160916 16797136160916) (lf 126583) (lf 17068646789160))) (N (N (L 70279 16520106008652 70279 70279) (L 64318117 7049267027929132 64318117 64318117) (L 30724709 75796 30724709 30724709) (lf 213279)) (N (L 76309 17339889242140 76309 76309) (L 27037191 8739767241971764 27037191 27037191) (L 28628523 8317827504185380 28628523 28628523) (lf 211297)) (N (L 21031 17486992433180 21031 21031) (L 32132402831 8880507415730248 32132402831 32132402831) (lf 12955629021876304) (lf 28505319452)) (N (L 45438605 8881876168130590 45438605 45438605) (L 25473621 8883534293954656 25473621 25473621) (lf 33484826840) (lf 15419380383788)))) (N (N (N (L 75399 16516876394548 75399 75399) (L 12868137 7190003980462120 12868137 12868137) (L 113355 8174887233413128 113355 113355) (lf 51035567212)) (N (L 53302923 17345813477460 53302923 53302923) (L 42176373802 8458016311513132 42176373802 42176373802) (L 6453313995429153830 23665860646 6453313995429153830 6453313995429153830) (lf 209815)) (N (L 56961673 17066620905500 56961673 56961673) (L 8177645701663940 8953347377258548 8177645701663940 8177645701663940) (L 6561611630829422636 8597104265027626 6561611630829422636 6561611630829422636) (lf 218023)) (N (L 10766857 7470927861274654 10766857 10766857) (L 54894285 7895482965728332 54894285 54894285) (lf 16807945813) (lf 14040692201502))) (N (N (L 18106885 14594320926272 18106885 18106885) (L 32397157033 7191378370007080 32397157033 32397157033) (L 47270113360 6203738284902412 47270113360 47270113360) (lf 66975471)) (N (L 20725263 17349571573872 20725263 20725263) (L 130240 8951422158153772 130240 130240) (L 6489131342348980264 32795846706 6489131342348980264 6489131342348980264) (lf 209227)) (N (L 38125450252 16519547359260 38125450252 38125450252) (L 8247326714725514 8739768852584512 8247326714725514 8247326714725514) (L 8882986311850156 31184703536 8882986311850156 8882986311850156) (lf 213919)) (N (L 15965644998792 7190827272011806 15965644998792 15965644998792) (L 15726848533 8883531609600076 15726848533 15726848533) (lf 33484557013) (lf 13216730873896))) (N (N (L 39654023 15420057501768 39654023 39654023) (L 30698035 8951421621282856 30698035 30698035) (L 124647 8319473550413836 124647 124647) (lf 198933)) (N (L 23659616392 16513910193180 23659616392 23659616392) (L 28642218693 8457467629436980 28642218693 28642218693) (L 33483510441 22323153956 33483510441 33483510441) (lf 218453)) (N (L 5263725831013024772 17482429013020 5263725831013024772 5263725831013024772) (L 8318658068976780 8952249476235328 8318658068976780 8318658068976780) (L 8953355324476622 31193092176 8953355324476622 8953355324476622) (lf 26216517660)) (N (L 6588487205 8880501778585630 6588487205 6588487205) (L 60999 8741145926484052 60999 60999) (lf 61031) (lf 17480963652648))) (N (N (L 44372613 17344739735628 44372613 44372613) (L 26151 7893691964352556 26151 26151) (L 28625445 22318959636 28625445 28625445) (lf 220447)) (N (L 9716666117399556 13766999693340 9716666117399556 9716666117399556) (L 8106588688450694 7895479744502836 8106588688450694 8106588688450694) (L 62248651 31986867236 62248651 62248651) (lf 218465)) (N (L 15828072088710 6063278089326622 15828072088710 15828072088710) (L 16383207115918 8458432386473032 16383207115918 16383207115918) (lf 32409246441) (lf 32263430172)) (N (L 62216869 8953344424468510 62216869 62216869) (L 31769177 8953905186140272 31769177 31769177) (lf 128635) (lf 17068647837740)))) (N (N (N (L 99979 17341510121524 99979 99979) (L 29647401 8456641385097256 29647401 29647401) (L 104091 5991532539160588 104091 104091) (lf 66451181)) (N (L 6047406597 16522781974624 6047406597 6047406597) (L 21594303386650 7262022529488940 21594303386650 21594303386650) (L 61197991 85030 61197991 61197991) (lf 220481)) (N (L 29030426760 14044563013660 29030426760 29030426760) (L 8177645701663880 7191381591232576 8177645701663880 8177645701663880) (L 31871310509 8317828309491754 31871310509 31871310509) (lf 205173)) (N (L 27550249 8878302755313694 27550249 27550249) (L 32405562063 8951014136257612 32405562063 32405562063) (lf 16271059509) (lf 14594742986782))) (N (N (L 51712645 16518487007296 51712645 51712645) (L 91699 8950596987555880 91699 91699) (L 30256771280 6204150601765900 30256771280 30256771280) (lf 203659)) (N (L 54337159 17488084270200 54337159 54337159) (L 98993 8952246791880748 98993 98993) (L 33483510503 31193092176 33483510503 33483510503) (lf 216397)) (N (L 19657937923086 14183613110300 19657937923086 19657937923086) (L 14651005509 7895481355115584 14651005509 14651005509) (L 29679207 26353371186 29679207 29679207) (lf 221565)) (N (L 23083 8738939655454750 23083 23083) (L 23380214458900 8458845508642894 23380214458900 23380214458900) (lf 34021427893) (lf 14591120418856))) (N (N (L 52240007 17344194476104 52240007 52240007) (L 30698021 8952246255009832 30698021 30698021) (L 120515 6203738553337870 120515 120515) (lf 208149)) (N (L 27963497608 11842310131740 27963497608 27963497608) (L 8036632798268098 7472854959427636 8036632798268098 8036632798268098) (L 8742248285587624 22860026916 8742248285587624 8742248285587624) (lf 214359)) (N (L 24337795717 17345794844700 24337795717 24337795717) (L 14918915599 8883529998987328 14918915599 14918915599) (L 17487022116046 32004693096 17487022116046 17487022116046) (lf 26219669532)) (N (L 14641550885 8880639217540126 14641550885 14641550885) (L 111303 8882982927523924 111303 111303) (lf 66973427) (lf 13426112888876))) (N (N (L 52777609 16520374444110 52777609 52777609) (L 27177 8949223134881836 27177 27177) (L 64344805 23661142036 64344805 64344805) (lf 211245)) (N (L 55913093 15416273426460 55913093 55913093) (L 14112033289 8951010915032116 14112033289 14112033289) (L 62772907 7330466323521574 62772907 62772907) (lf 202083)) (N (L 10767909 7189178004557854 10767909 10767909) (L 13040393805 8458844703336520 13040393805 13040393805) (lf 16593399697616) (lf 33874049052)) (N (L 12867087 6345029288220712 12867087 12867087) (L 65385173 5991119685426184 65385173 65385173) (lf 65147) (lf 17480964701228))))) (N (N (N (N (L 4650039322884967428 14042975213620 4650039322884967428 4650039322884967428) (L 11292175 7893141671663656 11292175 11292175) (L 65385161 5851894024521736 65385161 65385161) (lf 66451179)) (N (L 40704651 15421659725908 40704651 40704651) (L 17066537 8457466555695148 17066537 17066537) (L 62245541 22860026916 62245541 62245541) (lf 201009)) (N (L 11783 13218315528220 11783 11783) (L 31325523653 8951423231895604 31325523653 31325523653) (L 16806894187 27960844326 16806894187 16806894187) (lf 209257)) (N (L 14105727527 8737290388000798 14105727527 14105727527) (L 13040392777 8881881805275208 13040392777 13040392777) (lf 16593130201264) (lf 13423424854046))) (N (N (L 3412485 13770118172736 3412485 3412485) (L 10703754299201576 7190828614189096 10703754299201576 10703754299201576) (L 66437853 22316862476 66437853 66437853) (lf 130687)) (N (L 45423237 17072546181216 45423237 45423237) (L 50423980 7473266202549292 50423980 50423980) (L 119401 31183130666 119401 119401) (lf 209221)) (N (L 14875 17068231524380 14875 14875) (L 5948486421909898250 8739493974675520 5948486421909898250 5948486421909898250) (L 34020383405 31720003626 34020383405 34020383405) (lf 214393)) (N (L 31317118629 7260371382986782 31317118629 31317118629) (L 63283917 8951426453121100 63283917 63283917) (lf 34022484723) (lf 16514593382430))) (N (N (L 51718789 17343120734272 51718789 51718789) (L 32527967906 8950871865464872 32527967906 32527967906) (L 6381115388755739682 6274931663331340 6381115388755739682 6381115388755739682) (lf 209815)) (N (L 46472841 12390725860380 46472841 46472841) (L 102083 8953896059334700 102083 102083) (L 33483510501 32811051116 33483510501 33483510501) (lf 216399)) (N (L 22051 17344721098780 22051 22051) (L 11686719445829644 8458843629594688 11686719445829644 11686719445829644) (L 34288819947 8317831799152708 34288819947 34288819947) (lf 217471)) (N (L 31586604683 8458014432464926 31586604683 31586604683) (L 15147331848340 8741145121177678 15147331848340 15147331848340) (lf 8742593090398388) (lf 16515265781800))) (N (N (L 9293627404848132 14595952257100 9293627404848132 9293627404848132) (L 64318131 8953895522463784 64318131 64318131) (L 8530729332999330 31981100046 8530729332999330 8530729332999330) (lf 218397)) (N (L 47001235 15415736553500 47001235 47001235) (L 101959 8950598598168628 101959 101959) (L 120427 8597240898675748 120427 120427) (lf 218459)) (N (L 8033879178167428 17484844941340 8033879178167428 8033879178167428) (L 32132931271 7895344989902920 32132931271 32132931271) (lf 15195742769) (lf 27431573532)) (N (L 14641547789 8951420279105566 14641547789 14641547789) (L 126615 8742247048732768 126615 126615) (lf 13237654830239832) (lf 14591657289772)))) (N (N (N (L 83589 14594748753972 83589 83589) (L 20768058528806 8948672842192936 20768058528806 20768058528806) (L 38427 6203875186985992 38427 38427) (lf 129661)) (N (L 44899979 17070927179860 44899979 44899979) (L 21456599672872 7191378906877996 21456599672872 21456599672872) (L 118375 31718430756 118375 118375) (lf 212283)) (N (L 41758355 14592710305820 41758355 41758355) (L 31325522569 8952247865622580 31325522569 31325522569) (L 16806894125 6274935689863210 16806894125 16806894125) (lf 205711)) (N (L 12866085 6767240414255134 12866085 12866085) (L 28105874121 8953899817431112 28105874121 28105874121) (lf 17212950832818) (lf 13426109218846))) (N (N (L 5511685 14182435036224 5511685 5511685) (L 32397157037 8738940997632040 32397157037 32397157037) (L 17347430951116 31175266316 17347430951116 17347430951116) (lf 51304524910)) (N (L 73231 17484863044704 73231 73231) (L 33873291436 8458840945240108 33873291436 33873291436) (L 16270021161 31721576496 16270021161 16270021161) (lf 216393)) (N (L 21247108234 14183076237340 21247108234 21247108234) (L 61710027 7473131447949376 61710027 61710027) (L 8882986311862476 27963465776 8882986311862476 8882986311862476) (lf 201607)) (N (L 31317117577 8738115021727774 31317117577 31317117577) (L 63292113 8742244364378188 63292113 63292113) (lf 34022484709) (lf 17339227109406))) (N (N (L 10228231 14045667956808 10228231 10228231) (L 92725 8458840408369192 92725 92725) (L 117443 26343409676 117443 117443) (lf 206089)) (N (L 54860425 14177439071260 54860425 54860425) (L 5840188786643076100 7261198969503796 5840188786643076100 5840188786643076100) (L 33481411241 6203878945082404 33481411241 33481411241) (lf 212309)) (N (L 87715 16520352668700 87715 87715) (L 8318658068976836 8459668263321664 8318658068976836 8318658068976836) (L 34288819919 31726819396 34288819919 34288819919) (lf 21918923804)) (N (L 16103487915146 7473126884546590 16103487915146 16103487915146) (L 45639 8883531878035534 45639 45639) (lf 33354359) (lf 17339899508776))) (N (N (L 44372615 17069842143299 44372615 44372615) (L 64318101 7190004517333036 64318101 64318101) (L 27576901 6274108103346196 27576901 27576901) (lf 215327)) (N (L 11416119827 17477328719900 11416119827 11416119827) (L 54366919 8880504731375668 54366919 54366919) (L 28087851 27960320036 28087851 28087851) (lf 213345)) (N (L 31048683143 17350626701340 31048683143 31048683143) (L 16383207118022 8950876160432200 16383207118022 16383207118022) (lf 12955629021863984) (lf 30107549724)) (N (L 46488229 8952244912832542 46488229 46488229) (L 23374409 8953903038656608 23374409 23374409) (lf 17144231350488) (lf 16515802652716)))) (N (N (N (L 83591 16518894116916 83591 83591) (L 17064493 7260372725164072 17064493 17064493) (L 128733 23657996296 128733 128733) (lf 26130210416748)) (N (L 7118946179815563 17483244043348 7118946179815563 7118946179815563) (L 42176373786 8739491290320940 42176373786 42176373786) (L 62771943 26350225446 62771943 62771943) (lf 211265)) (N (L 39397512 17341499861020 39397512 39397512) (L 7614145052117128 8883528388374580 7614145052117128 7614145052117128) (L 34020383467 23666909226 34020383467 34020383467) (lf 219505)) (N (L 27546149 7893140329486366 27546149 27546149) (L 30253883081 8458432923343948 30253883081 30253883081) (lf 16808995429) (lf 14044987168798))) (N (N (L 37032581 14594751899712 37032581 37032581) (L 63267497 7472853348814888 63267497 63267497) (L 92324440 7329638200133644 92324440 92324440) (lf 34291182830)) (N (L 41754251 17487010528368 41754251 41754251) (L 130206 8459665578967084 130206 130206) (L 6489412817325690920 91186 6489412817325690920 6489412817325690920) (lf 211277)) (N (L 19520230533132 17069305270300 19520230533132 19520230533132) (L 105037 8880506341988416 105037 105037) (L 8882779749193900 31721576496 8882779749193900 8882779749193900) (lf 215421)) (N (L 15966585310344 7472302250819614 15966585310344 15966585310344) (L 15725791765 8953900354302028 15725791765 15725791765) (lf 33484556981) (lf 13426111840296))) (N (N (L 43848327 16519569137736 43848327 43848327) (L 7126927893 8459665042096168 7126927893 7126927893) (L 118467 31712139276 118467 118467) (lf 202005)) (N (L 27954583688 17063668104220 27954583688 27954583688) (L 28641168005 8738942608244788 28641168005 28641168005) (L 32407655081 6204153822991396 32407655081 32407655081) (lf 221525)) (N (L 24338846373 15421642156060 24338846373 24338846373) (L 8318657665534092 8742242753765440 8318657665534092 8318657665534092) (L 17487022118118 31729965136 17487022118118 17487022118118) (lf 23128201244)) (N (L 6588487181 8950870523287582 6588487181 6588487181) (L 36375 8881883415887956 36375 36375) (lf 65400563) (lf 12392634017836))) (N (N (L 86665 17482178690124 86665 86665) (L 26135 8456641921968172 26135 26135) (L 30722629 6204151675507732 30722629 30722629) (lf 198949)) (N (L 47524499 14041878648860 47524499 47524499) (L 102985 8458429702118452 102985 102985) (L 62248619 32792176676 62248619 62248619) (lf 220075)) (N (L 30913938566 6344753068134430 30913938566 30913938566) (L 16383071587470 8880644854684744 16383071587470 16383071587470) (lf 32409244369) (lf 33328787484)) (N (L 62216845 8883525435584542 62216845 62216845) (L 31765065 8954180064049264 31765065 31765065) (lf 33356411) (lf 17340436379692)))) (N (N (N (L 83603 17343527843892 83603 83603) (L 29655601 8738116363905064 29655601 29655601) (L 128667 6202638773266444 128667 128667) (lf 66448109)) (N (L 10346576397 16522790363232 10346576397 10346576397) (L 50686637 7473128763594796 50686637 50686637) (L 62770887 23666909226 62770887 62770887) (lf 222127)) (N (L 56700040 14182002491420 56700040 56700040) (L 8177645701662856 7261750335934528 8177645701662856 8177645701662856) (L 34020383461 27961892906 34020383461 34020383461) (lf 207221)) (N (L 14105727497 8948671500015646 14105727497 14105727497) (L 59089615 7895895282591820 59089615 59089615) (lf 16807938645) (lf 15414394373662))) (N (N (L 39131781 16518897262656 39131781 39131781) (L 27187 7895340694935592 27187 27187) (L 59095256 6274519346467852 59095256 59095256) (lf 205711)) (N (L 54345359 17488612752508 54345359 54345359) (L 99907 8742240069410860 99907 99907) (L 32407670441 106576 32407670441 32407670441) (lf 218445)) (N (L 38394410006 14595931543580 38394410006 38394410006) (L 10891856397 8458431312731200 10891856397 10891856397) (L 17075330639 31185227826 17075330639 17075330639) (lf 210303)) (N (L 11818507 8879677144858654 11818507 11818507) (L 32940337813 8740320487450702 32940337813 32940337813) (lf 34021419701) (lf 15415736553507))) (N (N (L 43855495 17344202864712 43855495 43855495) (L 30698005 8742239532539944 30698005 30698005) (L 120483 5992769758186510 120483 120483) (lf 211229)) (N (L 27963496584 12392068042780 27963496584 27963496584) (L 7473132551373956 7895067427639348 7473132551373956 7473132551373956) (L 8460291869348008 7330466055086116 8460291869348008 8460291869348008) (lf 217431)) (N (L 30783394469 17483234322460 30783394469 30783394469) (L 11759150178276422 8953898743689280 11759150178276422 11759150178276422) (L 17486886587598 32810002536 17486886587598 17486886587598) (lf 25812566044)) (N (L 14641550861 7895889108576286 14641550861 14641550861) (L 126681 8953351672225876 126681 126681) (lf 66973415) (lf 13767023562796))) (N (N (L 11278859 17070130262094 11278859 11278859) (L 62005 7050091661656108 62005 62005) (L 61196997 8597238751192084 61196997 61196997) (lf 216365)) (N (L 55929493 16515789248540 55929493 55929493) (L 5912387943877872708 7895892061366324 5912387943877872708 5912387943877872708) (L 65918635 8174891259944998 65918635 65918635) (lf 207203)) (N (L 5513169417 7259546749259806 5513169417 5513169417) (L 15187877453 8740319682144328 15187877453 15187877453) (lf 16593399697584) (lf 34134096924)) (N (L 29123115 6767241756432424 29123115 29123115) (L 111317 19094576136 111317 111317) (lf 63091) (lf 13218341486644))))) (N (N (N (N (L 69253 14180414168116 69253 69253) (L 29120039 8456091629279272 29120039 29120039) (L 111305 6203737748031496 111305 111305) (lf 66975475)) (N (L 44898955 15421668114516 44898955 44898955) (L 31752757 8738941534502956 31752757 31752757) (L 64342725 23665336356 64342725 64342725) (lf 203057)) (N (L 77459 13768073439260 77459 77459) (L 31327621831 8459666652708916 31327621831 31327621831) (L 16806894181 8389845784776742 16806894181 16806894181) (lf 200045)) (N (L 10767881 8878027877404702 10767881 10767881) (L 15187876425 8742243827507272 15187876425 15187876425) (lf 30729779) (lf 12391424747550))) (N (N (L 5509637 14044585826368 5509637 5509637) (L 25950509737 7472303592996904 25950509737 25950509737) (L 58043085 22853735436 58043085 58043085) (lf 26267917806702)) (N (L 53811845 17347415701600 53811845 53811845) (L 66158772 8739903607184428 66158772 66158772) (L 15194181193 31720003626 15194181193 15194181193) (lf 211273)) (N (L 15899 17343110479900 15899 15899) (L 54368971 8880231464079424 54368971 54368971) (L 32408705709 8315767530480688 32408705709 32408705709) (lf 215971)) (N (L 31317118601 7471477617092638 31317118601 31317118601) (L 32405562057 8459669873934412 32405562057 32405562057) (lf 33484564181) (lf 16518888349726))) (N (N (L 51726981 17343530989632 51726981 51726981) (L 16654319568018 7895478133890088 16654319568018 16654319568018) (L 118501 8315625259687948 118501 118501) (lf 220075)) (N (L 54861449 13215362726940 54861449 54861449) (L 104131 8954170937243692 104131 104131) (L 32407669449 120940 32407669449 32407669449) (lf 218447)) (N (L 26147 17482160576540 26147 26147) (L 11688643994620940 8740318608402496 11688643994620940 11688643994620940) (L 32409245391 27968708676 32409245391 32409245391) (lf 219519)) (N (L 23130358922 8739489411272734 23130358922 23130358922) (L 16797136956052 8881882610581582 16797136956052 16797136956052) (lf 8883330578753716) (lf 16518890971176))) (N (N (L 18151616025094 14595960645708 18151616025094 18151616025094) (L 32930883237 8954170400372776 32930883237 32930883237) (L 117349 22855832596 117349 117349) (lf 220445)) (N (L 47003283 16515252375580 47003283 47003283) (L 20746823 7473129837336628 20746823 20746823) (L 29153899 23933772836 29153899 29153899) (lf 221531)) (N (L 8034428933981316 17074673999900 8034428933981316 8034428933981316) (L 32132931215 8458294947518536 32132931215 32132931215) (lf 15195230769) (lf 27700010012)) (N (L 10562739784406028 8459663699918878 10562739784406028 10562739784406028) (L 33074285718 8882984538136672 33074285718 33074285718) (lf 17144231350488) (lf 14594746656812)))) (N (N (N (L 99973 15417364758580 99973 99973) (L 20768058528782 6767791512250408 20768058528782 20768058528782) (L 63003 8174200038640648 63003 63003) (lf 26130210416748)) (N (L 53288587 17070935568468 53288587 53288587) (L 13391387 7261747651579948 13391387 13391387) (L 27577927 84004 27577927 27577927) (lf 219451)) (N (L 41758343 15417347172380 41758343 41758343) (L 31329723081 8742241143152692 31329723081 31329723081) (L 15195216429 8315629286219818 15195216429 15195216429) (lf 213361)) (N (L 6587435529 7048715393062942 6587435529 6587435529) (L 30253883085 8954174695340104 30253883085 30253883085) (lf 125557) (lf 13765814292510))) (N (N (L 18094597 14594320924707 18094597 18094597) (L 63267501 8879678487035944 63267501 63267501) (L 115297 31712139276 115297 115297) (lf 26267917806702)) (N (L 8134155 17074693664880 8134155 8134155) (L 66945695 8740315924047916 66945695 66945695) (L 15194165801 90160 15194165801 15194165801) (lf 218441)) (N (L 19520230533132 14595394670620 19520230533132 19520230533132) (L 54367883 7895343916161088 54367883 54367883) (L 8882986311862444 8319478382252080 8882986311862444 8882986311862444) (lf 211325)) (N (L 12117354301576 8878852511131678 12117354301576 12117354301576) (L 8459670569720008 8882981853782092 8459670569720008 8459670569720008) (lf 34022484693) (lf 17343522076702))) (N (N (L 18619911 14183106911304 18619911 18619911) (L 13919781 8740315387177000 13919781 13919781) (L 117411 8317824282959884 117411 117411) (lf 208137)) (N (L 54878861 14589757504540 54878861 54878861) (L 5840189336398889988 7472305203609652 5840189336398889988 5840189336398889988) (L 31332864681 7329778860313636 31332864681 31332864681) (lf 214357)) (N (L 91811 17070110579740 91811 91811) (L 7754883078391948 8741143242129472 7754883078391948 7754883078391948) (L 34288293583 31995255876 34288293583 34288293583) (lf 26213891100)) (N (L 31451858058 8458289310373918 31451858058 31451858058) (L 61017 8954175500646478 61017 61017) (lf 62071) (lf 17343524698152))) (N (N (L 70277 17069861826636 70277 70277) (L 32930876053 7260373262034988 32930876053 32930876053) (L 30726757 8596276678510612 30726757 30726757) (lf 217375)) (N (L 11416119813 12392604915740 11416119813 11416119813) (L 52792967 8950873476077620 52792967 52792967) (L 62773995 31181557796 62773995 62773995) (lf 215393)) (N (L 22592439430 17488066179100 22592439430 22592439430) (L 14321487285390 7473269960645704 14321487285390 14321487285390) (lf 12955629020815408) (lf 30115938332)) (N (L 46488205 8742238190362654 46488205 46488205) (L 31765077 8954177916565600 31765077 31765077) (lf 33484820696) (lf 16518892019756)))) (N (N (N (L 99975 17066632212532 99975 99975) (L 29647405 7471478959269928 29647405 29647405) (L 113307 26342361096 113307 113307) (lf 51035564140)) (N (L 72205 17483252431956 72205 72205) (L 42176369690 8880228779724844 42176369690 42176369690) (L 64869095 31182082086 64869095 64869095) (lf 213313)) (N (L 29030426760 17478939338780 29030426760 29030426760) (L 8177095005538440 8953897133076532 8177095005538440 8177095005538440) (L 32408721101 8315766725174314 32408721101 32408721101) (lf 221553)) (N (L 14103628297 8456090287101982 14103628297 14103628297) (L 32401366729 8739907902151756 32401366729 32401366729) (lf 16808995413) (lf 14178131155998))) (N (N (L 39129733 15418975371328 39129733 39129733) (L 63275697 7895065817026600 63275697 63275697) (L 92324432 8314800625960972 92324432 92324432) (lf 197891)) (N (L 54337163 17350636927096 54337163 54337163) (L 98881 8741140557774892 98881 98881) (L 6489413298765205544 31726819396 6489413298765205544 6489413298765205544) (lf 212301)) (N (L 38125447180 17344184225820 38125447180 38125447180) (L 10891859469 8950875086690368 10891859469 10891859469) (L 8882986310277292 31990012976 8882986310277292 8882986310277292) (lf 217469)) (N (L 15966585309320 7894514719031326 15966585309320 15966585309320) (L 23380214458948 8954175232211020 23380214458948 23380214458948) (lf 33484548789) (lf 13770111881256))) (N (N (L 52236935 17069316567112 52236935 52236935) (L 15717393941 8741140020903976 15717393941 15717393941) (L 118435 22317386766 118435 118435) (lf 205077)) (N (L 14317310777480 17338547059740 14317310777480 14317310777480) (L 30791801541 8879680097648692 30791801541 30791801541) (L 33481396905 7330053738222628 33481396905 33481396905) (lf 210263)) (N (L 23264053893 16521157978140 23264053893 23264053893) (L 8318658068973708 8882980243169344 8318658068973708 8318658068973708) (L 16524813913294 31998401616 16524813913294 16524813913294) (lf 26217568284)) (N (L 14642600491 7473264323501086 14642600491 14642600491) (L 60951 8952252160589908 60951 60951) (lf 66974455) (lf 13424502269996))) (N (N (L 103049 14596229081166 103049 103049) (L 60979 8738116900775980 60979 60979) (L 26511909 8315214016566292 26511909 26511909) (lf 202021)) (N (L 55913107 14179318126620 55913107 55913107) (L 14114132551 8739904680926260 14114132551 14114132551) (L 65920747 6204154091426854 65920747 65920747) (lf 221537)) (N (L 86569 6766965536346142 86569 86569) (L 107089 8951013599386696 107089 107089) (lf 32409244337) (lf 33337176092)) (N (L 8315629705185420 8953894180286494 8315629705185420 8315629705185420) (L 59093717 8954181137791096 59093717 59093717) (lf 32831083) (lf 17343525746732)))) (N (N (N (L 99987 17478949076020 99987 99987) (L 15179471401 8878853853308968 15179471401 15179471401) (L 33612207258 8313701114325004 33612207258 33612207258) (lf 66448093)) (N (L 9434640309031940 17072526508067 9434640309031940 9434640309031940) (L 66421429 8739766168229932 66421429 66421429) (L 62770855 23935345706 62770855 62770855) (lf 200005)) (N (L 56699016 14594320924700 56699016 56699016) (L 104011 7472856570040384 104011 104011) (L 32408718029 8389846321647658 32408718029 32408718029) (lf 209269)) (N (L 27546121 6767790170073118 27546121 27546121) (L 63283919 8458845240207436 63283919 63283919) (lf 16807930421) (lf 15415081746462))) (N (N (L 43326085 17068231524387 43326085 43326085) (L 26131 8458290652551208 26131 26131) (L 59095248 7330050516997132 59095248 59095248) (lf 206083)) (N (L 14177456166022 17488621141116 14177456166022 14177456166022) (L 35395 8882977558814764 35395 35395) (L 33481412297 31736256616 33481412297 33481412297) (lf 210255)) (N (L 38394409998 15420568410140 38394409998 38394409998) (L 14651005453 8739906291539008 14651005453 14651005453) (L 33350255 31722100786 33350255 33350255) (lf 211867)) (N (L 28072491 8950045889560606 28072491 28072491) (L 32941386389 8881057976854606 32941386389 32941386389) (lf 8883537143515348) (lf 15415754145832))) (N (N (L 52252295 17481633430600 52252295 52252295) (L 15717386773 8882977021943848 15717386773 15717386773) (L 124611 8174475721856014 124611 124611) (lf 212253)) (N (L 13380115 13766462820380 13380115 13380115) (L 8036082504795268 8458017385254964 8036082504795268 8036082504795268) (L 8741766846058664 8174890991509540 8741766846058664 8741766846058664) (lf 218455)) (N (L 30783396517 16522768597020 30783396517 30783396517) (L 11757088458443790 8954173621598272 11757088458443790 11757088458443790) (L 123505 32005741676 123505 123505) (lf 26222821404)) (N (L 6588484109 8458839066191902 6588484109 6588484109) (L 111255 8883532683341908 111255 111255) (lf 17488097961190) (lf 13770112929836))) (N (N (L 19668491 17344999782478 19668491 19668491) (L 33321 7190829151060012 33321 33321) (L 61196965 23929578516 61196965 61196965) (lf 219437)) (N (L 14592727393412 17065547159580 14592727393412 14592727393412) (L 5911824443228325896 8458842018981940 5911824443228325896 5911824443228325896) (L 61707947 23665860646 61707947 61707947) (lf 216423)) (N (L 14103629349 7470652983365662 14103629349 14103629349) (L 13040393801 8951425916250184 13040393801 13040393801) (lf 8495820645179568) (lf 34142485532)) (N (L 12865039 7048716735240232 12865039 12865039) (L 59093705 22852686856 59093705 59093705) (lf 63083) (lf 13426114986036))))) (N (N (N (N (L 71301 14182431890484 71301 71301) (L 29120015 8737566608087080 29120015 29120015) (L 127705 8174062599686152 127705 127705) (lf 66975467)) (N (L 53287563 16521171361876 53287563 53287563) (L 31746601 8879679023906860 31746601 31746601) (L 64342693 23933772836 64342693 64342693) (lf 208185)) (N (L 81559 14042952394780 81559 81559) (L 31327621829 8741141631516724 31327621829 31327621829) (L 15195228717 31182082086 15195228717 15195228717) (lf 203117)) (N (L 27546151 8948396622106654 27546151 27546151) (L 15192072781 8882981316911176 15192072781 15192072781) (lf 64349875) (lf 13424498599966))) (N (N (L 9703941 14044996081728 9703941 9703941) (L 46488233 7894516061208616 46488233 46488233) (L 66435797 23659044876 66435797 66435797) (lf 51304526966)) (N (L 53828237 17347424090208 53828237 53828237) (L 66158764 8880641096588332 66158764 66158764) (L 15194181161 32793749546 15194181161 15194181161) (lf 213321)) (N (L 41760403 17480549957660 41760403 41760403) (L 61709003 8950600208781376 61709003 61709003) (L 31869737645 23936918576 31869737645 31869737645) (lf 219513)) (N (L 23800924809 7893690085304350 23800924809 23800924809) (L 59089609 8741144852742220 59089609 59089609) (lf 33484564149) (lf 17064349200414))) (N (N (L 6907426824589445 17480559688768 6907426824589445 6907426824589445) (L 16654319568018 8880640559717416 16654319568018 16654319568018) (L 120549 8315762698642444 120549 120549) (lf 198921)) (N (L 54878863 13765120637980 54878863 54878863) (L 100933 7050092735397940 100933 100933) (L 32407669417 121966 32407669417 32407669417) (lf 221519)) (N (L 84643 14596199980060 84643 84643) (L 11688643994617868 8881056097806400 11688643994617868 11688643994617868) (L 34288819943 8319481066606660 34288819943 34288819943) (lf 221567)) (N (L 31452124834 8880226900676638 31452124834 31452124834) (L 16796599290004 8742244632813646 16796599290004 16796599290004) (lf 8883537139837108) (lf 17065021599784))) (N (N (L 18151616025092 15420594372684 18151616025092 18151616025092) (L 47532693 6767792049121324 47532693 47532693) (L 28627557 31714236436 28627557 28627557) (lf 210207)) (N (L 12252775786643 17065010286620 12252775786643 12252775786643) (L 27038279 7895342305548340 27038279 27038279) (L 28628555 26349701156 28628555 28628555) (lf 207763)) (N (L 8034429470852228 17349552955420 8034429470852228 8034429470852228) (L 32132404879 8739769926326344 32132404879 32132404879) (lf 15195218481) (lf 28496930844)) (N (L 45438629 8741138678726686 45438629 45438629) (L 111193 8953353282838624 111193 111193) (lf 33484826856) (lf 15416291016748)))) (N (N (N (L 71303 15419382480948 71303 71303) (L 90673 7049266491058216 90673 90673) (L 46471353370 22315813896 46471353370 46471353370) (lf 51035567220)) (N (L 44906123 17345805088852 44906123 44906123) (L 42157495322 7472853885685804 42157495322 42157495322) (L 27577895 22860551206 27577895 27577895) (lf 220475)) (N (L 39660169 16516862994460 39660169 39660169) (L 31327621769 8882978632556596 31327621769 31327621769) (L 16805829165 8385998030921770 16805829165 16805829165) (lf 216433)) (N (L 14105727525 7189452882466846 14105727525 14105727525) (L 32401366733 7473270497516620 32401366733 32401366733) (lf 16808995443) (lf 13770109259806))) (N (N (L 18098693 14594341644352 18098693 18098693) (L 50684585 8950047231737896 50684585 50684585) (L 47270113360 5992632050796556 47270113360 47270113360) (lf 66975479)) (N (L 8134151 17349563185264 8134151 8134151) (L 98462 8881053413451820 98462 98462) (L 16267907625 31722100786 16267907625 16267907625) (lf 203083)) (N (L 38125450260 15420031537180 38125450260 38125450260) (L 61707915 8458293873776704 61707915 61707915) (L 8460567284127916 8600953361059888 8460567284127916 8460567284127916) (lf 212349)) (N (L 15966585310372 7050089782607902 15966585310372 15966585310372) (L 109141 8953350598484044 109141 109141) (lf 34022484661) (lf 17480961031198))) (N (N (L 37556871 14595423774792 37556871 37556871) (L 13919765 8881052876580904 13919765 13919765) (L 120551 27954028556 120551 120551) (lf 203021)) (N (L 54878857 15414394371100 54878857 54878857) (L 5840189336935760900 7894517671821364 5840189336935760900 5840189336935760900) (L 33483510473 8174203796737060 33483510473 33483510473) (lf 217429)) (N (L 5263726381306497570 17344989535260 5263726381306497570 5263726381306497570) (L 8317833031813260 8881880731533376 8317833031813260 8317833031813260) (L 34288291535 8319482677219408 34288291535 34288291535) (lf 22591328284)) (N (L 88621 8739764289181726 88621 88621) (L 45591 8459670947676244 45591 45591) (lf 65143) (lf 17477338463272))) (N (N (L 44372613 17344731347020 44372613 44372613) (L 16791892478100 7471479496140844 16791892478100 16791892478100) (L 28625477 22050523156 28625477 28625477) (lf 218399)) (N (L 11422415381 13217241782300 11422415381 11422415381) (L 54365831 7473267276291124 54365831 54365831) (L 65919723 31718430756 65919723 65919723) (lf 217441)) (N (L 30914203298 17488603052060 30914203298 30914203298) (L 16383207117966 7895482428857416 16383207117966 16383207117966) (lf 12955628752379952) (lf 32255041564)) (N (L 45435533 8882975679766558 45435533 45435533) (L 25473609 8883536441438320 25473609 25473609) (lf 33484296408) (lf 17065558470700)))) (N (N (N (L 75403 17068649934900 75403 75403) (L 17064489 7893691427481640 17064489 17064489) (L 128715 31979527176 128715 128715) (lf 66451189)) (N (L 6047406603 16522768597027 6047406603 6047406603) (L 21594303386650 8950597524426796 21594303386650 21594303386650) (L 61198023 31718955046 61198023 61198023) (lf 219457)) (N (L 56700052 13769684058140 56700052 56700052) (L 8177644761352328 8954172010985524 8177644761352328 8177644761352328) (L 32408721069 23935345706 32408721069 32408721069) (lf 199029)) (N (L 12866057 8737565265909790 12866057 12866057) (L 54894281 8880645391555660 54894281 54894281) (lf 16808995381) (lf 14182426123294))) (N (N (L 43324037 15419385626688 43324037 43324037) (L 16518490708136 8880228242853928 16518490708136 16518490708136) (L 30256771280 22048425996 30256771280 30256771280) (lf 201987)) (N (L 41754247 17350645315704 41754247 41754247) (L 83919408 8881878047178796 83919408 83919408) (L 6489413298764681256 100420 6489413298764681256 6489413298764681256) (lf 215373)) (N (L 81439 17481623703580 81439 81439) (L 14649955853 7473268886903872 14649955853 14649955853) (L 122479 32795322416 122479 122479) (lf 219517)) (N (L 87595 8457464676646942 87595 87595) (L 23376455567380 7895895551027278 23376455567380 23376455567380) (lf 34021427925) (lf 14044989790248))) (N (N (L 43851399 17069324955720 43851399 43851399) (L 13912597 8881877510307880 13912597 13912597) (L 124651 22854259726 124651 124651) (lf 206101)) (N (L 27963497612 17475986537500 27963497612 27963497612) (L 28642216581 8950048842350644 28642216581 28642216581) (L 8742248285587656 8315216164049956 8742248285587656 8742248285587656) (lf 213335)) (N (L 30781297317 17070915889180 30781297317 30781297317) (L 14919441991 8953348987871296 14919441991 14919441991) (L 17487022118094 31736256616 17487022118094 17487022118094) (lf 24201947164)) (N (L 6051088909 8739901728136222 6051088909 6051088909) (L 23517921840150 8742245438120020 23517921840150 23517921840150) (lf 65400551) (lf 13217267744812))) (N (N (L 52777609 15420862808142 52777609 52777609) (L 33333 8878854390179884 33333 33333) (L 62247653 8315626333429780 62247653 62247653) (lf 208165)) (N (L 47524485 14591636559900 47524485 47524485) (L 14114132549 8880642170330164 14114132549 14114132549) (L 62772939 22860551206 62772939 62772939) (lf 197987)) (N (L 6587436581 7048440515153950 6587436581 6587436581) (L 10892384841 7895894745720904 10892384841 10892384841) (lf 32408707761) (lf 33865660444)) (N (L 12867111 8954169058195486 12867111 12867111) (L 56994505 18826139656 56994505 56994505) (lf 64123) (lf 17477875334188)))) (N (N (N (L 6836920372497540 17480966798388 6836920372497540 6836920372497540) (L 15183667757 8949222598010920 15183667757 15183667757) (L 59095765 19900934156 59095765 59095765) (lf 66443997)) (N (L 45423243 17072537792608 45423243 45423243) (L 66421421 8880503657633836 66421421 66421421) (L 64868007 26351274026 64868007 64868007) (lf 204101)) (N (L 79387 15418957791260 79387 79387) (L 20748875 7895069038252096 20748875 20748875) (L 32408717997 31183130666 32408717997 32408717997) (lf 203659)) (N (L 23800925861 7049265148880926 23800925861 23800925861) (L 54893257 8740320219015244 54893257 54893257) (lf 6705586425683814452) (lf 15414394390046))) (N (N (L 51714693 17068242825280 51714693 51714693) (L 58931 8739765631359016 58931 58931) (L 59093200 8315212942824460 59093200 59093200) (lf 207763)) (N (L 37558921 11566088993820 37558921 37558921) (L 38467 8953346303516716 38467 38467) (L 33481412265 32810002536 33481412265 33481412265) (lf 213327)) (N (L 21381065870 16520084232220 21381065870 21381065870) (L 14649952781 8880643780942912 14649952781 14649952781) (L 29679183 32795846706 29679183 29679183) (lf 213375)) (N (L 22027 7261745772531742 22027 22027) (L 32939281045 8951426721556558 32939281045 32939281045) (lf 8883537143515316) (lf 15415736567336))) (N (N (L 70153 17481641819208 70153 70153) (L 47539877 8953345766645800 47539877 47539877) (L 124579 23659569166 124579 124579) (lf 215325)) (N (L 40708755 14041341775900 40708755 40708755) (L 8036632260609156 8739492364062772 8036632260609156 8036632260609156) (L 8742248285573288 8315628480913444 8742248285573288 8742248285573288) (lf 210267)) (N (L 6345029317903492 17072526508060 6345029317903492 6345029317903492) (L 11759150178276366 7262026287585352 11759150178276366 11759150178276366) (L 15195757161 32811051116 15195757161 15195757161) (lf 26894700572)) (N (L 14642600485 8740314044999710 14642600485 14642600485) (L 126663 8953901428043860 126663 126663) (lf 127609) (lf 14044990838828))) (N (N (L 19682827 17345008171086 19682827 19682827) (L 62017 7472304129867820 62017 62017) (L 64346853 32787982356 64346853 64346853) (lf 220461)) (N (L 77335 17340426115100 77335 77335) (L 5912387943877872648 8740316997789748 5912387943877872648 5912387943877872648) (L 8812479994762410 23934297126 8812479994762410 8812479994762410) (lf 201065)) (N (L 12866087 7892865451577374 12866087 12866087) (L 15187877449 8459669337063496 15187877449 15187877449) (lf 16593399685296) (lf 11566791020574)) (N (L 29123111 7189454224644136 29123111 29123111) (L 65389273 31711090696 65389273 65389273) (lf 66976507) (lf 13768097304628))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (packedGroup 6 0x3888d8546cca421d186a132fd1b24fd92e232f94161f393fb0909cf132fccbe5019b924fe4cbf46c824232f940e73dc7e273cc866504cdd2502ce7a333810d4ffc7e221953fb5048cbe503887621f88421d5874e4ff8a6250289be4fe940328489526ab53f750093f6505c80250153f71f38cbe50393f65059cef2e68bf273acc4e7068865739c75621e54034fd9402505c55a50553f732f940e13f93f5500dce65009405739ccbe50387e22198dd239e8e7632f940e738cb9a703cbf2313540332f940e6e494122f98b9a3138e7639e8e5a3078c222ca940229a87561d09c0e5025cdf07d8789736c7de217c7122175cd705d9af9041c10600f5cd31ce86e1733cbe67025ccb26188c62898c063105cc723e82c1730cbe6728dca20435c9b074825d32fccbe2038bd22e487c646c9c9a505822e0748bf20918c4e39d8e7a32d825d72fc84e1e25cbb2fc9cb9715cd2634b8e7a3798cce3789c5609d4ce334d8ce172ecdd23788e7a3798d1239d8d2e14a8c520fd856d72dc8421d0887172cc0ea26d5caf2eb8ba62315cab2fc9ca771d9ca36ba9c09397ce623978c21727cd2e3798de22195b836e08e75726ccbe725cbaa724c80e2f45c8f2a586d570ddc363335c8b3038c0a2314b173028b15721c1761b65c83212878971fc5a21e05c7b1c8864a1a65c770809bf12b3cd263748e5a15b886a2b38c2171cc63a1a95c6f04a826171aca1230a5c673798de1070c1c21205c63091825d6eac9866ea5c5f3338e7a716cd2615b5c571e78865714c8f22f64b672d38b662315c4f2ea8b462d58bfe7104cdf092810e11d8cde08e8de63465c4b3758e623979c472fb8c1d710cc6670fca862a388c570ec80e08b5c3739e8dd170cc8663748e7a3338e766bf5c2f094816609f5c2b11d8239709c8062678bd9708dbc63655c1f2f99ace7029c1b3749c1739e8e75704c99e2c15c0f28493fd702cb9e3134cbf32f94022d68b6a1545c0720f8875700ca7a3145bff0928bee08084761498d163988cd209d5bfb10d856d6fdce623975bf309282756f9ce6636687714fccdd66b34cbf2c693f250187fe32f92e26f09be56fbcda23798e6e3075be7083822e135855132fd1b26f987fe0908cbe1dc87d64fe9beb1d3887d6f9c7fe074887608b822621f88421f180be1ba93fe2f6894618793fa1f585921da86031809bd33658d4f3988d4d4fcd1b22c687d26f4877207793f22d794126eccbee6ec5be36c19acd6f7c80e6ee4d9b3928d996f6c54e2d785456f5c7d21dc9bd325b9acd6f3cbe66df8c4e6f2ce5e6f1ce6239f5aff6bf82756f0c7fe6e45bbf1dc8cbf3668e4a32f825d6eec20e08b5bb72498c656ecc7d26ebcc1e2199b076c18e5d6eacbaa25c9ba72318c0e2a18c656e8cb6227b88c56e7cb462d588c56e6cde63375b973988cb96e4c84621d5b8f0749b796e2c80e08b9b871f18bd1393cde23798e4d6e0ce7a3495b7f2f98c1d6dec2426b6825e6ddccce39e8cb56dccbaa6dbcb6a0a8c7f22f4406301882a16dac84a1688785250c10a6ce493f250893e1f243d301d81510e5c29604283d20e55b5724c9b556d9cc3623f8a65279c9e60e35b632428b7d6d7c83e1e2459f15e867e1674d433738d41176c5da00f5b5b15e87661665b1f23c89b538ec0861df81f9321c0866c74bdf3218e392f3cbce1ed8bdd6d5c0ae0b94c6b31a8005239c57a23987661674e370a3808213382cd38ccca638f8c9d385c82e1a846ab1aa8e35170c58217040bb02e87c934fc92626d4cab34f8e1638c4c7706e8d3e31d8caa0785b5302b82e16d3c2da0b7801e22783996d2c02207e4e133218e111b4c28e02289120b240b316180b21b4893617849e327789e220e4df30a38df132bc582022891216e4c7f160808a24485bd1aacc7e32b469f1aa88221a75b4719486a16d0c28e02289120b14e0f3838ceb38f8ce96cfc9fa0488395123cb0e1234df32438b0e12380120b34c7331c8df22215b3b27c839129ac83e1fa8871298ca622238a696cdce7a3335b3323d89ad6cbc9023105b2b1eb8cd63928db16a7c70a2549a9d6c9d40e2569525603c3660d688fa26b49c327092ee4e289564e14d573888d55270c9c24c189524c049c3256895e4f649bf270888a26f42ef0c182ee6035b231ff8875184c64a1b6460718486061f2463727c8aa918ac6361ec86296c7c5821df890a17049ef27b89ea20e5b1b20282316c5c80a08d496f375896b3988d95220c96e22089696c4c25a3668e4a32f5b0f09688626c2ccba6c1ce62375468718f86850d8c28e0a48361362ce8a1ad8c8b3228d896c0c1f608c5aff1ea8c4d6bec5d619287161b65af7605830e6084ab327c83992abcab22278aad6bcc80e08d5aef3139aeb3378de63a2423b0918525089c23a1ee82256b9c11e0e55ae32748a216b7c8f226b5adb090810d6b5c7be1ed80f218b5ad340b902a2315acf1f48865043c20209d4107041810e20e5acb22d888e02082cd6b1c1c21225ac30a082a1) (packedGroup 6 0x1a75ddf2c69ddd1b3c9ee1b386617a1c5927a15e9719486997a4c07216d5e8f23f8a597a2c7fe21b5e872ca9ace25bc96e1da5e83219824279fcdd26cd827179edb7609c5e77164876e1a09e7335c8d9d76ecb3276e52e31b092e23145e6f1db896a3758861781c592781876d389c6b62b48c8b3228e25353c5f6353868179ac1be09f5e672e59e632f98c4d797cdae3a08c59796c64a1b55e5705585ca1b04b8f29f86c12e0cb8e2248b81771c7fe21f5dbb218896e1dc5da308581cd36fc93a0b94c7b31e8dbd732dcca2f146b31ac8d2174bc08a24482cd732c7a217d5ba32a59b4f2ff8c656c0c63e1ad4e7b1a088123084e631ef8bd9395c08616e4e5329d86b5392c8f616c42b70ad82b21704e470749c8138fc06a01c878502ac0aa1f24e2316a8781382c1d21e34e071bd8a1237ec6821ad8d7a3594df725c9cc937bcb4a6e84de71fd9d2d373c80e7824dcb768855d31dc4a231d48eb0929db9018c8ea01849e70a59b4d167c2962794303237859d0bbc3020bb4d371fd9b01165c57a165459b15e85990a7c2820a74cff34d8cfd347cd363474dbb3798db9358cde63584cc73798cc5356cde63564c6f38f8c6d329ce3e3294d3b3958d39371ce563824923388892135cce2235c4cf73888cf536bce4a36b4db73928e4536cce6236c4d6b3988d69348ce7a36d4d1339e8d11320cd223204dc33488e05351cd223514c973738c95221ce522214c6b3948c69248cdfa248488737b888536fcdf6221481f372881d36ecdc62074db736f881d36ccdc220747af36d87ad36bcdb21eb4d6336e87ad357cdae1eb46473578645320cd621914007320800531bcc6e0015c7f1fb884a71f5b572029dc5070c29a07048e701788e56d4c2926d55ae70a49b51250c296250448f0a6848d37cc4ca37c4ab30a58ab10b3c28e0b342cb0a382c916cc58216c45bf16085bd6b1c2966b942c30a382c10b1c28e0b142bf0a382bd0b9c2920b9438b0a583890b8c2920b842df0a482dd0b6c2920b64663162866116dc58216d45bb16085b9178c586178439b0a583990e3c2960e343930a58391124c29a124448b0a68489120c29a12044870a684852ecc29a6b14b172ec8b156cfc2966cf5e530828229793cbd22f39d4e2e99cc9792c70e2849aa5791c5d61cb8631790ca62284998978fca1278ec63e1a05e372678bc96edcbb66ed5e33289940578bdcf23345d2f08b823607a9cfd6f9cb3a6f94ccf3338e7a74b5e2b201874b1d2887d789c1d2788c0ea0895e1f1f49e1b772886532ece6232e9c61760cb3a7605e170909cc1784ce6e35dcde635d5e0f3688e6d353cd4e35a5be730781de6f95e0b2ea8bd22f68b4e6ea5e076f485f5780c16e00f5dff1d5887d77ec7c218c5df72ca9df32fb9bad77bce422f15deb4c5854d779c6fa7624de33788865778c7122b65cc70a39cc5378cde23798d2e15b5ddf0748789776c1d208b5dd73018c022315dcf1c88695354ce4a3545dcb37a9c62332cd363325dc708380ea08a5db72d48b7270f531732f84fa4c55d4339e9d4139dce7a39d9c09769cdd2700ce7a39d9bdb2fc9c014c5ddb64c58baa6f69c914c5ddb65449dca771950676d931632f5c0b2fc9c094c5ddd24c5820e2fc880e7739da653d5bc72e79dc27038d176f18d15774cbf270cc2466bbdc321e7879a6bb5dcf1f787122569cda3748dda39e8e4a39d8d5231387a217f80be6bc5dc776d8fae3ec9dc61585dcb6f09501771c80e2ea9c4e2f45dc32fc9c2976fcb5e2f34d8b3628c5971ccad21ad8a0271c5dbb1f88bf270c5c87175872e7215db75429db31408cbd76bc2d26485dab3758e6232e8261769c0ea08d5af71fd9af5768ca9605d8c661ef9cd1767c14a00f5cef1f89ced766c25e765db9634a5d93255895e5485d8f1649a91762c5ca17f5cbf1fc9cbd761cbda24b87c9760c1de6ef5d7f2ea8bd175ec1de0974c7b0018dce31e5af72dd9af56cec2966ce5d7703a875206c5d7304a8259040c80a03a81b606c8102054807e01d862675bc7c208a4da33798da175ac9be6604d7b39e8d79759c8467445d632ea9c4e757cbca2c59ba9756c81a0975d571f681de2cc8771387ce223875b871ee9b85754c8522908c41753cbae25c8bc9752c8523105cbf2d69cbd6bdc84e7374167083827e08d822e0599d490ced9f60ce9af5752c1e673f4d033888d01751dbf634a5d4339d8c4d74fcbe62cb9bad74ec64a20e5d373788de634b9bf974cc1ee00f5ceb2f99ce974bccb60985d2b0778b326ef5d273318de639b4c4b2f98b961f68b2a3125d232fb9d1f2cb8c1d6bbdaee09d5d1b1fd822d745cb2a1dc5d1320088756e0db8215b5d0f4ff8dd63988cba742c1d27185d071fd9c81740c0da0894d9703a9b15312c7723658da23988de63908e7e39b8bc63128abe3065cff03680d200f5cfb2e59bcd6ebc7e26eb5cf33988d15505c5921da540f1728dab39e8daa1eb54072ec8bb623153f72069c0934ccd3634c52e33a18d87)) (q (packedGroup 6 0x83bc0a624c82e183adaea31660e73a89cfd838c7de58e5c332fb9c3128cca32231425b0908259837cdd2836c7d221860d72038bd96b0c50255d404f0139ac1834cbee090810e3349b9673c9bf6098852a0ed8c25833ca8231460cb17286fa1ae60c7200822d830c7c636f8c6582ee0ba5b286fa5c960bf1c3a0bd5b1c6f61bf96c582fc7021c496bd82ec6f21c196e182dc9da29560b31fc884e2d687817afc8527af461718588f601c85bd1a3c7d61a360af23b88fe2f260ab1f7a0a71be8861828c1be044803d827c7de21847a71e587a62189c3609d609b1c08a76825dd92316879a1e888627b786b5764ce863a28d8671986b61e58861605c7f603681f208a580b1f7871275058072f582320cdc07223d861616e432b255895251a431f3b889523af43133878ddd0bec2fa0c783060cd98050bec3120ca82fa60543130c498096c9ccbe7649b2655d6093060819a1b6608f00c801a054608b45189524286087821a08a429870e425608b1c48706434608744d90a21bf90ed820c7d27c0607f24382c181ec9f20e55b2f7c0827169bda4e128849e1269a6e63c9fc66704b6f2138b6e6cb878181ac37281a586f670986e0f099dd81dc3726545ac76cf89f26b1883981cc9f20e343130c4999581bc47653a606b10899a5819c47648860630d382bd817c4764d559c711d960d63dc02e07e58d763d99c612d98d563dc4b212b98f5816da7e2f09a7574ac7da74a605724182c1814c07607e5f0f24e9f0d813c08600f604b1c38861811c0820228785810c8a622c8aa980fc86680ece763745f6b1f89f6980dc8121ad5f637d89ad9086c7c208686da80cc65a00f5b6b1fb9b6980bc07601f878580aca82172863e362602722484857d9c2020909f6609d60230458ab1807db366b6601b1ee87c218b60177d9810d05cc5de05c86d9804c8ae2e1462b03b8629803dc0a4f15bd72ce9bd5802c75206d5da30939da1030c0c23258e01801c24e20e600318f86bd394c70a18f85ca3945feb2109fe97ffdcf239f9c097fec73621e5ff729f977d7fcca6e3195beb1fe9be97abc5ca7ab55c758889525715fef2808c217fac74221e5fe72848bee3085fe3164996d7f7c66220e468f164868d7f6cb2e77c5fd736e8e6d389ca1218f8e256fbcb2a6fb87717f4ca1e308462b269875218a5fcf2cb8b2a57d5fcb2288b857f1c082797c90e0b35c1b29d85ca797461b7068861182c61a18287c924ac92e24a87c97f0cb9e750dd422185fbf05d827d7eec5921db5fb77839b7d7ecdc662185faf00383917eac73221e472b175872a18c5fa71f89b0d7e8c2460985d437508dd17e7c25e7e6ccc634653f36e593f17e5c85229086957e4c80626786217e3c9320b95f8b3759b967cf5f877119f836fd8cd179dc7d679d5f7f31c86457dec71254b5f7701c85c17dcc58a20e5f6f2ca9bad7daddea2195f6770d9acd7d8daea3155f5f7c09c7573acb9e73a5f5b2ce9c457d3db3671d5deb0929411701c24a09e5aef0928bf26bb499b01e82cd260c98226688c5543c8fe27688c5541c9aa2f64a9f28491e52a6ca9e2a688c553fc78a1e08c4207c890216e54fb0779e053ebcc6629b9f4e1b045573eb8802701855553dc24209d487717887c9155cfae2009b921559dea3eb880221d884253e9b92543887e53f81ee1d5874e5418a6253d85b628485926a55e733968c191a3c76a79c868d7d5c68679c8769540cbee34845ff3548dae17f81fe5405f4f3638ce209e5f4b0809cce2e78dae3a05f0b09c8cda29f8d861b0550b24285b1477c5263eccd1e39c465319486a53ebcfb23eb9f0a4779f4a7d395096c2db0a2195f4f2138b5a7c855130398231540c0be08d54cf17586d5477df0a7d2950a5409f0a4779f4a6bd94ce54187f62d69d7e5449f4e53d9cda3748d127705f5370b8de57d3df0a1fd9f4a2d691de4c589aa03c8bd61f19b15542d50a6bd84f65335f4b7c29dea07d85557d1c8121a25f4336d8d527325f3f090825d7cece6e7cddc6621a40d703582127b95e332a58c6528dca3678c5f3318f8d217cbca421d18b057cac7c608b5f272689dbd7c8c80e7935f1f1729b017c6c80e2688bd979bc7d21c1859279b5f1705c803d7c4c5be24086a17c2ddea074950253f87d26b38dd66e5896a1db9f0a1dc5f0f02b82e577addea0895f0b1d99c6247749cf2738d217c1cbaa2f65deb0399dea4775f0370d88617bfdbb626d5efb03982257bdcbfe7bccbaa3195eef742822d7bac20e75bc0e608d4c831ec9d6d001cc82001499726588c57b9c80e08c4b8f1728b8d7b8c7c608d5edf3618ddd7b6c20e08d5ed71bc9b017b4c9da2975ecf1fa9c051d2c7fa1d25ecb2109b21180c592180876d7b1c9a22f35ebb2e59eb97b0cd863365ebf77588397aeca763165eb7211886d7acc81231653f76cd9c164fd810d7abc7ae35585fd2a2c8c61958a8a1b55eab2f99ea72e58c597a8c8f26b788a22de5bd36f487696cec1166ce5e9f2a08c557a6c58e) (packedGroup 6 0x7199cd978bde2e14a62af2ca8d558aac75218962a71d181b5765c56e76582618a8d2b249a85924a15f137c486998a7c0e611382368a6c36a0d682127e3629703881ee089629304d82618a3c0d286481ad38cce3204e5aff0929afd8a2c7461a762870b499318a0c1d27be627f225803d1e4c1b21ce929116ac5aa1e4627b1d181ad6d8c7e26d88865889c64a1c886a187bca1287b61672009dfd80bc1366164e3f29fa251306c5928899f1d169c6828598c19023c5a638fa02e811808d89dc42e472627310da1a9717dc5e09d5fab7ea8a961cc882220986d61ef8c657c7c6ee7c7626f05884361b8626b2e0a20a66446bf05886bd518d4625b2895e51e546325589525186267192a1cd898c14e06d625f7159bf9893e24e09e625b2fb9d463074a6b1d38a69894cada32286c16d8cdd237a9b363448d32894478b1e19b621e2625734a856d894c24a2fb827a15ba24f0fc8529892c56a1524d571c28d5588fcb3257b61f7254a1f5510c9562549441889e22688f6247164a23d890c5025104d571648952355623f1f68769732dcca7f39611871db36080824a540827218ea1c56a0da82240c90216c4d571f98d55865c45a8025ccb1259fce2cc97a521bc43e86547fb1fe872621b4e432869a95355c76a367896a3558e4273262231728d4d6d7c88a2aa47eb1fa9b5d86ee22286e961d176c586176620b2cba20988ec9525635e7318f9e71859c58e2c6a16588dc8ee26b62332ca8c1d872cbee872622f254870a2b6622b1bd81628005ec31bd816209c9ec280062273618d9d873ca9687346cb06d86ca06851df4779c45888e1ba2cc97b1887c93e0b8621b22988ba2eea199851c8ba22c858a851621722688aa26b621322588a626b5b530d69b520da620f58ba20b2ca96050d3c8a616188b2162834d881c89a22a82920a389ae0d7600b03aa009880c952763453302082c90a2c2860a28531875c08287561ff124889216e61fb0b682de02d893d048c1220e661f72559465745c7da74561f3298998987bca1e55f616b2f9a16987ac88e22b8b79029c35e0298369879c43a6965e732fb950279c616b85a9e65878c89222b8a55877c7da1f996ed876c6f221861d724182cd7c5c16a7c561d324382c9873c73a1b7496f1f88b3225b61bf86f8e59872dfd20dca1c97f4cbee7f44a2f28b88c5872cfb214a61c705586e5870c5d6196496f1c1859225b886186fdc1679961bb2ca8b2e57e40a702982e586dcbf286cc7067506013223a01186bc37214a600329fa00186adfe6751dd4615b5ff32e49ff1869dec21ae4d8b1728d8925dc9762639c89868c2a60d6619f0e4888e0b3619b16187c9865ca1a2b5619304f814600f5e531fd81ea79442b70ad8369073c20a0735f2b1ed9f29863c5922579a9185dc0ea85d862d862ce7e73c85256f4cece3b4803d033dbd217d40cb07d9ef9000c0ca00080cd540c24a5404d8b2e58bf229d8d8935bc63e284895235b5f432848a1e4ca4d6f1f98b2a1649f4235b868121cc73621c87b21ee86da82ec83209f5e871f79e8576ec7e276e46031f58601781c7d678156c782fa0b9242c7025b1464715f8645148c90a14860c302da0c1818c06e818411704583890a0c7fe75f40630a080610c0c05a0c0477f1fa877d7f1c4da7f15e8b2119e8980cc47214b836e12f83e96bfc5263469cf26e68e7e6bf46e37178279177c6e21b785de80c46cf73687123778e1e2b746b71be85ca1ad411b20e811a1b34dfb18f8df9381c63e3816187760881a6f96183083823670b9cfd85fc63e832617b161a1732038baa1f2609b2fca099856c72e84947ef160858622988961fba1593efcfbe3fa90e22869161405e1724058b2a40d6177229889626e82f626c61732cc8b2e448616f03989b57ecdfb239b5bef1f49bed434cb9e6024fbf3ef8a122878fd93efd0d22858fbd85ace7e6fd8c19859c7ea20f878184ec58a22c8586229873684e6163160858a21087421a5615f160858622988961fe874e856c62218980ee26c61572ca9ab5854cbaa835614f1cfa125852c58222e88961fd87861e081f62df61473048839850c21e1f2613f84990a584ecaa61b5608b635849a636434f2a986e50c6c34e0b142fb82291350bdc75284942ef0be82f60bb999e0c6981918bc582161880a18b601b8069b1584de0427bc5aff0929afd84cc7aa09d612f1d19f957e4c6ea7e49f9684ae12a1bc8706426612b43086fa4255f97160858a7e561271608586848c0ea2028625847c73a162858672342f70be982266e82f667d5f9316085867e45dab76aa0d9846c7f21e16083820827582dcb5e725465b05a865a1b649df82d8a562778c651dfc83e1e145231df85bd147c522206851d265c97e26549eb24989ea23161130e2838e003a111845c2960e488b200f611322382c5843c10a0e2610b24c82dd841c4d62f461033e68f9673f60ff23e835683ec06e0b1434b0d2a0ed24ec93a0b740af02b82d983dc0a60b860f302982d9))) (q (q (packedGroup 6 0x96c45203a9b1608282ee0848cce85da1928ef8226096a2e6003853607e4ccf03a82266c5820a096880a8b38d1e8a74a6b09680ea2028a6a6c582260828cce051a2ce07e4ccf29a80ea114825a3334d1f0aa81f9333db16084820a8ef8226202a2ce8b9800e07e4a6b0bb825a03a8452898a17636581fe083820a084a19286581a206d81561ba872e29a8cce34793da4e793ae4ef87d29004d1f06d86ea068815626c4ccf46992ca4a0a3fe4a64a6b1f880ea114a2620bba1763658212082a19206d872e1ba81a2055a19608381fe2188dd26cd8d7a29a8d8e33385024c04ccf14081564bca0024bd4a6b29a850245f4a6b0559c0526cc24279f8869170d30a4c08a124bc42ef09680ea114a26222688aa0059b2e17080ea2029b1680687c28aa89b1096c45203a8d1e0bba19675d812a0559b16089a3be07f81d207d8a6a13d8f0a0968ead29acf4e3b982420808cce09c42ef03a84523479b2e29a8f8e0bb5b2f0a382920d642ef0a3829222a889a3de89b20bb4f8f03aa3be34780ea114828e0a488aa226880a6c582260d687c207489b218c82ee1ba8efe3e39f8a3a74d1f29a80ea114a262347802a00ca1260bda17685686ea0329b16089a3be07f81d214fa4068fea2e604aa06609682420589fa66cb6067092a065901d14613d901d8fecf0e13d8f51819ce9a3b18ee27b08ec9347c0ea7948d1e8649e7b0848d95096c24279e82596cbd5ea6ff97955d4c50246d4d8f09087e26cb4d1f14f80ea11481b61cb874e1ba81a2055a1968989b16089a3be07f81d207d8d1e363975209284f6487920e7b092115d4c2427e282723349bf65d4a06613d9fe6573606713d96095d4d7ca5e29ec25d45f8b1f89f89817c7e27a04d8f36397964b597625f782427b04d8f2fb824a7018cd26e59cf21499f3e8194d1f8fe939e4eb93e646993da817a0022fb82461498d1e36363fb8fe84f64d463fb8fea4064ec63fb13da3fa4d08d7e6fd9fe5901d3d24e887e2900e31680063ff0929ec18fed3424d4a0024d163f71f687e257d63f350f9cee50b4e4f1f889527368e4e2f163ef39b9c66836409f203823608b809e01aa0a189fc28e89f82c98fac06e8f9c8fa0b263e30b4942d8f7c4e273c851d8f6defa0398e360d663d72e5a3d32fc98092c3cb0e12145330839c2e09f81b20939cfd136c4da14c5cdf1fd9cdd3e2c4f23e263cf1f888611faccb63969c6271181d21fa635f2eb8ba62319b9e8d763cb2a59ef5675da560c599d52dfcb8a8468b7d8f1c3ce0e263c327d838d8efc20e6c563bb6e09ce163fd8fe12b99e521cc17621c882220a86da8edc7c209f448b004800e0f3839222b84898ecc046233867e8ebc5f216563ab8d89bd98e9c2028e8c242717639f1d59dc5059c166093a1818e6cbaa7c64993713a2d525ec99225e9c89388cb621fc8e21800c6f680063971f487718e4c7d21da61df1f8a1dd7eec7d67ee412327e812117fc7e617f60e73a7a0e553fc84e53f6103039a10169bc49669b602b1bba0298e3cb9e80a421b085821953ec7d653e638b19389fd8e1dc4a21963832d69c7d398c7b2398637f4fda37128eca3a2c161331c08869315db367058c52315881a84c637b7058acd8ddcbae2f6637337488698dbc0820b3636b25e8bd923fc8fe2e245ab79785aa0b346a716285821a963232f98c2159de32259d96418c8c7128c863671fc9c818d8df363a2635f2618bcd870c72e87055df577870257e635b109856d88fe23e5de63572548ad18d4c89622e8b858d3c64a1b7634b05c803d8d1db0630863432fba33f2858c2116bc5ae1e1633b34e8dfd8cdc37210a9a25533cb2a2f1471719287165335c8f09e841a3408cd91c7c64a1c79c8d8ccc73a72351b321491b18cbc712504c24250488617e2df8a21856771c496758cac9521b362178858e7d8c9db0a09663231c09635355cb32355631f0809ec1041c212041631b13d95916badaea09c63177b788618c4cb1670f5ee31ed9ee18c3c20a07982298c2c26e15762e32f184b60975db72ffa2d676d8c6588dc12a8b84dcb2ff8dc958cc7121c39631885dcf214a56771be96750d8e2160d85adf6eda2366b78c418c1e192068452302185218c0c3c665562ff715856d8bec3660d6898e0b362f724485bd8bcc4264805de32549de18bbc5ca8278dd235e9ed5294c8520538a5288962eb02082bd8b9c1a206d872e05e5c9f1f89c9d023c80a07c808d8b8c1a206d81561ba86b98b7dc364ff62db7be84264c547eb2c687e9898c73e8985bf36cd9bf18b5cbfe75462d37429ef98b3c2a68a762cb13d95998b1c5ca1bb85f9888c63e888601f8078dd1506c5025065cf70909cf538fc6fe172816238f5f0b1bf85ca0589f098b0c14e15562bf29b9f1d749ca1e8a49d2630862bb13f923d184c7221845453254895e51462b72278a595b6d6da1c486fa5dc56db5bc87025b642b703982b5799c70658e5c237999c2274542b711981b503bc0ee269862a11982b58acce6e) (packedGroup 6 0x3184ce01798c9000c096641839e244808a6d082ce00097fa0d0804a64740030259906022839e000a49e653400302599060e79b420ba80461798052647833e0d199366518aca2f088823808c9600040530259906022839e24482ce012c4e212f9939011c096641804a06e833e647804664f808a0e789120b3805216f8cae016c84a737405313284e264e4047012809664181ba0d499460cf991e247805a23382ea28097fa17c8052163839e031804265382262f0808201189666128dfe0a1cd3a03040c713384d2632994e0319b5906ec096641839e06e81e302084ce0af41bb0168225031c4d2653876612f8c7664e404b01680966418a020e7a49a925807a01282be1338225012c39e0259906280a49a925807a64da49e65388da01697fa0ba804a38d84ce23e8912651993e17c8aca0308d423808bc222040c301485f216698b61d7866607e802e0f4404b0e780966418a02926a49601ea49e65388da01697fa632804a030993e32ba2f61a4875e16a849612f993a06e8b0a0788cb21388bde6478b3e0d1a4a5030c04a0ba839e0259906280a49a925807a927994e1d980c23518c9a31d800264e85f212f994623e8999030c04a0e780966418a02926a49601ea49e65388da6d688e617c8a1e65188fa0b3849612f86aa64e405b0259906280839e83f9946233805a926993692580c20d0991e0fe817e62b40c30e7806e927994e926a49683f99466d082be64f849612f84ce64e98ca2c2805e2f08caa17b8196650405b02599060e7a062030890e244994e64f819261284be1338059025c3b265440430e7a07e7f1890e797899a0ba8042022806e0c0a49a0c6a41e0cf859665298ce65aa4ae64b828603d857a02580c63238c6a06e8df265745970ed993e651991e17ca3b20258d4632680c50c0c2ea0e7a49661698525fba41e0cf88de615984617c891e02580c63248c9a34e8dc21658a1a258405b632993a1d9805a31d83010c6d7fe0ed97f9030c06e0c640470e79fc638d84ce23289060e7a41e011808266182be0ba833e8ce83b665ea4ae64b891e02580c2259633b652994664f991e8ec85f2247a33992bd97a17c996992ac7f61e059870e7a4aa38d88fa241998592ac39e0ed994e38d88fa92959876618bc265e64a72f09945610e4a661283a261064a70ee83a664164a365683a6654649f1349e5d926e49a0f083b664d649b65283a66556497613985a0ea9849924c0e66bc648f090a2fd922db421e3647f91f9fb9716d3f67166237172863e88d8685921c45e03981a14b8ca824b85d632039d61757cbaa75763172e79eb1832c7e21bea4828c5a0c9920c7e22e588127505a031649a017ace0aa2a08dd235e9c167ac86b591fcd9235e9f1d91ecb6a8d964770918d21313db3653d479b32d9b967058dd6313879a21964732d79c9191bc80e059646b0899f2a187a0d5180cbce72489461806467074812a8c964632da9cdd917c80e860645b2fc9c0e915ce7e914dcf286b63af20380ea0398bda2f488f224a89b5333c20e70b8cce73f60ef2c69d7d825c6f282558bb2018631136c90e13658b7235a3ad5fcc2ea0bc83260c898b662ea0ee5fc5a9b60b9ab217c9a99913cb2a73e644b03c9b15911c20a0799c3990de17a42446037ca9ee207480be180642b90da429910c6822af85f590fc4764d4643b2ce973d90ce4364d5642b90c9359405d01690a643790d93e62ce93bd90dcb2e2cc93c190ccb2a4d240ab08480a990be42e64259a70ed99a58adc88a8ad642f64d83ae6135e8f87a9e8d90ad11a40b8b3a45b61bb86e97de5868b3a5eb6427083855d041c20a0415c9f727856d060c18209f64232ca9c467839d1579ac20e08da1820619e69907c3527315d8383588f27255bf30909d8275e879e6fc8cb5906c80e2ea820e744882620a87ca7bc80b209f55072039505234c04a23485f21d9859a8cee33a25943d70f5a0611e8cd7a7059b021e88c59905ca1e28495558b8c7e209088663758dda6e58db68b864131c388696f2dbda6f29fe5784de12309640f6fda341902cd129005aff2fc9afd901c826744618b2fc84768629c0986bc24686b64032fba1ad08ecbee08e60972a0863e82563ff71181d211c8b1a137624f6cd8d1289363fb13383e98fcdbda3a38d326fe62e71ff9f058aacb1a0a061a70db83e9477cbee47761972fb8476477615b6cd8acd315ca7a31560670dca00311d9a2d7e9cc567165f8b1bc88627cc8dd1183c8f616f45b318385b17a5c80221f4cab1d99b5a32a8b3d79fca4a1a758ab0b498a963ee3f250d52f706e81e13e3c5726564e5f11a8a6a0404e533649fb935fc1761ce8531347c20e08da182333c18a21cc24e09f47a72848be63948e5e35f45db1cd8871168c16209e87a6869408f03a880a21285a26da873e023862607a85da0509e952d0c24a71746ab06e87662c281e21aa8b41312c4ae12698f9129c4a6659448350e943650c943e3129429071c48207081c608a42ef06f8255)) (q (packedGroup 6 0x37084ea0a38d45370ccbe22582c6351c2d26688b770c599f913ae46e15444e732f8b760a1846a0608cbe0838d9614091fa3f88fde54982460598d7e2fb87ce200954a55a85ca82a8dd2344852613a84e636a42870839c2e0e2828636589be6c98cbe30080ae24e9a3e6ac840e6304c030b49a0d2ddc50213c94e90a1c182305820e70b880e0a1888a22888a622a8bae0598de62e2833f24a8bd50a1c20e203823683c8d961569c3a0608cbe0cfa0fe26d889622681660a1433f083880e08da0f20608cbe3518c010a1cd1e79a9dc60cf8b760a19571351c20e365855a2038d46370816622c8fda3ee8aa629e82d22569a09370c8b63f58aa629e82d26844d473fb8ff20594c0330585512ddc20e3658b9e2f98b763f48fda6028fb92ddc20e3658b9e2dd9e6239f9bf670b8de63479e6a351833e05d8dc25b68c027d694e5370cb8647c4c032f9980a3804b772f98fce3f5980a3ed41830838cbe0178c9215681822dd8c0237d880e70e8d9608d80da83c853a2e18dc207082be37f8e5e26d8faa2569bc65344fab69d84e26834e5f0838d96225889a3479e6a351833e05d8712380c7025464dff2eba3ad37dccbe3659ac22e78bf2140956a6029525370dbc65394d473479e6a14c4d430d69f8e0da4d3b0b9980d32cc20e9244c03017856211a8b762e78182324820e14e8b866f18faa3e98d7e5369eb236594d12e1dbc65384b77060805e0838b760399af25618b8613f85552e1c0e66bc958614e84f653c4b7732f931614e84f253c4183480818232491f26f68e8a719820e3659cda478496310d8961060ccb2324805e47c91f60839c2e3a98eaa0608de647b41833a98eaa1d18b764768d3a47e820e290875e142855611a85322c181827548afe05d88f22498b8622b8ab52ddd20234e91fa2e587e20838a423a98eaa21481823108b1a2dd91ee7388bf27508e7e3a0896a36d8d961da8bc617b91e1060c746290885220b883630091b21a581822c18afe23d89e934ec20e1d18a423a98eaa2148d3a2d79d5220b883630091b237d81827cb4d3b4768d1613c8cbd345c4662688b0532ccc9247c91f647992023a98eaa32c91ea05d873a14c846a1584cb37028e8a71986f221a4caf2ff9add32ac2466fe81d27664c9b17286fe29da0367a94c9717294f9324dd660174c8b29e8c89323c9ee2ad4c8b2fc8961321c00e0b34b0b6d481a1166c1f61e3405f47f859a4cc82022c2956e321952a1f78bb6155805e7a09582055850232f9efa919a485321c59a4cc8b0a55b8c8653b9e2247f81f6090a0165574c8716693322ed85560808b0a55b8fe678881d247f8c86557808e017958201487e22e6a2e2817957a8c98956055812a9218cbd017c59a4cc9dea0174c8716693322c29f6655b459b2ed8556166855a562459b0839c2e2c2956e3fa8fe647f8c8605d827e702882a20c88360938e7e3a29c861669cf2719952a5609dc21f7850253b886232fa2961baa349321cb0a55b820e2fc954e8338e8a719a0aa36595292c2c9661799fea2c2953d31dc5ca1bb843629fa22e3229b012edc56a153405f2038bb655b8fe66b3886621a955e1f7952a03a808e54f870e1bc957a017954d2f0c1f691e4bb71ff9cb654f89661798b0b7b3955e2b2c592220996d259dbea2594a8b1bd8a122f9a32228eca761e88e591a2cd661a247271c99e95262dfd67f94967759854e259a1665484967759952a2599526262931a156952e86f9c467489fe62c68b2a53495165478842737498b759952a25995267b39e96744951e2108b2a5458a121cd9e7254649676f0952a6c88842545a39e7909521188c8021889d7d258db82314491f29d8a126ae49131bb88e78b180be88d48db2f988d32e7a029233cb1a7d548cb36a8d92891488301e9e92089472b1cd9e951aac9da6d79ed11a4e04679746331ef8ba62a240cf1f585921bb85ca0334623771a15274488267bc8ae66ed8baa7609ece7599bea1cd89b62aa9efa22b84d62e245b70919f9e770457b267857916ac2427cf9b7609d459b801a45d165c14a183457b203a0d61ef8bce18886322d68b567dd44cb2e78bf27708d1631643fb64a832664043472eb89722f64343134a07d0c0cbae2e983010cfc33e66d82fe666433f0bc831667c431b1f19ad603c8c866c643032c1950e2c042877de957d06ec0ea3659e7a089820a81340c77bd8b462a640c32a189fd025c98a28e408b2ea880625e8bd9021c7d61dc407701d9b4901ec08616d405f2678729014c752397404b0b7893a2ed9b4d011c03200e82567dc404323b8ae229640030dc800264f88de01185e602599060e7804201282be0b0806e23ea019010c2ea000993e237804617980966418a020e7804a014804290783d60cf994e65197fa6478bc2247a33a25988d26128dfe632807a0a140530259906000993e2378046179804a0ba8a020e7a49a64da49601ea49e653899a23e99462b28bc22208dfe34e805263280c203c97f9014c05e6d6404b) (packedGroup 6 0x3980ea0b89d421be8f6a2a082d22ad9a111accb9e2fc86b23af47972e78c461f4875e203877e006803a00c9eda089825607e853a851885685387967d98ebe3bc85ca7d247973c786b31be9d41190c80e1909eda08d822607f81d21ac8efa16a8f5d1acc75e006803a08981fa1359c95190c77e430891e18b82c600c88a600a80e603a82e21908f6a42f855a3c7817a05898a9190c75e1ac894619046b3006803a8358bce7ca84d607e46431be80be3838d52376a0d90b1c91e1df90c218b840600688b200c889600a913611a85163e0864214d83923f482c61ac84d66f78f4205e81620dc84225fc98b11acc91e1df90c218b88a6101913611a851619085363f488b200c83923e09c9645583722a084222ad9a1d190cf8213c901d145c80e7c687c675b440714584062478df645545171ac8dd284c877d101c6b23968dd2247877e430862e3ef9c0a3a18d861c0a0da29d88c22189cda7648796205863e19086c21018ed23b1808e3af44072ae8bbe15d9dd2101851603aa14e8ef8f264e84517160909e82c90b5101dbc67028e7e73c8bf20a28e862e79c4608e8c2214a847e2828b3e38b8bde2218d0e101892225385153efceda6f1901e14e914e8d085363f446b32479c161ac8df6702915537dc77e430891e18b8eda0918aba725a1363db8b1a2ffa126853914e1ba8df68659b7240746b37009b362478aba1df90c218b86b28538f6e42f8aba22e803a229889600a849271d8f5e32c82e23e889b62568fa93dbc032229889600a9c96854855a84d89b62ff80e67be845e135817a35085520f781a11accd7a24788a62ae877e430862e203858200c802a3c98fbe415855a85e9b72439a1362098be2846821e43f8c62154817a0b981a20f7a29e1ac91023c0a22a3db46b35fd86b260b51030cb830a67e50ff1148551439c24a0918e99415d0e643a8efa0919f313efc77e1c08df722588b22ae877e430891e18b8f262958df614d8fbe6a9875a03a9b1691a84d66e14df700688ba2258b8a37d9b893c9c58200688a6225a0b214e8df67be9f2a0899cb2835462f41b8f26422905641180ea85382f618b904e41d89aa18f8f66826909282d84f23fe50571608f26422a0b24159b3670590fe71d8f1543fc20e702a435415d06e1bea0de4194f2741b8f26413a14e41187de1be90f62fb905543dd0fe2184f2741b8eba09190f63c950ff77a8f1543dcbee41b87de7cc904639682f67f990753c9c6f22fb8f263c590570839fc290d4f2777aa1d9247c7fe7449e9620a884243d891e3c99d12210862272a90e5247c7fe7a59d1220a90f6759877e18f86228e790ea247824636c8cd239f9c7641550f70839eda062827d247cefa3bc86661df88b222988962a88a562478ee143cca7638050ef7fa90e1430d0c24034cbb7338cba39f50eb2fc8bee45e50c33cb909b15a8561415dc0a3d7500f15a855d3fcc6f23f9df328dc4fdf71881d26ee4fbb8498ebd3cbc20e85e4c532fc8a763144ecb160801a00e803200a9bd282c8ef13a3c24a805477f3b28fba3cb877e4408fde43b88026b68ce23a39cce6e490fd3eec77e4408fde43b8802083a21a6f090fe8668b927988e7e6e59eee3b2477f1df90563ee820e85e84fe43d4fbb1df90563b28f2e0808fba43d8fe643c84368e84fe73f7a39e43b4fdf3ee90f62038fde3cb820e85ea19a4408b923f990ea3fae03a6b34fe71df9056160a0b243f9bce13b8b1a166900d3f7cfba43d877e4158eca160824213b900e80590ea3f0cb6a1664fbb1df84fe4154bc720fa1491dfcfba43d8fde4038fea43f877e07481f63f9477f3fa90fe3b28fba43d8bc63cb9f6a43b8fde40385821df90ea14d8b2a8348fc12f1cfea43f8fba43d8b9a3f7900e0838d4a43a87da2caa42271181d239b8e66831822e7198da236d90ee202a0da8e48bc617b90993fbc55a2ff80453facfde14e900d166c7f61664fe790890e93f7cfba13d90f53f6d8d6127a0893f5c3568fa4fbb3f68fd600688ba00e88963ee90ee07e9d668318b8a6e14fbb3ee91023f68fd643a88ba225855a725a17a3cb8b8a07f824a3f7a0813eecfd643a8fba70790fd3eecfd62168fde80e8fb93f7df9243c870e1c490c285390993f6cfda14e90fd3f6ceca22c8896305880e14d8fc23f690ee72da39e4308fbe8238a6680b4fdb3f68f2e3b2880e6bba0d283b91013f6c53a43f8eca09185363f0855a9009ffe4404fd716087f23f58b6a1664fd7403858282c90fe3b29bc6440855a6ff8f2d3f3c6ea849a1293eed0ea83690ed383c7de77949cb27288e22888e0e013478321387813edc13676a4a2f28f8a2d397db162029df9381c7fe2f24e03172859238143cf0f384be8674dff8fb9f59173c5ca1739f7d348c63e1a2cd221a24d5f1f589525334d4b07d9d19239c47665947af1bb85ca1648d5e36a87ae35a8d4a36188e537dc03a07e4dc32928afd139e0260b242870398d41060ccbe0838182305828611a84e62038236036a0f2)))) (q (q (q (packedGroup 6 0x3c9dd662f18ed20919d664489d122108e2e4324f1f2118fed3c3c29e759877e3c38ef20918f1e45e90ea7ae8e7e36c863e43b4f1f759855a3d69d1208088427b090e13c3c75e22e82c62259d662de8f072ca99913a4cb7a6644d8f3b68d8e4538bee091828644d82c61df8e924428bde26290cd3a4ceda363914e091828644d82c61df88ba225875e2ca8e2e2de90ce853a2120be9ab537dcb2a4424d8f0a18eda0a78df64558d8e4429af66f1901d37dd1361df88b200c88a600a855a3d08aaa05e8a7e05898c5363ceda0a191360a7877e4558bf27ae8e7e25a9d5614e901d35bc14e2964ce70918bee7e242870a7877e0bd8ce60a18ebe1be8d6e2478ef935bc2f63af87e22e6855a3a6816208085ca35b428733982f60a7877e37d82863a487aa2e58f5e42f86fa0588d8d3a4c2f609187e23a48f5e42f86fa0589f0209e4e937749eb23c742870a7820e1df82c63398df688687f62e6877e0b182f60a78ce637d803a22e84923a4828642f909e1aca44e1ba8fce7e590b50a1c02a11a86fa3c19efa13382853c1c6b21408fa13a4c01a00e889607ea3527be82ca18b8b9a40f9eb24004df715682f637d8e923c0c4f63c34e931f89c7613d9b364008dd28294df711a88a6225802a14d82e68f69f6a22c80320e48f063c083721e14ce70a782f685982c61df8eda42885ca1f98ce63d082022e6877e0588d6f6ca9c05339c55a2e6820e0bd90a216091568868bf27a7a02a1fd8e7e433910a73ca12e343a44e86b805d281c05e77d8fc9217d1122ca91611e1c2d210899e918acb2a190429f18a84fe0a746bb0838d950a7c29e18a82c61df86ba4518eea0bd915a1c0886a3759b9671881d235b46bb0b1829e0bd915a2aea15d1a9dc623328e72711429f0b186ba37d829e1a9884e2818ce645190ae1f785821fd8eea1e181d2772885d339c4fe18a4a07213915a44d85821fd8ee27438785252e04a7b79f1d1a9c62a1ae8df613f82c61df9146456911a1c09d3683645771c0a0da3768d523758d6a1f785ca18f8592910a2ed0a7cdf60b186ba884877e15d86a63c98f324518e9242b916e44687028278bee37f8dd640b9b966fd9c46308a3422cd8b222818fe23d9895a2528abe3e488860a98ce60a7a0426784f671609a921d99c623ba4f3322e889637d82c61ae86a62dea2123cc82fa453a1564424f331df82c618a86ba37d86a63c987028779d362184f27429915a44d916244486fa8368b2a71246a70b1877e16086a6429915a44d91621be8bee8278dd66fd9c467478b1a16690251a9c2c61df8f2645190ae45b87028278bee3759bf67f98c228d090da2808fe2212814e1a94f270b18f262f782460b1a2121df875a8219aa20be895242d90962fb8ff13c9c2c68848f262128eda0c7a12a1d69aa13c9c2c68524df70b186ba18a877e37d9d6613f8eea45b824638b9fea4364e2f2fb898b18f898937dc4fe4564d3767798a60eb9a45230cbf22304b3f2009eb51aee16618a82c61ae84fe42b46bb18a82c61df8b3e1f78d368768dd66e586ba71881d213f8d6f13e9efa3e446bb2cf8d361df82c63ba87de8768dd235e88b200c88a600a85023a884660e686b934dc62a0b18d36160a12e343854d34dc4fe4364d0f1d1814e79f4bdf212a1492cfc2c618a84fe4514a0b6e5a2d11aec2e6104c6ee18f85ca7c784121ae491f2e586b32fc87e2750462b0b1862a3d98502420462b0b190821df891e41b862a1ac4413104840210399e918ac58218a90461be87e2218858218a90461be8a0a3c5820e11980e6229802a3748dd635e9bf62cf908a0b985ca84b904e7b5a17e104840267e4b3f7489c463fe8b2a34d9065282c7e228246b30b190821df891e41b87e241d87021ac8f16282c862253cdd26cd89230589c051acc6b21df82c6247906e41d8702253892242246b31df82c624788b2420907641b87e2039858222990922a886b229da2126a69045253c20e41d90821f880e62188dd66fd9d228d08ffa155a44a11382a68848369248c77e0b1891e41b90761c0908203989221eda0426d349231f89eda43d491f4209fea41388027a59bea7b39b921ba875641190664228d6e41d48c32e5a029205cbf22e58a8231647970929f091acc77e0b18aba857906e1c090824248bf229d861a7a946433079bf677b462f3f684a26354517374a1d912be36270244077c094f50b1c2c6101877e430891e18b8582006803a00c802a19086b21e582f614584ae14d8fc214e8fca44a9bd24489c961568b1a8348f3112bc01a22582ca12b903e3ac900215687de1be94123c344af12b84f23e844af11d803a22e8492156a17a07f881612b84f23a844af16a84ae643481713c8f011e5d1124598f6e8549b7226a8f8a40946b319082c61df840620386b2205879603a82f66c59eda08981fe3d281d216a48171dfa3160b14797160909e6f18fc240046b33b882f61ac87de3af46430b187d2247877e430862e22c88a600a86423118bf22e78796) (packedGroup 6 0x918be202a934e71d8cd273c852a3e383f666340ab3e3998e2b18ac28d18869022cc0a1218c5e2099d1220d855a0918bfe20b8be258290224d4902671d82027da8cd233585aa5869b9673c8d520749c96854880e122808a098852a08981ce2df894656e812a0db80be02a8072383803e579816a04949836ff93cd118e4064258fbe118855a38f8e962608baa3978ede7c684f23a74e976ff8e99397e1523028c0e2659baa13c91c938fd0961568c0a118a4063ef8c0e2609c968548b1a38f8eda3b5899613c91c538fdc4639b9c66736a19609290e63a5808a463498324b9fda25edbfe469492f13d92bd118d0963ab8eb2901921a24b92221f88982487846225e4b031409221118cfbe2f889761188c622c08af61ba8a0227ae3462184983901921a24b92221f8909615691863ac8eae3028c0e27a8e3e482898203c8e5e1ba9f5d38fd096901921a156918677a9cd927ac92e25ed752488492f425855a4618fbe901921a3ac8eae3028c0e725a15225e9baa25188f2265920a4879c8a27a91b61f7871210c892e2188e3e374a1c64844fbf2ff8fbe3bb8ef24008c0a30384f64b5a15226584f24744fbf3ef855a425cbfe1524fbf40090963178bfe3028c0e13d8fbe13c9309429c7de8cb50a33748865427c2425028cb5425d002415cbe233750032ff922640095aa318855a4d685721548bfe209909657090567449611415c20271d87de6cd84063748712415961d425cbfe40c90360228259415c7de21886ea1c18afe29295d5307cc1e375502f7518c21400cbfe8924c1f1fd8c1d389c5ca2568e253fcc93e02e4fe72ea87fe71482813f8dc627e682393f6dcfe08a4fd32cb86a51b1c6c6178478b1fd8789307cbe22099b966fd825e7778c1d3f3c0828f94fbf3d58f5a4f989968354f932039baa7c14f8b3448d2523ddf424c745b323d85b10d7c35e0c98cbd067c19e06583e93e0c39e0ea8e3660c4f6f3db83ba0f083a666b4f6f3da986a0e8987d3dac3aa0ef985d1b8cf6a59a467f1f5941519dc2421b8467319c98966a2867a6a5467319c9aa619d98a519cc67219f989d3dac4fe5d94f67610a42d186c7e21869ea93d7cb2a8914e0784b9db5030cc0e030499384b8991122cbaa76043cf12283cd276cbaa38140432768041122c4be122434f0d382853c9e13a0a14e232128e213c3e11e0a14e931fd94fd0c4cada0c4a0d93a0df8671d40bb0b980b702d80b937dcbae24ca0d5363d95a0cb8d8e0d29801363d95a16bc2fe64c44c7092a2fd0d0c34292241cb13181ca123433b21285ad0c2c30a0ce83320cb98190c2c2fe0c3830a60843270c982f20bf830e66e432736383160c999f5363d9960cc999d0b0c2c20af888e7eb4d832cba439013c8e20134d6f0948389339d3764d98b2a4dc4c9b0399ee52a8c80e7b64a6b07e803e0848de5281cdf6453429f22c88960a748cb1f685ca23245a318f86f2168485f1ed9b4d205cd823a08c990a7e16235b829d1dfc24209e47432e7a0ea6b6451703a9b190fcc7de7c78d7a14542f770d88690b1c95a762429f160858a1d088421a642870b182860bd915a0fc91460a788163d4855a45c8bf21df9bda8258e8a4369c66853a0aa42b48170b182860bd915a1df83f245187021b0ddea21a43f375983f10bdc3f20a1829e0b1877e1b09d6645182f6759914609288b222e88a6225820271da082334911a73c884e6bd8eea3fb9ad277091711b0c29e0fc82860b1877e3d4855a45c8bf2759820e45182f6886880a42ba38e84b90d90fcc2c60a1877e3ba83f245686c285991451b0d16e0918bee0bd86c22f78fe643646c345b82f60918bee44687d27e290da45b8bee446a0da3759bf63088a02091858276a812a8a242f71be82f642b43f30b1828645b8eea091877e0fc8bde38b90d915ddc6681243f30b182861df916e3ba824638b90da0a783f27fa91450fcd16e4468bee1f487026f9886240b8dd66fda34214d8fe10a1c29e1df828621783f23b8870215d8dd28f345776cd9c163638efa1569c763a643f30fc885e1df829e0a187e220587022188dd66e582460b18e9209781d215d87f678886c115dc7e215d8ce62a845771f887022188dd66e58246438912215da29242d8a6a2814e932f7a14e88488ba2258b7a1f887022188dda3548dd66fd9b96091825e3a4a3427118a0614d90153a4d0b644885ca25485f61d9997d2a8ddf643246c3091858209781d21e38b1a2e69df239390b50fcc29e21782c600c802a0fc880a85380ea29aa176823a4867b681790fcce921df829e0a1885e20587e21c088623749c16363885a1d688523fb90be217877e0a187e22058702218895217282c68848dd23778e1e35e88b22298aa222c80320e68a7e2b686c20fc9a393a4c77e21788161c09975363cbf27ae4817217877e0a782861f888163a29c66218a0aa1baa13d205dcf63d2855a2059165217cd8e0a182c622e88963c39d662f1885e3a44f0f0b1877e3c38f253ccc1d22c686a5)) (q (packedGroup 6 0x45811f047827d38fcb961e0cbf20dca21670346931fd884e74b86921e04d870f09a1534dda2262083c26904c8732183a60ed98ed321d8360ea9839312c38e0e2888e32143af0eb8c4a0f199a5312d8620ec98712b0cc4a2b098dd338db9671b493f1939ebd24ac93e24a8325318c00e63d410b04283d1307c9726e744b763f84b212d98dd303c24a78b9c7523ec8fa38d43fb24389990efc06e0af41cb07288390eec41e61b83be0ee98a50c3c3fa0c382f2644485f2179b912d9c1f60894a2b52e895251b49d77b682261fd81f9235ce9e0cd8f95210ca7a13246bf1368fd62f3445702686be50e43370cd84562fb809a08388d6352884253194a2246dbde0749e1d210c20e35288427079499235c3361158bee02685ef17b88426f19435210dbde074879b1e69c6117bd4c650f8476170dbde0748fe10cdc09a11583362ef9fda63e43372fb8b9a0838d4a0cd880a08b81d290885c10cdc3362ca85c373b94a10cdc7e271186423968e6e7059c663689c0a21894a20cd9471115c55a026433717ba391026c09a4bf917e0918bee30583362109df613f93fe77c92fa4ba8dd23758b1a1fd81f63449b966fd80fa7209fa230892f204a813628085c232f845680c466b74d9acd11fdfe61c39f390cdd30620383364c3824611f9d7e4b984df2c6a19511fcbaa2039d7e6db8b1a6ec92f90cdc2462fb8b9e79884ae73a879a39f87de1f49c627e88db24bb92fa074866a6da92f1026cc1609b833613791c652a884213f944e3dd8f7e026949207d847d207dcf208e447f3a08b1a71d8cd273c823a11c80fb1fd8c1d026cb9a0928bee08087da2caa422711864247781da0758e5a39b847e6cd8d125408daa3689c0614a89d603e809a246876a2358c79137c3367da824a08091ce16a9c7680581d23349b362079b966fd8dd21378261207df6a52644df4ff8bee711886621a8c222c687ce19e9c8251f433709b8c0e1578d360cd8bee0908cde3184337090833673094b10cdc80e2fb82420809c7616a9cc23349b3633881d23e88f9e6e59cf225a9bf63749fa208e812a11c8d8652f83460cd94a2820881e1ba866a52184de2c68b668e48a2a7a644df2f39b8613789867b9853683e43373f08b6a91e8bce6e183367b94d876b39fe6528a47a5214d377258cd72c68e81307c4de14d8341303d1c60928c0e0929c962c6a19646d8b6a80591c1303dcc24754be36b69b363499bf91afd1d24c294ae71d82023378cda2048be22fc85aa36194ca077949e3e68f968549c9623c8b4a7bc8a9a6ea8a6e52394ba1c086bd210cbbe2108c0e307484313d92e650e82022e69ece50a88022ca9d12210887e5089bea1cd941e2329425318dcc250f4c5f11d8c4f09191dd307c4f650b4c0f30384f67da92e5194c84a1944c0f4c194366ff94c116ec5ba1e34c0b2029e452fac0e6117a3da0d688fa0d94b7f1b586da29b81566ba8c5927bc4862c38b1272449cf039880275b845e7be82120828d420209ece13381f90acc00a0ac469b11aa2a50acc45e0ac8d4101cc83220a814a1c881761a6807206949971929dcd25ddc4e25d49832fa89ce30843af3db99be68683ae62244a34c194aa3a39499126c49a12899e525dc8062ea9e3523bc9ee72b479f0008d351e2c7f21f245272018625112da3262683ae674404324988ee010844a26d44631e78c4d073c12a869408b022909611a84620918be23ef878a425808a0738476302848641589827f6855a1498d123968d1a33189762ff8c622bd8a021548c260f88b1a726862d25dcf4e3d4897613c9305260c55a3028baa8549f1a3c39baa13c8efd1e2cfbe1189096156808a07389822ff878a4d5824677c93fe307a4291e2c9820918c0a2ff882e2f8882671d82027da8cd216a9b9673c81d27e8878a04a95fe8208db21ba866a57486a2292a40253a49831568c0a20b88262ea9c968549c263c38b1a6ea8f0a3ff87de080a0d21018fa61ba87064018a4a05386a1073c08a2099d1230281ce406901e3e481ce2099096744960e407855a4d3901a02284623ef824620b898207489961fd846a2df9c063349cf29008502538942e25da29e0f88c622bd4b7f055816287395e1265c826744960e09195f68fd9fce6ef49832099d12073960e7be850250b41cf02288264259d121568c0a0738f423ce8f922099d1215684f64f341cf6ff8fbd022d0963ef808a07389826ffa1522099d121568c0a3038f423ce899613c92fd260cfbe118909602281ce2099d121568c0a2ff84862df878a0748fd22604b7f2e08b7e2ce81de90899c66584b7f13d97a1073c08a425855a3ef8c0a3039bfe0738f463d29fda4f6a15226584f24c041cf3ef8462425808a6ff855a2ff81ce7f684762df938a7368dd234482392dfc25a15441cf3ef8462022824630281cd2b1c1d20898c4a3f58ac312799c9073dc962c69c461218e6e6598cc6127825d05ac70e7ec9fe5049e34202ae40a396408b3ef84624258c620228826744855a) (packedGroup 6 0x838aa232ca0f62398e5e06083721e189c9239c7462928d0e1858b05072c53a24f81ca7749bc64d241cb14ea12e214880e44996067938f4a301864e07288e5010c80e1c88a2a08d82261f0820a38ea0521a7852601081b528ac0ea85b4a272378551288c3723b749cb0cd949d17bc5ee527493f6f78aa201a880e0d1885284b853a07e80360939e4e3d28b5624f49c771d93c126edc764ef49a771d93b9266dbda7038b965eb49435ec9bda5f049332fc8bee5f0492b3eca1ad240c5428b58b522dc8bfe84b8a422148e0670f9406157864e8e28d6e20e48e39008f8a8d648df1d18a4a343814e1169c1221fcb0631f861600bc02e0fa48332d7a2d50b0dc7609182c290093211f9c08a7bc47bf0588b8d1e8d3c673b93bd17cdf3634b44b31d184b1165ca42214874646c85961a545b74f093be7f69349169d12644a9cda21a96fa1ba87025df9e22192a1c205c9d3115ecbe62e79bda39f980a6fd93828cf93228ea87024ea80ea05384521b287150c0c3022f344cb10da48d12cca4246c8b06754864e30744470509d9d0b0dada4f0407b01e84b2595422b07b9d0101ec22a5d182c25cf807a73b97350b0d2760b0939608a97466f781d21118cba5d044470b093966f781d2111853a572444749d822a16d97450e3c24a86242c301e973608a9746774927508ac22a4e5838e5cf9c962c682c23a097410e3c22a4e5807a7da97350ccc04e7bd853e7b442c308a9396092810e6cd8dd23349cf201e97360b093fe5cf42c308a93960cc965682d95ca14f8476111953508ac4b2156965501ee1665ce82c24e5927601e855a5d18a7a2e782461328782572853654d407b0b09396744882a083827e0559e961ba8802859973a43290c659585da6fa8cce063971e5b0822a1728a7e01e84368949a5217c98250b0c80277f838e595880275997425ce82c221f9bea1cd971e08085a6399857a5cf84f614d95c9169d6c2172973e2e687e636b42c3759974277186226fa86ea1cd97465b082c25c7457b8d0953512cc4b213b95c912cc4fe5cf83324e590ca431a46d111c37214743e729e84367e9438f0e3a1665ce438f2f892750ccc56a8c2430728a94c10b0c5ca2f982c10bfc1f274042eb17282c305892e10afdc02396421f29d8be6284863e1e88d6639685a5086ca1a8794097200820e08a40771c1a09d019c06601d8dca1524077158806705d81aa1ce846a06c81ae01980960428a9601d410b05d873a1b79cd220ca3b5025c17600f821a82e817101dca9229b873a05d846a06b812a06c804e226820e75d80e609f855208f88320f98f762c187b21ef89ba08b9c920748b1a01d826632d8cca3448e7202590326df9039025c4ca11d823a45d40773ab84f28394063004a051013c46a14f82c201387467cb8a422bf88fa312821e0398bea7c381b1013c2c214f809611a8c160c1806201383a204283b9018c46a0c182c214f853a23e8e360af9aca2c18af6222873a01d8ab5013c46a15a8aba08782ea039836a2638e5601399ce67799c223784463418dc66b88a2266c89c60e3404f0bf84463428cea018982a0139a950bfda6660988e201389ca33b9a6a384a0726b89a25087c46a32f8fbe034821e08882fe2dd892a0b842ff3ef99c20cc82fe3f499d90c1cc32289853e6d980963a4853a0b0a1d60749d660c184b2070832d12cc53e3e894d65379e6e534432f12699ca12c9a7d0c1c46a14e82c214fa1d62899b660258c323a48c620e483d23d942c331282c230f8c320cb853e7be846a14ea0562898a426d9809632f857a12d853e2908a266d98c323a489023e994d653794d23d1a18e53a42c37be853e11a853a24c8af60c1a07a0b0893a3e5430711a89322bd830614f853a7be82be089893a06583ae0d7493311a8c4a15ec53a14f9efa73181010c1defa11a8b0614e853e7318c4a040c31632f409711aa00a040814e14e8752025899a2508a427cb89a624c83a20c141031d4857a11a825a04044bb64699662c381c266484ba6344fe302ba0f2068432f0a181aa05d804506ac58a06a43170cb83160d28b770bc8b750cbd9c20cb82fe6048fd30d299a13efc316670832e60443170c88316609493324c834a6b981b11b5c58616286d60a14fa314e8fa13e6c58616282861ce8f993e8cc4a538494311a87462909b3e2bf894246c4f9b1b59b3a6cf86d93e5c3ba0c14f9314e8c4a4764f7f2bf89262c1440b68d9aaa1029a0506ac5863dd8285054c706101402f06aa0222bf401300b8012054430732f995a64c8d460c19cc66604f771ce86d93dbc01600d81f9040c7520404f4b20383466e7a35e7244f4730f8c367c84f43088a1413cecc4615940772ff853e14e9efa0398bea7b8a0c26d38ff27c38dbe1fd80769214c4b15c8c493c2c02200281f93bfc1de6c49d550afc2be0789d010e8c0023b783a26554edf00099490e8c3a26454c4b14f853a81d859e3128e9784383bb0ee990a8c0984d0ebcf6e0eb4e3f0918e3d397c38a))) (q (q (packedGroup 6 0x14d97a657d9bc65ea89ea5e884de72549eb4a995f611d97a60919cca477492b3128666024892a4a949cb6fda33d24ad7a623ccbee235c92a8cf487f81ca3c27bc4787091893d1b3cbf29159bd907bcbee27a41e7080879505be40e39f409301e804202492aa05b81ee48e81e61b392b282d87851b3cbee1b3919a1e8e15a71d478713b921507bc7864ab81ee4ac853e13d8f9107bc0924aa816e156919a1e192ae1f88ece3b49fda48587a27368862496870220280ea788928e8c381ee7c59af91e8cdd23759b366fd9c068d0850205591ee470814e921478702492aa05b855a4669c962c681264ac853e82d9ef647ba07248589ee8194127092812686591ee14d92151cfca02073416f17b816e48e81e61b3ccb213e91c105bd2b617b820e04b92ae14086ce470815605da44a05b412f3b38ed291b8cb204b46cf02492aa14091c211780e606c86ea1cf8722920925a362928d17bd19a72a92b513ae24e374416f496a0ca4a34093024816e48e81e63b38ed22648dce15241e713f92ad05bc562024c16e46681e64ab8b9a15692b63b38ed211a86ba35f8091079c16e466804e3b38ed216d84e905bc16e7da92ad05bc24a01392b204c9cc24ad41333b38ed28e68dce04bd1c213c9215024d28e7ac9259010c786010807a05b85ee02484fe158820e3978546272a07655640930838246417906641690625a1855670b88f210a83721e8959a91b968a1f888623748dd63778d126e58e1e86b851e1408bf62fe847a5129efa912a29607481e658e826600f89521b3813204b80922b68a0e29c8c791e8c49615145ef05b80421e1807a1e884fe13b85620e78786010824601e887e15288d627297ba2fb85ed272c20e203a17a32ca46e7b6889a22a82920a38f7226eca2a0c348d7443911291b97ad21fca5215095fa57785f317c9bf91e8d6861e8824605388d65a38bee21f968a1f89fda56688f22188dd23758d126fd852a30885020db8a02512844e8fe9ef923cc7121c0963a735966d21fd066417a46e21f48d7235a0b621fccb256684f251247a3419905e08396922fc9bc62e7959a602963a0539c2e6d580ea1cf81ee0799e02069416f010807a05b87a215348334ff9689126ca4a1d1845a343814e126a3fa29287461168d0e6d5887d1e8c07a1e185b7292820e1d18d0e05385b505bc7a213f816e23c854620c911624048f313f824615188f2556893e5ef48f384b88522038b5e7c99e4e13e8f7105bc7a213fa12e13b816e8b585422c395fe4049d611e8c2461e88556417893e5a4890215147a31e888d75a285428b247a3417899215096926f195991e1c042157461771d8bee7e0a33d17bcace344852a08e824610d9bfa0df9d9634a9b96718805638c92f516dc45a365887d14cc4d67ca449b06d81ae185a0222be43375f09dd24f0416f053845a1d18a4a29491b22bf8f7e1938ab5010c16e1568041072d7ae55681265ee404301e816e07280420cd849a0b0c2c214c449b1268e6e16d93fe3749b36269a34227145b75eba3425ee45335569f6a4c842c314d82c1126dc666e693fe26e433714f853a3128335124c49a12e433755684f653740430729c962c684920cd88661f78042725a15215c84d63639efa7889465010dc9685488f20228b8a7bc9bb622b80422aa44938548baa2038bfe14f9ef66eda07265480ba64c83ee3e341cb15681c90b0c5b673d97ba6ff95fd072c1ca013849214c93fe3749b3634482c114cc9ba5ee955a3348bee914449311a814e2398699072c04e07243373748dd66cd9bf671189c50ace39a64c82b29118b4e12484e265942b302284567bc8aea36341cb8e6a152216846a3c38a2636388d6373416f01e81ca0cd8532083824670b87865ef87e217b88623759b9614094a20399efa07484f658182b207989ca05b9d7292145ef5ed86ea1c085ee5df478708385a61f8899a3a29c6621886ea17b86ba5b645ef70b864a05d81720d3827e1b6a34e093807224d8aa622d803d169cbf25eb8b9e60286ba5bd457b1f39dd90cdc07a072804e14c89320cd97c25ef9bae4ffa20a3748d1286b8536558453314c93c67da97bd14cddd21e8433711a804e1d182466f19c0a39f9b9673c9bf60cd81d214c8c2214a8266280836e04a83b680282b68a2818231f83e914cc20e70b911e448960214c81ee0799e010cdcb9e6f1804e091885a7be857a0cd85a614d878206045a714095fd15ed7ba140949d072c1ca1e185ee24c857a77497b671d8cde6cd9606374a446169457b4f093ba15e93c517bcaa20349bde01a8cb20839c2e09185ee154a446272893e06049cb44a912600f493f2e7878117bcaa26f7806a32c86ba08389322038bbe114853607e86be00d803a0938d1e09f81765b699d617b4787072853e102878631293211e1ddd25ed95620808f8e16a843a0749efa528440b14f880e0839bde2a8853a1ae8cb2397806a83c81fa00d803a0938d1e09f81762ab96da10241cb11a81ca20383462168566) (packedGroup 5 0x7280520cc82c24ef96f61f794110b0c7e22188dd23759b366fd89c67f482c10ccc7064e09f6a5bd41cb5e997a213d95f614da1ca554401707280160cc855a5ed8bf2759979e137807a10297ae2668b961ac8e7e1c19cf25bca1ae09695550fdc16657e433307283325ed97b209184de01ea1ca6f1955614d95f90ccc55a00541cb0cc81ca3118016137807a0fd840a26685a63a287e215d43f77598bf26f68e7e73ca1ae0ff43330728016137807a3119bca448911e2509bc63a2960271981661f3880281297a5072c4de01e81ca75980161568331072c01608384de01e81ca2009bea15685da75b96fa5f08ab65df94a21c28e25072c016137807a15686ba2b397c1005cf3a07284de01e80162698cd26e58a2614f9555005c1ca75984de01e80164ed870e06e853e4c840170729d66137807a00583335ea870e14f81ba5584017072824600541bb04d8a1a0dc842a0f28cf233e8d1235d9f4686b40172ff84de01e81ba203a0b675fa1521229ef614f8b462519bb60cc8a2a08d822607f820a0188e3a7b081fa19c801600686ea2a683f655141bb137807a06e870e1b041bb75984de01e910644282027b0976e06e84a603a825a302955225183f5129d7a25bb89520fd83ff14f95510fdc136286837210a8ade0f28cfe38a41bb137807a1ba8aba20280ea175a1c206e8625072c246137807a07297b64f197c224c847e5ea9bea5be870a2849fe63968e6a3448d7a387852a88a977e1cd9dc65efa35625483f62b741cb09184de01e81ca4ee97b22fba1ca555853633795f9072c24613784a62009bea18889ce7a5a1fa1ba873626f81ca4be89c230041cb01e81ca8c79779072c9be01e8a127f98e5a39a8d7a38781ca11483fe87da22a5dd43ff2849a622b483fe68341cb26f8a62072a1f66ab4aaf1f88169129c4de01e84a61c3886a3748dd66cd9bf67f989c5129c4de01e97a62848aae7f9998a14d8e6e87883e257d8cc6121991a1299c612b3d7aa5bea2b27f94abb1c3870a5bb4ab72ad8a8229e97712addff65ed49df2eaa0ae2774aaf01e8a6290599892a4dfd247b4a736f692b5289c2468a4410b2a581090c0c3028354a0f14d95f527ac24a2fc8b7d249c9262f644df7fa866602492a613797aa0918b9e6f195f614d878255444df7fa84de19980925e7804e27a955214d95f6283a39a13c9491283d7a22e09cca66449eb19980925e98bee15693b624ac37230344df7fa866602492a6091892a554853e)) (q (packedGroup 1 0x5e942b31c186b1072c0168598246137807a07293c624c97c2749956214d9bfe58141cb0918016072880e8e69d7e854a1fa0ac41cb137807a) (packedGroup 0 0xb0c336)))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,44620333),(1,256661320673644413977103364),(4,27425580685),(5,16521179211805),(11,2227091389397523830920),(16,14581570246685),(17,33612203678),(18,34291929255),(19,66446017),(20,8742313105130081),(22,32805067445),(23,33868019756),(24,7473129860442765),(25,8493682806039690),(28,14252488078981),(29,47270107721),(30,28507678796),(33,23380213666324),(34,66975412),(35,28642218658),(36,28479629388),(37,30240745608),(38,15415752849960),(39,8774262012587151),(41,15973834904228),(42,51169745434),(43,44125839),(44,32130567823),(45,33074269831),(46,33077964967),(48,8988608013636778),(49,2356526289996444697762),(50,55929513),(51,4088545417140809),(53,33464592519),(59,8494029635676841),(62,4403020794767691924),(64,8210076454176812),(65,4511353542591453828),(66,34288803487),(67,74989082),(69,45176463),(70,8812546558604431),(71,11772410535051),(72,104107),(73,1958836056758701538844),(75,17139645589532),(76,8989158434449436),(84,1750498181369313814),(89,14869492745375),(90,8605126668365),(91,51438215725),(92,27971654791),(96,13285988580908),(103,8317897447917705),(106,63276686),(110,7776058497565),(112,47277717),(113,29038306952),(114,4547100795370776605),(115,8315629703550477),(120,23129574037),(121,15187350047),(123,8604455579728),(134,2180901341380694268457),(135,2079100252195221708365),(137,75912),(138,92805),(142,42177160221),(150,33338786477),(160,34290919649),(161,105667),(162,42176366106),(167,17349579479747),(168,33484826837),(172,4476746175126089),(173,32401085068),(175,99942001),(176,2347284021674618431517),(177,3027304756852862243336),(178,15692244011652),(179,15692245060228),(182,44125830),(183,60379303),(184,30914203270),(185,60378758),(186,4476809789608479),(187,21247109770),(189,75285072),(190,4476030499710358112),(191,109189),(192,4494080633421258914),(193,2328765782133532840488),(194,15966584508457),(195,31182112809),(196,2039504472368259120),(197,31318951977),(198,8707407369835177),(199,8458019400897052),(201,15966584522793),(202,4042273701683843680),(203,32795871285),(206,14872049166469),(207,8777846451187862),(208,7614484749306516),(209,33483509464),(210,61165193),(211,34154317454),(215,8174892081563692),(216,8742243840378504),(226,45176458),(227,33319455),(228,31452124810),(229,61429389),(230,61429386),(232,16241463478317),(235,8315629300946989),(238,16241461893165),(239,12392635386505),(243,24069884554),(244,14041897835146),(245,24205675145),(249,17075307039),(252,7572182309449),(253,1135364030138081603528756),(254,16860476164749),(257,3418942152129046),(260,6023013256266553929),(273,7226149638314630),(274,2180468788219767463981),(277,4548404750405680168),(280,55455268381),(287,16806888013),(288,615326644445107032555540500),(289,63531187),(290,66974437),(291,32930621074),(292,32796395573),(294,8494029764647583),(296,4475466720818556968),(299,33342032),(300,1197069057254010044630156),(301,32792193077),(302,24202209842),(305,13036183583),(306,7778337046045),(310,32927468181),(311,28507996756),(313,12393574910596),(314,24274362711578),(325,52767892),(327,82338858),(328,32935873173),(329,8775229331048584),(332,64875189),(341,25814925356),(350,39367189),(357,4566138296718431432),(358,32805062837),(359,62216363),(360,6676412644890),(362,4168363028),(363,43541033),(364,16040147130565),(365,16589901879967),(366,2254617674341779843204),(367,15696547383940),(368,17132523119645),(371,276136581428261460399113226),(374,59088543),(375,2198916836179791387780),(376,15833181032070),(379,17483242711068),(380,15192072257),(383,3886935003025809379910),(384,8777687631960649),(385,16936316799638),(386,16936318898838),(387,16040144767620),(388,27836910734),(389,16806861343),(390,4477021459104336),(392,66974433),(394,2256100638001770581),(395,16791486146613),(396,1178151776705787165770914),(397,16524812852395),(400,2256100638004924504),(401,13940306100655626),(404,8318176627595403),(406,27971652747),(408,16108059989642),(410,15192074817),(412,16245765249101),(413,4473216580110),(415,23380213668425),(417,11686719715051532),(418,2201562038254711820),(419,2093475991198667276),(420,17414663264421),(422,16588959193224),(423,16245767637132),(425,16807639572),(426,8460705119967404),(429,11759152459977801),(430,103071),(431,8773300747840137),(433,8424898512916102),(434,16451784218760),(435,17075296797),(436,26488164517),(437,62496963),(440,8953900371606604),(453,31998188233),(455,17555867409094),(457,59088585),(458,115407),(463,6204359997412877),(464,8743776960029),(466,63292105),(479,38394411534),(480,17076607514),(481,33315357),(482,17144223206550),(484,2226874088374057081884),(485,7775923224086),(486,8743773551124),(487,16240656586797),(488,4406445479330335),(489,4477020377225801),(491,1625442279587082179094),(495,11759356336706079),(505,34290916532),(506,28342679304733),(507,8742245595452099),(510,30256766665),(517,14786179920862793),(519,56001586205),(524,6349808593940031552),(528,17075300893),(535,34291965153),(539,6633282055435485741),(540,21380015758),(541,4439649310021332102),(543,34290882731),(544,28507738309),(545,7011619336587609122),(560,8743634639433),(562,1118157802722487996950),(563,2261314412278063597580),(564,8743768857161),(565,8606338800157),(566,8744171510345),(567,17143551859373),(568,16794278426),(569,8494029763336841),(570,17077420575),(571,2301077618371229992090),(572,16806861341),(573,2217290288727562934302),(574,31317904021),(575,8883330581113012),(576,4602589855015332514),(578,7895344994361935),(580,1580338479715915822043716),(582,17132515797533),(583,17077420624),(584,75013663),(585,17144230039256),(586,32004639),(587,17072520194588),(588,17488625595988),(590,62738599),(591,33315354),(594,2039503990122388041),(595,92577311),(600,8743777786945),(601,30244114476),(602,213845),(603,4263986240721461),(605,4602590409605350562),(606,8736598764055068),(608,28432179451418),(610,4406445474617882),(612,8989434393762466),(613,16247378778820),(620,3418385819118606),(622,4331563738220007977),(623,17074703667368),(626,28672831054381),(627,59081385),(629,12390884774020),(630,17556950864097),(631,4602555225108492492),(632,31871318170),(633,44912807),(634,1922197485023951076886),(635,65366195),(641,4547524318470662752),(642,109400605),(643,4042697639110682676),(648,61953069),(649,38138042909),(650,16524007557257),(651,4367980190405057186),(652,2236333553466789681826),(653,4602590272175834274),(654,6867962646331694669),(660,34011454125),(664,17349582624940),(666,3501137650407511172),(668,13457913368848412),(674,8744180424269),(676,6852942357035260444),(678,4602202692574348450),(679,3680997613063395356),(680,65355400),(683,8606204609101),(684,62740106),(688,23933823029),(689,16035843959317),(690,7473132521953865),(704,17066603074076),(706,12117353765000),(707,64317619),(709,34289608370),(719,66437840),(720,8736751126),(729,55929480),(731,17419642187989),(736,17350658468020),(737,4041570289920792605),(748,32527967893),(749,66148417),(752,33476156085),(753,17350653225667),(755,65399016),(759,17350650075843),(760,15183658525),(762,25949196966),(771,32003103),(774,2183831177381321289),(786,66421293),(787,16807650333),(788,51304522319),(789,55465271839),(791,16807651869),(792,28501420683),(794,7009925527627107332),(795,7154040715702963204),(796,7155734524663464994),(797,4265084947042881),(799,28506688165),(800,52242568),(801,4257600687010240020),(802,17075307056),(803,8953285393357978),(804,30244141100),(805,960764735895162350109),(806,33464593556),(809,203541),(810,20028097053),(811,4602590340760058056),(812,65360543),(815,23129511976),(817,219933),(818,221981),(819,14388451425929),(821,64289311),(824,56005769754),(825,2328764796420014506014),(829,217901),(832,217903),(835,32400312493),(836,211771),(837,17143558152361),(839,14871509419167),(840,2201562038523933708),(844,222017),(845,2254760379191422638634),(846,2291727826955402547334),(847,8460704588861608),(848,12117353762950),(849,23665920041),(850,55929494),(851,510976398928874532277316),(852,215881),(853,4265085752349237),(854,219977),(855,6777820217000372809),(856,29496516316182),(858,213837),(860,217933),(861,219981),(862,211791),(863,8493684689552543),(864,4475043952815544373),(865,1644936745538219693069),(869,103062),(870,215893),(872,219989),(874,28397004688406),(876,56000812058),(877,215929),(878,57611424794),(879,62738054),(880,8495816879988909),(882,17557486935744),(883,8989158429780642),(888,13042221616),(889,14663329328266),(891,1178133293932367349105818),(892,32930355365),(893,65392295),(894,1985389256410172484),(895,8602976034869),(896,2255783218302982729),(898,16796599289877),(899,11547633910583816),(901,8847524773337740),(903,217969),(904,33480354509),(907,8605121944090),(910,16862759955090),(911,17077393949),(912,8316996017227821),(913,16796599294485),(914,16040145817797),(915,4265433519931977),(916,28323853144596),(917,15695473642133),(919,23130357398),(920,65392839),(925,211583),(926,6857161249587763780),(928,32827423),(931,25471519),(933,8315629571229741),(946,17137354713116),(959,4263157299426316),(960,13424498635294),(961,32781955669),(962,28501420679),(963,66970307),(967,17557482735297),(969,34154332867),(971,34290894495),(972,32922466845),(976,33069542025),(978,8918789696095394),(983,11971292707461705),(985,12117487982637),(986,3068227619003849228),(987,28501427861),(992,1078270508649607589013516),(995,98864),(998,32397678763),(1002,31185259624),(1003,1206513730503194565161998),(1005,1750392834952018458),(1006,27968442396),(1007,23665381417),(1008,33476151477),(1011,16035841395349),(1013,31320001161),(1014,3897946998960104586),(1015,38174539293),(1016,23666445964),(1017,34290911969),(1018,33342037),(1019,17557481424577),(1027,80961),(1029,8883532701984885),(1035,8606337499696),(1061,34291417268),(1062,130113),(1063,74726941),(1064,108053080),(1065,7778339143197),(1076,8743777780297),(1084,2292234433945442889),(1085,3519573979509596224),(1132,17418427929740),(1143,16807650330),(1213,9716666125265412),(1276,74760789),(1277,108330527),(1278,13042204189),(1279,92336737),(1280,4259569428766956105),(1283,14539266402849302),(1284,6677621390877),(1286,6767791527198772),(1296,3609646662479565376),(1300,4330222602856731200),(1304,4330647020657496652),(1341,38394411542),(1344,55464727583),(1345,33484804777),(1346,16864779538629),(1348,29035408532),(1393,2347067002264255517236),(1420,3681987379683697216),(1437,4330717392616596032),(1457,8458432946422353),(1537,2301059779067800530068),(1538,4476814898807369),(1539,2291727826955402562696),(1541,55913605),(1582,8776879538801800),(1664,1921998052231331746342),(1691,12255734295088),(1696,1121344505137535272394820),(1703,2180902467831573027401),(1713,17212004980907),(1715,92324437),(1718,74989085),(1723,33341983),(1725,66431669),(1726,27836912270),(1727,33317919),(1729,195425),(1730,74760792),(1731,1750498381620848652),(1733,52767880),(1735,8636695169306792),(1736,65389276),(1737,4476028846677742124),(1738,19738350619670),(1739,23666706056),(1740,8742248285573317),(1741,211743),(1743,53303467),(1744,26486067365),(1745,8318658068945035),(1747,34291969262),(1748,12117353766536),(1749,52772500),(1752,8606200398367),(1753,16868142848172),(1754,28642218644),(1756,34290903733),(1758,8141332),(1759,51036093044),(1761,65398935),(1763,39075357),(1764,66437848),(1765,213789),(1766,219935),(1767,4566420599288202402),(1768,17557488263887),(1769,2356399942641669735586),(1771,8606340933729),(1773,34291176167),(1774,56704660),(1776,66450145),(1777,33319453),(1778,17078477389),(1779,17078479988),(1780,3824198903642761244),(1781,8602976021012),(1782,100204145),(1783,65355412),(1784,99926613),(1786,115401),(1787,4406446553082388),(1788,8601357008413),(1789,213885),(1790,83944001),(1791,32795167),(1793,74989070),(1794,195711),(1795,100204150),(1797,211839),(1798,1173570164831752589846),(1800,8744182524436),(1801,33484825289),(1802,42176375325),(1803,41757835),(1804,8744176205341),(1806,65350804),(1808,2356472141043391890594),(1809,99678836),(1813,43109334554),(1814,17062715423),(1815,4473216578582),(1816,74463764),(1817,220001),(1818,26130208842317),(1820,233661715312371593230745868475974),(1821,146463),(1822,15146121791628),(1823,32805067465),(1824,16796599294612),(1827,3873585109939214),(1828,65400052),(1829,66974452),(1831,16265806384),(1832,17077648922),(1833,33354783),(1834,65055),(1838,47412183578),(1839,34022468244),(1843,100204157),(1845,27836912287),(1846,47274312265),(1847,32806906549),(1848,100204153),(1849,63292124),(1850,17078469208),(1851,33354337),(1852,213819),(1853,16265788957),(1854,17078481524),(1855,13353360102537),(1857,32805067412),(1858,74525213),(1860,115420),(1861,23381431069204),(1864,51035566645),(1865,4406440633842202),(1866,8326479100442),(1870,17209451453082),(1871,8744182530613),(1872,4476814894608464),(1874,17419646130381),(1875,17143962128088),(1876,17419646132941),(1877,23380884744733),(1878,38150093332),(1879,2356454056204054389922),(1880,4602590409603507362),(1881,129761),(1882,17074695000168),(1883,56709782),(1886,19527753808410),(1887,34290919640),(1889,17144227934358),(1891,8176257323014729),(1893,4473216054284),(1896,23932512403),(1897,92601969),(1899,23665860649),(1900,23129551404),(1902,4263986241497620),(1903,34022478005),(1905,65389264),(1908,17071095325),(1909,8918925657080994),(1912,6633563740602405424),(1916,16808994913),(1917,16808985173),(1919,63292120),(1921,1876493624525753364),(1922,4602449119003896482),(1923,195413),(1924,22900395010156),(1925,17078435357),(1926,13042203156),(1928,103060),(1929,102933),(1930,33483506377),(1932,17557085610703),(1934,11688643995146820),(1935,5985186127718160964),(1938,8317822271013453),(1940,55912072),(1941,11761421947805257),(1942,16383207119558),(1944,51304528502),(1945,1958964513591634729536),(1947,6677217972756),(1948,4406032486668831),(1949,1948551218563944980),(1950,103047),(1953,4406374609230409),(1954,34022474448),(1955,4548371017213782188),(1957,115408),(1960,4548371017212733640),(1962,26267918594670),(1963,1090234499526773976072),(1969,33484300969),(1970,65389261),(1971,115413),(1972,8460705125734572),(1974,56704648),(1976,126600),(1977,33459611784),(1978,56709791),(1980,34291184366),(1981,34291970798),(1982,86676),(1983,4602484236947132584),(1987,62738063),(1988,2032968233056112547972),(1990,33484825257),(1993,17419511098025),(1994,126612),(1996,28397539203610),(1999,38125976084),(2000,4329518228758108702),(2002,8744173866015),(2003,211487),(2004,14663329332886),(2006,51035548213),(2007,13042229279),(2008,8743240089117),(2010,31769119),(2011,8606340923989),(2022,161565),(2024,74463756),(2026,34288812751),(2029,45801601652),(2030,23376050819604),(2031,27824829590),(2032,8743773581392),(2033,32928516757),(2034,8742591614003380),(2035,4042696739321604704),(2036,51035544109),(2038,16808985141),(2039,4511847916426572938),(2040,26328996425),(2041,51035562573),(2042,115405),(2043,51064928890),(2044,34291117679),(2046,59095247),(2048,23935347242),(2051,13457913380644894),(2052,17075375286452),(2053,13041417754),(2055,92552733),(2056,62740111),(2058,4476814889884233),(2059,8313147055430173),(2063,33342040),(2066,24204447887437),(2068,14592727393421),(2070,16798737560114),(2074,6204153822204452),(2075,8738116900775468),(2076,62740651),(2080,3418735993697302),(2083,27431622797),(2084,14252095660685),(2085,8743773576781),(2088,3500503850672786564),(2090,47270108745),(2092,34022468292),(2093,34291970741),(2095,7262026296771153),(2098,4476743351833102),(2101,65400040),(2102,47270111824),(2104,3826102565609973824),(2105,5921026112507932),(2107,34290905205),(2108,44125833),(2110,15691170269833),(2111,31317904009),(2112,8876513368012840),(2113,17144223984277),(2114,61165735),(2115,45176461),(2116,23130362021),(2117,6063482661833860),(2120,27970079940),(2121,54629059),(2123,34020367043),(2131,53842627),(2132,66974440),(2137,123617),(2138,8744182540396),(2140,34290896022),(2142,34290894486),(2144,14869487763090),(2145,8601768061469),(2148,6837678436326022),(2149,16807651866),(2152,6380489240038536),(2154,8605121413680),(2155,42176371229),(2156,2292129226039532105),(2157,4476537195764297),(2158,4548370669843311216),(2160,54366859),(2162,16797424154),(2164,16860475116164),(2166,24202298039885),(2170,17350658479828),(2171,4584113307403999821),(2172,17349573957740),(2174,56709287),(2175,7191382289360004),(2176,4186244921374841417),(2177,8742243842216611),(2178,4583128694741332597),(2179,2347283597258834373172),(2183,14865999408262),(2184,998000779158227292740),(2185,16247378778764),(2188,26130210419285),(2189,1580335740119417741414980),(2190,1848139513402002538548),(2191,2328116066138244573774),(2192,7050091137634368),(2194,66152513),(2197,109085232),(2198,16807658032),(2199,7778337046042),(2200,14114516720264),(2201,17555867409038),(2202,2347284866102501898873),(2203,7775921126938),(2204,16806877761),(2205,8455809222861340),(2206,16588954737804),(2207,3248514064563375236),(2208,86549),(2209,85033),(2210,16593123117196),(2211,1921962381336371600521),(2212,19526677969434),(2214,12117353770632),(2215,29036466852),(2216,4547101556921633308),(2217,16588954736776),(2218,34290909813),(2219,4406376756714057),(2221,17349582638764),(2222,15418964361244),(2223,22984404015689),(2224,14113299529772),(2226,7472305213319232),(2227,29038566057),(2230,4564410061971284509),(2231,75297377),(2233,34290913505),(2234,12392635386517),(2236,8948667189060124),(2238,2226081456905671741572),(2241,1792510807336055017606),(2242,98335),(2243,29038552712),(2244,2356363878522562372770),(2245,17071119945),(2246,7190830236604480),(2248,51036093036),(2250,4265088844599856),(2252,17555867407558),(2253,23666942509),(2255,26130210415149),(2256,51035562541),(2257,47411688556),(2262,83919405),(2265,17143954774676),(2266,17144227934409),(2267,15692245060245),(2269,33481150168),(2270,13484220848849473),(2271,17071120415),(2272,17419503770313),(2273,16807674456),(2276,23380216818244),(2277,23380216818196),(2278,34290918057),(2279,65397473),(2281,8736751133),(2286,17077404208),(2288,65886379),(2289,44911242),(2290,17557489050319),(2292,8743240909385),(2293,8743643562569),(2295,109335591),(2296,7893691427481639),(2300,33350209),(2303,13382521663546901),(2304,42177157658),(2308,47274312269),(2310,17556945866911),(2312,16808978964),(2313,98455),(2314,2328764795595381860894),(2316,2328764795595381598750),(2319,8456640042919454),(2321,65366675),(2322,52777622),(2323,17078481493),(2326,17076607517),(2327,17137230495378),(2328,33477995189),(2330,33475105428),(2331,17137235477663),(2332,34022485173),(2333,55463941149),(2335,3876132708717076),(2337,25948396684),(2340,65360534),(2343,32928516740),(2344,23666907661),(2346,32806906564)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s25245,get4 s25245 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s25245 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (packedGroup 6 0x226a46d169cbd26c78bd915dcb9e6b682026ca413329e8961001c132001856a144dd6615244a3175a121001c4ee001813258384fa50d9ace2828dd504ec43610b94b504cc13275981322ed8802001a1668b384a27fa800610d813a13e94c104ec00615b8d2a6fd9b963498d120918bee7189fe60a290d604e40b76e59cf202d44a313e94b5126ca4e28c41bf1649389051c7b61f1951104cc49a00181321d7854206f87d22198dd237584fa6cd8d126e59bf61289ada0a981464f941bf4f397d26b68cd213e9b9673c9bf606f94a9126c00604c85121f488663749b36126851f1098de1144d3ce55a82421098409126dada4cb4133126854214487d22198dd66e581320019c6213e81d27be94c1144c006126813215097d1126c132001849a1f488663759b9615a8de21449c62074a2d9144c426017449b083956a0dac3723979951029c88a26380a504cc0060da856e34a9b9634b9c6671881d26fd8bee308813204a9ace44e91421449efa52a82d212697c61168fe2648449b28481390dac512001836a1f488663748d123759b966fd841e1d786ba0918bee14a9fa27189c4605183ee04a87660a98c7e3f899250dac41e1d7913e451843610b97c652a849a03982a61ae8d7e5d3836a08997025e1894607485ca1bb9e05144cc162ed450b1f48de1141c16217286fe3eb44e36fe93d9075c6fe1ef4007001a1660758005047cab2808811d075c1d61d7856a4259ef22a18a9690984e23db9c39138c2863d28549137c0220828875075c56a8c2a39a82d815e13e83f5057c80e0d18baa7098f2e3738026057810a178415f083a171001c006403880e2ea820e9069e961f2860a39840b76fd8145001c00607580b6403856a425815e89241db0fb851d02dcbaa02d880e32c8f2e0599eda22688aa0a4828e26e8f8502dc7d220388663748dea6cd8d326b684fa15b93021078426039932a86882a602d8d41075c006075960a07781da403960a32c94a601282d211d98e207099fd076d7ca6fc93ca32c850652941d7001880e82d913644c81664f297ca15a9ada13e8cd215394a66e59cf26fd81bd001c66a001415f2039d7e2d58cb22038baa2f686ba7bf415b20a827d001c56a15780062038cb287e84ee8f89931001cbaa91c84e210d80068e993d1001cbaa91c8436137824214281d6076a26e19d856e056815e3498d2a6fd898234482422fba1aa540828a15f8005142c2420979b9689544e32038cb23cb816613e8f79137c4a63cd8f3e4f4856e2fb8d2a0729b9604e9c61129c80e32c8f2e05986ba22688aa0a4828e3de89b60c3441763c81c2693440b0809c5d0ffc09a52b43f702693090d6c1de6f5419f06783590dfc416138851d0cdc8ae2aa413b07681d623c84362fb82466fe81328968d2634b87622c88b36344852a0e0837e04e8c9e31b8c720818ba21748d610ccc176184430329f86b50acc4361c38ad9072c436284902d06fc2a6051c23a8ff9c61049c016024812605197ae5a18802444910e14283f5051e30a4ee412702480165a1979e5eb93fe3759b9671885120749efa52540930058126024968a10d88027fa807a6e4a1aa5ee409304997a2005968a024870e17c412713f812504cc24676541270499d6604980165a0809204c820e02487e21c3801606e8502155944a039844e06f966e05d827e068824e051854227541bf08380920058a7e252a44a58e41334d987e204be01e8124127049801604b93665a38bee0919fea176807a262966d04bc0168c24127005968e5a08aae02440170058126466812e005813206f804e4ac41bf04c80164ab812646684de01e8bee2e681be4a987e215692b675087061ae925906fc016049919a137807a156874a4ad9e96496873280a928d04cc0164ab812646684de01e92aa04c92b2759855a4a992b61c3891d04cc0164aa812646684de01e8bee2e681324a9855a1f8870e75092b504cc016137807a28481264668ece3b4880215692b685a8b2e0599215049c12601380164aa8132049826e137807a14e85ee14f921627b9ef612291ee11d9ed22869a7904cc0160499d664a984de01e870e4ab87e27d74127005812606f92b2137807a04c92b6733838e39f92166fd85362a4412700592b206f84de01e92aa0499bca4ad4127203801675f8b1a04941bf00592ae4ac84f6485824a137807a14da1ca47b4017005804e09181ca005855a0cc82b26f78aa201a880e0d184de2168856083807a11a8d96034833607e855200d803a06f8d7e34785e20c087ca2618ba623b8a2e2bf433711a85360cd42b30cc8016072855a137807a014846a091833614d83fe2e79bc657f82b256c43ff5f097be7f696050cdc9320cda09624f8fc65518fca35f43375f0a1ca558433300581ca15684de01ea1665ea97a6091a1ca6f18a0e55442c32078e7d072c1ca0138015072c01685981ca31182c2137807a0cc9dd28039bc639f934a6fd85367f493210ccd3b60e39cce57d8e7e14d9bf67f49551) (packedGroup 6 0x8385c26f781c224c8e5e80045c3025821e17045ef7598551087dd660e78551025c21e17b86a6087809672a87c5255c31611547c71f1853e5f647c76ff96151a9c21e025800656796a21a989565a082421f149572559cbe07480065a8824272893f632d9d591a9c09608780065a696a256786a66bf4957001969e78596a11bdc45a053a279087dd6608746a77388e7e6e5849e718421f0879caa025421f0258242087962e1a99eca576a1661ca962238b95f11a9d62a58b9ece89a421f025821e1bd86a5205ca626a546f77b380167fa89ee1bd976a11d9bea220971a1649a711bddece6fc80151a9c09608780960909ece00581de1299d2a1a997e9087c00608795aa78595ad087c38e0019bfe5ae41070418235037c00a0aa80dd03cc6f608740970259d6603c853e17b40f30259d6603c47eb2e5895220585ca17f45ef2e19571170d61613d97d5129cb3a2cc97e9025c09612985ee2e79bc64d39c0e39f9b9617087ea58345c32e79c0e39f9bf66df9b967f387f63f744a74f597da58584763138b2e17097d503cc0065679bc65a84097158856603c809685988026f184a6589903240d8a85129cbe67338e7e6e59bf630884a61fadd0a6f744a71298a127fa95d103cc096083880213d80f21409d6e50e40f373e8b2a293409785988021fa962e40f903a0258a8658a40972fb96222e69ece005a20a1f6a42219081d2571895602580f250f47eb20084f61fa97ea45e91762a1cd1e77147eb1fa80162ce8c5d1facbee70a8d121fa4a4f7b3801528fcb2e73e4a335a98a1259842af0ab80a528bcb1a2ca9cde0494a0f0a1817606a834d282c0b639f43832fe838214a49d72f9a33d0f2c13628683c9271c45a053a2a51ccc7322cf49c38a381b100bca4a239814e00b415b0569d1104ec13a90c45df1b585dd266c14226643430f08f69078c1e20d049bb0138dc9269c4c2070400713f8005263c01648e41f31fd81f1252def62a18a8e8f282866e746331bba235173c57e173457b2eb86310c1c7de252413b2efa42903bc9560c1404b6da84d671f4007001804a03b8139129d7e26f19619106c15610640ef7b380ed04ec12685980ef263813a012800615a857a010824603b89a64ef820e70b84a637297761bc89ba150955a0e2837210999362888aee65049bb15e804a00184ee57f49a715a9aee16897be372977515ec13a15a804a40385623c387f66ee81d207a9c626e58dd621987de86086ba42a44a7001824601297be72e84a615e886503bc2460018042199804a5ee84ee2fb95fe74984fa556949a0a980ee02d96f63758075266c7466d1498f15a855e001804a5e8913e451898b0839f5121cc1f61fd89891cfdb361f790a1138c20e70b8fd9132d3ae17293890aeca3e0ae415f14a873e308413b001804a04987f605797c609184e24f684ca71581d215ba35a107813a55d80e608c821213b8d420a99619138c04a057800604987f608384ee58681f6544a1fa083951264c82d252d44cb091825e6de9b9634a84e1057c006012812626384ca0578871263c04a00181261fd8caa6ee48730128be24f344cb13284ee012935640a9ada6cd8dd221a9cda1c395be02395d1132c04a21c415f001804a0499af6132815d262d5120a980e68a6415f1fd804a3d393e605784364e78de202387de4e244e301284e1260cbf28de9c09258dd5e1d4cbaa1d48b6a2d2896116ec44e8c141c7196880e1218b0e07181c222480ea8d985b9258cbaa0229c411efc2421ef493f1c3a01e21a491f2c68e45237cce2334479b0a1873a1b547531fc8b622618bc90cec0ea2678c821d441f307c8339196cb6a6e188dd012c04a40346071f788650aec2ba0fa426b1fc8b6a07d8fc22f09805012c26a01244a72fc8799019c65a019426b15a8c46158404b0129099057c70e21a8dd66e58d6a6fd84a5012c26a001815e0128bfe2ea87f22d69cbe82c8b6e2f28e560838605012e0b632c804a64c84ee0b49429175d0b20fc90f9057c5d6057a249237c1f670e44a771a8b1a28484a6308482f1b68285129ce7a756858e382426b7b2866600184a6237a12e24f891e2d69cbe8e087f23889d5275381d220b9dd646c915242e812a1f79b0a09a493f1998992250804244149330dc9571238db6a3cc9c7d237c962199893e23782462388931129c006129909a32c880e199894287e80428a19491129c666129896224744a719984a6258cbc289244a701084a613b95f5250c7f22d69d7d24fc0425e949330109551247c0425ea487786b9f9a289487313b960d207c87201947c775e8cb66cd8d1270594f61df8bf21ea852a1038c591d4c0ea1d498b91efd09e8a445972909d4a20b85951d8cbae2e98a2d1bfd17645e81651b0cb1a1a346b72e79f611acd152455a46d037c0de350467744d913291b431b26a831a541466b08480d208d46132149c79182e3f25f64007001909917cc95a32545ef6f19611175c80e083a24a70e84d67b69c922f38bae28a8896)) (q (packedGroup 6 0xba9bea1a881be1589fea14d883e17080161a99fe20909dc61ba896604da39e1cd868a2f98a1e3489bca5b8468b5c396e6286863e2fc86891a9c1be77186ea158883e0059fea6fa85c214d816e0ba86a205686a6164a39e29886c27d09a951b0d3de017860228681361b046a74e382468e787364e18e2e4df416f0ba885a02586a605b86e21a881be1589fea14d883e00587d677189ea1cd8be67d29cce1728e7e5c989ca54c49eb5d687362e782022fc9c1a5cb46a71b882ea05685627fa885a4e6809614d86ce4c7416f1b882ea6fa86a215881be7fa885a5b296d277180961cd85365af951605b8c511a8dbc206f42eb6fa815a06f85627fa86e27719ece6f080160ba89ea1a986a27fa81be158815a6fa86e27719bc20ba89ea7b3801616485361708a6216f9a951a9c2ea7b3801677186ea6f091aa1cd929e1a985be2e7820211487ad27ac6ea49a92621cd8be62d28a3a49546a31cd86a248790f248442eb77186ea6f0925246492862f987360ba9271187e46a1358bce2f4861e7b8480378a81bd056c15a06f47a72fba475056ddc62a8818a056476b423909291b46e38e781bd0f9d2ce0f991a91a9d29e49a92ce8a88a761da45c35428e4a2f3426f784868106fc85a09b86e22fd826e21681be025451304d85c106fe1661e99fea09b86e27b380166fa851214d86a606f87eb2b2801506fcf267b39bea5c590aa5c288027a5816606f46a75fa9712324872a16482462fc81361a997951e9dfea14497661b8826e216809614d953a85986ce5d546e3759826e00185127fa96625ad96b2001a1661ca9bea2b7967a1e996451a9c6ee7cc8d661a14513759885a09b80967fa85121a985361b887ea859a1ee87c493306598a51fadece005a422074a1660898b7e5d746e37b380166fa8c925c6976a164a1662208a6239097e51a9c51209b80067fa86e25ae9ece5a4a1666fa96ae8ab964d144c5127b38016913826e144885a025853638f8c91144c26e7fa85121a9a1661d3dece04946a72f980061d786a66fa8931144c26e00185127b3968d144c26e00190864229fea1d79e966fa89323338af909bdfea09b85121d3476b1728df91d3dd664a092d648892da6fa9ece49992ae1a8c5921f58b3a7ed8769144dd667b3851209b9fea0059bea1a8928a4b7926e8aba1664b446a36fa801627a928630ca1664b34513144826f7fa826e1a8853630f928247e9bea7b38a1e49992ae164874e469824a87291f91d3c5da4a686ee1728a8237e46a309b9fea4b692827598c0a859872a1a88add09bdfea1d3853a14d87ea6fa9ece15a898e27a928a480826e49b49eb15aa44e26347eb6fa88028599e961ca87ea4b3474f7b389ea3119fea7a5a1668c2874e2f291a127acc46759a30a2fe463b18e89e9311de96056818a2be4c3f14e92d530cd26a3559225141cbaa1414c1f0808b9a6ca9c75302d2d600196b1301d29e001967d300d6aa00192cd2fed37600191a900bc54e1168d0e31f802d2fdc53a0254be32fc85291a9e23239b8da21a99d152f2cb8e2e8a2ae4644b732dc936120fc83e9184bb772a91892e8d36600191992e3d35e001918d2e1cb362c887d61739f492dfcb2a2df8a1630a8e6636d80e603a8b8614094712e1cb9a3574b7f2df8965086ca1a0869a8e164946d06fc6ea1cd8b8628589d63968e6e35d93f606f939d2e1c96655287a654e4b7f8ab95411fac6ea1fa46a707486a51fad2d64b7926a1fa929d2dddfba79d8d9a2048e663084b734d793728ab93652dacbee1904a2f2ef8a2d2d8c4f64614b532fc88d1206c00689c9191072c1ca2069c5d2d3ca7e38041bf4eb81be78e4b4b284a3212cbcc764a749338c289324d793664d88be62cb4b3f36095d109bc26e7f44b2f09ba2312bec8027b64a834b68a824a64af7001926e499926a91392592bbc7da18a4abb2ae87061bc96352b3cace3b54adf5a980064b24ad35b196fe5d286ee5e0490b82f89092b3c00641a482f161858a20b4abb58f86ee59c4a3728d9b4d054c7de054406f01ba1d12adc8263854ab35a580064ae49f38f08c650e6c9f218da1c20e64aaf89d92410a8cb4a0a845df02691d1004c0121774a9f54596ca28596d11ebc7d61eb4a935969682164963d056c20e056490b24296de1c297212a2d192463859246641bf4e781be4ef4a874a2859249b4a4f4a6824a38b4a0b4918b2a26346a32a292991a5d362284937516fc5be47d927e28792cd16fc5be3248a1a4a145bf2858a9d0e5ca16287975d01fdb3e1a586a201f85be223839527dc9f6304462b2e58be618a43bb134a1ea0e883960ee49338c293751f1dd163698d9a3328e66099881a88c415f0919c0a39f9b9673c9bf605782650b0c2c270246a72009bb91a3ca0a70242130e78c4a15440970848786025444704d8a1a629426f7838f5d087d592164958d084c21e09b8565050c142379820a084844517bc0e611781b5170ca1e1a3421f025839e08785ee585421f025839e08793d6) (packedGroup 6 0x1fd80ca3528b6678881e202689be028832a0c9843a0b8a2b6696419f285875e2caa4220749e227be832a02689be10e9a5a7a39a5d066cbee24a415b28581478d193fd047c42276b40cf033862205640cf75981460479ece0059bea056855a8599fea066819e075872a7a589ce1ba81be03396265c4979617c94c106fc08a4f6961a86e970a5e381de1f5867e08085ca91f8d927fc8da9033de961ba815a05189ce1ca81d67fa811e859819a0679ece0059bea1568a1203393564e281de2dd40cf06f9bfe56f943657a895a03341d77fa815a047a166051819a0679ece0059bea156872a075821a86e93de5c382ea5e4421b075a1660519bea05689ce26f872a7fa811e066819e7b38b82005855a03b821a1149ab604e8b3288f95c22e682021eb421b8599fea2988c922869aad075c19a7b38b820519ece3c18015067dece0059bea156819e57497625d5939e5b38d8207787d61dc8d921ca8d7a0759729067dece2e09bea27389be518819e520850e575419f0679ab5066c1460479ece0059bea8599fea14d82820669e961ba8882273826e06e87ea5c2419b0a0814614d811e7b380167fa9bea056855a859872a7a586ea22089ce066826e086850252e426f26f89666c99d8d086cb2a04d826e2878512090861e5b8419b85981466fa9fea04785360a089ce26f9ece2209e9629880160b18c9211180ee06682190b1c1467a585360479ece0058b2a8ab8a126af8966135813624c82250a0c1466fa815a156a1667fa82825d5939e5b3872a08087965ca42830519ece0059bea056855a8599fea1f6872a0a0939a5d696ca5c985ca2e6820236a8d921409d168a094790a0c146056872a6fa855a7fa82824e896d2079972d0a0c1467b380161f685367fa9bea8598b2a0a08a9e2548b9a2da42838599fea05185362989bea7b39abe1359ea27be94626ab426f4e193de2ca8511051dd66051416f568a23a56941471529d6605ba166047815a7fa9d121ca9bea7a59ece20986ea051a2e67bc82823f98d3e1359ef9051c0065a996623028a3259e9646049863e17285921f58e0279d8d4e29b81d22568c66051945505be30a2efa166047874e2efa16604780067fa875e3119bea759816e2fe41bf0928b3a38b95e9067c07a2ca8b3d05bcb724db411f047815a7fa808a05b9ece067884614f804e2179bc27fe86aa310a0122aa888a7f2419f05b9ece047815a0229fea06787fe2eaa39e7bc9dc61cd8fe60a08bda2e29bb60cd419f7b380166fa855a1caa16606f826e0b183960678b328ab8952033929d0e5d1a24b2a1ba4a582eb2e6820223242c713d926509bc4f64a041bf488920e489920a8ab921d05bdd6605b419f488897a4b5416f152811f759815a188a1666fa9ece047816e7fa81be14d801616f819e1ca826e29392c909bcb2a09ba2ae79c925509bd2624a5859218f86ee2fb826d067c16e7b381be0059fea859853616f8a626fa815a30f92ce49aa2a21f6870a254819e888929d067c70a7fe8736209819e6a19bb66cc41bf8c2811d067c9521c29a826a7411f056811e211887a1d587362ff85422179ac63058c927fa86aa288411f7b3816e056811e2ea9b228b99dc62098c6629b8ae66fa8736067919a46a91a24638e02465419f77187366fa9fea1ff815a8b98baa6c888263198ae62779bb6156854e02e86362aa888e26d844e0a9819d047dece05b815a0479bea06f919a46a91a6468a2ae46341bf6fa9ece15681be491924a26392428ab922d06fc5da06f84fe4ab92662b78b4e4a641bf4b592ce2cb9269047dece05b815a7fa9faa1d2811e46691aa46991964638a8a2ca863e1bb8f5e0338c1a367894629b8d721a08a021d58af1047c15a156854e7399dfe116882620a87b61ee8c6609f811e7c3995264c83ee656416f0569fea3b08ec605b87fe6c8a2e677188262519e0a49f81be4649bea1cd925249c824a14141bf6c888267bc8a6e6f0928677186ea156923210d8ada3869bf68aa9c4505bdd667fa92824a184fe48c85364799ece01e8b2a14d9ece7fa999287a9b6666283ba11a85bd056c85a0ba80961a285e615881be7b380167fa82ea77186ea05b86a214d85c28e78736298815a16482c687b9a950b1c5921f5979a0178136180415b06f9dc61cda39e15885367b380161a287d67fa86ea05b86a205693a65da95425d797322fb839608086a62c684d63099efa0898e6e52180be35682c51a9dc922f38b927b8894602f9ead1a2c2ea216809615881be7fa82ea77186ea05b86a205685362599bea1cd96d65c693925ba81362878242187cbee34842eb05b86a206f85627fa928a4b79dc67b386ea00582ea48a8b3a187926e2a1867e3678d728e787364b49e3e4a8461f05b85621a892de7b380160ba922a2ce9fea4a2815a46b88021c992d24a88a1279c42eb15881be7b3801605b86a24b79fea4a285364808a1e0ba85c22a1a39e20542eb06f9dc61ff861d05bc85a0ba816e0254603233860105bc16e))) (q (q (packedGroup 6 0x8e91aa30080063a39c764ac9b362f08dd2904928508ec23a001856a131810a1078aae21c8e8e4aa423b001856a468881a2f084361428ba1042cbee1e8405b00b8baa0cd9bdd00bc01215a801e302800601691fa2fb802e46984c6092841e10b91ce21c92ae02dc4ea6b3402f001856a1ae82d649992ae1f7802e3748dd63768dea35e8d6a3548d326fe8ade16d845a04292824a68592244402f1f7886273687062b785b64a0401300b801272584d2135853602d8f0e373887e8548baa7c6a10a15680ce11a9c3a04081fe08e82760678e9d09dc24609d88de3d9423b06783f502dc02e14d801272584d2135848a8548baa2039efa78885a634fa2b627c857208e810100bc01e03380b600b969a41a906e373402f02d82f22ea9c921969c261359bde3c38dce3c48eb6080904203f941205486ea00b90490bcc01e5ac92460bc93720919c763349b960989b363749bf608085aa0748bee2198e8221a9ace30887ce2c6968a19e9c8259842f3016855600796b202d82f20918bee07d968a074810a1ae85b659e96465989f3239442f37be94560b4908241f810a1ae82d6089967a591968a16d8cce83c86fa598888268042c71c58a7e59c426b13584d2089991a0d282f264c40ff1f4a0e102dc55e02d8f2e03380fe41aa46d03fc0b63cb80fe421a46d03fc38202d8f2e0838baa09a80fe1f482c691b86ba22688aa26d438332c80b50cdc4d672442c72038bd62c6a38503fd05e91b40b700780ce5a6805a5ac855649182d65a280b651596a61f4816a2fb824641e9ace8e18dd23758dda2cd8b2234487a66e58d5214a838203f9c6207487660b19b5659140b70a980b50cac44e0538b090c4dbe28d042eb79980410b1c71225685ce17d42bb1c09cd648d428b1c08a7e0c4423b15c83a102ddace02d8dd5007c4fe00740c380883e9007c01e2ef8012033805a15580c25a742071d1802d030c0ce030936a3a08b2a5a08502513844e21c40c303382d65a0a42207485027be944d007c4fe0078bbe004924a09187e22198dd66e5825e0749efa1409459007c4fe2ef8012081801e7da9189007c2062ef801201685564ff8dd66e58dd23448bbe1258bee0919f6a77c9df60b19c627e8823a0a2852a05193663c48f162c68b1e0078b2604a805611c92f60db89d22809cde1a58b1632888224db8886030845a0ae891623142072ef80120818bee6eb8a0a0b5c20e35242074ff8dd20b18dd66e59c6209182620158d1277c8b262c78bee0519df61f884962e6828a08e852a11e92f627480f6328888631a85d20818da90b1c57e1e9426f5a7821b00192c106fc74637041b3285837210a9a261679a65016c39e004854d007cb1a0168ce5004c0ce14d8012017801e47c91fa2fb80ef0a080ed066cbee1f8816a4799bae047cb1a2ca8219007c536007811e156932d047c53604780aa76c411f0078536033811e14d8bee77c9df60518a2e005884a15688f5047c55a4c9401f14d80ce007956a078811e11a9efa089995a32fa0f216b411f14d80ce007956a07895767889efa089952626f9b2602f87de736871265c816a376953a35487223839549007c53600780ef7be9db1007c1d207da4220054013004801e03b855a4f940ef004801e4b580ce5f480a371d82026cd85aa37481d278886065c4401f00480a2007855a46a401f15c80ce4b087e20808b9a14d85024749efa03984ce6d48d4206c81a20079e7a1ba83d2218926a1c88dd2503929d02ac46a14d9efa03984ce6d48d4206c81a200787460f440a302880aa09187e215c80ee7be80e607484ce6d4a48606c812a1ba9b0d03bc0ce15681bd02adcf602840a70789e227be80ee75a40a30048536033914a45380aa11a80a27be80e62fa84c213584ce7b88d422c580a60b59ba502ac0ce00497ca15693d215c80ce0289efa03980ce08085361339b52350a48606c801e79e83d21c897061e59789028c50252b401314d80ce02880aa3b992be04792ca15691a6092822a11aa4023469b9a701815605880124a6411f3ba8ee68d08e6e7199cda499880a08a80ea79ea30e2d9803e005a1c283687024a640ab02a80a2033846a156819a2fba1ae3468cc621d9fa24e7812a1d182b60268fe204740131ce8a96899801206b41e307481f67cf93f200540ab02880aa06588f215693d9065cbee0919d2618597560808e8216aa01609b40ab02880ce5f1855a18593cd028c1e202885360338bee0b1828211a855a7be8226026a0f235184d212fa11283ea0fe03e89068168b0600581962ca80aa1468d350b1c0ce156919e092846a9008d1a6e6850270191c6055816203987910a0c1d207d9bee005426f2c681d27418015078c0a20668536033824611a855a02a80161fd80ca87e83f60788d4502acbee02aa231086c05a00540a315680a22fb819a033821a00580ca06f421b0339bee075c1d27be81bf14083f5028c55a06680ce02893c9067c372108a06a0bc99e9028c57214d80ce285819e00581f6) (packedGroup 6 0x5a4405b01e801e00480ee016800646b80b64ad81f62f0833a4a29c7649b87060bd40b7131824a2fb80b5016c0fa004807a49380ee4de801e01681f62f0833a59a8202054964d016c0ee01e801203e937a092805903bc07a00480ee203807a03e80124239092059407b04780066bb807a0569cee469415b03e807a0479aee001801e7028e8a7199ace2e881f62f0833a46484ae1c1918d01ec15a04780fa00780121ae82d628380062fb854e0818af611687de05a8b969139d421c1807905acee64a08d7e2d49299056c11e03de4462039eda00184fa03d411f03e815a0479aee462415b03e9c32047815a73b9371056c11e70c80fa007868e73a84ce1f7833a2e3411f03e86ba0b580fe73a40fb0ae8536007801206080fa48093360789f2a05a95860a99f1a724826a32f40fb14d8bee08a846a09d815a2e587e20a09efa7888cbe0ca895e1908aee2c6811e00580fa352859a082a1fd0cad1e270c931909dc53609d41830ae8536060801d0c4c536060c0aa06042f32578aed0b0c2de35142bf13484ce2f39b8683f9ee50aec012159839e083836909dc0ce09d82a6268a0fe0d28d4602642a783585322f342772039ee28418225029c20e70e84d602941b30e799361678e95029c3720e79b862f39ec639789720b79c0a67ba3de39f401f02980ce007801206c969e18297c906cc0ce00780a64b0853601797ca00486ce5f640a700480ce00780a606c8bee00480ce00780a65f3853655c88d64b141b35a8813300192c5029c01e04c80a672a81b108ede1606cc0ce4da8006467413300780ce14d81b2559823a5f19ce273e8e7e0479bf604c423b03381b200780a64f2865a5e780ce14d95664ae8b9e092912e2f99c0a6f38e7e6e59cf26fd8db22f89fd28c883760de83b62e1826678996fd06cc0a60078536033823a06c91f108ec53603381b2785932506cc9d639d8e59029c01e03381b22ac80ce00781b214d95664ae8676029421b5a0a44e5a641b3004856200785360b5801606c8be603382be8d0a23255a41b30079bde07485360339bda39f9b966fda34271891f104cdfd25d240a738f97c5007c01200780a60658132029801e06c80060f941b32fe9dd2492413300480a60078132065d6ba00192dd04cc0a60078c0200780a60658bf204c9249065c00606596b21aea3d65924197001810f421908a91b40a70078012086810e06592de5fa97e602993ed065c21a00781b24b39dd24f7410f086801e004865a00587d204392de5f993ee08085aa10181d21c49e225c6410f19680161f4821a00781964b393de0918bf22e7810e080874215d8cd210186ae1718db21ba863a5e4421b00785360178012083821a5f98e5e15ca335086c21a007853601781964b38e3e5f7421b0078012203821a06c86fd086c80e0079162457816506cc01e065c5360179bda29e837210a8e7e3a19cf2340837d042dc2e2839cfd012dda6736401f004801e012810a7028e8a719800615a9cee2b7865a6b392a9042c01e004898201240f70838cb270ba0e5012c00601292d203b800604291ad03bc00603b405700191ae6d892d9012c00613f92d9007c01e01280567028e8a719865a6b38015015c01201580f64f8824a805865a00540f714d865a00580f60c4920103dc2460c4a0164cd4057004805603bcef63bea46d015c65a2468015012c01e004804a03b84960159242774936d015c0562ed40ef4de824a196805b8059691012c012007876a0129c0a3a2865a7199ace5a1404b1da8bee0169cce2e78e7e3a2980a6fd9c6648b9fe648c804a26382ba836405b12580577028e7e6fda3220919cf22f889d23a29c666e59bca0b08bee12b82620979ace1c080f601592f636c8ca6191401f0078012016853603b9cee0569c0a39f8e8a6fd9b9a8d092ca6b693d9056d32e77491f903bc53603b815a7da93e1056c5362fb815a05adf6a4cd40ef4b6958606593e9016c012007802e7338e8a6e69cee4919ada4dc402f5ad9f6a4de401f004802e14d805a00780ee2e79cee06c40ef52f85025f8401f2fb8182235801d016c05a03b8b9e7028e7e6fd85362fb816a06cd57691692c903bcbee5f882827be405b14d8bee0168b9e702980a39f9bf68d0853603b816b88c82d600540ef1ae9525016cbee117805a06c80ed016d2da23c958500bc012016802e2fb801205a8b9e60286ba890964505ad6b6140945d00bc01200b805b2b79cee5ab402f153801200b9cea1f39ee900bc2a65ad87e205a966a0398329007e3423969c1670292da14091d5004c02e00780ce0868011007c01e016802e00480060338ed63b68dcd016c05a00b801215a80ce1538ab208e800603391c6110919e092840908ec006033919e15a8ab20a982022fb80060338b4271d8c0e1078cd20db9bf67f9927a0539fee0fa405b007802e00480060338ed63b6a46d007c02e004800600780ce4af402f00b8012001805a8e68f0e37384fa3a7405b004856a1538012001856a016802e)) (q (packedGroup 6 0x2428ad1056c01208441330048095047daf61a441172e982a1043c01215440fb004854503dc01215240ef00483d5024c49612e407f1258ac501ecf820d040572eb9d85007c45a2394013007801201f807a033a0b64af853a8ae401f01f80ce01e8012024927a007919e09280ee4b18bf215091f214e8ace02d83722f88d1a73c8dba39f863e73892924af873a2d78055007c01201f80ce01e92c6024927a15091f214e8ace02d820e1aea46e49792be2e58b521e0801e4a440ef033801201e807e14e923e4b1854247c80ee2ac4093033801201e853a2b380f6240801214e80ce01e807e48f854247c84264b180f6024a3ba4af40f700480ce01e853a2ac80ce004853a01e807e48f854247c80ee4b1a0b613f92bd01cc64a1c8817274e8252093807200f40ef10f8c8901fc01214e8542001855601e80ce03d965a2898cc235c8cb63449b3604d80ee6bd82460dc8be25a889ba59c807e1ae89224da407f59c965a2a4807d03dc0ee0048852290899a150838a03b8012290853a0018542288855503bc0ee033801214e807a001854215586ba4da80f61ef965903dc07a004853a033800603b86ba4da8ab20918542155837210a80f67238a6e0b140f705581626be967103bc0ce004853a01e8ab200180ee82d969a58f89526bd96821f68542155837210a80f6596885203e936a0799672192872271d8c1e33685c63409e5a1b68a6e10640fb0838e5e32b994503dca260f28cf633040ef033801214e807a2ac800615085561b396a101fcaba1a1407b004854201e807e6bda0b613f800647e92ae1f4851d01fc07e01e8006004854203d80ee73ba2f103bc00603b40f70049af601f807a001856e34b9c666b39c9e4ab40ef10991f901fc01201e800601f9f261509af676f80f60af856e10783164758fea470407f0049af601e8006150807e4aa87d203b8de101fc07e0049af601e9bfa01e800634b9c666b393fe4ab407f004a0b66bd807a150800603b807e15b40f73498d2e7059c666b39c0a4ad40ef001842610d91f501fcd2634b9c167199ace29c92a901ec01214e807e3ad9af6263807a03b89ba48d80f6462824a080a0821bc890248c40f7004853a01f807a03b89ba48d8eb63ae8542155820e1ae8902397922e28892320fc8a6e28d407b004807e6bd898e1f4853a2198dd26cd807a71d918901ec01203ba0b66bd807e14e854215586ba01e40ef004853a01f9af626387d280f924d024daf62d79dbe03b859501fc09201f801214e854215580f66bd810e77480fa26ea0b60458a266e58dd66b38831045d662594894e4ff40fb5a480fa59a410f4d880fa2e8409303d80126bd853a1508556024965e5a180fb4fc8a25024c01214e8542155807e0919af603d810e77480fa82d8e8e02440fb59a80fa5a4410f4db93622e880fb1c38fb503dc0126bd86660109ace3749b3671d82460049af619980426b38dd66e5825e07480f601f853a4dc807e004853a7be85024ba40f7004853a82d9af6199804201f9ace03d8dd27d3937903dc0126bd86663fa804103bc99e76f407f004853a6bd86ba03f80ee091820e15085562198dd66e58a26098825e04a81d270e9efa01f9662140944501fc85229087468a2807e6d0879d03bc01214e9af61ae80fe09188663759b96098825e0749efa004853a0838542155846e397a4a102ac6ea59d817619281a60369f1101ec98e490924648b842a254a32a0a28a1a48d923205d864a10a89521c49cda3768dde3879de229b86e61ec85c62e685fd016c42a29f9de100bc3722b7964600b871273696623748d1235ea1ae204830259e872268d402f1c381b9007c23e7ef4013033805a00b826e00b80ce004805a5f68bf214d805e4b0a1ae73c8e7e3469b9a0dc801e11a81824f49c0653d87aa01e8402316407b64d81b2045a10e921a111016c012159805a00b80120658012016802e01e97ea00b801200780aa029c502532407b004805a00b917a45da46d016c05a15a802e2fc807a7298bf901ec05a001802e15a854e3bc8eee007801203d86ba0b5845a16d8d7e3028af64a188c2301405b03b807a00b805a73b8c09016c02e14d805e1e1805901ec02e01e805e14d810d01ec0a6007405b73b92d500bc05a033801200b813203b805a00480ce00b96a201680ce004802e01e97d600780aa14094b101ec02e03380121ac805b016802e033807a03ea2ba4af40fb033802e01e800603e9caa4da40fb03e80ce00b805a4afa44e0b592a503ec07a00b805a03380060b5821901ec01e00b805a01e80ef004856501ec6ba0b580aa00583121e180ce4af925e0bc91c5016c01201680ce00b807a08e9caa46740b73b6800641b407b2038a0e2b38165016c02e007880e0d185360af8012033846a02a866a0a982e21598102283820e91b8e5e0678f79015dc922f3898615e402f004807a016802e01582d600b805a01e8bee00480064b69f6e4ad402f00480fa016807a00b80fa004807a01682d65ad9df6) (packedGroup 6 0x987e200b801e001804a019805601082920a58ff6410904a414a1da3748d7a1438f621198411015c02e012802600780060108ff61438f6203989c603e404300b804a01982862628041012c2d6010c6ba010802e004802600780068b280661f8801e001805a012a1da3748dd60278d7a35a896a0399d56563821e1198631012c0068c64043020802d009c6ba0839c2e00b801e00180420b580660a1802641f8de5009c02e00780420b580660a1820e60587f607180262588055009c00600988aa3fd85e26f1878a2ea908d010c02e0078006004804a01096465a281de79b8072598404300b80660a1801e00180fe203808202980aa0ba963a010966e2189bc6374969235ea2be1f940ab203802e0198286007800686180aa02c81c20349e6e5929bc6758964d034c0065999bc6758966902cc10a13840ab4109e6e41240a700181d2077810a41784e1020c01e01cc5b603e404b00b8012019801e08380065698ffa3fd958e203959682a8dd27059c0a56b8baa1f980821f2402f1ae804a007820e70b801200195a241d907200b824603d8de600780065908bbe049896e3bf81de597812a76e885202a404b1ae8049016c00613d9595012c01200b8bbe01280e601681261fd9ed9016c02e004804a00780f61f88bbe001875e02988623748dd63778d7a705896a3879d563fe8ff605b958e70295ae2ff9efa074876e163821e214807256585ca29f805a8b09c71029c01e00186ea59d96321c4817619286de0cc904641087b2020404b0838bbe007800626f804a02981261fd9bba19a81c28878fa9029c006007809e736a241027c006375896a7559419012d442514964100bc01e001804a02796a600b95a60078006420907e0839c2e09186ba379964603f968a73681de3748dd679b8d1235e9b9625a966270a82661db881204a858e0c0861259e402f027801e001804a08386ba1508556397802d027c04a0158bfe01a40830839c2e24d80b209f824e73f84e28148f0a1b181a501ac20e9248baa20386ba2f69bb616940570078561012c0f6007c55a0078012008846a0398069007c022013885a00786ba00480660158a0e0839c2e02093fe0129fda77d903a3798015020d62a13c94c5015dcee6f18055007c46a013820e2a88012924801d00dc0d21fd8de608b88aa22f85e22ee8f41007e0f203486ba0198a0e2039bde1af83460748d4604385e20278f4200d824e07a8762333801e2bf8856323406b008804e083822608d87f63c28d4202081fa093827e055803a3189b2e00581d21f39b162a880222168d7e04882e68be85b601a80a65c49e6e5d84123222889e22882ce30485b62159fdd029c4f657b962e83295c101ae186908805756f962a8c595e9012cdd27059c0a02997e9008c012015804a0839c2e283802215c804a04880ea26fa0f2004806a05f815e0ef8325048c182114801201a812205f41830128012283806a05f820e70b86ba08d822626f87f60c28f6e00282d905fd4326f194bd01aca0e0839c2e0048056012806a008e44a039845e7be83620028d420208d3a222853e0b3400b002802229a406b01a815f14f805501ac57201a412300482268ba820e08d87f601286ba26f815e07e8022048415f00281230b6830d01ac04a1ae89be004806a83c83be0c9835e1b3943e13d94c501ac012089a2ea3ef815a32f4057004804a015806a043410b083824e768827e12181762288b12137406b11480e603a89be03482da0368a0e0839c2e01a8222042828e0f782ca89f8cce222889206b8bba05d84dd042c1c207480e603a89be03482da0c9809e07a8b820cb8481027c0e60839c2e048810901ac20e08b87f60058b8201a84e6768a27d01ac32612d943e50ea44e50d405708386ba08d82261f387f607481c20058056008810e114806a35083de06d86ea2188dd23759c1625aa39686e9bda129a20e58a406b2e089be0b6830a120832e0f781b61ba9dba0d694c1015cb8207081d207e800a020832e04384523508fbe120404b012853a015404b01a8012012406b6f784962a8806a074880e083a49270b866a87e809e09f824e042a27e22688aa28a8572057412384081223e7409f203820e924a1fa19a8a0e70b9bde2a8806a074818602781ea379a27e22688aa28a815f0c9a1023e7810e048cbee0574057203820e6f78aa201a80569249c2e19a853e0b986be0e2812209f883609381fa2d68b6e28a8bcd048c18605f8d463d98cbd012caa208386ba048827e093810a40e8ffe0129021048c20e2839c2e1ae81760278de640e8ffe8c59009027caa205f818a05d8a0e0839c2e1aea4926f7806a203885a3db81fa02781960488856060869e148860e2f3418320388fe060419720388a22e984dd048cf6e05f8186065819e27d812220e419f04386be0fa419723f89e2304883a19881830608bae0cf4183126810d05cca4611687460538ab612c40671ce81721f08216019417305d9c2e207407b0f0807905ac45a06f4167)))) (q (q (q (packedGroup 6 0x33804e13c83fd00dc00a00880ce0138452012808202380c1008c0360268096008409b002804e15680ce02f812200dc022002804e020402303380a6008825a002809a1fd8036159409b002804e0968452005809a05385b61a68d0e3f880be0368c7e1838325008c00a013855a00880bd00dc0660838a0e7b69c2e00d40774b7922a4b6926e4a29d226c18075026c75e027809a045920a4889e86483409b14380a249987064a0402313c8b01002c53e0028012033802202697da4b0961221097c9026c022002813200880aa002801203392c64868ed63b69c0a0428e7e0569bf603f402302a800a008809a4b792ce2fc8b9e1ae980a49a409b00280ce02a8022004809a04e8be605486ba482409b00280ce02a802200484521ae809a32c84f2030409b2fb809a02b9d3e43492c902ac00a159408f351a0f23ef400b004808a114800a7bc880e1229c96854855a19a814228a822608d87c20828e3a0238d3e012a2620e68626277872e0fa82862aa88b6864408f2038236082822619a801203389aa8a783e20f782aa1b281b606881fa1d6865205e400b0968012114808e7be80e6881815e0f7813e350802a002408f00480ce15680be0488012033845202080aa13d8eb202340ab02a92c9057c25a004808a11480e69219ee23199f0e6039bb60d9415b6f781ea9174153434921d02ac0aa17741471cb87ed023c082489922248791863ab82020928b9a096920a7368e4e3748b2a1409b3600585de09c87f602341432eb892504ed22a007961504acdf60b741276078322668412314084f258341174898042584411325fa375021cb9e0449e627088e7e488926625a8b3a021411348a84f64b6410b28f92bd040cb6246940ff7d68015034cbae201a369030c0121159bde07081d2156880e47491d646d8b9e798847687e8e7e10599fe73c81d9012c80e0128bce2f48fd67b840bf0ff808217740b33b68eea7f68ef102bd25e7f6926502ac2d210c99fa279893a02b9a2669a840e62f40a724b9219028cdfe4b5409f46d91c647391be25b91b9026d22a7f692d9020c05201b801e02680824f9409b73d805b014806e02840530048bee026805a00780527f681464ff93423748dd66e59fa219b87a5014c012026806e01680421fd801e4d5939e2fb824611f9d264f6932e014846a4e287de01d8706786a3863748dd607b81d22c684aa3449b962809efa1e3852e7e886d2073409b004806e0169f6a6ff8bee09095d2749820253a815209680a9023defa039815619a81ea16e406f0168042007802e6dc808a2ea9ef229b806e02693a23d58f5a4d6848a02381162a693de4ec84f24c295060c1938d026c06e010802e6dc808a7bc8a6e2ea805a0268f0e78c808e70985d6437409b010802e6dc808a854848a6ed809901bc02e0168bee09180426dc808a7bc8baa1fc801e0279c96854848a2c69bb671180ba3968d1235e852a0db806e3c39e320239c262ba8f223ca84123c6406f01082fe01b409f01087f283b9c468e18462396408f1d49c9501cc14e2928746343816a1bd82b61b480c1016c0721f893fa01c801e01680830048081016c0421fd80721f8805901cc85a007804200b807202780b2029916a02397121cf9c75029c0421fd884a02940b3010807200b885a007809e2f78f4e1d180124d584f24c181420ad409f6dc87e607c9c96854a39a8748aea255407300b8072010801e027916a4f997de02390a65c4409f01087f6212809e029c8e201687de02980ab6ff95bd029ccd6737409f2fb8042212801e4f68f4e023938a1f79cda1c48dd23758dda35e9bf63549c468d08c222c6932e280a4aa0538452163a2264eb84ca17e85f602f8abe79581a101cc0426dc808a2eaa1526ed9c96007884a0119ef23888072026ca2a6e3822501ccb1a01081f2388884a007806e3d58a2a0238dee0509e5234f8256044a48501bc246007885a4779c4690f8e6e7199cda01b950602682ca15c82c101be1964cf405b8e1891e7864057022804e11a8baa1f9880e725a1528e69c2678c8a8e2b88ae61378059010c0423a38015010c042013801201580161f4801e01b8072020c4f64d6407300787d201b885a075a42101bd35686193e5015c0420048055016c80e19a810e012a19203089c1015c01e216802e1f98a8e725a1528e68aea01282c20138455012c4da01b8225010c0163a3802e004808a00587d200780424d4a1864f784f64f69c96203848a854804a7bc404300480420158016007853e016857207784f611d932e10a8415016c01e0569311015c246005801e04e80564f9935a077850e3bf9dba4c2812a1ba85ed015c7d2007a1867118e6e7198da22189cda8e486ea1c0933e16384a24d1404300b80120229c96203848a8549ef2010804b0229bb628a853e19a822608da07223e8dbe15c8c362fa820a040a0520eb404300b808a6ed8b8a22f88ae22e8aaa28a866a08d8572043820a86486c900bc01e159402722988b22a986d5007c6ba) (packedGroup 6 0x916802d009c0028c280320018f160079d6602d400300e800600a85860a1858a8cc802600680160008efa73b8bc602d403b00a81aa055879a29b85860a1858a8cc8a0e009801a42290923c59eaa3a29b9a1df8eb900ac02a009801a00088b22298896295804226b803a411908a413940241d403b0018896010802a22c8a563b88ef23b18a1200e40430058002051828500ec01a00088a622589ae0c79aad00ac0022f78015009c02a009800a00b88b22258a6682380ce4538eda4338a1e80b402b009800a005828616088b2161889621289967b38a5a3b6871e04c4027006808213d85023ac8ea20328015006c00200a916e3ba801a0098052451402b000802a759914500ac01621380023ba801a0078fee3d491728df86b61ba8a6e1b5401700580271ca8285006c0023ba80064204017005802603d40170068eda006800a00b802a005803a2858ee100ec00a22c8896009801629688ba00088960098b7a6af8012405401700a801a0008f0e1e68a6e283803a0058efa3ba8e9a1f4861a7d2862a85385ea3af403b0028f9a11a8026012402b00680263bc401b002802e009804245380024518a0600588ba2258b7a006803a00481fa40782ce75581de36698da1f18e660f18c29009c002015805a0018026451804242040270168006015804600a802602d8f1642493fe0908dd26cd8c5609e907605581a9009c05a015802a002802e010804e0099136000828622c88a622587221cb90ce297a08e26b82fa2868136628405b015802a0008efa3ba9cee3b6405700a8f261cc8285011ca0e00ac04600a80333ae800213f8ee900acf1e1568046006803a00c802a6f48e9a3a38ed9011c046002802e3fb8f0e010884644d842a3e340470018bfe0a180564138852011871a21e404702d801e011405700190663c3907600090821f68286015805a02d870e00790f5016c8461fe405741d80024208582229889626ba2024114003017800a000a08e01688b22258a5e00c83920154003017805a0a188b222987221b58aa600088523fb405f016828601787220199e8a0a740670a1805e1c886d601688b2229882e2a98156161833202d806641d8eba3c5a17a84981fe411871226c406702d82860178722016882e16185820018ee210d8066061997614987123af406702d9a561c48fb9017c05a0a1858203380b60178c16019806e0018ee23b18eca1c384366949a56164872e3af406f01780ce02d805a01b406701780ce02d805a019806f41d904e3ae870e0078f16160a0b241987d2504406716285860a1a0921078c1601685820018ee23b18eca1c3a0da3778e1e0198baa6d38a6e0ac8ad621b8a0200b8672113872e3a8895a3af40670168026016818e0d3405f01980ce01780b64248eba422801e70c8f15019c0ce016805e22588b229580b60a180063b88ec63be8ef21c39e4a2f9872e3af87de7f0405f225805a22c8a56033a17a3cb81fe01980060178ee23b18ef210d8a12699406702d90764138eba24f8f15017c41e01680063b88ec63bc81ca3a6405b3c38a0e159404b00288b2225a08e2998049015c5720124003002802e00a803a00c801a845800222c88963c38a5a662404b002802e00688960eb80120b34037002810d00bc02e00d805604c402f00d8006155804a00b8042250806d015c012033804a00d80061558baa02294e27bca07211d880e85489ee0509a2e02e857267f807e0fb8415012c10e01280123058c9255a84f6538404b0048036007804a01584f64c4405700d9cf6012c0360018556007932e01680360018556010801204794ea81b809100dceaa3a980fa01991f601280361569c96122805646091e2080879647a80c6043403700d91e2015c04a03a9ee20898d96201866a54180d26e18cbe0b89fc60b4812500dc03647c92022e780668f491f500dc04a01991f67b389666f09eca77180366fa91e629885be1cd85926a591ea54285b201589da480404b01991f647e805e47c8c92259804a8ab9fea479405f47e807601c805d01dc0fa14e84f6476407303e806647d84f606691d9019c0fa013810d015cc9203c8a763808035012dece00dc016155800647b40233fd80063ab400b14d800a00880e67b89f1a00d804a0338096029404b002802203989c6013804a7b89f1a09680360209226488920a48a920e1f88b962f9a1b1012c00a013808200880e67b89f1a09689c600d807601292d649a92861f88b9686d404b002804e00880e67b89f1a271825a02080ce00d807602c804a00280220399ee27c6803609684526cb9efa0748102021898a005404b0e3807500dc00a00880e67b89f1a1149b2e2719efa0138f0e0228c660ab80de269a3122e0877a1dd81ea19a85ba8288119008c03600280ce013802258484f252b4023008800a04a845201c804a00d80ce023901a407942e57380560c98bee1599616267806656d88d2578408f002845201c8036033808e15680661ae84f252c947651a88da522408f0028036)) (q (packedGroup 5 0x3188cb20bb404730e8c2e0178012008804a011864e20e40470c6806e30e8b5a2038c2e0118b5630d805e004802201280ce20e89fa19584661d681660158092014406f01b80e67b8406f00c80e6541880e2f4852282c80123c2880e7b6802e0038d41007c4f600740630028062000403700d8025018c4ee13d9245011c012008806e0118061014c44a01c83c60144073619989a0ec9879017c80e044405366a83b6619403b3f58bd900ac01a158400f017803a020800e004808e000807a30d80768f1802900ec0522808012023800201e890e01d8039007d2460079699014c08200383ce004808e01e800201c83c2014407301f8001014d892127983d00dc0122c3402f002855d009cac2000401700c8072000801230d8491000c01203380020068015000c01a00b8002004920600d95a6009a2de1df4027000801248180f60168036569805256b87e2058959626e8086009812e564405300080120254037000801a004803601495ae025ddd2481405300d800200680122ea805200c9ef64819b7a203a42607481421458c9a1694053000801a00480f62ea80227bd9ba2264805229b959656483f2563402f00b801e0008012481403700b801e00080120069205000c4fe00480064888002001801232c84fa46d4003004802e09280028978025000c02e0048006092856a03d805a13f92220008036716922900dc006008a3ca2649212168920d000c036001802210b91b60008d16483873a168921100bc01a004933a0019185002c00a00b4003000802d024c39e8db40630e78061023c39e0fe4087294802d020c39e927407f0e79a6d01ec39e7f140770e78df101cc3e200b406f0f6802d019c38600b405f0e7810d016c39e03e4057113802d000c00205c40530008975013c00223b404b0009b9d00fc00200f404700081920528105010cbb20cb403b00e8042127807a6394043361987500ecc860ea83b6127988500ac03a127802900eda4a62383a668a402b32198e9008c01a0088ff600a8eb60a3829a0078f1208085aa0748ac100dca4600b403300680f5008c01a13b802100ac0ce2b3801b0068035009c0260339609009c0260068082487402756880064874017005959d006c00a312802d005c006486400300a80260009d663b680162138fee3be9cee006402b005800221380263fb801a6bd802a00c84f640f402b00580026bd802a0078f02006403300a88ea006402b0068016000884e0098fee75991562e5800a) (packedGroup 3 0x184003000801200280160338006003801d005c02e004c01a016400f00a801a0038012008808a00c80522528069003c00e20380120009c922f39b862e980163f38041005c00200482323f5848618b400f2038002011800e2f39b8608c835612d400f00c8046006800e016802e00580e2035805e20380120088c3a0128c2e2d58b4600d9da200f8252197806627f8026013803900dc012121400f00d804600080127b9820e082802e123800e2b04037006804600da4267b94053016802d00dc0ee00d8047014804600c405301b80020049c922f38ba60d48041011c0462d68012))) (packedGroup 0 0xe0008012)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

set_option maxRecDepth 524288 in
private def s13659 : Store4 := (N (N (N (N (N (L 4650039322884967428 23665336356 4650039322884967428 4650039322884967428) (lf 31327621829) (lf 33484826840) (lf 33317503004)) (L 54878861 16797136956100 220481 7048716735240232) (L 10766857 60132005 51167260 8880229853466676) (L 32527967906 34288293583 17070130262094 17070915895380)) (N (N (L 39129733 23666909226 39129733 39129733) (lf 8247326714725514) (lf 51035567212) (lf 16515252375582)) (L 77335 126615 221531 22573776936) (L 22027 33483510503 33874049054 17478939361332) (L 47532693 16593399697584 16792604 22047377416)) (N (N (L 86665 31721576496 86665 86665) (lf 11759150178276366) (lf 203659) (lf 17478939338782)) (L 19657937923086 46471353370 218023 17339889270824) (L 10562739784406028 65920747 17066632212532 27674057792) (L 66415277 6705586425683814452 17339889242140 8315762698642444)) (N (N (L 53811845 32005741676 53811845 53811845) (lf 28105874121) (lf 213279) (lf 28479367198)) (L 30783396517 124647 217471 8458840945240108) (L 90673 34020383437 34142485568 17488603052096) (L 28642218693 126583 25198620 22855832596))) (N (N (N (L 99973 31718430756 99973 99973) (lf 8177095005538440) (lf 128635) (lf 17349552955420)) (L 13380115 45639 203083 8456091629279272) (L 27546121 64869095 34142485532 8950873476077620) (L 92725 17486886587598 17070935568468 8882982927523924)) (N (N (L 43326085 87082 43326085 43326085) (lf 10891856397) (lf 66448093) (lf 23102248990)) (L 77447 31765077 215393 7473128226723880) (L 16103487915146 33483510473 22591356968 8954172010985524) (L 16791892478100 64875251 25181212 31711090696)) (N (N (L 11278859 31722100786 11278859 11278859) (lf 14321487285390) (lf 206093) (lf 28476211230)) (L 18979 33612207258 214393 8883526777761832) (L 46488229 8812479994762410 26886312000 17070915889216) (L 66152620 34021435093 16515789248540 31712139276)) (N (L 8134151 32401365705 220447 17483234322462) (L 8034429470852228 124611 51133468 8742240069410860) (L 29647401 34019318445 16519569137736 8740319682144328) (L 8036632260609156 61031 34124365852 75796))) (N (N (N (L 75403 32792176676 75403 75403) (lf 104011) (lf 65147) (lf 17488603052060)) (L 11416119827 36375 216399 12392071194664) (L 23800924809 64868007 27700010014 14592713467956) (L 7126927893 15195230769 33874049120 8954176305952852)) (N (N (L 51726981 23936918576 51726981 51726981) (lf 8318658068976836) (lf 51304524910) (lf 17477865592862)) (L 111241 56994505 221537 8880640559717416) (L 6588487205 8742248285587656 17343524698152 17481623703616) (L 33321 125557 34124348444 19900934156)) (N (N (L 44899979 31189946436 44899979 44899979) (lf 13040393805) (lf 208149) (lf 33855406110)) (L 85667 47270113360 212349 14041878659116) (L 12867111 16806894125 27700010048 33317503040) (L 35395 33484556981 14042952394780 23659569166)) (N (L 46472845 16520780028104 210235 34124382238) (L 30914203298 30722629 42762268 14592710311988) (L 15183667757 122479 14595952257100 14595934693452) (L 27037191 66973427 17344721098780 32787982356))) (N (N (N (L 6836920372497540 23665860646 6836920372497540 6836920372497540) (lf 61709003) (lf 66975475) (lf 13766462820382)) (L 55913107 126681 218455 8949222598010920) (L 15966585310344 15194181193 25200158 8951423231895604) (L 30698005 12955629020815408 17350645315704 17350626701408)) (N (N (L 52252295 32795322416 52252295 52252295) (lf 8318657665534092) (lf 66974958) (lf 24184383518)) (L 15899 111305 203117 8881052876580904) (L 14641550861 120427 26219675700 16520084232256) (L 31752757 16808995413 14591099686940 6274519346467852)) (N (N (L 10346576397 31729965136 10346576397 10346576397) (lf 15192072783) (lf 217373) (lf 14595931543582)) (L 24338846373 6381115388755739682 221565 16515789258796) (L 29123087 34020383467 32263430208 17349552955456) (L 104131 34021419701 16516862994460 8596276678510612)) (N (L 107151 23380214458948 209815 17350626701342) (L 10767909 62245573 27700010012 17478939344948) (L 63267497 34288819947 17069861826636 8458845508642894) (L 8106588688450694 13237654830239832 17070915889180 22323153956)))) (N (N (N (N (L 69253 8597240898675748 69253 69253) (lf 31325522569) (lf 17144231350488) (lf 33855422492)) (L 90761 15147331848340 222127 7189454224644136) (L 27546149 118375 32263430172 8950598598168628) (L 16654319568018 34288291535 28496937044 17345794850900)) (N (N (L 43324037 23666909226 43324037 43324037) (lf 105037) (lf 51035564140) (lf 17065010286622)) (L 15895 33074285718 207763 16515252387880) (L 54827 33481412265 34142485534 8742241143152692) (L 64318117 16593399685296 26862435356 22315813896)) (N (N (L 103049 31990012976 103049 103049) (lf 11759150178274318) (lf 208131) (lf 26862452766)) (L 38394410006 113355 199029 17477328748584) (L 46488235 62772939 17068649934900 17070110579776) (L 92332 34022484723 17477328719900 23927481356)) (N (N (L 53828237 32811051116 53828237 53828237) (lf 54894285) (lf 215327) (lf 16521157978142)) (L 6345029317903492 118467 219519 8740315924047916) (L 17064493 34020383405 14045667956808 7473269960645704) (L 30791799493 33354359 32241647644 8315626333429780))) (N (N (N (L 75399 84004 75399 75399) (lf 8177644761352328) (lf 33356411) (lf 17486992433180)) (L 40708755 61017 209227 8737566608087080) (L 22726658697 61198023 42762270 7473267276291124) (L 13919781 15195757161 17483252431956 8953351672225876)) (N (N (L 51714693 8177090820087850 51714693 51714693) (lf 14651005453) (lf 17419646130396) (lf 14591636559902)) (L 77461 25473609 217441 14041347037224) (L 16103487915146 33483510441 26216546344 14045636759616) (L 33333 64349875 32241630236 5991532539160588)) (N (N (L 40704651 32795846706 40704651 40704651) (lf 16383071587470) (lf 208141) (lf 25198622)) (L 22051 58043085 215971 8954170400372776) (L 45435533 121453 26894700608 17345794844736) (L 66152620 34022484709 17065547159580 32785885196)) (N (L 20725263 54893257 198949 32241664030) (L 21031 8530729332999330 22591328284 13768073445428) (L 29655601 8882986311862476 17069324955720 8881057171548232) (L 8036632797480068 65400563 17481623703580 26345506836))) (N (N (N (L 83595 22860551206 83595 83595) (lf 20748875) (lf 66976507) (lf 11842310131742)) (L 11416119813 60951 212309 12392079583272) (L 31317117577 60657319 28496930846 8458842018981940) (L 15717393941 15195218481 34142485600 17074673999968)) (N (N (L 6907426824589445 8315767530480688 6907426824589445 6907426824589445) (lf 7754883078391948) (lf 26267917806702) (lf 24175994910)) (L 29030426760 65385173 197987 14591102855208) (L 6588487181 8742248285587624 26217594924 14183613110336) (L 62017 16808995443 11842310131740 5992632050796556)) (N (N (L 44906123 31726819396 44906123 44906123) (lf 15187877453) (lf 211229) (lf 34124365854)) (L 87715 47270113360 213919 14179318136876) (L 12867087 15195216429 28505319488 33855422528) (L 38467 33484548789 14180391872540 23928005646)) (N (L 73353 109141 212283 17074673999902) (L 15828072088710 64344805 51150876 24184389684) (L 15183667753 17075330639 14595960645708 8458845240207436) (L 54366919 66973415 17482160576540 6203878945082404))) (N (N (N (L 5511685 85030 5511685 5511685) (lf 53843595) (lf 66975467) (lf 14041341775902)) (L 55913093 111255 210267 13766462832680) (L 15966585309320 16270021193 51167262 16516863017012) (L 47539877 12955628752379952 17488621141116 17488066179168)) (N (N (L 44372615 26352846896 44372615 44372615) (lf 8318658068973708) (lf 66972910) (lf 16516862994462)) (L 40707210 127705 207213 8951421621282856) (L 6588484109 28628555 14182431890484 17069842143296) (L 42176373786 16808995381 22573764636 22853735436)) (N (N (L 9434640309031940 31736256616 9434640309031940 9434640309031940) (lf 13040392777) (lf 218397) (lf 27405621278)) (L 23264053893 120549 210303 17065547169836) (L 11292175 34019333837 33337176128 17486992433216) (L 100933 8883537143515348 17066620905500 22050523156)) (N (L 54878863 23380214458900 211265 17488066179102) (L 12866087 62245541 28496930844 7472854959427636) (L 91699 32409245391 14596229081166 8740320487450702) (L 9816541705 33485089513 17345794844700 22860026916)))) (N (N (N (N (L 71301 23933772836 71301 71301) (lf 8177645701663940) (lf 33484820696) (lf 34124382236)) (L 107185 16797136956052 209221 7470929203451944) (L 12866057 6453313995429153830 33337176092 7473129837336628) (L 16654319568018 17487022118118 28505325652 17483234328660)) (N (N (L 51712645 8315766725174314 51712645 51712645) (lf 10891859469) (lf 66451189) (lf 17339889242142)) (L 11783 111193 211297 17065010298920) (L 23130358922 33483510501 22591340584 8882978632556596) (L 64318101 16593130201264 27400354844 23657996296)) (N (N (L 52777609 32795322416 52777609 52777609) (lf 32132404935) (lf 209815) (lf 27400372254)) (L 38394409998 128733 202101 8742239532539944) (L 45438629 62772907 17478949076020 28479367232) (L 129204 33484564181 23102248988 26343409676)) (N (L 73231 54894281 217375 17070915889182) (L 8033879178167428 124651 221567 8951422158153772) (L 29647405 32408705709 14183106911304 14595397822536) (L 28641168005 62071 33317486620 23661142036))) (N (N (N (L 83591 31718430756 83591 83591) (lf 8177645701663880) (lf 32831083) (lf 17350626701340)) (L 47000211 45591 212301 8878304097490984) (L 23800925833 61197991 51150878 8739904680926260) (L 13919765 15195757105 32263430240 8883532683341908)) (N (N (L 43330181 31720003626 43330181 43330181) (lf 14649952781) (lf 51304526966) (lf 16515789248542)) (L 76425 31769177 218465 8739765631359016) (L 31451858058 32407655081 17068646789160 14595394670656) (L 27177 65922739 33317469212 6202638773266444)) (N (N (L 44898955 106576 44898955 44898955) (lf 107089) (lf 198933) (lf 32241647646)) (L 26147 66435797 199555 12392608065580) (L 62216869 16806894187 27423184960 17483234322496) (L 83919408 34022484693 17477865592860 22317386766)) (N (L 27686409350 63283917 216365 33317503006) (L 27021863 117349 26216517660 14042952400948) (L 8737020457 8882986311850156 17344202864712 8951425916250184) (L 101959 66974455 14595931543580 31177363476))) (N (N (N (L 99979 23665860646 99979 99979) (lf 5948486421909898250) (lf 66451187) (lf 12392068042782)) (L 11422415381 23517921840150 214357 8456641385097256) (L 12117354301576 8671741968485542 28505319454 8740316997789748) (L 13912597 12955629021876304 17074693664880 17349552955488)) (N (N (L 43848327 23936918576 43848327 43848327) (lf 8317833031813260) (lf 34291182830) (lf 13768073439262)) (L 8141339 111317 202083 8458840408369192) (L 14642600491 8460291869348008 17068647837740 14595931543616) (L 61993 16807945813 12392068042780 22048425996)) (N (N (L 53302923 32800565316 53302923 53302923) (lf 13040393801) (lf 212253) (lf 14595394670622)) (L 91811 92324440 215421 14591636570156) (L 29123115 16805829165 42778688 34124382272) (L 101059 34021427925 14592710305820 31712663566)) (N (L 46472841 15726848533 219451 17349552955422) (L 30913938566 61196997 26894700572 16516863000628) (L 46488233 33350255 27431583820 8740320219015244) (L 60658375 17488097961190 27674057756 22323153956))) (N (N (N (L 18094597 31718955046 18094597 18094597) (lf 61710027) (lf 129661) (lf 14591099686942)) (L 55929493 126663 212315 14041341788200) (L 87595 16270021161 33328787486 17066620928052) (L 47539861 32409246441 22559079452 17488603052128)) (N (N (L 52761223 27963465776 52761223 52761223) (lf 11759150178276422) (lf 34291182830) (lf 17066620905502)) (L 38125450260 63051 209261 16515252404264) (L 14642600485 28628523 26219692084 17344721098816) (L 42176369690 16807938645 16515252375580 6274931663331340)) (N (N (L 4830535840238408708 32004693096 4830535840238408708 4830535840238408708) (lf 15192072781) (lf 220445) (lf 17069842143262)) (L 24337795717 124645 211867 17340426125356) (L 29120015 34020383461 33865660480 17350626701376) (L 11428729413 8883537143515316 17478939338780 6204151675507732)) (N (L 72329 32940337813 213313 17488603052062) (L 27546151 64342725 28505319452 8458017385254964) (L 27187 34288819943 27700019278 8881057976854606) (L 5912387943877872708 17144231350488 17483234322460 23665336356)))) (N (N (N (N (L 75397 31181557796 75397 75397) (lf 7614145052117128) (lf 33484296408) (lf 17074673999900)) (L 14317310777480 16796599290004 214345 11842323765288) (L 27550249 62771943 33874049052 8739767241971764) (L 32527697042 16524813913294 16521179750484 8742245438120020)) (N (N (L 39131781 31720003626 39131781 39131781) (lf 14651005509) (lf 66448109) (lf 17477328719902)) (L 77459 25473621 213345 17477328732200) (L 31452124834 33481411241 26216529960 8953897133076532) (L 32930876053 30729779 28476193820 31174217736)) (N (N (L 52777609 91186 52777609 52777609) (lf 16383207118022) (lf 203021) (lf 27669331998)) (L 38394407950 128715 203659 8882977021943848) (L 45438605 61707947 17480966798388 16521157978176) (L 129196 33484564149 23110637596 27954028556)) (N (L 8134155 63283919 218399 17345794844702) (L 8034428933981316 120515 33337176099 17065547186220) (L 17064489 34019330765 26894712904 8458844703336520) (L 8036082504795268 65143 33855406108 8597238751192084))) (N (N (N (L 99975 31986867236 99975 99975) (lf 8177645701662856) (lf 64123) (lf 17488066179100)) (L 76309 60999 210255 8948672842192936) (L 31317118601 62770855 26894700574 8951010915032116) (L 30698035 15195755057 33337176160 8953901428043860)) (N (N (L 51718789 32793749546 51718789 51718789) (lf 11688643994620996) (lf 51304526958) (lf 17065547159582)) (L 111253 31765065 220075 8950871865464872) (L 88621 33481396905 17339899508776 26868748352) (L 62005 17212950832818 33855388700 8313701114325004)) (N (N (L 53287563 27968708676 53287563 53287563) (lf 10892384841) (lf 202005) (lf 33317486622)) (L 84643 66435789 211325 13766999703596) (L 8315629705185420 16806894157 27431573568 32241664064) (L 99907 34022484661 24175994908 22854259726)) (N (L 73357 63283913 216367 33855422494) (L 22592439430 30726757 24201947164 14180391878708) (L 15179471401 8882986310277292 14183643782220 8883531072729160) (L 20746823 65400551 27405621276 31714236436))) (N (N (N (L 99987 8174891259944998 99987 99987) (lf 54368971) (lf 66451179) (lf 22565376030)) (L 9716666117399556 111303 214359 8878853853308968) (L 15966585310372 119401 25183774 8881054487193652) (L 30698021 12955629021863984 17349571573872 17486992433248)) (N (N (L 43855495 31721576496 43855495 43855495) (lf 8318658068976780) (lf 66974966) (lf 14592710305822)) (L 14875 65385161 221543 8740315387177000) (L 14641550885 8741766846058664 24201953332 27405621312) (L 17066537 16808995429 22565376028 22316862476)) (N (N (L 72205 31193092176 72205 72205) (lf 15187877449) (lf 215325) (lf 17069305270302)) (L 5263726381306497570 92324432 219517 23110647852) (L 12865039 6561189211801688108 51167296 17074673999936) (L 102083 34021427893 24184383516 6274108103346196)) (N (L 90767 15725791765 220475 17486992433182) (L 86569 61196965 27431573532 17066620911668) (L 63267501 29679183 16520106008652 8951426453121100) (L 52792967 127609 16521157978140 8174203796737060))) (N (N (N (L 18098693 6274935689863210 18098693 18098693) (lf 61707915) (lf 51035567220) (lf 22573764638)) (L 14592727393412 102039 218459 14591099699240) (L 23083 15194165801 33337176094 17341499883572) (L 32930883237 32409244337 24172837916 22047377416)) (N (N (L 44372613 31184703536 44372613 44372613) (lf 11757088458443790) (lf 201987) (lf 17341499861022)) (L 38125450252 63003 216433 17065010315304) (L 14642600461 62248619 16518894116916 17482160576576) (L 21594303386650 16807930421 17065010286620 23659044876)) (N (N (L 53811851 32810002536 53811851 53811851) (lf 15192072777) (lf 210207) (lf 14596199980062)) (L 30783394469 117443 213375 17477865603116) (L 20768058528782 32408717997 33874049088 17488066179136) (L 5840189336935760900 8742593090398388 28476211228 8315214016566292)) (N (L 107149 32939281045 219457 11842315376680) (L 12866085 64342693 42778652 8739492364062772) (L 24206197906 34288819919 17070121873486 16521157984340) (L 28104298181 33484826856 32241664028 8174890991509540)))))
set_option maxRecDepth 524288 in
private def p13659 : Prog := (q (q (q (packedGroup 6 0x24548e326e88e121fc8f221f490b23c890916cc99a16c460b25b860916cc96616c4583250858124bc93e160491724d8581244c93a160452b24b8529221c93214a442b244842921fc91610a400322180010f1c87e00043a31588596464433f16683c50bfc1aa0bf403f00f83a10c2c33e0c250e706990e5074c19e07441cf06781cd0f4c3aa0f441cb06781c9071c19e07141eb06881e9092c1a609241e706881e5078c1a207841df06881dd110c3b211043cf0ea83cd0fcc3ae0fc425b0698259094c1a6094430f06a830d0c1c1aa0c1430306a8301432c1aa432475f1f8875d220c1a6220522f12e869e42c4da748c8da6106841613583b648b8da148cc3e6132841948bc69e109845d48ac42e11b47fb19487f90f1c7aa0f151c71ea87921be46b31ac91c5489d1ca23044f71df84f5488c54e22e85a9487c77e47e521b05a8d1113dc83e04a84f51e3c7da200880a1e39119483d0d631451e31dc91cf20791cd309c8ae0e3495b16a895a25788fe0e6482f1538c2520ac82e20a85d5243c9962435133209897122ec96245f890622e48af2d9836222b512b26e91e1309c16e2088c2616a49b726e89b64814d0f208913122bcdae44a920e1f6857605b88021d8879e1e68d9a36a8d0e22b512b36f912a36b5207208914d44ad21631448e71f39166481912a2395217208912305b90e3448851a14590e122bc54e22b51672089165343c11e04a8d0e36a52131e785e1483cdb60da8b65482c6fe21c48ab25389a622a817d1ecc56a1ec52072088859457c55a457520344388f947fc56634351fb04a88ad47dc7da20051eb04a81791ecc7b247a491f26e891d441c57e05e497f260897d14dc53644151f316786c221551ef16788550f1c3c61404d0f1e68d0d47ac59a43748df26088dd479c9aa23e51e326d88591ddc77647351df256895e23f914544dc81644d51db22d895e26b51d71dd883d438d0e2061498b2628399474d19a25389a622a811e45f51cf156911d472c9a623951c71f887e61754d1715f914d240c9062404923260892133fc6c2136846d2d9cb66345836633f51c316a91bf25288bf26e88be027519b15685a945bc69e18d90b5457c7ca2089137216915e16a50df04e8509347c556168c4be1684d1b205914d344c816437809d343c59a1424d0b26e89b64534d0723d88fe26e895e22f895a340d16e06148d324188d1309c94a25689ba25788e226d88fe0de885e0aa83992d9cd0e33f913617891aa3478b66346881645389b626e894a1c985aa34485563404b6744d85762d985e230990d622f89ba25290ce16a85ae3428556466859a341850146ec7de1f585d546dc82246cd18e437d0de45351af23f895e25685a9262c98a26d51ab44d91a71f691a315d8801467c6fe123519b12e84b63448d031948d0145ad16a22f483320d8832175475f20c875d465c59614251930f08501463c14624a472723d894a267839a16b8726210518b02b817d461c69e211518325789590bfc11a0bf517f05b8179446c64a446517b22f89ba45dc8f60e6516f14685a91e1c7da1e18796209916d233c17202782fa23390da25788e9268c94e26989a245cc81e20f516f21a86fb1bc86fa175516b26e8949448c5aa25289ba22f89b644851670be90d9458c56e1948809457c94a456c9ba26d51571948749454c12a43e514f1f388590e4c7a60e44d0734083c234151331ba885d203c80e44c89a214589a625385a9452c17220781460be837623989a62308185451c2d60e651430f9841926ac9a6268492b05c818513dc9aa24a84f544fc94e433513b207883e43d90cd24ac99624a51370e3879e0e150fb15384f643e90cd44cc816203885a44bc9a244ac9a626f5127205880e26889a623089be448d0ee06148af13d892a26588ae05e511f20f85aa43dd0f6268511b1f6864217588361bc8869445c7861e585d5444c95e233510f26988a9442c11e1ff51071508801262c9ba23d49731f6886d203c81620f47ff05a90d605e867f22f89ba229466b1f686271e98566200462316583c2141428f189862215142571798665026c1a6026828e095424f19f824d0fbc3ee00c45fb1798669017c05e17e45e31ff853220343bf262898e25c43a30e885e213b83bd440c19e0168342074497b227898e2234977163846d0f5c3aa0f5496b01c8545251c60e19a488b2228979180c19e0188602073430b067830911dc3aa01886020f4446b11d858611a489302e89762518891220c68e02a82550c2c5fe1d5830a00381d11b7c88225a85b11b6c6da16d86dd231c9ba22f468714a88c6265892d107c0aa1644413107852e10445fb0ea84fe17e83d51a0c6861a0859143fc57205950fb2538927269892543dc9a625350f304e816543bc52621650eb0f9842e1308491439c68a09650e321690df233895e27150db05b83751b3c5e619846b71ad86ce17550d705a809d434c53a14c808e10550cf15385a9027c1460614097025809e16450cb0468305) (q (packedGroup 6 0xf5c41a10385ea0f549f727d89fa00c43f705c83f5265c4ca265442b0e98429366c16a44941c701181c50d3c34e366493304a89311f8d17a062473734784be255897e1cd46fb1f987e220c86fa21c44f7487857e13d45630eb85761f6854511ec82211e440b0ea83ae17185be1588409497c542201440b102840e0228665495c77242f524b1f689c11eec4d647145030ea85d216f856a141850204e87b93eccfae0c58fb148fc70a1254acf2b38b1948ec4de47144170ea83ae15c8415483c5260614adf13689b12b2cade12884b62b24adf2b784aa2b149b30ea83b226c51c70ea83ae02185721035167133913f0ec83ae46749530ea83ae25448ab22a8f3d44ac12a1ff51231e791a543ec646492421f18681e1072c5ee089804607241e708781e5187c61e07841e701a861a07950e31558e5941ac81e448421b086900f01a861e0794f4f2528f3f15385a5270c576202421308482060808f4d084d00e0848f3d101c566166879a140404b10185ea01283d11b9c55612a85a5148c556169451f1448522169916a061447b12c86e62708866145851e169923a11e49c327089c6248918211e8512169501b19388050f3c04a17a84060f35007281863627a410325f8955038c0e204084912b3cb1e18d8acd2bbd0062bb8ad212e8ac52bbc4be12d8aed401cb1a2b384ae2be4ff741a831e0c683164228fca3669001088d0023da827e40641c708881c53f3c02204f4faf3f390060cc8fad3f3c32e0ca8fcd1eac04e04f46bb16686ba1ea88553d4c4ba16943a31d883a1018c05a01885051c3c5c6173870d26dc9b625248ef23b85a91acd1c61ac87451ddc55a1dd4dbf137865a1064623158862124fc04e01585051acc8261ac893d1cac14605a872a06140a302890e536ec8c64354db7118858e47c409f1ca809d36cc27a3fd4daf17287bd104c08a104477f1df90f936ac6962104da31a7881e2104d9f1aa8841104c65a1378411366c05a185c5fe074461318586121514c271f38c261694c5305b817d309d12a2524b8b443913d26cc59e1b08461254c56e194840924dc61a07a4933433894e4439271246d17226a88c1243d0d644489c634348ef3698949211c3b2164477717c85a91cad16a43347071f391351c0c77e45c46db231918d1adc60e20c45f305c91bd14ac172062450b05c848720890e1014c052074445f1c1870217544031428502215813617c83cd0ffc16a06143f30fc85450fdc81e23c418306088ca1bb8922121433f0dd81af23b89b1042c3f62e28dae0428d9e15583fd042c3f60568daa04d81ae2e288ae1ec810a15a833e19681d249743f70fd81af36b8dba06b8d9e155920e16a4397020816506bd25636b810a36a856a196808e0e58db615685aa253910e2e2923e06b8d9a1dd910604781650e5d256023810a1968dae36a856a2e2923e491811e0e5910e25385ae458849a14e84190ffc5aa253910e047839749c8c510e4c3e6123410b36a83920e58dae36a8b8a0e487b23668db215a879a47d8dbe0428d9e347894a23891650fec6b620a8855042cdaa15a83921e683fa2e288ae04d87b20cf865e02381d2201823614e810a10643fb0e483f736a91fe0e5cdb61ec835e366439336a839204e83950e4cdae36c8dba36a856a2e28c260e48db615685aa25389522558916246890e25f83fe36784be18d83fa36886da1a790b21ca84e21b8808214b8f5214a80f20fd845e12543fb165919614187620ed83f90ffcb8a36b8db236e839236d855a16a894e26a89163098daa15a86220238da21b684ba1a790b20ff876221143ff15a850e10083fd0e4cb8a3098dae36c8dba36a856a24d8d9e347894e26a839236886da1a789324318fde2008332150808206b8d990e4c56a0e4919549cc16a05e49373098dae36c8daa15a862224d8da212e893226b926f46085ad01dc07605492451acc6ba1ac526b10988f1499c656484493b0f78939498c5761958809497c2f208d525b0f485f211b4dab36a8dad14ac16605087ca14a467719d88f136acdaa433920f25288c64838b89495cc262e2525345a85a5493c82621fc7da21a452f14b853e059400321f8001492c64e175524715d8165490c08e43f523f15c853e137841948ec922255445f108845d48dc656178519324888c943cc57e2164da7231915a345cd1602749bb175843a1bd848d1f1c8161f18865269c822266c7c621649970f9849110dc436119499325288c6060498f022856e1979231260c816216496f10b848d259c61e07a47f320988710ffc562137850e36c83fe36943fb1fc851e0fe495f1bf8943209886924fd1c621a493b109847924dc65e17849331d8879a4618db906fc45e15e884106ec1be06e83d5010c0420128505241c11e143478f15d878d093c1a609341af15a90f1064c19206b48ef24188ed24bc95e24b4887257888522dc95e22d43c726383c5227c98e22748db26088d914ac99614a491b2658991244c9a62444917269891923cc9ba) (packedGroup 6 0x2af830e2a580861ee923a1058a9e2ac865e1098a4e11e8ac2448835a29c430f0ea802a2af84060c388c64638a190c3caae12a8f4e2a9402b2ab802a2a787ba2a5855612a802f0c385a500acaae279816e00b80290c3c5f2286402f2078aae155926a2a5899e48e8da22ac402b28685f249f40130ef802a27c80120c38b2600b8b1a4b68362295402f00b8a010c3c822109817227d401300a8aea00a83be28080122c6802f174817200b814646391b60d5830e24e88c22c98a7a0d882e244389aa4488a562998b2206c917e45c811e0d440130ef802a280923a13689b22c880120ec918e1ff914a23088d20478a7a44389ca4c68c5234680ae2c984661f686cd0efca3600ac9f20ef83aa00a8a421018a2a433894a45691324818a4500ac9f20ef850a00a87da158814224a88c625283e62be402b05c83aa2cd840600a43bf1fb86e605183bd1b9ca1e1b989b62914a1f15881421f687ee0ef86e625389aa45d91711b9c6e616b8af628743bf207817224a92f623088c647289aa25287260dd837a210917243385ae1d3831e19e826a17784a21e083be1ab4b03128926a4b34afb27c86e62b685ae2bdc49a4714aa347189e927dc9123454953137895100acb260278b15007c3aa004802e00a801e27d84062834a2305c809d27ccafa27c8a2129dc9b643349f34bb8b022a889f20ea816a0d58a760278af64cdc7a621852ef0d98aa1218c56a2184fb33eb831a3ec4e1f08992ed27ec4aa38748ab02c88a926bc28a0cd89f91c0c9ae1c0533302b8cfd4cbc08224d532b07f903124dc22a24d82354c9c2f21958749434c6ea2088989218c13a14342b30ac886126ec13a4c6498b262885d19fc53a1f589b90a3c96a0a3443705a927219f8185030c0c210d48471f78642202405f15090d2023805e43f46f31bc86911adc7da11a86b621b417700a802e05d88454c8c59643746170d18615480d202451531f05a929d45dc7624684d1726f88c23454da73699175367d28215f8d9d4c6c7a64b05317197929923cc16e23c485b229910e456894e216851616a53131e791a14c3c9be47292754a6c56e106521f29c835e2ad51c34a68399146c16a48791ea14691c222941c70a481c54c2c4ba16b512f343912e368527705b92754c1c06e40d53032079275436c81e43652ff45c811e0bd83531d883514bec8c6238923d46bcd0e2728902451433f20782fa0cf50f3231872521dc8f646b8d06456851643c45eb1ba8861147c0d64ab447f218917511ac7da21d443717a83d1103c6ca11a43ef044812d0f0c5ea19b407b15c83ee00c807a10340bf035818a147847d010c08615c85960f08622135804210381320fb80be10d52f705c8939125c43a125471f1c7872243041170458175264c16a26485ad068c19e06882294bcc2d240a49af26b91823cf52ef01192eb17b81cd1d5c7560c050df15a90dd4aec7de1f585d644592b90c1c6fe49340230cd828a003830600889f9092c28a092428f0a383f14b9c98a2694fe3166882621542533f8832a408400f003800a0a2825217283054b8d2be34352df051816a24e52db1f69261483c78636e418f45688c6063468f15384f1196c4de196455f156855d02ac68e02a440316684013fdc3123fd50ef36992cd063c18a063857e43b4863231915a217886215f920d4b5d15a1c952d31f788094b3c94a16b44730ec83aa11c52cb20588414b1c0d638652c315991954afd26e27152bb19285e14adce1612c8e254acc2c60e650f743d88411a8c81e130c6a2210439310b84c20e452af06282be23788c9467c4ce4674cff1678cfd46fc16a46f85a51cdc6361cd52a74a989bd4aac82648246bb20986ba1bec6fa21b4e5712f84ba39552a747283794a8c2e20e6529f34183992e6c2c62e646d316780c61b480614a6c55a46b404315c813601051db45a9199470c8c624a4dbb20991f112bcdba25243df05a855a470418312b83de03581811b3c58a21b465b14e853219686cd1aac6aa4a091da2104ec73b184be12a8ef13b1cece12c8ec506ec08a19684120bc81b9489d2260de525b0e6920205f446749684654a5c23608a815224d528302c817d25ec97a02d493f13684690f2c2f60d44067156928216a406310b84c611b40430f2804224f806201952930b38b7945ec2d6479493b45e8185127c49e24e528f03582d61f8448303584814a2cd06451523f48f818920fc81e464883d4a0c94a25888c623889024a0528723e83994a0c172207818a0e6923f0a983793b2c1b208d43e7209886d0f5c3e613283d50c8d08e3f4832240543ef0eb83ed1b3c08a106433f0cf91710dfc5be1718661077c5c60eb85ce0ec923d066c15207a4197065819a0df406f07781e201b828d02ac0aa096422f08d822a18686cd01ac22e01a8235157c5521578ec949fc4a216945f717d81d149ec5fe073406b01a81e936bc5b636b527708f8379479cda2464d1e60e6447f464847d449c1b208a49fb09485b607441bb06e8235))) (q (packedGroup 6 0x1dd8f1d263d216263404b13686ca103804a1d247af4638cc906bc1ae49d46fb36e87ae2098ade1be447313686ca10380c60bb91561d2847601280a3028829d023ccce3348d1a27187060d891821558c3a16b8caa195849a458808e11c498f334915e332437331b837233245a73bc865e16944d3134808e4c5498312c898e32f49730d58c6d1bac6ea331492349b88fd247c35643591da38a491b0d58e25190c4da19048d701d81b24cb47033c487020d888c635c894a16b8d1e12c8ed62638ef9233c6c216784da33f80c211848bb0b5931d190c6c233f874a47c843219047034358ccd0dbce6a0db8cb111fc6ea0b5847d19bc65202187010dbcbda3b8836e4858eed0dbcee20db8ee60b5931e2f6436f0db83663ba436f4b68d522b88ae61e3836e38243c312d85210cbc1e607e43170c5900a0cb9095082c1e62d941ff167866e0f085e636d410f0ec810d07dd0360a89051079c1f607f81e607c932907dd00208281f63d081e63fc48a307f90020828f4107fc20207f8f49123c3ae0ec848e004488b38584a2382487f1d1860e1d2410f0eb887e004402b12d8029028c10e028874521fc4ce124426f005800604f4263098826d218c7b6045485b46e880120dc8224a98999206c27e40f47fb1fe826609c8fc51fecf5a09a8f5d09bc26e3fe47e3023865e08d47cf44391891eec61219b426f41b826e41047b70028fcd190c6424454253094832e0cc8fb509ec172489918d098c27a4048262413427b09a8db1014c5fe014427741c831e41842230b0822209e82763e447871d891ed120c12e1208d2d189c85a45f412f04b8c3e2ce833e0d98c2d188d1de433433f31185761888c4e05b862647d8c2a1d8833d189c7da15d91f6189876244e8c39188c16e20787ce260830e1c1885a26f8556153917e314891230c8c3a047844a1888c3504bc12e1e18d7e0d98d411e2d1ca436478704b877605c81462df8436463809e04788c2231878a44389aa252878605f478b1dd8d6d1e1d19a207917216a85ae210876215284564658d591c3d23e081412f20e914a1c381460e3825e1e1812e2948a5635090d623489ca3468d860e8878e35e43a343588c623d914504bc16a34481122938a4a353812e1e38d4504bd18e231894a23089aa05a8da2347809e45c8d3a34d83a234f4113051843646388c247290da044910e3148036207816a0de88c625289aa1c985ae0279172210845604b85de19e86ae22288a11e1c9da2758b762db881e142892a2e188c61e387262de470f4528d261428d3215ec69a25c44832e08c4a360918e05188ce232857a204882210d8922365812a35c8a62297924a46985e61e2887e117911a1b88d6236384b2120470315c923115bc78615b4677206867621046f33118d7e2888d6d0c5c3160c7902115bc56e1f687f9165c59648a46e705a88be22946a346488411a6c8260e2463b00581e918cc05a4ba45f3097826a4408f55174c26a09e8f65169c5720239141114c16a1f8444f1138f8a4278456429444f11390b21148f91113c44e1168f8d168c8361bc455f2b7920d141c9ae003c33600341df0778011140d13e00444ab4598011100c56a100408b0228dbd040c7320408f3d083c91a463420705c929d07ec20607c81f607e8ffd081c20e07f820640b420f3f9820e3fb449f3288c921dc8c9d11ec082491447314e929902fc42612880bd0b7c63a0b78731104c16a062439f02190fd0d4c556127891e0d4437f45a85ad064c5f216b40131048366064801227c8b1e48e8b2a12c85ae1ee8949064c01211e81920df859a0e784722c78ad615583aa15a8a0a141811e22e85a111cc366104439f1668b2a2c683aa15a8a0647485050dfc41211e836600489f22c78b2a2c484b24778f3d064c01211e837e27c839e11c84aa1408b1e2738ad62cc8b1212c852220787022538a8644389aa45c88421a8877a1da869a29a855e18f86321c58a5a16c81b223581921c3901d157c3aa42884ee45f8a09140c5d216f801211e84721ed837e1408ace2c892562c2450327c8012104847a11c84aa12c855e47785a512acad22ca8b1a2cb8b0e12a8f3e1dc89a111cc01227c83aa11c8ad22ca8b1a2cb84aa207852225389aa45c91d61d8886229f447300489f21408b1e2b58b3212c8522207894e26a8da221086a22bc869629a85960318471140c01214086ce05b80120df89f21388aee42b8ace18d8ada2b1881e2c04503004837e140859628090062b284e242b4503004850111ec412004847a0d98ad511ec41200489f211e85561b9927e25283661eec8c64638a3d1b9c41200486e60ea8ade103838d1b9c3662bc440f13680c610346cf165850111ec01210483662c744130048412293836a2ad44130048ab627c8aae1b383aa1048a9612a8a1a15684791b3c0122ad89f22ab855a2ac84b2286847b169846725288c6105c0d614a418305c81810efcfb20c78fad0d4c94a49f430f4af920500ad2520ff401327c80122ab802a) (q (packedGroup 6 0x52c086137929904fc13e0d58c2904fd2621508576211865613982f2020823608c8166016863a04f412701781ae1398126134814a0fd879e0e0921222b8652163816a43588c244392820d8850a35544d3049805e06b92660fd814b486805d049c05e06b84e604983f61e79212194858e4848652499836230f8c3230d84b60c3412720e81ae049838e04ac2ee19584d1017c1ae000814a04a84ea19d805e44a862119dc356320414b00081ae139814a1e79212194858e499838222b867605a868e1a6c6e64a0468f0d88d5d163c6c247b858e23346774998362313414b000814a1ca8f3a146d0d623089aa472910e1e183620e381b204b414b0008cfa338800220790ce25389aa210910e314894a238854e25687860d8827e0cf81b2318405f05a854e498923614e805e1d891fa2a28a8e38192ba46f84b6146849a38486f625b412b13a812a33e814a320412b19d812a13a467744a8e5104ac14a04a44d30208ec9017c53a19584d201746230d88d3113dd10e48189be47289aa13d445349684520e6451b27e8e4113dc78606c838d06bc51a00081ae20b84f5146c00206b851917ec35638d451b13d91b633544f73cb872a33b41af188800246b81ae33843fb16783f901fc07e24d44eb390912a338445323d857e34243f746d8a7633743f320085fa20241af0e88f2d04ac16a04a809e3448e3d04ac09e39040030fd800204a9221000c3f600083f206b869a31e816a22e8e4648292c6386818a02f88c2383892636e87620e1868e0ed840d0fdc00206b8e3a44a8cd90fcc1ae00083f205a912a0278e390fccc7a336814a33c43e30b582ce36243c723080cf44391ca0334247150839506bc1ae00084e60e0824615385aa252894e0d888c6238910e26a86f243581b21e18cf1091ccda3cc90d6230836244391ca26a87ae35f41af000824615385aa25288c606b82630b18959091ccda373816a0b18241082ccf22078c5209f884106bd0d631741a71538959053d146339400300081a615e4017005814e0fc41a706b81461f692da27081ae12a878e069819e11a816a1ce873e09883fe08288c21f3829d06bd2da44881270d881ad033c9aa1e140b70d88356349400300080b6033913215384f605a854e16a89322528e4a23188e2207870d048c5aa25288c643580d30d58c75033c7da153857616a894a25888c624090d60d8839a31082c20b18082316912606c8936054896902dc00202d8e3644c8f2a1468cd502dc0024488cd63ca90d60d888c20e38d7a44391ca26a87ad000c62215e87da4c482d600092de33740031f693120b580b605a824604881264a384520e680ce03488f623e89aa19d88e205a881e47983f606583a6000424705a817a443928502dca2e28c8cde0e6881e23e86a244380b645f4243051893906bc12e312414b04a877d02dc12604881ae0b5881e05b91461e2883e23d88fe13a876a1de88e20de824609080b622383c61b7814a1f483e2221487f480917d13dccea13d8c751ccc2d612e87311a8c2d61a786a11ebc1b21e1d0da4bf917d1d2c6c21e1436f07f8cc63c383de3bf41ff1d28f023a4836e12e81fd1d2c3661d2478b05b92591d2ce8a0db8c92156869312b8f5110ec43a1a443d715c80860f5472712e84b63b344a71e289bd128c4a21298efd1c4c9aa4438d9d1c0cd0e2fe44c305b928111cceda4868ed510cc60e20241af20781ae13043e7208930e343418305181810dbc36e02384322fb83e62ef84721c08bf644883562ea47032078b4e1bad0f246345334be894910cc3e62ef843211cc3662fc443311c91a90f9cbfa208914e27191124638b4d07fc92245141134668e91023c36e07f808e0448373097838d044c3720c484320f9836604485323c643e73318cce207816e1c988e20de90da05b82d6451824249688fa443917e00d83e514cc1121c044330dc831205b8c923a5918e051881e230843609e910e472817e436803602483e725e83ed0dcc3720d58c6e0448e2d0dccc92378914a3a5408f07f808e0dc91321eb83e623f83660e68f0e0b88dc50dcd1320e083710f9cc920f78e9107fc08e10c91aa0dc838e1b08dba0f9834a14c85421f9816613683960e7810607f874910cc25e11c83720c4838210c836633281123c6443332487763a4437310c891e0dc4433378835e3a4408f023871210c887e3318cd231582e220886ea262487f05b92163418f164a88dc91c4c08e10c898e0d887120e392660e1471330e921635d408f023843221f83620d5898e09788be2668712044812e2608cc5266c6d20e092b522fc43221f83560978ec61b48712044899a12f8cc521fc16e16b830e25288be334443332492163a6408f097816e263857610c871221f831202388a6252899e05e85aa45c811e1558762266839e194925d266ce5a0448ca9023c98e231915a46392060238ca521fc4320e247133c89216333443303182ee13686ca1b48cfe1d1887e10c87111ebd182444919a1eb498f2638cd2) (packedGroup 6 0x428ea6325820e1dc8e8a0da8d420ba813d026c3660268bce0f7836d026c36602687762d0409b0dc810a466894e443894a23887ee0c4881e05b877647391e20f4917e31490da065837a0f88c922858a1a1d887660fd876e02b80360bd83ee08e867a1a590de026875e226858632685b216882ee049860617543d30e983d10ffc00230143f71d8932212743e343d91990f4c81e23c43cf304847e2d743c305187ca1a1918d0e8cc1a0008eb90e5ceb20008c110dbcca20008b5d012c38e0bb840e11d80490cfc8220de42fb46d8b410bccc920008b4d0b6cc860008b450afc00245e8b490acc6a215f8939082c20a27f42833ab800230342474458859082c0022aa41af0eb83b206b407709b807500ac55600a41bf162897506ecd460008b7906dce9e0008bfd053c5ee25141234a48bc5026cc8a1a78ca1015c882118846e01583d216d8099046c4a648140b302c920501fc11a1ea400700181b601f40db0008de62398ea902dc08208d40b303389bd028c0b21a98281012c6ca01280c6028408b1e89019017c27e17440030d98001010c7de19f402714086b1006c0ca0af4003017804202d8002006808e05b81ba332850a02f8f1e4aa8ef5006c56a00681be0538089006c0b601087b204884aa1ae92aa00681aa0098a3a2bf8a8203680d60be8fa5048c16e048848602d835631e408b02d820a1ff811e01080b6020816614b8142022892a231894a16a85560d58dfd053c0b6053820b0d8812e364414f02d81be04e856a010814e0e5814224a88c625285aa155851a3b741bf02d8cf20d58c7a06f83620cf41bf02d8cf2010814e32b855616a895a253910e26a80ce08281b231741bb05b8002023844602d8f1a0d5881e38a86aa0d88dc635b81b206e80ce3b4894e0f0405f02d816e0008f020108cda43588c2472836235f82f206f8f321ec805d06fd14a4c08e3a04f8dcd054c4224cc817d04fc13a15a813d053c08604e856a14b8089049c6be139412302d8356393404300080b60db856a0108f2605b8ce60488d06047839a4ac82c20f88dd20208166054835624d81b2391412305b817a1ff910e23e8121010c00202d836e010812602d83a23364043053835602d8c7a2a090d6231894a16b8d1e12e8dfe0108e0d053c0b6017412700080b60db87b222e812504fc39606c80824a5412715a80b628e8cf204f82d632e895a010855632b412302d814d034c8224b5920502dc0b6034812247f811e1ff879a1ec923611c412302d80d20008122049897244c8356023844638c88ee43b8556222866e37d41270f381230e0926622b81220239132049818f05a8699049c08e02c8c3a0b6845233441230d88d65034c0b600080d2048818e47f811e1ff812647f811e0918675063c1260ac91b61204123034812225c816a4a28919048c3ce034c7b2034812206f818e0d88d6906fc36230e4123034912202381220638f1643b849a12885a61c9418f023812b12e84ae16b41230238cc606f8cd1034c7b24488efe330890e3c240b70ff812a03483f6048818e11284f602d444b13d84e9063c12a03483fe0fd852611280b702d906a063444b15986562018762366844a063c8760e6818e229894a49c85aa04785560528356380452704a80d204883f60ff848243583561ff88c6047894a05285aa1558e0513dc542442847913ac35618844d300484ce12344830d58e410ffc3f604a80d204882b20ff84730d584710ffc56619d83fe0d58c7d0ffc656203876220187c21969136155835631a42b30d58c71063c2b2063414b021865214b8149048c66a15e40d304a83f60ff80d215988ba0d590d604888c60d8855625287fe34a8dfa16b811e021865e12684d1034c57a034835646b8c8111cc36230a43ff0fd85fa04a83a20ff444b0d58e3d0ffccd6337881e0b5887e20f86a204787624b08cb50fdc12a0aac7a614d82a904ac00204a83f60f389720d5836238b848241a92da38c43f7000812a0fd89190f3c356388412b00083fe0f3812a023816e1f684aa21b881211c90d623088c6234910e252817e16b844a1604473289878d0f3c3fe2c283ce11c8f09139c1c20a744732c1878d04ac576023812a1ff90d604788c625285aa16b855612684720218652134c52e106412b3338cd2346836226f8c3a1c4812a31543ff0fd8cc63bf86e649c931e0b382c604782c235a88d637043f70fd82d60e688fe46092de4c28cc10fdc2d602392de33043cf3c192060d8835626f8d6613d8e210aac7a604e933626e92460f385e1091c82218941bf12e92e104fc4ba16b894e443891626a91861d8869e04f884106bc492004413f06f91060ed8905049c5661e691f5017c35638e4003000882e000805e336816a2088d1636991ca0de82aa21782a6271911214a4003000805e3cd805e0008a2233d405f049805e06b813e142813e05a824647a88a623188e245683fe1048822149837a0ae8865091c13e1ff811e0918362349424715d8246498413f0d8813d)))) (q (q (packedGroup 6 0xf98ea9018c54221b404b00d838201280621ec91220d980022e58bf21538261018c062012800200d8382021806e4578b9901bc00201b408700d87b2018804a000839a23f918243391c22fc406f0b18b95018c036012800201892660e087b24848086034839a0b081e62e18a762dc406300d87b201280020e080622fb854e01b8959018c06200d87b20129146012800223f9182433919a2fc406300d91221ec804a0e0800201b80620e6408723d88fe456918243392062fe406f00082c60b58b91018c8f623f915a46090ce1c08bed012c03601287b22ef854e16a894a231918e2d040571ec879e4848056163404b01280360e0810a01887b2021921601b92aa448809a130910e25390ce044409b39d8e66119919901bce9a01b8e7d021cc8a01b82f1018c16e012803611186c213687b2023854e433894e443892605f80ae24f81be0ed874a13c404b01280361ec8382042806239c8e8e01bcb8a130406300d8382042816e1ec804a01b9216018912228881fd018ce7e0188e9901bcc9a32282f2018c4ba22a404b00d87b2111808e433894a231918e05b80361ec844602390ce253910e05f80ae01b859e0e0810a3268c9e0218c8e10b8062093823e0b2804a41180ee265408712c816e00d87b2111808e433894e443817a047895625f8382042823e0b286ee040804a0b7862e15c80861358c2e106853e490406f00d91221ec844602390ce01b894a1b68ca501bc0361ec844629d808d015c652484404b04282ca321863612f873604086961a98c8e32284c610b859e015922a11880c24154037012803601b80ce012806e00d8ec101bc03620891b20db403701b804a00d8122012806e00d8ea901bc03604691b62d4406728080022ab404346885e2192804100dc04a02c8036019804a00d80b2026403702c8036012809e0008b6201b8bfa04e89ba0528be64638bd612d837d01bc20605c881e01b409f01280b22f48ca600d809e04e89ba0528e7e051802a398409f02c804a329817202740b302c8002142814e4578b59053c0b2142800200d9206271918243382f204e89ba0528b4a0c384b62d140b302c850a2d040b341a80b24578c9d02cd06a00d80b21c18342155814a0b6413f4c181f24054127078832d034c3460d085e214d81ca491403701280360348eaa048c00230240d300d91b6034411b48680d332580022d440370128036034803604680020f3411b0db92162f340d33b080cf0008c2100dc04a00d80ce03492062719182000915e0a082aa4338bed034c03601280d2033c00230580020498b61019c0022d880663074037033804a046831200d8bc64858c9900dc0360be411b32981720aa809f0278e9900dd20626f89aa4b2816e472833e19e89c6460910e44b811a207830e05f817a43384b202480360fb89122278429033c04a0268d1a27191124578bca4358c9d026cebe1dd8ca5012c0ce02683fe012409b0268122033804a00089fe280878d048c0ce012838e06d81220008b760b9812f2d4817209041230008b5206d81b2051881e00092f6463827a0b088c208e89aa3688bde0318daa0a7409b033804a000809a30040cf033804a00081224b684aa1e3836227541230e3804a00080ce0488b5e0e58002288918e2fd88c626e894a4c28be1048c12e000820604982c2048813e2888bed04bc0022d582be26e82d606982f1049c81e1ba40cf012809a0e880020dc8b962078b5a08181720b082ce2df813e2fc806f14c90cd012c09a01b804a3a88aaa2ab878d012c06e03387da0aa916212a878e28589e20518a9206191be00a849a0128a99033c09a3ae8bca327816e46388c2443817e231894a26a814610d811e20785aa08385ae433884215287623a484564658e75022c3921bb8e8101bc06e3a98bc20268ea21f6808a0e38c9646388c215d8d423a780ce0d1829220181d60b4821e40a406f01b819e2ae8a1604989e101bc1a206681a21f68576022814e20187621e887a60d1833a04b806e18781fa041821101bc87a204883201b911e18a83ea061c54e438414f0de838e068808a02681860538339061c7a21ad414f04b861e18386e218b831208083420a4814e070839e19c81420a3881e05c818623088c623491ca26a894a0dd819645c884216a90ce1d385de14485161e0891226183a616c81da182428f32681d64bc42030a380860758fea0808f450a3c2f60a381720d241c307083361d785d50dec46a06842f70f282f50d2c11e04e87fe0278bbd0cecbce3ac836e463816a231809e2528e9616b89ba12e8e790bdc81e0a381720dd88ea4609112340428f3268b4232180ce12f894e14841a30268eba3ab8c9e05c8bca1ff918e027820e04788c23a4876226a856a4658da239d419b0ea89e6286933605a809e2a9408b0bd87da15d808a020838e06c82ea08d822a06887e2191819a158847a20c834a0ce887a1d7845e0a342f702683723ae8c9e04281b22f281270f1918d040c4b21bb8101026c3660268372) (q (packedGroup 6 0x51884e050824a01b403703b86960068052004814617f814200d40ef054800a141801a0148146004810609f80ed041c14a00440ef3e1831a3d840e33dd826a3e440d717987b9020c83a0124077012879a0018762018835a0044063004809a01880024548d3d00cc10603e8109005c01a1d540070128102001808215d808e006802e1e6885221287961d5807602280ee24d81ea04682321fd865e0358682164843a10f801600c40d70068012218908e0c68fd102fc32200440bb02680021ff8c2d026c01e2db408f012813a004801a21380b100fc03a00f84ee242889602e80020238e89019c01e2f040630078d4100ac13200c401f0d58013006801e05b80120068b9e0188dee00a91da104402b004801a2e7804a0188dee0198df215680d637792aa05a802a1a48dd9019c0120068065018c012006816e0188df2019d2162e7406305b801200687da019804a209924e2e787fe15d8062047809a0e7847a0fc4067004801a01287da00b924e257855e03886e23778dda0d48dd5004c01a05b8172004928a00a401305b801a000817201283662ed80120198da62ee4067000802e0c1855e2e980be2e84013019800200b82ce2da80124c98ba213380be2e9416f0068c660008b3d03dcf863d883263e540570158bc603d8c9a48581b5015c0f606d80021428b55001c00601540130048055014c25e014416b1b48055054c25e185414f09785f5052c25e3fd4147097834d050c25e0c2413b0a6805504bc25e074412b0a48055048c296015411b0a28055044c286015410f0bb8055042c29e01541030ba8055031c0c601540f73ad8002305405f05c8835004c01201740ef0048245038c01215b40d300483f901ec01201e40cf00490f9032c01220a40c300485d500cc01200c40b30c582fe094409f432831500dc09e02c831a00d8fb902cc81a3dc409f1fe826a09c831a3de406f027831a01b409f4198f82099904901bc7fa3ef402f00b8a6e278819e06a8a1605184360478321019c6c6015402f0d580b100acdea0008bb1007cde60008bad004c02e000801200a801e1ec921d004c066000809e0eb80120ec919e01b4067027810e03284d21b883ae00483b246780662af8ac228687c6271911210489e5027c0c2019801e17385c616f86d602786620338a962af8a9e45b8ab1033c00216f809e03085ce1b58a0628389ee1a780cd027c02a007809e00440cf019801e17185be198900642d40c300786ce00a40670078a0a0008ab500ac04a00780c20008ab6030800200a80662868ac2466816a25288c617a818a2ac80ca04340c300a806f0078a12282915e280402b00a802f279801e0d98a0900ac002209802a2a7859e05d402b0008aa612a8ab20078ab6154806612e802d007c01200784c6123802a17385c606b870a032806601b8ab22798a1a15891c60508a9612f899101bc01200784c600a81ae0008a060b580ee019907a12f8aa1007c02a00483aa01980c220e806e033800228189ee00784ba0b5907641e83ba13289e9033c0c2019802a033406f030806600a806e033cab22a789e612e8a1a0ea84062a9854e46f406f0ec83ae00480e20b0883a00a83aa0008a0627b801e12e8f3e255897e01b87da25086e21cc872e1a5805611382ea13289da18f89e901bc02a01b802a03d81dd030c0ce03080662b089e62af906a28640cf00a80c216f85ce1b58066004800228189ee2848a0e12e922e20584ca27a855630940c316f802a17386d6158814203380020308a0627b8a0e0b5869e42040cf0198ab22a789e604a8a19030c2c200a800228189ee28382b2274402b03084aa2b080c22ab80ce0308a1a279906a0518abe00a8ade2a740cf03089522a540c3254800227a800212a8a12000806615588ee27440b329b800227740a309c9045027c4ca102409b1f78431022c6464b4408743a83d501bc5c6173870a123405f1b182ee13680c606f864100dc27e00d40570068385012c01a0e2404300681c500dc5f2017401b00d8382012801a01080862f08b5205c8b8e1fc82c608f86e21bf851e2fa4043006804a00d80562f78b5205c806e30288220e08b8e082806608f833e23a91ca24b89be10989a62fa8c02133879e010406f00d804a0068bc230283822e3806e06d405700d804a08280861be8036012801a2f083822e382c6302808601592e6300408700d801a0128bc20e08b8e06d82e204b406f0b890d1006c0360e08002042804a01b8e6e13088a623888c6006816e08f833e3aa92aa3a08416325406f0068036000804a0e0810a082823e01b86fa3aa406f05b88220cf88ea22d815224b401b00d804a00083820428c96006818e39b401b0128036000801a32581b605b8382042823e0b2806e4ab86e2022406f03280d643a8e81006c03601281b6000806e4488ea239787b23a285520e0810a08f82ca0218e6e32581823a0842e131918e0f088ca0f688de25b84921b88019021c4c202888da22c406f00d804a06d80020e0810a) (packedGroup 5 0x58805e014850e1c8845a422803e3f2405f00490be0cc8fd900ac056016867a0248046006803a07385da18080ae010800a00a405b011815a006803a49e808e00490c60cc8fdd015c036006804600e927a417801205683323f0403b0108036085803a41190260ab80e63e7403b010821600e90320ad80e63e8400b006814e002403b0a882160a980e63e6402b011801a49e802a056805200e845a22486ad014c01242a83323f5404b00483323d8400b00d800a42080a23df403701680520128036001811a044801607e900e015405b014804a04681122284053001811a0058051012c036001823a0178002026403700d811a018403701280364398826046808e04488520164053046811202d4037012882621a87e6001811a023811200580361d0805201a81b9015c08e04487420148055019c49a12e84b239d85963a1405301490ba42d871a41f4063004801a02c40531c790821c58722421404f001802b00080ee348836a37b400701d800615d801a00491a217885361f5802a18c809d00ac012006816638783020ef400715d801200a800617885360598226094402b040800600685e2197802e00a87d6022804a19380d2032840209b80ce1f69236432853a004804e03c84e2125868a25981f609d404f015801a426801e39580da019402b15d80762004017006802e005807e00a804e055815e01484fe04c813618480d609584de01e4053005807e056802a179876200687be018806e228404f01f801600687b613e802a047805202e402b012807e21288520238102016804a005807e056810208a861a05781562128852179801a00b8116013879200a80c201c868215188721fa404f005804a045807e040815e055884a21485e6023801a1ef8dae1d48592151804e02a8109013c102056804e03180de03f844212280861d1822d01fc01601280120c5801a02390ca1d68856166807e1ed85ca096810a01bc5c216e810e040866500ac13600a4017004825200580bd003cbca0038e91016c0960298109008c0820e8400f00080120418c9d002c22203882c209f8266416801200290c6008805a003806d008c27e00682c200290c60048266416812e16e80220c79091038c2220b080e200680120028f9603d812e16e80220c78f8503dc012016800e03d40a7029841d041c9323a8408b15d808903bc3560d6835e352405f3528d4e0178c2d01bd0920c98fdd014c1ee04f403707b8125002c37200d8152002801a0148012))) (q (packedGroup 2 0x3e800a00d801a3dd802a01080463df82a23db821649e8f96056804900ac00a0048f6a0ca815a3d8400b00c802a00280ae00d808e04280ea3ea82ba430821a0ad903900cc02a00d808e416402b00280361a58031002c056024801a00e8602011927a02b80420028e1e056805a001802a) (q (packedGroup 1 0x44003002812a0488002023801a00b800e3278ea200892163af8fe2064849a01980263ab400b002801a005804e0408235007c01e2f2400b) (packedGroup 0 0x18002002801d000c002002c35e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13659 : (runProg 6 (evenMask 217) (s13659,get4 s13659 0) p13659).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 524288 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  intro h16 h23 h27 h29 h30 h46 h64 h72 h76 h78 h87 h92 h93 h128
  have zu := m.upC
  have zl := m.lowC
  have zp := m.poolC
  have zb := m.bitC
  have zi := m.pinC
  have zs := m.sepC
  have zc := m.conC
  have Xaa:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Xac:=zu 3 1 [7,11,19] (by decide)
  have Xad:=zu 5 1 [7,1,37] (by decide)
  have Xak:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Xam:=zu 5 0 [13,21,37] (by decide)
  have Xap:=zu 3 1 [7,11,35] (by decide)
  have Xaq:=zu 5 1 [7,21,37] (by decide)
  have Xau:=zl 1 1 [3,5,9,17,33] (by decide)
  have Xax:=zu 3 1 [2,11,19] (by decide)
  have Xay:=zl 5 0 [4,7,1,21,37] (by decide)
  have XaB:=zu 3 1 [7,19,35] (by decide)
  have XaL:=zu 3 1 [11,19,35] (by decide)
  have XaR:=zs 5 (by decide)
  have XaT:=zu 3 1 [1,7,19] (by decide)
  have XaU:=zu 5 1 [4,7,37] (by decide)
  have XaV:=zl 30 1 [31,28,26,22,14] (by decide)
  have XaW:=zu 35 1 [33,39,51] (by decide)
  have XaX:=zu 7 1 [5,23,39] (by decide)
  have XaY:=zl 41 1 [40,43,45,33,57] (by decide)
  have XaZ:=zu 19 0 [17,27,3] (by decide)
  have Xbb:=zl 24 1 [25,26,28,16,56] (by decide)
  have Xbc:=zu 54 1 [52,62,38] (by decide)
  have Xbd:=zl 36 1 [37,38,32,52,4] (by decide)
  have Xbe:=zs 10 (by decide)
  have Xbg:=zu 20 0 [22,28,4] (by decide)
  have Xbh:=zu 51 1 [50,55,59] (by decide)
  have Xbi:=zu 25 1 [29,17,9] (by decide)
  have Xbj:=zl 38 0 [39,36,46,54,6] (by decide)
  have Xbk:=zc 2 (by decide)
  have Xbl:=zl 14 0 [15,12,10,6,46] (by decide)
  have Xbm:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Xbn:=zl 21 0 [20,23,29,5,53] (by decide)
  have Xbp:=zu 29 1 [25,21,61] (by decide)
  have Xbq:=zu 39 1 [38,37,35] (by decide)
  have Xbr:=zu 17 1 [21,25,49] (by decide)
  have Xbt:=zs 23 (by decide)
  have Xbu:=zu 53 1 [55,61,37] (by decide)
  have Xbv:=zu 33 1 [35,37,41] (by decide)
  have Xbw:=zl 35 1 [34,33,39,51,3] (by decide)
  have Xbz:=zu 19 0 [27,3,51] (by decide)
  have XbB:=zs 25 (by decide)
  have XbC:=zl 54 1 [52,50,62,38,22] (by decide)
  have XbD:=zu 37 0 [39,33,5] (by decide)
  have XbE:=zu 10 1 [11,2,42] (by decide)
  have XbG:=zl 20 1 [21,22,16,4,52] (by decide)
  have XbH:=zu 51 1 [55,59,35] (by decide)
  have XbI:=zl 25 1 [24,27,17,9,57] (by decide)
  have XbJ:=zl 38 1 [39,36,34,46,6] (by decide)
  have XbL:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have XbM:=zu 21 1 [23,17,29] (by decide)
  have XbN:=zl 52 1 [53,54,60,36,20] (by decide)
  have XbO:=zl 29 1 [28,25,21,13,61] (by decide)
  have XbP:=zu 6 0 [2,14,22] (by decide)
  have XbQ:=zl 17 1 [16,21,25,1,49] (by decide)
  have XbS:=zu 23 0 [22,19,55] (by decide)
  have XbT:=zu 53 1 [61,37,21] (by decide)
  have XbU:=zl 33 1 [32,35,41,49,1] (by decide)
  have XbV:=zs 36 (by decide)
  have XbW:=zu 9 0 [8,13,41] (by decide)
  have XbY:=zu 19 1 [17,23,3] (by decide)
  have Xca:=zu 25 0 [24,17,9] (by decide)
  have Xcb:=zl 37 1 [36,39,33,45,53] (by decide)
  have Xcd:=zu 21 0 [20,23,17] (by decide)
  have Xce:=zl 51 1 [50,49,55,59,35] (by decide)
  have Xcf:=zu 27 0 [26,31,19] (by decide)
  have Xcg:=zu 39 0 [38,37,47] (by decide)
  have Xci:=zl 47 0 [46,45,43,39,63] (by decide)
  have Xcj:=zu 22 0 [23,20,18] (by decide)
  have Xck:=zu 53 0 [55,61,21] (by decide)
  have Xcm:=zu 7 1 [6,5,23] (by decide)
  have Xcn:=zl 39 1 [38,37,35,47,55] (by decide)
  have Xco:=zl 18 1 [19,16,22,26,50] (by decide)
  have Xcq:=zu 23 0 [21,31,55] (by decide)
  have Xcr:=zs 54 (by decide)
  have Xcu:=zu 9 1 [8,11,41] (by decide)
  have Xcw:=zl 19 1 [18,23,27,3,51] (by decide)
  have Xcx:=zu 51 0 [50,55,35] (by decide)
  have Xcy:=zu 25 0 [27,9,57] (by decide)
  have Xcz:=zl 37 1 [36,33,45,53,5] (by decide)
  have XcA:=zu 12 0 [14,28,44] (by decide)
  have XcB:=zu 43 1 [42,35,11] (by decide)
  have XcC:=zu 21 0 [20,5,53] (by decide)
  have XcD:=zs 52 (by decide)
  have XcE:=zu 27 0 [25,31,59] (by decide)
  have XcF:=zu 39 0 [38,47,55] (by decide)
  have XcG:=zu 17 1 [19,21,25] (by decide)
  have XcH:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have XcI:=zu 22 0 [23,6,54] (by decide)
  have XcJ:=zu 53 1 [52,55,61] (by decide)
  have XcL:=zl 41 0 [40,43,45,33,57] (by decide)
  have XcM:=zc 5 (by decide)
  have XcN:=zu 19 0 [18,17,27] (by decide)
  have XcP:=zu 23 1 [19,7,55] (by decide)
  have XcQ:=zu 54 1 [55,52,62] (by decide)
  have XcR:=zl 34 1 [35,32,38,50,2] (by decide)
  have XcS:=zu 35 1 [33,51,3] (by decide)
  have XcT:=zl 41 1 [40,43,45,33,9] (by decide)
  have XcU:=zu 19 0 [17,27,51] (by decide)
  have XcV:=zs 50 (by decide)
  have XcW:=zl 24 1 [25,26,16,8,56] (by decide)
  have XcX:=zu 54 1 [50,62,38] (by decide)
  have XcY:=zs 37 (by decide)
  have XcZ:=zu 10 0 [14,26,42] (by decide)
  have Xda:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Xdb:=zu 20 0 [22,28,52] (by decide)
  have Xdc:=zu 51 1 [50,59,19] (by decide)
  have Xdd:=zu 25 1 [29,17,57] (by decide)
  have Xde:=zl 38 0 [39,34,46,54,6] (by decide)
  have Xdf:=zl 14 0 [15,12,10,30,46] (by decide)
  have Xdi:=zl 29 1 [28,31,25,21,13] (by decide)
  have Xdj:=zu 39 1 [38,37,7] (by decide)
  have Xdk:=zl 17 1 [16,19,21,25,1] (by decide)
  have Xdm:=zu 23 0 [22,21,31] (by decide)
  have Xdn:=zu 53 1 [55,61,21] (by decide)
  have Xdo:=zl 35 1 [34,33,43,51,3] (by decide)
  have Xdr:=zu 19 1 [18,17,3] (by decide)
  have Xdt:=zu 25 0 [24,27,17] (by decide)
  have Xdu:=zu 55 0 [54,53,51] (by decide)
  have Xdv:=zu 37 0 [39,53,5] (by decide)
  have Xdx:=zl 20 1 [21,16,28,4,52] (by decide)
  have Xdy:=zu 51 1 [55,59,19] (by decide)
  have Xdz:=zu 27 0 [26,25,31] (by decide)
  have XdA:=zl 38 1 [36,34,46,54,6] (by decide)
  have XdD:=zu 21 1 [17,29,5] (by decide)
  have XdE:=zs 53 (by decide)
  have XdF:=zl 29 1 [31,25,21,13,61] (by decide)
  have XdG:=zu 6 0 [14,22,38] (by decide)
  have XdH:=zu 39 1 [37,35,7] (by decide)
  have XdI:=zu 18 0 [19,22,26] (by decide)
  have XdJ:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have XdK:=zu 23 0 [22,31,55] (by decide)
  have XdL:=zl 53 1 [52,55,49,61,37] (by decide)
  have XdM:=zl 33 1 [32,37,41,49,1] (by decide)
  have XdO:=zu 9 0 [13,1,41] (by decide)
  have XdQ:=zu 19 1 [17,3,51] (by decide)
  have XdS:=zu 25 0 [24,9,57] (by decide)
  have XdT:=zl 37 1 [36,39,33,45,5] (by decide)
  have XdU:=zl 11 1 [10,9,3,27,43] (by decide)
  have XdW:=zu 21 0 [20,23,5] (by decide)
  have XdX:=zl 51 1 [50,49,55,59,19] (by decide)
  have XdY:=zu 27 0 [26,31,59] (by decide)
  have XdZ:=zu 39 0 [38,37,55] (by decide)
  have Xeb:=zl 47 0 [46,45,43,39,15] (by decide)
  have Xec:=zu 22 0 [23,20,6] (by decide)
  have Xed:=zu 53 0 [55,37,21] (by decide)
  have Xef:=zs 41 (by decide)
  have Xeg:=zl 18 1 [19,16,22,2,50] (by decide)
  have Xei:=zu 23 0 [19,31,55] (by decide)
  have Xej:=zu 54 0 [55,62,38] (by decide)
  have Xem:=zu 9 1 [11,1,41] (by decide)
  have Xeo:=zl 19 1 [17,23,27,3,51] (by decide)
  have Xep:=zu 51 0 [55,59,35] (by decide)
  have Xeq:=zu 25 1 [24,29,17] (by decide)
  have Xer:=zl 37 1 [39,33,45,53,5] (by decide)
  have Xes:=zl 12 1 [13,14,8,4,28] (by decide)
  have Xet:=zu 43 1 [42,59,11] (by decide)
  have Xeu:=zu 21 0 [23,17,5] (by decide)
  have Xew:=zl 28 0 [29,30,24,12,60] (by decide)
  have Xex:=zu 39 0 [37,35,47] (by decide)
  have Xey:=zu 17 1 [19,21,1] (by decide)
  have XeA:=zu 22 0 [20,18,6] (by decide)
  have XeB:=zs 33 (by decide)
  have XeC:=zu 7 1 [6,23,39] (by decide)
  have XeD:=zl 41 0 [40,43,45,57,9] (by decide)
  have XeE:=zu 19 0 [18,23,27] (by decide)
  have XeG:=zs 24 (by decide)
  have XeH:=zu 54 1 [55,52,38] (by decide)
  have XeI:=zl 35 1 [34,33,39,43,51] (by decide)
  have XeJ:=zl 41 1 [40,43,45,57,9] (by decide)
  have XeK:=zu 19 0 [23,27,3] (by decide)
  have XeL:=zl 50 0 [51,54,58,34,18] (by decide)
  have XeM:=zl 24 1 [25,28,16,8,56] (by decide)
  have XeN:=zl 54 1 [55,52,50,62,22] (by decide)
  have XeO:=zu 37 0 [36,39,5] (by decide)
  have XeP:=zu 10 0 [2,26,42] (by decide)
  have XeQ:=zs 43 (by decide)
  have XeR:=zl 20 1 [21,22,16,28,4] (by decide)
  have XeS:=zu 51 1 [49,55,59] (by decide)
  have XeT:=zu 25 1 [29,9,57] (by decide)
  have XeU:=zl 14 0 [15,12,6,30,46] (by decide)
  have XeW:=zu 21 1 [20,17,29] (by decide)
  have XeY:=zl 29 1 [28,31,25,13,61] (by decide)
  have XeZ:=zs 6 (by decide)
  have Xfa:=zu 39 1 [38,35,7] (by decide)
  have Xfb:=zl 17 1 [16,19,21,1,49] (by decide)
  have Xfd:=zu 23 0 [22,21,55] (by decide)
  have Xfe:=zu 53 1 [55,37,21] (by decide)
  have Xff:=zu 33 1 [35,41,1] (by decide)
  have Xfg:=zl 35 1 [34,39,43,51,3] (by decide)
  have Xfk:=zu 25 0 [24,27,9] (by decide)
  have Xfl:=zu 37 0 [33,53,5] (by decide)
  have Xfn:=zl 20 1 [22,16,28,4,52] (by decide)
  have Xfo:=zu 51 1 [55,35,19] (by decide)
  have Xfp:=zu 27 0 [26,25,19] (by decide)
  have Xfq:=zs 39 (by decide)
  have Xft:=zu 21 1 [17,29,53] (by decide)
  have Xfu:=zu 53 0 [52,55,61] (by decide)
  have Xfv:=zl 31 0 [30,29,23,15,63] (by decide)
  have Xfw:=zl 6 1 [4,2,14,22,38] (by decide)
  have Xfx:=zu 39 1 [37,55,7] (by decide)
  have Xfy:=zs 49 (by decide)
  have Xfz:=zl 53 1 [52,55,61,37,21] (by decide)
  have XfA:=zs 34 (by decide)
  have XfB:=zl 36 0 [37,38,32,52,4] (by decide)
  have XfC:=zu 9 0 [13,25,41] (by decide)
  have XfD:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have XfE:=zl 19 1 [18,17,23,27,3] (by decide)
  have XfF:=zu 25 0 [27,17,9] (by decide)
  have XfG:=zl 37 1 [36,39,33,53,5] (by decide)
  have XfI:=zu 43 1 [42,41,11] (by decide)
  have XfJ:=zu 21 0 [20,23,53] (by decide)
  have XfK:=zl 51 1 [50,49,55,35,19] (by decide)
  have XfL:=zu 27 0 [26,19,59] (by decide)
  have XfM:=zu 39 0 [38,35,47] (by decide)
  have XfO:=zl 47 0 [46,45,43,63,15] (by decide)
  have XfP:=zu 22 0 [23,20,54] (by decide)
  have XfQ:=zu 53 0 [61,37,21] (by decide)
  have XfS:=zu 7 1 [6,3,23] (by decide)
  have XfT:=zu 41 0 [43,57,9] (by decide)
  have XfU:=zl 18 1 [16,22,26,2,50] (by decide)
  have XfW:=zu 23 1 [21,19,7] (by decide)
  have XfX:=zu 54 0 [55,62,22] (by decide)
  have XfZ:=zu 9 1 [11,25,41] (by decide)
  have Xgb:=zs 20 (by decide)
  have Xgc:=zu 51 0 [55,59,19] (by decide)
  have Xgd:=zu 25 1 [24,29,9] (by decide)
  have Xge:=zl 38 0 [39,36,34,46,54] (by decide)
  have Xgf:=zl 13 0 [12,15,9,29,45] (by decide)
  have Xgh:=zu 21 0 [23,17,53] (by decide)
  have Xgj:=zl 28 0 [29,30,20,12,60] (by decide)
  have Xgk:=zu 39 0 [37,47,55] (by decide)
  have Xgl:=zu 17 1 [19,25,1] (by decide)
  have Xgn:=zu 22 0 [20,6,54] (by decide)
  have Xgo:=zu 53 1 [55,49,61] (by decide)
  have Xgp:=zu 33 0 [35,37,41] (by decide)
  have Xgq:=zu 41 1 [43,57,9] (by decide)
  have Xgr:=zu 19 0 [18,27,51] (by decide)
  have Xgt:=zu 24 0 [25,26,28] (by decide)
  have Xgu:=zu 54 1 [55,50,62] (by decide)
  have Xgv:=zl 35 0 [34,33,39,43,51] (by decide)
  have Xgw:=zl 35 1 [34,33,39,43,3] (by decide)
  have Xgx:=zl 7 1 [6,5,3,23,39] (by decide)
  have Xgy:=zl 41 1 [40,43,33,57,9] (by decide)
  have Xgz:=zu 19 0 [23,27,51] (by decide)
  have XgB:=zl 24 1 [26,28,16,8,56] (by decide)
  have XgC:=zl 54 1 [55,52,50,38,22] (by decide)
  have XgD:=zu 37 0 [39,33,53] (by decide)
  have XgE:=zu 10 1 [11,8,42] (by decide)
  have XgG:=zl 20 1 [21,22,16,28,52] (by decide)
  have XgH:=zu 51 1 [49,59,19] (by decide)
  have XgI:=zu 25 1 [17,9,57] (by decide)
  have XgJ:=zl 38 1 [39,36,34,46,54] (by decide)
  have XgL:=zu 21 1 [20,29,5] (by decide)
  have XgN:=zl 29 1 [28,31,21,13,61] (by decide)
  have XgO:=zu 6 0 [4,14,22] (by decide)
  have XgP:=zu 39 1 [38,55,7] (by decide)
  have XgQ:=zl 17 1 [16,19,25,1,49] (by decide)
  have XgS:=zu 23 0 [22,19,31] (by decide)
  have XgT:=zl 33 1 [32,35,37,49,1] (by decide)
  have XgU:=zl 35 1 [33,39,43,51,3] (by decide)
  have XgV:=zs 9 (by decide)
  have XgX:=zu 19 1 [18,3,51] (by decide)
  have XgZ:=zu 25 0 [24,27,57] (by decide)
  have Xha:=zl 37 0 [36,39,33,45,53] (by decide)
  have Xhc:=zs 21 (by decide)
  have Xhd:=zu 51 1 [59,35,19] (by decide)
  have Xhe:=zu 27 0 [26,25,59] (by decide)
  have Xhf:=zu 39 0 [38,37,35] (by decide)
  have Xhi:=zl 21 1 [20,23,17,5,53] (by decide)
  have Xhj:=zu 53 0 [55,61,37] (by decide)
  have Xhk:=zs 32 (by decide)
  have Xhl:=zu 39 1 [35,55,7] (by decide)
  have Xhm:=zl 18 1 [19,16,22,26,2] (by decide)
  have Xho:=zu 23 0 [21,19,55] (by decide)
  have Xhp:=zl 53 1 [55,49,61,37,21] (by decide)
  have Xhs:=zl 9 0 [8,11,1,25,41] (by decide)
  have Xhu:=zl 19 1 [18,17,23,27,51] (by decide)
  have Xhv:=zs 51 (by decide)
  have Xhw:=zu 25 0 [27,17,57] (by decide)
  have Xhx:=zl 37 1 [36,39,45,53,5] (by decide)
  have Xhy:=zu 12 0 [13,28,44] (by decide)
  have XhA:=zu 21 0 [20,17,53] (by decide)
  have XhB:=zl 51 1 [50,49,59,35,19] (by decide)
  have XhC:=zu 27 0 [25,31,19] (by decide)
  have XhD:=zu 39 0 [38,35,55] (by decide)
  have XhE:=zl 17 0 [16,19,21,25,49] (by decide)
  have XhF:=zl 47 0 [46,45,39,63,15] (by decide)
  have XhG:=zu 22 0 [23,18,6] (by decide)
  have XhI:=zu 41 0 [33,57,9] (by decide)
  have XhJ:=zs 19 (by decide)
  have XhL:=zu 23 1 [21,7,55] (by decide)
  have XhM:=zu 54 0 [55,38,22] (by decide)
  have XhP:=zl 9 1 [8,13,1,25,41] (by decide)
  have XhR:=zu 20 0 [21,22,28] (by decide)
  have XhS:=zu 51 0 [55,35,19] (by decide)
  have XhT:=zu 25 1 [24,17,57] (by decide)
  have XhU:=zl 38 0 [39,36,34,46,6] (by decide)
  have XhV:=zl 13 0 [12,15,5,29,45] (by decide)
  have XhX:=zu 21 0 [23,5,53] (by decide)
  have XhZ:=zl 28 0 [30,24,20,12,60] (by decide)
  have Xia:=zu 39 0 [35,47,55] (by decide)
  have Xib:=zu 17 1 [19,25,49] (by decide)
  have Xid:=zl 22 0 [23,20,30,6,54] (by decide)
  have Xie:=zu 53 1 [55,49,21] (by decide)
  have Xif:=zl 33 0 [32,37,41,49,1] (by decide)
  have Xig:=zu 41 1 [33,57,9] (by decide)
  have Xih:=zu 19 0 [17,23,27] (by decide)
  have Xij:=zl 24 1 [25,26,28,16,8] (by decide)
  have Xik:=zu 54 1 [55,62,38] (by decide)
  have Xil:=zc 4 (by decide)
  have Xin:=zu 3 1 [2,11,35] (by decide)
  have Xio:=zl 5 0 [4,1,13,21,37] (by decide)
  have Xip:=zc 10 (by decide)
  have Xir:=zu 43 1 [42,47,11] (by decide)
  have Xit:=zl 35 0 [33,39,43,51,3] (by decide)
  have Xiu:=zu 19 0 [18,23,3] (by decide)
  have Xiv:=zs 1 (by decide)
  have Xiy:=zu 39 1 [37,47,7] (by decide)
  have XiA:=zu 51 1 [50,35,19] (by decide)
  have XiB:=zu 54 0 [62,38,22] (by decide)
  have XiC:=zl 3 0 [2,1,7,19,35] (by decide)
  have XiE:=zl 51 1 [49,55,59,35,19] (by decide)
  have XiF:=zl 17 1 [16,19,21,25,49] (by decide)
  have XiG:=zu 22 0 [18,6,54] (by decide)
  have XiI:=zu 27 0 [31,19,59] (by decide)
  have XiJ:=zu 35 1 [33,43,51] (by decide)
  have XiK:=zu 19 0 [18,3,51] (by decide)
  have XiM:=zu 23 1 [21,31,7] (by decide)
  have XiN:=zl 5 1 [4,1,13,21,37] (by decide)
  have XiP:=zu 19 1 [17,23,51] (by decide)
  have XiQ:=zs 2 (by decide)
  have XiR:=zu 7 1 [5,3,23] (by decide)
  have XiS:=zu 51 1 [49,59,35] (by decide)
  have XiT:=zu 37 1 [33,45,5] (by decide)
  have XiU:=zu 54 1 [55,50,38] (by decide)
  have XiV:=zl 41 1 [40,45,33,57,9] (by decide)
  have XiW:=zu 3 1 [2,7,11] (by decide)
  have XiY:=zu 38 1 [34,54,6] (by decide)
  have XiZ:=zu 23 0 [22,21,19] (by decide)
  have Xja:=zl 28 0 [29,30,24,20,60] (by decide)
  have Xjb:=zu 11 1 [9,3,43] (by decide)
  have Xjc:=zl 53 0 [52,55,49,61,21] (by decide)
  have Xje:=zu 23 1 [19,31,55] (by decide)
  have Xjf:=zl 30 1 [31,28,26,22,62] (by decide)
  have Xjg:=zl 51 0 [50,49,55,35,19] (by decide)
  have Xjh:=zl 19 1 [18,17,27,3,51] (by decide)
  have Xjj:=zl 7 1 [6,5,3,15,23] (by decide)
  have Xjk:=zl 17 0 [16,19,21,1,49] (by decide)
  have Xjl:=zl 54 1 [55,52,50,62,38] (by decide)
  have Xjm:=zu 3 1 [1,11,19] (by decide)
  have Xjn:=zu 26 0 [27,24,18] (by decide)
  have Xjq:=zl 38 1 [39,34,46,54,6] (by decide)
  have Xjs:=zu 5 0 [1,13,21] (by decide)
  have Xjt:=zu 53 1 [52,37,21] (by decide)
  have Xju:=zu 39 1 [38,47,55] (by decide)
  have Xjv:=zl 47 1 [46,45,43,39,15] (by decide)
  have Xjw:=zu 6 1 [7,2,38] (by decide)
  have Xjx:=zu 31 1 [30,29,23] (by decide)
  have Xjy:=zu 54 0 [55,50,22] (by decide)
  have XjA:=zl 7 1 [6,3,15,23,39] (by decide)
  have XjB:=zl 33 1 [32,35,37,41,49] (by decide)
  have XjC:=zu 38 0 [36,54,6] (by decide)
  have XjD:=zl 54 1 [55,50,62,38,22] (by decide)
  have XjE:=zu 35 0 [33,51,3] (by decide)
  have XjF:=zu 35 1 [34,33,51] (by decide)
  have XjG:=zu 19 0 [18,23,51] (by decide)
  have XjI:=zl 23 0 [21,19,31,7,55] (by decide)
  have XjK:=zu 5 1 [7,1,21] (by decide)
  have XjL:=zu 19 1 [18,17,51] (by decide)
  have XjM:=zl 37 0 [36,39,33,45,5] (by decide)
  have XjN:=zu 20 1 [21,4,52] (by decide)
  have XjO:=zl 3 0 [2,1,11,19,35] (by decide)
  have XjP:=zu 25 1 [24,29,57] (by decide)
  have XjR:=zu 38 1 [39,34,54] (by decide)
  have XjS:=zu 21 0 [17,5,53] (by decide)
  have XjU:=zl 22 0 [23,20,18,30,54] (by decide)
  have XjW:=zl 27 0 [25,31,19,11,59] (by decide)
  have XjY:=zu 23 1 [21,31,55] (by decide)
  have XjZ:=zl 45 1 [47,41,37,61,13] (by decide)
  have Xka:=zu 39 1 [47,55,7] (by decide)
  have Xkc:=zu 7 1 [5,3,39] (by decide)
  have Xkd:=zl 33 0 [32,35,37,49,1] (by decide)
  have Xkg:=zu 18 1 [19,2,50] (by decide)
  have Xki:=zl 4 1 [5,6,12,20,36] (by decide)
  have Xkj:=zl 11 1 [10,9,15,3,27] (by decide)
  have Xkk:=zu 39 1 [38,35,47] (by decide)
  have Xkm:=zu 6 1 [7,4,14] (by decide)
  have Xkn:=zl 30 1 [28,26,22,14,62] (by decide)
  have Xko:=zl 51 0 [50,49,59,35,19] (by decide)
  have Xkp:=zl 13 0 [12,9,5,29,45] (by decide)
  have Xkq:=zl 53 1 [52,49,61,37,21] (by decide)
  have Xkr:=zl 7 1 [6,5,3,15,39] (by decide)
  have Xks:=zu 26 0 [27,24,10] (by decide)
  have Xkt:=zu 9 1 [8,11,25] (by decide)
  have Xku:=zs 35 (by decide)
  have Xkv:=zu 21 1 [29,5,53] (by decide)
  have Xky:=zu 29 1 [31,25,21] (by decide)
  have XkA:=zl 11 1 [10,15,3,27,43] (by decide)
  have XkB:=zu 19 0 [23,3,51] (by decide)
  have XkC:=zu 39 1 [38,47,7] (by decide)
  have XkD:=zl 47 1 [46,45,43,63,15] (by decide)
  have XkE:=zu 6 1 [7,14,38] (by decide)
  have XkF:=zu 51 1 [50,55,19] (by decide)
  have XkG:=zu 20 0 [21,28,4] (by decide)
  have XkI:=zl 7 1 [5,3,15,23,39] (by decide)
  have XkJ:=zl 33 1 [32,35,37,41,1] (by decide)
  have XkL:=zu 19 0 [18,17,3] (by decide)
  have XkM:=zu 22 0 [20,18,54] (by decide)
  have XkN:=zu 35 1 [34,39,51] (by decide)
  have XkO:=zu 53 0 [55,49,61] (by decide)
  have XkP:=zu 19 0 [18,27,3] (by decide)
  have XkQ:=zu 39 0 [37,35,55] (by decide)
  have XkS:=zu 23 1 [21,19,31] (by decide)
  have XkT:=zu 39 1 [35,47,55] (by decide)
  have XkV:=zu 7 1 [6,3,39] (by decide)
  have XkW:=zu 51 1 [49,55,35] (by decide)
  have XkX:=zl 37 0 [36,39,45,53,5] (by decide)
  have XkY:=zl 3 0 [2,7,11,19,35] (by decide)
  have Xlb:=zu 38 1 [39,54,6] (by decide)
  have Xld:=zu 28 0 [24,20,12] (by decide)
  have Xlg:=zu 35 1 [39,43,51] (by decide)
  have Xlh:=zu 19 0 [17,23,3] (by decide)
  have Xli:=zu 39 1 [38,37,47] (by decide)
  have Xlj:=zs 47 (by decide)
  have Xlk:=zu 30 1 [31,14,62] (by decide)
  have Xll:=zl 13 0 [12,15,9,5,45] (by decide)
  have Xln:=zl 53 1 [52,55,49,61,21] (by decide)
  have Xlq:=zl 33 0 [32,35,41,49,1] (by decide)
  have Xlr:=zu 51 1 [49,35,19] (by decide)
  have Xls:=zu 3 1 [1,7,11] (by decide)
  have Xlu:=zu 21 1 [23,29,5] (by decide)
  have Xlw:=zl 11 1 [10,9,15,3,43] (by decide)
  have Xlx:=zu 53 1 [52,55,37] (by decide)
  have Xly:=zu 19 0 [17,3,51] (by decide)
  have Xlz:=zu 39 1 [38,35,55] (by decide)
  have XlA:=zu 23 1 [31,7,55] (by decide)
  have XlB:=zu 6 1 [7,4,38] (by decide)
  have XlC:=zs 31 (by decide)
  have XlD:=zl 51 0 [50,55,59,35,19] (by decide)
  have XlE:=zl 13 0 [15,9,5,29,45] (by decide)
  have XlH:=zu 33 1 [37,41,49] (by decide)
  have XlI:=zu 26 0 [27,24,58] (by decide)
  have XlK:=zu 35 0 [34,39,51] (by decide)
  have XlM:=zu 29 1 [31,25,61] (by decide)
  have XlN:=zl 11 1 [9,15,3,27,43] (by decide)
  have XlO:=zu 53 1 [55,49,37] (by decide)
  have XlP:=zu 24 0 [26,28,8] (by decide)
  have XlQ:=zl 47 1 [46,45,39,63,15] (by decide)
  have XlR:=zu 51 1 [50,59,35] (by decide)
  have XlS:=zu 20 0 [21,28,52] (by decide)
  have XlT:=zu 41 1 [45,57,9] (by decide)
  have XlU:=zu 25 0 [17,9,57] (by decide)
  have XlV:=zs 55 (by decide)
  have XlX:=zl 35 0 [34,33,39,43,3] (by decide)
  have XlY:=zu 19 0 [18,17,51] (by decide)
  have Xma:=zu 27 0 [25,19,59] (by decide)
  have Xmb:=zu 10 1 [11,14,42] (by decide)
  have Xmc:=zu 53 0 [55,49,21] (by decide)
  have Xme:=zu 51 0 [50,55,19] (by decide)
  have Xmg:=zu 53 1 [49,37,21] (by decide)
  have Xmh:=zu 39 1 [35,47,7] (by decide)
  have Xmi:=zu 51 1 [49,55,19] (by decide)
  have Xmj:=zl 37 0 [39,33,45,53,5] (by decide)
  have Xmk:=zl 3 0 [1,7,11,19,35] (by decide)
  have Xmm:=zl 8 1 [9,10,12,24,40] (by decide)
  have Xmo:=zu 38 1 [36,54,6] (by decide)
  have Xmq:=zl 28 0 [29,30,24,20,12] (by decide)
  have Xms:=zu 11 1 [10,9,3] (by decide)
  have Xmt:=zu 35 1 [39,51,3] (by decide)
  have Xmu:=zu 19 0 [17,23,51] (by decide)
  have Xmv:=zu 39 1 [38,37,55] (by decide)
  have Xmw:=zu 23 1 [19,31,7] (by decide)
  have Xmx:=zu 51 0 [59,35,19] (by decide)
  have Xmy:=zl 53 1 [52,55,49,37,21] (by decide)
  have XmB:=zu 7 1 [3,23,39] (by decide)
  have XmF:=zl 38 1 [39,36,46,54,6] (by decide)
  have XmG:=zu 5 0 [4,13,21] (by decide)
  have XmH:=zl 28 0 [29,24,20,12,60] (by decide)
  have XmI:=zl 11 1 [10,9,15,27,43] (by decide)
  have XmJ:=zu 53 1 [52,55,21] (by decide)
  have XmK:=zl 23 1 [22,21,19,31,55] (by decide)
  have XmL:=zl 47 1 [46,45,43,39,63] (by decide)
  have XmM:=zu 6 1 [7,2,14] (by decide)
  have XmN:=zl 51 0 [49,55,59,35,19] (by decide)
  have XmO:=zs 14 (by decide)
  have XmP:=zu 37 0 [36,53,5] (by decide)
  have XmQ:=zl 41 0 [40,43,45,33,9] (by decide)
  have XmS:=zl 7 1 [6,5,15,23,39] (by decide)
  have XmT:=zu 33 1 [37,41,1] (by decide)
  have XmU:=zu 17 1 [19,21,49] (by decide)
  have XmV:=zu 38 0 [39,34,54] (by decide)
  have XmW:=zl 54 1 [55,52,62,38,22] (by decide)
  have XmX:=zu 21 0 [20,17,5] (by decide)
  have XmZ:=zu 9 1 [11,1,25] (by decide)
  have Xna:=zu 35 0 [33,39,51] (by decide)
  have Xnb:=zu 19 0 [18,17,23] (by decide)
  have Xnd:=zu 5 1 [4,7,21] (by decide)
  have Xne:=zu 29 1 [31,21,61] (by decide)
  have Xnf:=zs 12 (by decide)
  have Xng:=zu 19 1 [18,17,23] (by decide)
  have Xnh:=zu 24 0 [26,28,56] (by decide)
  have Xni:=zl 47 1 [46,43,39,63,15] (by decide)
  have Xnj:=zu 7 1 [6,5,3] (by decide)
  have Xnk:=zl 14 1 [15,12,10,6,46] (by decide)
  have Xnl:=zs 3 (by decide)
  have Xnn:=zl 51 1 [50,55,59,35,19] (by decide)
  have Xnq:=zl 35 0 [34,39,43,51,3] (by decide)
  have Xnr:=zu 22 0 [23,18,54] (by decide)
  have Xnt:=zp false [17,23,63] [] 0 0 (by decide)
  have Xnu:=zl 59 1 [58,57,63,43,27] (by decide)
  have Xnv:=zp true [13,47,59] [] 0 0 (by decide)
  have Xnw:=zb 31 5 (by decide)
  have Xnx:=zp true [19,21,35] [] 0 0 (by decide)
  have Xny:=zp true [13,47] [32] 0 1 (by decide)
  have Xnz:=zp true [25,35,61] [] 0 0 (by decide)
  have XnA:=zp true [38,59] [32] 0 1 (by decide)
  have XnB:=zp true [41,47,59] [] 0 0 (by decide)
  have XnC:=zl 61 0 [60,63,53,45,29] (by decide)
  have XnD:=zp true [14,19,55] [] 0 0 (by decide)
  have XnE:=zb 44 5 (by decide)
  have XnF:=zp true [19,31,47] [] 0 0 (by decide)
  have XnG:=zp true [14,61] [32] 0 1 (by decide)
  have XnH:=zp true [25,47,62] [] 0 0 (by decide)
  have XnI:=zl 55 1 [54,53,51,63,23] (by decide)
  have XnJ:=zp true [13,14,31] [] 0 0 (by decide)
  have XnK:=zp false [3,17,63] [] 0 0 (by decide)
  have XnL:=zp false [23,53,63] [] 0 0 (by decide)
  have XnM:=zc 9 (by decide)
  have XnN:=zp true [19,47,61] [] 0 0 (by decide)
  have XnO:=zp true [25,59] [16] 1 0 (by decide)
  have XnP:=zp true [31,38,47] [] 0 0 (by decide)
  have XnQ:=zl 57 0 [56,59,49,41,25] (by decide)
  have XnR:=zp true [13,19,61] [] 0 0 (by decide)
  have XnS:=zp false [5,24,53] [] 0 0 (by decide)
  have XnT:=zp false [53,54,63] [] 0 0 (by decide)
  have XnU:=zb 14 1 (by decide)
  have XnV:=zp true [14,41,47] [] 0 0 (by decide)
  have XnW:=zb 62 3 (by decide)
  have XnX:=zp true [21,41,55] [] 0 0 (by decide)
  have XnY:=zp true [31,62] [32] 0 1 (by decide)
  have XnZ:=zp true [31,61,62] [] 0 0 (by decide)
  have Xoa:=zs 58 (by decide)
  have Xob:=zp true [13,31,47] [] 0 0 (by decide)
  have Xoc:=zs 60 (by decide)
  have Xod:=zp true [13,55,61] [] 0 0 (by decide)
  have Xoe:=zb 36 2 (by decide)
  have Xof:=zp true [19,21,55] [] 0 0 (by decide)
  have Xog:=zp true [13,62] [32] 0 1 (by decide)
  have Xoh:=zp true [25,37,62] [] 0 0 (by decide)
  have Xoi:=zp true [41,59] [32] 0 1 (by decide)
  have Xoj:=zp true [41,55,61] [] 0 0 (by decide)
  have Xok:=zu 61 1 [57,45,29] (by decide)
  have Xol:=zp true [14,21,31] [] 0 0 (by decide)
  have Xom:=zb 47 2 (by decide)
  have Xon:=zp true [19,47] [16] 1 0 (by decide)
  have Xoo:=zp true [25,61,62] [] 0 0 (by decide)
  have Xop:=zp true [13,14,47] [] 0 0 (by decide)
  have Xoq:=zp false [24,53,63] [] 0 0 (by decide)
  have Xor:=zp true [14,31,41] [] 0 0 (by decide)
  have Xos:=zb 59 2 (by decide)
  have Xot:=zp true [19,59,61] [] 0 0 (by decide)
  have Xou:=zp true [31,35] [16] 1 0 (by decide)
  have Xov:=zp true [31,41,59] [] 0 0 (by decide)
  have Xow:=zp true [13,21,55] [] 0 0 (by decide)
  have Xox:=zp false [5,53,63] [] 0 0 (by decide)
  have Xoy:=zb 14 5 (by decide)
  have Xoz:=zp true [14,41,62] [] 0 0 (by decide)
  have XoA:=zp true [13,14] [32] 0 1 (by decide)
  have XoB:=zp true [21,55,59] [] 0 0 (by decide)
  have XoC:=zp true [35,55] [32] 0 1 (by decide)
  have XoD:=zp true [35,41,59] [] 0 0 (by decide)
  have XoE:=zu 58 0 [50,42,26] (by decide)
  have XoF:=zp true [13,31,62] [] 0 0 (by decide)
  have XoG:=zp false [17,57,63] [] 0 0 (by decide)
  have XoH:=zu 60 0 [62,44,28] (by decide)
  have XoI:=zp true [13,61,62] [] 0 0 (by decide)
  have XoJ:=zb 38 3 (by decide)
  have XoK:=zp true [19,25,31] [] 0 0 (by decide)
  have XoL:=zp true [14,38] [32] 0 1 (by decide)
  have XoM:=zp true [25,41,47] [] 0 0 (by decide)
  have XoN:=zu 55 0 [53,51,23] (by decide)
  have XoO:=zp true [47,61] [32] 0 1 (by decide)
  have XoP:=zp true [41,61,62] [] 0 0 (by decide)
  have XoQ:=zl 62 0 [63,58,54,46,30] (by decide)
  have XoR:=zp true [14,21,62] [] 0 0 (by decide)
  have XoS:=zb 47 5 (by decide)
  have XoT:=zp true [19,38,61] [] 0 0 (by decide)
  have XoU:=zp true [19,61] [32] 0 1 (by decide)
  have XoV:=zp true [31,35,62] [] 0 0 (by decide)
  have XoW:=zs 57 (by decide)
  have XoX:=zp true [13,14,62] [] 0 0 (by decide)
  have XoY:=zp false [5,9,63] [] 0 0 (by decide)
  have XoZ:=zp false [33,51,63] [] 0 0 (by decide)
  have Xpa:=zb 9 5 (by decide)
  have Xpb:=zp true [14,31,61] [] 0 0 (by decide)
  have Xpc:=zb 61 1 (by decide)
  have Xpd:=zp true [21,31,37] [] 0 0 (by decide)
  have Xpe:=zp true [31,38] [32] 0 1 (by decide)
  have Xpf:=zp true [31,47,59] [] 0 0 (by decide)
  have Xpg:=zu 57 1 [59,49,25] (by decide)
  have Xph:=zp true [13,25,37] [] 0 0 (by decide)
  have Xpi:=zp false [6,23,63] [] 0 0 (by decide)
  have Xpj:=zb 28 0 (by decide)
  have Xpk:=zp true [14,47,62] [] 0 0 (by decide)
  have Xpl:=zp true [13,31] [16] 1 0 (by decide)
  have Xpm:=zp true [25,31,41] [] 0 0 (by decide)
  have Xpn:=zp true [37,41] [16] 1 0 (by decide)
  have Xpo:=zp true [37,41,47] [] 0 0 (by decide)
  have Xpq:=zp true [13,37,61] [] 0 0 (by decide)
  have Xpr:=zp false [9,57,63] [] 0 0 (by decide)
  have Xps:=zp false [18,23,63] [] 0 0 (by decide)
  have Xpu:=zp true [14,19,35] [] 0 0 (by decide)
  have Xpv:=zb 42 4 (by decide)
  have Xpw:=zp true [19,25,62] [] 0 0 (by decide)
  have Xpx:=zp true [14,47] [32] 0 0 (by decide)
  have Xpy:=zp true [25,41,62] [] 0 0 (by decide)
  have Xpz:=zl 55 0 [54,51,63,39,23] (by decide)
  have XpA:=zp true [59,61] [32] 0 1 (by decide)
  have XpB:=zp true [47,59,61] [] 0 0 (by decide)
  have XpC:=zp true [14,25,47] [] 0 0 (by decide)
  have XpD:=zb 53 2 (by decide)
  have XpE:=zp true [19,41,61] [] 0 0 (by decide)
  have XpF:=zp true [25,31] [32] 0 1 (by decide)
  have XpG:=zp true [31,37,55] [] 0 0 (by decide)
  have XpH:=zu 57 0 [59,61,41] (by decide)
  have XpI:=zp true [13,19,41] [] 0 0 (by decide)
  have XpJ:=zp false [5,20,24] [] 0 0 (by decide)
  have XpK:=zp false [39,53,63] [] 0 0 (by decide)
  have XpL:=zb 13 3 (by decide)
  have XpM:=zp true [14,37,41] [] 0 0 (by decide)
  have XpN:=zb 61 5 (by decide)
  have XpO:=zp true [21,31,55] [] 0 0 (by decide)
  have XpP:=zp true [31,55] [32] 0 1 (by decide)
  have XpQ:=zp true [31,55,61] [] 0 0 (by decide)
  have XpR:=zu 57 1 [61,41,25] (by decide)
  have XpS:=zp true [13,25,55] [] 0 0 (by decide)
  have XpT:=zp false [9,17,57] [] 0 0 (by decide)
  have XpU:=zp true [14,59,61] [] 0 0 (by decide)
  have XpV:=zp true [13,38] [32] 0 1 (by decide)
  have XpW:=zp true [25,31,62] [] 0 0 (by decide)
  have XpX:=zp true [37,59] [32] 0 1 (by decide)
  have XpY:=zp true [38,41,55] [] 0 0 (by decide)
  have XpZ:=zl 59 0 [58,57,63,51,43] (by decide)
  have Xqa:=zp true [13,41,59] [] 0 0 (by decide)
  have Xqb:=zp false [17,18,63] [] 0 0 (by decide)
  have Xqc:=zp false [17,24,57] [] 0 0 (by decide)
  have Xqd:=zl 59 1 [58,57,51,43,27] (by decide)
  have Xqe:=zp true [13,47,61] [] 0 0 (by decide)
  have Xqf:=zc 11 (by decide)
  have Xqg:=zp true [19,21,37] [] 0 0 (by decide)
  have Xqh:=zp true [13,55] [32] 0 1 (by decide)
  have Xqi:=zp true [25,35,62] [] 0 0 (by decide)
  have Xqj:=zp true [41,47] [16] 1 0 (by decide)
  have Xqk:=zp true [41,47,61] [] 0 0 (by decide)
  have Xql:=zp false [20,23,63] [] 0 0 (by decide)
  have Xqm:=zl 61 0 [63,57,53,45,29] (by decide)
  have Xqn:=zp true [14,19,59] [] 0 0 (by decide)
  have Xqo:=zp true [19,31,55] [] 0 0 (by decide)
  have Xqp:=zp true [14,62] [32] 0 1 (by decide)
  have Xqq:=zp true [25,55,59] [] 0 0 (by decide)
  have Xqr:=zl 55 1 [54,53,63,39,23] (by decide)
  have Xqs:=zp true [13,14,35] [] 0 0 (by decide)
  have Xqt:=zp false [23,54,63] [] 0 0 (by decide)
  have Xqu:=zb 0 5 (by decide)
  have Xqv:=zp true [14,31,35] [] 0 0 (by decide)
  have Xqw:=zb 57 0 (by decide)
  have Xqx:=zp true [19,47,62] [] 0 0 (by decide)
  have Xqy:=zp true [25,59] [32] 0 1 (by decide)
  have Xqz:=zp true [31,38,59] [] 0 0 (by decide)
  have XqA:=zu 57 1 [56,59,61] (by decide)
  have XqB:=zp true [13,19,62] [] 0 0 (by decide)
  have XqC:=zp false [5,24,63] [] 0 0 (by decide)
  have XqD:=zp false [53,57,63] [] 0 0 (by decide)
  have XqE:=zb 14 2 (by decide)
  have XqF:=zp true [14,41,55] [] 0 0 (by decide)
  have XqG:=zb 62 4 (by decide)
  have XqH:=zp true [21,41,59] [] 0 0 (by decide)
  have XqI:=zp true [35,37] [32] 0 1 (by decide)
  have XqJ:=zp true [35,38,41] [] 0 0 (by decide)
  have XqL:=zp true [13,31,55] [] 0 0 (by decide)
  have XqM:=zp false [9,23,53] [] 0 0 (by decide)
  have XqO:=zp true [13,55,62] [] 0 0 (by decide)
  have XqP:=zb 36 5 (by decide)
  have XqQ:=zp true [19,21,59] [] 0 0 (by decide)
  have XqR:=zp true [14,31] [16] 1 0 (by decide)
  have XqS:=zp true [25,38,41] [] 0 0 (by decide)
  have XqT:=zp true [41,62] [32] 0 1 (by decide)
  have XqU:=zp true [41,55,62] [] 0 0 (by decide)
  have XqV:=zl 61 1 [60,63,57,53,45] (by decide)
  have XqW:=zp true [14,21,41] [] 0 0 (by decide)
  have XqX:=zb 47 3 (by decide)
  have XqY:=zp true [19,37,47] [] 0 0 (by decide)
  have XqZ:=zp true [19,47] [32] 0 1 (by decide)
  have Xra:=zp true [31,35,37] [] 0 0 (by decide)
  have Xrc:=zp true [13,14,55] [] 0 0 (by decide)
  have Xrd:=zp false [5,9,20] [] 0 0 (by decide)
  have Xre:=zp false [24,57,63] [] 0 0 (by decide)
  have Xrf:=zp true [14,31,47] [] 0 0 (by decide)
  have Xrg:=zc 8 (by decide)
  have Xrh:=zp true [19,61,62] [] 0 0 (by decide)
  have Xri:=zp true [31,35] [32] 0 1 (by decide)
  have Xrj:=zp true [31,41,61] [] 0 0 (by decide)
  have Xrk:=zu 57 1 [59,61,49] (by decide)
  have Xrl:=zp true [13,21,59] [] 0 0 (by decide)
  have Xrm:=zb 17 0 (by decide)
  have Xrn:=zp true [14,47,55] [] 0 0 (by decide)
  have Xro:=zp true [13,19] [16] 1 0 (by decide)
  have Xrp:=zp true [25,31,35] [] 0 0 (by decide)
  have Xrq:=zp true [35,59] [32] 0 1 (by decide)
  have Xrs:=zp true [13,35,62] [] 0 0 (by decide)
  have Xrt:=zp false [18,20,63] [] 0 0 (by decide)
  have Xrv:=zp true [14,19,21] [] 0 0 (by decide)
  have Xrw:=zb 41 1 (by decide)
  have Xrx:=zp true [19,25,47] [] 0 0 (by decide)
  have Xry:=zp true [25,41,55] [] 0 0 (by decide)
  have Xrz:=zu 55 0 [53,39,23] (by decide)
  have XrA:=zp true [47,62] [32] 0 1 (by decide)
  have XrB:=zp true [47,55,59] [] 0 0 (by decide)
  have XrC:=zp false [23,24,53] [] 0 0 (by decide)
  have XrD:=zl 62 0 [60,58,54,46,30] (by decide)
  have XrE:=zp true [14,25,31] [] 0 0 (by decide)
  have XrF:=zb 48 0 (by decide)
  have XrG:=zp true [19,41,47] [] 0 0 (by decide)
  have XrH:=zp true [21,47] [32] 0 1 (by decide)
  have XrI:=zp true [31,37,38] [] 0 0 (by decide)
  have XrJ:=zu 57 0 [56,59,61] (by decide)
  have XrK:=zp true [13,19,21] [] 0 0 (by decide)
  have XrL:=zp false [5,17,20] [] 0 0 (by decide)
  have XrM:=zp false [33,53,63] [] 0 0 (by decide)
  have XrN:=zb 13 0 (by decide)
  have XrO:=zp true [14,31,62] [] 0 0 (by decide)
  have XrP:=zc 7 (by decide)
  have XrQ:=zp true [31,41] [32] 0 1 (by decide)
  have XrR:=zp true [31,47,61] [] 0 0 (by decide)
  have XrS:=zu 57 1 [59,41,25] (by decide)
  have XrT:=zp true [13,25,38] [] 0 0 (by decide)
  have XrU:=zb 28 1 (by decide)
  have XrV:=zp true [14,55,59] [] 0 0 (by decide)
  have XrW:=zp true [13,31] [32] 0 1 (by decide)
  have XrX:=zp true [25,31,47] [] 0 0 (by decide)
  have XrY:=zp true [37,41] [32] 0 1 (by decide)
  have XrZ:=zp true [37,41,55] [] 0 0 (by decide)
  have Xsb:=zp true [13,37,62] [] 0 0 (by decide)
  have Xsc:=zp false [17,18,23] [] 0 0 (by decide)
  have Xse:=zp true [14,19,37] [] 0 0 (by decide)
  have Xsf:=zb 44 0 (by decide)
  have Xsg:=zp true [19,31,35] [] 0 0 (by decide)
  have Xsh:=zp true [14,47] [32] 0 1 (by decide)
  have Xsi:=zp true [25,47,55] [] 0 0 (by decide)
  have Xsj:=zl 55 0 [53,51,63,39,23] (by decide)
  have Xsk:=zp true [61,62] [32] 0 1 (by decide)
  have Xsl:=zp true [47,59,62] [] 0 0 (by decide)
  have Xsm:=zp false [23,33,63] [] 0 0 (by decide)
  have Xsn:=zp true [14,25,55] [] 0 0 (by decide)
  have Xso:=zp true [19,41,62] [] 0 0 (by decide)
  have Xsp:=zp true [25,38] [32] 0 1 (by decide)
  have Xsq:=zp true [31,37,59] [] 0 0 (by decide)
  have Xsr:=zu 57 0 [59,61,25] (by decide)
  have Xss:=zp true [13,19,47] [] 0 0 (by decide)
  have Xst:=zp false [51,53,63] [] 0 0 (by decide)
  have Xsu:=zb 13 4 (by decide)
  have Xsv:=zb 62 0 (by decide)
  have Xsw:=zp true [21,31,59] [] 0 0 (by decide)
  have Xsx:=zp true [31,59] [32] 0 1 (by decide)
  have Xsy:=zp true [31,55,62] [] 0 0 (by decide)
  have Xsz:=zl 57 1 [56,59,61,49,41] (by decide)
  have XsA:=zp true [13,25,59] [] 0 0 (by decide)
  have XsB:=zp false [9,17,63] [] 0 0 (by decide)
  have XsC:=zb 31 0 (by decide)
  have XsD:=zp true [14,59,62] [] 0 0 (by decide)
  have XsE:=zp true [13,41] [16] 1 0 (by decide)
  have XsF:=zp true [25,35,41] [] 0 0 (by decide)
  have XsG:=zp true [38,41] [32] 0 1 (by decide)
  have XsH:=zp true [38,41,59] [] 0 0 (by decide)
  have XsI:=zp true [13,41,61] [] 0 0 (by decide)
  have XsJ:=zp false [17,24,63] [] 0 0 (by decide)
  have XsK:=zl 59 1 [58,63,51,43,27] (by decide)
  have XsL:=zp true [13,47,62] [] 0 0 (by decide)
  have XsM:=zb 33 5 (by decide)
  have XsN:=zp true [19,21,41] [] 0 0 (by decide)
  have XsO:=zp true [13,59] [32] 0 1 (by decide)
  have XsP:=zp true [25,37,41] [] 0 0 (by decide)
  have XsQ:=zp true [41,47] [32] 0 1 (by decide)
  have XsR:=zp true [41,47,62] [] 0 0 (by decide)
  have XsS:=zp false [20,24,53] [] 0 0 (by decide)
  have XsT:=zu 61 1 [60,57,29] (by decide)
  have XsU:=zp true [14,19,61] [] 0 0 (by decide)
  have XsV:=zb 47 0 (by decide)
  have XsW:=zp true [19,31,59] [] 0 0 (by decide)
  have XsX:=zp true [19,31] [16] 1 0 (by decide)
  have XsY:=zp true [25,55,61] [] 0 0 (by decide)
  have XsZ:=zl 55 1 [53,51,63,39,23] (by decide)
  have Xta:=zp true [13,14,37] [] 0 0 (by decide)
  have Xtb:=zp false [3,23,63] [] 0 0 (by decide)
  have Xtc:=zp false [23,57,63] [] 0 0 (by decide)
  have Xtd:=zp true [14,31,37] [] 0 0 (by decide)
  have Xte:=zp true [19,55,59] [] 0 0 (by decide)
  have Xtf:=zp true [25,62] [16] 1 0 (by decide)
  have Xtg:=zp true [31,41,47] [] 0 0 (by decide)
  have Xth:=zu 57 1 [56,59,41] (by decide)
  have Xti:=zp true [13,21,31] [] 0 0 (by decide)
  have Xtj:=zp false [5,33,63] [] 0 0 (by decide)
  have Xtk:=zb 14 3 (by decide)
  have Xtl:=zp true [14,41,59] [] 0 0 (by decide)
  have Xtm:=zb 62 5 (by decide)
  have Xtn:=zp true [21,41,62] [] 0 0 (by decide)
  have Xto:=zp true [35,38] [32] 0 1 (by decide)
  have Xtp:=zp true [35,41,47] [] 0 0 (by decide)
  have Xtq:=zu 58 0 [59,42,26] (by decide)
  have Xtr:=zp true [13,31,59] [] 0 0 (by decide)
  have Xts:=zp false [9,23,63] [] 0 0 (by decide)
  have Xtt:=zp false [17,53,63] [] 0 0 (by decide)
  have Xtv:=zp true [13,59,61] [] 0 0 (by decide)
  have Xtw:=zb 37 1 (by decide)
  have Xtx:=zp true [19,21,61] [] 0 0 (by decide)
  have Xty:=zp true [14,31] [32] 0 1 (by decide)
  have Xtz:=zp true [25,38,59] [] 0 0 (by decide)
  have XtA:=zu 55 0 [54,53,23] (by decide)
  have XtB:=zp true [47,55] [32] 0 1 (by decide)
  have XtC:=zp true [41,59,61] [] 0 0 (by decide)
  have XtD:=zp false [20,53,63] [] 0 0 (by decide)
  have XtE:=zl 62 0 [63,60,58,46,30] (by decide)
  have XtF:=zp true [14,21,55] [] 0 0 (by decide)
  have XtG:=zb 47 4 (by decide)
  have XtH:=zp true [19,37,59] [] 0 0 (by decide)
  have XtI:=zp true [19,59] [32] 0 1 (by decide)
  have XtJ:=zp true [31,35,41] [] 0 0 (by decide)
  have XtK:=zp true [13,14,59] [] 0 0 (by decide)
  have XtL:=zp false [5,9,23] [] 0 0 (by decide)
  have XtM:=zb 9 0 (by decide)
  have XtN:=zp true [14,31,55] [] 0 0 (by decide)
  have XtO:=zc 0 (by decide)
  have XtP:=zp true [21,25,31] [] 0 0 (by decide)
  have XtQ:=zp true [31,37] [16] 1 0 (by decide)
  have XtR:=zp true [31,41,62] [] 0 0 (by decide)
  have XtS:=zu 57 1 [59,61,41] (by decide)
  have XtT:=zp true [13,21,62] [] 0 0 (by decide)
  have XtU:=zb 21 3 (by decide)
  have XtV:=zp true [14,47,59] [] 0 0 (by decide)
  have XtW:=zp true [13,19] [32] 0 1 (by decide)
  have XtX:=zp true [25,31,37] [] 0 0 (by decide)
  have XtY:=zp true [35,61] [32] 0 1 (by decide)
  have XtZ:=zp true [35,41,62] [] 0 0 (by decide)
  have Xub:=zp true [13,37,41] [] 0 0 (by decide)
  have Xud:=zp true [14,19,25] [] 0 0 (by decide)
  have Xue:=zb 41 2 (by decide)
  have Xuf:=zp true [19,25,55] [] 0 0 (by decide)
  have Xug:=zp true [14,41] [32] 0 1 (by decide)
  have Xuh:=zp true [25,41,59] [] 0 0 (by decide)
  have Xui:=zl 55 0 [54,53,51,63,39] (by decide)
  have Xuj:=zp true [55,59] [32] 0 1 (by decide)
  have Xuk:=zp true [47,55,61] [] 0 0 (by decide)
  have Xul:=zp false [23,24,63] [] 0 0 (by decide)
  have Xum:=zl 62 1 [63,60,58,54,46] (by decide)
  have Xun:=zp true [14,25,35] [] 0 0 (by decide)
  have Xuo:=zb 48 2 (by decide)
  have Xup:=zp true [19,41,55] [] 0 0 (by decide)
  have Xuq:=zp true [21,59] [32] 0 1 (by decide)
  have Xur:=zp true [31,37,41] [] 0 0 (by decide)
  have Xus:=zu 57 0 [56,61,41] (by decide)
  have Xut:=zp true [13,19,25] [] 0 0 (by decide)
  have Xuu:=zp false [5,17,63] [] 0 0 (by decide)
  have Xuv:=zb 13 1 (by decide)
  have Xuw:=zp true [14,35,41] [] 0 0 (by decide)
  have Xux:=zb 61 2 (by decide)
  have Xuy:=zp true [21,31,41] [] 0 0 (by decide)
  have Xuz:=zp true [31,47] [16] 1 0 (by decide)
  have XuA:=zp true [31,47,62] [] 0 0 (by decide)
  have XuB:=zu 57 1 [61,49,41] (by decide)
  have XuC:=zp true [13,25,41] [] 0 0 (by decide)
  have XuD:=zb 28 4 (by decide)
  have XuE:=zp true [14,55,61] [] 0 0 (by decide)
  have XuF:=zp true [13,35] [32] 0 1 (by decide)
  have XuG:=zp true [25,31,55] [] 0 0 (by decide)
  have XuH:=zp true [37,47] [32] 0 1 (by decide)
  have XuI:=zp true [37,41,59] [] 0 0 (by decide)
  have XuJ:=zl 58 1 [59,56,62,50,26] (by decide)
  have XuK:=zp true [13,38,47] [] 0 0 (by decide)
  have XuL:=zs 61 (by decide)
  have XuM:=zp true [14,19,41] [] 0 0 (by decide)
  have XuN:=zb 44 1 (by decide)
  have XuO:=zp true [19,31,37] [] 0 0 (by decide)
  have XuP:=zp true [14,59] [16] 1 0 (by decide)
  have XuQ:=zp true [25,47,59] [] 0 0 (by decide)
  have XuR:=zu 55 1 [54,53,51] (by decide)
  have XuS:=zp true [13,14,19] [] 0 0 (by decide)
  have XuT:=zp true [47,61,62] [] 0 0 (by decide)
  have XuU:=zp false [23,39,63] [] 0 0 (by decide)
  have XuV:=zp true [14,25,59] [] 0 0 (by decide)
  have XuW:=zb 53 5 (by decide)
  have XuX:=zp true [19,47,55] [] 0 0 (by decide)
  have XuY:=zp true [25,47] [32] 0 1 (by decide)
  have XuZ:=zp true [31,37,61] [] 0 0 (by decide)
  have Xva:=zu 57 0 [61,49,41] (by decide)
  have Xvb:=zp true [13,19,55] [] 0 0 (by decide)
  have Xvc:=zp false [5,23,24] [] 0 0 (by decide)
  have Xvd:=zp false [51,54,63] [] 0 0 (by decide)
  have Xve:=zb 13 5 (by decide)
  have Xvf:=zp true [14,37,59] [] 0 0 (by decide)
  have Xvg:=zc 6 (by decide)
  have Xvh:=zp true [21,31,61] [] 0 0 (by decide)
  have Xvi:=zp true [31,61] [16] 1 0 (by decide)
  have Xvj:=zp true [31,59,61] [] 0 0 (by decide)
  have Xvk:=zl 57 1 [56,59,61,49,25] (by decide)
  have Xvl:=zp true [13,25,62] [] 0 0 (by decide)
  have Xvm:=zp false [9,20,23] [] 0 0 (by decide)
  have Xvn:=zb 31 1 (by decide)
  have Xvo:=zp true [14,61,62] [] 0 0 (by decide)
  have Xvp:=zp true [13,41] [32] 0 1 (by decide)
  have Xvq:=zp true [25,35,55] [] 0 0 (by decide)
  have Xvr:=zp true [38,47] [32] 0 1 (by decide)
  have Xvs:=zp true [38,41,61] [] 0 0 (by decide)
  have Xvt:=zl 59 1 [58,57,63,51,43] (by decide)
  have Xvu:=zp true [13,41,62] [] 0 0 (by decide)
  have Xvv:=zl 59 1 [57,63,51,43,27] (by decide)
  have Xvw:=zp true [13,55,59] [] 0 0 (by decide)
  have Xvx:=zb 35 2 (by decide)
  have Xvy:=zp true [19,21,47] [] 0 0 (by decide)
  have Xvz:=zp true [13,61] [32] 0 1 (by decide)
  have XvA:=zp true [25,37,59] [] 0 0 (by decide)
  have XvB:=zp true [41,55] [32] 0 1 (by decide)
  have XvC:=zp true [41,55,59] [] 0 0 (by decide)
  have XvD:=zu 61 1 [57,53,29] (by decide)
  have XvE:=zp true [14,19,62] [] 0 0 (by decide)
  have XvF:=zb 47 1 (by decide)
  have XvG:=zp true [19,31,62] [] 0 0 (by decide)
  have XvH:=zp true [19,31] [32] 0 1 (by decide)
  have XvI:=zp true [25,59,62] [] 0 0 (by decide)
  have XvK:=zp true [13,14,41] [] 0 0 (by decide)
  have XvL:=zb 5 2 (by decide)
  have XvM:=zp true [19,55,61] [] 0 0 (by decide)
  have XvN:=zp true [25,62] [32] 0 1 (by decide)
  have XvO:=zp true [31,41,55] [] 0 0 (by decide)
  have XvP:=zu 57 1 [56,59,25] (by decide)
  have XvQ:=zp true [13,21,47] [] 0 0 (by decide)
  have XvR:=zp false [5,39,63] [] 0 0 (by decide)
  have XvS:=zb 14 4 (by decide)
  have XvT:=zp true [14,41,61] [] 0 0 (by decide)
  have XvU:=zp true [59] [16,32] 0 1 (by decide)
  have XvV:=zp true [21,47,59] [] 0 0 (by decide)
  have XvW:=zp true [35,47] [32] 0 1 (by decide)
  have XvX:=zp true [35,41,55] [] 0 0 (by decide)
  have XvY:=zu 58 0 [62,42,26] (by decide)
  have XvZ:=zp true [13,31,61] [] 0 0 (by decide)
  have Xwa:=zp false [9,24,57] [] 0 0 (by decide)
  have Xwb:=zp false [17,54,63] [] 0 0 (by decide)
  have Xwc:=zu 60 0 [61,44,28] (by decide)
  have Xwd:=zp true [13,59,62] [] 0 0 (by decide)
  have Xwe:=zb 38 0 (by decide)
  have Xwf:=zp true [19,21,62] [] 0 0 (by decide)
  have Xwg:=zp true [14,35] [32] 0 1 (by decide)
  have Xwh:=zp true [25,38,62] [] 0 0 (by decide)
  have Xwi:=zp true [47,59] [32] 0 1 (by decide)
  have Xwj:=zp true [41,59,62] [] 0 0 (by decide)
  have Xwk:=zl 62 0 [63,60,54,46,30] (by decide)
  have Xwl:=zp true [14,21,59] [] 0 0 (by decide)
  have Xwm:=zp true [19,37,62] [] 0 0 (by decide)
  have Xwn:=zp true [19,61] [16] 1 0 (by decide)
  have Xwo:=zp true [31,35,47] [] 0 0 (by decide)
  have Xwp:=zl 56 1 [57,58,60,40,24] (by decide)
  have Xwq:=zp true [13,14,61] [] 0 0 (by decide)
  have Xwr:=zp false [5,9,53] [] 0 0 (by decide)
  have Xws:=zp false [33,39,63] [] 0 0 (by decide)
  have Xwt:=zb 9 2 (by decide)
  have Xwu:=zp true [14,31,59] [] 0 0 (by decide)
  have Xwv:=zb 61 0 (by decide)
  have Xww:=zp true [21,31,35] [] 0 0 (by decide)
  have Xwx:=zp true [31,37] [32] 0 1 (by decide)
  have Xwy:=zp true [31,47,55] [] 0 0 (by decide)
  have Xwz:=zu 57 1 [59,61,25] (by decide)
  have XwA:=zp true [13,25,31] [] 0 0 (by decide)
  have XwB:=zb 22 3 (by decide)
  have XwC:=zp true [14,47,61] [] 0 0 (by decide)
  have XwD:=zp true [13,25] [16] 1 0 (by decide)
  have XwE:=zp true [25,31,38] [] 0 0 (by decide)
  have XwF:=zp true [37,38] [32] 0 1 (by decide)
  have XwG:=zp true [35,59,61] [] 0 0 (by decide)
  have XwI:=zp true [13,37,47] [] 0 0 (by decide)
  have XwJ:=zp false [18,23,51] [] 0 0 (by decide)
  have XwL:=zp true [14,19,31] [] 0 0 (by decide)
  have XwM:=zb 42 2 (by decide)
  have XwN:=zp true [19,25,61] [] 0 0 (by decide)
  have XwO:=zp true [14,47] [16] 0 0 (by decide)
  have XwP:=zp true [25,41,61] [] 0 0 (by decide)
  have XwQ:=zl 55 0 [54,53,63,39,23] (by decide)
  have XwR:=zp true [55,61] [32] 0 1 (by decide)
  have XwS:=zp true [47,55,62] [] 0 0 (by decide)
  have XwT:=zp true [14,25,41] [] 0 0 (by decide)
  have XwU:=zp true [19,41,59] [] 0 0 (by decide)
  have XwV:=zp true [25,31] [16] 1 0 (by decide)
  have XwW:=zp true [31,37,47] [] 0 0 (by decide)
  have XwX:=zu 57 0 [59,61,49] (by decide)
  have XwY:=zp false [39,51,63] [] 0 0 (by decide)
  have XwZ:=zb 13 2 (by decide)
  have Xxa:=zp true [14,35,59] [] 0 0 (by decide)
  have Xxb:=zb 61 4 (by decide)
  have Xxc:=zp true [21,31,47] [] 0 0 (by decide)
  have Xxd:=zp true [31,47] [32] 0 1 (by decide)
  have Xxe:=zp true [31,55,59] [] 0 0 (by decide)
  have Xxf:=zu 57 1 [61,49,25] (by decide)
  have Xxg:=zp true [13,25,47] [] 0 0 (by decide)
  have Xxh:=zp false [9,17,24] [] 0 0 (by decide)
  have Xxi:=zb 28 5 (by decide)
  have Xxj:=zp true [14,55,62] [] 0 0 (by decide)
  have Xxk:=zp true [13,37] [32] 0 1 (by decide)
  have Xxl:=zp true [25,31,59] [] 0 0 (by decide)
  have Xxm:=zp true [37,55] [32] 0 1 (by decide)
  have Xxn:=zp true [37,41,62] [] 0 0 (by decide)
  have Xxo:=zs 59 (by decide)
  have Xxp:=zp true [13,41,55] [] 0 0 (by decide)
  have Xxq:=zp false [17,18,51] [] 0 0 (by decide)
  have Xxr:=zp false [20,23,24] [] 0 0 (by decide)
  have Xxs:=zl 61 0 [60,63,57,45,29] (by decide)
  have Xxt:=zp true [14,19,47] [] 0 0 (by decide)
  have Xxu:=zb 44 4 (by decide)
  have Xxv:=zp true [19,31,41] [] 0 0 (by decide)
  have Xxw:=zp true [14,59] [32] 0 1 (by decide)
  have Xxx:=zp true [25,47,61] [] 0 0 (by decide)
  have Xxy:=zu 55 1 [54,51,23] (by decide)
  have Xxz:=zp true [13,14,25] [] 0 0 (by decide)
  have XxA:=zp false [23,51,63] [] 0 0 (by decide)
  have XxB:=zb 0 2 (by decide)
  have XxC:=zp true [14,25,61] [] 0 0 (by decide)
  have XxD:=zb 55 3 (by decide)
  have XxE:=zp true [19,47,59] [] 0 0 (by decide)
  have XxF:=zp true [25,55] [32] 0 1 (by decide)
  have XxG:=zp true [31,37,62] [] 0 0 (by decide)
  have XxH:=zu 57 0 [61,41,25] (by decide)
  have XxI:=zp true [13,19,59] [] 0 0 (by decide)
  have XxJ:=zp false [51,57,63] [] 0 0 (by decide)
  have XxK:=zb 14 0 (by decide)
  have XxL:=zp true [14,38,41] [] 0 0 (by decide)
  have XxM:=zb 62 1 (by decide)
  have XxN:=zp true [21,31,62] [] 0 0 (by decide)
  have XxO:=zp true [31,61] [32] 0 1 (by decide)
  have XxP:=zp true [31,59,62] [] 0 0 (by decide)
  have XxQ:=zl 57 1 [56,59,49,41,25] (by decide)
  have XxR:=zp true [13,31,41] [] 0 0 (by decide)
  have XxS:=zp false [9,20,53] [] 0 0 (by decide)
  have XxT:=zb 31 4 (by decide)
  have XxU:=zp true [19,21,31] [] 0 0 (by decide)
  have XxV:=zp true [13,47] [16] 1 0 (by decide)
  have XxW:=zp true [25,35,59] [] 0 0 (by decide)
  have XxX:=zp true [41,47,55] [] 0 0 (by decide)
  have XxY:=zl 59 1 [58,57,63,51,27] (by decide)
  have XxZ:=zp true [13,47,55] [] 0 0 (by decide)
  have Xya:=zp false [17,23,51] [] 0 0 (by decide)
  have Xyb:=zc 3 (by decide)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (zi 0 0 (by decide))
  have u65 := (zi 0 1 (by decide))
  have u8 := (R u72 (zs 7 (by decide)) 72)
  have u12 := (R u76 (zs 11 (by decide)) 76)
  have u91 := (R u27 (zs 26 (by decide)) 27)
  have u31 := (R u29 (R u27 (R u23 (zu 30 0 [28,26,22] (by decide)) 23) 27) 29)
  have u43 := (zi 42 0 (by decide))
  have u107 := (zi 42 1 (by decide))
  have u45 := (zi 44 0 (by decide))
  have u109 := (zi 44 1 (by decide))
  have u49 := (zi 48 0 (by decide))
  have u113 := (zi 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have Xab:=bk65.1.2.1.2.2.1
  have Xae:=bk65.1.1.1.1.2.2
  have Xaf:=bk65.1.2.1.2.2.2
  have Xag:=bk1.2.2.1.1.2.2
  have Xah:=bk65.1.1.2.2.2.1
  have Xai:=bk65.1.2.1.1.2.1
  have Xaj:=bk65.2.2.1.2.2.2
  have Xal:=bk65.2.1.1.1.2.2
  have Xan:=bk65.1.1.1.1.2.1
  have Xao:=bk65.1.2.1.1.2.2
  have Xar:=bk65.1.1.2.1.2.2
  have Xas:=bk65.1.2.2.1.1
  have Xat:=bk65.2.2.1.1.2.1
  have Xav:=bk65.2.1.2.2.2.2
  have Xaw:=bk1.1.2.2.1.2.1
  have Xaz:=bk65.1.1.1.2.1
  have XaA:=bk65.1.2.1.2.1.1
  have XaC:=bk65.1.1.1.2.2.2
  have XaD:=bk65.1.2.2.1.2.2
  have XaE:=bk65.2.2.1.1.2.2
  have XaF:=bk65.1.1.2.2.1.2
  have XaG:=bk65.2.1.2.1.1
  have XaH:=bk65.2.2.1.1.1
  have XaI:=bk1.1.2.2.1.1
  have XaJ:=bk65.1.1.1.2.2.1
  have XaK:=bk65.1.2.2.1.2.1
  have XaM:=bk65.1.1.2.1.1
  have XaN:=bk65.1.2.2.2.1.1
  have XaO:=bk65.2.2.1.2.1.1
  have XaP:=bk65.1.2.1.1.1
  have XaQ:=bk65.2.1.1.1.2.1
  have XaS:=bk1.1.2.2.2.1.1
  have Xba:=bk113.1.2.1.2.1
  have Xbf:=bk107.2.1.1.2.1.2
  have Xbo:=bk113.2.2.2.1.1
  have Xbs:=bk113.1.1.2.2.1
  have Xbx:=bk1.2.2.2.2.1.2
  have Xby:=bk43.1.2.2.2.1.2
  have XbA:=bk113.2.1.2.2.1
  have XbF:=bk43.2.1.2.2.1.1
  have XbK:=bk1.1.2.2.2.1.2
  have XbR:=bk113.1.2.1.1.2.2
  have XbX:=bk43.1.2.1.2.2.1
  have XbZ:=bk113.2.1.1.2.2.2
  have Xcc:=bk107.2.1.2.1.2.1
  have Xch:=bk65.1.2.2.2.2.1
  have Xcl:=bk1.2.1.2.2.1.1
  have Xcp:=bk49.1.2.2.2.2.2
  have Xcs:=bk43.1.2.1.1.1
  have Xct:=bk109.1.1.2.2.1
  have Xcv:=bk107.2.1.1.1.1
  have XcK:=bk65.2.1.2.2.2.1
  have XcO:=bk113.1.2.2.2.1
  have Xdg:=bk109.1.2.2.2.1
  have Xdh:=bk113.2.2.1.2.2.2
  have Xdl:=bk113.1.1.2.1.2.1
  have Xdp:=bk65.2.2.2.2.2.2
  have Xdq:=bk43.2.1.1.1.1
  have Xds:=bk113.2.1.2.1.2.1
  have Xdw:=bk43.2.1.2.2.2.1
  have XdB:=bk1.1.2.2.2.2.2
  have XdC:=bk109.2.1.2.2.1
  have XdN:=bk45.1.1.2.2.1
  have XdP:=bk43.2.1.1.2.1.2
  have XdR:=bk113.2.1.1.1.2.1
  have XdV:=bk107.2.1.2.2.1.1
  have Xea:=bk65.1.2.2.2.2.2
  have Xee:=bk1.2.1.2.2.2.1
  have Xeh:=bk113.1.2.2.1.2.1
  have Xek:=bk107.1.1.2.1.2.2
  have Xel:=bk109.1.1.2.1.2
  have Xen:=bk107.1.2.2.2.1.1
  have Xev:=bk49.2.2.1.1.1
  have Xez:=bk113.1.1.1.2.2.1
  have XeF:=bk113.1.2.2.1.2.2
  have XeV:=bk109.2.1.1.1.1
  have XeX:=bk113.2.2.1.2.2.1
  have Xfc:=bk113.1.2.1.1.1
  have Xfh:=bk65.2.2.2.2.1.2
  have Xfi:=bk43.1.2.2.2.1.1
  have Xfj:=bk113.2.1.2.1.1
  have Xfm:=bk43.2.1.2.2.2.2
  have Xfr:=bk1.2.1.1.1.1
  have Xfs:=bk109.2.1.2.2.2.1
  have XfH:=bk45.1.1.1.1.1
  have XfN:=bk65.2.1.1.1.1
  have XfR:=bk65.2.1.2.2.1.1
  have XfV:=bk113.1.2.1.2.2.2
  have XfY:=bk109.1.1.2.2.2.2
  have Xga:=bk107.1.2.1.2.2.2
  have Xgg:=bk45.1.2.1.2.2.1
  have Xgi:=bk49.2.1.2.2.2.2
  have Xgm:=bk113.1.1.1.2.2.2
  have Xgs:=bk113.2.1.1.1.1
  have XgA:=bk113.2.1.2.1.2.2
  have XgF:=bk43.2.1.2.1.2.2
  have XgK:=bk109.1.2.1.2.1
  have XgM:=bk113.2.1.2.2.2.1
  have XgR:=bk113.1.1.2.2.2.2
  have XgW:=bk43.1.2.1.2.2.2
  have XgY:=bk113.2.1.1.1.2.2
  have Xhb:=bk43.2.1.1.2.2.2
  have Xhg:=bk65.1.2.2.2.1.2
  have Xhh:=bk109.2.1.2.1.2
  have Xhn:=bk49.1.2.2.2.1
  have Xhq:=bk43.1.1.2.1.2.2
  have Xhr:=bk109.1.1.2.1.1
  have Xht:=bk107.1.2.2.2.1.2
  have Xhz:=bk107.2.1.1.2.2.2
  have XhH:=bk65.2.1.2.2.1.2
  have XhK:=bk113.1.2.1.2.2.1
  have XhN:=bk107.1.1.2.2.1.1
  have XhO:=bk109.1.2.1.1.1
  have XhQ:=bk107.1.2.1.2.2.1
  have XhW:=bk45.2.1.1.2.2.2
  have XhY:=bk113.2.2.1.1.1
  have Xic:=bk113.1.1.1.1.2.2
  have Xii:=bk113.1.2.2.2.2.2
  have Xim:=bk65.1.1.2.2.1.1
  have Xiq:=bk1.1.1.1.1.2.1
  have Xis:=bk65.2.2.1.2.1.2
  have Xiw:=bk109.2.1.2.2.2.2
  have Xix:=bk45.1.2.1.1.2.1
  have Xiz:=bk49.1.1.1.1.2.2
  have XiD:=bk113.1.1.1.1.1
  have XiH:=bk65.2.2.1.2.2.1
  have XiL:=bk1.1.2.1.2.1.1
  have XiO:=bk109.1.1.1.1.2
  have XiX:=bk49.1.2.2.1.1
  have Xjd:=bk1.1.2.1.1.2.1
  have Xji:=bk65.2.1.1.2.2.2
  have Xjo:=bk49.1.2.2.1.2.1
  have Xjp:=bk113.2.2.1.1.2.1
  have Xjr:=bk109.1.2.1.1.2
  have Xjz:=bk65.2.1.1.2.2.1
  have XjH:=bk1.1.2.1.2.1.2
  have XjJ:=bk109.2.2.1.1.2
  have XjQ:=bk65.2.2.2.1.2.1
  have XjT:=bk65.1.1.1.1.1
  have XjV:=bk45.1.2.1.2.1
  have XjX:=bk107.1.1.2.1.1
  have Xkb:=bk1.2.1.2.1.1
  have Xke:=bk49.1.2.1.2.2.1
  have Xkf:=bk49.2.1.2.2.1
  have Xkh:=bk43.2.1.2.1.2.1
  have Xkl:=bk65.1.2.1.2.1.2
  have Xkw:=bk65.1.1.2.2.2.2
  have Xkx:=bk109.2.1.2.1.1
  have Xkz:=bk113.2.1.1.2.1
  have XkH:=bk113.1.1.2.2.2.1
  have XkK:=bk113.2.1.2.2.2.2
  have XkR:=bk1.1.2.1.2.2.1
  have XkU:=bk113.1.1.1.2.1
  have XkZ:=bk65.2.2.2.2.1.1
  have Xla:=bk49.2.2.1.1.2.2
  have Xlc:=bk65.2.2.2.1.1
  have Xle:=bk49.2.1.2.1.1
  have Xlf:=bk107.1.1.1.2.1.2
  have Xlm:=bk109.1.1.2.2.2.1
  have Xlo:=bk1.2.1.1.2.2.1
  have Xlp:=bk113.1.1.1.1.2.1
  have Xlt:=bk113.2.2.1.2.1
  have Xlv:=bk109.1.2.2.1.2
  have XlF:=bk65.2.1.2.1.2.1
  have XlG:=bk113.1.1.2.1.1
  have XlJ:=bk49.1.2.1.1.2.2
  have XlL:=bk107.2.1.2.1.2.2
  have XlW:=bk1.2.2.2.1.1
  have XlZ:=bk107.2.1.2.2.2.1
  have Xmd:=bk1.1.2.1.1.2.2
  have Xmf:=bk109.1.1.1.2.1
  have Xml:=bk49.1.2.1.2.2.2
  have Xmn:=bk43.1.1.2.2.1.2
  have Xmp:=bk65.1.1.2.1.2.1
  have Xmr:=bk49.2.1.1.2.2.2
  have Xmz:=bk65.2.1.2.1.2.2
  have XmA:=bk113.1.1.2.1.2.2
  have XmC:=bk49.1.2.2.1.2.2
  have XmD:=bk107.1.1.2.2.2.1
  have XmE:=bk113.2.2.1.1.2.2
  have XmR:=bk65.2.1.1.2.1.2
  have XmY:=bk113.1.2.2.1.1
  have Xnc:=bk109.2.2.1.1.1
  have Xnm:=bk113.1.2.1.1.2.1
  have Xno:=bk1.2.2.1.1.1
  have Xnp:=bk113.1.2.2.2.2.1
  have Xns:=bk107.2.1.2.2.2.2
  by_cases h80 : (∃ i, (z i).2.val=15 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1)
  · have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
    have u79 := (R u80 (R u76 (R u72 (zu 15 1 [14,11,7] (by decide)) 72) 76) 80)
    have u96 := (R u80 (R u76 (R u72 (zu 15 1 [11,7,31] (by decide)) 72) 76) 80)
    have u112 := (R u80 (R u76 (R u72 (zu 15 1 [11,7,47] (by decide)) 72) 76) 80)
    have u95 := (R (R (R (R (R XaV u79 79) u87 87) u91 91) u93 93) u96 96)
    have u41 := (R (R (R (R (zp false [30,63] [40] 0 0 (by decide)) u31 31) u64 64) u95 95) u128 128)
    have u105 := (R (R (R (R (zp false [30,63] [40] 1 0 (by decide)) u31 31) u64 64) u95 95) u128 128)
    have u47 := (R (R (R (R (zp false [30,63] [46] 0 0 (by decide)) u31 31) u64 64) u95 95) u128 128)
    have u111 := (R (R (R (R (zp false [30,63] [46] 0 1 (by decide)) u31 31) u64 64) u95 95) u128 128)
    have u28 := (R (R (R (R (R (zp false [27,30,63] [] 0 0 (by decide)) u31 31) u64 64) u92 92) u95 95) u128 128)
    have u94 := (R (R (R (R (R (zp false [29,30,63] [] 0 0 (by decide)) u30 30) u31 31) u64 64) u95 95) u128 128)
    have good : Claims4 f s13659 := ⟨⟨⟨⟨⟨⟨(R u1 Xaa 1),(R (R Xnt u64 64) u128 128),(R u1 Xaa 1),(R u1 Xaa 1)⟩,XaW,(R (R Xnu u92 92) u128 128),(R (R Xnv u78 78) u112 112)⟩,⟨(R u72 XaX 72),(R XaY u105 105),Xnw,Xnx⟩,⟨(R u28 XaZ 28),Xba,(R (R Xny u78 78) u112 112),Xnz⟩,⟨(R (R Xbb u91 91) u93 93),Xbc,XnA,(R XnB u112 112)⟩⟩,⟨⟨⟨Xab,(R (R (zp false [20,23,30] [] 0 0 (by decide)) u31 31) u95 95),Xab,Xab⟩,Xbd,(R (R (R XnC u30 30) u46 46) u64 64),(R XnD u79 79)⟩,⟨Xbe,Xbf,XnE,(R (R XnF u96 96) u112 112)⟩,⟨(R u29 (R u23 Xbg 23) 29),Xbh,(R XnG u79 79),(R XnH u112 112)⟩,⟨(R u94 Xbi 94),(R XnI u128 128),(R (R (R XnJ u78 78) u79 79) u96 96),(R (R XnK u64 64) u128 128)⟩⟩,⟨⟨⟨(R u76 (R u72 Xac 72) 76),(R (R XnL u64 64) u128 128),(R u76 (R u72 Xac 72) 76),(R u76 (R u72 Xac 72) 76)⟩,(R Xbj u47 47),Xbk,(R (zp true [14,25,62] [] 0 0 (by decide)) u79 79)⟩,⟨(R (R Xbl u16 16) u47 47),(R (R (R u45 (R Xbm u41 41) 45) u46 46) u47 47),XnM,(R XnN u112 112)⟩,⟨(R Xbn u30 30),Xbo,XnO,(R (R XnP u96 96) u112 112)⟩,⟨(R u94 Xbp 94),XnQ,(R XnR u78 78),XnS⟩⟩,⟨⟨⟨(R u72 Xad 72),(R (R XnT u64 64) u128 128),(R u72 Xad 72),(R u72 Xad 72)⟩,Xbq,XnU,(R (R XnV u79 79) u112 112)⟩,⟨Xbr,Xbs,XnW,XnX⟩,⟨Xbt,Xbu,(R XnY u96 96),(R XnZ u96 96)⟩,⟨Xbv,Xoa,(R (R (R Xob u78 78) u96 96) u112 112),(R (R (zp false [9,20,63] [] 0 0 (by decide)) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨Xae,(R (R (zp false [17,30,53] [] 0 0 (by decide)) u31 31) u95 95),Xae,Xae⟩,Xbw,Xoc,(R Xod u78 78)⟩,⟨Xbx,Xby,Xoe,Xof⟩,⟨(R u28 Xbz 28),XbA,(R Xog u78 78),Xoh⟩,⟨XbB,(R XbC u87 87),Xoi,Xoj⟩⟩,⟨⟨⟨Xaf,(R (R (R (R (zp false [20,30,63] [] 0 0 (by decide)) u31 31) u64 64) u95 95) u128 128),Xaf,Xaf⟩,XbD,(R u94 Xok 94),(R (R Xol u79 79) u96 96)⟩,⟨(R u107 (R u76 XbE 76) 107),XbF,Xom,(zp true [19,37,41] [] 0 0 (by decide))⟩,⟨(R XbG u87 87),XbH,(R Xon u112 112),Xoo⟩,⟨(R XbI u92 92),bk113.2.2.2.1.2.2,(R (R (R Xop u78 78) u79 79) u112 112),(R (R (zp false [3,53,63] [] 0 0 (by decide)) u64 64) u128 128)⟩⟩,⟨⟨⟨Xag,(R (R Xoq u64 64) u128 128),Xag,Xag⟩,(R XbJ u111 111),(zb 5 4 (by decide)),(R (R Xor u79 79) u96 96)⟩,⟨(R u49 XbK 49),(R (R u109 (R XbL u105 105) 109) u111 111),Xos,Xot⟩,⟨(R u94 XbM 94),XbN,(R Xou u96 96),(R Xov u96 96)⟩,⟨(R u94 (R (R XbO u78 78) u93 93) 94),(zu 57 1 [56,61,41] (by decide)),(R Xow u78 78),(R (R Xox u64 64) u128 128)⟩⟩,⟨⟨(R u23 XbP 23),(zu 39 1 [37,35,55] (by decide)),Xoy,(R Xoz u79 79)⟩,⟨XbQ,XbR,(R (R XoA u78 78) u79 79),XoB⟩,⟨(R u23 XbS 23),XbT,XoC,XoD⟩,⟨XbU,(R u43 (R u27 XoE 27) 43),(R (R XoF u78 78) u96 96),(R (R (R (R (zp false [9,30,63] [] 0 0 (by decide)) u31 31) u64 64) u95 95) u128 128)⟩⟩⟩,⟨⟨⟨⟨Xah,(R (R XoG u64 64) u128 128),Xah,Xah⟩,XbV,(R u45 (R u29 XoH 29) 45),(R XoI u78 78)⟩,⟨XbW,XbX,XoJ,(R XoK u96 96)⟩,⟨XbY,XbZ,(R XoL u79 79),(R XoM u112 112)⟩,⟨Xca,XoN,(R XoO u112 112),XoP⟩⟩,⟨⟨⟨Xai,(R (R (zp false [23,24,30] [] 0 0 (by decide)) u31 31) u95 95),Xai,Xai⟩,Xcb,(R (R (R XoQ u31 31) u47 47) u64 64),(R XoR u79 79)⟩,⟨(R u80 (R u76 (zu 11 1 [15,3,43] (by decide)) 76) 80),Xcc,XoS,XoT⟩,⟨Xcd,Xce,XoU,(R XoV u96 96)⟩,⟨(R u28 (R u27 Xcf 27) 28),XoW,(R (R XoX u78 78) u79 79),(R (R XoY u64 64) u128 128)⟩⟩,⟨⟨⟨Xaj,(R (R XoZ u64 64) u128 128),Xaj,Xaj⟩,Xcg,Xpa,(R (R Xpb u79 79) u96 96)⟩,⟨(R u113 Xch 113),(R (R (R Xci u46 46) u47 47) u64 64),Xpc,(R Xpd u96 96)⟩,⟨(R u23 Xcj 23),Xck,(R Xpe u96 96),(R (R Xpf u96 96) u112 112)⟩,⟨(R u49 Xcl 49),Xpg,(R Xph u78 78),(R (R Xpi u64 64) u128 128)⟩⟩,⟨⟨(R u72 Xcm 72),(R Xcn u112 112),Xpj,(R (R Xpk u79 79) u112 112)⟩,⟨(R (R Xco u87 87) u91 91),Xcp,(R (R Xpl u78 78) u96 96),(R Xpm u96 96)⟩,⟨Xcq,Xcr,Xpn,(R Xpo u112 112)⟩,⟨Xcs,bk107.2.2.2.1.1,(R Xpq u78 78),(R (R Xpr u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Xak 65),(R (R Xps u64 64) u128 128),(R u65 Xak 65),(R u65 Xak 65)⟩,Xct,bk109.2.2.2.2.2.2,(R Xpu u79 79)⟩,⟨(R u76 Xcu 76),Xcv,Xpv,Xpw⟩,⟨(R Xcw u92 92),Xcx,(R (R Xpx u79 79) u112 112),Xpy⟩,⟨(R u28 Xcy 28),(R Xpz u64 64),XpA,(R XpB u112 112)⟩⟩,⟨⟨⟨Xal,(R (R (zp false [23,30,57] [] 0 0 (by decide)) u31 31) u95 95),Xal,Xal⟩,Xcz,(R (R (R (zl 62 1 [63,60,54,46,30] (by decide)) u95 95) u111 111) u128 128),(R (R XpC u79 79) u112 112)⟩,⟨(R u45 (R u29 XcA 29) 45),(R u107 (R u76 XcB 76) 107),XpD,XpE⟩,⟨XcC,XcD,(R XpF u96 96),(R XpG u96 96)⟩,⟨(R u28 XcE 28),XpH,(R XpI u78 78),XpJ⟩⟩,⟨⟨⟨Xam,(R (R XpK u64 64) u128 128),Xam,Xam⟩,XcF,XpL,(R XpM u79 79)⟩,⟨XcG,(R u49 XcH 49),XpN,(R XpO u96 96)⟩,⟨(R u23 XcI 23),XcJ,(R XpP u96 96),(R XpQ u96 96)⟩,⟨(R u113 XcK 113),XpR,(R XpS u78 78),XpT⟩⟩,⟨⟨(R u80 (R u72 (zu 7 1 [6,15,39] (by decide)) 72) 80),(R (R XcL u41 41) u46 46),XcM,(R XpU u79 79)⟩,⟨(R u28 XcN 28),XcO,(R XpV u78 78),(R XpW u96 96)⟩,⟨(R u72 XcP 72),XcQ,XpX,XpY⟩,⟨XcR,(R XpZ u64 64),(R Xqa u78 78),(R (R Xqb u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Xan,Xqc,Xan,Xan⟩,XcS,(R Xqd u92 92),(R (R Xqe u78 78) u112 112)⟩,⟨(R u80 (R u72 (zu 7 1 [3,15,23] (by decide)) 72) 80),(R XcT u105 105),Xqf,Xqg⟩,⟨(R u28 XcU 28),XcV,(R Xqh u78 78),Xqi⟩,⟨(R XcW u91 91),XcX,(R Xqj u112 112),(R Xqk u112 112)⟩⟩,⟨⟨⟨Xao,(R (R Xql u64 64) u128 128),Xao,Xao⟩,XcY,(R (R (R Xqm u30 30) u46 46) u64 64),(R Xqn u79 79)⟩,⟨(R u43 (R u27 XcZ 27) 43),(R (R u107 (R Xda u105 105) 107) u111 111),Xil,(R Xqo u96 96)⟩,⟨(R u29 (R u23 Xdb 23) 29),Xdc,(R Xqp u79 79),Xqq⟩,⟨(R u94 Xdd 94),(R Xqr u128 128),(R (R Xqs u78 78) u79 79),(R (R (zp false [3,18,30] [] 0 0 (by decide)) u31 31) u95 95)⟩⟩,⟨⟨⟨(R u76 (R u72 Xap 72) 76),(R (R Xqt u64 64) u128 128),(R u76 (R u72 Xap 72) 76),(R u76 (R u72 Xap 72) 76)⟩,(R Xde u47 47),Xqu,(R (R Xqv u79 79) u96 96)⟩,⟨(R (R (R Xdf u16 16) u31 31) u47 47),Xdg,Xqw,(R Xqx u112 112)⟩,⟨(R u94 (zu 21 1 [20,23,29] (by decide)) 94),Xdh,Xqy,(R Xqz u96 96)⟩,⟨(R (R u94 (R (R Xdi u78 78) u93 93) 94) u96 96),XqA,(R XqB u78 78),(R (R XqC u64 64) u128 128)⟩⟩,⟨⟨⟨(R u72 Xaq 72),(R (R XqD u64 64) u128 128),(R u72 Xaq 72),(R u72 Xaq 72)⟩,(R u72 Xdj 72),XqE,(R XqF u79 79)⟩,⟨Xdk,Xdl,XqG,XqH⟩,⟨(R u23 Xdm 23),Xdn,XqI,XqJ⟩,⟨(zu 33 1 [35,41,49] (by decide)),bk43.2.2.2.2.1.2,(R (R XqL u78 78) u96 96),XqM⟩⟩⟩,⟨⟨⟨⟨Xar,(R (R (R (R (zp false [17,30,63] [] 0 0 (by decide)) u31 31) u64 64) u95 95) u128 128),Xar,Xar⟩,Xdo,bk45.2.2.2.2.1.1,(R XqO u78 78)⟩,⟨Xdp,Xdq,XqP,XqQ⟩,⟨Xdr,Xds,(R (R XqR u79 79) u96 96),XqS⟩,⟨(R u28 Xdt 28),Xdu,XqT,XqU⟩⟩,⟨⟨⟨Xas,(zp false [20,39,51] [] 0 0 (by decide)),Xas,Xas⟩,Xdv,(R XqV u128 128),(R XqW u79 79)⟩,⟨(R u80 (R u76 (zu 11 1 [10,9,15] (by decide)) 76) 80),Xdw,XqX,(R XqY u112 112)⟩,⟨(R Xdx u93 93),Xdy,(R XqZ u112 112),(R Xra u96 96)⟩,⟨(R u28 (R u27 Xdz 27) 28),bk113.2.2.2.1.2.1,(R (R Xrc u78 78) u79 79),Xrd⟩⟩,⟨⟨⟨Xat,(R (R Xre u64 64) u128 128),Xat,Xat⟩,(R XdA u111 111),(zb 5 5 (by decide)),(R (R (R Xrf u79 79) u96 96) u112 112)⟩,⟨(R u49 XdB 49),XdC,Xrg,Xrh⟩,⟨(R u94 XdD 94),XdE,(R Xri u96 96),(R Xrj u96 96)⟩,⟨(R (R u94 (R XdF u78 78) 94) u96 96),Xrk,(R Xrl u78 78),(R (R (zp false [5,57,63] [] 0 0 (by decide)) u64 64) u128 128)⟩⟩,⟨⟨(R u23 XdG 23),(R u72 XdH 72),Xrm,(R (R Xrn u79 79) u112 112)⟩,⟨(R u27 (R u23 XdI 23) 27),(R u113 XdJ 113),(R Xro u78 78),(R Xrp u96 96)⟩,⟨(R u23 XdK 23),XdL,Xrq,(zp true [35,41,61] [] 0 0 (by decide))⟩,⟨XdM,bk107.2.2.2.2.1.1,(R Xrs u78 78),(R (R (zp false [9,33,63] [] 0 0 (by decide)) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨Xim,(R (R Xrt u64 64) u128 128),Xim,Xim⟩,XdN,bk109.2.2.2.1.2.2,(R Xrv u79 79)⟩,⟨XdO,XdP,Xrw,(R Xrx u112 112)⟩,⟨XdQ,XdR,(R (zp true [14,41] [16] 1 0 (by decide)) u79 79),Xry⟩,⟨XdS,Xrz,(R XrA u112 112),(R XrB u112 112)⟩⟩,⟨⟨⟨Xau,XrC,Xau,Xau⟩,XdT,(R (R XrD u31 31) u47 47),(R (R XrE u79 79) u96 96)⟩,⟨(R (R u76 XdU 76) u92 92),XdV,XrF,(R XrG u112 112)⟩,⟨XdW,XdX,(R XrH u112 112),(R XrI u96 96)⟩,⟨(R u28 (R u27 XdY 27) 28),XrJ,(R XrK u78 78),XrL⟩⟩,⟨⟨⟨Xav,(R (R XrM u64 64) u128 128),Xav,Xav⟩,XdZ,XrN,(R (R XrO u79 79) u96 96)⟩,⟨(R u113 Xea 113),(R (R (R Xeb u16 16) u46 46) u47 47),XrP,(R (zp true [21,31,38] [] 0 0 (by decide)) u96 96)⟩,⟨(R u23 Xec 23),Xed,(R XrQ u96 96),(R (R XrR u96 96) u112 112)⟩,⟨(R u49 Xee 49),XrS,(R XrT u78 78),(R (R (zp false [6,24,30] [] 0 0 (by decide)) u31 31) u95 95)⟩⟩,⟨⟨(R u80 (R u72 (zu 7 1 [6,3,15] (by decide)) 72) 80),Xef,XrU,(R XrV u79 79)⟩,⟨(R Xeg u87 87),Xeh,(R (R XrW u78 78) u96 96),(R (R XrX u96 96) u112 112)⟩,⟨Xei,Xej,XrY,XrZ⟩,⟨Xek,bk107.2.2.2.2.2.2,(R Xsb u78 78),Xsc⟩⟩⟩,⟨⟨⟨⟨Xaw,(R (R (R (R (zp false [18,30,63] [] 0 0 (by decide)) u31 31) u64 64) u95 95) u128 128),Xaw,Xaw⟩,Xel,bk109.2.2.2.2.2.1,(R Xse u79 79)⟩,⟨(R u76 Xem 76),Xen,Xsf,(R Xsg u96 96)⟩,⟨(R Xeo u92 92),Xep,(R (R Xsh u79 79) u112 112),(R Xsi u112 112)⟩,⟨(R u94 Xeq 94),(R Xsj u64 64),Xsk,(R Xsl u112 112)⟩⟩,⟨⟨⟨(R u76 Xax 76),(R (R Xsm u64 64) u128 128),(R u76 Xax 76),(R u76 Xax 76)⟩,Xer,(R (R (R (zl 62 1 [63,58,54,46,30] (by decide)) u95 95) u111 111) u128 128),(R Xsn u79 79)⟩,⟨(R (R (R Xes u78 78) u79 79) u93 93),(R u107 (R u76 Xet 76) 107),(zb 53 4 (by decide)),Xso⟩,⟨Xeu,Xev,Xsp,(R Xsq u96 96)⟩,⟨(R (R (R u29 Xew 29) u30 30) u31 31),Xsr,(R (R Xss u78 78) u112 112),(R (R (zp false [5,20,63] [] 0 0 (by decide)) u64 64) u128 128)⟩⟩,⟨⟨⟨(R Xay u8 8),(R (R Xst u64 64) u128 128),(R Xay u8 8),(R Xay u8 8)⟩,Xex,Xsu,(R (R (zp true [14,37,47] [] 0 0 (by decide)) u79 79) u112 112)⟩,⟨Xey,Xez,Xsv,(R Xsw u96 96)⟩,⟨(R u23 XeA 23),(zu 53 1 [52,61,37] (by decide)),(R Xsx u96 96),(R Xsy u96 96)⟩,⟨XeB,Xsz,(R XsA u78 78),(R (R XsB u64 64) u128 128)⟩⟩,⟨⟨(R u72 XeC 72),(R (R XeD u41 41) u46 46),XsC,(R XsD u79 79)⟩,⟨(R u28 XeE 28),XeF,(R XsE u78 78),XsF⟩,⟨XeG,XeH,XsG,XsH⟩,⟨(zu 35 0 [34,33,3] (by decide)),(zu 59 1 [58,57,51] (by decide)),(R XsI u78 78),(R (R (zp false [17,20,30] [] 0 0 (by decide)) u31 31) u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Xaz,(R (R XsJ u64 64) u128 128),Xaz,Xaz⟩,XeI,(R (R XsK u92 92) u128 128),(R (R XsL u78 78) u112 112)⟩,⟨(R u80 (R u72 (zu 7 1 [15,23,39] (by decide)) 72) 80),(R XeJ u105 105),XsM,XsN⟩,⟨(R u28 XeK 28),XeL,(R XsO u78 78),XsP⟩,⟨(R XeM u93 93),(R XeN u87 87),(R XsQ u112 112),(R XsR u112 112)⟩⟩,⟨⟨⟨XaA,XsS,XaA,XaA⟩,XeO,(R u94 XsT 94),(R XsU u79 79)⟩,⟨(R u43 (R u27 XeP 27) 43),XeQ,XsV,(R XsW u96 96)⟩,⟨(R (R XeR u87 87) u93 93),XeS,(R XsX u96 96),XsY⟩,⟨(R u94 XeT 94),(R XsZ u128 128),(R (R Xta u78 78) u79 79),(R (R Xtb u64 64) u128 128)⟩⟩,⟨⟨⟨(R u72 XaB 72),(R (R Xtc u64 64) u128 128),(R u72 XaB 72),(R u72 XaB 72)⟩,(zu 38 1 [36,34,54] (by decide)),XcM,(R (R Xtd u79 79) u96 96)⟩,⟨(R (R (R XeU u16 16) u31 31) u47 47),XeV,(zb 57 2 (by decide)),Xte⟩,⟨(R u94 XeW 94),XeX,Xtf,(R (R Xtg u96 96) u112 112)⟩,⟨(R (R u94 (R (R XeY u78 78) u93 93) 94) u96 96),Xth,(R (R Xti u78 78) u96 96),(R (R Xtj u64 64) u128 128)⟩⟩,⟨⟨XeZ,(R u72 Xfa 72),Xtk,(R Xtl u79 79)⟩,⟨Xfb,Xfc,Xtm,Xtn⟩,⟨(R u23 Xfd 23),Xfe,Xto,(R Xtp u112 112)⟩,⟨Xff,(R u43 (R u27 Xtq 27) 43),(R (R Xtr u78 78) u96 96),(R (R Xts u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨XaC,(R (R Xtt u64 64) u128 128),XaC,XaC⟩,Xfg,bk45.2.2.2.1.2.1,(R Xtv u78 78)⟩,⟨Xfh,Xfi,Xtw,Xtx⟩,⟨(zu 19 1 [18,23,3] (by decide)),Xfj,(R (R Xty u79 79) u96 96),Xtz⟩,⟨(R u28 Xfk 28),XtA,(R XtB u112 112),XtC⟩⟩,⟨⟨⟨XaD,(R (R XtD u64 64) u128 128),XaD,XaD⟩,Xfl,(R (R (R XtE u31 31) u47 47) u64 64),(R XtF u79 79)⟩,⟨(R u80 (R u76 (zu 11 1 [9,15,3] (by decide)) 76) 80),Xfm,XtG,XtH⟩,⟨(R (R Xfn u87 87) u93 93),Xfo,XtI,(R XtJ u96 96)⟩,⟨(R u28 (R u27 Xfp 27) 28),bk113.2.2.2.2.2.2,(R (R XtK u78 78) u79 79),XtL⟩⟩,⟨⟨⟨XaE,(R (R (R (R (zp false [30,39,63] [] 0 0 (by decide)) u31 31) u64 64) u95 95) u128 128),XaE,XaE⟩,Xfq,XtM,(R (R XtN u79 79) u96 96)⟩,⟨(R u49 Xfr 49),Xfs,XtO,(R XtP u96 96)⟩,⟨(R u94 Xft 94),Xfu,(R XtQ u96 96),(R XtR u96 96)⟩,⟨(R (R (R (R Xfv u16 16) u30 30) u31 31) u64 64),XtS,(R XtT u78 78),(R (R (zp false [6,18,63] [] 0 0 (by decide)) u64 64) u128 128)⟩⟩,⟨⟨(R (R Xfw u79 79) u87 87),(R u72 Xfx 72),XtU,(R (R XtV u79 79) u112 112)⟩,⟨(R u23 (zu 18 0 [19,22,50] (by decide)) 23),Xfy,(R XtW u78 78),(R XtX u96 96)⟩,⟨(zu 23 0 [21,19,31] (by decide)),Xfz,XtY,XtZ⟩,⟨XfA,bk107.2.2.2.2.1.2,(R Xub u78 78),(R (R (zp false [9,51,63] [] 0 0 (by decide)) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨XaF,(R (R (zp false [18,23,30] [] 0 0 (by decide)) u31 31) u95 95),XaF,XaF⟩,XfB,bk109.2.2.2.1.2.1,(R Xud u79 79)⟩,⟨XfC,(R (R u43 (R XfD u41 41) 43) u47 47),Xue,Xuf⟩,⟨(R XfE u92 92),(zl 50 1 [51,54,58,34,18] (by decide)),(R Xug u79 79),Xuh⟩,⟨(R u28 XfF 28),(R Xui u64 64),Xuj,(R Xuk u112 112)⟩⟩,⟨⟨⟨XaG,(R (R Xul u64 64) u128 128),XaG,XaG⟩,XfG,(R (R Xum u111 111) u128 128),(R Xun u79 79)⟩,⟨XfH,(R u107 (R u76 XfI 76) 107),Xuo,Xup⟩,⟨XfJ,XfK,Xuq,(R Xur u96 96)⟩,⟨(R u28 (R u27 XfL 27) 28),Xus,(R Xut u78 78),(R (R Xuu u64 64) u128 128)⟩⟩,⟨⟨⟨XaH,(R (R (zp false [33,57,63] [] 0 0 (by decide)) u64 64) u128 128),XaH,XaH⟩,XfM,Xuv,(R Xuw u79 79)⟩,⟨(R u113 XfN 113),(R (R (R (R XfO u16 16) u46 46) u47 47) u64 64),Xux,(R Xuy u96 96)⟩,⟨(R u23 XfP 23),XfQ,(R (R Xuz u96 96) u112 112),(R (R XuA u96 96) u112 112)⟩,⟨(R u113 XfR 113),XuB,(R XuC u78 78),(R (R (zp false [6,53,63] [] 0 0 (by decide)) u64 64) u128 128)⟩⟩,⟨⟨(R u72 XfS 72),XfT,XuD,(R XuE u79 79)⟩,⟨(R (R XfU u87 87) u91 91),XfV,(R XuF u78 78),(R XuG u96 96)⟩,⟨(R u72 XfW 72),(R u23 XfX 23),(R XuH u112 112),XuI⟩,⟨bk107.1.1.2.2.1.2,(R XuJ u91 91),(R (R XuK u78 78) u112 112),(R (R (zp false [17,18,30] [] 0 0 (by decide)) u31 31) u95 95)⟩⟩⟩,⟨⟨⟨⟨XaI,(R (R (zp false [18,53,63] [] 0 0 (by decide)) u64 64) u128 128),XaI,XaI⟩,XfY,XuL,(R XuM u79 79)⟩,⟨(R u76 XfZ 76),Xga,XuN,(R XuO u96 96)⟩,⟨Xgb,Xgc,(R XuP u79 79),(R XuQ u112 112)⟩,⟨(R u94 Xgd 94),XuR,(R (R XuS u78 78) u79 79),(R XuT u112 112)⟩⟩,⟨⟨⟨(R u76 Xin 76),(R (R XuU u64 64) u128 128),(R u76 Xin 76),(R u76 Xin 76)⟩,(R Xge u47 47),(R (R (zl 62 1 [60,58,54,46,30] (by decide)) u95 95) u111 111),(R XuV u79 79)⟩,⟨(R (R (R Xgf u16 16) u30 30) u46 46),Xgg,XuW,(R XuX u112 112)⟩,⟨Xgh,Xgi,(R XuY u112 112),(R XuZ u96 96)⟩,⟨(R (R (R u29 Xgj 29) u30 30) u31 31),Xva,(R Xvb u78 78),Xvc⟩⟩,⟨⟨⟨Xio,(R (R Xvd u64 64) u128 128),Xio,Xio⟩,Xgk,Xve,(R Xvf u79 79)⟩,⟨Xgl,Xgm,Xvg,(R Xvh u96 96)⟩,⟨(R u23 Xgn 23),Xgo,(R Xvi u96 96),(R Xvj u96 96)⟩,⟨Xgp,Xvk,(R Xvl u78 78),Xvm⟩⟩,⟨⟨(R u80 (R u72 (zu 7 1 [5,3,15] (by decide)) 72) 80),Xgq,Xvn,(R Xvo u79 79)⟩,⟨(R u28 Xgr 28),Xgs,(R Xvp u78 78),Xvq⟩,⟨(R u29 (R u27 Xgt 27) 29),Xgu,(R Xvr u112 112),Xvs⟩,⟨Xgv,(R Xvt u128 128),(R Xvu u78 78),(R (R (zp false [17,23,30] [] 0 0 (by decide)) u31 31) u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨⟨XaJ,(R (R (zp false [17,30,51] [] 0 0 (by decide)) u31 31) u95 95),XaJ,XaJ⟩,Xgw,(R (R Xvv u92 92) u128 128),(R Xvw u78 78)⟩,⟨(R u72 Xgx 72),(R Xgy u105 105),Xvx,(R Xvy u112 112)⟩,⟨(R u28 Xgz 28),XgA,(R Xvz u78 78),XvA⟩,⟨(R (R XgB u91 91) u93 93),(R XgC u87 87),XvB,XvC⟩⟩,⟨⟨⟨XaK,(R (R (zp false [20,30,53] [] 0 0 (by decide)) u31 31) u95 95),XaK,XaK⟩,XgD,(R u94 XvD 94),(R XvE u79 79)⟩,⟨(R u107 (R u76 XgE 76) 107),XgF,XvF,(R XvG u96 96)⟩,⟨(R (R XgG u87 87) u93 93),XgH,(R XvH u96 96),XvI⟩,⟨XgI,bk49.2.2.2.1.1,(R (R XvK u78 78) u79 79),(R (R (zp false [3,30,51] [] 0 0 (by decide)) u31 31) u95 95)⟩⟩,⟨⟨⟨(R u76 XaL 76),(R (R (R (R (zp false [24,30,63] [] 0 0 (by decide)) u31 31) u64 64) u95 95) u128 128),(R u76 XaL 76),(R u76 XaL 76)⟩,(R XgJ u111 111),XvL,(R (R (zp true [14,31,38] [] 0 0 (by decide)) u79 79) u96 96)⟩,⟨(R (R (R (zl 14 0 [15,10,6,30,46] (by decide)) u16 16) u31 31) u47 47),XgK,Xbk,XvM⟩,⟨(R u94 XgL 94),XgM,XvN,(R XvO u96 96)⟩,⟨(R (R u94 (R (R XgN u78 78) u93 93) 94) u96 96),XvP,(R (R XvQ u78 78) u112 112),(R (R XvR u64 64) u128 128)⟩⟩,⟨⟨(R u23 XgO 23),(R u72 XgP 72),XvS,(R XvT u79 79)⟩,⟨XgQ,XgR,XvU,(R XvV u112 112)⟩,⟨(R u23 XgS 23),(zu 53 1 [49,61,37] (by decide)),(R XvW u112 112),XvX⟩,⟨XgT,(R u43 (R u27 XvY 27) 43),(R (R XvZ u78 78) u96 96),Xwa⟩⟩⟩,⟨⟨⟨⟨XaM,(R (R Xwb u64 64) u128 128),XaM,XaM⟩,XgU,(R u45 (R u29 Xwc 29) 45),(R Xwd u78 78)⟩,⟨XgV,XgW,Xwe,Xwf⟩,⟨XgX,XgY,(R Xwg u79 79),Xwh⟩,⟨(R u28 XgZ 28),(zu 55 0 [54,51,23] (by decide)),(R Xwi u112 112),Xwj⟩⟩,⟨⟨⟨XaN,(R (R (zp false [20,57,63] [] 0 0 (by decide)) u64 64) u128 128),XaN,XaN⟩,(R Xha u46 46),(R (R (R Xwk u31 31) u47 47) u64 64),(R Xwl u79 79)⟩,⟨(R u80 (R u76 (zu 11 1 [9,15,43] (by decide)) 76) 80),Xhb,Xip,Xwm⟩,⟨Xhc,Xhd,Xwn,(R (R Xwo u96 96) u112 112)⟩,⟨(R u28 (R u27 Xhe 27) 28),(R Xwp u105 105),(R (R Xwq u78 78) u79 79),Xwr⟩⟩,⟨⟨⟨XaO,(R (R Xws u64 64) u128 128),XaO,XaO⟩,Xhf,Xwt,(R (R Xwu u79 79) u96 96)⟩,⟨(R u113 Xhg 113),Xhh,Xwv,(R Xww u96 96)⟩,⟨Xhi,Xhj,(R Xwx u96 96),(R (R Xwy u96 96) u112 112)⟩,⟨Xhk,Xwz,(R (R XwA u78 78) u96 96),(R (R (zp false [6,20,63] [] 0 0 (by decide)) u64 64) u128 128)⟩⟩,⟨⟨(R u80 (R u72 (zu 7 1 [6,5,15] (by decide)) 72) 80),(R u72 Xhl 72),XwB,(R (R XwC u79 79) u112 112)⟩,⟨(R (R Xhm u87 87) u91 91),Xhn,(R XwD u78 78),(R XwE u96 96)⟩,⟨Xho,Xhp,XwF,XwG⟩,⟨Xhq,bk107.2.2.2.1.2.2,(R (R XwI u78 78) u112 112),(R (R (zp false [9,53,63] [] 0 0 (by decide)) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨XaP,XwJ,XaP,XaP⟩,Xhr,bk109.2.2.2.1.1,(R (R XwL u79 79) u96 96)⟩,⟨(R Xhs u12 12),Xht,XwM,XwN⟩,⟨(R Xhu u92 92),Xhv,(R (R XwO u79 79) u112 112),XwP⟩,⟨(R u28 Xhw 28),(R XwQ u64 64),XwR,(R XwS u112 112)⟩⟩,⟨⟨⟨XaQ,(R (R (zp false [23,30,53] [] 0 0 (by decide)) u31 31) u95 95),XaQ,XaQ⟩,Xhx,(R (R (R (zl 62 1 [63,60,58,46,30] (by decide)) u95 95) u111 111) u128 128),(R XwT u79 79)⟩,⟨(R u45 (R u29 Xhy 29) 45),Xhz,(zb 50 5 (by decide)),XwU⟩,⟨XhA,XhB,(R XwV u96 96),(R (R XwW u96 96) u112 112)⟩,⟨(R u28 XhC 28),XwX,(R (R (zp true [13,19,31] [] 0 0 (by decide)) u78 78) u96 96),(R (R (zp false [5,18,63] [] 0 0 (by decide)) u64 64) u128 128)⟩⟩,⟨⟨⟨XaR,(R (R XwY u64 64) u128 128),XaR,XaR⟩,XhD,XwZ,(R Xxa u79 79)⟩,⟨XhE,(R (R (R (R XhF u16 16) u46 46) u47 47) u64 64),Xxb,(R (R Xxc u96 96) u112 112)⟩,⟨(R u23 XhG 23),(zl 53 0 [52,55,49,37,21] (by decide)),(R (R Xxd u96 96) u112 112),(R Xxe u96 96)⟩,⟨(R u113 XhH 113),Xxf,(R (R Xxg u78 78) u112 112),Xxh⟩⟩,⟨⟨(R u80 (R u72 (zu 7 1 [6,15,23] (by decide)) 72) 80),XhI,Xxi,(R Xxj u79 79)⟩,⟨XhJ,XhK,(R Xxk u78 78),(R Xxl u96 96)⟩,⟨(R u72 XhL 72),(R u23 XhM 23),Xxm,Xxn⟩,⟨XhN,Xxo,(R Xxp u78 78),Xxq⟩⟩⟩,⟨⟨⟨⟨XaS,Xxr,XaS,XaS⟩,XhO,(R (R (R Xxs u30 30) u46 46) u64 64),(R (R Xxt u79 79) u112 112)⟩,⟨(R XhP u78 78),XhQ,Xxu,(R Xxv u96 96)⟩,⟨(R u29 (R u23 XhR 23) 29),XhS,(R Xxw u79 79),(R Xxx u112 112)⟩,⟨XhT,Xxy,(R (R Xxz u78 78) u79 79),(R (R (zp false [3,17,30] [] 0 0 (by decide)) u31 31) u95 95)⟩⟩,⟨⟨⟨(R u72 XaT 72),(R (R XxA u64 64) u128 128),(R u72 XaT 72),(R u72 XaT 72)⟩,(R XhU u47 47),XxB,(R XxC u79 79)⟩,⟨(R (R (R XhV u16 16) u30 30) u46 46),XhW,XxD,(R XxE u112 112)⟩,⟨XhX,XhY,XxF,(R XxG u96 96)⟩,⟨(R (R u29 XhZ 29) u31 31),XxH,(R XxI u78 78),(R (R (zp false [5,23,63] [] 0 0 (by decide)) u64 64) u128 128)⟩⟩,⟨⟨⟨(R u72 XaU 72),(R (R XxJ u64 64) u128 128),(R u72 XaU 72),(R u72 XaU 72)⟩,Xia,XxK,(R XxL u79 79)⟩,⟨Xib,Xic,XxM,(R XxN u96 96)⟩,⟨(R (R u23 Xid 23) u31 31),Xie,(R XxO u96 96),(R XxP u96 96)⟩,⟨Xif,XxQ,(R (R XxR u78 78) u96 96),XxS⟩⟩,⟨⟨(R u80 (R u72 (zu 7 1 [5,15,39] (by decide)) 72) 80),Xig,XxT,(R XxU u96 96)⟩,⟨(R u28 Xih 28),Xii,(R (R XxV u78 78) u112 112),XxW⟩,⟨(R (R Xij u91 91) u93 93),Xik,(zp true [38,59] [16] 1 0 (by decide)),(R XxX u112 112)⟩,⟨(zu 35 1 [34,33,39] (by decide)),(R (R XxY u92 92) u128 128),(R (R XxZ u78 78) u112 112),Xya⟩⟩⟩⟩⟩
    exact refute (finish_target 6 217 (init4 good) p13659 ok13659)
  · have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
    have u41 := (R (R (R (R (zp false [15,63] [40] 0 0 (by decide)) u16 16) u64 64) u80 80) u128 128)
    have u105 := (R (R (R (R (zp false [15,63] [40] 1 0 (by decide)) u16 16) u64 64) u80 80) u128 128)
    have u47 := (R (R (R (R (zp false [15,63] [46] 0 0 (by decide)) u16 16) u64 64) u80 80) u128 128)
    have u111 := (R (R (R (R (zp false [15,63] [46] 0 1 (by decide)) u16 16) u64 64) u80 80) u128 128)
    have u28 := (R (R (R (R (R (zp false [15,27,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80) u92 92) u128 128)
    have u94 := (R (R (R (R (R (zp false [15,29,63] [] 0 0 (by decide)) u16 16) u30 30) u64 64) u80 80) u128 128)
    have u95 := (R (R (R (R (R (zp false [15,30,63] [] 0 0 (by decide)) u16 16) u31 31) u64 64) u80 80) u128 128)
    have good : Claims4 f s25245 := ⟨⟨⟨⟨⟨⟨Xiq,(zp true [25,35] [32] 0 1 (by decide)),Xiq,Xiq⟩,⟨(R u23 XcI 23),XsN,(R u23 XcI 23),(R u23 XcI 23)⟩,⟨(R u107 (R u76 Xir 76) 107),(R (R (R (R (zp false [3,15,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80) u128 128),(R u107 (R u76 Xir 76) 107),(R u107 (R u76 Xir 76) 107)⟩,bk109.2.2.2.1.2.1⟩,⟨⟨Xis,(zp true [38,62] [32] 0 1 (by decide)),Xis,Xis⟩,⟨(R u28 (R u27 XfL 27) 28),Xxc,(R u28 (R u27 XfL 27) 28),(R u28 (R u27 XfL 27) 28)⟩,⟨XcO,(R (R (zp false [15,17,18] [] 0 0 (by decide)) u16 16) u80 80),XcO,XcO⟩,XwB⟩,⟨⟨(R u43 (R u27 XcZ 27) 43),(R XtT u78 78),(R u43 (R u27 XcZ 27) 43),(R u43 (R u27 XcZ 27) 43)⟩,⟨Xit,XwP,Xit,Xit⟩,⟨XdE,(zp false [18,33,39] [] 0 0 (by decide)),XdE,XdE⟩,(zb 51 4 (by decide))⟩,⟨⟨Xiu,XnD,Xiu,Xiu⟩,⟨XcF,(zp true [35,47,59] [] 0 0 (by decide)),XcF,XcF⟩,(R (zl 55 1 [54,51,63,39,23] (by decide)) u128 128),(zp true [14,19] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Xiv,Xou,Xiv,Xiv⟩,⟨Xei,Xsg,Xei,Xei⟩,⟨Xiw,(R (R (zp false [5,15,17] [] 0 0 (by decide)) u16 16) u80 80),Xiw,Xiw⟩,(R XqV u128 128)⟩,⟨⟨(R u72 XaU 72),(zp true [47,59] [32] 0 0 (by decide)),(R u72 XaU 72),(R u72 XaU 72)⟩,⟨(R u94 Xbp 94),(zp true [21,37,62] [] 0 0 (by decide)),(R u94 Xbp 94),(R u94 Xbp 94)⟩,⟨XdR,(R (R (zp false [15,20,39] [] 0 0 (by decide)) u16 16) u80 80),XdR,XdR⟩,(zb 33 4 (by decide))⟩,⟨⟨XfH,(R XqL u78 78),XfH,XfH⟩,⟨Xix,(zp true [31,35,55] [] 0 0 (by decide)),Xix,Xix⟩,⟨Xbu,(zp false [20,53,57] [] 0 0 (by decide)),Xbu,Xbu⟩,(zb 59 1 (by decide))⟩,⟨⟨Xdr,(zp true [14,25,37] [] 0 0 (by decide)),Xdr,Xdr⟩,⟨(R u72 Xiy 72),(zp true [37,41,61] [] 0 0 (by decide)),(R u72 Xiy 72),(R u72 Xiy 72)⟩,(zl 57 0 [56,61,49,41,25] (by decide)),Xsh⟩⟩,⟨⟨⟨XaD,Xsx,XaD,XaD⟩,⟨(R (R Xij u91 91) u93 93),(zp true [19,37,61] [] 0 0 (by decide)),(R (R Xij u91 91) u93 93),(R (R Xij u91 91) u93 93)⟩,⟨Xiz,(zp false [5,20,57] [] 0 0 (by decide)),Xiz,Xiz⟩,Xqu⟩,⟨⟨(R u72 Xcm 72),(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),(R u72 Xcm 72),(R u72 Xcm 72)⟩,⟨(R u113 XfR 113),(zp true [21,59,61] [] 0 0 (by decide)),(R u113 XfR 113),(R u113 XfR 113)⟩,⟨XiA,(R (R (R (R (zp false [15,51,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80) u128 128),XiA,XiA⟩,(zb 38 2 (by decide))⟩,⟨⟨(R u49 XbK 49),(R (zp true [13,37,59] [] 0 0 (by decide)) u78 78),(R u49 XbK 49),(R u49 XbK 49)⟩,⟨(R Xha u46 46),Xtg,(R Xha u46 46),(R Xha u46 46)⟩,⟨(R u23 XiB 23),(zp false [33,39,51] [] 0 0 (by decide)),(R u23 XiB 23),(R u23 XiB 23)⟩,(zb 62 2 (by decide))⟩,⟨⟨(R u29 (R u23 Xdb 23) 29),Xuw,(R u29 (R u23 Xdb 23) 29),(R u29 (R u23 Xdb 23) 29)⟩,⟨(R XaY u105 105),(zp true [38,47,55] [] 0 0 (by decide)),(R XaY u105 105),(R XaY u105 105)⟩,(zl 57 1 [56,59,61,41,25] (by decide)),XqZ⟩⟩,⟨⟨⟨(R XiC u8 8),XwF,(R XiC u8 8),(R XiC u8 8)⟩,⟨(R u94 Xgd 94),Xot,(R u94 Xgd 94),(R u94 Xgd 94)⟩,⟨XiD,(R (R (zp false [6,51,63] [] 0 0 (by decide)) u64 64) u128 128),XiD,XiD⟩,XpL⟩,⟨⟨Xfh,(R XpI u78 78),Xfh,Xfh⟩,⟨XdM,Xnz,XdM,XdM⟩,⟨XiE,(R (R Xnt u64 64) u128 128),XiE,XiE⟩,XuN⟩,⟨⟨XiF,(R Xqe u78 78),XiF,XiF⟩,⟨(R Xde u47 47),(zp true [35,37,41] [] 0 0 (by decide)),(R Xde u47 47),(R Xde u47 47)⟩,XtA,(R (zp true [13,37] [16] 1 0 (by decide)) u78 78)⟩,⟨⟨XhX,XvT,XhX,XhX⟩,⟨XhQ,XoP,XhQ,XhQ⟩,(R u28 (zu 59 0 [57,51,27] (by decide)) 28),(zp true [21,38] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨XaJ,(zp true [25,41] [16] 1 0 (by decide)),XaJ,XaJ⟩,⟨(R u23 XiG 23),Xtx,(R u23 XiG 23),(R u23 XiG 23)⟩,⟨Xgg,(R (R XnK u64 64) u128 128),Xgg,Xgg⟩,(R (zl 60 1 [61,62,56,52,28] (by decide)) u93 93)⟩,⟨⟨XiH,XvB,XiH,XiH⟩,⟨(R u28 XiI 28),XxN,(R u28 XiI 28),(R u28 XiI 28)⟩,⟨Xba,(R (R (zp false [15,17,51] [] 0 0 (by decide)) u16 16) u80 80),Xba,Xba⟩,Xpj⟩,⟨⟨(R u107 (R u76 XbE 76) 107),(R XrT u78 78),(R u107 (R u76 XbE 76) 107),(R u107 (R u76 XbE 76) 107)⟩,⟨XiJ,Xxx,XiJ,XiJ⟩,⟨Xhj,(R (R (zp false [18,54,63] [] 0 0 (by decide)) u64 64) u128 128),Xhj,Xhj⟩,XuW⟩,⟨⟨XiK,(zp true [14,21,25] [] 0 0 (by decide)),XiK,XiK⟩,⟨Xia,XwG,Xia,Xia⟩,bk113.2.2.2.2.1.2,XqR⟩⟩,⟨⟨⟨XiL,(zp true [31,38] [16] 1 0 (by decide)),XiL,XiL⟩,⟨(R u72 XiM 72),Xqo,(R u72 XiM 72),(R u72 XiM 72)⟩,⟨Xhh,(R (R (zp false [5,15,33] [] 0 0 (by decide)) u16 16) u80 80),Xhh,Xhh⟩,(R (R (R Xwk u31 31) u47 47) u64 64)⟩,⟨⟨(R XiN u78 78),(zp true [47,62] [16] 1 0 (by decide)),(R XiN u78 78),(R XiN u78 78)⟩,⟨(R u94 (R (R XbO u78 78) u93 93) 94),(zp true [21,41,47] [] 0 0 (by decide)),(R u94 (R (R XbO u78 78) u93 93) 94),(R u94 (R (R XbO u78 78) u93 93) 94)⟩,⟨Xep,(R (R (R (R (zp false [15,20,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80) u128 128),Xep,Xep⟩,Xvx⟩,⟨⟨XiO,(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),XiO,XiO⟩,⟨Xel,XrI,Xel,Xel⟩,⟨XbT,(R (R Xsm u64 64) u128 128),XbT,XbT⟩,XtO⟩,⟨⟨XiP,Xsn,XiP,XiP⟩,⟨(R u72 Xhl 72),(zp true [37,47,61] [] 0 0 (by decide)),(R u72 Xhl 72),(R u72 Xhl 72)⟩,(zu 57 1 [56,61,25] (by decide)),Xxw⟩⟩,⟨⟨⟨XiQ,XnY,XiQ,XiQ⟩,⟨(R (R XgB u91 91) u93 93),XrG,(R (R XgB u91 91) u93 93),(R (R XgB u91 91) u93 93)⟩,⟨Xgm,(R (R XqC u64 64) u128 128),Xgm,Xgm⟩,(zb 3 1 (by decide))⟩,⟨⟨(R u72 XiR 72),(R Xta u78 78),(R u72 XiR 72),(R u72 XiR 72)⟩,⟨Xgp,XtX,Xgp,Xgp⟩,⟨XiS,(R (R (R (R (zp false [15,57,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80) u128 128),XiS,XiS⟩,(zb 41 0 (by decide))⟩,⟨⟨(R u113 Xch 113),(R XuK u78 78),(R u113 Xch 113),(R u113 Xch 113)⟩,⟨XiT,XtR,XiT,XiT⟩,⟨XiU,(R (R XoZ u64 64) u128 128),XiU,XiU⟩,XvU⟩,⟨⟨(R XbG u87 87),(zp true [14,35,62] [] 0 0 (by decide)),(R XbG u87 87),(R XbG u87 87)⟩,⟨(R XiV u105 105),(zp true [38,55,61] [] 0 0 (by decide)),(R XiV u105 105),(R XiV u105 105)⟩,Xoa,XtI⟩⟩,⟨⟨⟨(R u76 (R u72 XiW 72) 76),Xxm,(R u76 (R u72 XiW 72) 76),(R u76 (R u72 XiW 72) 76)⟩,⟨(R u94 Xdd 94),(zp true [21,25,35] [] 0 0 (by decide)),(R u94 Xdd 94),(R u94 Xdd 94)⟩,⟨XiX,(R (R (R (R (zp false [9,15,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80) u128 128),XiX,XiX⟩,XnU⟩,⟨⟨XgV,(R XnR u78 78),XgV,XgV⟩,⟨Xcs,XvA,Xcs,Xcs⟩,⟨Xgi,(zp false [17,39,53] [] 0 0 (by decide)),Xgi,Xgi⟩,XsV⟩,⟨⟨(R u27 (R u23 XdI 23) 27),(R XqO u78 78),(R u27 (R u23 XdI 23) 27),(R u27 (R u23 XdI 23) 27)⟩,⟨XiY,(zp true [35,37,61] [] 0 0 (by decide)),XiY,XiY⟩,(R Xui u64 64),(R Xvp u78 78)⟩,⟨⟨(R u94 XgL 94),XwC,(R u94 XgL 94),(R u94 XgL 94)⟩,⟨XgF,XpB,XgF,XgF⟩,(R (R Xnu u92 92) u128 128),XrH⟩⟩⟩,⟨⟨⟨⟨Xar,(zp true [25,55] [16] 1 0 (by decide)),Xar,Xar⟩,⟨(R u23 XiZ 23),(zp true [19,25,37] [] 0 0 (by decide)),(R u23 XiZ 23),(R u23 XiZ 23)⟩,⟨Xdg,(zp false [3,23,51] [] 0 0 (by decide)),Xdg,Xdg⟩,(R (R (R XnC u30 30) u46 46) u64 64)⟩,⟨⟨XaH,(zp true [41,61] [32] 0 1 (by decide)),XaH,XaH⟩,⟨(R (R (R u29 Xja 29) u30 30) u31 31),(zp true [21,35,55] [] 0 0 (by decide)),(R (R (R u29 Xja 29) u30 30) u31 31),(R (R (R u29 Xja 29) u30 30) u31 31)⟩,⟨XeL,(R (R (zp false [15,18,23] [] 0 0 (by decide)) u16 16) u80 80),XeL,XeL⟩,XcM⟩,⟨⟨(R u76 Xjb 76),(R XsA u78 78),(R u76 Xjb 76),(R u76 Xjb 76)⟩,⟨XeI,(zp true [25,55,62] [] 0 0 (by decide)),XeI,XeI⟩,⟨Xjc,(zp false [20,23,57] [] 0 0 (by decide)),Xjc,Xjc⟩,XnM⟩,⟨⟨(R u28 XaZ 28),XqW,(R u28 XaZ 28),(R u28 XaZ 28)⟩,⟨(R u72 Xdj 72),(zp true [37,38,47] [] 0 0 (by decide)),(R u72 Xdj 72),(R u72 Xdj 72)⟩,Xus,(zp true [14,37] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨Xjd,(zp true [31,41] [32] 0 0 (by decide)),Xjd,Xjd⟩,⟨Xje,(zp true [19,35,37] [] 0 0 (by decide)),Xje,Xje⟩,⟨(R (R (R Xeb u16 16) u46 46) u47 47),(zp false [5,17,23] [] 0 0 (by decide)),(R (R (R Xeb u16 16) u46 46) u47 47),(R (R (R Xeb u16 16) u46 46) u47 47)⟩,(R u95 (zu 62 1 [60,54,30] (by decide)) 95)⟩,⟨⟨(R u23 XdG 23),XwR,(R u23 XdG 23),(R u23 XdG 23)⟩,⟨(R u95 (R (R (R Xjf u87 87) u91 91) u93 93) 95),Xtn,(R u95 (R (R (R Xjf u87 87) u91 91) u93 93) 95),(R u95 (R (R (R Xjf u87 87) u91 91) u93 93) 95)⟩,⟨Xjg,(R (R (zp false [15,24,57] [] 0 0 (by decide)) u16 16) u80 80),Xjg,Xjg⟩,XqP⟩,⟨⟨(R (R (R XhV u16 16) u30 30) u46 46),(R (zp true [13,35,55] [] 0 0 (by decide)) u78 78),(R (R (R XhV u16 16) u30 30) u46 46),(R (R (R XhV u16 16) u30 30) u46 46)⟩,⟨Xbd,Xsq,Xbd,Xbd⟩,⟨Xfz,(R (R XxA u64 64) u128 128),Xfz,Xfz⟩,XrP⟩,⟨⟨(R Xjh u92 92),Xtd,(R Xjh u92 92),(R Xjh u92 92)⟩,⟨XfT,(zp true [37,59,61] [] 0 0 (by decide)),XfT,XfT⟩,(zu 57 1 [59,49,41] (by decide)),XsX⟩⟩,⟨⟨⟨Xji,XvW,Xji,Xji⟩,⟨(R u28 XgZ 28),Xso,(R u28 XgZ 28),(R u28 XgZ 28)⟩,⟨Xbs,(zp false [5,51,53] [] 0 0 (by decide)),Xbs,Xbs⟩,XtM⟩,⟨⟨(R (R u72 Xjj 72) u80 80),(R Xrc u78 78),(R (R u72 Xjj 72) u80 80),(R (R u72 Xjj 72) u80 80)⟩,⟨Xbv,XuG,Xbv,Xbv⟩,⟨Xdy,(R (R Xqb u64 64) u128 128),Xdy,Xdy⟩,(zb 41 4 (by decide))⟩,⟨⟨Xjk,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Xjk,Xjk⟩,⟨Xhx,XuA,Xhx,Xhx⟩,⟨Xjl,(R (R XwY u64 64) u128 128),Xjl,Xjl⟩,(R XtW u78 78)⟩,⟨⟨Xcd,(zp true [14,37,61] [] 0 0 (by decide)),Xcd,Xcd⟩,⟨XgW,XnB,XgW,XgW⟩,(R u43 (R u27 XoE 27) 43),(zp true [19,62] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u76 Xjm 76),(zp true [37,61] [32] 0 1 (by decide)),(R u76 Xjm 76),(R u76 Xjm 76)⟩,⟨(R u28 (R u27 Xjn 27) 28),(zp true [21,25,47] [] 0 0 (by decide)),(R u28 (R u27 Xjn 27) 28),(R u28 (R u27 Xjn 27) 28)⟩,⟨Xjo,(R (R (zp false [9,18,63] [] 0 0 (by decide)) u64 64) u128 128),Xjo,Xjo⟩,Xoy⟩,⟨⟨(R Xhs u12 12),(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),(R Xhs u12 12),(R Xhs u12 12)⟩,⟨XcR,(zp true [25,38,47] [] 0 0 (by decide)),XcR,XcR⟩,⟨Xjp,(R (R Xwb u64 64) u128 128),Xjp,Xjp⟩,XtG⟩,⟨⟨(R Xeg u87 87),Xrv,(R Xeg u87 87),(R Xeg u87 87)⟩,⟨(R Xjq u111 111),(zp true [35,38,55] [] 0 0 (by decide)),(R Xjq u111 111),(R Xjq u111 111)⟩,XuR,(R Xqh u78 78)⟩,⟨⟨(R u94 Xft 94),Xxj,(R u94 Xft 94),(R u94 Xft 94)⟩,⟨Xfm,(zp true [55,59,62] [] 0 0 (by decide)),Xfm,Xfm⟩,Xoc,Xuq⟩⟩⟩,⟨⟨⟨⟨XaF,(zp true [25,61] [16] 1 0 (by decide)),XaF,XaF⟩,⟨(R u23 XbS 23),Xuf,(R u23 XbS 23),(R u23 XbS 23)⟩,⟨Xjr,Xrd,Xjr,Xjr⟩,(R u94 (zu 61 1 [60,53,29] (by decide)) 94)⟩,⟨⟨Xjs,(zp true [47,55] [16] 1 0 (by decide)),Xjs,Xjs⟩,⟨(R (R u29 XhZ 29) u31 31),(zp true [21,37,38] [] 0 0 (by decide)),(R (R u29 XhZ 29) u31 31),(R (R u29 XhZ 29) u31 31)⟩,⟨Xfj,(R (R (R (R (zp false [15,18,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80) u128 128),Xfj,Xfj⟩,Xnw⟩,⟨⟨(R (R u76 XdU 76) u92 92),(R (zp true [13,31,37] [] 0 0 (by decide)) u78 78),(R (R u76 XdU 76) u92 92),(R (R u76 XdU 76) u92 92)⟩,⟨Xfg,Xra,Xfg,Xfg⟩,⟨Xjt,(zp false [20,39,53] [] 0 0 (by decide)),Xjt,Xjt⟩,(zb 57 3 (by decide))⟩,⟨⟨(R u28 Xgz 28),(zp true [14,21,61] [] 0 0 (by decide)),(R u28 Xgz 28),(R u28 Xgz 28)⟩,⟨Xju,(zp true [37,38,62] [] 0 0 (by decide)),Xju,Xju⟩,(zu 57 0 [59,41,25] (by decide)),Xug⟩⟩,⟨⟨⟨XaA,(zp true [31,55] [16] 1 0 (by decide)),XaA,XaA⟩,⟨XeG,(zp true [19,35,62] [] 0 0 (by decide)),XeG,XeG⟩,⟨(R (R Xjv u80 80) u111 111),(zp false [5,20,23] [] 0 0 (by decide)),(R (R Xjv u80 80) u111 111),(R (R Xjv u80 80) u111 111)⟩,Xbk⟩,⟨⟨(R u72 Xjw 72),(zp true [59,62] [32] 0 1 (by decide)),(R u72 Xjw 72),(R u72 Xjw 72)⟩,⟨(R u95 (R u94 Xjx 94) 95),(zp true [21,47,62] [] 0 0 (by decide)),(R u95 (R u94 Xjx 94) 95),(R u95 (R u94 Xjx 94) 95)⟩,⟨Xbh,(R (R (zp false [15,39,51] [] 0 0 (by decide)) u16 16) u80 80),Xbh,Xbh⟩,(zb 37 3 (by decide))⟩,⟨⟨(R (R Xbl u16 16) u47 47),(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),(R (R Xbl u16 16) u47 47),(R (R Xbl u16 16) u47 47)⟩,⟨XgD,XnP,XgD,XgD⟩,⟨(R u23 Xjy 23),(R (R (zp false [24,33,63] [] 0 0 (by decide)) u64 64) u128 128),(R u23 Xjy 23),(R u23 Xjy 23)⟩,XpN⟩,⟨⟨(R u29 (R u23 XhR 23) 29),Xwu,(R u29 (R u23 XhR 23) 29),(R u29 (R u23 XhR 23) 29)⟩,⟨(R (R XeD u41 41) u46 46),XpY,(R (R XeD u41 41) u46 46),(R (R XeD u41 41) u46 46)⟩,Xxf,(zp true [19,41] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨Xjz,(zp true [35,61] [16] 1 0 (by decide)),Xjz,Xjz⟩,⟨(R u28 Xhw 28),Xqx,(R u28 Xhw 28),(R u28 Xhw 28)⟩,⟨XgR,(zp false [6,17,23] [] 0 0 (by decide)),XgR,XgR⟩,Xpa⟩,⟨⟨(R (R u72 XjA 72) u80 80),(R XrK u78 78),(R (R u72 XjA 72) u80 80),(R (R u72 XjA 72) u80 80)⟩,⟨XjB,XsF,XjB,XjB⟩,⟨XdX,(R (R (zp false [17,20,63] [] 0 0 (by decide)) u64 64) u128 128),XdX,XdX⟩,XwM⟩,⟨⟨Xgl,(R XsI u78 78),Xgl,Xgl⟩,⟨XjC,Xvj,XjC,XjC⟩,⟨(R XjD u87 87),(R (R Xvd u64 64) u128 128),(R XjD u87 87),(R XjD u87 87)⟩,(R (zp true [13,25] [32] 0 1 (by decide)) u78 78)⟩,⟨⟨XhA,(zp true [14,38,61] [] 0 0 (by decide)),XhA,XhA⟩,⟨Xht,Xoj,Xht,Xht⟩,bk107.2.2.2.1.1,(zp true [21,31] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u76 XaL 76),(zp true [38,55] [32] 0 1 (by decide)),(R u76 XaL 76),(R u76 XaL 76)⟩,⟨(R u28 (R u27 Xfp 27) 28),(zp true [21,25,62] [] 0 0 (by decide)),(R u28 (R u27 Xfp 27) 28),(R u28 (R u27 Xfp 27) 28)⟩,⟨Xeh,(R (R Xts u64 64) u128 128),Xeh,Xeh⟩,(zb 21 0 (by decide))⟩,⟨⟨(R u76 Xem 76),(R XvQ u78 78),(R u76 Xem 76),(R u76 Xem 76)⟩,⟨XjE,Xwh,XjE,XjE⟩,⟨XeX,(zp false [18,23,39] [] 0 0 (by decide)),XeX,XeX⟩,Xuo⟩,⟨⟨(R u28 XcN 28),Xse,(R u28 XcN 28),(R u28 XcN 28)⟩,⟨Xcg,XvX,Xcg,Xcg⟩,(R (zl 55 1 [54,53,51,63,39] (by decide)) u128 128),(R Xvz u78 78)⟩,⟨⟨(R u23 Xec 23),(zp true [19,21,25] [] 0 0 (by decide)),(R u23 Xec 23),(R u23 Xec 23)⟩,⟨XdV,(zp false [3,6,20] [] 0 0 (by decide)),XdV,XdV⟩,(R u45 (R u29 XoH 29) 45),(zp true [21,62] [32] 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Xaa 1),(zp true [25,37] [16] 1 0 (by decide)),(R u1 Xaa 1),(R u1 Xaa 1)⟩,⟨(R u23 XeA 23),Xvy,(R u23 XeA 23),(R u23 XeA 23)⟩,⟨Xhz,(zp false [3,17,18] [] 0 0 (by decide)),Xhz,Xhz⟩,bk109.2.2.2.1.1⟩,⟨⟨Xat,Xqj,Xat,Xat⟩,⟨(R u28 XhC 28),XpO,(R u28 XhC 28),(R u28 XhC 28)⟩,⟨XeF,(R (R (zp false [15,17,20] [] 0 0 (by decide)) u16 16) u80 80),XeF,XeF⟩,(zb 23 1 (by decide))⟩,⟨⟨(R u43 (R u27 XeP 27) 43),(R XwA u78 78),(R u43 (R u27 XeP 27) 43),(R u43 (R u27 XeP 27) 43)⟩,⟨XjF,Xpy,XjF,XjF⟩,⟨Xfu,(R (R (zp false [18,39,63] [] 0 0 (by decide)) u64 64) u128 128),Xfu,Xfu⟩,(zb 51 5 (by decide))⟩,⟨⟨XjG,Xqn,XjG,XjG⟩,⟨Xex,(zp true [35,47,61] [] 0 0 (by decide)),Xex,Xex⟩,(R XsZ u128 128),(zp true [14,21] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨XjH,Xri,XjH,XjH⟩,⟨(R XjI u8 8),XuO,(R XjI u8 8),(R XjI u8 8)⟩,⟨XjJ,(R (R (zp false [5,15,18] [] 0 0 (by decide)) u16 16) u80 80),XjJ,XjJ⟩,(zs 62 (by decide))⟩,⟨⟨(R u72 XjK 72),Xwi,(R u72 XjK 72),(R u72 XjK 72)⟩,⟨(R u94 (R (R Xdi u78 78) u93 93) 94),(zp true [21,38,41] [] 0 0 (by decide)),(R u94 (R (R Xdi u78 78) u93 93) 94),(R u94 (R (R Xdi u78 78) u93 93) 94)⟩,⟨Xhv,(R (R (zp false [15,20,51] [] 0 0 (by decide)) u16 16) u80 80),Xhv,Xhv⟩,XsM⟩,⟨⟨(R u45 (R u29 Xhy 29) 45),(R Xtr u78 78),(R u45 (R u29 Xhy 29) 45),(R u45 (R u29 Xhy 29) 45)⟩,⟨XfB,(zp true [31,35,59] [] 0 0 (by decide)),XfB,XfB⟩,⟨Xdn,(R (R XtD u64 64) u128 128),Xdn,Xdn⟩,Xos⟩,⟨⟨XjL,(zp true [14,25,38] [] 0 0 (by decide)),XjL,XjL⟩,⟨(R u72 Xfx 72),Xxn,(R u72 Xfx 72),(R u72 Xfx 72)⟩,XqA,(zp true [14,55] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨XaN,Xvi,XaN,XaN⟩,⟨(R (R Xbb u91 91) u93 93),Xwm,(R (R Xbb u91 91) u93 93),(R (R Xbb u91 91) u93 93)⟩,⟨(R u49 XcH 49),Xvc,(R u49 XcH 49),(R u49 XcH 49)⟩,XcM⟩,⟨⟨(R u72 XfS 72),(R Xxz u78 78),(R u72 XfS 72),(R u72 XfS 72)⟩,⟨(R u113 XhH 113),(zp true [21,59,62] [] 0 0 (by decide)),(R u113 XhH 113),(R u113 XhH 113)⟩,⟨XeS,(R (R (zp false [15,53,57] [] 0 0 (by decide)) u16 16) u80 80),XeS,XeS⟩,XoJ⟩,⟨⟨(R u49 XdB 49),(R Xpq u78 78),(R u49 XdB 49),(R u49 XdB 49)⟩,⟨(R XjM u46 46),XvO,(R XjM u46 46),(R XjM u46 46)⟩,⟨XcQ,(zp false [33,39,53] [] 0 0 (by decide)),XcQ,XcQ⟩,XnW⟩,⟨⟨XjN,(zp true [14,35,55] [] 0 0 (by decide)),XjN,XjN⟩,⟨(R XcT u105 105),(zp true [38,47,59] [] 0 0 (by decide)),(R XcT u105 105),(R XcT u105 105)⟩,XxQ,(zp true [19,55] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨(R XjO u12 12),Xpn,(R XjO u12 12),(R XjO u12 12)⟩,⟨(R u94 XjP 94),(zp true [19,59,62] [] 0 0 (by decide)),(R u94 XjP 94),(R u94 XjP 94)⟩,⟨(R u113 XdJ 113),(R (R (zp false [6,54,63] [] 0 0 (by decide)) u64 64) u128 128),(R u113 XdJ 113),(R u113 XdJ 113)⟩,Xsu⟩,⟨⟨XjQ,(R Xss u78 78),XjQ,XjQ⟩,⟨XfA,Xqi,XfA,XfA⟩,⟨XcD,Xqc,XcD,XcD⟩,Xxu⟩,⟨⟨Xfb,(R XsL u78 78),Xfb,Xfb⟩,⟨XjR,(zp true [35,37,47] [] 0 0 (by decide)),XjR,XjR⟩,(zu 55 0 [54,39,23] (by decide)),(R Xxk u78 78)⟩,⟨⟨XjS,Xoz,XjS,XjS⟩,⟨Xbf,XrB,Xbf,Xbf⟩,(R XpZ u64 64),(zp true [21,41] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨XjT,(zp true [25,41] [32] 0 1 (by decide)),XjT,XjT⟩,⟨(R (R u23 XjU 23) u31 31),Xwf,(R (R u23 XjU 23) u31 31),(R (R u23 XjU 23) u31 31)⟩,⟨XjV,(zp false [3,18,23] [] 0 0 (by decide)),XjV,XjV⟩,XuL⟩,⟨⟨Xaj,(zp true [41,59] [16] 1 0 (by decide)),Xaj,Xaj⟩,⟨(R u28 (R XjW u12 12) 28),(zp true [21,35,37] [] 0 0 (by decide)),(R u28 (R XjW u12 12) 28),(R u28 (R XjW u12 12) 28)⟩,⟨XcV,(R (R (zp false [15,17,53] [] 0 0 (by decide)) u16 16) u80 80),XcV,XcV⟩,XrU⟩,⟨⟨XjX,(R XuC u78 78),XjX,XjX⟩,⟨XcS,XnH,XcS,XcS⟩,⟨Xck,Xxr,Xck,Xck⟩,Xyb⟩,⟨⟨(R u28 Xih 28),Xol,(R u28 Xih 28),(R u28 Xih 28)⟩,⟨Xbq,(zp true [35,59,62] [] 0 0 (by decide)),Xbq,Xbq⟩,(R Xwp u105 105),Xty⟩⟩,⟨⟨⟨Xaw,Xpe,Xaw,Xaw⟩,⟨XjY,XsW,XjY,XjY⟩,⟨(R XjZ u78 78),(R (R (zp false [5,15,51] [] 0 0 (by decide)) u16 16) u80 80),(R XjZ u78 78),(R XjZ u78 78)⟩,(R (R (R XoQ u31 31) u47 47) u64 64)⟩,⟨⟨XeZ,XrA,XeZ,XeZ⟩,⟨(R u94 (R XdF u78 78) 94),XnX,(R u94 (R XdF u78 78) 94),(R u94 (R XdF u78 78) 94)⟩,⟨Xgc,(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u80 80),Xgc,Xgc⟩,(zb 35 3 (by decide))⟩,⟨⟨(R (R Xes u78 78) u93 93),(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),(R (R Xes u78 78) u93 93),(R (R Xes u78 78) u93 93)⟩,⟨XfY,Xur,XfY,XfY⟩,⟨XdL,(R (R XuU u64 64) u128 128),XdL,XdL⟩,(zc 1 (by decide))⟩,⟨⟨XdQ,XuV,XdQ,XdQ⟩,⟨(R u72 Xka 72),(zp true [37,55,59] [] 0 0 (by decide)),(R u72 Xka 72),(R u72 Xka 72)⟩,Xrk,(zp true [14,61] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨Xkb,XqI,Xkb,Xkb⟩,⟨XbB,Xup,XbB,XbB⟩,⟨Xic,(R (R Xtj u64 64) u128 128),Xic,Xic⟩,(zb 3 4 (by decide))⟩,⟨⟨(R u72 Xkc 72),(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),(R u72 Xkc 72),(R u72 Xkc 72)⟩,⟨Xkd,XwE,Xkd,Xkd⟩,⟨XgH,Xsc,XgH,XgH⟩,Xrw⟩,⟨⟨(R u113 Xea 113),(R (zp true [13,38,55] [] 0 0 (by decide)) u78 78),(R u113 Xea 113),(R u113 Xea 113)⟩,⟨Xcb,Xwy,Xcb,Xcb⟩,⟨Xik,(R (R XrM u64 64) u128 128),Xik,Xik⟩,(R (zp true [13,14] [16] 1 0 (by decide)) u78 78)⟩,⟨⟨(R Xdx u93 93),XpM,(R Xdx u93 93),(R Xdx u93 93)⟩,⟨Xby,(zp true [38,59,61] [] 0 0 (by decide)),Xby,Xby⟩,bk43.2.2.2.2.1.2,Xwn⟩⟩,⟨⟨⟨(R u76 Xax 76),(zp true [37,59] [32] 0 0 (by decide)),(R u76 Xax 76),(R u76 Xax 76)⟩,⟨(R u94 XeT 94),(zp true [21,25,37] [] 0 0 (by decide)),(R u94 XeT 94),(R u94 XeT 94)⟩,⟨Xke,Xxh,Xke,Xke⟩,XqE⟩,⟨⟨XbW,(R XqB u78 78),XbW,XbW⟩,⟨Xek,(zp true [25,37,61] [] 0 0 (by decide)),Xek,Xek⟩,⟨Xkf,(R (R (zp false [17,39,63] [] 0 0 (by decide)) u64 64) u128 128),Xkf,Xkf⟩,XvF⟩,⟨⟨Xkg,(R Xtv u78 78),Xkg,Xkg⟩,⟨(R XgJ u111 111),(zp true [35,37,62] [] 0 0 (by decide)),(R XgJ u111 111),(R XgJ u111 111)⟩,(R XwQ u64 64),(R XxV u78 78)⟩,⟨⟨(R u94 XbM 94),Xpk,(R u94 XbM 94),(R u94 XbM 94)⟩,⟨Xkh,Xsl,Xkh,Xkh⟩,(R Xqd u92 92),(zp true [21,55] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨XaC,XxF,XaC,XaC⟩,⟨(R u23 Xdm 23),(zp true [19,25,38] [] 0 0 (by decide)),(R u23 Xdm 23),(R u23 Xdm 23)⟩,⟨XeV,(R (R Xtb u64 64) u128 128),XeV,XeV⟩,(R (R (zl 61 0 [60,57,53,45,29] (by decide)) u30 30) u46 46)⟩,⟨⟨Xki,(zp true [41,62] [16] 1 0 (by decide)),Xki,Xki⟩,⟨(R (R (R u29 Xew 29) u30 30) u31 31),(zp true [21,35,59] [] 0 0 (by decide)),(R (R (R u29 Xew 29) u30 30) u31 31),(R (R (R u29 Xew 29) u30 30) u31 31)⟩,⟨XgA,(R (R (zp false [15,18,33] [] 0 0 (by decide)) u16 16) u80 80),XgA,XgA⟩,XsC⟩,⟨⟨(R (R (R u76 Xkj 76) u80 80) u92 92),(R (zp true [13,25,61] [] 0 0 (by decide)) u78 78),(R (R (R u76 Xkj 76) u80 80) u92 92),(R (R (R u76 Xkj 76) u80 80) u92 92)⟩,⟨Xgw,(zp true [25,59,61] [] 0 0 (by decide)),Xgw,Xgw⟩,⟨XcJ,(R (R Xql u64 64) u128 128),XcJ,XcJ⟩,(zb 55 4 (by decide))⟩,⟨⟨(R u28 XcU 28),(zp true [14,21,47] [] 0 0 (by decide)),(R u28 XcU 28),(R u28 XcU 28)⟩,⟨Xkk,(zp true [37,38,55] [] 0 0 (by decide)),Xkk,Xkk⟩,XwX,(zp true [14,37] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Xkl,XrQ,Xkl,Xkl⟩,⟨(R u72 XcP 72),(zp true [19,35,41] [] 0 0 (by decide)),(R u72 XcP 72),(R u72 XcP 72)⟩,⟨(R (R (R (R XfO u16 16) u46 46) u47 47) u64 64),(zp false [5,17,39] [] 0 0 (by decide)),(R (R (R (R XfO u16 16) u46 46) u47 47) u64 64),(R (R (R (R XfO u16 16) u46 46) u47 47) u64 64)⟩,(R (R Xum u111 111) u128 128)⟩,⟨⟨(R u72 Xkm 72),(zp true [55,62] [32] 0 1 (by decide)),(R u72 Xkm 72),(R u72 Xkm 72)⟩,⟨(R u95 (R (R (R Xkn u87 87) u91 91) u93 93) 95),(zp true [21,47,55] [] 0 0 (by decide)),(R u95 (R (R (R Xkn u87 87) u91 91) u93 93) 95),(R u95 (R (R (R Xkn u87 87) u91 91) u93 93) 95)⟩,⟨Xko,(R (R (R (R (zp false [15,24,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80) u128 128),Xko,Xko⟩,(zb 37 0 (by decide))⟩,⟨⟨(R (R Xkp u30 30) u46 46),(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),(R (R Xkp u30 30) u46 46),(R (R Xkp u30 30) u46 46)⟩,⟨XcY,XuZ,XcY,XcY⟩,⟨Xkq,(R (R XnL u64 64) u128 128),Xkq,Xkq⟩,Xux⟩,⟨⟨(R Xcw u92 92),Xor,(R Xcw u92 92),(R Xcw u92 92)⟩,⟨XhI,(zp true [37,59,62] [] 0 0 (by decide)),XhI,XhI⟩,Xpg,XvH⟩⟩,⟨⟨⟨XaG,XoC,XaG,XaG⟩,⟨Xca,XuX,Xca,Xca⟩,⟨Xdl,(R (R Xox u64 64) u128 128),Xdl,Xdl⟩,Xwt⟩,⟨⟨(R (R u72 Xkr 72) u80 80),(R XtK u78 78),(R (R u72 Xkr 72) u80 80),(R (R u72 Xkr 72) u80 80)⟩,⟨Xff,Xxl,Xff,Xff⟩,⟨Xfo,(zp false [17,20,23] [] 0 0 (by decide)),Xfo,Xfo⟩,(zb 41 5 (by decide))⟩,⟨⟨XcG,(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),XcG,XcG⟩,⟨Xcz,Xxe,Xcz,Xcz⟩,⟨(R XeN u87 87),(R (R XpK u64 64) u128 128),(R XeN u87 87),(R XeN u87 87)⟩,(R (zp true [13,21] [16] 1 0 (by decide)) u78 78)⟩,⟨⟨XdW,(zp true [14,37,62] [] 0 0 (by decide)),XdW,XdW⟩,⟨XbX,Xqk,XbX,XbX⟩,bk107.2.2.2.2.1.1,(zp true [21,25] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨(R u76 (R u72 Xac 72) 76),(zp true [37,62] [32] 0 1 (by decide)),(R u76 (R u72 Xac 72) 76),(R u76 (R u72 Xac 72) 76)⟩,⟨(R u28 (R u27 Xks 27) 28),(zp true [21,25,55] [] 0 0 (by decide)),(R u28 (R u27 Xks 27) 28),(R u28 (R u27 Xks 27) 28)⟩,⟨Xcp,Xvm,Xcp,Xcp⟩,Xrm⟩,⟨⟨(R u76 Xkt 76),(R (zp true [13,21,37] [] 0 0 (by decide)) u78 78),(R u76 Xkt 76),(R u76 Xkt 76)⟩,⟨Xku,(zp true [25,38,55] [] 0 0 (by decide)),Xku,Xku⟩,⟨XhY,(R (R XoG u64 64) u128 128),XhY,XhY⟩,Xip⟩,⟨⟨(R (R XfU u87 87) u91 91),Xud,(R (R XfU u87 87) u91 91),(R (R XfU u87 87) u91 91)⟩,⟨(R XdA u111 111),(zp true [35,38,61] [] 0 0 (by decide)),(R XdA u111 111),(R XdA u111 111)⟩,(zu 55 1 [54,51,39] (by decide)),(R (zp true [13,59] [16] 1 0 (by decide)) u78 78)⟩,⟨⟨(R u94 Xkv 94),XpU,(R u94 Xkv 94),(R u94 Xkv 94)⟩,⟨Xhb,(zp true [55,61,62] [] 0 0 (by decide)),Xhb,Xhb⟩,bk45.2.2.2.2.1.1,(zp true [21,61] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨Xkw,(zp true [25,61] [32] 0 1 (by decide)),Xkw,Xkw⟩,⟨(R u23 XdK 23),(zp true [19,25,59] [] 0 0 (by decide)),(R u23 XdK 23),(R u23 XdK 23)⟩,⟨Xkx,XtL,Xkx,Xkx⟩,(R u94 XvD 94)⟩,⟨⟨Xam,XtB,Xam,Xam⟩,⟨(R u94 Xky 94),(zp true [21,37,41] [] 0 0 (by decide)),(R u94 Xky 94),(R u94 Xky 94)⟩,⟨Xkz,(R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u80 80),Xkz,Xkz⟩,Xqf⟩,⟨⟨(R (R (R u76 XkA 76) u80 80) u92 92),(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),(R (R (R u76 XkA 76) u80 80) u92 92),(R (R (R u76 XkA 76) u80 80) u92 92)⟩,⟨XgU,(zp true [31,35,38] [] 0 0 (by decide)),XgU,XgU⟩,⟨Xgo,(R (R (zp false [20,39,63] [] 0 0 (by decide)) u64 64) u128 128),Xgo,Xgo⟩,(zb 57 4 (by decide))⟩,⟨⟨XkB,XoR,XkB,XkB⟩,⟨(R u72 XkC 72),Xpo,(R u72 XkC 72),(R u72 XkC 72)⟩,Xva,XwO⟩⟩,⟨⟨⟨XaK,XpP,XaK,XaK⟩,⟨(R u29 (R u27 Xgt 27) 29),XqY,(R u29 (R u27 Xgt 27) 29),(R u29 (R u27 Xgt 27) 29)⟩,⟨(R (R (R XkD u80 80) u111 111) u128 128),XpJ,(R (R (R XkD u80 80) u111 111) u128 128),(R (R (R XkD u80 80) u111 111) u128 128)⟩,Xyb⟩,⟨⟨(R u72 XkE 72),(zp true [61,62] [16] 1 0 (by decide)),(R u72 XkE 72),(R u72 XkE 72)⟩,⟨Xhk,XoB,Xhk,Xhk⟩,⟨XkF,(R (R (R (R (zp false [15,39,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80) u128 128),XkF,XkF⟩,(zb 37 4 (by decide))⟩,⟨⟨(R (R (R Xdf u16 16) u31 31) u47 47),(R Xub u78 78),(R (R (R Xdf u16 16) u31 31) u47 47),(R (R (R Xdf u16 16) u31 31) u47 47)⟩,⟨XbD,(zp true [31,38,55] [] 0 0 (by decide)),XbD,XbD⟩,⟨Xej,(R (R (zp false [24,51,63] [] 0 0 (by decide)) u64 64) u128 128),Xej,Xej⟩,Xsv⟩,⟨⟨(R u29 XkG 29),Xpb,(R u29 XkG 29),(R u29 XkG 29)⟩,⟨Xgq,XsH,Xgq,Xgq⟩,XpR,(zp true [19,47] [16] 0 0 (by decide))⟩⟩,⟨⟨⟨XaQ,XtY,XaQ,XaQ⟩,⟨(R u28 Xcy 28),Xte,(R u28 Xcy 28),(R u28 Xcy 28)⟩,⟨XkH,(zp false [6,18,20] [] 0 0 (by decide)),XkH,XkH⟩,XrN⟩,⟨⟨(R (R u72 XkI 72) u80 80),(R Xut u78 78),(R (R u72 XkI 72) u80 80),(R (R u72 XkI 72) u80 80)⟩,⟨XkJ,(zp true [25,35,47] [] 0 0 (by decide)),XkJ,XkJ⟩,⟨XfK,(zp false [17,23,39] [] 0 0 (by decide)),XfK,XfK⟩,(zb 42 3 (by decide))⟩,⟨⟨Xib,(R Xvu u78 78),Xib,Xib⟩,⟨(R Xge u47 47),XxP,(R Xge u47 47),(R Xge u47 47)⟩,⟨(R XbC u87 87),(R (R XxJ u64 64) u128 128),(R XbC u87 87),(R XbC u87 87)⟩,(R Xpl u78 78)⟩,⟨⟨XcC,XnV,XcC,XcC⟩,⟨Xcv,XqU,Xcv,Xcv⟩,bk107.2.2.2.2.2.2,(zp true [21,35] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨Xag,XnA,Xag,Xag⟩,⟨(R u28 (R u27 Xhe 27) 28),Xww,(R u28 (R u27 Xhe 27) 28),(R u28 (R u27 Xhe 27) 28)⟩,⟨XfV,Xwa,XfV,XfV⟩,XtU⟩,⟨⟨(R u76 XfZ 76),(R Xow u78 78),(R u76 XfZ 76),(R u76 XfZ 76)⟩,⟨Xgv,XoM,Xgv,Xgv⟩,⟨XkK,XwJ,XkK,XkK⟩,(zb 48 4 (by decide))⟩,⟨⟨XkL,(zp true [14,19,38] [] 0 0 (by decide)),XkL,XkL⟩,⟨XdZ,XoD,XdZ,XdZ⟩,(R XnI u128 128),(R (zp true [13,62] [16] 1 0 (by decide)) u78 78)⟩,⟨⟨(R u23 XfP 23),XxU,(R u23 XfP 23),(R u23 XfP 23)⟩,⟨(R u107 (R u76 XfI 76) 107),(R (R (zp false [3,6,63] [] 0 0 (by decide)) u64 64) u128 128),(R u107 (R u76 XfI 76) 107),(R u107 (R u76 XfI 76) 107)⟩,(R u45 (R u29 (zu 60 0 [56,44,28] (by decide)) 29) 45),XwV⟩⟩⟩⟩,⟨⟨⟨⟨⟨Xan,(zp true [25,38] [16] 1 0 (by decide)),Xan,Xan⟩,⟨(R u23 XkM 23),Xof,(R u23 XkM 23),(R u23 XkM 23)⟩,⟨(R u107 (R u76 XcB 76) 107),(zp false [3,17,23] [] 0 0 (by decide)),(R u107 (R u76 XcB 76) 107),(R u107 (R u76 XcB 76) 107)⟩,bk109.2.2.2.2.2.2⟩,⟨⟨XaE,XsQ,XaE,XaE⟩,⟨(R u28 XcE 28),Xsw,(R u28 XcE 28),(R u28 XcE 28)⟩,⟨Xgs,(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u80 80),Xgs,Xgs⟩,(zb 23 2 (by decide))⟩,⟨⟨(R u107 (R u76 XgE 76) 107),(R (zp true [13,25,35] [] 0 0 (by decide)) u78 78),(R u107 (R u76 XgE 76) 107),(R u107 (R u76 XgE 76) 107)⟩,⟨XkN,Xsi,XkN,XkN⟩,⟨XkO,(zp false [18,51,54] [] 0 0 (by decide)),XkO,XkO⟩,(zb 53 1 (by decide))⟩,⟨⟨(R u28 XkP 28),XsU,(R u28 XkP 28),(R u28 XkP 28)⟩,⟨XkQ,(zp true [35,55,59] [] 0 0 (by decide)),XkQ,XkQ⟩,bk49.2.2.2.1.1,(zp true [14,25] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨XkR,XtQ,XkR,XkR⟩,⟨XkS,Xxv,XkS,XkS⟩,⟨XdC,(R (R (zp false [5,15,20] [] 0 0 (by decide)) u16 16) u80 80),XdC,XdC⟩,(R (R (zl 62 0 [63,60,58,54,46] (by decide)) u47 47) u64 64)⟩,⟨⟨(R u72 Xad 72),(zp true [47,61] [16] 1 0 (by decide)),(R u72 Xad 72),(R u72 Xad 72)⟩,⟨(R u94 (R (R XeY u78 78) u93 93) 94),(zp true [21,38,59] [] 0 0 (by decide)),(R u94 (R (R XeY u78 78) u93 93) 94),(R u94 (R (R XeY u78 78) u93 93) 94)⟩,⟨Xcx,(R (R (zp false [15,20,53] [] 0 0 (by decide)) u16 16) u80 80),Xcx,Xcx⟩,(zb 35 0 (by decide))⟩,⟨⟨(R u45 (R u29 XcA 29) 45),(R XvZ u78 78),(R u45 (R u29 XcA 29) 45),(R u45 (R u29 XcA 29) 45)⟩,⟨Xhr,(zp true [31,35,61] [] 0 0 (by decide)),Xhr,Xhr⟩,⟨Xfe,XrC,Xfe,Xfe⟩,Xrg⟩,⟨⟨XgX,XwT,XgX,XgX⟩,⟨XkT,(zp true [37,47,55] [] 0 0 (by decide)),XkT,XkT⟩,Xth,(zp true [14,55] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Xai,XxO,Xai,Xai⟩,⟨(R XcW u91 91),(zp true [19,38,47] [] 0 0 (by decide)),(R XcW u91 91),(R XcW u91 91)⟩,⟨XkU,(zp false [5,23,53] [] 0 0 (by decide)),XkU,XkU⟩,Xip⟩,⟨⟨(R u72 XkV 72),(R XnJ u78 78),(R u72 XkV 72),(R u72 XkV 72)⟩,⟨(R u113 XcK 113),(zp true [21,61,62] [] 0 0 (by decide)),(R u113 XcK 113),(R u113 XcK 113)⟩,⟨XkW,(R (R (R (R (zp false [15,53,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80) u128 128),XkW,XkW⟩,(zb 38 4 (by decide))⟩,⟨⟨(R u49 Xfr 49),(R Xsb u78 78),(R u49 Xfr 49),(R u49 Xfr 49)⟩,⟨(R XkX u46 46),Xov,(R XkX u46 46),(R XkX u46 46)⟩,⟨XeH,(R (R Xws u64 64) u128 128),XeH,XeH⟩,XqG⟩,⟨⟨(R (R XeR u87 87) u93 93),Xxa,(R (R XeR u87 87) u93 93),(R (R XeR u87 87) u93 93)⟩,⟨(R XeJ u105 105),(zp true [38,47,61] [] 0 0 (by decide)),(R XeJ u105 105),(R XeJ u105 105)⟩,(zl 57 1 [56,61,49,41,25] (by decide)),(zp true [19,55] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R (R XkY u8 8) u12 12),XrY,(R (R XkY u8 8) u12 12),(R (R XkY u8 8) u12 12)⟩,⟨XhT,Xrh,XhT,XhT⟩,⟨Xfy,(R (R (zp false [9,15,20] [] 0 0 (by decide)) u16 16) u80 80),Xfy,Xfy⟩,Xve⟩,⟨⟨XkZ,(R Xvb u78 78),XkZ,XkZ⟩,⟨Xhq,XsP,Xhq,Xhq⟩,⟨Xla,(R (R XsJ u64 64) u128 128),Xla,Xla⟩,XnE⟩,⟨⟨XgQ,(R Xvw u78 78),XgQ,XgQ⟩,⟨Xlb,(zp true [35,37,55] [] 0 0 (by decide)),Xlb,Xlb⟩,XoN,(R XpV u78 78)⟩,⟨⟨(R Xbn u30 30),Xrn,(R Xbn u30 30),(R Xbn u30 30)⟩,⟨(R (R u107 (R Xda u105 105) 107) u111 111),Xuk,(R (R u107 (R Xda u105 105) 107) u111 111),(R (R u107 (R Xda u105 105) 107) u111 111)⟩,(R Xvt u128 128),(zp true [21,41] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨Xae,(zp true [25,47] [16] 1 0 (by decide)),Xae,Xae⟩,⟨(R (R u23 Xid 23) u31 31),XoK,(R (R u23 Xid 23) u31 31),(R (R u23 Xid 23) u31 31)⟩,⟨XhW,(zp false [3,18,51] [] 0 0 (by decide)),XhW,XhW⟩,(R (R (zl 61 0 [60,63,57,53,45] (by decide)) u46 46) u64 64)⟩,⟨⟨Xlc,Xoi,Xlc,Xlc⟩,⟨(R u29 Xld 29),(zp true [21,35,38] [] 0 0 (by decide)),(R u29 Xld 29),(R u29 Xld 29)⟩,⟨Xle,(R (R (R (R (zp false [15,17,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80) u128 128),Xle,Xle⟩,XuD⟩,⟨⟨Xlf,(R Xxg u78 78),Xlf,Xlf⟩,⟨Xlg,Xqq,Xlg,Xlg⟩,⟨Xed,(zp false [20,23,53] [] 0 0 (by decide)),Xed,Xed⟩,(zb 55 1 (by decide))⟩,⟨⟨Xlh,(zp true [14,21,35] [] 0 0 (by decide)),Xlh,Xlh⟩,⟨Xli,(zp true [35,61,62] [] 0 0 (by decide)),Xli,Xli⟩,XoW,(zp true [14,35] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨XaI,(zp true [31,41] [16] 0 0 (by decide)),XaI,XaI⟩,⟨(R u72 XhL 72),(zp true [19,31,61] [] 0 0 (by decide)),(R u72 XhL 72),(R u72 XhL 72)⟩,⟨Xlj,(R (R (zp false [5,15,53] [] 0 0 (by decide)) u16 16) u80 80),Xlj,Xlj⟩,(R (R XrD u31 31) u47 47)⟩,⟨⟨(R u23 XgO 23),Xuj,(R u23 XgO 23),(R u23 XgO 23)⟩,⟨(R u95 Xlk 95),XqH,(R u95 Xlk 95),(R u95 Xlk 95)⟩,⟨XhS,(R (R (R (R (zp false [15,23,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80) u128 128),XhS,XhS⟩,(zb 35 4 (by decide))⟩,⟨⟨(R (R Xll u16 16) u46 46),(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),(R (R Xll u16 16) u46 46),(R (R Xll u16 16) u46 46)⟩,⟨Xlm,XwW,Xlm,Xlm⟩,⟨Xln,(zp false [23,51,53] [] 0 0 (by decide)),Xln,Xln⟩,Xwv⟩,⟨⟨(R XfE u92 92),XxC,(R XfE u92 92),(R XfE u92 92)⟩,⟨Xcn,(zp true [37,55,61] [] 0 0 (by decide)),Xcn,Xcn⟩,XtS,XnG⟩⟩,⟨⟨⟨Xlo,Xto,Xlo,Xlo⟩,⟨(R u28 Xdt 28),XwU,(R u28 Xdt 28),(R u28 Xdt 28)⟩,⟨Xlp,(zp false [5,39,53] [] 0 0 (by decide)),Xlp,Xlp⟩,(zb 3 5 (by decide))⟩,⟨⟨(R u72 XaX 72),(R XvK u78 78),(R u72 XaX 72),(R u72 XaX 72)⟩,⟨Xlq,Xpm,Xlq,Xlq⟩,⟨Xlr,(zp false [17,18,39] [] 0 0 (by decide)),Xlr,Xlr⟩,Xue⟩,⟨⟨(R u113 XfN 113),(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),(R u113 XfN 113),(R u113 XfN 113)⟩,⟨XdT,Xpf,XdT,XdT⟩,⟨Xbc,(R (R (zp false [33,54,63] [] 0 0 (by decide)) u64 64) u128 128),Xbc,Xbc⟩,(R XoA u78 78)⟩,⟨⟨(R (R Xfn u87 87) u93 93),(zp true [14,37,55] [] 0 0 (by decide)),(R (R Xfn u87 87) u93 93),(R (R Xfn u87 87) u93 93)⟩,⟨Xdq,(zp true [38,61,62] [] 0 0 (by decide)),Xdq,Xdq⟩,(R u43 (R u27 Xtq 27) 43),XoU⟩⟩,⟨⟨⟨(R u76 (R u72 Xls 72) 76),XpX,(R u76 (R u72 Xls 72) 76),(R u76 (R u72 Xls 72) 76)⟩,⟨XgI,(zp true [21,25,38] [] 0 0 (by decide)),XgI,XgI⟩,⟨Xhn,XpT,Xhn,Xhn⟩,Xtk⟩,⟨⟨XdO,(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),XdO,XdO⟩,⟨XhN,Xoh,XhN,XhN⟩,⟨Xlt,(R (R (zp false [17,51,63] [] 0 0 (by decide)) u64 64) u128 128),Xlt,Xlt⟩,Xom⟩,⟨⟨(R (R Xhm u87 87) u91 91),(R Xwd u78 78),(R (R Xhm u87 87) u91 91),(R (R Xhm u87 87) u91 91)⟩,⟨(R XbJ u111 111),XqJ,(R XbJ u111 111),(R XbJ u111 111)⟩,(R Xpz u64 64),(R Xny u78 78)⟩,⟨⟨(R u94 Xlu 94),XrV,(R u94 Xlu 94),(R u94 Xlu 94)⟩,⟨XbF,XuT,XbF,XbF⟩,(R (R XsK u92 92) u128 128),(zp true [21,55] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨XaM,XnO,XaM,XaM⟩,⟨(R u23 Xfd 23),(zp true [19,25,41] [] 0 0 (by decide)),(R u23 Xfd 23),(R u23 Xfd 23)⟩,⟨Xlv,(R (R (zp false [3,33,63] [] 0 0 (by decide)) u64 64) u128 128),Xlv,Xlv⟩,(R (R (R Xqm u30 30) u46 46) u64 64)⟩,⟨⟨XaR,XqT,XaR,XaR⟩,⟨(R (R (R u29 Xgj 29) u30 30) u31 31),(zp true [21,35,61] [] 0 0 (by decide)),(R (R (R u29 Xgj 29) u30 30) u31 31),(R (R (R u29 Xgj 29) u30 30) u31 31)⟩,⟨XbA,(R (R (zp false [15,18,51] [] 0 0 (by decide)) u16 16) u80 80),XbA,XbA⟩,Xvn⟩,⟨⟨(R (R u76 Xlw 76) u80 80),(R Xvl u78 78),(R (R u76 Xlw 76) u80 80),(R (R u76 Xlw 76) u80 80)⟩,⟨Xbw,XvI,Xbw,Xbw⟩,⟨Xlx,XsS,Xlx,Xlx⟩,(zb 55 5 (by decide))⟩,⟨⟨Xly,XtF,Xly,Xly⟩,⟨Xlz,(zp true [37,38,59] [] 0 0 (by decide)),Xlz,Xlz⟩,XpH,(zp true [14,38] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨Xab,Xuz,Xab,Xab⟩,⟨(R u72 XlA 72),(zp true [19,35,47] [] 0 0 (by decide)),(R u72 XlA 72),(R u72 XlA 72)⟩,⟨(R (R (R (R XhF u16 16) u46 46) u47 47) u64 64),(zp false [5,17,53] [] 0 0 (by decide)),(R (R (R (R XhF u16 16) u46 46) u47 47) u64 64),(R (R (R (R XhF u16 16) u46 46) u47 47) u64 64)⟩,(zb 0 0 (by decide))⟩,⟨⟨(R u72 XlB 72),(zp true [59,61] [16] 1 0 (by decide)),(R u72 XlB 72),(R u72 XlB 72)⟩,⟨XlC,XvV,XlC,XlC⟩,⟨XlD,(R (R (zp false [15,33,53] [] 0 0 (by decide)) u16 16) u80 80),XlD,XlD⟩,Xtw⟩,⟨⟨(R (R (R XlE u16 16) u30 30) u46 46),(R (zp true [13,35,61] [] 0 0 (by decide)) u78 78),(R (R (R XlE u16 16) u30 30) u46 46),(R (R (R XlE u16 16) u30 30) u46 46)⟩,⟨XeO,XxG,XeO,XeO⟩,⟨Xhp,(R (R Xqt u64 64) u128 128),Xhp,Xhp⟩,(zb 61 3 (by decide))⟩,⟨⟨(R Xeo u92 92),Xrf,(R Xeo u92 92),(R Xeo u92 92)⟩,⟨(R (R XcL u41 41) u46 46),(zp true [37,61,62] [] 0 0 (by decide)),(R (R XcL u41 41) u46 46),(R (R XcL u41 41) u46 46)⟩,XrS,(zp true [19,35] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨XlF,(zp true [35,59] [16] 1 0 (by decide)),XlF,XlF⟩,⟨XdS,XxE,XdS,XdS⟩,⟨XlG,(R (R (zp false [6,15,18] [] 0 0 (by decide)) u16 16) u80 80),XlG,XlG⟩,(zb 9 3 (by decide))⟩,⟨⟨(R u72 Xgx 72),(R Xwq u78 78),(R u72 Xgx 72),(R u72 Xgx 72)⟩,⟨XlH,(zp true [25,31,61] [] 0 0 (by decide)),XlH,XlH⟩,⟨Xhd,(zp false [17,20,39] [] 0 0 (by decide)),Xhd,Xhd⟩,(zb 42 0 (by decide))⟩,⟨⟨Xey,(R Xxp u78 78),Xey,Xey⟩,⟨Xer,XpQ,Xer,Xer⟩,⟨(R XgC u87 87),(R (R (zp false [39,54,63] [] 0 0 (by decide)) u64 64) u128 128),(R XgC u87 87),(R XgC u87 87)⟩,(R (zp true [13,21] [32] 0 1 (by decide)) u78 78)⟩,⟨⟨XfJ,XxL,XfJ,XfJ⟩,⟨XdP,XsR,XdP,XdP⟩,bk107.2.2.2.2.1.2,(zp true [21,25] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R u76 (R u72 Xap 72) 76),XsG,(R u76 (R u72 Xap 72) 76),(R u76 (R u72 Xap 72) 76)⟩,⟨(R u28 (R u27 XlI 27) 28),(zp true [21,25,59] [] 0 0 (by decide)),(R u28 (R u27 XlI 27) 28),(R u28 (R u27 XlI 27) 28)⟩,⟨XlJ,XxS,XlJ,XlJ⟩,(zb 17 2 (by decide))⟩,⟨⟨(R u76 Xcu 76),(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),(R u76 Xcu 76),(R u76 Xcu 76)⟩,⟨XlK,Xtz,XlK,XlK⟩,⟨Xbo,(zp false [18,20,23] [] 0 0 (by decide)),Xbo,Xbo⟩,XoS⟩,⟨⟨XhJ,XwL,XhJ,XhJ⟩,⟨Xfq,(zp true [35,38,62] [] 0 0 (by decide)),Xfq,Xfq⟩,Xxy,(R XsO u78 78)⟩,⟨⟨Xhi,XsD,Xhi,Xhi⟩,⟨XlL,(zp true [59,61,62] [] 0 0 (by decide)),XlL,XlL⟩,bk45.2.2.2.1.2.1,(zp true [21,61] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨XaP,Xtf,XaP,XaP⟩,⟨Xho,XwN,Xho,Xho⟩,⟨(R (R u109 (R XbL u105 105) 109) u111 111),Xwr,(R (R u109 (R XbL u105 105) 109) u111 111),(R (R u109 (R XbL u105 105) 109) u111 111)⟩,(R u94 Xok 94)⟩,⟨⟨(R Xay u8 8),(zp true [47,59] [16] 0 0 (by decide)),(R Xay u8 8),(R Xay u8 8)⟩,⟨(R u94 XlM 94),(zp true [21,37,59] [] 0 0 (by decide)),(R u94 XlM 94),(R u94 XlM 94)⟩,⟨XgY,(R (R (zp false [15,20,24] [] 0 0 (by decide)) u16 16) u80 80),XgY,XgY⟩,(zb 33 1 (by decide))⟩,⟨⟨(R (R (R u76 XlN 76) u80 80) u92 92),(R XxR u78 78),(R (R (R u76 XlN 76) u80 80) u92 92),(R (R (R u76 XlN 76) u80 80) u92 92)⟩,⟨XbV,XtJ,XbV,XbV⟩,⟨XlO,(zp false [20,51,54] [] 0 0 (by decide)),XlO,XlO⟩,(zb 57 5 (by decide))⟩,⟨⟨(R u28 Xbz 28),XrE,(R u28 Xbz 28),(R u28 Xbz 28)⟩,⟨(R u72 XgP 72),XrZ,(R u72 XgP 72),(R u72 XgP 72)⟩,XxH,(zp true [14,47] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨Xaf,(zp true [31,59] [16] 0 0 (by decide)),Xaf,Xaf⟩,⟨(R u29 (R u27 XlP 27) 29),(zp true [19,37,55] [] 0 0 (by decide)),(R u29 (R u27 XlP 27) 29),(R u29 (R u27 XlP 27) 29)⟩,⟨(R (R (R XlQ u80 80) u111 111) u128 128),(zp false [5,20,39] [] 0 0 (by decide)),(R (R (R XlQ u80 80) u111 111) u128 128),(R (R (R XlQ u80 80) u111 111) u128 128)⟩,(zb 0 4 (by decide))⟩,⟨⟨(R Xfw u87 87),Xsk,(R Xfw u87 87),(R Xfw u87 87)⟩,⟨(R u49 Xcl 49),(zp true [21,55,61] [] 0 0 (by decide)),(R u49 Xcl 49),(R u49 Xcl 49)⟩,⟨XlR,(R (R (zp false [15,51,53] [] 0 0 (by decide)) u16 16) u80 80),XlR,XlR⟩,Xwe⟩,⟨⟨(R (R (R XeU u16 16) u31 31) u47 47),(R XwI u78 78),(R (R (R XeU u16 16) u31 31) u47 47),(R (R (R XeU u16 16) u31 31) u47 47)⟩,⟨Xdv,Xqz,Xdv,Xdv⟩,⟨(R u23 XfX 23),(R (R Xoq u64 64) u128 128),(R u23 XfX 23),(R u23 XfX 23)⟩,Xvg⟩,⟨⟨(R u29 XlS 29),XrO,(R u29 XlS 29),(R u29 XlS 29)⟩,⟨XlT,Xvs,XlT,XlT⟩,Xsz,Xon⟩⟩,⟨⟨⟨Xal,(zp true [35,62] [16] 1 0 (by decide)),Xal,Xal⟩,⟨XlU,XvM,XlU,XlU⟩,⟨XbR,(zp false [6,20,51] [] 0 0 (by decide)),XbR,XbR⟩,Xuv⟩,⟨⟨Xbx,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Xbx,Xbx⟩,⟨XgT,Xvq,XgT,XgT⟩,⟨XhB,Xya,XhB,XhB⟩,Xpv⟩,⟨⟨Xbr,(R XxZ u78 78),Xbr,Xbr⟩,⟨(R XhU u47 47),XnZ,(R XhU u47 47),(R XhU u47 47)⟩,⟨XlV,(R (R XnT u64 64) u128 128),XlV,XlV⟩,(R XrW u78 78)⟩,⟨⟨Xeu,XqF,Xeu,Xeu⟩,⟨Xen,XtC,Xen,Xen⟩,(R XuJ u91 91),(zp true [21,35] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨XlW,(zp true [38,61] [16] 1 0 (by decide)),XlW,XlW⟩,⟨(R u28 (R u27 Xcf 27) 28),Xpd,(R u28 (R u27 Xcf 27) 28),(R u28 (R u27 Xcf 27) 28)⟩,⟨XhK,(R (R (zp false [9,24,63] [] 0 0 (by decide)) u64 64) u128 128),XhK,XhK⟩,(zb 21 4 (by decide))⟩,⟨⟨(R XhP u78 78),(R Xrl u78 78),(R XhP u78 78),(R XhP u78 78)⟩,⟨XlX,Xry,XlX,XlX⟩,⟨XgM,(R (R Xps u64 64) u128 128),XgM,XgM⟩,(zb 50 3 (by decide))⟩,⟨⟨XlY,XuM,XlY,XlY⟩,⟨XfM,XtZ,XfM,XfM⟩,(zl 55 1 [54,53,51,39,23] (by decide)),(R Xog u78 78)⟩,⟨⟨(R u23 XhG 23),Xnx,(R u23 XhG 23),(R u23 XhG 23)⟩,⟨XlZ,(R (R (zp false [3,15,20] [] 0 0 (by decide)) u16 16) u80 80),XlZ,XlZ⟩,(R u45 (R u29 (zu 60 0 [52,44,28] (by decide)) 29) 45),XpF⟩⟩⟩⟩,⟨⟨⟨⟨⟨Xaz,Xsp,Xaz,Xaz⟩,⟨(R u23 Xgn 23),XqQ,(R u23 Xgn 23),(R u23 Xgn 23)⟩,⟨(R u107 (R u76 Xet 76) 107),(zp false [3,17,51] [] 0 0 (by decide)),(R u107 (R u76 Xet 76) 107),(R u107 (R u76 Xet 76) 107)⟩,bk109.2.2.2.2.2.1⟩,⟨⟨XaO,(zp true [41,55] [16] 1 0 (by decide)),XaO,XaO⟩,⟨(R u28 Xma 28),Xvh,(R u28 Xma 28),(R u28 Xma 28)⟩,⟨Xii,(R (R (zp false [15,17,24] [] 0 0 (by decide)) u16 16) u80 80),Xii,Xii⟩,(zb 27 5 (by decide))⟩,⟨⟨(R u107 (R u76 Xmb 76) 107),(R Xph u78 78),(R u107 (R u76 Xmb 76) 107),(R u107 (R u76 Xmb 76) 107)⟩,⟨XaW,XuQ,XaW,XaW⟩,⟨Xmc,(R (R (zp false [18,51,63] [] 0 0 (by decide)) u64 64) u128 128),Xmc,Xmc⟩,XpD⟩,⟨⟨(R u28 Xgr 28),XvE,(R u28 Xgr 28),(R u28 Xgr 28)⟩,⟨Xgk,(zp true [35,55,61] [] 0 0 (by decide)),Xgk,Xgk⟩,bk113.2.2.2.1.2.1,(zp true [14,25] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Xmd,Xwx,Xmd,Xmd⟩,⟨(R u72 XfW 72),XnF,(R u72 XfW 72),(R u72 XfW 72)⟩,⟨Xfs,(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u80 80),Xfs,Xfs⟩,(R (R (R XtE u31 31) u47 47) u64 64)⟩,⟨⟨(R u72 Xaq 72),XoO,(R u72 Xaq 72),(R u72 Xaq 72)⟩,⟨(R u94 (R (R XgN u78 78) u93 93) 94),(zp true [21,38,61] [] 0 0 (by decide)),(R u94 (R (R XgN u78 78) u93 93) 94),(R u94 (R (R XgN u78 78) u93 93) 94)⟩,⟨Xme,(R (R (zp false [15,20,57] [] 0 0 (by decide)) u16 16) u80 80),Xme,Xme⟩,(zb 35 1 (by decide))⟩,⟨⟨Xmf,(R XoF u78 78),Xmf,Xmf⟩,⟨Xct,XoV,Xct,Xct⟩,⟨Xmg,(R (R Xul u64 64) u128 128),Xmg,Xmg⟩,(zb 59 4 (by decide))⟩,⟨⟨XbY,XpC,XbY,XbY⟩,⟨(R u72 Xmh 72),(zp true [37,47,59] [] 0 0 (by decide)),(R u72 Xmh 72),(R u72 Xmh 72)⟩,XvP,XuP⟩⟩,⟨⟨⟨Xau,(zp true [31,62] [16] 1 0 (by decide)),Xau,Xau⟩,⟨(R XeM u93 93),XoT,(R XeM u93 93),(R XeM u93 93)⟩,⟨Xez,XnS,Xez,Xez⟩,(zb 3 0 (by decide))⟩,⟨⟨(R u72 XeC 72),(R Xqs u78 78),(R u72 XeC 72),(R u72 XeC 72)⟩,⟨XeB,Xrp,XeB,XeB⟩,⟨Xmi,(R (R (R (R (zp false [15,54,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80) u128 128),Xmi,Xmi⟩,(zb 38 5 (by decide))⟩,⟨⟨(R u113 Xhg 113),(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),(R u113 Xhg 113),(R u113 Xhg 113)⟩,⟨(R Xmj u46 46),Xrj,(R Xmj u46 46),(R Xmj u46 46)⟩,⟨Xgu,(zp false [33,51,53] [] 0 0 (by decide)),Xgu,Xgu⟩,Xtm⟩,⟨⟨(R (R XgG u87 87) u93 93),(zp true [14,35,61] [] 0 0 (by decide)),(R (R XgG u87 87) u93 93),(R (R XgG u87 87) u93 93)⟩,⟨(R Xgy u105 105),(zp true [38,55,59] [] 0 0 (by decide)),(R Xgy u105 105),(R Xgy u105 105)⟩,(zl 57 1 [59,61,49,41,25] (by decide)),(zp true [19,59] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨(R (R Xmk u8 8) u12 12),XuH,(R (R Xmk u8 8) u12 12),(R (R Xmk u8 8) u12 12)⟩,⟨(R u94 Xbi 94),XtP,(R u94 Xbi 94),(R u94 Xbi 94)⟩,⟨Xml,(R (R (zp false [9,15,53] [] 0 0 (by decide)) u16 16) u80 80),Xml,Xml⟩,XxK⟩,⟨⟨(R Xmm u105 105),(R XxI u78 78),(R Xmm u105 105),(R Xmm u105 105)⟩,⟨Xmn,(zp true [25,37,47] [] 0 0 (by decide)),Xmn,Xmn⟩,⟨Xev,(R (R (zp false [17,33,63] [] 0 0 (by decide)) u64 64) u128 128),Xev,Xev⟩,Xil⟩,⟨⟨XbQ,(R Xod u78 78),XbQ,XbQ⟩,⟨Xmo,(zp true [35,37,59] [] 0 0 (by decide)),Xmo,Xmo⟩,Xrz,(R XsE u78 78)⟩,⟨⟨(R u94 XeW 94),XtV,(R u94 XeW 94),(R u94 XeW 94)⟩,⟨XeQ,XwS,XeQ,XeQ⟩,(R (R XxY u92 92) u128 128),(zp true [21,47] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨Xmp,XuY,Xmp,Xmp⟩,⟨Xbt,(zp true [19,25,35] [] 0 0 (by decide)),Xbt,Xbt⟩,⟨(R (R (R u45 (R Xbm u41 41) 45) u46 46) u47 47),(R (R (zp false [3,18,63] [] 0 0 (by decide)) u64 64) u128 128),(R (R (R u45 (R Xbm u41 41) 45) u46 46) u47 47),(R (R (R u45 (R Xbm u41 41) 45) u46 46) u47 47)⟩,(R (R (R Xxs u30 30) u46 46) u64 64)⟩,⟨⟨Xav,(zp true [41,61] [16] 1 0 (by decide)),Xav,Xav⟩,⟨(R (R (R u29 Xmq 29) u30 30) u31 31),(zp true [21,35,41] [] 0 0 (by decide)),(R (R (R u29 Xmq 29) u30 30) u31 31),(R (R (R u29 Xmq 29) u30 30) u31 31)⟩,⟨Xmr,(R (R (zp false [15,18,20] [] 0 0 (by decide)) u16 16) u80 80),Xmr,Xmr⟩,Xxi⟩,⟨⟨(R u76 Xms 76),(R XpS u78 78),(R u76 Xms 76),(R u76 Xms 76)⟩,⟨Xmt,XsY,Xmt,Xmt⟩,⟨XfQ,(zp false [20,23,54] [] 0 0 (by decide)),XfQ,XfQ⟩,XxD⟩,⟨⟨Xmu,(zp true [14,21,37] [] 0 0 (by decide)),Xmu,Xmu⟩,⟨Xmv,(zp true [37,38,41] [] 0 0 (by decide)),Xmv,Xmv⟩,XrJ,Xwg⟩⟩,⟨⟨⟨XaS,(zp true [31,41] [16] 1 0 (by decide)),XaS,XaS⟩,⟨(R u72 Xmw 72),XvG,(R u72 Xmw 72),(R u72 Xmw 72)⟩,⟨(R (R (R Xci u46 46) u47 47) u64 64),XrL,(R (R (R Xci u46 46) u47 47) u64 64),(R (R (R Xci u46 46) u47 47) u64 64)⟩,(R u95 (zu 62 1 [60,58,30] (by decide)) 95)⟩,⟨⟨(R u23 XbP 23),(zp true [55,61] [16] 1 0 (by decide)),(R u23 XbP 23),(R u23 XbP 23)⟩,⟨(R u95 (R (R (R XaV u87 87) u91 91) u93 93) 95),(zp true [21,41,61] [] 0 0 (by decide)),(R u95 (R (R (R XaV u87 87) u91 91) u93 93) 95),(R u95 (R (R (R XaV u87 87) u91 91) u93 93) 95)⟩,⟨Xmx,(R (R (zp false [15,24,53] [] 0 0 (by decide)) u16 16) u80 80),Xmx,Xmx⟩,Xoe⟩,⟨⟨(R (R (R Xgf u16 16) u30 30) u46 46),(R (zp true [13,35,47] [] 0 0 (by decide)) u78 78),(R (R (R Xgf u16 16) u30 30) u46 46),(R (R (R Xgf u16 16) u30 30) u46 46)⟩,⟨XhO,XpG,XhO,XhO⟩,⟨Xmy,(zp false [23,51,57] [] 0 0 (by decide)),Xmy,Xmy⟩,Xpc⟩,⟨⟨(R Xhu u92 92),Xqv,(R Xhu u92 92),(R Xhu u92 92)⟩,⟨Xef,(zp true [37,55,62] [] 0 0 (by decide)),Xef,Xef⟩,Xwz,Xqp⟩⟩,⟨⟨⟨Xmz,(zp true [35,41] [32] 0 1 (by decide)),Xmz,Xmz⟩,⟨(R u28 Xfk 28),XpE,(R u28 Xfk 28),(R u28 Xfk 28)⟩,⟨XmA,(R (R XvR u64 64) u128 128),XmA,XmA⟩,XvL⟩,⟨⟨(R u72 XmB 72),(R Xop u78 78),(R u72 XmB 72),(R u72 XmB 72)⟩,⟨Xif,XrX,Xif,Xif⟩,⟨XbH,Xxq,XbH,XbH⟩,(zb 41 3 (by decide))⟩,⟨⟨XhE,(R (zp true [13,38,61] [] 0 0 (by decide)) u78 78),XhE,XhE⟩,⟨XfG,XrR,XfG,XfG⟩,⟨XcX,(zp false [39,51,53] [] 0 0 (by decide)),XcX,XcX⟩,(R Xro u78 78)⟩,⟨⟨Xhc,Xvf,Xhc,Xhc⟩,⟨Xfi,XxX,Xfi,Xfi⟩,(R u43 (R u27 XvY 27) 43),(zp true [19,62] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨(R u72 XaT 72),(zp true [37,61] [16] 1 0 (by decide)),(R u72 XaT 72),(R u72 XaT 72)⟩,⟨(R XbI u92 92),(zp true [21,25,41] [] 0 0 (by decide)),(R XbI u92 92),(R XbI u92 92)⟩,⟨XmC,(R (R XsB u64 64) u128 128),XmC,XmC⟩,XvS⟩,⟨⟨XfC,(R Xti u78 78),XfC,XfC⟩,⟨XmD,XqS,XmD,XmD⟩,⟨XmE,(R (R Xtt u64 64) u128 128),XmE,XmE⟩,XqX⟩,⟨⟨(R (R Xco u87 87) u91 91),(R XoI u78 78),(R (R Xco u87 87) u91 91),(R (R Xco u87 87) u91 91)⟩,⟨(R XmF u111 111),(zp true [35,38,47] [] 0 0 (by decide)),(R XmF u111 111),(R XmF u111 111)⟩,(R Xsj u64 64),(R (zp true [13,55] [16] 1 0 (by decide)) u78 78)⟩,⟨⟨(R u94 XdD 94),XuE,(R u94 XdD 94),(R u94 XdD 94)⟩,⟨Xdw,(zp true [55,59,61] [] 0 0 (by decide)),Xdw,Xdw⟩,(R (R Xvv u92 92) u128 128),(zp true [21,59] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨Xah,Xqy,Xah,Xah⟩,⟨(R u23 XgS 23),Xrx,(R u23 XgS 23),(R u23 XgS 23)⟩,⟨XgK,(R (R (zp false [3,54,63] [] 0 0 (by decide)) u64 64) u128 128),XgK,XgK⟩,(R u94 XsT 94)⟩,⟨⟨XmG,(zp true [47,55] [16] 0 0 (by decide)),XmG,XmG⟩,⟨(R (R u29 XmH 29) u30 30),(zp true [21,35,62] [] 0 0 (by decide)),(R (R u29 XmH 29) u30 30),(R (R u29 XmH 29) u30 30)⟩,⟨Xds,(R (R (zp false [15,18,53] [] 0 0 (by decide)) u16 16) u80 80),Xds,Xds⟩,XxT⟩,⟨⟨(R (R (R u76 XmI 76) u80 80) u92 92),(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),(R (R (R u76 XmI 76) u80 80) u92 92),(R (R (R u76 XmI 76) u80 80) u92 92)⟩,⟨Xdo,Xoo,Xdo,Xdo⟩,⟨XmJ,(R (R (zp false [20,24,63] [] 0 0 (by decide)) u64 64) u128 128),XmJ,XmJ⟩,Xqw⟩,⟨⟨(R u28 XeK 28),Xwl,(R u28 XeK 28),(R u28 XeK 28)⟩,⟨(R u72 Xfa 72),(zp true [37,38,61] [] 0 0 (by decide)),(R u72 Xfa 72),(R u72 Xfa 72)⟩,Xsr,XoL⟩⟩,⟨⟨⟨Xao,Xxd,Xao,Xao⟩,⟨(R XmK u87 87),(zp true [19,35,61] [] 0 0 (by decide)),(R XmK u87 87),(R XmK u87 87)⟩,⟨(R (R XmL u111 111) u128 128),(R (R Xuu u64 64) u128 128),(R (R XmL u111 111) u128 128),(R (R XmL u111 111) u128 128)⟩,XxB⟩,⟨⟨(R u72 XmM 72),XpA,(R u72 XmM 72),(R u72 XmM 72)⟩,⟨(R (R (R (R Xfv u16 16) u30 30) u31 31) u64 64),(zp true [21,47,61] [] 0 0 (by decide)),(R (R (R (R Xfv u16 16) u30 30) u31 31) u64 64),(R (R (R (R Xfv u16 16) u30 30) u31 31) u64 64)⟩,⟨XmN,(R (R (R (R (zp false [15,33,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80) u128 128),XmN,XmN⟩,(zb 37 2 (by decide))⟩,⟨⟨XmO,(R Xrs u78 78),XmO,XmO⟩,⟨XmP,(zp true [31,38,41] [] 0 0 (by decide)),XmP,XmP⟩,⟨Xcr,(R (R Xtc u64 64) u128 128),Xcr,Xcr⟩,Xxb⟩,⟨⟨Xgb,XtN,Xgb,Xgb⟩,⟨(R (R XmQ u41 41) u46 46),(zp true [38,41,47] [] 0 0 (by decide)),(R (R XmQ u41 41) u46 46),(R (R XmQ u41 41) u46 46)⟩,XuB,(zp true [19,37] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨XmR,Xrq,XmR,XmR⟩,⟨(R u28 XfF 28),XnN,(R u28 XfF 28),(R u28 XfF 28)⟩,⟨Xfc,(R (R (zp false [6,15,20] [] 0 0 (by decide)) u16 16) u80 80),Xfc,Xfc⟩,(zb 9 4 (by decide))⟩,⟨⟨(R (R u72 XmS 72) u80 80),(R XoX u78 78),(R (R u72 XmS 72) u80 80),(R (R u72 XmS 72) u80 80)⟩,⟨XmT,XpW,XmT,XmT⟩,⟨Xce,(zp false [17,20,53] [] 0 0 (by decide)),Xce,Xce⟩,(zb 42 1 (by decide))⟩,⟨⟨XmU,(R Xqa u78 78),XmU,XmU⟩,⟨XmV,Xsy,XmV,XmV⟩,⟨(R XmW u87 87),(R (R Xst u64 64) u128 128),(R XmW u87 87),(R XmW u87 87)⟩,(R XwD u78 78)⟩,⟨⟨XmX,(zp true [14,38,59] [] 0 0 (by decide)),XmX,XmX⟩,⟨(R (R u43 (R XfD u41 41) 43) u47 47),XvC,(R (R u43 (R XfD u41 41) 43) u47 47),(R (R u43 (R XfD u41 41) 43) u47 47)⟩,bk107.2.2.2.1.2.2,(zp true [21,31] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨(R u72 XaB 72),Xvr,(R u72 XaB 72),(R u72 XaB 72)⟩,⟨(R u28 (R u27 Xdz 27) 28),(zp true [21,25,61] [] 0 0 (by decide)),(R u28 (R u27 Xdz 27) 28),(R u28 (R u27 Xdz 27) 28)⟩,⟨XmY,XqM,XmY,XmY⟩,(zb 17 5 (by decide))⟩,⟨⟨(R u76 XmZ 76),(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),(R u76 XmZ 76),(R u76 XmZ 76)⟩,⟨Xna,(zp true [25,38,61] [] 0 0 (by decide)),Xna,Xna⟩,⟨Xdh,(R (R Xrt u64 64) u128 128),Xdh,Xdh⟩,XrF⟩,⟨⟨Xnb,Xpu,Xnb,Xnb⟩,⟨Xhf,Xtp,Xhf,Xhf⟩,(zu 55 1 [53,39,23] (by decide)),(R (zp true [13,61] [16] 1 0 (by decide)) u78 78)⟩,⟨⟨(R u23 Xcj 23),Xvo,(R u23 Xcj 23),(R u23 Xcj 23)⟩,⟨Xcc,(R (R (zp false [3,5,15] [] 0 0 (by decide)) u16 16) u80 80),Xcc,Xcc⟩,(R u45 (R u29 Xwc 29) 45),(zp true [21,62] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u65 Xak 65),XvN,(R u65 Xak 65),(R u65 Xak 65)⟩,⟨Xcq,Xpw,Xcq,Xcq⟩,⟨Xnc,(R (R XoY u64 64) u128 128),Xnc,Xnc⟩,(R u94 (zu 61 1 [53,45,29] (by decide)) 94)⟩,⟨⟨(R u72 Xnd 72),(zp true [47,59] [16] 1 0 (by decide)),(R u72 Xnd 72),(R u72 Xnd 72)⟩,⟨(R u94 Xne 94),(zp true [21,37,61] [] 0 0 (by decide)),(R u94 Xne 94),(R u94 Xne 94)⟩,⟨XbZ,(R (R (zp false [15,20,33] [] 0 0 (by decide)) u16 16) u80 80),XbZ,XbZ⟩,(zb 33 3 (by decide))⟩,⟨⟨Xnf,(R Xob u78 78),Xnf,Xnf⟩,⟨XdN,Xwo,XdN,XdN⟩,⟨Xie,(R (R (zp false [20,51,63] [] 0 0 (by decide)) u64 64) u128 128),Xie,Xie⟩,Xbk⟩,⟨⟨Xng,Xun,Xng,Xng⟩,⟨(R u72 XdH 72),XuI,(R u72 XdH 72),(R u72 XdH 72)⟩,XnQ,Xpx⟩⟩,⟨⟨⟨Xas,(zp true [31,59] [16] 1 0 (by decide)),Xas,Xas⟩,⟨(R u29 (R u27 Xnh 27) 29),XtH,(R u29 (R u27 Xnh 27) 29),(R u29 (R u27 Xnh 27) 29)⟩,⟨(R (R (R Xni u80 80) u111 111) u128 128),(zp false [5,20,53] [] 0 0 (by decide)),(R (R (R Xni u80 80) u111 111) u128 128),(R (R (R Xni u80 80) u111 111) u128 128)⟩,Xil⟩,⟨⟨(R u72 Xnj 72),(R XuS u78 78),(R u72 Xnj 72),(R u72 Xnj 72)⟩,⟨(R u49 Xee 49),(zp true [21,55,62] [] 0 0 (by decide)),(R u49 Xee 49),(R u49 Xee 49)⟩,⟨Xdc,(R (R (zp false [15,51,57] [] 0 0 (by decide)) u16 16) u80 80),Xdc,Xdc⟩,(zb 38 1 (by decide))⟩,⟨⟨(R (R Xnk u80 80) u111 111),(R (zp true [13,37,55] [] 0 0 (by decide)) u78 78),(R (R Xnk u80 80) u111 111),(R (R Xnk u80 80) u111 111)⟩,⟨Xfl,(zp true [31,38,61] [] 0 0 (by decide)),Xfl,Xfl⟩,⟨(R u23 XhM 23),(R (R Xre u64 64) u128 128),(R u23 XhM 23),(R u23 XhM 23)⟩,XxM⟩,⟨⟨(R u29 (R u23 Xbg 23) 29),(zp true [14,35,38] [] 0 0 (by decide)),(R u29 (R u23 Xbg 23) 29),(R u29 (R u23 Xbg 23) 29)⟩,⟨Xig,(zp true [38,41,62] [] 0 0 (by decide)),Xig,Xig⟩,Xvk,(zp true [19,47] [32] 0 0 (by decide))⟩⟩,⟨⟨⟨Xnl,(zp true [35,62] [32] 0 1 (by decide)),Xnl,Xnl⟩,⟨(R u94 Xeq 94),(zp true [19,55,62] [] 0 0 (by decide)),(R u94 Xeq 94),(R u94 Xeq 94)⟩,⟨Xnm,(R (R Xpi u64 64) u128 128),Xnm,Xnm⟩,XwZ⟩,⟨⟨Xdp,(R (zp true [13,19,37] [] 0 0 (by decide)) u78 78),Xdp,Xdp⟩,⟨XbU,XxW,XbU,XbU⟩,⟨Xnn,(zp false [17,23,53] [] 0 0 (by decide)),Xnn,Xnn⟩,Xsf⟩,⟨⟨Xdk,(R Xnv u78 78),Xdk,Xdk⟩,⟨(R Xbj u47 47),(zp true [35,37,38] [] 0 0 (by decide)),(R Xbj u47 47),(R Xbj u47 47)⟩,⟨Xdu,(R (R XqD u64 64) u128 128),Xdu,Xdu⟩,(R XuF u78 78)⟩,⟨⟨Xgh,Xtl,Xgh,Xgh⟩,⟨Xga,Xwj,Xga,Xga⟩,Xxo,(zp true [21,37] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Xno,(zp true [38,61] [32] 0 1 (by decide)),Xno,Xno⟩,⟨(R u28 (R u27 XdY 27) 28),Xuy,(R u28 (R u27 XdY 27) 28),(R u28 (R u27 XdY 27) 28)⟩,⟨Xnp,(R (R Xpr u64 64) u128 128),Xnp,Xnp⟩,(zb 21 5 (by decide))⟩,⟨⟨Xbe,(R (zp true [13,21,61] [] 0 0 (by decide)) u78 78),Xbe,Xbe⟩,⟨Xnq,Xuh,Xnq,Xnq⟩,⟨XbN,(R (R (zp false [18,24,63] [] 0 0 (by decide)) u64 64) u128 128),XbN,XbN⟩,(zb 51 1 (by decide))⟩,⟨⟨(R u28 XeE 28),Xxt,(R u28 XeE 28),(R u28 XeE 28)⟩,⟨XhD,(zp true [35,47,55] [] 0 0 (by decide)),XhD,XhD⟩,(R Xqr u128 128),(zp true [14,19] [16] 1 0 (by decide))⟩,⟨⟨(R u23 Xnr 23),Xqg,(R u23 Xnr 23),(R u23 Xnr 23)⟩,⟨Xns,(R (R (zp false [3,15,53] [] 0 0 (by decide)) u16 16) u80 80),Xns,Xns⟩,bk109.2.2.2.1.2.2,(zp true [25,35] [16] 1 0 (by decide))⟩⟩⟩⟩⟩
    exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
