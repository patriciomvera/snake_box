import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s35478 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473695) (lf 738678309751390228) (lf 57349)) (node (lf 8191210140627843072142) (lf 756683904920027152) (lf 1062946276330897456) (lf 8191210140627843072142)) (node (lf 8120639513) (lf 7822347315643144585246) (lf 8120639513) (lf 8120639513)) (node (lf 1663131) (lf 1062972118612672548) (lf 1663131) (lf 1663131))) (node (node (lf 110511187370119) (lf 3539279) (lf 9003074038853966594068) (lf 110511187370119)) (node (lf 57728185999397) (lf 9150539902853831098384) (lf 7674728343549600366652) (lf 57728185999397)) (node (lf 565315) (lf 94566456180780) (lf 565315) (lf 565315)) (node (lf 7449927719) (lf 8707493781512778776584) (lf 7449927719) (lf 7449927719))) (node (node (lf 927828394321764486) (lf 107212584632344) (lf 6272640672762163413028) (lf 927828394321764486)) (node (lf 103915460059277) (lf 8265006119719660945432) (lf 103915460059277) (lf 103915460059277)) (node (lf 15906513093) (lf 8265006136212335362102) (lf 15906513093) (lf 15906513093)) (node (lf 909421) (lf 8781505937789120135176) (lf 909421) (lf 909421))) (node (node (lf 1237015) (lf 123156241842222) (lf 8560081975002093977638) (lf 1237015)) (node (lf 864788446778294416) (lf 113254932627484) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 134704470204565) (lf 122604673761288) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056427) (lf 7010555458514021908492) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1597587) (lf 3195179) (lf 6936714443421567451156) (lf 1597587)) (node (lf 1008911880453030032) (lf 711647909854298128) (lf 8707908134668730171440) (lf 1008911880453030032)) (node (lf 35738222026797) (lf 819747494782418984) (lf 35738222026797) (lf 35738222026797)) (node (lf 123709958062288) (lf 1071979318270083114) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 1006739467) (lf 3375457) (lf 91270202982438) (lf 1006739467)) (node (lf 792726454291169416) (lf 6346391613663047041048) (lf 9003083092232709718120) (lf 792726454291169416)) (node (lf 98531217785703672605851654) (lf 954857687458938924) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500509225) (lf 792721504474628104) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10035389090457605734408) (lf 92369915805724) (lf 8707628904894762926116) (lf 10035389090457605734408)) (node (lf 8707709976289488437388) (lf 774706000279355420) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100949364644900102929432590) (lf 1008916274136809530) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7047094321) (lf 6272559594774731063308) (lf 7047094321) (lf 7047094321))) (node (node (lf 1253401) (lf 109964249595962) (lf 792726996664057898) (lf 1253401)) (node (lf 4094058517) (lf 1008922871206674460) (lf 4094058517) (lf 4094058517)) (node (lf 2023641) (lf 116009215311886) (lf 2023641) (lf 2023641)) (node (lf 1040481) (lf 1071933684510556172) (lf 1040481) (lf 1040481)))) (node (node (node (lf 10000375941) (lf 3424567) (lf 792714902036152340) (lf 10000375941)) (node (lf 8412490009117514285188) (lf 9150359758868735950864) (lf 8707709977384637136946) (lf 8412490009117514285188)) (node (lf 35738356211743) (lf 954855485616898088) (lf 35738356211743) (lf 35738356211743)) (node (lf 1892515) (lf 1099000916437008432) (lf 1892515) (lf 1892515))) (node (node (lf 15944059559941) (lf 3195253) (lf 846773497706807344) (lf 15944059559941)) (node (lf 1417261) (lf 774702701878804504) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485861384) (lf 123151745237038) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449960491) (lf 6936723444023752441864) (lf 7449960491) (lf 7449960491))) (node (node (lf 114910844559501) (lf 774706001822973982) (lf 7674647265562168016932) (lf 114910844559501)) (node (lf 34637770711055) (lf 900812289282998300) (lf 34637770711055) (lf 34637770711055)) (node (lf 6510223439) (lf 9150485886046581620800) (lf 6510223439) (lf 6510223439)) (node (lf 16712114389) (lf 1044923083876270092) (lf 16712114389) (lf 16712114389))) (node (node (lf 972865490711134356) (lf 1008913531800387648) (lf 846770192461004842) (lf 972865490711134356)) (node (lf 11363716799950966112276) (lf 6715389548831227346974) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 5973385241) (lf 116008409301012) (lf 5973385241) (lf 5973385241)) (node (lf 3547567) (lf 8781713105571002810380) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208351879) (lf 3195205) (lf 1044916484390191124) (lf 11208351879)) (node (lf 1035927981061849222) (lf 864770297587777552) (lf 1071960072789655608) (lf 1035927981061849222)) (node (lf 105565935550622) (lf 900814488306303020) (lf 105565935550622) (lf 105565935550622)) (node (lf 7852564517) (lf 1062972120223285308) (lf 7852564517) (lf 7852564517))) (node (node (lf 43433863553039) (lf 3539327) (lf 134151156957240) (lf 43433863553039)) (node (lf 59926672416781) (lf 1116976278525034520) (lf 59926672416781) (lf 59926672416781)) (node (lf 8560262138234951729288) (lf 1008922871206674478) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1941733) (lf 6936777487219280986120) (lf 1941733) (lf 1941733))) (node (node (lf 12013756563) (lf 1008900880973791267) (lf 8781496945983028166692) (lf 12013756563)) (node (lf 26941055115281) (lf 3892690972) (lf 26941055115281) (lf 26941055115281)) (node (lf 123709085524113) (lf 1008916276150272072) (lf 123709085524113) (lf 123709085524113)) (node (lf 8121131113) (lf 6936723446222775697420) (lf 8121131113) (lf 8121131113))) (node (node (lf 10478164998020038606860) (lf 116561319805012) (lf 8707746001783609655338) (lf 10478164998020038606860)) (node (lf 1107989974220161190) (lf 8264961087021922041886) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16711884953) (lf 1004393987374891044) (lf 16711884953) (lf 16711884953)) (node (lf 3391763) (lf 792711603501269006) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 1138821) (lf 3195173) (lf 87970862792724) (lf 1138821)) (node (lf 123705863954585) (lf 79168729743376) (lf 7674692308155511570480) (lf 123705863954585)) (node (lf 34638710399027) (lf 9150593953745941037086) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510321693) (lf 1099000915631702052) (lf 6510321693) (lf 6510321693))) (node (node (lf 92919001325701) (lf 3473749) (lf 792723705108496420) (lf 92919001325701)) (node (lf 57727649128457) (lf 1116971880881782800) (lf 8707800054874742849596) (lf 57727649128457)) (node (lf 1663171) (lf 8265006130714777223212) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 7010402333927667777544) (lf 15638257863) (lf 15638257863))) (node (node (lf 26939175854093) (lf 878307490654584856) (lf 7010510435711887654948) (lf 26939175854093)) (node (lf 97318390243469) (lf 9150485864056349065240) (lf 97318390243469) (lf 97318390243469)) (node (lf 129756332376260) (lf 8265096208204882935862) (lf 129756332376260) (lf 129756332376260)) (node (lf 7449944145) (lf 8781587002582412951560) (lf 7449944145) (lf 7449944145))) (node (node (lf 3691192343) (lf 10939777070) (lf 846767993437749286) (lf 3691192343)) (node (lf 32439284424723) (lf 8456192028) (lf 32439284424723) (lf 32439284424723)) (node (lf 9002984002601856041108) (lf 1004384090159480844) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443613373) (lf 8707655913298387664908) (lf 16443613373) (lf 16443613373)))) (node (node (node (lf 1409359877) (lf 3457325) (lf 8781388850795878055956) (lf 1409359877)) (node (lf 417827) (lf 711647914417700880) (lf 9003074054247129382960) (lf 417827)) (node (lf 33539064438813) (lf 927833887449923624) (lf 33539064438813) (lf 33539064438813)) (node (lf 1013431976446263456) (lf 116010288349232) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 9597722763) (lf 3539297) (lf 1062940782262845478) (lf 9597722763)) (node (lf 1044931881915957384) (lf 7822131139562495524888) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 15503843527) (lf 100059450884142) (lf 15503843527) (lf 15503843527)) (node (lf 128108608430249) (lf 1071944681372106760) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 114908697059469) (lf 107214597963804) (lf 792723698129174564) (lf 114908697059469)) (node (lf 61026184060971) (lf 864777994168942620) (lf 61026184060971) (lf 61026184060971)) (node (lf 131405666967751) (lf 1008919572671742010) (lf 131405666967751) (lf 131405666967751)) (node (lf 16443662515) (lf 6936642381429482881036) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330573011789929414664) (lf 123158389325882) (lf 7674638261661448142890) (lf 10330573011789929414664)) (node (lf 7852154901) (lf 123153758814236) (lf 7852154901) (lf 7852154901)) (node (lf 1728663) (lf 122605076414478) (lf 1728663) (lf 1728663)) (node (lf 991297) (lf 7674692288364302270476) (lf 991297) (lf 991297)))) (node (node (node (lf 13221666949) (lf 3359035) (lf 8781442893991406600212) (lf 13221666949)) (node (lf 30239724216359) (lf 864770297587679248) (lf 8560145031993947045938) (lf 30239724216359)) (node (lf 69823350956063) (lf 7822284270745919422504) (lf 69823350956063) (lf 69823350956063)) (node (lf 1990851) (lf 1062965522482430002) (lf 1990851) (lf 1990851))) (node (node (lf 9887652997285959254020) (lf 3449251) (lf 97867272749106) (lf 9887652997285959254020)) (node (lf 59926672416811) (lf 7379472332187444281368) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912455614601) (lf 954868679756480558) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906726059) (lf 6494019600652427411464) (lf 15906726059) (lf 15906726059))) (node (node (lf 114910844690577) (lf 864780749256523806) (lf 846766893926121508) (lf 114910844690577)) (node (lf 91276186993368266130636814) (lf 92367432777756) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 53331750363153) (lf 9150512907644345892928) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023543) (lf 6272631652368769122316) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 105564056043584) (lf 1098971775351849002) (lf 1269787)) (node (lf 34638441930803) (lf 8264916051025648255006) (lf 34638441930803) (lf 34638441930803)) (node (lf 8120901705) (lf 116009483894820) (lf 8120901705) (lf 8120901705)) (node (lf 3326217) (lf 765699907113009166) (lf 3326217) (lf 3326217)))) (node (node (node (lf 22541666230281) (lf 3342661) (lf 7010609506107596963860) (lf 22541666230281)) (node (lf 22542605918217) (lf 1008885487811117072) (lf 1062953972912341048) (lf 22542605918217)) (node (lf 12819284126) (lf 94566456082476) (lf 12819284126) (lf 12819284126)) (node (lf 15638241477) (lf 1071979319612260414) (lf 15638241477) (lf 15638241477))) (node (node (lf 81605370723237347941498886) (lf 107212047613968) (lf 1062952876890751036) (lf 81605370723237347941498886)) (node (lf 59927477723149) (lf 7822239225953552613400) (lf 59927477723149) (lf 59927477723149)) (node (lf 1695947) (lf 123153758814254) (lf 1695947) (lf 1695947)) (node (lf 8523735147) (lf 855758700152291336) (lf 8523735147) (lf 8523735147))) (node (node (lf 1946361877) (lf 94568939765804) (lf 9002866882067200196644) (lf 1946361877)) (node (lf 3288670225) (lf 116553870065692) (lf 3288670225) (lf 3288670225)) (node (lf 1745107) (lf 954876379156611150) (lf 1745107) (lf 1745107)) (node (lf 113643491687329514818043960) (lf 765688906225369100) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10551960965571011592206) (lf 684626310076760080) (lf 9003074050948594499626) (lf 10551960965571011592206)) (node (lf 9076653868811560468630) (lf 954849988058759198) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680011) (lf 1004399484933111844) (lf 680011) (lf 680011)) (node (lf 3473689) (lf 7010564466812788293646) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1138823) (lf 3326245) (lf 1044923084413141012) (lf 1138823)) (node (lf 106113677861009) (lf 954842291477118992) (lf 9002857881465015205936) (lf 106113677861009)) (node (lf 67624193450027) (lf 774711498777133096) (lf 67624193450027) (lf 67624193450027)) (node (lf 1040479) (lf 950362886608748582) (lf 1040479) (lf 1040479))) (node (node (lf 110512261243017) (lf 3424599) (lf 855774099891798052) (lf 110512261243017)) (node (lf 128104447402149) (lf 83565970948120) (lf 9003056046445689634876) (lf 128104447402149)) (node (lf 11953940565910645915652) (lf 8265042159511796252716) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911015) (lf 6567707497755597504520) (lf 16040911015) (lf 16040911015))) (node (node (lf 44533509398543) (lf 1008895936929988632) (lf 8781397866791225835556) (lf 44533509398543)) (node (lf 130304007577741) (lf 927825094578389016) (lf 130304007577741) (lf 130304007577741)) (node (lf 129755929673868) (lf 1116992771602710582) (lf 129755929673868) (lf 129755929673868)) (node (lf 7449747505) (lf 6272532573176966791180) (lf 7449747505) (lf 7449747505))) (node (node (lf 10268893319) (lf 878307492667850806) (lf 1062940778772758566) (lf 10268893319)) (node (lf 1089971177395601554) (lf 1008911876090232860) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 729111) (lf 116007872430092) (lf 729111) (lf 729111)) (node (lf 137455329968316) (lf 7010564465713276665868) (lf 137455329968316) (lf 137455329968316)))) (node (node (node (lf 2483134469) (lf 3211569) (lf 6494019607249497178132) (lf 2483134469)) (node (lf 1466531) (lf 9150341744470226436112) (lf 1044932977064607794) (lf 1466531)) (node (lf 12953559213) (lf 92367432826920) (lf 12953559213) (lf 12953559213)) (node (lf 1892581) (lf 950363986791481392) (lf 1892581) (lf 1892581))) (node (node (lf 10403045515) (lf 3211625) (lf 846770199171924010) (lf 10403045515)) (node (lf 90068884478223274941366282) (lf 756688303369289752) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1646665) (lf 954863182198259758) (lf 1646665) (lf 1646665)) (node (lf 136904835670185) (lf 738665109437841416) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 97317584773263) (lf 107215269134364) (lf 7674638258362913259556) (lf 97317584773263)) (node (lf 61027123601455) (lf 1008893184392282140) (lf 61027123601455) (lf 61027123601455)) (node (lf 8781650092566125297862) (lf 1117009263874179130) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007157) (lf 738678309214519308) (lf 2007157) (lf 2007157))) (node (node (lf 10330573028832560971784) (lf 13087260730) (lf 9002803834970951778346) (lf 10330573028832560971784)) (node (lf 3825508373) (lf 6715371534432717832222) (lf 3825508373) (lf 3825508373)) (node (lf 2023623) (lf 1071979316391034894) (lf 2023623) (lf 2023623)) (node (lf 3187075) (lf 9002857861673805905932) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617319431) (lf 3522875) (lf 7010564470111323176980) (lf 2617319431)) (node (lf 88859811120682653817520134) (lf 1116971880478523408) (lf 8707908135768241799218) (lf 88859811120682653817520134)) (node (lf 34638576082975) (lf 8265096200508301541416) (lf 34638576082975) (lf 34638576082975)) (node (lf 1876069) (lf 116011093688376) (lf 1876069) (lf 1876069))) (node (node (lf 9731940485) (lf 3219847) (lf 1044932980823097394) (lf 9731940485)) (node (lf 33538124898317) (lf 9150359763266782461976) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912455598217) (lf 954873077803057198) (lf 114912455598217) (lf 114912455598217)) (node (lf 16846250155) (lf 792708304966385672) (lf 16846250155) (lf 16846250155))) (node (node (lf 7674638256168252850312) (lf 954870333990141982) (lf 1062939679261130788) (lf 7674638256168252850312)) (node (lf 1450033) (lf 864785690750451740) (lf 1450033) (lf 1450033)) (node (lf 15101206735) (lf 954868682575216704) (lf 15101206735) (lf 15101206735)) (node (lf 16712130803) (lf 6936714439023520940044) (lf 16712130803) (lf 16712130803))) (node (node (lf 3959676955) (lf 109964250038344) (lf 8560136020396645777450) (lf 3959676955)) (node (lf 65424767508519) (lf 86865311285278) (lf 65424767508519) (lf 65424767508519)) (node (lf 14564368585) (lf 116010289201200) (lf 14564368585) (lf 14564368585)) (node (lf 3293453) (lf 6125057700878335901710) (lf 3293453) (lf 3293453)))) (node (node (node (lf 79790579942186610048679940) (lf 3424585) (lf 9002857866071852417044) (lf 79790579942186610048679940)) (node (lf 57727649128487) (lf 7600923328666862616592) (lf 1071986461069115448) (lf 57727649128487)) (node (lf 106115691421873) (lf 8264961094718503436332) (lf 106115691421873) (lf 106115691421873)) (node (lf 15906676901) (lf 1099009165928333422) (lf 15906676901) (lf 15906676901))) (node (node (lf 87420906365063) (lf 864780748316999696) (lf 1062957274937262148) (lf 87420906365063)) (node (lf 90673421238057828838834188) (lf 864774695634288664) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13893197963) (lf 927841584031416374) (lf 13893197963) (lf 13893197963)) (node (lf 7449731119) (lf 1098953083654176776) (lf 7449731119) (lf 7449731119))) (node (node (lf 117108257235091) (lf 13086703662) (lf 8781713118765142343716) (lf 117108257235091)) (node (lf 97318390276241) (lf 100059450884124) (lf 97318390276241) (lf 97318390276241)) (node (lf 1744981) (lf 1008922873220038740) (lf 1744981) (lf 1744981)) (node (lf 136905708437736) (lf 7674611223571009454092) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 86441664369572064459407374) (lf 6715299469142098378768) (lf 8560090987698906873904) (lf 86441664369572064459407374)) (node (lf 8120639543) (lf 7379562407478526738462) (lf 8120639543) (lf 8120639543)) (node (lf 1007643) (lf 122606552809508) (lf 1007643) (lf 1007643)) (node (lf 3391773) (lf 7674692289463813898254) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204363) (lf 3260711) (lf 6272631656766815633428) (lf 1204363)) (node (lf 864779649745617040) (lf 6198817656675055681552) (lf 8707746005082144538672) (lf 864779649745617040)) (node (lf 94905178124558541550600218) (lf 7822194198753371848744) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1826975) (lf 1004400584847409194) (lf 1826975) (lf 1826975))) (node (node (lf 7379454317793297612932) (lf 3391835) (lf 1062939682751217700) (lf 7379454317793297612932)) (node (lf 97318121808009) (lf 1008889885857382424) (lf 8781713133058793504830) (lf 97318121808009)) (node (lf 14295801989) (lf 9150512896649229615148) (lf 14295801989) (lf 14295801989)) (node (lf 1908841) (lf 8559955857719852957704) (lf 1908841) (lf 1908841))) (node (node (lf 44533509398537) (lf 89620399243288) (lf 6936741473815424745508) (lf 44533509398537)) (node (lf 6936768500368374268044) (lf 9150593950447406153752) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 61028197556239) (lf 1008911876090232890) (lf 61028197556239) (lf 61028197556239)) (node (lf 893009) (lf 8707502790911056789516) (lf 893009) (lf 893009))) (node (node (lf 10671546503) (lf 100066497904694) (lf 8707709970787567370278) (lf 10671546503)) (node (lf 3825623077) (lf 109959619084316) (lf 3825623077) (lf 3825623077)) (node (lf 103367511432038938879508502) (lf 950363984375562252) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 115457101795695841518534718) (lf 9002812825677532119052) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 9463472261) (lf 3506485) (lf 7010528441314304147476) (lf 9463472261)) (node (lf 95119098552453) (lf 774698304637599760) (lf 7010609522600271380530) (lf 95119098552453)) (node (lf 35738356244527) (lf 9150404808059149271080) (lf 35738356244527) (lf 35738356244527)) (node (lf 1876131) (lf 1062972119417978928) (lf 1876131) (lf 1876131))) (node (node (lf 13624500363) (lf 3244397) (lf 1062942981286101034) (lf 13624500363)) (node (lf 128654404575394) (lf 7822176175558769311768) (lf 128654404575394) (lf 128654404575394)) (node (lf 57729796874249) (lf 105557411708974) (lf 57729796874249) (lf 57729796874249)) (node (lf 1117020816129196200) (lf 8707601867903835865096) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 97316510998665) (lf 136352529055772) (lf 9002803831672416895012) (lf 97316510998665)) (node (lf 61026049810471) (lf 92362064068636) (lf 61026049810471) (lf 61026049810471)) (node (lf 1712209) (lf 136347898544186) (lf 1712209) (lf 1712209)) (node (lf 16712114419) (lf 87970325921804) (lf 16712114419) (lf 16712114419))) (node (node (lf 119307817394325) (lf 927848738507571264) (lf 7231925411090868355114) (lf 119307817394325)) (node (lf 7852236837) (lf 8264898036627138740254) (lf 7852236837) (lf 7852236837)) (node (lf 1777753) (lf 1004392886789505044) (lf 1777753) (lf 1777753)) (node (lf 3293443) (lf 8781505939988143390732) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9597689991) (lf 3440961) (lf 9002812830075578630164) (lf 9597689991)) (node (lf 819747502366670982) (lf 7822239221555506102288) (lf 855787287454646328) (lf 819747502366670982)) (node (lf 69823216672815) (lf 1008898683964227624) (lf 69823216672815) (lf 69823216672815)) (node (lf 7852630117) (lf 134155384815672) (lf 7852630117) (lf 7852630117))) (node (node (lf 1171471) (lf 3408255) (lf 104464342564920) (lf 1171471)) (node (lf 26941055082509) (lf 900803493190025240) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107668971721) (lf 954876376337989678) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315693613) (lf 8560081958509419560968) (lf 7315693613) (lf 7315693613))) (node (node (lf 10134659219) (lf 107212987940894) (lf 7231970443788607258660) (lf 10134659219)) (node (lf 26941189333009) (lf 1008900880973791260) (lf 26941189333009) (lf 26941189333009)) (node (lf 123709085573265) (lf 7822347338732888768584) (lf 123709085573265) (lf 123709085573265)) (node (lf 16577781943) (lf 8560027917512914272268) (lf 16577781943) (lf 16577781943))) (node (node (lf 33537050976269) (lf 113262784921678) (lf 8560145027595900534826) (lf 33537050976269)) (node (lf 105015642841255) (lf 86869874688030) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711950553) (lf 116011094507580) (lf 16711950553) (lf 16711950553)) (node (lf 3408145) (lf 8781388847497343172622) (lf 3408145) (lf 3408145)))) (node (node (node (lf 79791760605869320014209030) (lf 3359055) (lf 8781532965983954173972) (lf 79791760605869320014209030)) (node (lf 31339370061861) (lf 864770301748576272) (lf 8560145037491505184828) (lf 31339370061861)) (node (lf 106115624304816) (lf 900814488306401324) (lf 106115624304816) (lf 106115624304816)) (node (lf 9003074085041038983332) (lf 6272523563778688778248) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 711647915559436422) (lf 107212048416784) (lf 1071984265401319528) (lf 711647915559436422)) (node (lf 130304007577771) (lf 83571339903000) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027415693) (lf 100064014319670) (lf 14027415693) (lf 14027415693)) (node (lf 131407344877774) (lf 8560136001704948105224) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 116558434312338) (lf 113260637044782) (lf 792724797640802342) (lf 116558434312338)) (node (lf 105564995944616) (lf 1116992771199516700) (lf 105564995944616) (lf 105564995944616)) (node (lf 102762974726248130400632852) (lf 1004380791356112904) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905574121688) (lf 9002776796880513089548) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 105014166282383) (lf 8264825971336519286800) (lf 846773490995888176) (lf 105014166282383)) (node (lf 4362543145) (lf 864777998329970718) (lf 4362543145) (lf 4362543145)) (node (lf 1728715) (lf 1004407181514620964) (lf 1728715) (lf 1728715)) (node (lf 3522845) (lf 8707718964792682594318) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 90119) (lf 3490079) (lf 765699907515662356) (lf 90119)) (node (lf 8191210140077751713934) (lf 774698303697944592) (lf 1071953475719856176) (lf 8191210140077751713934)) (node (lf 35737953443865) (lf 8265096195010743402526) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056347) (lf 1071972720797663268) (lf 2056347) (lf 2056347))) (node (node (lf 110512261111943) (lf 3375445) (lf 9003083046053221351444) (lf 110512261111943)) (node (lf 57727112224777) (lf 954842294296150032) (lf 8560172059089269456956) (lf 57727112224777)) (node (lf 581699) (lf 7379562415175108132908) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 720654014831771656) (lf 6912794663) (lf 6912794663))) (node (node (lf 927828394254614662) (lf 878301993096364056) (lf 6494001601647080685604) (lf 927828394254614662)) (node (lf 130304812884139) (lf 9150449835259330035736) (lf 130304812884139) (lf 130304812884139)) (node (lf 14027366541) (lf 864791192469504054) (lf 14027366541) (lf 14027366541)) (node (lf 7449976913) (lf 7674728314962298044424) (lf 7449976913) (lf 7449976913))) (node (node (lf 1677910035) (lf 123158389325870) (lf 801731996895559718) (lf 1677910035)) (node (lf 1466419) (lf 116553870163996) (lf 1466419) (lf 1466419)) (node (lf 1098997070630109380) (lf 950373879711924232) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16846332141) (lf 7231916387398939181068) (lf 16846332141) (lf 16846332141)))) (node (node (node (lf 7158066364012550996100) (lf 3244331) (lf 7010501419716539875348) (lf 7158066364012550996100)) (node (lf 303139) (lf 7084261372214724771856) (lf 8781695110963702595632) (lf 303139)) (node (lf 35738222026781) (lf 92362869424168) (lf 35738222026781) (lf 35738222026781)) (node (lf 1013431976446263456) (lf 1099000916034355242) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 2885787659) (lf 3408225) (lf 846768000148668454) (lf 2885787659)) (node (lf 1044931881915957412) (lf 6715326495137909162008) (lf 9003083094431732973676) (lf 1044931881915957412)) (node (lf 13893181639) (lf 9150593961442522431532) (lf 13893181639) (lf 13893181639)) (node (lf 108807751456828358694338600) (lf 846764700003172360) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 79724190736521) (lf 10939121692) (lf 8781415881189735350308) (lf 79724190736521)) (node (lf 26941189349415) (lf 86864505847836) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364644899552838074382) (lf 1117002666804314170) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 663601) (lf 6493920523659648335884) (lf 663601) (lf 663601))) (node (node (lf 31337759301641) (lf 113262784528442) (lf 6936768498711723900970) (lf 31337759301641)) (node (lf 7852236851) (lf 1117009263874179100) (lf 7852236851) (lf 7852236851)) (node (lf 1777815) (lf 1004392886386851854) (lf 1777815) (lf 1777815)) (node (lf 1040449) (lf 1098955282677432332) (lf 1040449) (lf 1040449)))) (node (node (node (lf 11074117765) (lf 3506487) (lf 6936768486617095995412) (lf 11074117765)) (node (lf 1026913085091496068) (lf 774698309201002512) (lf 8781496953679609561138) (lf 1026913085091496068)) (node (lf 69823350956087) (lf 1008898681950650408) (lf 69823350956087) (lf 69823350956087)) (node (lf 1990891) (lf 116010422566962) (lf 1990891) (lf 1990891))) (node (node (lf 24740957921293) (lf 3252619) (lf 1044931881311469616) (lf 24740957921293)) (node (lf 26941055131685) (lf 6715389545532692463640) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455614661) (lf 136347495383086) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040960235) (lf 7674593206973476683784) (lf 16040960235) (lf 16040960235))) (node (node (lf 97317584773257) (lf 819744752982736926) (lf 8707664933691781955620) (lf 97317584773257)) (node (lf 61027123585063) (lf 954855485616750620) (lf 61027123585063) (lf 61027123585063)) (node (lf 53331750412305) (lf 900825487046672448) (lf 53331750412305) (lf 53331750412305)) (node (lf 136905641205973) (lf 1062937482385784844) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 972861642219094152) (lf 1116998271643877440) (lf 855777391849963562) (lf 972861642219094152)) (node (lf 11363716799950563344404) (lf 774706001218994206) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 6510288969) (lf 122605479067668) (lf 6510288969) (lf 6510288969)) (node (lf 3178761) (lf 9003074034455920082956) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208417415) (lf 3227973) (lf 1062930883168108564) (lf 11208417415)) (node (lf 1384489) (lf 900799095143612432) (lf 1098981670956531768) (lf 1384489)) (node (lf 12886466742) (lf 927836086473179180) (lf 12886466742) (lf 12886466742)) (node (lf 6778560549) (lf 1071979319478042684) (lf 6778560549) (lf 6778560549))) (node (node (lf 43433863667727) (lf 3342721) (lf 882808891795603516) (lf 43433863667727)) (node (lf 33538124849165) (lf 83571339804696) (lf 33538124849165) (lf 33538124849165)) (node (lf 8560262142083443769480) (lf 1117009263874179118) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906676909) (lf 7010564463514253410312) (lf 15906676909) (lf 15906676909))) (node (node (lf 7748434236364146507923) (lf 1008900885470511148) (lf 9002857874867945439268) (lf 7748434236364146507923)) (node (lf 3288703017) (lf 105557411610652) (lf 3288703017) (lf 3288703017)) (node (lf 1008921229322158224) (lf 1117002667207360584) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8121131065) (lf 7674593209172499939340) (lf 8121131065) (lf 8121131065))) (node (node (lf 85837127663780156267462668) (lf 1117015865977405536) (lf 8707908131370195288106) (lf 85837127663780156267462668)) (node (lf 1107989974220161174) (lf 9150404802561591132190) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 761931) (lf 950352990869733412) (lf 761931) (lf 761931)) (node (lf 3375385) (lf 6936768483318561112078) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 846764700808478740) (lf 1204357)) (node (lf 106113677910161) (lf 864770297587531792) (lf 8560136023695180660784) (lf 106113677910161)) (node (lf 34638710399019) (lf 1008893186406088734) (lf 34638710399019) (lf 34638710399019)) (node (lf 6241820701) (lf 1004396186532397094) (lf 6241820701) (lf 6241820701))) (node (node (lf 92919001391241) (lf 3490133) (lf 801730904363253796) (lf 92919001391241)) (node (lf 57728185999369) (lf 711652306021744664) (lf 8781587031169715273788) (lf 57728185999369)) (node (lf 1613893) (lf 9150449846254446313516) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 7674485120582419595272) (lf 15638257831) (lf 15638257831))) (node (node (lf 44531361898509) (lf 900827138058944536) (lf 7674593222366639472676) (lf 44531361898509)) (node (lf 130304007577765) (lf 900803496814116888) (lf 130304007577765) (lf 130304007577765)) (node (lf 114362766885004) (lf 954863185017077814) (lf 114362766885004) (lf 114362766885004)) (node (lf 7449944113) (lf 9002947931467330224136) (lf 7449944113) (lf 7449944113))) (node (node (lf 3691241495) (lf 13087260718) (lf 855775192826708006) (lf 3691241495)) (node (lf 63225878470707) (lf 900825483422728220) (lf 63225878470707) (lf 63225878470707)) (node (lf 1098995421161226388) (lf 950349690724188172) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16779215084) (lf 9002803818478277361676) (lf 16779215084) (lf 16779215084)))) (node (node (node (lf 2483101701) (lf 3506477) (lf 9002749779680795328532) (lf 2483101701)) (node (lf 1351843) (lf 756683905322778640) (lf 846774590507515954) (lf 1351843)) (node (lf 4362575901) (lf 954855485616799784) (lf 4362575901) (lf 4362575901)) (node (lf 876647) (lf 122607358115888) (lf 876647) (lf 876647))) (node (node (lf 10403029131) (lf 3162467) (lf 792727003643379754) (lf 10403029131)) (node (lf 1044931881915941000) (lf 9150296712871999160344) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 13893165191) (lf 864791188308672558) (lf 13893165191) (lf 13893165191)) (node (lf 136904835899593) (lf 6125057697579801018376) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 88520417992841) (lf 10939219996) (lf 6936768495413189017636) (lf 88520417992841)) (node (lf 26941189316623) (lf 900806791724777500) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405666967695) (lf 1117005965339246650) (lf 131405666967695) (lf 131405666967695)) (node (lf 16577880243) (lf 7010429357724455305228) (lf 16577880243) (lf 16577880243))) (node (node (lf 10330573028832560988180) (lf 136352529055802) (lf 8560081977201117233194) (lf 10330573028832560988180)) (node (lf 4094107685) (lf 136347898544156) (lf 4094107685) (lf 4094107685)) (node (lf 1827015) (lf 950362884998135822) (lf 1827015) (lf 1827015)) (node (lf 794689) (lf 8560136003903971360780) (lf 794689) (lf 794689)))) (node (node (node (lf 13221798021) (lf 3391803) (lf 9002803822876323872788) (lf 13221798021)) (node (lf 88858040197222780681601030) (lf 900799095143514128) (lf 8707718984583891894322) (lf 88858040197222780681601030)) (node (lf 34638576148527) (lf 8265006128515753967656) (lf 34638576148527) (lf 34638576148527)) (node (lf 1990819) (lf 1062972119552196658) (lf 1990819) (lf 1990819))) (node (node (lf 9731940491) (lf 3473785) (lf 846774597218435122) (lf 9731940491)) (node (lf 33538124898341) (lf 7600833261072361553944) (lf 33538124898341) (lf 33538124898341)) (node (lf 128106595147913) (lf 1008911876090232878) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846282987) (lf 6567806576947399835656) (lf 16846282987) (lf 16846282987))) (node (node (lf 6493974569610265067656) (lf 878307491057238046) (lf 855774093315080228) (lf 6493974569610265067656)) (node (lf 91277957943850287122169894) (lf 94561087356956) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5436416017) (lf 927847084810944576) (lf 5436416017) (lf 5436416017)) (node (lf 8523817079) (lf 6493992581253686394892) (lf 8523817079) (lf 8523817079))) (node (node (lf 2080612379) (lf 105561572532288) (lf 7010609518202224869418) (lf 2080612379)) (node (lf 31339772796967) (lf 9150359766565317345310) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973286937) (lf 122606553661476) (lf 5973286937) (lf 5973286937)) (node (lf 3178765) (lf 792721504877281294) (lf 3178765) (lf 3178765)))) (node (node (node (lf 40133852274697) (lf 3227975) (lf 8560136008302017871892) (lf 40133852274697)) (node (lf 57727112241189) (lf 1116971880478621712) (lf 1071961172301299768) (lf 57727112241189)) (node (lf 1581121) (lf 7084369473998944649260) (lf 1581121) (lf 1581121)) (node (lf 15638241445) (lf 1099000917376532542) (lf 15638241445) (lf 15638241445))) (node (node (lf 81605370723245044522893318) (lf 878288798419763216) (lf 1071960076145508412) (lf 81605370723245044522893318)) (node (lf 90671650296583557193433100) (lf 8264961083723387158552) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1925323) (lf 136347898544174) (lf 1925323) (lf 1925323)) (node (lf 8523735143) (lf 936823494652919816) (lf 8523735143) (lf 8523735143))) (node (node (lf 46731190542357) (lf 107213927465004) (lf 9002947946860493013028) (lf 46731190542357)) (node (lf 4362477585) (lf 123151745138716) (lf 4362477585) (lf 4362477585)) (node (lf 1728707) (lf 1008919574685155406) (lf 1728707) (lf 1728707)) (node (lf 136905775554793) (lf 6936741460621285212172) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10551960982613777399830) (lf 5829855753602429288464) (lf 801737494453698608) (lf 10551960982613777399830)) (node (lf 4362543159) (lf 1008893184392511518) (lf 4362543159) (lf 4362543159)) (node (lf 679963) (lf 950357388916310052) (lf 679963) (lf 679963)) (node (lf 3490073) (lf 846754799298215950) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1204359) (lf 3162407) (lf 1062937482922655764) (lf 1204359)) (node (lf 123705863905425) (lf 1008885487810871312) (lf 8560145030894435418160) (lf 123705863905425)) (node (lf 94902964506261946789871642) (lf 7084324435803647606824) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778271) (lf 1004407181648838694) (lf 778271) (lf 778271))) (node (node (lf 6198790635083801870468) (lf 3473751) (lf 882795697656070180) (lf 6198790635083801870468)) (node (lf 97318121824393) (lf 819738698689249304) (lf 8781713131959281877052) (lf 97318121824393)) (node (lf 14295834821) (lf 9150485875051465343020) (lf 14295834821) (lf 14295834821)) (node (lf 16577781927) (lf 666607515399782408) (lf 16577781927) (lf 16577781927))) (node (node (lf 26939175837705) (lf 1008913529116033048) (lf 6494019616045590200356) (lf 26939175837705)) (node (lf 103915460010125) (lf 8265096191712208519192) (lf 103915460010125) (lf 103915460010125)) (node (lf 129756332327052) (lf 900825483422728250) (lf 129756332327052) (lf 129756332327052)) (node (lf 893033) (lf 6493893502061884063756) (lf 893033) (lf 893033))) (node (node (lf 12282175639) (lf 927848737836482614) (lf 7010609516003201613862) (lf 12282175639)) (node (lf 133052920774802) (lf 1116998268757737500) (lf 133052920774802) (lf 133052920774802)) (node (lf 974919) (lf 122604942196748) (lf 974919) (lf 974919)) (node (lf 16376496316) (lf 7674647252368028483596) (lf 16376496316) (lf 16376496316)))) (node (node (node (lf 4630618117) (lf 3309873) (lf 6567806583544469602324) (lf 4630618117)) (node (lf 1351717) (lf 756683910691487760) (lf 1062947375842525234) (lf 1351717)) (node (lf 12886450348) (lf 819747495050919976) (lf 12886450348) (lf 12886450348)) (node (lf 1925349) (lf 1004407182319927344) (lf 1925349) (lf 1925349))) (node (node (lf 11476787339) (lf 3309929) (lf 882798996190953514) (lf 11476787339)) (node (lf 90068884532266470469812234) (lf 6715371531134182948888) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 40136939708425) (lf 1008906378532012078) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117020816129425608) (lf 6936714436824497684488) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 114909770817679) (lf 113262784528412) (lf 8560081973902582349860) (lf 114909770817679)) (node (lf 61026184060943) (lf 1116979577059786780) (lf 61026184060943) (lf 61026184060943)) (node (lf 8191291231262545068174) (lf 116556688949306) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8121131093) (lf 747685508469276684) (lf 8121131093) (lf 8121131093))) (node (node (lf 88520954929301) (lf 900825489529700416) (lf 801734195918815274) (lf 88520954929301)) (node (lf 7852204069) (lf 756691602709479454) (lf 7852204069) (lf 7852204069)) (node (lf 1630359) (lf 116009215361044) (lf 1630359) (lf 1630359)) (node (lf 3195139) (lf 7674701295563557027852) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764803079) (lf 3350935) (lf 7674647256766074994708) (lf 4764803079)) (node (lf 100616656707719) (lf 79173293293584) (lf 9003056040948131495986) (lf 100616656707719)) (node (lf 69823216705583) (lf 9150539916047970631720) (lf 69823216705583) (lf 69823216705583)) (node (lf 7315726437) (lf 127558314950712) (lf 7315726437) (lf 7315726437))) (node (node (lf 11611021453) (lf 3416479) (lf 1062947379332612146) (lf 11611021453)) (node (lf 59927477723179) (lf 774702707247513624) (lf 59927477723179) (lf 59927477723179)) (node (lf 128107668906181) (lf 1008916274136809518) (lf 128107668906181) (lf 128107668906181)) (node (lf 15772246187) (lf 6936768480020026228744) (lf 15772246187) (lf 15772246187))) (node (node (lf 1204243) (lf 1008913529518686238) (lf 1071946878650089508) (lf 1204243)) (node (lf 26941189365801) (lf 900814488306286620) (lf 26941189365801) (lf 26941189365801)) (node (lf 14027448465) (lf 9150593972437638709312) (lf 14027448465) (lf 14027448465)) (node (lf 16712130791) (lf 7010501415318493364236) (lf 16712130791) (lf 16712130791))) (node (node (lf 10671579283) (lf 954876383787122766) (lf 8707709972986590625834) (lf 10671579283)) (node (lf 34638307680295) (lf 864777994169073694) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711885013) (lf 122607358967856) (lf 16711885013) (lf 16711885013)) (node (lf 3162383) (lf 6272631653468280750094) (lf 3162383) (lf 3162383)))) (node (node (node (lf 79791760533807327459983364) (lf 3457353) (lf 8707718968091217477652) (lf 79791760533807327459983364)) (node (lf 31338833174537) (lf 7822284257551779889168) (lf 1099008059235991608) (lf 31338833174537)) (node (lf 106115691421857) (lf 9150404810258172526636) (lf 106115691421857) (lf 106115691421857)) (node (lf 16443547845) (lf 5239505895649074839560) (lf 16443547845) (lf 16443547845))) (node (node (lf 113809185431687) (lf 878307490117713936) (lf 1071964474192019524) (lf 113809185431687)) (node (lf 90673421238059478307602444) (lf 954846689523875864) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15772246155) (lf 954863182198292534) (lf 15772246155) (lf 15772246155)) (node (lf 69826438094895) (lf 7010609499510527197192) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 117108257235077) (lf 107215269134382) (lf 9003074047650059616292) (lf 117108257235077)) (node (lf 106114751766673) (lf 864791188308672540) (lf 106114751766673) (lf 106114751766673)) (node (lf 64327135043605) (lf 1117009264277127252) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905708437720) (lf 8560054939110678544396) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 88521357615247) (lf 684626312090026000) (lf 8707664940288851722288) (lf 88521357615247)) (node (lf 35737953558553) (lf 7822284265248361283614) (lf 35737953558553) (lf 35737953558553)) (node (lf 104576584825608356753915930) (lf 950362886474530852) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3440925) (lf 8560136005003482988558) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335435) (lf 3309863) (lf 6493992585651732906004) (lf 1335435)) (node (lf 1008894837821472912) (lf 6346391609265000529936) (lf 8560226095687728234544) (lf 1008894837821472912)) (node (lf 94905178115550791936065562) (lf 8264916056523206393896) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1843297) (lf 116009885696042) (lf 1843297) (lf 1843297))) (node (node (lf 7379454317793767399558) (lf 3440987) (lf 1098968479770247204) (lf 7379454317793767399558)) (node (lf 128104984289445) (lf 1116976278524887064) (lf 9003074061943710777406) (lf 128104984289445)) (node (lf 8412670170696942895236) (lf 927836089694666796) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8121032777) (lf 8781316786604770230280) (lf 8121032777) (lf 8121032777))) (node (node (lf 10035244958226898321416) (lf 107212585287704) (lf 7010528450110397169700) (lf 10035244958226898321416)) (node (lf 8707709976289488486564) (lf 1008889887871205400) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100949364644900102929465414) (lf 1116998268757737530) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 892977) (lf 8781289767206029213708) (lf 892977) (lf 892977))) (node (node (lf 12282224791) (lf 107214598553654) (lf 8781496947082539794470) (lf 12282224791)) (node (lf 3825623061) (lf 954876376337989660) (lf 3825623061) (lf 3825623061)) (node (lf 1777875) (lf 1004407179904008204) (lf 1777875) (lf 1777875)) (node (lf 1040505) (lf 846753699786588172) (lf 1040505) (lf 1040505)))) (node (node (node (lf 10000343173) (lf 3522869) (lf 8707628896098669903892) (lf 10000343173)) (node (lf 125905424130181) (lf 7084324422609508073488) (lf 7231970451485188653106) (lf 125905424130181)) (node (lf 35738356244511) (lf 819747499614322728) (lf 35738356244511) (lf 35738356244511)) (node (lf 1925351) (lf 1071972721602969648) (lf 1925351) (lf 1925351))) (node (node (lf 7453250302387237781643) (lf 3309933) (lf 1098971778305130538) (lf 7453250302387237781643)) (node (lf 1053936882281627786) (lf 8264898033328603856920) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 99135754527527676485877828) (lf 109955995090990) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1117020815994978472) (lf 9002749773083725561864) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 114908697043081) (lf 10939777052) (lf 801730897383931940) (lf 114908697043081)) (node (lf 34637770743823) (lf 819747494782369820) (lf 34637770743823) (lf 34637770743823)) (node (lf 53331750412361) (lf 7600959383852160712768) (lf 53331750412361) (lf 53331750412361)) (node (lf 136905641320661) (lf 846764700271607820) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 119307817394313) (lf 954868685058244672) (lf 8560090984400371990570) (lf 119307817394313)) (node (lf 7852236821) (lf 9150341752166807830558) (lf 7852236821) (lf 7852236821)) (node (lf 6510288981) (lf 950352989795991572) (lf 6510288981) (lf 6510288981)) (node (lf 3326211) (lf 9002866868873060663308) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208302727) (lf 3506497) (lf 846758097833099284) (lf 11208302727)) (node (lf 1035927981128999074) (lf 8264961079325340647440) (lf 936852081955274808) (lf 1035927981128999074)) (node (lf 69823216672799) (lf 1116985075021316136) (lf 69823216672799) (lf 69823216672799)) (node (lf 7315693637) (lf 1044951124644003900) (lf 7315693637) (lf 7315693637))) (node (node (lf 43431850270727) (lf 3441023) (lf 114359947362360) (lf 43431850270727)) (node (lf 59926672416805) (lf 927825091356901400) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107132035209) (lf 1008919572671741998) (lf 128107132035209) (lf 128107132035209)) (node (lf 1639370194860933164) (lf 8707655911099364409352) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 10403094675) (lf 92369915854888) (lf 7674692301558441803812) (lf 10403094675)) (node (lf 3288719401) (lf 1116987273641295900) (lf 3288719401) (lf 3288719401)) (node (lf 15101206729) (lf 8265096218100487585864) (lf 15101206729) (lf 15101206729)) (node (lf 1117028513516142774) (lf 8707601870102859120652) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 10478020865789331144716) (lf 1008922875703066708) (lf 8707718980185845383210) (lf 10478020865789331144716)) (node (lf 105015642841239) (lf 819741997492781086) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101272217) (lf 116011631378500) (lf 15101272217) (lf 15101272217)) (node (lf 3440913) (lf 6936723447322287325198) (lf 3440913) (lf 3440913)))) (node (node (node (lf 79791760605869320014209028) (lf 3408207) (lf 8781695095570539806740) (lf 79791760605869320014209028)) (node (lf 26940786647049) (lf 9150485859658302554128) (lf 8707718990081450033212) (lf 26940786647049)) (node (lf 106115624304800) (lf 954857684640153644) (lf 106115624304800) (lf 106115624304800)) (node (lf 1892455) (lf 6493884492663606050824) (lf 1892455) (lf 1892455))) (node (node (lf 7600770206283894702214) (lf 89620398440472) (lf 1099005863165591656) (lf 7600770206283894702214)) (node (lf 103915460059301) (lf 7379562404179991855128) (lf 103915460059301) (lf 103915460059301)) (node (lf 15906463941) (lf 7379562420672666271798) (lf 15906463941) (lf 15906463941)) (node (lf 16040935630) (lf 8707709954294892953608) (lf 16040935630) (lf 16040935630))) (node (node (lf 954846693886673028) (lf 113262784528430) (lf 6936768496512700645414) (lf 954846693886673028)) (node (lf 97318323159184) (lf 100064014286876) (lf 97318323159184) (lf 97318323159184)) (node (lf 102762974708232082422267924) (lf 116009215262728) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056315) (lf 6567833600744187363340) (lf 2056315) (lf 2056315))) (node (node (lf 8191075032088930599054) (lf 9150269686876188377104) (lf 855780690384846896) (lf 8191075032088930599054)) (node (lf 4362543129) (lf 7822320294045380313118) (lf 4362543129) (lf 4362543129)) (node (lf 2056403) (lf 1004417077119418404) (lf 2056403) (lf 2056403)) (node (lf 3359007) (lf 8781505941087655018510) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522847) (lf 792721505279934484) (lf 77978150488493595035746308)) (node (lf 88521357598865) (lf 79167924437008) (lf 1098975073886732336) (lf 88521357598865)) (node (lf 66524279021593) (lf 9150539910550412492830) (lf 66524279021593) (lf 66524279021593)) (node (lf 1126021966727823514) (lf 1071979317867429924) (lf 1126021966727823514) (lf 1126021966727823514))) (node (node (lf 84122371432581) (lf 3391829) (lf 747687708834709540) (lf 84122371432581)) (node (lf 31339370061833) (lf 9150593946049359642640) (lf 8707746011679214305340) (lf 31339370061833)) (node (lf 1614019) (lf 7600923344060025405484) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 6493893499862860808200) (lf 16040927463) (lf 16040927463))) (node (node (lf 1187857) (lf 107212584730648) (lf 747687701855387684) (lf 1187857)) (node (lf 130303739125901) (lf 864774699795087384) (lf 130303739125901) (lf 130303739125901)) (node (lf 15906513037) (lf 900819989488533558) (lf 15906513037) (lf 15906513037)) (node (lf 7449976881) (lf 8560226073697495678984) (lf 7449976881) (lf 7449976881))) (node (node (lf 2080579607) (lf 136350381572142) (lf 7010564480006927826982) (lf 2080579607)) (node (lf 3959873587) (lf 123151745237020) (lf 3959873587) (lf 3959873587)) (node (lf 972894631594852500) (lf 1004417075240370184) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16846332093) (lf 7674638245168773726220) (lf 16846332093) (lf 16846332093)))) (node (node (node (lf 1089541) (lf 3309867) (lf 7674584206371291693076) (lf 1089541)) (node (lf 319523) (lf 8264852992934283558928) (lf 9003056039848619868208) (lf 319523)) (node (lf 4094124077) (lf 864783491727212584) (lf 4094124077) (lf 4094124077)) (node (lf 123709958062240) (lf 950357389721616432) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 5033271307) (lf 3440993) (lf 855775199403425830) (lf 5033271307)) (node (lf 8560081976655523119240) (lf 711652307900809240) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15503794375) (lf 1008900882987483180) (lf 15503794375) (lf 15503794375)) (node (lf 136904835915977) (lf 1044923083607834632) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 88520417992845) (lf 13086605340) (lf 9002776810074652622884) (lf 88520417992845)) (node (lf 34637904994347) (lf 819741997224149020) (lf 34637904994347) (lf 34637904994347)) (node (lf 114912858300615) (lf 109959619084346) (lf 114912858300615) (lf 114912858300615)) (node (lf 1990771) (lf 6567707499954620760076) (lf 1990771) (lf 1990771))) (node (node (lf 31337759285257) (lf 116561319460922) (lf 7010555475006696325162) (lf 31337759285257)) (node (lf 3422855189) (lf 116556688949276) (lf 3422855189) (lf 3422855189)) (node (lf 1728711) (lf 1004396184921784334) (lf 1728711) (lf 1728711)) (node (lf 8523620417) (lf 7010609501709550452748) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 13221601413) (lf 3211577) (lf 7010555462912068419604) (lf 13221601413)) (node (lf 1026915284114751620) (lf 819734300642885648) (lf 9002857882564526833714) (lf 1026915284114751620)) (node (lf 35738356146207) (lf 1116985074618155048) (lf 35738356146207) (lf 35738356146207)) (node (lf 1925315) (lf 122607492333618) (lf 1925315) (lf 1925315))) (node (node (lf 80999653353768227677749252) (lf 3408249) (lf 1062946279820984368) (lf 80999653353768227677749252)) (node (lf 33538393350187) (lf 774702702684110872) (lf 33538393350187) (lf 33538393350187)) (node (lf 128106595147973) (lf 8456192046) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846266603) (lf 8560036922513145774088) (lf 16846266603) (lf 16846266603))) (node (node (lf 114909770817673) (lf 89620801339422) (lf 8781451909986754379812) (lf 114909770817673)) (node (lf 61026049777679) (lf 1008898681950502940) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436465169) (lf 7822347334334842257472) (lf 5436465169) (lf 5436465169)) (node (lf 16443547861) (lf 1098966279404814348) (lf 16443547861) (lf 16443547861))) (node (node (lf 972865490711134344) (lf 1116999922857476160) (lf 1044928579018096682) (lf 972865490711134344)) (node (lf 11363716799950965997588) (lf 7084324430306089467934) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 8120967257) (lf 1004406080929234964) (lf 8120967257) (lf 8120967257)) (node (lf 3211529) (lf 6272559595874242691086) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13356032135) (lf 3260741) (lf 1071938082557067284) (lf 13356032135)) (node (lf 26940786663461) (lf 927820693310488592) (lf 936853181466918968) (lf 26940786663461)) (node (lf 105565935550622) (lf 1008900880973807660) (lf 105565935550622) (lf 105565935550622)) (node (lf 15906709733) (lf 1062965523287736382) (lf 15906709733) (lf 15906709733))) (node (node (lf 81604190059559036492267526) (lf 878285499884830736) (lf 936852087324147772) (lf 81604190059559036492267526)) (node (lf 59927477723173) (lf 819738698957897752) (lf 59927477723173) (lf 59927477723173)) (node (lf 1663051) (lf 116556688949294) (lf 1663051) (lf 1663051)) (node (lf 1941677) (lf 7674647250169005228040) (lf 1941677) (lf 1941677))) (node (node (lf 1220629) (lf 1008900880973979692) (lf 8707718976887310499876) (lf 1220629)) (node (lf 3288702993) (lf 109955994992668) (lf 3288702993) (lf 3288702993)) (node (lf 696403) (lf 8265096221399022469198) (lf 696403) (lf 696403)) (node (lf 66528306077753) (lf 6494019602851450667020) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10478164998020038557708) (lf 123158389571680) (lf 9003056036550084984874) (lf 10478164998020038557708)) (node (lf 1107986125593821334) (lf 819742002056183838) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1007709) (lf 1004396186398179364) (lf 1007709) (lf 1007709)) (node (lf 3408153) (lf 7010555459613533536270) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1335429) (lf 3260709) (lf 855771900063236116) (lf 1335429)) (node (lf 123705863954577) (lf 900799095143366672) (lf 8707709976285125509168) (lf 123705863954577)) (node (lf 33539064487979) (lf 1116979577463177246) (lf 33539064487979) (lf 33539064487979)) (node (lf 794719) (lf 1004399485067329574) (lf 794719) (lf 794719))) (node (node (lf 110511187435657) (lf 3539285) (lf 90170691354660) (lf 110511187435657)) (node (lf 97318121824421) (lf 756688302966538264) (lf 8707908141265799938108) (lf 97318121824421)) (node (lf 11953940559313576148996) (lf 864785694911365164) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577847527) (lf 6051198663690790535176) (lf 16577847527) (lf 16577847527))) (node (node (lf 26939175854089) (lf 927848735823216664) (lf 8560036937906308562980) (lf 26939175854089)) (node (lf 103915728511117) (lf 7822347312344609701912) (lf 103915728511117) (lf 103915728511117)) (node (lf 1062963874826322060) (lf 9150593966940080570422) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 909393) (lf 720654015100207116) (lf 909393) (lf 909393))) (node (node (lf 10268893331) (lf 100066497347638) (lf 936839987327336486) (lf 10268893331)) (node (lf 100067571941522) (lf 927847081589604380) (lf 100067571941522) (lf 100067571941522)) (node (lf 729159) (lf 1004392886252634124) (lf 729159) (lf 729159)) (node (lf 16779215036) (lf 801717703244398604) (lf 16779215036) (lf 16779215036)))) (node (node (node (lf 4630585349) (lf 3457327) (lf 747678905762365460) (lf 4630585349)) (node (lf 1368227) (lf 756683906128085008) (lf 855781789896474674) (lf 1368227)) (node (lf 35738221912093) (lf 1008898681950552104) (lf 35738221912093) (lf 35738221912093)) (node (lf 843843) (lf 950362887279837232) (lf 843843) (lf 843843))) (node (node (lf 11476770955) (lf 3195235) (lf 801734202898137130) (lf 11476770955)) (node (lf 1400875) (lf 711652312464211992) (lf 1400875) (lf 1400875)) (node (lf 15503777927) (lf 900819985864507438) (lf 15503777927) (lf 15503777927)) (node (lf 136904835899561) (lf 6272631650169745866760) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 97316511015049) (lf 13086703644) (lf 7010555471708161441828) (lf 97316511015049)) (node (lf 61026184060967) (lf 927828389891653660) (lf 61026184060967) (lf 61026184060967)) (node (lf 131405532717199) (lf 113258154016826) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846315699) (lf 8707529812508821061644) (lf 16846315699) (lf 16846315699))) (node (node (lf 84628054252196339615170568) (lf 8456192035) (lf 8707655929791062081578) (lf 84628054252196339615170568)) (node (lf 4094107669) (lf 6346436652957855711262) (lf 4094107669) (lf 4094107669)) (node (lf 2023647) (lf 1004407180038225934) (lf 2023647) (lf 2023647)) (node (lf 1729451534196670528) (lf 8707709956493916209164) (lf 1729451534196670528) (lf 1729451534196670528)))) (node (node (node (lf 1105927) (lf 3473723) (lf 801722101290909716) (lf 1105927)) (node (lf 88859811120685952419553314) (lf 954842291477266448) (lf 8781505960878864318514) (lf 88859811120685952419553314)) (node (lf 34638576148511) (lf 864783495888109608) (lf 34638576148511) (lf 34638576148511)) (node (lf 1597603) (lf 1098994319501459506) (lf 1597603) (lf 1597603))) (node (node (lf 11610988683) (lf 3506553) (lf 855781796473192498) (lf 11610988683)) (node (lf 24741897609229) (lf 7822194189957278826520) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311039013061) (lf 1116998268757737518) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040943819) (lf 6936741458422261956616) (lf 16040943819) (lf 16040943819))) (node (node (lf 7674566190327676371080) (lf 900827138461597726) (lf 936838887815708708) (lf 7674566190327676371080)) (node (lf 91277957943850287122169870) (lf 819749693805658140) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6510223377) (lf 8265096213702441074752) (lf 6510223377) (lf 6510223377)) (node (lf 8121147447) (lf 6567779557548658819084) (lf 8121147447) (lf 8121147447))) (node (node (lf 1946378259) (lf 107215269642304) (lf 7231970447087142141994) (lf 1946378259)) (node (lf 34638441930791) (lf 774706005782396958) (lf 34638441930791) (lf 34638441930791)) (node (lf 8120901657) (lf 116009886548010) (lf 8120901657) (lf 8120901657)) (node (lf 3195149) (lf 846764700405825550) (lf 3195149) (lf 3195149)))) (node (node (node (lf 40134926016521) (lf 3375433) (lf 8707709960891962720276) (lf 40134926016521)) (node (lf 31339370061863) (lf 79173293391888) (lf 1098982770468175928) (lf 31339370061863)) (node (lf 4362592313) (lf 7379517379178834346028) (lf 4362592313) (lf 4362592313)) (node (lf 16443613413) (lf 1062965523690389572) (lf 16443613413) (lf 16443613413))) (node (node (lf 87420906365067) (lf 107212047761424) (lf 1098981673909780540) (lf 87420906365067)) (node (lf 90673421238059478307651620) (lf 9150404799263056248856) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1663115) (lf 864791188308705334) (lf 1663115) (lf 1663115)) (node (lf 8523735119) (lf 1044909887320424456) (lf 8523735119) (lf 8523735119))) (node (node (lf 5704458261) (lf 100066497314862) (lf 8707908128071660404772) (lf 5704458261)) (node (lf 91880723694654925561987088) (lf 136347495284764) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1990867) (lf 1117005965742243918) (lf 1990867) (lf 1990867)) (node (lf 136905641238745) (lf 7010528436916257636364) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10551960982613777399822) (lf 6198790635077291409424) (lf 6936777509209513541680) (lf 10551960982613777399822)) (node (lf 3825655849) (lf 1116979577060016158) (lf 3825655849) (lf 3825655849)) (node (lf 1007691) (lf 1004400584444756004) (lf 1007691) (lf 1007691)) (node (lf 3522841) (lf 855761998687174670) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1335431) (lf 3211559) (lf 1071944682177413140) (lf 1335431)) (node (lf 123708011454617) (lf 1116971880478375952) (lf 8707718983484380266544) (lf 123708011454617)) (node (lf 94905178124558541550665770) (lf 7379472340983537303592) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1843423) (lf 1004399485335765034) (lf 1843423) (lf 1843423))) (node (node (lf 7379382255801213173892) (lf 3539287) (lf 936838893184614436) (lf 7379382255801213173892)) (node (lf 128104984289447) (lf 83566776254488) (lf 9003074060844199149628) (lf 128104984289447)) (node (lf 125908377215173) (lf 900814491930394668) (lf 125908377215173) (lf 125908377215173)) (node (lf 15503777959) (lf 6936642379230459625480) (lf 15503777959) (lf 15503777959))) (node (node (lf 44531361882121) (lf 1116982327987077144) (lf 6567806592340562624548) (lf 44531361882121)) (node (lf 130304812884133) (lf 9150539907251877609496) (lf 130304812884133) (lf 130304812884133)) (node (lf 1695823) (lf 927847081589604410) (lf 1695823) (lf 1695823)) (node (lf 7315726417) (lf 6936615359831718608908) (lf 7315726417) (lf 7315726417))) (node (node (lf 10671546515) (lf 1008906383028650038) (lf 7674692302657953431590) (lf 10671546515)) (node (lf 1089971177395601554) (lf 105561572507676) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 581655) (lf 950362884863918092) (lf 581655) (lf 581655)) (node (lf 8523800639) (lf 8560090967907697573900) (lf 8523800639) (lf 8523800639)))) (node (node (node (lf 4630683653) (lf 3391797) (lf 765693304271880212) (lf 4630683653)) (node (lf 3020234789) (lf 774698303832293392) (lf 1071954575231483954) (lf 3020234789)) (node (lf 1564735) (lf 7084369471799921393704) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 950367285326413872) (lf 1990885) (lf 1990885))) (node (node (lf 13624270987) (lf 3342697) (lf 936842191719497770) (lf 13624270987)) (node (lf 90068884532267569981440010) (lf 756688304174596120) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535120437257) (lf 1116992771199516718) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117020816129425576) (lf 7010501413119470108680) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 114910844559503) (lf 123156241842204) (lf 8707655926492527198244) (lf 114910844559503)) (node (lf 34637770743847) (lf 86869874556956) (lf 34637770743847) (lf 34637770743847)) (node (lf 8781650092566125297806) (lf 1117015860944044090) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7852564565) (lf 765699906978791436) (lf 7852564565) (lf 7852564565))) (node (node (lf 88520954929289) (lf 900827140743299136) (lf 6936777505910978658346) (lf 88520954929289)) (node (lf 7852204053) (lf 7379454321087469649950) (lf 7852204053) (lf 7852204053)) (node (lf 2023575) (lf 122606285127700) (lf 2023575) (lf 2023575)) (node (lf 3219847) (lf 8560145011103226118156) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617368583) (lf 3375425) (lf 8707664924895688933396) (lf 2617368583)) (node (lf 127005875314855) (lf 819734300911386640) (lf 8781713126461723738162) (lf 127005875314855)) (node (lf 69823216705567) (lf 954855488435683368) (lf 69823216705567) (lf 69823216705567)) (node (lf 7047258181) (lf 129757338239032) (lf 7047258181) (lf 7047258181))) (node (node (lf 11610988677) (lf 3359103) (lf 1098976176351641650) (lf 11610988677)) (node (lf 59926403964941) (lf 819738698689396760) (lf 59926403964941) (lf 59926403964941)) (node (lf 119310502109321) (lf 1117002666804314158) (lf 119310502109321) (lf 119310502109321)) (node (lf 9224444023324234301610) (lf 7010555456314998652936) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3422724115) (lf 1116999920575774750) (lf 1098968476816965668) (lf 3422724115)) (node (lf 26941189365777) (lf 927836086473162780) (lf 26941189365777) (lf 26941189365777)) (node (lf 123709085573321) (lf 1008911878103760960) (lf 123709085573321) (lf 123709085573321)) (node (lf 16712130743) (lf 7231862344203410636812) (lf 16712130743) (lf 16712130743))) (node (node (lf 10671579275) (lf 1008919579315667022) (lf 8781496949281563050026) (lf 10671579275)) (node (lf 93696104730989123407855638) (lf 1008893184392413214) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564368537) (lf 116010423418930) (lf 14564368537) (lf 14564368537)) (node (lf 3293455) (lf 6493992582353198022670) (lf 3293455) (lf 3293455)))) (node (node (node (lf 79791760605864921497911300) (lf 3539273) (lf 8781505944386189901844) (lf 79791760605864921497911300)) (node (lf 57728185999399) (lf 8265006115321614434320) (lf 7231979464182001549372) (lf 57728185999399)) (node (lf 106115691323553) (lf 819749698637578284) (lf 106115691323553) (lf 106115691323553)) (node (lf 16443547813) (lf 720652915320127496) (lf 16443547813) (lf 16443547813))) (node (node (lf 113810124972175) (lf 1008895936393117712) (lf 1098992669026058320) (lf 113810124972175)) (node (lf 97318390292645) (lf 1008889885857628184) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027415749) (lf 1008906378532044854) (lf 14027415749) (lf 14027415749)) (node (lf 131407344877774) (lf 7231970428395444469768) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 83572884127876) (lf 109962102112302) (lf 9003083054849314373668) (lf 83572884127876)) (node (lf 106114751733905) (lf 954863182198259740) (lf 106114751733905) (lf 106114751733905)) (node (lf 102762974726248130400632900) (lf 1117015861346893920) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1121531563521933528) (lf 8707628891700623392780) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 105014166282395) (lf 7084234350616960499728) (lf 8781451916583824146480) (lf 105014166282395)) (node (lf 31339772715033) (lf 8265006123018195828766) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827019) (lf 1004406082002976804) (lf 1827019) (lf 1827019)) (node (lf 3473693) (lf 8707709957593427836942) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597579) (lf 3326247) (lf 6567779561946705330196) (lf 1597579)) (node (lf 1008911880453079192) (lf 711647909048991760) (lf 8707800048277673082928) (lf 1008911880453079192)) (node (lf 1548349) (lf 9150359772062875484200) (lf 1548349) (lf 1548349)) (node (lf 12986944728738600517712) (lf 122606955462698) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7379454317793767399556) (lf 3539291) (lf 765703206855852070) (lf 7379454317793767399556)) (node (lf 128104447385737) (lf 83571339657240) (lf 8781713156148537688168) (lf 128104447385737)) (node (lf 1630279) (lf 8265096202707324796972) (lf 1630279) (lf 1630279)) (node (lf 8121032745) (lf 738678308946083848) (lf 8121032745) (lf 8121032745))) (node (node (lf 10035389090457605750796) (lf 89620801110044) (lf 7674611236765148987428) (lf 10035389090457605750796)) (node (lf 8707709976289488486540) (lf 1116976278928293912) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100948774286038799349235726) (lf 105561572507706) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 860241) (lf 720657313635139596) (lf 860241) (lf 860241))) (node (node (lf 12282159239) (lf 105564055535674) (lf 8560226090190170095654) (lf 12282159239)) (node (lf 7852204083) (lf 1117005965339246620) (lf 7852204083) (lf 7852204083)) (node (lf 1827033) (lf 1071979316256817164) (lf 1827033) (lf 1827033)) (node (lf 8523817057) (lf 855760899175546892) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 11074084997) (lf 3359031) (lf 9002776801278559600660) (lf 11074084997)) (node (lf 774711505958748292) (lf 7822194185559232315408) (lf 7674692309255023198258) (lf 774711505958748292)) (node (lf 69823350956091) (lf 864783491727310888) (lf 69823350956091) (lf 69823350956091)) (node (lf 1990887) (lf 1071979318672736304) (lf 1990887) (lf 1990887))) (node (node (lf 1155085) (lf 3285391) (lf 801737501433020464) (lf 1155085)) (node (lf 1053936882281627786) (lf 9150341748868272947224) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 99135164195684672269221896) (lf 113254932627502) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925227) (lf 6494001586253917896712) (lf 1925227) (lf 1925227))) (node (node (lf 97317584773261) (lf 13087260700) (lf 6936777502612443775012) (lf 97317584773261)) (node (lf 61027123585067) (lf 92362869375004) (lf 61027123585067) (lf 61027123585067)) (node (lf 5436465225) (lf 7822320312737077985344) (lf 5436465225) (lf 5436465225)) (node (lf 16443662549) (lf 855771899526365196) (lf 16443662549) (lf 16443662549))) (node (node (lf 720660063086346376) (lf 954870336271843392) (lf 8707664936990316838954) (lf 720660063086346376)) (node (lf 7852040213) (lf 756691607272882206) (lf 7852040213) (lf 7852040213)) (node (lf 5973385289) (lf 950356288330924052) (lf 5973385289) (lf 5973385289)) (node (lf 3482023) (lf 8781587004781436207116) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355786375) (lf 3547567) (lf 855765297222058004) (lf 13355786375)) (node (lf 1035920284480454790) (lf 9150404794865009737744) (lf 1044938474622779448) (lf 1035920284480454790)) (node (lf 69823216607263) (lf 819749693805674540) (lf 69823216607263) (lf 69823216607263)) (node (lf 7315693605) (lf 1044957721713770556) (lf 7315693605) (lf 7315693605))) (node (node (lf 25840603766799) (lf 3473791) (lf 127554087092280) (lf 25840603766799)) (node (lf 33538393350157) (lf 954846689523777560) (lf 33538393350157) (lf 33538393350157)) (node (lf 8560262142083443769540) (lf 1117005965339246638) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941739) (lf 8781442887394336833544) (lf 1941739) (lf 1941739))) (node (node (lf 12013707411) (lf 1008913530189774888) (lf 8560136017098110894116) (lf 12013707411)) (node (lf 4362477615) (lf 94566456066076) (lf 4362477615) (lf 4362477615)) (node (lf 14027399313) (lf 9150539933640156676168) (lf 14027399313) (lf 14027399313)) (node (lf 2039929) (lf 8781388846397831544844) (lf 2039929) (lf 2039929))) (node (node (lf 10478164980977407000588) (lf 1008922877850550356) (lf 8781505956480817807402) (lf 10478164980977407000588)) (node (lf 100617327796375) (lf 7084369466302363254814) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711885001) (lf 127557510103144) (lf 16711885001) (lf 16711885001)) (node (lf 3457297) (lf 7010510423617259749390) (lf 3457297) (lf 3457297)))) (node (node (node (lf 84122371432583) (lf 3440975) (lf 9003056024455457079316) (lf 84122371432583)) (node (lf 57727649128485) (lf 9150512881256066826256) (lf 8781505966376422457404) (lf 57727649128485)) (node (lf 106115624206496) (lf 1008900880973905964) (lf 106115624206496) (lf 106115624206496)) (node (lf 7449944167) (lf 6936606350433440595976) (lf 7449944167) (lf 7449944167))) (node (node (lf 927820697673220230) (lf 107212584484888) (lf 1071986464424575084) (lf 927820697673220230)) (node (lf 95119232770189) (lf 7600923333064909127704) (lf 95119232770189) (lf 95119232770189)) (node (lf 13624713357) (lf 7600923349557583544374) (lf 13624713357) (lf 13624713357)) (node (lf 16040902862) (lf 8781496930589865377800) (lf 16040902862) (lf 16040902862))) (node (node (lf 116558232961156) (lf 116559171977262) (lf 7010555472807673069606) (lf 116558232961156)) (node (lf 105564995944592) (lf 105557411708956) (lf 105564995944592) (lf 105564995944592)) (node (lf 102762974726246480931749908) (lf 1004392885984198664) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8523833403) (lf 792710503989641228) (lf 8523833403) (lf 8523833403))) (node (node (lf 8191210140627843104918) (lf 684626316653428752) (lf 936845484885475376) (lf 8191210140627843104918)) (node (lf 3825541145) (lf 9150485867354883948574) (lf 3825541145) (lf 3825541145)) (node (lf 1728667) (lf 1044957720103157796) (lf 1728667) (lf 1728667)) (node (lf 3408159) (lf 8781587005880947834894) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 1106053) (lf 3178789) (lf 801728704534691860) (lf 1106053)) (node (lf 106113677910169) (lf 819734300642738192) (lf 7231970450385677025328) (lf 106113677910169)) (node (lf 94300641436780481776779288) (lf 954849990877544478) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 6510321749) (lf 1098994318561935396) (lf 6510321749) (lf 6510321749))) (node (node (lf 92918464454789) (lf 3424597) (lf 765702107344224292) (lf 92918464454789)) (node (lf 57728186064937) (lf 1008885489824694288) (lf 8560226102284798001212) (lf 57728186064937)) (node (lf 1630403) (lf 7822284272944942678060) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 6936615357632695353352) (lf 16577798375) (lf 16577798375))) (node (node (lf 9346855575561) (lf 864780748853870616) (lf 6936723459416915230756) (lf 9346855575561)) (node (lf 103915728511141) (lf 7822320290746845429784) (lf 103915728511141) (lf 103915728511141)) (node (lf 15906414733) (lf 927841587252805686) (lf 15906414733) (lf 15906414733)) (node (lf 909417) (lf 8707800026287440527368) (lf 909417) (lf 909417))) (node (node (lf 1677910023) (lf 136352529055790) (lf 7674647266661679644710) (lf 1677910023)) (node (lf 3959840787) (lf 136347495383068) (lf 3959840787) (lf 3959840787)) (node (lf 1098997070630109332) (lf 1004380791624548364) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16846266557) (lf 8560081960708442816524) (lf 16846266557) (lf 16846266557)))) (node (node (node (lf 872488965) (lf 3375405) (lf 8707601874500905631764) (lf 872488965)) (node (lf 352291) (lf 9150296708473952649232) (lf 8781713125362212110384) (lf 352291)) (node (lf 4094124061) (lf 900812289283047464) (lf 4094124061) (lf 4094124061)) (node (lf 123709957996704) (lf 1004400585250062384) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 2885804043) (lf 3514795) (lf 1044926383753330726) (lf 2885804043)) (node (lf 1044928033423917192) (lf 7084261376612771282968) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13490512007) (lf 1116987274044571692) (lf 13490512007) (lf 13490512007)) (node (lf 136904835915945) (lf 1062937482117349384) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 97316511015053) (lf 100066497314844) (lf 6567833613938326896676) (lf 97316511015053)) (node (lf 26941189349391) (lf 86865311154204) (lf 26941189349391) (lf 26941189349391)) (node (lf 131405666967755) (lf 954876376337989690) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577896691) (lf 666609714423037964) (lf 16577896691) (lf 16577896691))) (node (node (lf 10330428896601853558792) (lf 123156241842234) (lf 7231916403891613597738) (lf 10330428896601853558792)) (node (lf 7852154917) (lf 1117015860944044060) (lf 7852154917) (lf 7852154917)) (node (lf 2023635) (lf 1004399483456716814) (lf 2023635) (lf 2023635)) (node (lf 991329) (lf 7231970430594467725324) (lf 991329) (lf 991329)))) (node (node (node (lf 11074183301) (lf 3277113) (lf 8707655917696434176020) (lf 11074183301)) (node (lf 1368103) (lf 79168729890832) (lf 7231979458684443410482) (lf 1368103)) (node (lf 69823350956079) (lf 92367432925224) (lf 69823350956079) (lf 69823350956079)) (node (lf 1925283) (lf 936846585403932722) (lf 1925283) (lf 1925283))) (node (node (lf 9887652990688889487364) (lf 3424633) (lf 1071953479075741744) (lf 9887652990688889487364)) (node (lf 26941055131661) (lf 7084324427007554584600) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107132035271) (lf 927847081589604398) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726091) (lf 8707610875103090622472) (lf 15906726091) (lf 15906726091))) (node (node (lf 114910844559497) (lf 107212987383838) (lf 9002812838871671652388) (lf 114910844559497)) (node (lf 61027123585039) (lf 1116985074618007580) (lf 61027123585039) (lf 61027123585039)) (node (lf 6510223433) (lf 8265069192104676802624) (lf 6510223433) (lf 6510223433)) (node (lf 1117027414004498644) (lf 6125057699778824273932) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 972865490711117960) (lf 105561572507683) (lf 1062942977796014122) (lf 972865490711117960)) (node (lf 1499191) (lf 7822194193255813709854) (lf 1499191) (lf 1499191)) (node (lf 6510288921) (lf 1062965520469164052) (lf 6510288921) (lf 6510288921)) (node (lf 3293449) (lf 738678309348737038) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122313) (lf 3293509) (lf 1098959680723943444) (lf 1122313)) (node (lf 31338833174565) (lf 954842291477364752) (lf 1044939574134423608) (lf 31338833174565)) (node (lf 12886466718) (lf 1116987273641312300) (lf 12886466718) (lf 12886466718)) (node (lf 16443580645) (lf 1062972120357503038) (lf 16443580645) (lf 16443580645))) (node (node (lf 81605370651179753903570950) (lf 89619861569552) (lf 1044938478381236284) (lf 81605370651179753903570950)) (node (lf 59926403915789) (lf 7084369463003828371480) (lf 59926403915789) (lf 59926403915789)) (node (lf 12175328513094792527882) (lf 1117015860944044078) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1957999) (lf 846751500763332616) (lf 1957999) (lf 1957999))) (node (node (lf 5704425491) (lf 1008913530458210348) (lf 8781505953182282924068) (lf 5704425491)) (node (lf 4362477609) (lf 113254932529180) (lf 4362477609) (lf 4362477609)) (node (lf 679955) (lf 9150539936938691559502) (lf 679955) (lf 679955)) (node (lf 8121032761) (lf 6567806579146423091212) (lf 8121032761) (lf 8121032761))) (node (node (lf 1302559) (lf 136352529105016) (lf 8781713122063677227050) (lf 1302559)) (node (lf 1107989974220062870) (lf 864777994169171998) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 761883) (lf 950356289404665892) (lf 761883) (lf 761883)) (node (lf 3424537) (lf 7674638246268285353998) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597573) (lf 3309861) (lf 936836693356052500) (lf 1597573)) (node (lf 123708011454623) (lf 927820693310242832) (lf 8781496952580097933360) (lf 123708011454623)) (node (lf 34638576115755) (lf 6715389554328785485864) (lf 34638576115755) (lf 34638576115755)) (node (lf 778319) (lf 122606687027238) (lf 778319) (lf 778319))) (node (node (lf 110512261177481) (lf 3359063) (lf 846766900637040676) (lf 110512261177481)) (node (lf 92919941079177) (lf 774702701744455704) (lf 8781695117560772362300) (lf 92919941079177)) (node (lf 97926681115941660810297348) (lf 7822320301741961707564) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911047) (lf 6272559592575707807752) (lf 16040911047) (lf 16040911047))) (node (node (lf 44531361898505) (lf 954870333587488792) (lf 8707610890496253411364) (lf 44531361898505)) (node (lf 130304812916909) (lf 9150512885654113337368) (lf 130304812916909) (lf 130304812916909)) (node (lf 129756332376204) (lf 1008906380545622070) (lf 129756332376204) (lf 129756332376204)) (node (lf 909361) (lf 6051171644292049518604) (lf 909361) (lf 909361))) (node (node (lf 10671562903) (lf 864791194952532022) (lf 1044926379994841126) (lf 10671562903)) (node (lf 133053122240674) (lf 954868679756480540) (lf 133053122240674) (lf 133053122240674)) (node (lf 974937) (lf 1004399483322499084) (lf 974937) (lf 974937)) (node (lf 16779149500) (lf 6936777489418304241676) (lf 16779149500) (lf 16779149500)))) (node (node (node (lf 1409392645) (lf 3178801) (lf 8781397857995132813332) (lf 1409392645)) (node (lf 1400995) (lf 8264898028930557345808) (lf 936846584397103154) (lf 1400995)) (node (lf 4094009373) (lf 1116985074618056744) (lf 4094009373) (lf 4094009373)) (node (lf 106994141370981130044981282) (lf 1004406082808283184) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13624254603) (lf 3309923) (lf 93469226237994) (lf 13624254603)) (node (lf 32438747504683) (lf 6346436649659320827928) (lf 32438747504683) (lf 32438747504683)) (node (lf 8486430125394151096454) (lf 927841584031383598) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108474212521) (lf 6493992579054663139336) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 114908697059465) (lf 105564055535644) (lf 7231916400593078714404) (lf 114908697059465)) (node (lf 34637904994319) (lf 954849988058529820) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405532684431) (lf 1008922871206674490) (lf 131405532684431) (lf 131405532684431)) (node (lf 9224480056519836713138) (lf 9002677717688710758412) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330573028832560988168) (lf 10939777082) (lf 8781442906086034505770) (lf 10330573028832560988168)) (node (lf 7852236857) (lf 756691601904173086) (lf 7852236857) (lf 7852236857)) (node (lf 1826967) (lf 1044957718626762766) (lf 1826967) (lf 1826967)) (node (lf 3162371) (lf 8781496932788888633356) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1006706695) (lf 3506491) (lf 6936777493816350752788) (lf 1006706695)) (node (lf 88859811084653856798556166) (lf 1008885487811018768) (lf 9002866889763781591090) (lf 88859811084653856798556166)) (node (lf 69823216705591) (lf 9150485872852442087464) (lf 69823216705591) (lf 69823216705591)) (node (lf 8929278100447367282850) (lf 1099000916571226162) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95117487743109) (lf 3187075) (lf 936846589766008882) (lf 95117487743109)) (node (lf 59926403964965) (lf 8264916047727113371672) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035269) (lf 105561572507694) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943787) (lf 7674611221371986198536) (lf 16040943787) (lf 16040943787))) (node (node (lf 7674638247921714299016) (lf 927848736225869854) (lf 1044925280483213348) (lf 7674638247921714299016)) (node (lf 91277957943850287122137102) (lf 94561892663324) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027448521) (lf 9150539929242110165056) (lf 14027448521) (lf 14027448521)) (node (lf 8523800631) (lf 738667308461096972) (lf 8523800631) (lf 8523800631))) (node (node (lf 3959660571) (lf 1117002671837872200) (lf 7674692304856976687146) (lf 3959660571)) (node (lf 31339772698647) (lf 819741997224280094) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101272277) (lf 122606956314666) (lf 15101272277) (lf 15101272277)) (node (lf 3244301) (lf 1071944681774759950) (lf 3244301) (lf 3244301)))) (node (node (node (lf 40134926082057) (lf 3408201) (lf 8781496937186935144468) (lf 40134926082057)) (node (lf 26940786663433) (lf 7379562399781945344016) (lf 1044949469739221048) (lf 26940786663433)) (node (lf 11806208975238779568176) (lf 7600878308063751618604) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906676933) (lf 1099008065611399276) (lf 15906676933) (lf 15906676933))) (node (node (lf 113809185431691) (lf 107212047859728) (lf 1062953976402378814) (lf 113809185431691)) (node (lf 90673421238059478307651596) (lf 819738703521300504) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15772278987) (lf 900819985864540214) (lf 15772278987) (lf 15772278987)) (node (lf 8523735087) (lf 1062924286098341896) (lf 8523735087) (lf 8523735087))) (node (node (lf 5704491029) (lf 10939220014) (lf 9003056033251550101540) (lf 5704491029)) (node (lf 106114751766697) (lf 8456093724) (lf 106114751766697) (lf 106114751766697)) (node (lf 1728659) (lf 9150593983432754987092) (lf 1728659) (lf 1728659)) (node (lf 1121531563521933528) (lf 7231889365801174908940) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10551960982613777367054) (lf 684626311284719632) (lf 7010564485504485965872) (lf 10551960982613777367054)) (node (lf 3825655833) (lf 86869874786334) (lf 3825655833) (lf 3825655833)) (node (lf 614427) (lf 116009483042852) (lf 614427) (lf 614427)) (node (lf 3375389) (lf 7010609502809062080526) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1597575) (lf 3227943) (lf 1098966279941685268) (lf 1597575)) (node (lf 123708011454609) (lf 79173293146128) (lf 9002866888664269963312) (lf 123708011454609)) (node (lf 94905178124558541550665754) (lf 7600833269868454576168) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827023) (lf 950357389318963242) (lf 1827023) (lf 1827023))) (node (node (lf 7379454313395251101828) (lf 3359067) (lf 1044925284241702948) (lf 7379454313395251101828)) (node (lf 128104447402121) (lf 864774695634042904) (lf 9003056047545201262654) (lf 128104447402121)) (node (lf 15369674949) (lf 8265069181109560524844) (lf 15369674949) (lf 15369674949)) (node (lf 9076870068535266164902) (lf 7674512142180183867400) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 44533509398541) (lf 1116999920173121560) (lf 765702100364902436) (lf 44533509398541)) (node (lf 130303739076749) (lf 954846692342661144) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028331806735) (lf 954868679756480570) (lf 61028331806735) (lf 61028331806735)) (node (lf 7315726385) (lf 7674485122781442850828) (lf 7315726385) (lf 7315726385))) (node (node (lf 12282159251) (lf 1008913531129298998) (lf 8560136018197622521894) (lf 12282159251)) (node (lf 4094107699) (lf 1117002666804314140) (lf 4094107699) (lf 4094107699)) (node (lf 974871) (lf 1004406080392364044) (lf 974871) (lf 974871)) (node (lf 8523735103) (lf 8707664920497642422284) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 4630814725) (lf 3424565) (lf 6936741465019331723284) (lf 4630814725)) (node (lf 88255274378863047984037892) (lf 6715389541134645952528) (lf 1098976173398360114) (lf 88255274378863047984037892)) (node (lf 35738356244535) (lf 8264961092519480180776) (lf 35738356244535) (lf 35738356244535)) (node (lf 1876163) (lf 1044957720908464176) (lf 1876163) (lf 1876163))) (node (node (lf 11476885643) (lf 3178861) (lf 1044928582776586282) (lf 11476885643)) (node (lf 94569476931722) (lf 7084306412609045069848) (lf 94569476931722) (lf 94569476931722)) (node (lf 57729259970569) (lf 100064014286894) (lf 57729259970569) (lf 57729259970569)) (node (lf 1049465172316979368) (lf 8560027915313891016712) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 88520417976457) (lf 123158389325852) (lf 8781442902787499622436) (lf 88520417976457)) (node (lf 25841409253391) (lf 774711497837576220) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092016033906830) (lf 123153758814266) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724918087124272316500) (lf 792721504743063564) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 88520954912905) (lf 927847087293972544) (lf 7010564482205951082538) (lf 88520954912905)) (node (lf 4093943829) (lf 7822176178857304195102) (lf 4093943829) (lf 4093943829)) (node (lf 9076798002143725928598) (lf 950349691261059092) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3252619) (lf 8707718963693170966540) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4765048839) (lf 3408193) (lf 8781451901190661357588) (lf 4765048839)) (node (lf 127005875298439) (lf 7084369458605781860368) (lf 9003074055346641010738) (lf 127005875298439)) (node (lf 34638307647519) (lf 9150593959243499175976) (lf 34638307647519) (lf 34638307647519)) (node (lf 7047258149) (lf 134154579509304) (lf 7047258149) (lf 7047258149))) (node (node (lf 774698310208405636) (lf 3383707) (lf 103364830920760) (lf 774698310208405636)) (node (lf 33538393350181) (lf 83566776401944) (lf 33538393350181) (lf 33538393350181)) (node (lf 128106595131529) (lf 109959619084334) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941613) (lf 7674638242969750470664) (lf 1941613) (lf 1941613))) (node (node (lf 82814444134824463330082835) (lf 89620801896478) (lf 7010609514903689986084) (lf 82814444134824463330082835)) (node (lf 3288719405) (lf 954857684640038940) (lf 3288719405) (lf 3288719405)) (node (lf 114912858284177) (lf 1116998269160849472) (lf 114912858284177) (lf 114912858284177)) (node (lf 16577880247) (lf 7674584201973245181964) (lf 16577880247) (lf 16577880247))) (node (node (lf 86871821664394) (lf 1117005970372755534) (lf 9002857878166480322602) (lf 86871821664394)) (node (lf 93696104730989123407757334) (lf 1116979577059917854) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101272265) (lf 14161281080) (lf 15101272265) (lf 15101272265)) (node (lf 3375377) (lf 6936714440123032567822) (lf 3375377) (lf 3375377)))) (node (node (node (lf 79791760605869319544422404) (lf 3244363) (lf 9002866873271107174420) (lf 79791760605869319544422404)) (node (lf 57727112241161) (lf 9150449830861283524624) (lf 7674701321951836094524) (lf 57727112241161)) (node (lf 106115557105825) (lf 864785690750566444) (lf 106115557105825) (lf 106115557105825)) (node (lf 15369543845) (lf 6051162634893771505672) (lf 15369543845) (lf 15369543845))) (node (node (lf 113810124955787) (lf 1116999919636250640) (lf 1062977066146562152) (lf 113810124955787)) (node (lf 97318390292621) (lf 1116976278525132824) (lf 97318390292621) (lf 97318390292621)) (node (lf 15906513099) (lf 1116992771199549494) (lf 15906513099) (lf 15906513099)) (node (lf 16040935654) (lf 7674692286165279014920) (lf 16040935654) (lf 16040935654))) (node (node (lf 954846693886673028) (lf 109964249595950) (lf 6936741474914936373286) (lf 954846693886673028)) (node (lf 864788446778294416) (lf 1008906378532012060) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 102762089264516544363790356) (lf 1004379691844468744) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905708339416) (lf 8781415867995595816972) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 105014166282391) (lf 7822104113566684741648) (lf 9002812845468741419056) (lf 105014166282391)) (node (lf 66524279136281) (lf 9150449838557864919070) (lf 66524279136281) (lf 66524279136281)) (node (lf 2056415) (lf 950363985986175012) (lf 2056415) (lf 2056415)) (node (lf 3490077) (lf 8781496933888400261134) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335443) (lf 3162411) (lf 738671706507608084) (lf 1335443)) (node (lf 1008911880453079184) (lf 6715326490739862650896) (lf 8781587024572645507120) (lf 1008911880453079184)) (node (lf 4362575931) (lf 774711503340535848) (lf 4362575931) (lf 4362575931)) (node (lf 123709622460577) (lf 1004406082405629994) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1138699) (lf 3318163) (lf 792724804620124198) (lf 1138699)) (node (lf 128104984289417) (lf 6198817661073102192664) (lf 9003074085033454960744) (lf 128104984289417)) (node (lf 5302198343) (lf 9150539918246993887276) (lf 5302198343) (lf 5302198343)) (node (lf 7047028777) (lf 765699906710355976) (lf 7047028777) (lf 7047028777))) (node (node (lf 10035389090457605750792) (lf 107212987154460) (lf 8560054952304818077732) (lf 10035389090457605750792)) (node (lf 8707709974640019669132) (lf 756691601501437980) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929465358) (lf 954873077803057210) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 860209) (lf 6051198665889813790732) (lf 860209) (lf 860209))) (node (node (lf 6715326495144419672198) (lf 107215269134394) (lf 6567833617236861780010) (lf 6715326495144419672198)) (node (lf 4094058533) (lf 113258154016796) (lf 4094058533) (lf 4094058533)) (node (lf 1777863) (lf 1098994316951322636) (lf 1777863) (lf 1777863)) (node (lf 8523817025) (lf 1062926485121597452) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 13221568645) (lf 3408183) (lf 6567833605142233874452) (lf 13221568645)) (node (lf 1026915284316102818) (lf 8264916043329066860560) (lf 8560136024794692288562) (lf 1026915284316102818)) (node (lf 35738356211759) (lf 900812289283145768) (lf 35738356211759) (lf 35738356211759)) (node (lf 1892547) (lf 1098994319367241776) (lf 1892547) (lf 1892547))) (node (node (lf 15944059559947) (lf 3482023) (lf 96767761121328) (lf 15944059559947)) (node (lf 128654337392778) (lf 756688308737998872) (lf 128654337392778) (lf 128654337392778)) (node (lf 99135754527527676485877768) (lf 116553870164014) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7315742763) (lf 747672308692598792) (lf 7315742763) (lf 7315742763))) (node (node (lf 114909770817677) (lf 774706000279396382) (lf 7010564478907416199204) (lf 114909770817677)) (node (lf 61026049810447) (lf 864783491727163420) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535523123217) (lf 8265042170506912530496) (lf 44535523123217) (lf 44535523123217)) (node (lf 16712114405) (lf 882793497290637324) (lf 16712114405) (lf 16712114405))) (node (node (lf 7969714099905612644488) (lf 1008911880586788928) (lf 9002812842170206535722) (lf 7969714099905612644488)) (node (lf 11363464596172407341076) (lf 774706000413687838) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 8120901717) (lf 1004399483859370004) (lf 8120901717) (lf 8120901717)) (node (lf 3514795) (lf 8707908114877520871436) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134610055) (lf 3178821) (lf 936830091722686484) (lf 10134610055)) (node (lf 8486322021408760414342) (lf 819734305474789392) (lf 1062952873400696888) (lf 8486322021408760414342)) (node (lf 106115691372703) (lf 864785690750468140) (lf 106115691372703) (lf 106115691372703)) (node (lf 7852564549) (lf 1062965523153518652) (lf 7852564549) (lf 7852564549))) (node (node (lf 43432789811215) (lf 3506559) (lf 129753110380600) (lf 43432789811215)) (node (lf 59927477755949) (lf 1008889885857529880) (lf 59927477755949) (lf 59927477755949)) (node (lf 7969930299079227113608) (lf 113258154016814) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726061) (lf 801715504221143048) (lf 15906726061) (lf 15906726061))) (node (node (lf 12013723795) (lf 92369916510248) (lf 8707709969688055742500) (lf 12013723795)) (node (lf 3288719377) (lf 100059182383132) (lf 3288719377) (lf 3288719377)) (node (lf 15101206673) (lf 954873080621727816) (lf 15101206673) (lf 15101206673)) (node (lf 66528440393785) (lf 9002749775282748817420) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10478164998020038606868) (lf 1117009268907638868) (lf 9002866885365735079978) (lf 10478164998020038606868)) (node (lf 855784546461073558) (lf 7822239229252087496734) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14564270233) (lf 129756533358700) (lf 14564270233) (lf 14564270233)) (node (lf 3522833) (lf 6936741461720796839950) (lf 3522833) (lf 3522833)))) (node (node (node (lf 92919001325703) (lf 3457359) (lf 8781713109969049321492) (lf 92919001325703)) (node (lf 31338833158153) (lf 8265096187314162008080) (lf 9002866895261339729980) (lf 31338833158153)) (node (lf 106115489988768) (lf 1116987273641410604) (lf 106115489988768) (lf 106115489988768)) (node (lf 7047274535) (lf 7674476113383164837896) (lf 7047274535) (lf 7047274535))) (node (node (lf 927828394321764490) (lf 878288798956634136) (lf 1099008062188847212) (lf 927828394321764490)) (node (lf 130303739125925) (lf 7822284261949826400280) (lf 130303739125925) (lf 130303739125925)) (node (lf 15906463885) (lf 7822284278442500816950) (lf 15906463885) (lf 15906463885)) (node (lf 7449976937) (lf 7674701293364533772296) (lf 7449976937) (lf 7449976937))) (node (node (lf 116558434312324) (lf 116561319460910) (lf 7674638259462424887334) (lf 116558434312324)) (node (lf 105564995911824) (lf 109955995090972) (lf 105564995911824) (lf 105564995911824)) (node (lf 134704738771093) (lf 1004399483054063624) (lf 134704738771093) (lf 134704738771093)) (node (lf 2056435) (lf 6936768482219049484300) (lf 2056435) (lf 2056435))) (node (node (lf 8191210140627843104910) (lf 711647907975233552) (lf 1044931877552980016) (lf 8191210140627843104910)) (node (lf 8120639529) (lf 900806795349000222) (lf 8120639529) (lf 8120639529)) (node (lf 2056395) (lf 1062965521542905892) (lf 2056395) (lf 2056395)) (node (lf 3440927) (lf 9003056021156922195982) (lf 3440927) (lf 3440927)))))))
set_option maxRecDepth 524288 in
private def p35478 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b24359424d879a1a041264ecf8d163b3a997c6910ded4cb605b8604a65717742db53298bc2070a064c6910d9e032413053278e561dca992c6650d160a5435a53238e5a1e2a987c231261e0afa990c6c1067e029c158439584620e5298fc68b052a1b1298ec7291e094c6e0ae838d84620e3298cc6850ded4c46053833705614c363218efea6131d542ee86b10ee90936111826706860932983c0b305754c16024817c8923120424844fd89fa1812433c89f10cd4c0e1598806a5eb13fc30252a982ba3c2e02081748db71afc36d4f0785ee0af2247c4810ae6123a782c15d1dff08c41c94eeb8cce1ada772c15d0ef301242c0817c8ee31dc42d087789d9f018413047cd91a21f32761c66b1e053a5e32186f68f5f1ebc00247b38f660012745c787015d39fe11592a889f713ec30247ed835e1f063e087ec9b0b17fc2874d8380ca16da410c6850d6d205e34286b48f6f202c28947b58456010c189823c8d8b018412e42298cea0136115823e806708ac9818eeb009a3b9411580331e0e0c543da404d84521b140268ecf081a1eda362c2fb1dee205c3628ee4902f20840ae8816904308ac98c42b3919e204a114c22b044e08a47678ee51dd60acc17d87b59dee0eb41d78e97261a3c2a159c2291dca08ac9848e97008e0574159404d809a08ac3da8671047e090c18a80471dee205e9888e96848b08ac0258677048501360268ee51dd60e5c12287b79dee0c543dacf07006700cc98346c78f6e205a122c22b07360e7474b82451e151b16775822b072e0e6c1ce8ef71d2e3c2c17d8245808e19d4122404d84564c1474b804702ba0134159c2450c6a0e4a05ac6c50d8e1812026d31b1d9e0b049828e9702ba00cc76b822b26160e347858eeb075e3bdc18983151cfe3c1c05186bf056620843da8815009a4bd419283d91dfd01360ae822b07261cb4324838d008e098c0198ed71e0a0f1c6c18d851d86092c0268055004602d4745531ba60a3a5c0ae822b05f63bdc98cd30b1e160ebc77553178912181298ac64f0046095c32780230eb24c4e0ce83e6a6230eb4775530f80320e4a984c22b26110e4611586750e5209140058390a60b4c147758033075a3bdc18a93071e0d3c1614887171e094c1e38d8ed6a60b3bac1da8f0b0f6308ac9824033845600cc77587b1260e3a5a980c81525fb234441052d1845600241224f098cea22de11588b69e0708ac12248b780860912455c6c90571218e11592fc903f1214025867709351f4636482bc8f97233c40f47b1808e00cc775822b1b06091433b86751e160e74772815d02fa05d42ea92d08193004415d403384560c2c183830905ea3c1c77b8e7f1d9e1f2c0198f030cee090c14d8eeb01923a5c3d8817d0b020ebc78547b182ba0e5c77241d989da143a064cf050ca639fc77b802f03b2028c35f82c10db6032445d850d913e1f42019c3091cfe00cc1858f070cb612041838ef705ea3b3c3e580a30d7e089c160822b0a1a090c31a86751e161b6c45b88b90f621edc40f88630566124420685731dca4c0474b450d86120c2c783865b060e0bd476786bf058208ac131828d05360dc47618f050cfe14343d888b70db514367838e7f0cb6122c24080a30d7e089c77b8813103e22ac97c82b1056618bc7458339081a1c947848ee50726004c00c80fd0a5a14323e5c0a30d7e089c160822b0016009402580471e063a5c240865b03b203243e587cf0f621edc40f88630566124420685731dca4c2c785480b8456012c33b82408da7230c40540b98da602e415e530d82ba4c2e3948392a6074c0c74b93099dd64c1e1cd83b51dca3c2c982c6750e520e4c0058244a607011c12286350cea3bac785839d1dca4c060ae8392a5ff1b3c15d52fd871a0e3c005863504894bee2e78622a5f3089c02a8337049d4a8e3eb92a191ae1fea080c6850d6503fe07f801102012ff63948746976b1e6c6a148cb976a232c380929e976b232c95048cd80a219fc12748cb8e261c1c951487385520a8433586b28fd716742cd80b5816202d430247bf81661b2415f46bb8d762ed434e8bfc8f7b232c46687bd0f7e21cc3f584bf0b2a06b297bc8bf10e54bd67618ed706463b3a979c6150bae158431146bb8d3e1a6c5dd46b98d7618c435c52f18c2a15a42e785b69d6f09c41328eb6a5df1854976c5d90c494bae30a855109d214ca269c2250446089c88044c589a613142db4d9b8d9e1be26cccd991b3616da974c6d105754b9e97186f4a5734ae410192e583aa008a971c6cd0d961812970c4ef0c0a1b2c29b52df8bbe070a96ec5df03894b6e4698884a5b3077496bc88711921fca96ac60903ba1874969c7f111a6228a968c22b048a05f433a8582a59f1d4c3a887810c9d4b36115822d054d4b2e2eb86150aaa1882964c617094613a42a78532a58f18542ad8620a58b3af476882751db11bf636782be8df71bf431d86faa58706bc960c7fb11ae1f8a95fc5e103894af640188a711bd071e0e78427082d06f60e385a303794aee05b82bca57306540e98202a56f199c359442d8dba1b843274421885a2e142108b58885b108c2168c7ca563184c0e592b08dc71b7c371864ea56b0e141ea52b38902151c24652b188824ab2957c7090e064a32956c18b03d502be05580af0c094aae32386332553011c12252a782ba0e42952c223046d) (ReplayFast.packedGroup 6 0x4b1e3d28c809dbb502423747f990ba1fe276acad3192a328403787fb8c1605ac0d3938b271d160e9f08ca2893b50443f88c890bb24b1c4438c830d3e1274563806f28221fc464485d90c2a188463b8c8d0ff6182c64385690e82157c2a8858314760e0404d8c850a020da4376878b1dba1e049f58ed88ff72b1c03793cf07fa05a43f993a3034d1fc63d08c8c8b0f1fc4451449da822178463b81cf110e32343d08c890c2a4bb41098a3b07020da49638c8300da1a7c24e87550ee61cc43a08c87084e504c30585bd26b1127663b8c8d0c4a2f1422a861525da084c51d85e10c4214e40e7846518d63b5495681b70ff6161c46b8c870b7a1272425d36310954e0622a877d039e4e0495654178eaa1ddaa0ac77d089e305aa09c16502de161c6435411991a1e6c64547f191a61fc49e7540f8f4e322a1acc3590492427aa06c0d10045502e2b28576a8134d2c42b5407893e12fa24ec86d0fae12fc08f849d093e03649758c84a80b21e43eb5373a6e606ac64e81652807174c2c354018e621d0464e93ff8c164d629fec5e10ee54fee3bb86890b6d1ee6002889f0f714fe60c281aaa76f15a49db53f780d206ba956c61308b64ab29fac0bd03b94fce309845725594fc69a587d8a7df4bdc3f4488b914e222a3efc85d0fbd4fb69d187da90f3235c43c53eb8d0a1bd23e8c5d7258d06c611787d0834f06c42c881a6a7d3083451d46258c2a082431253e78be217940ef52038f2e480a9f2d3a310b1161e2b485868b1f16442c783d6a7c715942df816f0e66182c2bc53958ad24e5299ec56926794f863cf8ca4a7bf168c2da8772a7bb05cc0114495892a160a9edc7310e8232849ecc16926c14f5e2a68a428b0f1d042c353d58b824dca962d18105164b12416c8bf1059307e0b581de910f221c60f53d3a71606aa9e8c69b097d4f3e0e7842702d2077a9e6c5b30b620f8a9e5c4e90c090f860b7860b0e664d621efc3df0b6a0f829e4c18526c14f1e0c985d503814f1630a855f0c4d4f0e29580fea783185431253bf811a4b72462d2db11894ef6042807d004520fe41f93bb91a6212a41ec8d710794ee61c2922c8c4b176c312488f91ae223c2cc53b78baa161a9dac39f2119237646e887f917e21fa9d7c06b035d4dce0b581aaa56b18543124c1d8e9a0fc495a4c1b8c1605ac3999360910f221c3cd8c1c982f0e140e34c1381ea4b22608c68b0d6d303e0578022975b1dfc3c64b378eaa1dca443cc1f0c224dcc4438c13275e306c2ec87730eaa303c59b820f175a072c22d92ad1006229c46f87490c2a1884608877d0f321bb42a88c16a76716540d45373a75e4dca9d8c06b03514ebe3d08c1e847f19ac11f53ad8b86152430e480590ba20129d5d0d721da0ecc84753a98abe188a609cc130f46307a9d3c6030f1921064648840a74b22949d1c8c90fcd4e863a987510c9d4e7e2cc87e311ae223a9cec189089a4e6a9aec60d03a2187445088d7030a11449ae536da6da1fea9cdc5c70c1a074404e81eaa7330cfc90753978ad2161a9cac4930b054e4e2a984e90a154e462b48582a71f073c21181dea71b077c9c5d34b0fc94e260e58185269207aa04ed2c10355026e04d800701394e1e33286b6910f221c60f538582de4d629c1c16b26b315949ac5381870a4dfe40181c7114e213a9bec5e103814dde2dd8565030a05b40f5935b0af14dd61f783d4a6db235c450535d8ff607aa9abc61908be066c0fe4c198e921dda557c5e126a5221e59b935d110e2abc60881cf0e621d0460c856502de17042bc842726ad4d763059374910f2cdc60885e1084e221c609874118324d743d28bad183618641048624910f221c9ba536b8c2a4dda60ac1d501da07ea443cc11166e109c2f0877d110e1cc4305816f182a229c427936b175a081c23d843508be071c1c28c0ea6d72cdc30585650e624db460d85bb26d615e29b6c61526d930562b2888b0af216ec2de8c1b258e30529b0c5c10aca4d8242dc8a710b5235646b88d4a6f7041c0ee5379835e0eb40d44887910e4dd29bbc5d30c494dd63a08c18a6e74bbc60d53718c2610ec0e881eaa6cb0e141e04887883a1cc42199365110e306c9b68bad041e4bb29b6cb3726da182c2b281cb26ae15e42e08aaf042a4bb29b6c5d902d62abc10a8624910b2214469886e910f2cdc30585650e6216ec443816f0af1221e2198b370c16107444388c90fe64dac5d6936d083a077c0e78c10a6df0e1420b536d82ca05ac55793558bc24d529b5c88711921fcc30581cb26d305bc0ef5365966e182c2b2841d0e62186430a8bad1836072c2dd936526b14d9e4648886a6cb05bc59b535d88924d729b1c8d311b14d862bc81ab26bf221446987e4a6bb184430585650e62072c0b781df0fe21fcc46988c90ffa221c0f585910af14d6e44288d30ff94d662bc9357910e23243f981dea6ab081c0c781c0a6a7064c0e0535181be047a9a7c7390e7e193a9a6c8a710054d2e46987f0a563072c958934983be4d1e3fd88d70fdd4d162798604a5f7185497d53438ba61dca9a0c5c70c394cfe0ea81fc846f00dc11b533d8926161297fc0ad25fd204e03a8813119e1f0a99dc6950d2616da99cc6cf0ded0e4e321864702c20e4a99bc6470c76016c12e43018cca1ad215ec22f015a0c0415e5335824e035a999c6c9015a0c1415e53318cca)) (q (ReplayFast.packedGroup 6 0x1dd20cec19d11ad023e04787b90a72189c3dc8539011e4b846459443158e1734047820d178a06145a887b90a721d7c0b5935d03514f460c281cb03d1023e047943a89c71e1c302408f99121ee424e85470a82320c642808f0bba1ac427147b98fe2157c3dc53898b9e4ad2988c15b03f543d624f93d0a01f065401148db8f76236c3cc47b98f72189c80744b3a5b61eec259940aa01f2b1c988900f0802322a807c7b926224e246439453201e174c3a0939121ea01240ba839d02ba433aa2ac6990ee9514e5639311080205949c48c872806322a9c4cc890c0e4e22a28c4e90a61513e24f8520a89b1bc4290544b8bde14729d2c65725494c463dc90da82c706540b14885910a12f263bc6d70f251ee69d28c768c5f1ee43174c77958e4c44645840128962d4463b9311191608345e28ac7030a17349ae81aea8972b1c9888c8b191210045638b51283222949d18c7702d2069a63bcb512622322c63b820d178a510c3afcac7030a072c30985cd0aca182c0b5935d27aa51246418c5f09921ff440292db281615e4259875f0fc151262eb8620a6bb072c3f192a126b931de5638b5118ee3222a23c1c90c0951169af81a8a8875104643531384a64c4aa20c5cf0c414cf62e8933ca87f1d8c2bc543d8d9e0aeaa1dd40f1911507602586771e0550663049434a74b4e942af8c88a75b21e428d53a596a22b1c63bc60918ed16c62d88776a7132d4463b8ac6a70b13a429953838e821dc263bd43511464d2c9e78c76a6ef177435884e10b621dd29aec1eb18bf317c2288c76a6234c442af87f18fe23222988c7f119124b862ec8620893b12745a852d5807600fc2c252b9833a3c1e02e85b69d6f125c9c848e38cda19bc3b785b109b9235e0cb802291a7183c9d248d18baa5062467c60726ed233630593849193184c9c448c78c164e0a3dec5cb0f79230e30c92b89183183496a48bf8b8e4d7245ec61725c122d61dd941c915f18349d642378cc608da455c22d115522b611788aa914f08bc783489f844a4c4244ec65b0921032611780c8913709bc75b485d84ee233215cc22d057107b630981ec84970894125424f844a093a158c22705610ad611382b4891b1204246457b8aca15ea28ec60f0a3915e62b285788aeb15942ba457d8aca15f20f8c61303e107a630981e883df184c0f747998c221e62291c60f0a45148630785208a37183c28d451f8c1e147a428c85d10a120ee42e883a8fef229c3fb44a191861282449c8d111251ece46887b291332344460486191a22182404c8d1101120a645f88288fbb22fc3ee47bb91921eea44bc8c9118d20de464883690d7234c435415791a6055a41ac8d3106921de46b88769093235c424485390a6238a44ac853116921a642988688fab227c3ea47c7913e1f1a423c8bd108d1ebe46787ae8fa7233c3e9462f915e18ba449c8ad0c5d17ce44e85f29123226c2f94877912e17ca435c8990be5166644985988fc322542cc47bb91221662273c87709cd128643584a082af1f840ab40058f760012a1cc67f04a308941285437831607ae30981eaa86b171c30ec60d0c3950cea148643056e50c600c8efea72b17449ca542f831e07f29d4c6152751505e2f09416a67f186499f4ecf845a3b3a990c22726414c1e11793068d8b08b436252ff845e4bfa3dfc22f0f7d50b633a8bfca61708c4985542b8d22366a974c22f25d11bf611786fc848708ac121449b890a126a397c56d0e5d4aee11792ba82c715bc0b142418456090211ec22b0479097e116825e84c308b413042b7845e0ada313c6150c4d188630a862084bb08b412e425b845a096a12cc22d04b1162e2b4858a8b0b15a42c245898ad21622299c6170a6518a630a8628895f121c25742bf845e0afaa14c22f05710aee11782ba8a6b185c29a45318c2e14c229bc6170a6d0e3e118838ea54f08c4953542783264afa100c619040107ee30c81fa83fb18640fe41ff8c3207fa311c5d70c454cce1179332a63f08b498f40b9845e02e2a12c09b0d723b62101c6190405129625285b6a74b07a42f7851c89c7128c2ab84e2a683171c30681af274a4d02a11c4e90a1d4e6e0c2939aa843051404d541f8c7a1ad224ac5690e8a1252a0ec3b5077a4522a0dd3bb0ff950660e081c502e24ef260ac6191829504e26585b6a81315cc71f46238c2a156c31153e990de1f940d48595030a12fc5e2854b27d14fae3988770a7c319ac35b53638326070a9acc7310ee52316462876881db03b40788022a5db4e340d348718412070242dc4e90fcf154428445838abe0862264c613030a07aa201c60b02d64e3a11fc22b047d0d9e24e88870b064b5c1b385d30bb2177442d840286cf221c24e83f9093a160c44392d726b2108c3d587a315a632941b38615256a18843f3846f087610dc5e68c75041a066c3aa8381148610cc0348e2d1da616dc264809a8fcf1854310885911921f9c0b481a700d2157c5214583893a21c497685e10bb6160a976c49d110e0fe424e887126b2108c443936325da32929b1c7a309394bb695a821306ce0e0497653598f46320296bc7a30f52329a963c7810efe193a76ac5530a1121c63d5849c8ff7232443845778aca05ac9c792d70aed100e6488c7d193a2b3c03784030ff5216e42d84030f4a2b4a42dd2c70f4a3b52401c80310b611ba976c43323f1) (q (ReplayFast.packedGroup 6 0x1ba63e88621192a14e42a8806b19361a0e24f947687130e2464e862f8f4232821c4c38909cf52fca5b8ca289431bb437586e90942139a306c0bf091a1276434800487af010c06b438b8166008a1c4ca030c1628ec04783890716082c51c83d7159e28fc0b58b550af222343fc8c7887af1e849eb861c87170e2410d94010c1618343d08ad3179a072c0c2838b0e624f6c46383fd083a233c443843529b10e2e3aa860b0ee6177464a8c810a8e22fc63443898c1612741058b51159e31c40b58189299a32941058a3f18e225944b08c7d00af0fbc227877d039e1d3c308818902d6182c2b281ab0fc61f9441e88d5111e4d2c96d83d507ae1e640ee940b07120e2c02b86830dd2030405f865f0c5d3246332879296a3182c3d08a4315a631d42a6816b0312530445188a525b64e8c2bc93d503521cc41fa806b0ee2221c3588c94893b182c10d8105093a1cc46488acf18e205ac5a894cc9923324455081cb158b23342138ac499231e84305816b16a24d841f78c74893b086c082860b093a2b3c5e48c71194a05ac5a8845b1192535c20e87ff27464dcc1fa935d110d12763d08ad3020a182c0b58b51093a107463a8bcd29a2320224ec16b0c16324421a8c75179a32040e581eb273a1ff43ff92a107ea4b6c9d188a1110e06a430e849d2613151c64a4c9188f231d45e68c8106ea4e741fa888698f34f3c63e4b5582d6066c3aa845f07ce182c39887710ee61a642ee8c7d1922534c0e7854b00d610740ef87f30ff64e8c9d94a398c16228c9a592db14722d54398948c96ab066c3aa845f07ce182c3b887730bba2b14a6981cf083a4da251cc8a527461fec45192db2696066c3aa845f07ce182c0b585790e621dc43b986990bba534c20e81df039e28e45aa8c7926124ecaa69c68b0f2611e433282950d6d50065678bc902d6072ca699401084e31f2a6cc37508f1534e0c2816b194a1d5430587730bba324463e8bc508aa1ffc46493a3083a06a4a69935d92c6259c3c987710cca1a9c9ae54d7991231f2a6ac35f023d4c26034806b110e4c2463c54d380de221aa68c44d1191533ea348520a99b0fbc9b054cba7764e8c9bcc1a926f206bca64c39b082d531e1f781aaa7ef10149fb54c5815a0aeaa61c18107c55306303861c96ab31e42a48c7c9407023ca3c8a8f16ae280c5ad8b538f362d72501c5c1041e2c840c2821714064b8429c816d0fa22d4c03581a90fc61544950887911a62d52a5fc7a70f42329aa5ec35f01ba047aa5dc45701ba07baa5ccb590f4e2d6aa5bc79b194952d60e894b388a207b2a3ccb5926ef1e845ae4c8d8d521abc3274c85a5422f12563c0df158e147a641c6b10eed317e06f81e8893b019c0d2849d26ed2f160e8947896a306240c28a3704162f0251dca3b159a171c64e4a3b8b8216ec56747f190d22042047c7f1011e176c95a808f0fe22d441048bc5042628ec2ed86210aa2321406f87d11906127c29c81cb191a1484440880518be07b2a58c1cb255952be0e581eaa95b12bc2db54ab89161442259c5650c26062c95687fd09661ffaa54c4ed0a21529e0278004a94b02a406b54a383260712a50c4a30a61527e60a88d0a93b10b4a4dd2c70f15526603f8191037d525e0e581dea92b01fc0c89328a92716d40e05491808a523e339849aa91b05bc2bc548b81be07b2a44c0f30045521e24d866f0a1d5216030826091a7127c4695483a8a61e42a40d36d0c3951fe04581bc991b1bb4646547d81160712a3dc6ad0c9d50fe2da81c4a81f063c0e2539fa73e15e29f5d40b273f4b6c645c8a30c39322622681d1286d321e3a8838e958f17bc0f4449d8916502a047c49d273e023c51d8ac70a96188c6414ac7893a4e7c9c4939f093a4bbc645947d158e023c51d8b51190e3224641806b0d36189c2a88c85093e12fc437887525b61f04a1f4c89a73e188c24ecc89281e12746438ac716a2023c51d8c890a9a506445285c70e824e54641806b28f531ae0c483f727a91276644940f158e32242e38b5102d618240478a3b0a9a506445192db2816122c2bc8731114a4e8c3fd93eb158e12749bb930900ce31ac0c481a8a7d7320c03593b30d324faaa3ed39f158e171c2e68c8925de322aa3dc7fb2746510aa3cc455099151de0c280df035251d69d19456a8e7127c06f947328ad5116a228578a8e71fec25f53b3898212fc2b993b2a8a717fc2885411807e02529f5cac70b824d9c9f58578a73f5044a298539011e28ec563855b0aa2320c642806b0b96127c9cf8c8b0d3612fc43a87c116a251c60b48401034d50fe0b5860b27d350fc0d3539fa822514c30f939f190e1d049c8850108661e4a9cfcac728a62d440b494110ab6320c2a88c85093e183c2e5808f147601ac2b293e90e921d546358189273d4fa6a298b510c162b1c0b494110ab6320c0478a3b00d6187c9f4546f80b20252a36c18511a7037c469546b802605d29f4c5cb0ee61ddc398869927d215e2a34c87f1001519e9638604a8cb16c427054638bfe122c28454618a12011424d5411a8a64b84a08545f8082035aa2ec4eb0a1116662cc92f7097d4e7e9cf81a8a7d34b6c9f4545b803205d2a2cc0390a15515e3ff887d11a5514e0478220a887174ca01874102ca4e440d4848b0b2a12f2a1dc48b0a254d76963878c91af06241fb81ae8f73127c28e475f8cda) (ReplayFast.packedGroup 6 0x554e23583730422014aaa8c127028214caaa7c26b04e244aaaa6c40f2225552e0f9954aa9ff53fc67b554b816203e2aa4c1d70c09551e3388240aa8b0c2c23c539f8b764e7a8ecc7671f3510363b391c088131034207840923a1103693c840d23b122a63ef88a8aa87081c0fe46838b761a0aaa0c427119954fe1cc91c0aa7b10bc495553b8aa21882a9cc215256920ee399883aaa6f258435a55359e6a0b2c798553385ce4462a98c043047954be5c380c314d554b636782bcaa570b848ed5529a29649a4a93c93f1f39549616182c9058e44ec919893f1f19548e057945eaa43485c20791f6aa3f47ac8fd840f2341547620085cd02d24fe406187e52696076a969d2d303c1322e9a58c8a90774f8c0b7888d10760f1286cc2af21b1546e8929173059244e2a8ccf5f22e60b8489c551781721b3ca8ad2bb0c09544e044807f004554461679012aa1f09dc88150d986a6444a848d0d907324242a86c29904795236a468be2aa171b3ca145509aa12542c16782cd1f2d542e8a182d51e9954268de911505ce3d9aa83c18927a7171c9e95503aa06541c8f982c32285541e16482cf224d541600c817caa0746f48cf82db2229540605794e101ad53fe3d38cf4a9fb08d41f6913aa4a7494ca7e9147076a4072a7ec3b307624162929d237209a0ef489d5231a9fa494c3b19230a9fb1d9c3b092369f2b3e343b38f94a9f353e47a682c31ef553ee2df83e0a9f30b341639126a9ef3d9c8cf94f585b24452462c733118953ce338804ca9e301040be54858d2252120f2cc7d018629a20edc1db0bce079228fc6870eb5065628f85e30c3903de2d98195033214cc07b8022a9df011c2c554ed808e012c2c245e98c661be228dc5e90a3553ae400887f0ffe184c06f849f0f7617a428e54e98b9e538e9c894e3272d539e371878ea9cb4e5c9c8815d29c701240ba54e1808201142c240eda96e03b2a6fd2c70f1d03b607692e5a96e08040ff819925c924fe021893ea9bb02a407e4ac98a922b22a6dc5ff0a1153662d185b309c103ce25580f30a65535e16d911aa9a74c0c12754d195f2113457754cd8f3a2a72a63c6430e8d52fea0d8416a96f074c0ca81fca91b0e145f647f18fe212320b1c1d302c528de1c7872d0e521e3241cc579107228daa00c6e50f1d1836060860c87834f8c0b78427070a0f029edc2d905ce411a9ecc79d1a5d4f4e0b4860927a64f3a9ebc79b163530763cd8a86908730744218c88a01f0664807409d82d617040e5809ca7931a6c3cd8b0aa7671e6c54e45998c1e127c2cc48c58b7e23142bc539d8c1606249ec537b8396132246bc5cd00d6235a60ec18b1839214642887e090874d344215373a99e07c29b6c06b084a3a8a60ec44d183902760c5809d286d136624f84d8a6cb15e41e0c83907814d86647935d9f160b348d847cf8da61f3a9adc44b055e46da9a0c5a3256948ee660879d19893f2e8d8876123553246648923b1f96468c1718f64a4770b0c16c82d71ed53f2e16582cd1efd3246648912b1e960b448894c9199223d2416e91189e1b0b0c16d82d723a53a0e16582cf2419324616382c51ea1323e16182d91ef131fe4b086b318f718f43a34c79a4223e2c16891b098e7011c637c6751e0531ae635845d08a62f6a635cbcf08aa32a25e8cc6b089e116c5e84c6d98da33dc6888453196931b66358cc3089a2f5a635c457089611645f74b55889a43325a8c79b1a6d2b3630393c89597061404e84c8959301ac9a048db893e236a562c79b15dd2b0e3cd8b1689b301aca3b44c789b2131c2db4a3b8d121a1c2db4a398c0e15e251bc42526c9280e0c2809c92cb4b1c4b0c667192125061c28a5a927f19c418b8f0291bf03d40fd488b8c3211a20d5c189035520e64458838907f413c2b9923a87ab06241c2844f0e9e505441f83d490634bf441848cf9e1a3a0c0898fca917f05a4a634877830a2f143ff876327464f52375c1df0dd31fdc4274683a6da53022f9c40502ff01a40d3417982fe002c0bc4389a54252c2052c68b04c1014e501808f0712085c1078053159a28f45e3818519421f4464785cb00d605a40d487e325422f1463d4053811e0e2410782171406014c2f9879b014a2a8456881cb09421cc456285bd0fa22b22052c60b02d617040528bcb09421cc42bc888d0ff24f3c5e140a58b8205ac0c2868309061cc42508c7f0fa22f1464980a50ffd1a0e0e585c102d6182c52084a10e6215e444192a10992117451a45f3841e085c5698a43179a120c3748733194d12ce39884a18bb22cda241c185039617040b5860b288a15e4441888d25421fe49bd81e8814b4e8c9d8405790ee1fba029c565041e014c5618aa10316184c569874f29621ffc3e8879b15922b442de92e10f76127c2a88aca80a7083c10b85c10dd61e6c0298bc114362f0c0e78057084e231a02bcbc3128224fc2e0805680a717040b58053146e31cc2ec868280a706140e586110b8205ac30585650e9e116c95688c90ffa1ffc9a68805083a4d2c96d93a30f76237c0ee85790352120c39884b300a61e343bd85f30f32029425046eb841e2f343758c7518d61f8c9508c8919011bae0c285c102d61bac3748c730fa2324c03581a90fc64a846448c7e8dd317040b585d90dd120f60f5935b0af11bae10b8a428d071f443108c6d0a721544035868318dd)))) (q (q (ReplayFast.packedGroup 6 0x278e7be8f9f05923da24e0ceab1db244cc13491809353181c96994c092bb0a6cadb4937839e38f2463c8c70f421eac32795bd139a24dc4ae49978bc215ac2438755032616da4aec7a1090a003c01089e7127a55ac30489e102fa05bc4ae939f0e1a1bdc80a495d801e008477f89b1084e401c80583a708623c0c80049378c9e12144f3893d2ad618244f0816f126e5304451934b1362254e21381cf03bd24de2428489090e14e42a3854d13a224dc47c45878b0e506241fc3af073a20fa341c68303d520f60b781cb107924de2ee956109bd231e32788c71381244e215926a918f193c4ae95bd13c600844a9891313523bfc4638997070a0fbc49b8dc5890a55aa49bc913001e00844ee817b02da4132463c64f12ba008477f89a92b7a278c4a987551226121400780212ad627740bd85c1126e109c0e78dc5118e11cc39883e30b461dca6e2c16d084e073c827905b073a38f24a9c9a9040e254c49b81cb0bc21214007856b0042121c2138eff2ad627740be816f0c16077c3f792a11912265c3aa81930b6e0f8c2398dc4a8f71774641495d8c9e25744e0c9c10f462792935c16f0c164ac2926c30b0f25490e14d877092bb56fc32795bd13c6003c010801d002e57344d48eff248611c437b924d24d6265c1c2895d2b82557c4b3526b8912121c1ef875507c6168c4f287770dda4c7ca3d524d935249344c1845313c94936935916707324932921c0211dfe003cae689830dee27943779235a46a490c8a9839f24c1490e1cc839722c125761e3801706de257412f898307da09248c15235a28a48d41d59242ab9b3c0c1b78242ab7f193c23f95bd13c6260c242800f0042007400b956b0862277449b95c112ce05f44d482af06ae05bc81855bd8f4e1e6c4f255a3891215ac010801d2a9151ee29b89d4914f02b445344f181de13c429944158b02126a209c4150be2104aa1ec6a728f538f62e088c69c2b1a14365864e992f185c30a86191792325c0718c649b4f02cca1e4da59b4a385471e833f1b4d38e60db95a29b1f363c71c93332b7a56fc70f82d71bc956fe16295beab7b38bc6f482cb1c2938e6ade95cd05ae0b9471c55cd9bd20b7c70055cb91465302ae4c7a11901365e1668d96ab8f1e7468d55c5800e002408155c3853e0dea6d1cda30f421e6c6734d9d9b3a0b8c70255bb856e50a400495ba90bb089442e55c1845e0aec3228022ab7f0b0c6fa55bd9cc238bc16d8df4aa8f010caa355bb8c6609026e9cdd31b9556e605682b69ba7374c1618dceab6f19acad2c043048136666fc85ab0b5a16bc2ce95a51b3156d671582e11ca956ce09880feab631a2c12d4d8fab62363c6cb82d71b1956c6ad88de905ba37d2ad8c2d905c638baad7c1d1099156b6335829d007a0902ad5c80f0f8e01c2ad4c0752b4f1f1c40755a585ce399aad1c6150c3204dc10d55a18c2e185426d812f0ac5567e26d8096ab3b1e7467a4e0f942e1e74509409d87ea0272706c68b04bd378635f82b09b5f1feca034da98d22096a6d1cceb0f4e33a26bcc2631b52368c140827f1b5e39a46bc4d8180c209626bfcdfd1bc23604715826704fe35fa6f0cdfd04c637a46f8826d050a37847348d7c9b03098c132827904f6383c7348d809aff098c6fe8e0d1cd235faacdc05b04b9388602d82589b4b36947104e6980b6384e345825c9b631bbc3768c289b5b041c027807086634af43cc432f865e36b41988e129b5b36b4719432f9b6239a41978e3cab331124221843d17b5565e30a8619043d563e5a287a51691394e028958e9c270d1c1a18da71ca638326d6c333065a36b47298e12ab2b1a4412e55918676029c158425180a20942710ce21064e36c2705c6170c3256426d2c6170c320ca419683331c16369403080a90205564e02a83452b1d564609180fe9763113c22a8bb0975f308c6188455175d563e340824eab1b185c37d558b97b2337c06f8a52ab131e7452855878c2e50aaac2c0b30df953062dd94c0ab0717dc3c74831814e0c9c418836cab031a443624e538c2e18640598061020537f66fe8e531c5609f46f8557f8bc21dda71bc3ad0762458a6fecdfd1c6e0a046f44dfd84f20a1c6fe40998bba178404c557d80564a92abdc06500c214caabcc6c905f24c1aabbc031254920c641882b0aaeb01d4ab9c8690f9155c6ab8904d076e44eaab8c3a1073e407a1eac3ef07a955be2ed82132751417e3948394a0a7414c82f914d074a48ba8a0c3b10736449a829d56f20a60ec48a0556f87320e6c812556daada0ec41cd9142aadb45441d29232aad7174c3a09390aad3125c284475f8cca1d7a058c15b0162008aab3c19b08be082c10055658baa02140b981beaac73dfc89582e7241943f6a1482bf015a0c82863d0fd218e1c5c87c5561826e0514285555f932e26a49ad8982aa1f003400d80d68cdf19bc339879296831a745a04ebd8d362d02755cebd04fa09c41448eaa9d7b543c141826b1d79543ea878eaeaabb55748e8915d0586482aaaed55d058a0b5c88f555da2660b2c8d5555b8f4e2daa7c7d55b1f1e46d41718f669f1f0b2c1668f8eaab7445489e82d11e993d5e7ab915b059a3ea2aacc2c106f53d5e16882cb1ead555e8e78f7105c64472a99d5572a663dac1678f50aa670b54a9955579f5a457c16691d2aaab555416882e3224155567ba82cb1eb5) (ReplayFast.packedGroup 6 0x5bb62f08193284e2abc3aa9417166e4c7414f8e6907c955060e79540add70844af656e982d62322b73c1d1087607b2b72c7a11aa15b8e3d08d02adc3263ca4bc1930eaa525ab6fc3eb08dd56663768d1c8bcf07bc0f685910bcd163643c92a1158d0656400819510fe16342904eb78e86174c75b4079ab3201e2a5dc20d2975238e2ee88e2947316ec51c55018ad25402a75c53f29d5234e29f88d2a88b1704a2254c9884a5322b6ec5930f315b6e3a09394adb3174c3a08b368b63167c2d856d78f561e8453c56d58882112468556d3852a0dfab68c5432d792b361f78accad9f0ff456656cd85c23d42731c7530eed36766ce8e62ad9719ac73f56c98d4a1ddab35cc6f2cd63c0a7f3c489090a144278bcf1702263f9ab63c6ed19b95b163d08d56ad871e8458e56c18f4235b2255c4e909555afe03483f5035d5af643c92a101be512e0f781ed0b2a512a278c55709e15a8e2e296a2ad77114467653178ad64c5ab5cc5470a9a29bab5bc1071f555ad6288851309d2158ab59c1932cdd5ac631b86490e8d5abe2b68746ad5b13a429a56ab8dca1e42b31c4e92cc614da9e5c61727955aa628284ff0a615a9e1fb8cf8958f037c56356a584aa585a563cac70b2a1482a59c0dd29a952860e894b28a9f13a42a794a0ad4710049fc434d83da0d3441688008bcf179c30e419590024a8443f88a1032952ce06e94b2959b05b456656a188523462b4fc5a90322303ab4ec4a90b6d4af695e81f0a87f1684a1f569b8852023ab4cc6ed17195a5e0b58578983706142008c1aac83003400f8174a59b5904966569580165a4e31a8efead230b3c858568f808e05f2b46c2b3049d10560248414ad170b9c86256898cee126ab43c0d30dca59a2b42c047047956662249598ad0705b45d25681808e582ab3fc0bd03c54fbe030825e835b06b49f79406acfb01040bb53738a7a127c0719372acf74e2c9fc53858aa64e1295dc6c925754dce22886f126e559e636b89e305aa0b848d0544d893e5132961c185258607a2b3bc235229159d602c802286931ff440093bb105a104c1a48383048e0f92b39c1cb27fd521ea43850aace3022c1b881c505560a840c880a4a5f7157c97d566f88ce0f8ab36c637004559ae24b858aacd313a42a9850ea4d70744935566781860782b32c06101f1598e2d286048c53176c31456618d3a30fab2fc7590949597696a81c295b7037406f8adaacb70e7420b56598b9e4e5ab2bc7d7023d59563eb811caca71994359565188921104687564f90ba0144409564dac9a34642248d36ac9b10ec22a8d54ac97010cb055649a4c60edc8aa5647aae2452491583a520b558161159604ac8b1a4429b56438c7e19243ad8ebcac8318e432086b2ac7f18dc31f86b29d9f0a8476782aaabab18fc243864509125752b1ec0a92c77016407c563987ce0f7c3ab8efeac6f41dc1d89168ac6b0dbc23f563380d630fab18c4db0d7158be0239488ac5b02a407c562b85c23e72b14c2d91f3d589e12c825b00c64ceab12c0b90c09588eb118455089a343ab11cd3708b633d2b10d1f9074247aa95bc2ab05421a2c95b561f8ce2090a253c5a10b460f8a041c4a701061382b0ec0df0a39586e02c8092ac33437c80981a51d4d585e1ef83e7032e3bfab0ac18518bd584eab69063204e58461cc9054ac1f167430254898ce23c0a077c0ef291122469b38890ac1b20dc1e2560b8cea090ab04d60908aa117466056099a6e114467453f78ffe4e8c9fb44ab895614dab03c4512b5d5816117831a89e3128c27856038526580602d8096a98f18cca6355ff81ba07b2afec4252bf70abc20c5599888210ec67c4079ab3201e45f755f9800e002407c55f7815a008aafad1351d0646b2a8dc2bb0c663c0a75ec4870ad616da5a0cb410d423af294fd51b253e0b6c16191e8a53f48a416791b0a3cb489494f82c923c957ce7c585731e454786af982e1058e4782af9d21905aa469aaf8c59b0b520702a49c5a1292557bea79804d0cea1e2aa95cf2d1e3e0b6c7915497846208b41f252758b4e15b477f83e4a4230b1ca955207a40e48442b9904280f741a493a857324fd01e621d9496800301e4000807aabdb064ca3e5341a6820802af5c43d086e2deaa5dc5590c52167c2d185330c0207eaa4bc437087a2f9245fc189117d4fde2e693f691c71994471539f8c0e4e7a71bc3b51c6d3a0e1618e8298d7062ca5d4bd197a231aa2b3c609292d055e2b38156882b19cc20a55e98d0a0c02aa1c18f2a85543601e950c846f02cc15b4223844608da455c2f91155579e17c88acabcb05b42e386070af2220c95084c8a7d716ec30393eaabc7173c2c255398bb654e224ac5d10929578610a9388a9ab01aca6a55df840a063c0e28c15277945ce8b995df075e0ee48a855dfa4be4a541d9915ea2e749cc8b983ab2529577604586b6abb716b430247e7890a12243f355d98b9e4e42937c4890c8a121c31f85592bb14676937921b04da4672aecc6f70a61575e9299067073240aaaeac6f70a6d574e14c82409d57180c3c749c18de21bb44c5489b9d56270444d910d04f63b12aabd4d925b93d5e7ab9556aba310c41b9847e990b321444155cf846654cc1729554ab7f0e64adbd561238e0b6c8d0556185860b3c900555f8e62522e2de88cca83343f418d483d8c1620f2935c4552915)) (q (ReplayFast.packedGroup 6 0x1d549955649ac924abe95792870dfe4a22b24d28b251e1c549494e83ac923c3474191a2ac9344ac8af82c92231559e2e08185039605bca5d8acb075e20f2a1bc5d32e9d506e07a95669de33bc46605379a9624d1c9b44ef1aea6339c778847108ea10d4b248cb308be5bb45ea8ce915be07443be937906de3194a1b90d72b5e1ff49dd841728360e64639908ea6f35d4c67384752c9232ccb768adf1de211c49bc8c65286e3194616873f009a0ff4b3b5379985a5924659845f17aa5d4c67384752dda2b7c0c28ce90efa0744778843506e6293c03495af0ffa1ffc3a093bb274633842e09378ac935d4c6738ef108e20f1c39c838f070a592461683ed2456109c5b55649aea6339c7788385078e1ce41c7874119c233a43be8471086a0dd41b78a4f18ca1094915941b02ca2dac0e7860b182e030cba05311831e0714aef812d26214db63b39724a4c709fc1399106a49b4654133915a916b5bbc45a96489de311c423a936d1de2339c2388475249a5d6c56f84010f260c2c63297592c5e5d5c91892630752416abadc793061658bca8681bca49b11c4b85975d07460ebc91bc3b922753bc623884750ee25d7c632836f06e630b4527924d2eb63bc456f96ed27fa32cca1f83ed00ce5c8c91b976387465c2a778c3fd00d248dc1d18ef12e465c2a91bd2371dbe0ee4b91913aaeb711c423a936da6da0eea926c4712eb65d7c632847124995d7623897612eb95d7e3b8847105825d5cbac975baeb65d74baf936d2ec35d841ce83b322795d868a483a724555d7e238941b20b55d76238975b20e25c2c9b6d36d1e095d6e71b88b524c55d6614d823eaeaf10bc5b5536da6da339cba9c79b19d15c963b19290a86f10a45b5536d8e521cac3b985dd19a64ff456f87710c7a18d49b694372b670a6c35b536d88e211d41fe8c2d06ea0dbc14f8a4f18ca4db466054378e561ca49a18ce127fa2b7c0b687730bba334c3b8863d0c6a11c4b77815d02f600eca1b8c2d06ea293c0358ef11d620ee4773543784c650dc3b994c98bba1adaa1bc3010f25506e23a941b15be06f45579493196655fc1f6829f1859506e2388475086a0ff41f78c2d19660dbc22f8c6517aa33a466084250efa07445e2900b0ffa4eeca6453698c164da2981c2090c512a0e2f08c82950307e4ad94a7f8056094498192a494e70c1ca864a678cba0b9cabb4a598eaa0f8a526caaf284e00ec0be4a3d88a2581ca0d95fa93ef5d4c53989f7150654e4a1b4a11ae4a08024fbca8114b2299cba98a7313ee293451e8a830dde1e8453f85d9142205e42138169256a11cca9d90758df641ba51ec9f7149a1d54ba98a731506114c37787a114fe176450881790eee109c0b4906920ea1a1499c843120720abc51e5755841e4bba540ca810f362a0a52cca6714222964541877d089e1d3ca0a93bb11b21e643778a4cabf7073c21495faaea71e8c541575180ca0972ba7c78d2e9b1dc43b98687258d50de3d08a7e90070fac4019436ae9719943b85749819a0354011569b88465a6aba3c5070b150eee1dd900b21da0ed486b43bb877640241d7901687770eb41dd90e0ae8b19a424d5743896a12326a9cd530f521e9caaac79b1aa954ce06b80ab03f549160088009012d458e8b192452a660ee41cf9058a2c75554ba19163075244f2ba1c3a10776451aaaad01d20420e8c8155533a48a413c1d39070a48b0ef41db83a52489512600880090125093ea99955505d20b4c7a44003849e000c15841ab87e606aa2b0c56128914ebe2e593aeae831ba40f1573f80b25372b9ec18f038a577cb9dc12f03a607eab9cd00926364322b2ac0df0b1a5952b9bc2cf0db525064a08a68ad8b004c00c80fc9aa7354c3d187ab1ae9354eb628d52ae6b30243cd8c0aae67056c0eb5731886258d2b96c7a72e595cbe115822d0541322e2e286091916159ab95c2112ba1315eb958c572e5b1e8462d572b8f4e1e6c62c434d839611741a648a991520472b94c2ab0546016c13057278caa12dc0009573aae61232b92c5e1016307140e08059007602c2b36c22b2cda090ab91c03d2e4319ac121571f840e11f2b8ed47f011639fc150571b8ade15a40be57198e520e3ab8bc18f182a07ec0a881d327795c560e8818b089a07c2b89c04f004e041c03a56f98caa5be442e571182263a8ab87d3e302de22343fc81daad9b016404a800901f9558eab196cc8b2b16442ca84be8347172c2ca81a3097d32163cd8c6890ef17043058877190a5a5ab86d70d0f36319ab86c08f0bb24ad410a96d900a55c2eb859147248a0eac91b570bae16458c1cc9262ae170e5c1cf9154a3070e141f69182ae13117c23d5707807a5732b82c0a1018d5c0e02a832b049d5c06894914f04e24412b7fc3fd07fe2b42b7ed01f07524552ab1d6fd2ac60b5c16c8facaac75bf47c482e32ac55bf617282e705b63dfab66d6fd2d9a3d2c1749562ad9b0b7cb6656fda26a3d6c16e915eadf7426c80085732125535699d94ac8da31b44a1454bb82d2232246ec15b02e917c62a594d48bcf03d4a5d454383de07b42ca85970bde17c429188dd0f3106562a196d1032a22842f356f9902a2184246530d8016002417d930d05755bde01386532deb12dc24642ff85fe5222b79c38d071e004c31e8260ac6701a4b1956f1820a5ae42a58d3eaddf416c83383b9203d) (q (ReplayFast.packedGroup 6 0x42588045210e1b5c1608717004a5d64539828d217642dc74f909d0eca19fc4584717808a421c36b82c12f2642acbc88717116d42d602290871d870b04a0e4001808a421c1608001283a42ca000c6d7008a421c85a80011d86098c14d90b70ca60a3484e867f1d3e12dc857802521761d94458c6a3116221842474ec3808a421c1609685008a421c16082292176400c1da90ae8003011484386d705825e4cbc88043047a0b0402290872156000473f87178cd61c5c85b448f805a18aa000c2c1008a421c36b97932f22010c85a8e9f20060004859966b2d11000601482630582011484386d72f265e44021848f10d21f2485781a5000212dc85b86598cd622da247c0290582011484386d72f265e440218c6f2176196424784b71d8642da85ac045210e0b04ad690b7216a1c5c85550f1807a08f285ac045210e42b6160950c9f930254753c01101ad373e09c8dcd8072491406b40458466055436b8045076254425e6c0d709da1b5c284439181ae1e14057404585b60b3c85582e71e6a011474f81390072373c36b8dcd2d220b0406b801902fa05d42ea80af0722140c3c2939087230b3c1738f35008a3a7c01c82c105b642ac09c86d701ae13b485a8bcd248a0a7c38a97a0808b0b3c1738f3505b642ac32e86d704660b04033802b008a0e440aa827f1d4e400c02090ad216a12d47e480d709da1422856c0410282035c00c817d02ea17540e293910326417c1cc90ac98230a546084fc9820a049c0a08fc9216a013caba9742808b0b3c1738f3500ce1b5c7539003008a5e941d990ae808b01142c0841502fa05e40c692dc9e6702a499a4ea784660ec40aa400180ee00040278105294a3f221c8d7a32125055684682cf215d0096160822918e619d463788b704c60094025803d1e665e4c7539759051a5bdc85c901321e25e6c87b96192152089c05184810cfe014403b87c305661ebc1288155078e0e4486956f785aa400c85990b7215e427425b96f7034a014479cc8690f9201da799c26305823c74bc88f431e7e39d4bac828d0cb63d047998f39096e01440d2957300ed5e66bcc8f3b1e6a0b4c7a157a7a10e4264169908eaf4b42ec16790fe9b9b37341678ddeaf4743c416790b2aa23544480157a1a16e0b3c87b5691af420b94b4857a1a1720b2c8744ea79d4e0b5474f55d3807a574abcfc0270c555e76bce908705c642c2bcec2d1059a423abcdd0f7096e43c2bccd79921720b44874579985d20b548585797af2e43843b390faaf2f1d8c3b090dcaf2b5e5479a82c31e615e5616c82c7210d5e4ebc982e105aa42aabc9d0b9058e4312bc8cf371e860b2479a578f81164afa9f2d3e508dd5d6e21d81d12eb5512e43d87fd289551962ee9464990717743aa8c82af1b4c7c3b8578b80c203f2a77c04b29dd5e26305816b0876108c464500fa01e16da0f7c54b297a03743eb87db25421fec2ca81eeaf0f127c29f8520af0b05aca0557838ad21d04ab584fb0f155e0610b93c4aeff08349e2577d88a657eabbdc21725dd5de63059696aeef154428557758c1605ac0ee57738dca369abb8c5d72edf083c95a549b8bb618843a0956b27fa1dc43a986690a02526abb6c6e329355dae95094ae8427084c9774629842618a2bb4c7530ea21b8abb2c0dd2ec95d9e2f095deaecb11740f6575f8dca0c72baec5e1011a022c9de87770ee615bc3338a3b0d6d5cee0c78205182a5cec9de55ff888a57fabadc3fb2eaf05b45655741831a4df2b92c6e50865520e3729482894713a496484a30a16048c26f570da296462c13291faadeb14ac37d56efadde11442298bbcaddf2ecc22e8c46869b03741a644cb8b6e132c0e2489f846208b41ef462b8caa5bd2001c6810d820ce400145b385661f2c97c862b113d16ae2d5859f0b66169451d829f09961adab4fd1d1232e0cdc7f94bcd892614225e3c09125b92f065e38bcd17825b643cd8bcaaa2b02e43649514acb714043c94bc796422a84b4f8bcc9437286c5e1c7ab011d286e23581690c12171c0d08a1b2e1a10d45e58bc3039e4f3c21387ef0fe621249d188bf17825b645e68bc702f2014c3be88cd2cb6402250dca1b2e1a2f2a50dd7252dde11ac0b48609034205e4029900907fa221c1ba8a1b0a9a161c5e1572588d60684b92805308f95c96b868bcb2ddf1d04b77570d8f3a2f32b77c5d3166e2f345e0969f87aa2f0aa2ac39924ad4ab600a801b01f93c1e14f81bc9957063c0fd4c8594ee0d7c6664c698e9a062c22685c901be0744a7581f098cf3cdc0838ea098cb21a43e4807298c706447834c5d98ba4222630c2d52225317685582cd1e6d2f4e65c8bd3089a32aa560c40f066a0f4c6544a35831a5a7a46bcc6511ae2b0464282151469235e46b8c64983317645dfc55f0c41235e46b8a349697127c30785cb0aca05ac305944503521cc43f187e9111e4bdc3a49455280d28d604787a318d1235e0d08c8508d6014ca208c5d11ae319c0d08c8508d6014ca2085391696083c5df81cb042e17642a88a3500d6172c0c28c6318be51cca7586991831235e0d08c852dde11ac029944111ae31762ad8c6091af5bbc23588d718ba5c3463448d7990a085c51a8b4b041e2efc0e588d70fc64a849568c688fc31fe43f04c85a56a17646428c66addf1ea404756778d0e28ec262849b0ba61ae2995c6b70d6a) (ReplayFast.packedGroup 6 0x18544b589690fa232541b387710eee1cc43a0873f0e72169c3a98ca10c9e4b1c2de816f085613aca2393fe86cf01cc2ec86210abe290c123808f06ce14e4a9d8c9b0fa232544b4896b0d321ab435392c70a3a1dcc3c587510859147624f87310e82328430585bd02de10ac2bc93ff1106222444685ef10f24bdc3fc851d280e041c0ed4c758bde4eb2638cd8329a92f0e7d787011f5928fe1f9939c90ef072c71e44e7a882576433484cf0d6d091e039846b25de54e4022805280e701cc27385e1147e4ff49ef8755194a31c463a8247042251f49be888707da059443b8c80848f2f0c1234f41a27609948f54ca5848e1e8465246eb884e073c3759414994b32942738073147e4ff43a887530ee225ac4b48ca12ad619a4a4e4ca5848e51e465286090b7605bc2a6861d11464d2c4a995c8994b091c3d08a4298fb072c2b3934703d528fe51f8c718f42091a51fc24728f21cc42738741194216ecaa08c80848f091c6388ca5147e113c63e4bc9a3e611c49254a3f96b2091c6388ca511ae1bbc63e89638e9e1df4a0a884b90961e62123c8d7194a091c1a7c7a3011d091e6528c7d08a601cc4b183831e8208441038a3f17920374a508801105a01cc0c98ca509ce1d54377835f07ca091c1a74f4192c60e0c039819309ce1d54a0b942712cf0f9414b8e6892c701cc0c9896712c63d0451f821109ce17843aa94172db2509cb768a4d2dd656b400c88871afe5d727a0cb5918fa3d048bf8bc9194a114c3be81cf221545fe039845f08fa5bb42734f41994a114c3be80731e82081c0e78bc922174dfcbb250a78e524a9a842d0a705024212651cca323fa4634132914c9947328c898826d2215328e133827922fd32769c581a892bb20d43f2407380e6023c4ae8073178525763d18ca4808b15a4ab5874128061dc49a184850cd20124b2085ad0ea61d4446e864f258e0112039c073078e25749bb80730f422d746408a1b87de541a43bc3852e7101ce039961910ed18be86493b521ad01ce43b80730c5e286c590462f88d6117c0cd862f00a652dc23e82012c724c7c2738a5926161dc2567c63d0eb23bfc1f1462f8ae218ba43bc07318e22f2443b96d909cd21de5ac8acf02d2117c652846b00a605e463e88d708a64032039c07318e221dc5ac489da54617c243bc8772db22b3c64e8ca518fa11542138bcc90ef2b3c65281e7194652e463e88770802115444e8c9c80e701ccb0c468388aa52ea039c0730c5f139cb6c862e80e711ac2b8860700a6139cae493770d061074039965714721cc459b85dd0f424c242c38b5ca6ef1e84569468388f610d4ae481d1030a56bc34187fd25b64ddc3988b370bba1e8498453778c0e16ecb4b9376acaf220c44692a10ff2159c5ae8bc5169d58663d08c749437286c55043c18e660fc41e054818e625502039c57100e54fce30481cb29024fcaa88c3f30312543620194a7a7164f52a3ec21128f95016035849f01c214fc08f94050a414f960c483f327ca4eba99ad18f04fa45e2972d2631d814b0e1c283ed245d43ee2ae850ea1a345ec7f1833723454276124909ca16f171c45f50b583125afa859d34d191142ae12d8d8104b218fc00392e4a13b0e14225918487c3109c1f05093a82a073c213884f0fee4da2462c16f1189421e3cd8c949f8f1e6c6504f41842a2d62750d4f304521e4a74ec06925d9231630588c49b9f11ac0298bc1841e2f026e5c0df0b1a595a632c06903a24b0a5e6c60b2dd12d2e0358b4a96af1704bad495d994a2b3c6388b5907aa31f244ecacf16b217340b48bc1016b072c565407382da05a45ab4045816a1e2a000c04500020b545e68f3100e6424c281871921290e46160843284a3010c637908682ab0694014807680e72574389825100020b54164804505822f348448f3102aa425c0399001034a0e448428295263e3f1c24e909502820dea24ec04f005a196c25a9743021e31921c8d001034a0b5479882c9211200b432d805104e60e4484a84b51e725d0a1c8d0011b96372416081410736422c315839100164c2a039c045179a000416a8f31059242244ae8251058201047998fc7009e12746e5802d0cb6122c6e781a102fa15c42ea889d10d21f249c887852a0204140a08073096a425244ec02d1139089e11380a7009e1eba24ec02d0cb61204113801902a6035c09381411f8e4254053804f093a5d0a6e7c041005a1204113817902ea15c400c81530922035c43481271f8e029ca534bcd8e26000416a82c1179a3d0486e804318de43ec6e78e7f0c6a3c141ce90d09b9f0b040218c6f21f643741da9010979b000416a86d705821964bac97908cb30b0432c495d8e26094400082d505920b045e68dcf1d4239d44ae8ea49b9f0b04ad68a7321852f360228e9d008a1c4c84b82c100020b2484482d51e62373c26d80390272122c5e64dcf853e373a843c0d7003231de0be8175116317549c84717a92655fa315c3b521350fde2b8817c84a3196c00082c905a6011436b97a721821c5c131829905360a3486b8ea321ce428c01684b700a219fc315885f10ce21a415988b30f92094435183f700ed1d9625b802d2df11c5e36b80450e2e5e9a012c043058208f2000d0af008a421c36b82c10002009485d823d008e0ed48014717858254c4bcc4001808a421c36b802518ee098c85a90b30cb6))))) (q (q (q (ReplayFast.packedGroup 6 0x24cc84989a299431d546504ca3abc657840ba4ca18c32066c75e4c9b8c92193431b8645193318fc4634c958bf617dc2db4c9399260b6416691a499273e041618f6c985758cc57c4347868e562a614cf4f1ed20b3c7cf48a991521872613c4292ccd2f2e00090de9783352c3788cce96cb11445b74b5385225a122c3c6090b0d2b7e69b843919d125964b2878e95b308d48944a41acf6076a4c2c3ff08022afa4c1c3070451256e21c8d388bdf06142f748dba3fe1d8c91248d788f211fc095875b83f258ea1e7c45f079e083c103895b07a21e845b7875b15c521460238240879f14ec1e7874d8f4e5d4a1e7c3cf0a761d3467387a119d51d3629d956b090a1d049a187710ea21d4c334949d0b3326243d08980879f1664672853b19d20f3c529854d0c0e16ec662845f196e10d430e88a1114621249a58b6f084e305c0b793e68b331e843cd853b079e117c6598cc11de2293c67383850b322b7c0c785e126fa503c98d847f007610c45b5817d11ae0064061836501ae3dea2ccc1a110a114ee31185990a761e6c66b45998a764bbcbb88cd48a77186c46d853b11b61664a9c8ae28b33117c46d8cb70e9a1a6c1e78a530a9626142de8565031201ac2cc8cdf0aa2189a46dc45f0f3629043a789830efa18444c285bd0aca10d4977953915c2189c0c485512d8e236c66e4a41a5de32d24c2d38919ca1e6c9778ce29307331495a85d90f36330a4bec1091ce925e67be8f4f05863da24b8c971156201ac613497180d201b456c495b998221466598bc119d1179e1b09128895f01140bc43cf895e082c1e793c519d10f3e25785e719820f3c22f8b531965179e10593c4879f12bc1e7820b15c62b7c977879b15c112be1e784af0f422b8a257c4af0bce1e843adc189198a0fbc9e945e78f422dba29ac169201112be22f83d18f4232da1e7c4af0ae2063c105845f0bce1d6c4b485e126fa4efc29a81c526360214710895b12da5cf4520931101ea0f3c6108ca32e42582c3b843cf8aca0e1496191871c8e48bc6138c29167230c41e883cf0b7a127c428941492db00840be495b831e07147108085195225c4611973d26220fb465191fd231a5c84138919c8eb71d6c6628cc30f3a54e4660475b88be1d6c65b8cb52a721e74659475b8bce1d6c67587a1130e2d94673475b895e0f045b784af07821e744bc45e79312261400f800d095e15c40c7820b02fa4df2257c4af0bce33943ad85e10f3a338a3adc5e712fa25fc65f845f196214d40c7820b28fa0704b9e8c2b26364b0a2f3c5350416063c60a845f0c3215a4ab285d528fa07040e2962702e24c6c03e966d0bce23444b6896f12b64b0c8c1838507da051c7a045e7890a55acb2144af841612bc2f3938925e633422f3c4af0416063c9df8cd2895f082c0c78c15095e26044c188d119c112be258861908be082c0c785db1796179c0e2807d16ca1904325897d095e4bc49b5875a979725fc9b5964296cb082c0c785db038a5cec3144979aa722daa4bad3670af114ee67592ef19d114d664c820b031e30549df8535179625d44688c951926117c4bc853b195e32f466c909316cd25e622f8cad197633448498b6492eb25d429d89788a6b14e40c7820b01ea07ec30081d30a6614d42cf84870952577c32386f6993314e41058c990bce03d44c089831de25c5a64cc18f04164efc64a8cd30a7a336a64ac5392605324e66b8cdf0a7633a25e5c9770a7625ea5e0cadf16a70f545b549858f362612521d56d20c52906b9e93112e2d029615080a5055521ce130887292d3063cbc74093a5724b54049489d84ce47fa442c16b193d0d9e0c4838526e90d3e84890cc848f063c23181fc80e701cc1a782470fa2421a1a7c2470eba4b5c039836703420d3c12389690f36154464d44bd80d617240c294730ece22721a7c49f048e17241a78367148614fc03584bd10da4a8443c946d0342091c3ae807316a622147e393891482373c0394b5396a6091a521c24700e6324c52187a92f02023a1b3c24717960d9a1a7c07309160d3caf18165288214e49c4849f048e17245e58c9315a6157c52187a900d6023ca3b8bc099271e6c123434f848e2f2c1a78b52979701cc123875d179608545204bcba78201ca1a7c247069e0d9e3cd8ad2869f091c7e3824700e60d3c0358bcb00a60d9c2af879b14852f2e123875d25ad0d3e29e834e86cf189c039434f848e05ac30585c9069e501c3b38761034e4d7cb4b434f90de21d496d87c127d1091e0398247069e0d9c1078a41a5ae023a442c60b0b962214bc24367848e01cc3128247069e4b5c039861b11ae091c1a78ad100e6329c4b486231926157c520806b0dde154464c86fb01c23aa4b668fce869f0d9c1a7975500e5091e5e5824706cd1d2624f86ed01be533c62f45eb80d6037ca3994570d321ddc3a494eb0f7617ac62f42478f46091c0474bcb992a2f2a64fc5cb276132560398c95193e4e2465387a3011e2d6caf08ad102d2085c52094410a72173c3e8953b192632642e584d8992b329c03985710f46023ca9c8ad100a625a40c285c10c4614e4649855f0aa2290464c806b28e61bb438f8dca913b037c29f849f030a51d49d741f1830a037444e81f0983f1d9c3b18ffe92d753b4637496980e6510402986268bdf172c03594728a3b182c60f436796ba091c04780730bb2) (ReplayFast.packedGroup 6 0x262e3d1898a825302a4094852b2f152f4e03c8bd299b3182cab34cd5805a5c9a3f8c0370fe132ee0138dac92c7113c4b14cb58b825e1232ec65d2e6d065606f8194940715bc50144918cc612424e9c2c913a514ee107853a9963048cb1e4caf8b825de2656d5d503013296937818099470c0c95d4ca1862e551a3f3c7e70301324e2e5944298cb227c98a4b4babda59c20d6c5cb03591836240860c9597185cb314a038b5249d2248c0370921222e445826100c6360a4f3c7530d1655fa4f2c03929492786ab189df864201ca3f8c6630fe2088a4ecc05b2b29275e32e92a493a70c9c0538de08f9f274c3e78a6693a700c408580c693a30584985439387264b8a4e7d14f0ec245524e6c2db05c23cc24e2d1ef227e0b647c849c1a56a158a4ded15113630b847a749ab935626c49628287050a3b124d8c9ab1d7e45e4144918e935726ac4d8826f04e23bb24d8c9ab1da209dc8ff49ab84da09d41398ed8913b26ac44e970104da09d489949ab93564cd413c8281230126ae8829103050e443244ec26504d622724d2c23500e5268680d8f1f204e0b8403941ff846e07fa4cfcf271e5e0e74792470b8cba55f2382d0c7133e1c1438590f6933f431437f90c283ff07fc0ea82b691d70e944754993833658e24bfd0ef21a642e456090a8929718d4a0f494781164ca2492c5e1040e503a482c17d0046064446848f7871a4332477c6270c42176c10c483f8f1e13663728072830313640c0879b1361136626c894b0302251a26cc92511ee326c2ec8181107e267c4969539120a264c4d285c102d65dec31088ef0a7213643e889a0924b23dc64d8615124a265c235894b25c2157c4acc21925dd24964928aca92ab072c0f6492591ee255449284852ad6244c4bf4955802e18fc130801d1296040c220846b107e192401080e3072a11847f48fdd07963fb2198c45b0e9e0cc4a58494b929606043d189b0929723dc64d85d92ede06044cf491b886a52ba47cc69f280d06ae0b581aa91ef06044d545d78de611647fd41818c8a1924326863f0c6e231c41f818111f2252c47b895513ce1bb4322863f0dea54e4bb7820f0bae58fc4e78485001e005c87990f9096e3aa49e2809491ef060447c89390c8a1924326863f0c6e231c00e802103ce075c4a5818111f220fc007856b0c7e1854a9c8993122e277c0bb92e713ce05ac3768bc5202a240c10b88f691f3252c0c0883f2b7a54e43cd893d13261e6c007802102ee246c4f0816b11f2188cb1f89d10d36404247cc16b0b9a083c10b895911f2120c48f8763140526e6108847c85af473c8d482d7223926d6102818f277d252e4a58181136a1e8c4f349b58f52252a4c8c5cd080a31924b6c20d25f52546af18c732bb125360e89372929706044e2879b1399240e06f877d0a8a240a498c4312905247e0e89614921f0fbc1c29232921b2434929839d074e5bf2485d56b02f9093e03995cf049d2426649912d22360b1c7a948ff8b5a1dca47ed70b11fa48dcbb048fdae160ebcbb048eb87624322474c48513a5221689d91eb058646ca0c0cc9b030220fc44288e911d6084c47948eb91d627644a548eb8c2a265c4c881e701be5c5497095a30a721dec48189cc91d354e4442c83f03022214474899311fa23acbaa88fe91fb5d544a848eb907e22140c088e913265dec007802102ee18542b5801d0c7e005c3e892ef012a083c0eb891f11d625340b5806b25ce25643768e9a91d317644a589091942264c4988991137a23a4479820d275123a60c485450bb24b842ad8b4b1369239610692ee910b1214ab592e1110a157c47289f711d2182c47c84552acd221641f87d111fa4b8429c861503a2061462f87ff2746037c0f395a30ef6240c49e89d5110a2742481c80511c2200443f86ed08aa5b7429048fd8fa2037c97085391216127c48d86ed299e49aa0c0c485137227944eb81d11936270465189032ad625b4487818126e2107c3fe934b26d223f2651c9c1193618544cb8acb8f46266a4e0c9b913ca275c64d8acb078e11ac10984650c2a005c00e80fb0042075c21d883f0ad618fc3d192e711f2037c4e08ffa93cb26e44f28acb8f46246a4f2c6450c92193431f863713b2231a4b4c20512d1276610492ee93a755ac4a849b98c92193431b86450c7e276446381a113262794565861b0f4624f44dc89d295971e8c4f049e58c3606243d189d293b31e8c4eb89d52f1224f24ebc7a312b12756242956b13c1274e4f2899b033625b24dcc3f32a19268e1c284372459264e242800f004205d4af1497b83964e349fc496d8eaa32d241fc83f13721e8c4ec494f8baa1612499c20f2e1120fe242800f004220fc4e98cad1946275241fc0210c923bfc41f89a2921b494caeb839b074a455241fc83f0ae25ac44eb8733001e008431b893302fa05bc213905920ce41c41cc84311e0640aa41fcca5132620fc0c9890d1962253c4ec8dc513a624cc305956708ba25ea41fc9a3194a264c41f859d166e1cc46e289d30eaa32d44ea85bb2a8224ca41fcdc513a632944c98755196a27542dd8cb1129e32bc4b689d9090a19240108997121a05b44d18eff03a2115452c8acb2bca11cc41f4cb58c2a176475e4cb1994a264c324802108be066c77f8a58995f4bbc4ea8cad8f4227624b6cdc5001e25b2653c29d2e4532964ec8dc513a6)) (q (ReplayFast.packedGroup 6 0x510e0b281d108e61074a0f8a390af216442df81eb174e1ff452c93bb26de2ddaa0fc1d108ee11cc2b8841d0e621ccca0f841723de3b8c916884f07664d3489f81ed045639fcb4292ab021a18d431b92c31429507e1ce83a723f6452c02391a902fa49a400c82e107ae3e725dcc2112a7210c4039877d08ee11cc20e816f0c16073c84993e912a61fbc3f992a1109220dc5dc845503d6105c20c859107060ab4aa0839d074e547c82e914b059246a49344bb9840e54e4218807308e610743d08be118122ee40c9875514b24c749fe4bb997c230240c9875514b21784a0b83e727fa0e0c0e1873107860a5c11a8bb8a7ff54e41038b30a7d31ccc2df90dd2a8229a49f3c79d14d94ee680b878920254376061970e948310040b485cd1481428685082db05c239da850ceb905b23a0284bc3510232043478b4fb79f6e0b6c7a9462f8d16566c3175085a12e42148505097a77243741339096a77309ac13a908ca76328cc3d08a2ea1b71dac2634c31899e1052317c193284e4b7435c43bb986211c41b783a287734e240be43a387420e8c1dc931d21b50e8e1dd83a187420e8c86593b107560ebc845968121a90e8e1cc839d072e0e6c876908f2d02402a1d0d0d7219218bc1d083a320125a0487053b58b8255029d8d0c921960eb480353abad02329c3b84e978c7a3a5a86dd0db21ae423c1d8900aa1b7436c84683b72011436e1d583ad20010ee69d590db07720ebc84650dba1c20eac84d50cf8ef2144284ad09521b60e6486743bba7620eec985800b2c154ec60238f050c6a090a9d4c3f1277149fe92c915727520ecc1d8927f263a41a29d4d25922ae0e6491c4c31886211ea611d4b7033608044c98acf0d892ebeb778bae98434ea46108c23089e30c29d6c7a118614ea69d48453089630ea9d4cc3308b2311a1b3c74f0ffe21041b3537f842202140de53778dca5ad28ffd1ff04fe0a1489951ffa3fe09ec8a74a11840e063c508942ea57b14c429986e701b24af43cc472b871e5c6439593fca6eb1804068855301ea142c01f814c9dab13a476a5373aa2606f28d6c5d92a753e2671b9135235a0b347c4537192ee53cc723536b98e20f9299ac42b083e2e1a4d1c3eb13454c560e594faa6135e4cbc847cf85ce1f3a981c5b50b4205240a381c4a60301e45e9cbd32602112c22b8be6a6035aec5ee52fba5f64c0488d82d51ea54c0617382cf1ed94bee7db9165059a476a979cc2905aa0b9c88b51c5a3921d848e252f18dc2144296ad2d525e247dc1cc9138a5e30ecc1ce9126a5af3dec1ce8f8aa5ab481489483a723d54b162d392e327414b0ea1e8770a577195c14192a4a5730b341688df2a4eb1ce4397526f804e593a929c12729b913d64e084f51da147f68fe8ccb0f52339a91bc073245f00047a190b9059a4262915c5d30b6d489633595b28d971b2c3c751fd8f4e1eac666485d8bba137a409c05110ba12e40148812a35319c418a8e7ea33b17fcab4501582d205bc80a8aa8a31f212420d518d916a3c1447e5187a94a001ca6e51818fde1644bb55015a02a2ba28bfcf991f76103c7bc5059a0ee40f42079058a2f3001ca35499181ba264274ec16907fa3a7288ec1cf269252827e7cfcf1d814436141908ea21709541f3510582be4fea87cc16f02d22bfa87bc00928b51d0e2e990df0e861dba879cba707fe2d12737c3ef1cdd2e3e0b68b8ea0cf10040b6873320cd42a68548b36a1bf19a43339390a02b113480a8c16a19b0ec489f43e1839e0f82863c00b012d430e1088193277d22be30488aea1672d7c1c28b60a153199c3bb5091a676193a7e7cfcf232d07f60c7820903f9421e19b833f23350c6618c8c9100e541c618d8e8300e54056859884e9fff3b4c13b920a9f9f0a0c8834fc78aa213a4a3094229e83178459b4e6f870a48aa736c5a70b520f8a6e3cdc71cde15cc73642799be609e47284e1b84e23f1a3d7c055044a0acc3d7862d2e050bee17d80729c2f0a8c44e88869bc70a3cacd4dbb9c363d046f18fcf1b763b641cd8e169fd309b41e58c349f9f15a42b7968e9f8f19fcb814f419e82386a03ac04f021a01d27c1c4b10fe13d061d883991b76385c2b68f049de30104b8d4ed98ada15bc77f456b807215ac2b780a92ce93b462cd960e9d8b145cac9881b0faa03a275fce371d523cb275ec2c51f593aa616082c91cfe3c8273cce7905923a0273ace751d523d941698f7e9d530ba416a91a29ceb3e248d682d12419394eb3c89e3058e471a723d679240138de71b82d905c20b1c8904e379bfe3d6c1618f749bff0b2416d8f489b9f0b641708dfe9b5b0ecca2a4d838c6218cc37b4c9b802e007407c48b5916a326c71b9021076641c247ec8fd2ec25c2a477c8ef043d3376009801901f123f6bb188fc994b199c3a34c9b916a38dc1d583af20552a060fc813108ea086410f85db2a762a0262ed5a700ed276611189d725090ac636083391ca64c04158498b852627624c3cfaf22c20b9c9494979abe63e0a4bbc97912ee44a4163911692ef0b6416691a092e75e5462e49019202488c389922692031c04383922091db326c00e8017195a329407c898b12e6083c97781811936121c24486450c7e1bdc298855512ee32944768cdd120201ac00b800f012a007465680f9131625cc1078637130e1acc34d8ea499bb326c4c5953912e5) (q (ReplayFast.packedGroup 6 0x11cc21891f1121e2e1c5ad851920b22ccc22a91fb245a49b485083a9074e470c82e914b255650a282ccb5b170e082c50a8b6d1b0f114c1aa91fa8a3311cc8f8890f170e224428c8ca388a62db228cc47308ee14645aed217073a47ba28cc47323e2243c2188b5b0a32493c1cc839b22d241dcb1792ab25360b24a1491de8a3311cc8f8890f08622d6c5c383df073a0ecc1da9051227e1464a0e8e7f2c5e4aacb428ba3248e19ac24a924b051e49245cb82c9285212dc7654b538f3a2e12487c79b1121235646a890f16a61d8ca904b5385860b241638b53073a103c94d917f127e45a25a9d2310ec6451c49ec291047d243e4878763237d243e1cc839d0736449482c8e7f2c5e1d9c33591e491ab547c85091c9236647141d483a7206a2d4c88b489188ee11cc2188b5d1712243c651889111aa2a7449e8b7b23e22eac2008d872a3d47c69ef8a589b0f2d742398d8721430b0c1649525058e103ca944d8788e60f7c5ae8477239246cc1d483a7206a445c8509684927b0e14a2a83ef2a4a46ca46ac8911946243c5c4843116ba11dc2398211142e24f45bd83df03260f8c2d088d5121a070c85090f0927b084450b91f128a92356448890f171210c45ae84770a322e949c8941d23e24b52448cca3171210c45ae8477127a224498d815d0a322e94b6c8bab11aa2a74a9c8d8691ab06842008175008225da448cca3121e2e242188b5d08ee22445d288d5175644ec54e816d16de0abc1ab9030990f2cdc6438772a2773d0439548d5921e22445d2838311a92246a0196591121361e3d38ba891ab23545c4493d8706328c487893d171210c45ae893b08ee11cca0e88631b0e3c1477f800b032e3c0c11e8633258642845d583e70b4216245d288d596ca1e9c46a4d878862218ca0e8ca3121e2e245ae847708e618d43ab8e7f009a42841f385a31b0e16245d250a185222dbc3b882af175647149e68fca9b0f243c6c38b88994710c4a198ca29e4b3bfc32194289b0f064c9ef8b65175535de1c7838d0c86006415d4ca3921e11dc23984311aee328c15b8b8916ba00240568d871e0618cca144d87921a4b5489d90f716f608440dc81b7166e285c8508bab279a044c7a74ca39aee10c405c890f171211cc65181b100125224486913b21ee5c6c5bd81b309c616b41f14d77886202e44878b5d08ee08cc48692d505b20b6c6d69333194606c400480b321ee5c6c10881b709c6285c6bb810d1b0d36b66d69233074e49ca487c43116ba11dc23987850f123c94487945705b60b0ca30832f16dd51b6985946b80320adaa30c233238e0ec41cc941f263a540aa2bcb5d04662e2423b847328ae2dbc19795030732547a197c0b9056e08dca14950b016e531c197945b8ad21812a2bc477263a4c2c00c82b721673e541d89031059e411a7cad5612341243e7928bab0f121e142188b5d08ee243c98e87b1261600640058f95288644a489a80b90802444c54e82d50422035c7a54f9588621e247928785121e1ec45d58b5d279a515a487c47308ee2eac4878b5d1f2a42cc9e6945718de002402182b71ca5515e5ae915105c20b247a795b9222d4f362008a9d0422285c8f8c35516dd42ce5c490b3225a44a46f38de9081e10041cd9113153a406c05c82070c0a02dcb9950b397122d746398c6f0012010c5b782b71c8e0abc1cd90309f2b0f7c5ae8f9521660b8489391eb04520a443b391f0a16748cc8a1876704520a449284f9587be2d747ca95032b723d327cac22918de0a440218f94921f2e245ae8b7b2e320fc41c2890f28aa44ec1708c6f00863e32792c789171210c45ae847708e61d0439f8ba521662decb8c8385121e515417082db227639fc45b8f251f2205b49e65455870a47bca2a91ea921f0e14925890f279944ee1c2913b227e51561f793cd889a2a741038b34a1671d045d287890f0a1cc45c4843116ba11dc239851921662d241148235279a02e4a218361142e084410b820b153a2ea4b678b34a88744a46f3901b1bd245049ffc9d10c094f362188b5d08e611dc3c287890e822e945c4851921662d2411a822921b22dba859c7390eaa585c3a08ba5127a2e245ae893b21662dbc15793cd27fe0f8c3d8941f02da2a749948297282d507e81d903105b640629ffc19303362a7459a816d08a240e29e6c0b9046e1b3c15b832f003202dc98586050b522962859c73f0e724d3c9d096a49c1f410483182c920692356a9c82111c1e10745d493ff0efa074422a8417109e4d3446a4b65870615c4218846b083a014c2f18a9d0efa1e7454c8217041e27a454581d108aa105c427934d29422a422f1c477086205b4200906720821e243d8906305b6407a28cc47708e615c421881790372081c28c931d166e2d94039944708aa178a5b2cb5d166a2d94a2345198ae205e4a9c81b308e6296428c889197521e9c5d545198ae205e40d9847314b2081c28c85e3a7fe1e745994519886201cc3be86110ae205e41089539036e05942b281d108aa1464a0f85e30c0e224451c45e3886201cc2b8817904221154a9c81d11426178c46ad4a116d5178e3be87fd277657f45b5451989ca178c22a81d104221df423b84730ae210740d981b7288e510c44192a1109223540f681eb082e57f406c85970f321b9c28c90b316ce4f3429b544782ba3c140be86430012010402382bb1211) (ReplayFast.packedGroup 6 0xd8c5d74f2588ee11cc7ce8f2500e61e5c8a94f2580e6314eadb952d23e11d863be847708e610c420e890d07063c940398c530ec2420c05e90f312521e5c8a983bd20fa54b48325153a252454c8a882c9242143ce0e783b3076a406c81381db0592463c3f75083a1060ecc1da89a0a107420c4dec9bd2251420e1de904105b254aa3b0cf2518a610c4039890d1db211dc3c38761157225dca8a8d931be20b647154ab987660ed480d8db91e3e545416390188ec33c94629843108e611dc3b0807326665d1c2828ab907660ed480d90258e46409255cc90d1252115483e901f225205bc0b48ab906c227dc108820b155141f61de9041058640d2629c43100e611dc629920522ca4552629c43108e611dc3b08073121a273c8b4902b0f2e05bc0b491752106382423b91391db210c43c39515224a0b1c7af974715720a141b08ebb026e27da55ccc5322762ae24e7c3b120960b6416d82c31e5e4204999903c8ec31d8449487632c6d1d863ae90f3110e1e5c3b089cf0ece41f48ba916f2bd2420e94f952d2a3141f61d8907d2106412caf482db2101273e4e7920522cb0b6416d82c31f4649cc99991c88ec31d743b18761139e0ef48309065208257a416d9062939f1d744e750f387fe1d740398797248d3c9623b8473086214640398f250f3a43cc49484550f2e4594923c235139f273c89491532bd2454417082c91e9e4846a969116a2cb2d141078b1ea1e710041ff90f32a722a32792cb470bce08d422a902322d20ed44944da5886211cc44885191e4a01cc6d28453238a2db4107955a9b4b24a45a6879b16d92d361578b4d0762446a0cac0ab015202bc56582030c2a36945b391c516d62c8c50286ed03293c96218832f1e4a10c4a354519865e10c4a19851896eb18cc31a8a93a8620aea28cc3f1065e44ecb6c84a1086211ac02988910a322a4c448847302da2d343d08b6a969b0abc22990388a3314644484a938f422e821f8c32f112211dc23984312e324c6c431838d1aee006400583f12276321c2ec924715260fbc28cc7a115310fc6197838d001600642188d7710c64c6cb8c889108ee11cc28c8a9307e20fbc5c38b5b1536113c484821101ad2a4e494844f08b62d3c59389770416035a494d26d20ba0ef48a54519865e0e340058019071e1cb42188d7710c64c6cb8c889108ee11cc5b88b4d16f2146406b82110f162d94ba38b748a3324244bb845508022c941038a92865f224419785191252114c2278b5e925324a43c4878508ee11cc2188f9d00e645944d2ce31134a31cca395165886211cc23b89290f123e743c2921122ca0b6c933cdf7134945962398477086224a43c48f9d242227141cc9164a42331cc6378f0900124844927d24b073641ca908c2e105920adc7b64f9da3f649a403982e123ca3c247ce492991221464197847708e610c49088929089e493a4e2d13f138a0b6c161924b266646da927c473070a48b4927807307660ed489f9051255646a492582e105923e4415e91b6925310c4239847711220cbc28c9211169a499c494926d214248b41d483a7238641748a592ab23520af4b159268925311cc4948927252e493c1d983b50ec644fc8288b79255639fcb42863525854a5e494892708e60e741cc839b22d241dc9558e7f2d0a18d433592c3252e1d9c5bc5267969a1154592820b06ca281a908d21116ba1154592820f248f1e845bb4b5d96ba47ea908c44f070a47ba28cc32f11222dc428c83ef152a3afea9c87a1170914662188b4f08ee11cc28c91fb245a3afc3c491e524d23c24b154ebf88e624ac496926d07520e9c82e914b25565a1473f86350cd64b0c9338761170d1466448832f16e211645b0432f912211dc23984310a321e241978ebf24622d8422e8b27041e066c5c28a590f3a2e1a75fc431065e2d3c28c8789112211dc239924718e631bc33a8f0900122d8415b9455164e1174a3992111d7e0e6c7c85473a08a0e6c8f75455840e066c54a8a5908022e1a923c431065e2d3c2398e6d0a321e243c283df112211dc4d29247228251541cc87971c4e47d4a8b9502a8ab11dc21891351bd21e5c80d91372a2e1a4488982d51e9602bc93893cb25cd491e5b0845d06aa2c9c1058a08934b4334923912d1bf2459417094551f6e02e405692710c090cbe23985190f121e14448847708620cbc1148fb5134a4794923822923ca39b48968df922ca0b84a2a8fb7017202b430290cd24e3548c1059732a48f491c1cc91eea48f0b6c1cc924a934b08a422a89a5248e179a4d2c2290e8229640c9819b02f22cbc58f8a8b134a05b4909c3fd203d179e5a38b33046a081c1058a9b142a0ff42f3520387fe100458f8207151947c690190598f2e454c16d92709f6b10c4039432f87be47c482c9247246201cc3ce8767065e3ed490a91a524260b3c148912c865f0cbc924861516d53ed67da8f0928af51548b282c323b5515616494d69f6b484471b82911f694f3600480af18de38da924c0b928520adca6380b728b5491e22991c5041e1e745b55231a3f649a403982e105923e74adc91c2a3e30f7c235874114b21d542d1819303361ddc02981790522471486691e5a3f649a416d914aa38b114c22a8b22a19b451c8669050a28f0e641cd9022a0b32d6c5b682af08a60cbc8db91c307320e6c88d890f98e640e228cc89108ee)))) (q (q (ReplayFast.packedGroup 6 0x4c2c1da913886c310c4108820708ee17545d887850efe4b54782939683670af42188c81146608445368361036528ce15e843119022e2423b83631c0926163c49746857b261415e8891086239245198abf18b6085c62c87230b0d28ce4438211146539c62f08e6b8e622cda724c9851c7f10c41b180729c5305a49094a3386ca28ca645d33b1476227262dca3306ca221a4c2c2bd112211dc218841d130a01cc0d98a330186366456c8e2902ca01040ed817d02ea1fbca9c8207254231645de8c8918765b6462d854d191538a66cf8eff26161cb43c5974718aa05bc80d8e25a0820ecc8254d9f9b3e389482083a523d538961d88399207d367e894914120352b6600c800b01ad06ce218847700e608d46f491291bce06cc80d83b5228244e44e8930b0f0a1e243028019001644d405c80d722260b546cc41b388ee10c403982352252224470281b703663abc14591ff15b24b5489d894b1e092b6623b823522520fb41ff8de71bd2224423984310f0a4c74a918d990186297c52c8a88930b084410b820b00e6073c56c8e05157e31640b481850b0e171c2b393d30a721fbc3f9898525424e8c62d93d10352011406c806702f2053c05e8d9e9c0b08d4894898507fa2c740228b1702f2380e0b7901a95b32ab45de83fd15b1367e55f81691482410480d8c5b0766011471e8c549b333d2c7be839907660ec47bd8f8b263a3c8a550cef115412ec6a8085cf0baa086a4e2cfb71f0113e690a82cf234913c6a8184f10f2e27148f744f189e20b6c72592551c92545a278ce271c4a545c8fa42bd8efa11dc218841d09f205947da82bd0f124c7419784f118a60e64a8182ad1761314e23b8473153e3e725d8c1cf0836213c3fb81db05b20b9c8f94a9f9b32314c16d962889e310c423984771f6a0af43c2878909f24c746c5845509e20cbc0e7841d0f2e2ec44d895031c6e103c7788de52a4608441058363153d362e93391e4976302e4239847709e21e5ca858e051c0645c430282e1016e49c46c544f19bd244b46f391270f2e103c89b951722250af627c847717620af496a8f050e5a13c43c54d918012541215ecbb109f23ed46c9847709e21e2c3bf87811e0a36441ce91432a060b8415e8f4c9b234a7c15e9518976313e47da8d9308ee11cc1d982351762364471482d91c3a3bc46cf4e299b2211dc71f8e1d9c3a1e2a6c8c4770efe364478282db25a9387623b84310f0e54545509360976318642d785ad1cd639045d882c30f2e0f9c71195871ce113c627c8fb51b2611cc6f584f11bf21e5cac68e049bd7381c76c8dad873a37aa278c7871f6a13e423b847308625454550890908aa114c27c8aa10f0e10c4a8a8fb51b2611dc3cb8dad25aa44dc7a591391e0a4c6c1c987630c7a1bd49e584f10bcf5b6489d817889e3179caf480c3226613c4105820f0f422a12278d733144e13c435d4dad9b5a0b1c8929123073a445474b8f0495431e1c2188aa09b5b3d247af8f5d081e53e43b1931b1c3a36b40bc96d9185d3876143826d050a3d647a38e772bd2016c01d8099190d36b6103913b1775364e23b84731b2637c48a58def0f2e2c7c4d8d12922a2454c4d84b1f8f0e2c7a6c9c47708e6364c71592d51c5247ec782872d163e3666629920105ce3df26c9c2db05860b645a18d918efe1e1c7828dac96872d0c3c58b1f1b264ccc70e4b439de2364258fc477086254544bb8aa19d1649c497a4a8d8f0e545248ec1b7007605d23b0c8dd0c0913e6218807309f21d843c4878508ee11cc218891d15423e7248ec4f90ec21e243c284770862415c58f8a8d123a4f6c4d04a8da0ae25dc05c89eb23e2290ca8b82e11c5127ae76c93fe923b2c7c21884770ec21e143c484f920ae1154229844f083a36644f5905907e2480c48e85e7151a5b640b68b42a0b305a406189ed040e286258fc43108ee1d843c2878909f2415c22a8453089e107430c95b51b3227ac50c80c3163d415ea958f5b9eb6364c1d88d8c9eb7362c1d895b71b223df4a8b90589b171e5c6c549eb886211cc23b87850f122a841ff83fd046a26843cb89eb1eb636346c54f5b840e08d423b8f5b13fe24741b08de89eb705bc06189f70e82289a48ec785040e568c23b832f07e2179c48e8ed913a2064c3aa85e10c0a4fec275934e93d708d43c4878508ee10c44f586191b162a440b780c313e227ec792d6d913ed362e7ad8d8b1e963d74a8b8dfe93d727ac54580c306c23d2a6ccc211041645141ff83fd046a2aac5518a8b13425b640b78aa8954343344848d991db2420a27cc7610f121df423b8473086211ac20e80bd1e4a13e486691472616006400580d70422085c10581371542415c8a281d1082e213c3fb934d178a2a3455d860903c1415e11a912d050a3ad2550c88700a61d04b7f44f9886201cc55084310ec21e24792847709f20e641d89155283e02b4a9680d700164c2c3cb9056a2ab0ab416190b29543115421887610f123c9420e8211041645141fe8aa1046a13e28a2cb1f039e2a7a841c9d12c4913e621887610f0a1e2479284770f2e451476c89d12616420c00c800b1bd2510c89a901b01ae13f427c8137024a44bc8988eaf1faa069424e5145a2aa0e6ca81952d2289455680e9029081e54b4a0f4bb78326296254fc731153e38f42008bb70e822eea841c4312616006400580d70416) (q (ReplayFast.packedGroup 6 0x3bfcb1c86490e5a094c6d2819527ba511a278c47708e610c4985946d15b224221e2c3f1086211ac27883c500a65b645ad43c58a9213c4448851916da01140bc83c516d114661978891057a11dc239843108a6146487b815d056e05d402089088a33224415e8453083a0cbc1c1854906c213c411883f108e610c42e289290a322d3449c8b33056e08dc0cd80110012230a2e2c891057a114c197847708e610c43c4946d169a3e722a4c4f1065e224415e847308622a3c54d804502f21464a368a91055e114c5a691c289e30cbc1c182bd11221df420e84f10a922a2c0e88455082e1e744278a99269a085c0f689e901ba2a422a4c4f11122083c3ce8a9889e322443ce840111220af423b8473086213c4105820f14262d646c38b6a89e3107415e8891065e0e0c1b084011db210c45908b310c2a471423b84730862452c8f291fb05861e1ca8a91c286c31df40e88455297e2f1215ec2bd11220d84278879b170d13c615e8a9508622d3c4488045170605e41e2c16d09e10d8615e8ebf11210af60d98477083a0d847da83c5057a15244d88211156a4d2c4518a4714da22bc692809105561ac469c85c51519291e3ce8a46956b159c0ed80c31441291e5238a2117da500cb6c874126362ad2523c5670fde4a84a588a4728065b643a0931b14aa2ad61b292d4948f072c5359765198526c62a482bd0c120f141b0841d008a271452389b117da52ec54fc45d1985291e20e83c5057a15241b080450f3a271657c8d3917de159c9c596a28a930af41b0816502d2500c2a48211148d15261b0816528060af430d83c51f6a11dc218821b0baa4e5c3c28789138a1524520c4771b3238dca36956d05b63d3c1cd8f4c938b05949cb8ad92a02538498580d71b3e55b405682c905b6379215ecfb506c211dc2398431057a05940b48a411a6e2bd410885d514d207949cb85850f0a1e244e28ad92a024c2c99e85030c2e3484829853f1a51271682b89c4948305a40b283c51f6a0d8423b847308621854a9c82172cb22be44f987850f12030c5d88f5b13890af61e28fb50862107415e8a412a72085c5528af913e6072c06181db0fde4a84bb28ad6948334dc57a8beb0422072c53481e503b61fbc9509765198126c60228af6857b0f147da8361083a068402282bd1a6a2fb410b81cb030a54bc53581db0fde1fcc95093a318be327c69592cb1a450af61e28fb508ee10742008a9f042e34dc5f582bd136229046c987892b692a7e20081a1078a3ed420e821b0c2a26c45f7951d14d926c67da83610ad211dc2398431057a364c58f8785263a314c6c5879713610f167da83610ad210c420e8619040e082c1078045153e34dc69a8af503ca10040b481db057a1fcc6c98b1f106e1cc462983c4953f0d84103804512e9291e57c879d15ed25d63d387a11a71152606193e72a5d0d86218807303661074523836102de34cc5799539040e08446978be913ee18240e580c303c21fbc9a592a1114652c43ce88af19e634c46418d1e86c310744ba81792a7208441b085491a664f646984549a7d234e43d08d3486c311dc0d9897502f206dc1558211040e54e421886b10a922a7c55a8a6903ca0d941b08f4a8a9334bc5f489f71a3e072c06185490b86230254fc41d156a34dc6908beb153e16f4b394ab58b761e845464a9f8e620ecc6c94a8d97de29b40e580c3134315344604975948e268455a8a8d153e54e42788d371a6616ec4ba4ab59342291c55a8d3315e61e74a9c8d2e956b16fc4ba4a9f9342291c5468d312a7225d42dd8d34934311dc4d08db7203e11dc80d84310f121e1c8158ab90a0a4092546caf909e22bda523c477034205a40bc82bd1a6617044ba901b203e100469c89a1148e1c3c81449a1a0361c6c813497588ee10c420e8a3322aa507c05c89751b7e367c712878513d525d630582d905b6076c83187f3076625d215ec47713420af4519c47708621e243c3890d1db2389416c82c314664ccc6c49514934313c423b84730862406c80f90231b6e36e42008797205226843c3951520320c9466149a19342406a278c47708e610c4278901b20461e5c8148a4713432684813952d05924062523cdb91b6e407c0d9847708621e243c386c3121a40ac3b88c8715721a9c2cf85051d161bd427f92f50a6605840f981d689e311dc21884f10f121e1c4868ed9190e1674a8a8a3305863892519d035076640f2278c477057b10c48aa941f057a50cc48642bd88ee11cc218878518a651b41cc84f0836706cc15e841d167a10c44438c47148e2ad45198045188a1e746218217041e28b4a8e8bb294670af40d98b3d083a10c44438c47148e2ad40b4847708e605e46208a8d186628cc622906708021e2482e8a9f203d2a360d982bd18822cf42188887188e291c0bc8ab502d211dc23983ef273a417480f8dc11b8641f45468a9e946730fc5168217146530fe06181db0fe64d2c9b388a3195e1cc459b84a10bba310c4578c3e948f54e4519c7a1188506ce15e8477086206cc71f8073046a44a41fe83ff152a2bdc02281791c062bca496cdeb1bdd06ce71f8211040e06cc15e847708e610c403982351bd244b48948de70f2e0ffc89b83611b3254bc2f08a33065e0fc4496892b22760e4c0c98c8b269d28ce0618a2108ba291a1b0c477225237a4108843115b20d84a788d9f2036) (ReplayFast.packedGroup 6 0x412a422c3f1018610740b481db0fea20a40d08105038e10c40b08863046611dc23985e706ca40fc20782ea8eaf043474745e798e6011c8d490f701ae546c8bf89e3073a4b5c7b382c91f2d071e1f8843102c2218c23b8473083a071c06185e70efa073c3ab816903b61fbc4248419106e1cb663991a916ba0b243964837a08a3cac164893f20e51d5e1f8841d08ee071c06185e7039e1df4218816108e620dc3ab820715d618240f087ef109257f456a4837a83a54e44a8817915d205bc1b290448eaf0fc420e85e7020a10c40b0941d04362ee43d08d090e6f1754397c96b2721179e2f38ae52a72081c67a8bdb0c12072c0f087ef26964a84b6888a303da33c445780d9259233ba2f3c16903b61fbc950937b17b6083c176c7a119e9071e1f8841d038e2954108821704162b9467a85e717b5071e176872f038e081c10589f0838f0fc42188161283a11cc20e81c72a7208445dc8a5b13ee1e74ab58a5c838f073c3be89f1042e2bac304879d03c22bb43f787f32ad621249b3817915d240540e3905d073a28e2397c3f1039e1df4176841d02d2076c3f792a110922f14afe8bcf0dd3082c52242ed87e210c40b0886308ee11cc20e865f05da081c105820f14aa27c452d877d039e182420c86e9279d0bb61f8841d05da2f6c52a8211042e2b9467a85e78c1252ea176c47308ee10c40b088630cbe0fc4a0e841d0efa073c20c884d109e20a43fb936905da0b84333872d2c5e162c5ef89f70bce0844574472da49649a41ce929a8ccf058423b847308621e247ce8c73249d0bb60b0823308ee11cc218841d23f60bb45ae86d70f0a269232fc2c705aa2d743c492148bcf073c3be8169178a1ff49dd8419058e41146398b5c8a93010ca5244fd89fa24f41ef87b1082d13f63aa87710eee1ec42d18a5889f311545e644c59ca64dc220bc75527be0f9a208c6dd085a4e8439743c38d864c6215ecf89057a0b9c63042bd9e960b3c7b241b389f244b20cad5b70e5905862188073082e11dc2088161036606544bb8e2b22522a8483e41958366058420887890a920e0c20b8195057a11dc20e83b3076a37a4889901b0ec60abc550931b1e96030c26284fd11863c920d9c16108221e1c3c485491db211dc90291391c8238744e7416188221e2420b847702c20b0c0d991c91c46273c5508c8e8367058416c82c308221e1c3c483bd07662d0c519416188221b5c2a48383057a065420e8161036602f428281db0fe61fd441b882907860efc17882af204a14143c4854907060af420e8f0502ba2a8498d875729e224746be8dfb26861d8c08c84c4836710443c387890a923b641c18417032a0af423b8431083a25dc24e8ab90ec64c6c0d98f490186179c1ab84c589fa29420d9c549086211dc2088ed9082e25dc3c38789093a2ae498d81b302ba247415083dd05560f1c78287570e4a18f43b18383032a0af4131846b083a0abc1638d8d1cee13f43338407108a226446187370cbe3d5402484c502fa4d0cb2948c38ae205e489d8bb919d5199e0d08179008a53a46738a510232161a27ec211041605e40228ae119d60d845eb416188221e1c3c485491db2105c23b843102ca05844bb8ab9093b3d7c163912482c306540b4816f02ca10443c387890a923b641188417057a06cc23985052e8e13f41da8df1222e453474582af02c20e3477f86490eae4c4c0118039093a3ac227ec41102ca1e24ba38505032a05a40b787870a923b641188417057a06cc23991251c1245ac1578e8b02c20e3477f86490eae4c4c01180391d76127608c8add042227da0b0c16125e910462a48ed90462105c0d984770862104471b849d0e5a13f42e283b5253e1e14394930b13a25c640108ad9026e0a8415582550cce193c27586051c020b246f244fda63a13f2396d117059245422e2d41f0592409a27ed3231e09127616195b705b60ecca3091e88823152420b8477082256dc85983b3263a4a7a208c5490706105c0ca82bd08ee11cc20e912d225244d488982d50822366424e87850efe4a7c78290f2893b11dc6f491350a923b640ca84310f164c7498589d120362b6427e8169026e049409f912f1d5e3f5424e91308a93105c15e81b308ee11cc2188fb50a92171439688c30f0a56fc6c5954d1186362c2078dbb1bca445c9e6839b283e0104a919271042204dc302931702ea05e4b2082a109d605642bf873d0e8a4242461d2d5253e0e741d390a1222d1cb62398477057a105c7da85490b8a0e140d984310f122434550859d0b5e18542d68e3907c61dcc15088d51a221e8468645c592ee24241cc839d081e444c89287891c6d15267da841708ee540c3c4890d25aa152455094f929ea3d9a2a4ce19058637b220bc43100e611dc21888ad056e02b400c94290c863bfc20b80b700121b4405c878b0a9213c6b8d8604882f105c2788d8c8a9311dc6cf85491b9e105c302454988ee2904a954519ac22290a278c4f105b6392c1cc8e5489e338ac1cc8e26882f56d420b8e0105c237a220bc39905ce392a1e2c77f28624ba20f5c7a71819065615e847708e610c4448832f078a081c1088073032a50cc4ff91c516460abc1aa91a4832b107421882bd11220cbc1c183c500e60fc40c982111db208c43be81b308ee11cc0e88455082e213c9dd934d11b207ac2cb87990dce13c4a19890915b2))) (q (ReplayFast.packedGroup 6 0x29b2129c38504a62c6c1f78169117e25741df4253839e286c3048ad3163a2c2c4218aad041627f406192d3115d07962188161038e17442ea85b9283a2544ab581b9078e0fc44318473083a079422783d527525b0c58c41e584a62bd40b488bf0fc61f94950934b2962076c5f5820b03c9094e1e382330c121e7457b8d2307de05a40c490b715921f8c3f28a6b254220d410594b1291a0efa0e3d41d0e5d06e6218807308620584a0e8477083a071c44881b910c633e40e7825318e65b2c02391a9098a1dc468894fb1a164e442ea90f715de546c20082ec84a7073c12982f11a1653ec9b48d110fe64d9c19287311c7a28e457795391a1d0c964cd822b0ee208fc33586a7258e10443c542f184a65074119956b12a2162c4b58d111a1e1cc42ea860915de254c200960d0fe5094ea0e816f02d2342c57785d512d6162a0dcc43102c206e41298211040e54e4a0e87b11252162c32f8891083a0bc49f48d33180e114467242f1886211cc0b084fd07c234e2129c89108620584a0e81b90f6224a42c587370bce0e0c32f847309fa08cc20e8253206a0c9469c8d73039e4da43f787f5109220a420d877b0f161b5c17880c31512082c1f0cc0d08a233aa129c89108620584a0e81b90f6224a42c587370bce11cc27e8477065e094c192c401162e16fc192432f9c1e410449f82c71e4d0c9658b83e115f1094e69c82af19d506e6448816108ee11cc21883df065e06e41298325094e16243c48f0912d61cdc41b4589912210c40b0941d08ee162439b872d0eaf0b1c81f904b073a410239bc16f02d22c5a192c1930e6e070a129c03d051e08f20dcc891065e10c42398161108a0f7c49e865f09fa5074115847718e6011c73f91a92d0a18dc1318253051e131417687570342081c10881b92722364407c832501860b1c16a91e115123b6c66a88da864b4b5c19282c91cf2294c0868f188eaf05e487b9391033a1cde2d083e2898b05848d484311cfe31cc262432f88620584422832f127e3c2445b85e3098b2424108813f02f246743c5432f886211cc0b0884507be24f423b84c5051e0cbc63991a9129e0bb4461839d237a1ba6170919e865f10c423b8161098a098ca0e832f0bc61e24176893902d20e6c8dd91b919aa3b2a2f1c5e3206a47241d491b28bc7178c81e839b237d1316114968529e6131446185e3876a0e7481941c782c210c40e386e90bc61cdc3d88c731e12211419747378bc6197c374843108e6058427e941d08ee1cdcb17893f0b1621143ab80c3123a114c1aa8b8723421d8c8d8475786ca3d92197c32f01863da4790839b1ecd1cde2f1865f0dd20414218847302c213f423b8737065e030c3ab816502de253c1ef893d020a50741eb858b015a235422983551f9634c23abc0c3020a1cdc1ef8233083a076c3fa882905d6253c3da804307ae5294484828f015a1d5c7e2494f908a3d9c176839d11851cde2f389290e6e0bb446183b5127340ec487d03105c23c82461d1b11ef20b848f445e388620584374890f01860cbc3d888c302ca197c23984fd283a162c48e82af08ba2e1c5c18b270bc6081c54a491d865e2db45b08b69238a081c5b2490f91861ba40b08477121e1e2449f83651efa0ed47c5490f855a04140b084770862243c3d8873705da0ed47c582c91f85243e0b282ad0cbe0414218847302c213f4a0e8477065e0f7c0b7893d121e3c24021858b294a23541578355067634c460f8fe091ab338c46a8cbe921f0ab4176839b1f2e0b247bd48c3855a197c374810502c211dc21888c3065e030c3968c732352242417692d705923e5c1ce8fc292135074128472d82c211dc21888990592242483190551e5a0e74784872c92131e2449f899e91870414218847302c213f423b87b112521cdc46183651e45230e08280c3058e41048258763194654ba41bc837058e0b5482348379e460b247964737916e2b64b49472da0963cbc164893f21011ba6374865f82c211dc2398431108a1cdc461865f0e5a20dc484893907363c247c84737908a11dc23987b1125224e439b890f12391cde4a78736927321144848939129f477c1da90389273243c41b49299cfe18d4782491d858e0b5482291a92429243e48782c723f60ed490b490f92120ed490b8fbb059224fc94d4909aa4e48c2461c737236e0e741cd890f23bd2116a1482b70c664b4239bd231115a470a374c43108e6058427e86e9108a1ba4218847302c213f446189091442117439b4909842e24243ce8bea9213117491d48c3953e2fb239bc43108e6058427e941d083a282450e8a6b039653ec4fb89510e6e086a422c20b041e29ac3ce8a688dd310c4239816109fa114c374820b041e562452746e98862058423984fd08aa114c50e8bd7042e1154229879d17a9179e5ba930d1e050bb67298e46838f071c17685e708a61ba45e845e794aa082c5e842ed838e21142f388c315ca54e417648c388aa230c551820f0f422baa461c3f108620584a0e82071772253c5ef45e7908a0fc40618105038e10c40b0886308ee11cc63996cb0ee2230c22a85e72a72081c5f0879d17c5230e5728cf72a725672422c3f1018604140b084770862068442288c318e65b2c02391a921ee1dc406b951b19ee10044f148c3908a0fc40b480c308620584431847711320d546544899a08240fc791839d1e12) (q (ReplayFast.packedGroup 6 0x27dc2f58d1f160e2fec2f78d59235a35743cd8d5e8bdf247c4818d5e8bd706e410782170fa217ac2a884e9235a54ec2cf8aa90bde2b0e5d88c0495532b0c58a45ef93ee06142f78aa915e61e6c6984af383a21df422a92bc955327dc3a58b2f174517be5ba8ba48bd706e4029820f159217bc97085390bd62fa45908aa91802301c0bc86ed084e05a483a45eb842e27dc2f58af3162e2c343efc90324d517ae2ec85cb00d606142f58b9b1a4e35a40e5877d08aa2f143fe94cb0ffd17ae0c285cb0c26127c2f545ef8372085c4fb820f17aa2c546028d670a96172c03580df0fbe17ba5eac1b9042e27dc1078ac30a4612f45d8c79b180d148e3cd8d6883732b242918c03159235c46978ce108a635c45898ba102f2109c1ea81691a12117c0dc487d8eaa0f54684452395922c4c5d08d2f03ce086c6b8877d0a4635942c9d68700e628f46704523978a2014470880110fe11543be81850dda1e642c98ce1147a253407180731ab6148c37280d30aba139428747df8e0e12fe2a5849f2f0e21f444087fb0fbe12fc38f811e971f05a464f4b759abe2ae46724b6988be11e25aac1db169b4fc40904b2f9aba2ae46714aa99626083c5544b219742083c597496783261784a138755155e55fc3b9931d12cd2b260f087a1174907865728b6903c22c82317c08d2bb907863048b75176207841038a5926aa2e3c0b2844b0e56109c1c2895321961fbc2188849159201ca0f0cbb10bc22dd40e78609169a11445aa8193282e2cdc39c84270c5e27dca50911d0ffa05949a58aaf038607845c18053194e02f4039927f0dca11d4190462f8eaa505c0c985e104225bac9be862f179f3c141f24b5596ea2d342288bb1171e11a43958427070a2d54029923897730abc1f84b83839e309a5b4cae517062c845ba8b69176218249e785870fde4a84b038b4d14b2082c2a689f6837341a40dc900c97072e0c5904bb18f4e1e846b94b8397062e3e3d08d0a9707286c5b44b758f4233925b4c7a1162d2d963d58cfe96bb212460b4b5981c651325a1c66b0cea1dd2572cb4315c92d3e29b8180969b1e846034b438f4a5b92590c7a11a652c7e065940c95d708d47144ae98a9a187445293a3216d2b963d58d5095bb0c441bd4a598336117c3aa83e714b24d5c0e9820108fa4c2cbc64ad7818610bc0f044bd8a7e12f2564c2af08252ae62a580dd29664a8c9e84ab7956e2ae48ae82e91eb12ae617282e71f552ade7df916d05c64a3255ac6b921092ace0b9937e91f3172c03788f89543578c2819440953f00f4b0f4a91846208ac8b14a8fa1f22e3c54b4a8da69e1e4a545ca8b07f60fac5594a8b986a0fbc55b49cda0ba452c1d2922c85af4bcc8e38c29059a4542161c2d7139a0b2c16149cd939a456a52ac0ad07c1291e7a6912705c2450a51cca392a05290e108947e948353e4a7b49e3a53e278ca814a39832a0e6c2e24a3392ee4b541cc839d0939278e1ce8194939f3f0c1d48f96826f04dc23f4333a3aa0ccc7ef49cd85ae0b1489842c3a39e0b0c90449c5a11e42c416190c08a63121c2448531030126c603982df9d0626c44e282c505be44824e2d13505a6444a4d8ce831e1a0b94afa4909921201ca4d4c0ad26662696974878e92d7588c5f08beb089e302a48dc185195e220c23c92a1123525763bf873d0f19253ea668a9a9273072c0c294a72ee91cb6396960917aa114c605492998f224a47d882c723ad24a616e82c51ef12476494891d208124a6b10891d923a0eb41cd91ec923b410c1cb903e921339d4484891d058e3af248ec90923a60b747ba490985be0b841648f6a912324fc44894888b8b507c8aa85c52035236e3c483e091ab0cac8bb489992e601ca448c03d0295199e006801f02f906560ca866689e3002405b84f0906b004c003817c8f6b178459b8193155e4c7452c476387c202b4192472f815a5702396d60917d5199e7ca91288cbf08d41b19128838f17540e345d1ac720f9c0ae94928367515c0d945bf9b225cca2c4c23d2d0a4dfa262c5e108234e843b943e180020fc41f090c487e3000485c43e1858642621dfc431115a014c21883be87a7000485790b90ec61e2485d43bf908a0cbeadc8325864a273484c82d91e850c96844968b1e6d0bc6029847c857b00e44f2953284a738dc15e41e5856e08dc05b81fa82c3048c0fd4053886201cc32f80530422081ca9c81e503720f1c1f88431083a01cc0b08253039e11346038c0b1452030c2a689a884a734cc69b816f0b762a320b0c1b900a6081ca9c844f08b61e845f540c9807a56b4637877080a7094c0f2843108d6014c0dc80c9089e197a064c43108e611dc0b081b9078e218c1f8846b03ca014c0bc825301922bcc0b782f120ba4114828839d20ee3c2433382e11e550bc60dc83c707e20794218847308ee0584431846b00a605e412980c915e605bc22d8aa5041627cc0618365113103261e383ef02d24174826879707a6419481680c9065e40d2129c1e502f210c40dc83c707e20584431823308e6107439b825315f234cc1f7939d1076417482687311a720f4c3b8893d2059094e0dc83c707e20794218873702f205844318473070a4144826844b07de2b8a0f2c1b9078e0fc42188161283a08cc20e956b12a2071c2dc85d50ba207941298af91a6e34941f78169031218244e28ac90416) (ReplayFast.packedGroup 6 0x4d8c98e96b2886f11142248ce4885707840e6807908460fcc10989f708565b541b581cb0f46200c685442383c24bbc2ec81cd03550fce3d18c0683c301e421196d903c20fca211c079039a108c3d5940308d611943d1931b1a1e268c69b442388d62b941f9c7a31ae1073603c843f039a0fcc312804487e74b8431289f707e60dac3d181790eaa176458b84230e6e0fec64187772082357c14f806b1d250fce31283f2884714e458b8c550e6e0fec03481a70fd24bdc2a8855b1ad223e46af43f393ee4b843d18d0b162e34cc1b5843707e60624211846f10b24e8c9d7855b1abd024e2b48092839b1e8c21f80790f5615dc4af842b280605943a08d37150e3d04687836b07d610dcb6f81cd10aa17945ae495f88d655ac24287410c323adc4af8aa8887f1e8c21f48e5a92e265c46844998a66060221fc07911ca186423585770ad2174c75b87412ad6275424c8aa912be25a41028f41087d257e3c094030e82174c2b494e32c82056496393a114761dba21fc61908d6118c21f962701da42944cc89890492257a2bbc1e11ae101e63d180790aee26b44ee8adf2ade176c6068a8919d657fc40087d12a7621fc51f8d6295bf1e8c56f8577962a277431287a313ba1f4403c8be90c1634e458e8a891ac6073c211816b0b8215dc035854b1c7a2c6c2458b550e6230d40394b1b963a2a246b1816b018601ac2a58b54962b5dfc4ee405789ca015a56fc0791a722c74bc48c0c947f2d646b649dd80f2244a4d6c1cb039e2fb2489c46b1aa521f60459362887f10fc67c8439196d215e0838f9a887f10fc21b8cc48c1b0b9c79d45558492462a201c98911da008a0e6c4231dba254a0d5c46b177e086203cc9dd03561e8c0e6821325c211ac201835d08ce10ac0b7855500f21d540c98f41282e0f8c1f387310e723c14b698a3f08da41022aac42b184e2b7c51444038c162f6452981cb122605bc2158cb703be3d043f78731254223342c885bd18be335c2aa8cde839b4bbc2358c19043106ae4ee8b1506ba1e8c47286250bb2182c0b7842b035621f43aa81cd15f210e49c7934b10ae11bc1fc87730eee2afc39886b12a8216f458541cd8c1605bc58d842b0ae205e41fd8b4d08de215c42c934b25b64e8c20181db26d232bc65a93d5034e26b40e68735030e18325a6c19b0eaa11ac21a90410eee5b4c1f3487d885633e4577887d18512c6e2158a6d13fa254c43ec43910f906ae215816f0ae205e423583c7087e118c82281ab06f92c563d186250bb22b8c2e08cc52a2255047358cb695bf11147388b7493bb27743d18b1b0f5610ac1ae8d3715be073c58a875526d24d2c42b846f07f24ff4a0b8c590e621ac4aa085bd1ac12c5669b8b151a1d237e0c786190bc20814aef8c0303a6237a58dc7a30f5633a24eec7a316361eac2158d3719d22b7c4ee840296371eac58d4a3f96ea182c5f7938f2a824d2c2de885717fe11bc64183f9177901e603c8539169a2f9461487ef2d7a28fa5a6c60b25622c545f74b13969a2e0a51fc5511a0d06ae0b783c7162606ac1f98a3f03121f945ef87312696122c0ed8c35817a1b94a298af298671b943c94c2999f2073c9b44b1388562bbc5898af8984f297c4898a28983f064403e81c4982f1544a284c0b8b6e4cecba84c059b5e1f6a306c06b0c19300e0c785e10eaa2abc52689b50ade05749b54c018ee63bac3bb41ab8b8206aa260c69f09812fee851833721612fa61ae836b14a12d6629e8b5897c7030c52e4be18aa2508a5efc60b27aa4d7c65a4303860622b25edd00b21c615cc8764bd59fc64e648d14087810e02925d8c6fd0012582a5d1c013031a52b218dc31b2c960c724d8c31b13612e869a58952898f131c6384b7583962dd25cdd0fd20e12dd69b4918111992c3631e8b0c87970f2c85e4b13839e2c4a5b2c5fd03f52cbe8cb871323312c860a38512962b073c2118b13886e4da49a588572dbd2c3632186f8960f01cc579c6e50f152b2607a9384958714f447c4aa98f165c943c649dd86ba21f69a5885710f9276e035853f023d2536378887581c25e1a427c84f10ea1e8c6b9487d87f611ba43ac7a9109f06e46a7879b1aa11fb65b28d088d07173403590f48bd723e403787ed10e913be27786d48b2706440e24535932e284225ec2af1e690d26213868282ff0ff40bf41b9959206e4a9c8ba1097a54e41a489671a1234bc4ed89dd1ae250544b1884f0dde4d34a588c03079e28421a4d5391a5e014c213821113ee081c60181cf1ae20d249c08d08869354e44ed89dd0bc2064c3aa90a906921b943c785fb0bee4fec96343498eaa34bc22a807306ca3384bb280dd055e0d2225ecac9037254e42f541b98a6a06e49778aa9097a2e8c3cd8ba4897b14d40dc86270aa214e495a85b9278a27dc97787d1097a164c43e879b1aba359c03586ed097e0364070853b8a764d0243ecd5f1ae635a4035869b280e17be43a87c128e1164e9778ac2897b06e429a93c513ee189c2a892ef0fa2164c25e8d311ace35cc481891e8b27347c2f78d588a6b2bcc5648d2f16262e840dc894d1806164c6b88d5b10fa51ec628817907fa14d24a6cd2f14b234241ea8d708b2734bc4a68d650b2627dc55c8ce08b2735c43be8592929b06144a68ce095e72b242f5cd6f0f3635c2291c42f16a912f625e8522837306e43e88217041e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f46904e019c023f6c19a8fde9c030d0419d91769bff3acc77d82cf1d9937ee6f5913d073640826f5c3990762413a6f4cfef23260cdc8e54dc59b8a361a6b6cd6d2511379e6f3915d1d660a2c8a44de79bce09fc1408ef89bcf49741418ee69bcb4a3c8e8833f1fe5373e8e59157059e49ea6e2c27504d645226e1c25b04b218c400382409b833ebc7b083391ed536fe6b78db9867a2a044d14db79df25adc7f94d8b9b163f3a6d7d28f068a3fca6d2cff51e2a0b9c7eb4d7d8292183218fc31f1afa0b9c94983451fe935ce6b991989b3335a48cc4d93a2ba0b3c8e84d8b9b1609ac13b8eb29b1b3b3477e833f1d0d362e8ae8ef904d2465a6c4c5692455268e4d190a2867b362419e919b066a47526c4d1cb24fa0ce48c94d87a32e441c1409188867b0d0c19e91769afb45841a28fd69ae73d841739106863f3ebc1a28f14849f0c7c1274d7188ea30fa6b7cd6f233645dc19f8fda9adf35bc84383391fed35be8ea83451fbd35b68e782cf22b535a688382cf22ed34a63bf89611c291b2e694920d0d9635a26b5ceab28cd35a6389920a931326247bf4d67821e3f8a694c6cb1a513596ac78b3e9ab335643c947a596d62dbc3d28b629ac32a740358b98836b06ec0da85b69abf08ac11790708d971b2c66d4d5d8f4e2e4a6adc9e101a64bfa365c6850d961bda6acd07106363a826a7c22f0d9e2a3269bc68526711cee39d934297372e6c838475b855211e43ad847e84fb09f4132827122b909f6883827d232d34ce342868d0eed2e6e3678b9a9a630b04a144d2f8e464a22694c71b0e3e4a32693c619201d348661f80729a3f05b480548d58d22378a193c3271fbe0c8c7ed4327864e2352687c11902263ea2670cce11dee04447434d0b85461a44b944cdb99b64834380920e833b06741f24b239646317c5024ce58f2633943c74c17982e34262cf953a99ef010c025851099cb17fcb2582450a2102ce0598ce499e733cc73e81091d0d242618e890899e704340898f148d2f4d3c9d087770b3e1a5a631c097013617846314289851209bc8cb4cf184da3b9a677c2852311000e3e5800286670ccc77c828524b90cce14482871dcd0ca61998329064e3fda674cce91d660a248ae4ce984fa09ec77c4ce583f25992671c4b70fe1338608c810d1fe1336e38d8cd78e1e4a4a65fc335196b0f3412548a78d9e229a654c04f021e03a2097c059025d321626d8c84994707e46584c8b80b60a5c09dc0390276567a45ec8bd0ded321e338830b2ba504be0978096990b1a1414e93e0818b028408380c499030f34a1c4c798a56366a633d6511aaa116c6804c518072586a223d6991729110e22395eb1712110c5b8444796fa2e542278b72887331446338439088e2e22633cb61087a2dba62acc5516c60dac5024c5586be0d745054b6798aa1bb43778b66984f319c3778c2698cf35ac3788ce898c334dc687844b19d1292e98e81c29457292c0378a2a81c7317c50780e31409317e06e80df16cd316e3768b9c98ab2dbc3788b9e98a7177459b443b88762df422a8b9498a32d8c5be84531729112650580df171910ee224843b171125fe000897e988b3c7479f85731e8921ae0b5860b269659fc4354c418002404a438c5db031e21c261fc00121d130d67cd9149059a4702306d0e90c1a423a614c0391f91309e3768cda980f43dca2f4c03a1e208f402381bc97d335fc60545e58bca2b5a5c1d15f073249025bac15d29e12d768b08faf059a475239bceb70e6d2d3e06588d1031a064458f40b1816208025a6d34927a12c6eb1c8b17959e0972276c50f029a13b49de4b159b8a526a56fc55703892b1eb888f3a90d7182c2b292db10d6215427294aa95531bbc3768cc694ff566468a4a3f8e8205e251ac45f0416308a043c0070472021a4f2c35f23f1277605e943a8a6b117c44f86190a6927563ac910a934743ac19c90b09337060407a8cac93133b4c0838fe292fb47647d5495f8012257a4b6cd831f8d257e2769486861b0c3403940798f5201e24adc4e9086e519a4abcbe9190925461348a7e91f30b846ff48e98eaa42a23e7c0a10f9d235e01592ba919f1d4493a48758246279242ac60b1969200e09a93c28e9315143a444cb8bbe132a3f4c6312ced1cde3a094368de702cc46b45838b825d5a2abc5af14690946189825089cf08b485544a38aae128a222c8cf18ce04344be4213a83a25420d5c7fd10f62b1a03cc1ab00f2213c22282130b9e139c1098bbf042611ac10c92b489cf1e8c222821303562c7467584e712da2a245f481ab04260fec0b4858312b611ba2c1c8592746069c03585778fa2358a222c21303561e8cab78a890f46111410985cf03561f44a9d8ceb035630346b18d6d039657fca348b5889cf06ac99a44458c4a084a220c6f310e910fe0c7949e886f185c3ac969c88470dc403942138356244a0f0c48709122d3a0e6d26123820cfc7f541ab839a07840d58423042510ae3a08f4088471d047a0846b2712160ca20421383c206ac0e680790846084c21587a313362664a4d442b8396110497792e10e82500cab593430ee206dc242875309ce526c280972f0f260d4420e8802842723a4a4d87a312ad06ae0f081cd00f210ac2ec92ef25c21d540d583f3042627dc1b584371e8214e43d1843f2a7635a221fc46b2d7a037c3eb811f00ce) (ReplayFast.packedGroup 6 0x366c28a90e9020e0284110821f0342079c0738cba93b33fd494983450e990c7e352829b08da0cf44ec831e949304c487449d98582093ca858e230b670524874431f85821a9414d846d049e08bc19e8fad053e3bec72f8e61063e4c1c05c86330c7619142d9474d949e1e8452945b39cbe39846b5431f85820a6c127822f1b4a041c05c831f11da390435386ad1ad50c7e160831e88db1a9414f833d1df6014414d915f0056497c131874d00e60dbc1b882f723a616cc7fa846d2512140c35789d92526201c34083392d1911b68748a8124f611b419a8a490a9a332a406d27b150243a22d9d15f04c616cc19b9173100e47f43a089d90d6252423a6c6a5067a0a6c8af925f05821d34799804110191d3619e874d130f04f4874474d867a3fd416086a5053e3bec14d915f24be098c4c391d317620cdc2358d710e99261e056945f101b0ec4836433d8d4a0a7c14d898700e60dbc1b88701067a093c65a8051178632fc6af916100e6357c930837106de098c385880d108e43ac540822124fa06846a9846d079a1d742034d5f8d0a31e265fc29b049e56147114bc3849e1c043528263197e088410f81a103ce2f0c8b08fd71ea21a146cd80a1020e32ec28a80e781ce1f4c3e14bc383421c0435282631c3234dc5e181071fed32fe66d908f0e16203c286802b1f9a5c1479d4cb59a6e3bf219ec7010e321a944c3807306e20dbc14f829b04c60bdc6af8dc500a232fc357916124c21c2c875880715020acc19e8cb524f91abe1b886850d5d32fe02887190536098c8e7925b22b61c2c40382b31c8e2a0465f92769b8b3acc77b8efd0a0614ac77a8dab9f06158a6afc7190d4a098c6af80511c921a146e285031bfe088410f818f1c5e36ac6f991591fae446401685b30f8622f26d5c05100561c2c403880f0f8e22f46d585b31b7538be75582029c3300acad5870a9bff098c8588fcd1ada423a6e7ca4900f228126e2d1cf1fe2456c6b6c5b3100e1c2a6afceb31d0e3b3477b85b30a06201c1118ef49ab31a9c35692c72801336e79d81071f99301e6038fa9020e3fc2603c115021e3c52357c52b0302158c95686af29bd26966e28a811d4522f6110821f034207d403b84b10ac614a445e49878d4a0a6c4d2824f0e02261c3678d31049d269616086a505361c6438089a5046e0b046b68cdb1c3126961608c07015a2692603c6a505360a7c3808d590e320b041318e4b1ada05045d8846b1ae237a43a6cdcf0e9a301a6accdff114e3bf266dc1410a56461a5d8c2c106f90c9e19390d0973738bc7168e3e8d4b1a9466d879317621a945cd8cda97632ec46ac4cdb9d5e1a9478c8cdb0d0a357c3c987390e7e356436788c69e331a9466d86852a6d318e3b5876d18c50996132912a98c7504c6314f0d8582035a779cfff04e209bc77c4cefa2f633bc7604e3f836a4302678ce3f04de33c271fced304e647e2132c26704ca47e2255d5d3025f19d43c94097807a321426d8563012e04bc2554d7daba656b433a877097b72f6c0dc4ce584e6497a352cce50d491edea29878e8d4b1e4c3db8e3f0d4a093c1178d7d06e650047f3878128a60afc0048ef30cde38ac62b87412742126c26684cf0eed3bce26892449dd714dc2b14d7d80e61a943db8d7d06f53b9e8cc871923293b767518f3b022a43923dbc6a50f6e3614a0047b78d4a1edc3528edb849e02e42874ecba11e428c13390d69d7f174c2ee881e9c7f339471f4e79a1ce1c4c8744e499ade1e963d28079199e1e846654e47a1ca1c648744e3f8d4a0dfc626878f0bfe391c2874e039b16050c7014c49989216ecaa08c3c9c533d84760811523293486672824e902f00f4b0546a58d4a0bdc4d446a58d4a034c69086a59c9200e41bd837f1d561a94b0d8cb11c7e550a352c37b06fe3594724837b0612205c6c38cad1cf21a9400a813a902f38a46c188171b0d39261bd830906fe3afc7158ecb1c925bd47134ecb86fe0dec1848e2b1c921a1437b878128013afe7158d65877611d46f48e6a8d4b1e4c3b5873f00721e3ca6f85fb0bee1a946314c4d9aca01e462587a11899301e02883cd049620644238407034206946038e52987f087c61f4ebd80c64caa723c149028e391a18fd50b063d38a67148eae9d77279c758c7770bba026a747c66b10410c7e11b831e99a73a3c5974cd180d60694668939f19a53abe745928d0e024a3a714ce232c6238a2747d69f0e26474c19b8ff49d171c1c38992929d0704e401c96009cf339c438c915f233239d6133925e9ce3493492d4e4986de3924735d3ad185939567668ec11de62b047704e53a06e4084167906c9c97470492f82cf2291392671f833c9c8f428c7518269211d390652887a7149d38fe23a83ba9c7355fca3782a69c6f0cdc8e94e2b9c564b948c44e2b9c5609a493191489c573acc1338ee69c5338a4380915f233209a477d4e29a33645841348efc9c4f389c9448713250d389e38c8e258e3a4a32711ce2325161c049444e238e1a1c649494e1d89d255ea6e2cecd066a3bca6c3cd871b8a4974133915c9c33458416791d49c2b18c412e4a2b9dee39f40858e8686874a4c8cc834324f525c64b88a2b13dd383e03092529c034a348e882d51f5537a67008de88f9f4a348ae87cf1f55194e329865722bd38166c9928c97f72fec7e64e03a11e428c13590e69a43)) (q (ReplayFast.packedGroup 6 0x229e15385b12d525cfa132c26513520c644ec88a71cd527664d482651cd621a4735835f2761275e336974a935309946df8e6a90af1c1c423d15d1f560b348e844dba2ae472c1668fa484cb136c42b870f04c9136e42384da93475e7479d48479c56050c76544db89b6361a343c17917b5136e71580771d96268c42b84db0e1a39c226dc6650b56211c26d95a1103a4e1c34381b4934738446f982671ca126263d396c292cb1e843d38a88917b3074542426584ca45ea453c327024a268a434d17b23460ce4907427d84fa45ecaa7920a90cb39246dc87a4908f19942d5884690af466c8b0826724c1211e26d84f71dd5207626d94208eb704943ad48198cd61f3e35795b0826f04dc38547c9958e4302365c007007a384c199407780ee1b2a194c32917a91d6e03081f92c590cce199920b23f20a2c769470b99d244ac7698283241509e65f482791c5919fe9d0957e81cf33840738ed2813f336c7514077813e01dc33f869126711bf66038a2a8db320d4a4a46bfa2be497c8b983990762490498e906c8d5f1a2c70980651d791a9634595368a1b087487444078516497a04cc0990eed0976ae986311bc5059e42b8fea80ef027c03b824f051a348203bc167130e059c04f840705820c248af825d04c60a54149836f251a3bec46b802b101e1f1c7578e2702523fd403b846b896e1026281928480ef013c03b81a1044243a212ec167080e0c248af82c1013e19fc4c58efb0a1a097494685030506338c942440782ce027c204850d080e1afc7fa440782ce027c204837d0a1a4a341bd828d00e611b434882611c961d9c131846b078e262c77d8ad9009e389c2819285091e12dc4328869108e1f24203815503423c2c7294409813e0dec14a8eae87770a0492f433b98c63d020b3c09f0d4a19fc0b38375028209720b3c09f06760a3418481668677027c33f898b08121a94357836f2b0236a412e85030e26474477c8ff31bce0eec62b8475282e519493c833b12e10976348825d1c3a1bea357c40900e61c4c6c9416782ce56940088e148d4b102404f867f0d5e1a9435fc1291c4d1abe0a08e268a5314a475146a5813e19fc4c5869108120dfc1be8263051a0b0471387131cb645748e88ef91fe600ac38586bf009e201c40787cb0f8e564493c88bd21cd19fe2048eae8cf7505c329c9e704c114a688690e68813027c204850d852a4c7c6c186fb25922082236c0071d4d102604f931f03c21a2c116896487af0b041bc434381a601ca1a0ccf313110cf6054875a863f02b417e83d6856b181405b86fc813f027c36540e79ace482204fc0e7013e2cba112d3290b6a55fa0ddc675061222da04fc0e7013e389c0a48e78813f039c352809f03760dbca858eae8377027c07386a51d5e5614757837d05ea0b044538263044a06ec9468fad1fea457c3298055068255dc93d8807056650e4125c3c708c506ee757837d05ea0b0445382630e263fcc7d5915d0142299c018880f0a1a06ec06342259d5e23b48fe8d4f0cf608949468fad1fea457c329805529a655da112c7131fe63eac8ae805529a6299a0ddc2631cb639747f98fab1b5e1f3c8738107250e088410f8ef90122063c0dd85630a5216dc3469338813f039c04f8e272dea3aba075c0eb066a3dac08a91ce81d749dc08a8fa4813f1a9404f824f0532039c075836f00e6380466987131f5a3fd477d81070e9903ae352809f049e0a640738cd3044a3eb47fa80eb1df5089612782990e260cf47f98fab01d7041c6e7409f81ce1a9404f80eb06de461c713852b1d5d03ae04f80a902ce039c352826301d6457c7138eaf0a0614ac1be92850ac60b047c140eb8d4a039c04f8713015203ac0b3c30907ad03ae1318e0522ba389c75785030a5636ac941409f81ce1a94131809f251a474c7fa867f25f2205443080eb06de092c56c807323a64a3433f8ff525f22054430833700aa029c112915f1c4e140c94284810eca00dc2488efb0f6615c401c816702fa394a075c26323a64a3433f92f9102a2184075824b85323bec24792850a06389a075c26323a64a3433f92f9103a225440d87d5102a202419b805522be194c71380eb09621a8c3ae91fc81d7474c05385630a2a140c075928503ce30fc111409f8e26039c352831f06de0d0c14c833d00a20f5c04f807308d6098c8e8969f24ba1afc71386d90a064a0c016874d21ce11d493c83cd0496205440c92fd10c2211c15a848d081201ac91f84070f624db21a1c36f00e61c4c702431f863e0c241be433d8e263be218fc0e70d4a098c18f87131c0a47447f98d6d22b90c7e3898ef92d3e457401c925d07620ecc1cc91fd20d64a4491f815d0e8205f2073c6a50536039c18f837100e635cc09e90a2863f039c19e831f08da0d0c6af8ee688db1a94073833d063e0a6c8cc8d6900e60d0c3578ee68687039c8cc870123350cf635280e705360dbc0398d731352366218fc6a5053e039c7608fdb009e466414d831f176201cc17b8bc2863f0a7c7608fdb009e0a6c883802b1c2246641318d6922ee275c0538807101e1f2c3e393211bc2466c6f486851dce22f485140e78d4a0a7c14d833d1df611b41278fad063e01cc1b7837101ce5614352833d053e3bec14d846d049e3eb418f807306de0dc4073822f21d22a041a188ed1ab247f2073c05104c63fd408389d90d0a) (q (ReplayFast.packedGroup 6 0x7844ec842c856b27649a792c2854f4d3c3b842a5893224d2151c14106f90a26092889284cb141403b410982120c620dad0e70e3a43920afcad903ad0426372942881d7057c1c6403f80ee09941e1803f021203ac15482a30dca03220b3c64f27421ce49fe821a81ef4d3c208403f81d6042403b82650d8603dc1e186fb0dee1a3401f812d024e4e4c3bb8ebf054d00fe13280770d8603dc37b868d0c8218fc37d852d2dea3a5c1e180eb0212059c1b792c328f61d040da850b054a521c01f82a6836b24fc15380391c71059e03b812b8dca0df207bc0eb021201dc13286c307861bec37b8e97195a1904347868d01ee0dbc961947b2afe1ddc39887410b4613a4a1485330a721414280812b190e06d404f84751bd227541c788691caa059c0838cd11fb63fbc1e68ad4836b099403b86c3021203dc1b7942906ea1a5c08480f706ea01dc13286c306de50a423a8bfb0e9904ae36186f706de1bec34784e90a6614140398e97186a0a2436089d509b60e3c7c783c907a232ca07bc26500ee1b0c37b868f0df61b949c2837c81d7042403b82651aa603ac07b83c3025606d2152d41d0a1506d603b81091aa603ac07b826507861bec29786c30dee1a340da96f51b4622f4196847908fe07e43728d5308fe22f403983551736086a0dac33d0246259415240f781d601dc07b81b5007a368c17f8326836b1c9407582a3021103de075810904ca01dc15486c30d0a4cc437a40eb9aa6042403b82650d860dbc1ba80730df61bdc6d188bd0d1e0ad4abc96f501ee321c2a48e291dba269423a80ea81ef09940848d5300ee0dbc03986fb1b460dd445e86c30dee1a3c15a96f52af213a434686410c7e56341c0805910ea142c515803f134606d4aa5809509f6135464a80f704350e06132810900ee0f0c15342b589d214cc28282b5190e027c23a95e71bd10ad6af382898d8237a2084c077138a04241c0826500ee0f0c144977306310a2603b82418a0a09f2084c077138a0904626872502120e041448b1904f90a26144872502120e0403b82650d86120418c814f2b1a1bec37b85270d1a1dc43bb87830b360ad2240c72502120e0413e813f21ce1c7c860427d84fa1c8c38e920a860b4ccc161d55d0e3a0b0a120c7250702090403b427da4121c7c9434109870201dc0848ca104fa4ec454f834084fb01dc08486710e4a0e0443241098e4a0e04144807704ca09f49d88bdb02121b943618505063208bc6c1859882130a241c0872527622f6c13280770212120418283271cd512063618dcd11c612025edc07717ab0d04073c50501cd0e0603b8725070255e45e1812d0262049c5ea88ed06e6268c0394bd5989a0de41858d8a978701dc4dfc6e506f50e0603b82650d860e0437d86f709524e121c0c0770e4a0e044768d8706f60be46b248699ec23eac73e87651f4d1a5e6f4874c87031c9403b88ed0702380c6264381989a1a5c1c0472580ee0f0c132428980ee0994af48c570e4a090613e8671051200f437282408e4b315c6a995e90d861c941b986fb0dee12a42a984e90a66554409693931016362a392cc572bd20dec34bc30b1b0d04ae23f812b0551042634b81090e49219613e8289007a090a240c0392a1e120406b449980f226fa243c4870912126234bc6971e291c967f1810b24111a5e7bf81111f5119feb6b8a750f462a1a2ccc2bb0903007433f944884cb01dc3728077115a0992084c11702123fc2196c32d090248246878ef68903045408b8ed2865b3dfc6878e7c84cb099403b832d007a1b94a44432d8d2e120403b82650ce208ac432832d0ee20aa4ae68739001e1b74392432d80ee1b9443284810d4e099414d807700e62764434832d0b31271637294f290cb01dc372807729e6099204cc03d01311a5e240807704ca19c411589c510ca00f43b8873918de1b7c64c869690cb2714432828905523132144cef3051245ea5d6c6e500ed271603b86e5090201dc13295ad13b22714353867104562eb24e2c865138a3132597c0790f461eac5d44869845614145e144d389a621a24b2c2a9194121a690787072415134e387871f251d0a26779828889032cbc2698d5312ca21a423f813309012f0e298842c975b1b744634b2f89a6099403b8965165e1b94039832d1b4521a626988691b452cbe03b8043062e529258cc14508fd0a261448ec0958f3ca47d385731f6127166788cee865b21a46e082c7065926a69eb8b1889a7134c6b78da291db0c2ca79489391da0c62240c893090123b606988ec92cb0c9c6d1432da2ee0cb48ea48ed938a01ca453c8a7063122f64b288bc8f67224c3d9426584ca0c6403b88a78dca141403982c311271c34391920e8f674824240c70f25150996132848106ea2192360c47513451206132807710ca0dbc24086c109a636e42ccc9d711da276436e85990e4b4b0ca1e86968d8335bc6d1807316ba099403b89d90dba215c6b78da303c21664a1e448184ca01dc24084d3114e141403b886509a61a9c1b7853113b226a2269cdb91b45120603b850504ca098c03b8507090235bc6d1807713b21b745338d6f1b460784a1e874d0a9a2602240c4d3232a456c8e7928b1fe24a0492d86810d82564c02a80a7090200dc331881511261ecc1cc872502a63bfc91e4a678e3a1c349474a2b9b764ae46ca49d98e722eb24d4d50f0859) (ReplayFast.packedGroup 6 0xad45c982cd8f362e5215ac7a90f462eaa153d41128b1017602e92ea852f247c951828a835317040b581a8851f170428e816b19390a2e2a293508513030c589427d87e62fca13cca6100f22822132ca2300f227fa12ecbf100f22caa120ca6f00f228320fcc4551e7907a61f78d0283c3072c4aa81e9086a530a0e6c1cb17cd06d650a8a89144e13e4535407797562e1c22a8b3280cb019403b419f95522f0202fc05f033d059e5f984551a2d04de0c281cb0c1605ac9c693d482572d6c1b28a14824f152c035837d1dad048e2a296bc821302e491740b38222045c7394099822a3c4a037c06f00d201b4584406f94f601bc4fd406580ca0b3c1668fc080c3018478d81151ff901de8f38f7705ce448a032d17105aa3d72031c4b92b52235a030c10f020e3ef201fc03f00c60264030812d05262f0a030c09900c202cc03180772af21b94039837d024e04c44d140618166018c04c803f263e0424032803f0132018c08486c50d261a54ac08d8100ee4c7c03087770ee21e0c3f589bf026a28d4a288102821302cc0318077013255e401f931f00c208b41ba836f00e6042420884991c1e58b428286172d52066c22f86e10a62167c2d2847b2a96256a084c09906de01cc01f80b300c601dcabc931f00c25214130869509325aa470740b3807e026403b828d11d9026601f80b300c601dc09581370132354c091810881331b1434980611c2602646a94137953e06d2091c12318a208b42b580391c1604dc0c9833b282d04de0918c5113ce4fba095c03f0166018c0308e13025602cc1998c4c825704ac01f80630166018403b86c51b02384c34984d50ee22da43bb87830fd603e2095c03f00c602ccac0847f02661eca059c03f00c602cc095828f036a354a095c0b31aa604ac01f806300c2059cb16813716d23b3a095c06300ee04dc08440b3807e02cc0b38297025601da0dac4790de611fc3ad83188167018c05982ab00ee0f0c3df88a6816700fc0318061052219ec03b8167016624fc11087c90cfd02ce030847908fe02cc3ad81f906320a4433d821a82cf01dc03181370f7e0a2418c4137807e0a4403b841109a504263df831881cf566c349805b1c2619ec7584063807e039c08482931316078402d8e13266e01dc643806306f60be413c8c571b46149c6f282810399042601f80e700b60424acd8e130d22134a084c0e7007e1204147813700ee368c19486c92666042209bc03f01ce016c0318077026e566c99b8e130c7e09e209bc0e7007e0a5c03b80630257134c02d82970cf61dc4147822d0d861a44685934f1906003c04a40e7826e018c01f807701ce1a9445e812b15ba01dc031813701ce00fc35288bd04ba315a095c34106f60a9c62b40e7826e00fc03b812b01ce0a54208850526660dc46d140e78256120403b9333026e018c19480e71c8104ae031807702ce04ac01f8167051a0a5403b836f00e612040da8db711561c1c5ae41b5826e018c45e4167826e018c1a088bc826f018c01f8077026e059c1bf8cad0f4a19fc19e834126660ca20b3c13700c601dc0b381b506220df20dac241026e06d413e424184ca059e09b806300ee04ac09b8063068219fa09bc06300ee0ad409b8add00ee00fc15a81370516090209bc2b500c600fc03b813709f61044533832d250d04de03b89d72666018c01f822d0d160a5423c847f0a0a121c1bc81370d86059a1bcc3cf07860ca215ac077056a018c01f828b06f209f41bd830b0dfa379c9d8437980ee00fc03182b509f60a2e3328e13002e1b7414542b580c600fc03b8379056a0dbc146807309f622ac1e8884689f713ec280946489f716c42b186dd09ee4cbc29b42b580ee00fc031837904fa0aac2d8822d0dba1b9427b85012912519400785632c8a0ad21bcc29505220c6437288ac854f0c2c6f34279845a275c15393a11d7509761a08ca10e1506d601f8297052a01dc0318bd50cfd04de0f0803f00ee19943458063045a1b740b340659bce315a031c077007e06d4031825d0822050409c8065027a4ccc650852906e239aa032c68b0cca384c35b932500ca141c42e406384ba01dc99981b5194200fc656833d06521e947358da3026e1a2c3328e132b621adc03187550bba09e212ec4fb090207840da803f00ee09746a98c4d13ae0de43d282f906161b7c0e6828b1bca0a04293c52d22c10a2e116868b0d6e177407b425d89f612040da803f00ee0dcc0398527264a315c6d188ab1bca073414582811b1a09745ae852d9fae0cfc88c452789f600fc03b88ab007e06d427d83731d42120403b89d700e6149c5158b5d0a5a1abc42b452d9bea365c70f452789f60dcc0398481036a00fcad88dc3093113ee24081b500ee1b743729429007e01dc19483191cd619c4365824289ab0ccc62b43719bca0cb65338707251506d61968371007e0a5409e814103690dc6196837100e600fc14a828d00ee1204af3849990ae2d72240c03f00ee1046361932e87a31c747ab43819d663a541d28ee0865b01dc01f8cad067a0cb499983290f4a11fc09f87b2865b01dc01f8cad067a0cb41c087a4865b01dc01f8cad067a0cb46d1838186521b245d6942885ff002417f432d80ee00fc656833d070218ec196438180ee00fc23f820b021232b4116847905220a9c12a8468867b08b436186911b063a5c327432d845a)))) (q (q (ReplayFast.packedGroup 6 0x1f4400295390c4a176ca9d86210a72055c08e8079034606ac0e580df035a06d45e9944b03da4eec400887f2f0e1ee453f86ed0bda4dbc68141b5839601e47a087550e621d040da948b1aa106d60c980df03961bb43a497870b22220425f880500ce292c0f041ad9a861f7c68941ab800a54e43128157023a01e43e881a304ba25245fc8be70dda2c5413e85bd0356258c5ee41aba9023d020d1cd1b1aae1f7c5fb41878eaa048e0c983e4823b061c00285db0c4214e4a9d95392ade1f4408e8b8b171a11245ca8447093e148444088050a8611745b1411d800a55bc0da80050bb654ec0d187d1000a54e42ed953b0c4214e40ab818706d610ec0c080df0f46048c5d5893b17322e2443687d7162a127cb73811d174a200405e85bd10fe5874bc384e50e0e12ec245851125e21e2436e84c483471e8c5cf4187800a1894a9c8b290f462cd20abc1a300f21d7400285db2a761894a9c956f0fa2055c3cd818314f2352c06f8d1d030e333a0abc07902ad068e00295390f520b320c4c79b1669001600293c5177e085c2ec81890346069e54d80791605068e0c48005177e17649e2820d042e157ca20841d034601e44279315154d068e0c48005278a085c3d48a96831300145df85d9278a083410b855f288210740c4884f034601e4305816b17ee23246ab845d1999068e5df85d9278a083410b8b9316662d5c5c34189800a2efc2ec93c5041a085c2af9441083a062403c884f08661b940698d8515e61cc443b8e3d039e2f9a0c4c005177e17649e2820d0abe51040d1884f0aca06220d1c79f17122e945ab8b3483134f1410682171652061430987d117162df45df85b908762e54ad7874b0efa1ffc40287bb11c2127c3cc8b8d0dce305a0c3cb5928d252d20c1cd430f3635020abc79b17f104ae68492ea800b04ac2ec92b500a6001206dc58d0f2e5af205fcd45017e3322060ccb9017f0d7c3789404800b04ac2ec953b000a02fc54b8afd160a1bb40608ae712c62bc2060c12b0bb254ec00280bf0fa22bec4838a97256a08640c086150eaa066c2198af101822bfc2de93592a81030675b87411b1206ac57940bf80f2078a002c12b0bb2188429c953b0fa2069c03c8005048229c453c85cb093e1bb406d8a570eaa09e43b987310e8255044fb4005825617640d3841d0c3601e4a9d81810c4214e43e880bf018210cc0028d4b19fa0f5468a400580d601e43ae8183138e272c6818d1d03d21eb40c481cf02d206b442981570e3e00120c1c49f0b9601e437680db131e33b40c18cff1d6e1d04ba68af28307073c24f806b0b96182caa083111d3a1cc45458af30ee61dc435692ce81b7183c17c40c180f2350c67d83d51a2502fe09585d9256a08640d3841d00f254ec0c086210a7218543aa819b08661b9405f806b01b626dc6a58d150c22073c3be8183030e036406081f50df6067c0d18eb70e823624bc181aba58e1a243b741a380f205a40bc8d4520fe182c435828f0e264bb443781a2830f17c4663418380f21f643ed886b0ff64e8c6498d4481b701ac2e5875500f21764a9d87730e621d0406d84bf14fe1bb4aa08d5081b701e420e80e11972073c71e8cc88183066ca9d87d10c2a080a05fc12b0bb2069c3aa80790fa2344c02287731a7a1cc49da400580d62d5405f80c1000a061c06d8c9f27da276a0abc183070e327c0ab87e4834f04ac0d38a0b0fa22e2c03585cb0bb254ec5c68447097e03845b141a78fa210740d38443036a0dac0d541a7883a04ac2ec92b50432188429c953b0fa218543aa819b08661e8c5cf8b99142e35841fd836b034e21643ed846f13b610d406c8203840617f43018c7115e627441f441a78ff64e8c6499683034d0be60c4874f117e1f8c43c851b111d078e3d18a9c836b1e8c50b41ab8f462e649f28b7a82570be4095855100a6189a095c2f9025606d419e8b0f13f61f44584853f083a2c74218805315ee2b449c481cf018606e4376860b02de078c3f7934b10f206ac220978706762aaa19ec1b5067a0dc63cd89fc867b0be41b8812b067a0be21bcc79b15f10dc60299388867b06e420e843121ba01ca0dac12b05f21f4420e833d0862014c0398627256a4e2429c85a3037205e40b48371151229ec0da8a6b07aa297422f820101b229f45448a6b0c1605a424f86ed0a422e8443d437181863c7428295b918810d060e58185051d0cee06c833a867b04ac17c841d0b9a10c40298073256a4e240dc8c1b02d21004399860b26ca0e0c86e879b145229b41e08a5f08be129a19dc20f0a7504ae0958333953a1e6c54d412b866628543e88b97173a14fc03582f91756316c218805302564ad49c48dcb0b42168c0dc8179166605b419e833b07de2de422f931304024cfc07e433d972e026c35c8b470d3e3a6219dc6fb20c90cce17c87d100a6189c9c4853903720ccc19d879b173d0cee19d879b142d0cee0b6873308021734035869b035a1ef42cb876886671e6c5cc42f98fa2185417c8c170aa213a4a9d8627288223bc2cd859f25d607cc271896c85f30ad403c82f9160601e43cd8b0485f30ad403c82f914ee01e43cd8a7885f30ad403c82f91a9201e4196c7d11a820ca603585cb1aae1bb425f80e119990c460b5860b034e4bb463a87e285f30ad403c87d105f20c442a5806b0bde1a0a188c79b1a950be603c8bb4856b) (ReplayFast.packedGroup 6 0x11bc4cb84488237112c2aa40c981ea081c0c7861b0192041408d811f035a0dbc23881e500e600fc061842912ea24946be82bd2a6906b608f83cf01ea03240828207031e06b423f843104fa01ca0d6c11f079e03d40648105040e063c0e281bd0baa11fc2188d91059a06b4039411f81ea063c08d820701921824aa18201039203641ac835106de0d2c033811f0fb24d2c56b8072823f153408f434b81ea081ca5b834b031e186c95f852712ea368c1c2844b11ed0d66b8f80f4823703d410384bd0a3e12f41e7811b01920d2c07a8207031e186c1e58e21094a0d6462b44a58696149a1e5c1c5037a4b742ea931b0d7220d412c89ab06be129485f83cb213d12f608d834b01ea081c0c786192a8652dc100933f0bfa12f402c84cb09ce5cb4842803d2cd9132e26586b8897b03d4103818f296e046c1a5861b038a06f496e85d50d7205f402384e7210a315a08dc0c9069603d41039355124a046c1e7931b2756147c23f84bd06aa3ed228fc471074512f684490bf073242f208dc0f5124a019c9aa81650192081c0c786092a8608040e480d908f611f420e835103be1fd43ee811b01863ed2064c61b019212f445e44cb9296147c26544bd81ea266c0c78207182a03241a584bd178e022c1ba947f259a1524052804710e618c4b988f028a93001c00984be897b032430d84bd08621522297c427007d12f607a80c9040e063c25e852f025a051c09c820103f611c430081d3274e3aac132866d0c961d1c28585d50b020702297c4bd01ea186c3d0855308e200fc29788870852311a297c0f5040e06f4b42834b031e07142ea80c9136a1ae42974553840e06f40c781c50baa199c4cd9543296e0804076860129e204d4024850a8a5f14bc0be80130a5914be003852d84b2421225ec0c901ea26d435c834b0c3612f471090f1113a315a25ec0c901ea081c1a5861b037a5a1429380730a5a315a252cc390f3a30ea240c6ff243d058630c8d8116ca589a064c0f5040e063c30d892502c214c4213803f086201cc15e80c903ca25cc917837b0f120a7c3b841618bc2063c30c9355124a00ec103971b0876266cae884a5040e063c0f2892526aa5e3c9d585e12ece12040e981611131129631c86670c5e4e0a209c75309490d2e22f80f5040e52dc4c9818f159e0d2c99f82010a6a186c4ba88bd08fa1b141b78da300e608dc16680c309790d2e103845f18460dd423e433ba6961534ae540f58676186c07a834b0cfe01e43d0854d08250cee03c834b0675149e3d087a71a210d2e1a585270b8e03d430485530b1a2ba430487a10a5d1636304934b11461534a1a45538a62286c3d08a5e8a77014c22f8c228a4f0d2c07a861b0a4e22f429d8549807e14fe21389748a7705a42e3843100a601cc9ab80c303922682293c34b02d2066c22f80f50c361d54b6c8a5907ce05e4029803f084e10bc039852701ce14c429987a1188d14ce1fe80691d2514c63d08a6c8a3b14740dc452786de2da21a5c34b008a26221a5c34b0f422be21a5c9890c36109c01f81b902de03d4304805314b2254c9a588a3298215344fe909313e1023e03c808f08660906217803e81eb03d403c834b0f420904209c5871a3909063d082408697149c07ac53106961e842e38609082603d429988bf14364e8c45294350a8e4b246924533882633e42c3854725923412209c5c70c12104c45f8a1b274634b445285412869104e67c85331a0d0d2e298899b0416186c3d08ae315f22bbc48c844b070a109c01f843115a60abc209884d105a0d2c07a855315925ab42d284a91b064b1c079434b95c62be456982af06ae2bbc1c2844b0df62c44378834b04922afc1ba91f51aee46ba298c20b2836296429887a10f4e5b0469c85338a82161a298c20b14b22622297d3cf19f114b61f6865e8a53266c479452780f20cea290c7a11a39147696d934b2eea277442a43c186be0f0228dc2911031057e055815e88830b8422044fb8efa5df2272c3ab1bd5031601380c489ab0a4c74144d38ea21cea263c77f119d12fe4828174893b172c2f544998da24922240c205262111be0c988e48893525c46f44478ade2e8a221c5ad2589110675488f888771d4c9fd43939db20e4a208c54b0d0509de13b926e87e709dc40943e9991e12721e8d5b921f607521e0c36915610e1e30480c30a9a22a21bec7a31751075605c88ad06f903ce274855301e64f2c0ea81d326ea008a1bed429056e56e405b85110c660024a2d849a86d70004877433d8f422fe219dc7a1160909062a385410482350a198c4e90aa659a40798b1e8163063c058942e8623340403c8b7685f30b044b981b106490b360c782bd28be06f20abc44f0e9e1df4377815685130d94035854b05110a3e5fa8079166109f615e81ac84cb30544cd93bc8483304c6a54203a08e48642b9922883db063451d41e988e611c41f041e38c6231ea0f0c539288206e20dac1cb169906b606183551e6d06ae3ca87e083470594a018a8e82af212cafd40b58b9a05a420080b4823b064c26383e4800b047403c8157000a176ca9d86252a7255bc3e8841d034609041328a7114f223c453b827903961bb43be833114ae3d043988b15291627da0d1c11d00f2055c00285db2a7654e43e8841d0346352c6a48d151a7626dc0e78b151a8a06ac8498cfc8357557c7a041a3883a)) (q (ReplayFast.packedGroup 6 0x2b8c21386e50fa20d7ca7d920d279206e4380920b0e8a04049074599aa7210c4b8c859906b21e6c2c9cbef0b262f922ccd539016a2b143cd866c852f0dc405a81af8f3628a203bc43108f210d42a9847f041e54e403b8b87142a2ccc5d58a9b2b5e2db40c4c1d103e2240c5cb92cb173901de2188479086a154c23f820f2a7214dc398846f0aaa01dc14b93b30312074422e81850b9a1004ad7858306961ffc0dc8897274625743a293af035e019cb97868d04aa0aa434c86a90b322e622a9c43106f31b1401f40778aaa0de454d807716f10de62a983788d8b0e1c29fc53f084e168229bc43118650f6e11883db1db210ec346405f8bfe325429b8cdd00bd1b06218846908f11ade4b08c108d5f17ec2fb8a3b258d0c3e187866715211a960c6905e8d432884aa089fe88af11e4b0b836f0d5e3b6473643a38746115a34bc7d11a4515de5d58ceb157215da2c7c58f16911a56529845114d91476372855128821472349ca990a5e2bd2346d2c729cd1a0e2ea824529da582c458467b8c164f8c0b792d88cdb210c57c4665942614bc534465f93ce096a307ca17035a2a1a2f7c3ff07da34322c9c4271cdd0f2e0b485cd08020f2a293c38f2e324c9a22dc8fd263622d222cc6a71cc501fe03f85928747116c50e84590745115e52f8a2908ae294a202c7a116610fd62f78c6b19122d820f7c69f03dd046e1fa811a83c3149c5bd41a980d206a46618cbd080a1a74965860e8353061406e93d10ffe20049d187dd03520784a5e46538ea61774b64461398c2113c2298cb28b1f2dbc59a8bab13222e22293ca9d16de2cd429383f508ae31ac3ff93a31082163c85a460f813625c435c8eec8be3001423f45ef96e252845af42498492115c8c5445b88b60e8a2f6c5fb258e1a3c69345eb83d65cd22ebca6d0f3629aa2d8c9750b432d4469a43798f362dea04eccf517d6027457a436786f22bda03bcb3300ee2eac1b38c888aa71e6c2a945558aaa2e1a2ccc74b0ed1164621881b90b1b1d0461945878f42284a1b4c16f084e20ec74a828320d509f61b4874b118a098c13e436984c6026c5368c2b0d3a3a920bfc26301362d049d9846f00d205b474c412b935a29ac57b8bed02d205fc3f192a12c2a4f4469580d902550a5e9d9846f0aaa1e6c034826306d22cd434e8297173e4b2ca1245558f362e222a9c843166914a65c48b53170d149e5b7824916f5147e5e2818527ed139e22a844f16490da61b48a1689c7112c5af845316f5132e1ea8a5a8897132c22584591711132e5b0844f16dd13065bb8b6b213a2e1225ec94b1949129654c84958f422a72237ca170f362852231c989135111765a3879b1691112655e879b157d10ce1ad83691409104e5a487a116890f2e9fc92c127a10ee60ae83b881c727fc5038a05142e283c07185d68747291422e8a1e870f0e1c5d587a1174d0e1e3d3879b17510d663cd8aac8697326c6564315a63a4c2c18a81c2868306145c7433ba1160e6c846427d8d4259820d6c1ad016209f40f5861b1b4603740e581b902de06b40dc85bb0a9a0d7c1c3939f27d623040398731091602f449841eb8f4207aa18ac013218d07260e4803e861f4ff4bb48792859b2ab45529093154509f60d68105037202c430d827d0bc20b343988f4122764f7c3b88469061e10c43c9954511f90c3e039842f007e014c0e295c308f90b360b7854d273d09f60dc816f035a0414058861b043605e413e8431057b58d41d1427d9b6a36cc08280b10c3601cc061842f1e3a00fc0af95b91882099627f84e2848f4c747a0420194520f5450f41e5ad02205c0de41c9885e01ca0d6c1ad12ea14c40dc816f01621e845f781c90422259cae88cf900e6062c2178c7d08ae33120e4c0b10f422fbc0dc816f0b7618240bc8af9030a072467c83ef159a25ec49c8bdf0e62107421780bd0916520c03941c98372336421a85bb0c12186c0e4803f08f611e421795528393336421a81cb02de10742188053119a25ec27e81b5876640020d6c1b90c12186c3d087a7035a06d445e816f12a61fbc9a592a111463224a6085270a8e358c8618da32c0e26220dac1ad0f4216ec30481b502de55044a987310fde4d2c7a093df2542228c64494c114be151c10893bf1a0906d60d687a10b7618240b784272a82254c39887350fde1fcc9a592a126ce228c644940b2982151c0e4897b068206d41fe802d009e55d495941c995de314c58541ad8f4e1e842dd80b10c12186c5148c0d02de109c01f843100a601cc0d685e112ce307c5f2872b070a0724398873f10720fb45de83750ca65c720e4d3fd0ee24f7ca1f8ca72f1e53f45de41ad8b7602c455695411436161c3988be50a8e2cdc2ee8bfe82c3253466740b18f4202c406480791a3901b603684c0816301e405880c901eb1e844e440b181ea02c42ea85690c3603240e4818f0c32182403c8d5328061d04ab5816502e23d042428427071a5b8c01f84c702c2254c375934b114622bc6a1849508265db20b0cd531e8219fc0d6860302c21e2a058c0b1039e0324572842706764da2058c61b0192354c07a80b10cfd058633f8d5312d231342f0830f062a08140c786190a52058413286e31476226a0e4c4332d3600fa0d6c205048d02c608f85e1040a063ca0781c1010a06b423180b0835b0084242890a823f063c1028c150c32) (q (ReplayFast.packedGroup 6 0xd4c8969113066a440a073d5632b720b7a070d79d2a6a268a069c1732cb903260c985d107bd02d6271844b16e102761f683ff16f1017e04e805f01ce5744105972b01c2032405a843101fe320c349810101c2039c02f972b008a06e41b9843112361cc4069409d80be574410580e1019202d4218810101c2039c04e96d9037210c402f972b016a03241b9869308f210d466c41018a5e2faa04ec05f06e610c40738479086a5744105972b01c2032405a8045037214bc04e8c4281a7034c3729483103e0c8207fc43100be0dccae88479041611a2073c43101920de2070c0c9016a10c402f8373007e5cacae8847904162e1454c843516620744ad787fd25b60e1c2c885c102da160c1d7857b0916034c37294532801032602f82172ba102d606481ad0c3610c405a80450a7e00fa064c7a1016a03242c884950c3610c401f805f06e611e421a95d104162e2459a816d03a24e6c1d795e48193186c1c340b5ae56017a034c4e716f6113459a4017802e1522010c00b004205740ce405f81fe0dbc034805f2eaa10c405a96d90eaa14d422f819b037205e41f380e701c200fc09580b1084e05bc3498533188502d607f836f00be01a4218803f020216340dc817901c2046c39f971900de5c1c05a80c90d2605b42998c2101c50326064812b894a05fc209411b8f260c2c22d41018862017c10382bc81ff017c218847f040e01a42c6817908f22da410783cf01c230ccb8c835f123903860cb8100816b11d41d0406fac8e13941d683972039017e0959539086201a42c681b902f24bbc97085d90c2a0d2c02f806f0eaa128447487770e621ce422b847507b6062422c891d103a038405a83c10b82246caa08bb281c305bc07085330781038607085c112361a82070c35b13dd01be02f812b2a7210c4034858d037205e42ec86c10a4e01bc398846902de038c1d18bd101c2120c2c940e181c20b32071d06920a20e5c82e40e197a2534202fc12b069654e421880690b1a06e40bc85d925de185402f8755094223a43bb87310e72115c1ed8475123a038422c818881c310cc05a835f1671017e095834b2a7210c4034858d02f2176423486c10a4e0dbc263806f0e7e017c12d868d11f6249c49589230236248202fc4690ea6194c3bb809b10421adc34480e100be1e3c1859647246a43343cb844b16f5038623480ff01c603840d48baf169236c47fd41a988d207845e88fdd1d1209cc7f641898dca5814346412b886204ac10d82bc82570d2c21880690bc204ac0c48431007e01a4234847906de197c0d481ad0e8201ba0d4c469084e330467a8beb18860fb41244197807e19942138530825701a42f0834b086204ac0c4d4970326505c47486af280104ae218818902560d2c03484690e560fd423c87fd25420dbc96d88a10cbe104c26081970e821a0c22d419780d210c40dc830f0c0e16eca6087310aea1b94a00853928c5062633287a1142d04ae2028b348203161c30740e19646317c0708b2c81f328540d68a8481bb368c2f5872d08a225d205aca191402246c4f64093a3f21d9c90540778fa21ae2037c7930f1a0c2c3bf918c80d310c42a9809300d201bc21885370aa601dc1b780f92a7202d415e847501ba2f5c5f68c0d1776114c21383fd24b103764d6857701ba2ebc61781f10fa2313a06ec3fd055a04aa05ac36f0862175c5288a891462109c22983fd057a11d492c40698862154c0348093841e0af2034c5532a7201dc218853706de03e40c4834b00de18540b48401020215a49c485cf12ba1d1423a80b501ba227c346875908ae585c0498c0b00d22ebc5d9842724b101a60348eed0a661aec2c094d881bb10c4b8c859917a2164a05ac40102d21734a9c81cb016a0f2c9fc8baf01ba037c3f281a90a3e147466f41898bae06bc14b84550d2904062008169037205e49f18c1b20b622340d784270f8217cc5d9406f886214dc2a9807706de03e4a9c844902022c7457b8ae10dde258c2298aed12662b844fd8aab0fa22c2403781ee820301dc1b785532a721124218853701f20ffc080820f2712188c0dc8179097a026c1b4827c820301dc1b785532a7211241ff8371086214dc07c861506960d6415e8475020215a42e7895d0e8a062444f868d0eb2585c6058257032e0f740ed42ad884e115492c41db8b9e1b94a00953b2e9203fc56d94531fd61604122957083130d64562884306cd04061ff81b902f212f40b7869d20c103e6a9c846f0aaa117419980f916da2eac080820f2712188c0dc8179013605fe0b685328203114c59981d103125d9207cd53908ba03e410793890c4606e40bc8c7f02fd03e6199846f0f36163a03bc4310aa654e423f820f00ee040418d861502d2076c5eb8bed181a289c377835f084e38b4821920f21ee45e4b9992e30dee1a4415f80f9064d076e0b4843108fe083c4d68479086a4dec3fe87ff26964eec9d182ad0aee0d040ed8696855b4eec9a581690bae2a240edc4270efa10640ed82ad017a5d7a18dc10100ee10c42a9847f041e54e429b8b1d122e2aac57b891513f6109c570866d01ba1bbc1a68fe30dca1f44a00920f055a57e4a3787811a521bdc34882a9063519b6570835f13f504062a99539086211fc1078479086a01dc29b829702020d64200879b17de2f6421389e4820310c423c8435016a072ca9c879b15f2) (ReplayFast.packedGroup 6 0x7a400d8949003a007c00680d7041205d44978005045600341188015041a0824478890702d21f444d9809500d60e04746839f1d21006e14b801d04ca006c3cd89c2803707a4002822b046223f400e829700360ab4b70818b125e07a43988741137620f42de87d113650ab600e892f003e00340ba890719b2500c4dd42978f46099206bd389000a08ac00f800d046205f406b916284cb0074132401b803a006c132c9c900f224ea00dc00f086a00743258647003e003400d863904ca26742278c65131d099603c843d125508b60378dfa83d3007415240d78c9618e49778746803b035c00e805300be01cc002801f003608b44d3826508fa0a5c4ca845f1406075c0f44297803a017c0398005134e0994117822b04620e145209503110a1e241f78507121a2444458866684cb003c002805f00e6192c323822f003e003400d8639046211c46328995070a4d6c4c040d7803a014c02f80730456007c00d823100b6035c4c68927016206b44a181d70ad207a4238899908aa0d3a0f4c22f0456006c17c8dd304ca0f8206bc01d00a6017c039822f045608c406b847d03d20e1452095030f12141c4868667116259020f4c43500a6107402f8073045e08ac00d892b016206b44a2818b18fa07a417c81651309035e06b87a1135d035e02f807308e208bc00f800d003608c400a838526b6035c227840281af11c4029822b04620d3a00ec05f00e608bc115800d003608c414b801d084a00fca9c964122c60afc10b847501ad007614b822b0462007423a88fd057e017c039803f055a0af4a8742ad845e08ac11882ad1f1d0afe325863925de4e243a342ad845e08ac15642bd803a11d4118837507410ab61cb839f222e0b447a7401d80be01cc117822b192200740e4892a852f017c03982972a7a08bc4d786470c821bdc4b782ad0dde4752156c9af0c8e08b432086f712de1bbc93e833523350a5e02f8073045e08ac1188425052e3e3c01f801d80be003400d801c852f0a5c02f8073084a08ac207927e852f017c0398425045e08ac11891b52a7e446206bc0d7192109f631885e884b7003c117838a84af53cc11e804312110926116821b04b1081e00a807d040e06f211dc08b2e5e086e108805f06ea290c04582070302029413086311cfd082e171911e840f003c008854883df0d5c157941d108a24f48d38ec919aa46aa0c0c2a92d960a82092c00f0f26275c2ec974e803b5e0406b400f8302003c32286490c9a007431f8637118e1f9c0f785510dca035c313813f024a121a0f7c181090a1224bbb41e1a34a45f419b8fe4833b1414310410183c201e40ce40d38e8a437c24b867880430404069802106fe017c08080d306f60082080c0210eb218f40c9825513aa0f9408084751e0a4f1a080c63d03261d6412a83e502023c14a018d5283d7109c68c410183261d6412a83e513aa18f4782887108cd034e3ac863d032617540698255179e21f2069c193004217542b484370eb218f434180d30202017ca9c821100b6528c9e3812d02722f3c37d933b03d6309c6ce41eb910e325c6bc4101885655bc6a940d38042040406941d983b2440419f8fd083b30d1419c8fd28203014c2388100838f032c0ec40d38856034a010c0210eb2064c2ea8569038e4cec12a868b0d0637f40f5877503dd07c66128079167107be0028c5683d700143a08c56838f00843ac819307ce18f41f28f05278e11cca0180d3800a354a010c7590c7a18ec06981930baa15a401081c703d60f940f78a3b0b6e385c2568a930c8218fc2ea856919220b7c28388b10b0a1e0c0b88c0e83df363c03941eb8eb24cec12a8be91b1e221a010c7590c7a064c2ea85690dca00849db87911e0a17dc99d83e480431b94ac186e50c760084a0c41e1967e107c59e419d884e30f2010c5690baa064c3ac85b7095a4cec51d87410dca017c320863f0d062754154808b03c200840ce8c5512ae01e402f8467288202c4aaa4021819a5d2428180210b0906762b485d503261d642db868f147606720f0c5d5032615a499d875907ca1b9431e863b261e0c720cec19d243648843819222833b067438a8709244d0676240921c832f1c3c38d929c81a7064c069405b8c36017c039819d032e014c4b3838712ea06b402d81e0821307bc17c405b80a61754a51805b278e05c40c980d300be071c0f58789263a1604084872f000207a41f890ef081e434a084c1090a2107ae2ea94a300b608b49e381710326034c4589395090a008c0f581ef08e20a4c58b41ef8ec60c0c4b941eb8a0e135452a41e180be071c0298073019211c40da8789060622c4283897283b707241c341d183a20b941718f4283a33cc41749098835f08d4b7d419d80be01cc30d8197083a014c0d7819d2db206b40dc8179094a05b462090132b72211478e82e7200106d602f8471065e07a20d7c05f035e52240cb878929de06e40d694f3047622dcb17941d115a01cc029841d0c36067425284fd02da11c46229003058e40120d7c6d7032e014c20e861b033a5b640d681b902f212940b693b9035306d4804419d8c360e1c23180b10c1205a406e88c903d5065e30d803f00be01cc30d86c52db206b421281898f422e220bfc2c51e4215cc7b7412b85ba0b448188573234d046e8579003034a3a7a080c193278e17540b88c1f1635034e2ea80d281ff))))) (q (q (q (ReplayFast.packedGroup 6 0x4b600792c681c3003c9a740dd801e10b2011c00f0c9d00760078022802b00741ba821108fe0374a9c801d01160dd4521805f030200540d08073020a0bc407085d50bbe06e46c8812d00b609541ec82b7025e5b2c73f8d83026a58bc639831c826b017c0398d3503de339a097c2ab256e594c4f1412d803a0dd411d40e1803a084404583752e5e57b410d40dd803a022c1ba8a4300be060410880e1287e17844b389b913ce222a00ec015042254e400e80dd186e259c62b40dd802a54e400e8c2d168a0054a9c805f00e631640ab8c42803b00740d680dc803b54e400a801d1566003c2b48c570e82134c75b956b06824f7c3b887e92939037600a9539082501960ec911106563f6200ac05f00e608d4007805f00e6005406e82110bc2307c0de942704c609640e2818d287e04d40328e2b025e2764953800d115a2c7c7c7812d072e0b4488b412f8392071c020812f05d2454488782731d71072617281c91dde099c76341c984fe09a48c841c7801e07240ea827322a20da416981c7222d0756007910f05d20b4c09681c7220107260078eb905d20b4c0968ead038f08bcafb413596862142097c12d05ca3a0413f8f9e825b39dc7a382731e9d03862cd85a903890376032953900be076a05dc671025d02360078b1e810b02148b682cb23c5021617282d3223d005600a813900ca084402f8073010a12ac0e84085801e037400a8c8704c6023405d86b9028e18a403280850272017c039948712ba00342168235004200fc0e48253013a453a06ec015190e0844032813900be01cc05c80e08177003c00a8065011a02140a380bb13ae178409c80dd0c5e190439b948712be17e42fa81ed2779037600a8065028e084423d812d0272505c2f087770b6a037430081fb08d103763b8808d0bc21ddca4984150a1502ee02f8d7d028e04e476d4065801e084400a800d057a019409c8147011a021409680bb01ba0064468824881bb003c00681c7277902ee007818d09d9019603282bd00be084400a8263180611c40028073037a081c0ea85af031a063c0c880bb0f16037424c92fa8177003c00685ff0c063614a2981350092008c36880ba83ab017c108801508e2098c60182bd00ca081c0de943f277e07142ce85d506c60754982945283ab001402f807303aa1e2c98e838705ae0f8c0d685ee86c7098c032801504224efc35c805f08e2300c0de943f002605741f1852c84933614289948f0f15081e00781bd287e00341318b4f29e2081c5ba818d07c64efc12c8ab480cb0af42f0800d002a098c10883630f0a019431d84eb028243ec287930318010506007813901a22b7a081c51102821422032c00f002a00341b187410e7e08442f08c1f12ce092402f8073046a11c4508826318064d3ca1493a11a66194cabf83711daa0dcc0de81c51b2206340818b1f05ae4bec03283ed17a2076465b437382722c821b8d745082a4dfa1b1c00f0bc21e2c3b887730f024c0c9d0866929b50af6007800d0f121b7437084c5002a0c0c02f8073046a11c41088263180600146d18363078e308c15e80dd055e446a1b1c01508e200141c3805f00e608d4108826318060d8c0d685ef0b42184c8a54363801e0054238878900be08441318c03001a00149db843f263603741a7425fa8a657ba129c42f04c62d0434f8b96802b084423f82630422017c03980050b1226e41298789002a259c86186b9113a0f6496a83531b450056108826300be1624129878906c61e1c0398235125a0c0c3708207002a18f412f889d0d6a178429384c6802b003c006805f00e600541c78b1f25ea056c486436384c616bc1a08dfd277e1ae2129c26300be162412980b90da235fc1e8425380be01cc1318589032a0ffc11a80050422094c4b3805b1b46436469a4253801e098c02f85891afe0844103800d00e6094c58f818d277e15bc5a780d1046a09241b1889d226a1ae4ba287010bc24df421d8ed5226e056c97340e780be039c039436f80be22621b4c2e505d23d3a0d4c1a906d20ec43154369a1c20ef4846433b86d223ac19d4369a00e40241cc9000835306a480b436786ce2cfc1f68b7286cf0fe41f58b3a869b5ae4b788a74864f0c9c6f78e57074e390a193c3271b5a381a193c399076639320f4c5e303d20d6200ac977002a035c1da83b3254e0d34193901a86b738d4a048dbc83d30ed41d481e886b31d5c4cf434da54e0e5481a903d00160ecca44901886974d0c9fe81788683167447f432f865e47241cc91be865f0ecc1d391b2864f0b1c78f4321a2460b8c7bb41d183a2183218ec73311950c6e1d490e080370c6c461801b0ae6243a18dc2c905aa25e2187c05f10890c2e185830f07361104818430f8dd23d9a185c83705920b541cd8f7a84ef12dc13b42f985da0bcc1cd82e685bf0b7c17c9233075249ca17cc2df076a0e6c92b42f3a3e63e5c16391bc85cf20dc81d42dfa10241541ce9062859f291c8f982d91f2d0b3614a87ce857f406481382d51e3d0af600294ff00b61682156c2ad074a0ec4ab682cf23650ab628c82cf206a0e64819429798ae0e1c575846284cb017cadc420d8ee2275ca648b3683d354948f5418b855e368a07ac005083a50544b183d5109a2aec414870f046a0bca06bca331481007e002878c803747847b7401587d24d7489c400d803a0a5c07a801d052e) (ReplayFast.packedGroup 6 0xcc6002831318950cbe1978d470a8a29d2197c54d0a8229c2192c07906d90c76186825900010c4e3d58312862f0ed4620431380f200141be417182e20072184cdf71bf2589c88443079d861442181d0971e2e041c7c243019a3201e45c24205840a503a07fc0ff2d422e4217ec65b0db50bde83f871b20910bd625682e883d701e405881eb007d0bce31d84eb02690ba60f68d88848f091c98d42e78ad21d042e98eb706824f7c269843b038d0b0616094c481db0b0407642a385820a8a12bc2c10bcd021e160825680e7021c039421b843601ca02fc05f00e5023e160808e85bf0b0461441278582049a169c2c11cfd0af6160945e84270b0410942bb8582224215cc2c107890ade1608f08855f5a1c0394297a6ee01ca132c2c115b1097e160951484b30b04adc41b1858206c212ac2c12ba5094e160975884930b0445b423f85821b4211bc2c1046d08f61608c6e84732d2c039422985825222106c2c12c5d080e16088ac83ff0b04ad641fb8582542a0fcc2c11b4d076616094a483930b04a7941b5858231ca0d9c2c1286502e616080b8835f0b043d841ad8582218a0ccc31700e5065611c807283170b04781417f860e01ca0b1c31300e5057e17e807282a30c2403940d581aa01ca095c2f500e5040e17b807281ff0b0421040cd819a01ca026c2c1009903d6160837681e70b0415b40f185820aea067c0cf00e50346b5580728193001409240aba88200143a0965b2ad502760cd965e811b09240394069800a19bc3a295d880cb3e1c16891aa8037004402f8ea0803324a400c9207158e0b1c81b857323990066095817f12f1004600c805300be01cc0328011002a11f408481b52b7203443c3878909fe374c0d48ef10ec10046029801900ca004400d406580be01cca7995312b764c2200dc05300be01cc23e8109036a2b640af95b90f0e1e2427f801b1ba606a476c952280330044029800508e203c400c806500b61cb41a74065803203c4055806508e20044029805f00e600141a7896b011a027411a908b211a0f241ce909b0e8206b40348b70813b014c23880f1003230841a7408d869e017c0398c21046a422c798908d07920ffc5f1809c803303c402980190e52023498d81a8811b006439486430c7a03c4055806508e20044029805f00e6001402d80f301921ed415c808d06025e5c69a8ba718122a146ba80c303f103ce00c872901e211c402980f2803303c4032805300be01cc77f8f05003206a43c482b7245d03c6032805f009a08f4b4a82028157019402f80ab101653cc12f40ab80be0054032847100a602ac076808d01e203ce0d4931b02f245e40ae94e50b462c6a078c05f00e603b4002822905aa05e415e8045031503b645686d10f1502ae02f801500ca014c03980050f12023405c82b70a2243ec00490f7291e500c14b408d80be48da032c4710022014c02f8073000a56e404680650f125c6402d872d06d50196032808d02ba017ca98805303510236032856f00be0b4cadc80152a6211c40298073000a02340bc8159008a02ac16a80cb831616c2055c179001a1e242bf85810e7a1d1408185f509d6008c99d83df12fd023602f953100a60cea032c05f05a6032c0689531001a014c0e4833b00a60b4c065800d01a2072400a805f2a6201cc0028eff071a4c2c31e877f0f16083414b401b8f0e1e242838ed1121a4e44a7840178f0a1812008c0530036017c006801108e2005c055953103b1005e06880ec8023017c00d805304ca54c405e800d00e6001429d8011002e0194a5b838d011a02ac07886d70f125d1c28381b9035e0034002805f01ea01ca078c1b32a0617141d280fe80cb0f3c00d805f2a62014c132853b00e6004400b8619000a01942b781d315b2005407880f3071e5c643bf92f50f1503ce002816302f2011496a878908c6315c1fe819481e3017c1ab807280cb017ca98800d00e60e3404680ab1b3e0d4c1aa8254802f0034029805f00e6001c009846d03320e3400a80ed01e245e41e781fb121a367c2fe86030f1203cc15686fb00c90046132805f2a62003403982591b023884b79801108da054400b850514710766129833a81eb315c20981d9016230dc62c80f51885006e029805f003611c40ff801b00a611c41298203047e1e2415782d5865e4454892839d222d0abe00d805308e2094c02f8073040608fc1148005057a0abc1698015095e368a169c05f06f50af63c4800d000a16c436e86e103da0d2a11fc01b00a611c4129805f00e6080c9174229921a1e24a8482d7055a0e6c15f420380a6017c03980051016260c18794f3047e5a14601858b0ee2178c16f81b905aa267c0b7816d129e2a6200dc05f00e60af440594f3009a08f4b4282292b76162c31a800b03723bfc00d820305e60b9c4e783a9058e230a15ec053057a017c039830306490af6029836e84ab28bc0588a0081ff096461080b501fe02c43098cc081572b64020945f294a05d40558caa80070acc0014253a96e308c1c6400f801e1aba124c00f0d1908ee00785ec8437003cba440f3801e03ca108c00f0661081e0078d2881ef003c07b41ef801e2a320f6c00f2741076e007937283b3003c50841d5801e110a0e4c00f097d071e007949c81df003c07741c5801e155a0c0c00f2e9d055e007943c826b003ca3340ed801e03b2097c00f1919)) (q (ReplayFast.packedGroup 6 0x14761805f02c6136487d850f09a23bfc0be92df04420472014c0290bf620fa014cec3004b08ac2b4856f0b4a166c0ff855d0ab600a401a8043127e0adc01282490cd6138404190ad012200740bd80ad1b7602040dc8221048502066e382c906b500d6014822b0bf215b42d2859b0a2208a40e4803d09c21b7409740298bf20aa4115856f0b52086c01480811de24b7a014c15f1b76066402f81ff0ab6157425885690ade0884b3e80351bbe376c6d98d7b0cb600a4246886711760bf201ac2211bb608ac2b4856f007a025c0bb8ddd1b66195401a848d10be1f2c14b82cb03320c7c0a8856b1bbe36ec6e889d31b410b2e2fc82a989b2144214bc5f9048608a428841ff8bf216942cd85090a16137c26e81ff0331090e121893f052d090e1c882a904864ccc6dd424384863762154c2a9052f0c7c0008dde84c309841688296858f0bcc88d82e3059507a60f485e306b20bb416391f707364812176c1e905da3e8a179c4db05a20b2a176c1e9133e0e6c7cc42a79ee23ecc7b18ac11f250a2e1458faf1f72102c15342cb89b63db41658f5285cb2eac0588d7481db1e2407642c5858a2d7216ecf770e0e3dca00cc31900be53bc0258047003206e2162c32105a20b2c7ae42a99bbe37241728dd884c309847cd402d896e123c0168f38854f2f4463696a715f1091e05c8247060d090e1658dc88417211c10582d104850a5e88b8f6905c64702145d26105a23e8213ad1e725260b2c8b842739f824a4c171917084af18542b4825684cf3c4478782cb1e29090e1658f58812700141214085810a3812032c09304ce0b7416880650ece4682049c09312fa0b1c20691d084cf099c7be82c51ed1099e1338767058a3e1a133c7671ee509867b482cb1e9d095e05c823f265a03ca105c20b1ee503c636480f0848f0bfc0d84243847e1e3a043c087063108f631982f280db152c036423984ea3202037c41d00dd034e37080d28463095c17d4225801a2c52078c0f100bd079611887290045025e14e809683c314f424e41d5825a1e3a085c7d128dd02ce6a08079172d026600288b511fa05e40ae94e88067026401980b302163a120dac19513bd02661818098816702cc84b8032835f1e240ea8ec3056e06d40d782f9017214420eac1e10dae075415b81b50cea06bc18541e18dae08f405c8cf68167425c05941d58f1208f400480f3056e0bb20e6ca750162282a093c3750021048e09183b30732393a091ce09073a37b204ace59074e37c202ec365096204140d084e90aa2049c02e82a70129017602c805c81ef0a2c3eb92a110f2234a03ec1cb00f21074a5887fd26964eec9b4941500fa0594002805f1a2e0c04a0195c680fb001420e805f0ace0c02028c01700a20794039971900be0d2a028c05f0e7e1d040399719002e1cc4028817f2d02205c1218225000e3834230930100fa47bc8fd839b208901f607b807d06ce3ba4137918a80fb001403e816f0246182c2dd828f06020c44644934712a5048e03c841d2a820734466407d80f200143f68d1707da0e148c1826f1dbd014600b80732e3201f402840f7869e0cc403c8c4880fb017c002821f0bc213640a481430cbe1184980807d24d21c64932407d800a01f41cc918504ce313203ec3091d6a09cc626405180be001410f810500e65c642f081a1002e136432f8461260201f40db80f706ce01e40288309225a3fa489f405189b20e648c28ee323de492c136805081ef452c9348ee92e1a462c028c0511c3101f686689cc80e7005c39c874101ee017c002821f282e064c3aa85e100fa01cc0e1407d8326017c03e8e1308ce0f9a07bd4170eaa2abc039cf05106a384c091401780e6078407b8017282e417c853974081ef0c4c02f81a303c201cc26c874102f240443899012802f078403984d900be005c0bf867501ee1c5c382800d0e8216fc0ea957e81ef28fc3a08313151e404438f9004802f01cc00b874101ed005e039833b03c20034002805f0bc201fc1308239069a42542b182470c2e13a4778821b02b6005a130cbc7012206343bc9556848f01cc19d8005082a0a5a0f0c0730d4e1ac40f0922504c2091c1aa42618d62078421180050d4e4894039830d09b2098407b833b0b025ad2130c1e1052a1dac02f8729071e119cb0b41e180e6136402f8261048e4c740f04247848e1db49be93530d490986039805f04c20aa40de947f194e0d4a154c07304c21ac420a83572ad60aa21abc26106ab1dac039805f2d660d2a154c195194e05f40ac92be84c31ac41308179082a55aa130c05f00e613640f0d40306262a3c809871b200904766eb8dd5073636ca07bc179067501ce02f8005043e08742f0807310fa064c3aa82472cdd03be223930b023901ce02f8005043e108c10e80730116178426c800d0e821e1439f846126021b6422c80f7014a09841aa835705f60aa43b586b101de4b8c30284ef09e6111c00e40ef8d7a017c002821f0846041410e826309b2003430086d50df616fc4a3818d01de1364002805f0f4a078438d835d23b620c47fc43579cca1c6c71843559cce1c6c719409d8c320272085c111021639ea181c10f0605026678b811901310d4e002821f06750d36002831306990d3e1898b3e86974c04232834e868300141888301068201e458083d51aa90d06002837d17210cbe1a6854f065d) (q (ReplayFast.packedGroup 6 0x1874245854d0a82151c0b48d4b0946350a046c5710396079c0368079004206840b5821d011a02cc20e8e3d026e2f340bc83ef07fa0ecc21a8c4d20021dc414884172dc6319a059c06d00f200fc3c984d90852148407f408d83ce068410e818502d6182c0e580790e6232bc2419445110622340b4806725421fe49e8937b2eea036405e814d0a724e7cb26406d8166008403c80bf2ade05a4036816f00f2354403c862517e617640468d1700f2240ca9d8d44811b01e43128bf303965d94664406d80f202fcab781690c4a008497085390166176406d806d17e63544a9d8d4501be1bb4a278881100a059c2a1406d8b7a182c006800500da1fcc9b380c10af101b6305862500f201b44a98be680db16f4305800d0bb200140e581dd03be02f406180c90e621ce439f8579011a222497b806d08b20402036c06d09160582064c00d0191036e01085d901664b843e880bf0c4a01e4ab781690a72350c69e825d0c1654ec69d80db0fde254c68940c18e62049205fc021030601e40b480b3026205e43e885d901822bfc69e953b017d03062ec800500f203046a1953b1a76344c376842720e9030600685d9000a01e42de80c1160a54ec57e86ed15e2109c4b1954120de2b9c3988755003e081c3b740c18bb254ec970853900d6066c2de800500f213643c987312a82345403c80c08337030c1b28522830730640104161907e1364a29413180f2068a090c2c50e0e082a059c0ab004101767858aa08043008402e81a7056a01e46ab8d53016602f4090801b018613643e88be103060ca46a44121816602f40108d53056a01e40908d490ab218842cf94410c4e15840028c1717c20abc9c992eb03f2207c09883c305850486010805d034e0ad403c8d530ac2060c2e58d570c22127c5df977f0b9e2fdc4278185039615940b08731195e220c950888f0f2a1322059c02100ba069c6a982b500f2355c059884f288204842af81688243354c15a802100f2355c02e81a70166213ca2081210aa23522090c05d056a354c0108079065a069a059c1210fa202ca090c16b0c1605843988caf1112223497b87dd0f821fe40cd801b0a9601ac64f81210e3e16520cdc0792efe2fdc0e581dc82c3182c03c80050f26136468d842909f22fdcbbf828902d1017615a80791aa6176c0108d572ade006c3128bf70fa254ec0c18d490dda037cbc38881100a49ac68d40218f361d746a987a900421a6c3e88d4280431e6c3d48b9500ba1d746a98005139213643e88d1d0f26060c0e7819b017a0d0c53c819f1a960584582862517f231a468180210cf635420cfc7d110b61544a20949082c31ea43cd841102c221b20cdc75d0f52354c3e881830b92001402e84d90f3620fc5f094531b0a352c24585390abe127c25d886d0f361ea453c816190f2058202ec75d1aa61ea43cd8b9500ba05a4ab7855f2efe2c14a208bf91836354202ec79b0f522e543ae8d530fa2060c2e480c306ca152c02e8b050bb61894a9d8bf91a96067cb2a405d8a960d94061805d00d604846028d4a83330b1c26d419780563174abe4069845608bc4d8402180d22574010817b825a03743c7417784c230d20b4c01b14f1058e002801b150d04be00d8a7900f2285a07cc71301f104769468765250903e63838274815b08b4b23409b92021c7c0cb40978d9e1b0c4d84091803627f200ec0590039006e00d867f0106006c3d180ab13ee282c04887310fa229bc2de954114c1024600d87a3012227d45058083015627dc7a08a57212609e2048c01b0f46020c47880ab13ee176400285c10122282c13c83d52a82295c39887550336007c3c9876f0ebe003a048c1a10106006c4ac408380361e8c3cd8a768037020c00d87a10f36025c47389e9142a284c2ec9755235a00143e889ff141e2764506818501ba024422c8a00812f006c04180970c2a026c4fb93892882173c107850109ee16149c890f70f065ccca2d409b8f36020c04d89fb02d2017c2178097000a15c40bc80ad144e083c313855114fa1bb483a40ad8c161e6c04d808313f60d242eb409b812e1f44baa80ab235a27dc2b2808300be184404d89f314c62884532842f0b82072c0c28cd9093e06ac9b4409b8136182c02f816f12a61fbc42484fb13dd026e02f842909f224dc2598200812f00343cd87a10106017c4fc8a85048210bc02982e7012e29a452c89f709f2289200dc05f015a006c30d803f04821094504401b815a1e4c006808300be03e4509878f14121e04212846f0e7e17640f781ed0eee194c22c868b0136006c7158a0081f3020c3cd811d13f603e452e83d514d504760568793001a017c39f8241023a176422c81d4823b006c041804502f227dc056805f048210bc0b7975520b6408411a839913da28b41b08a1881f302b4755808300be22f43cd89fb14a21e3c2eb877b147a289c1079356815b020c02f800500a61e844fc8a1314d2025c3be8a4f147a289452c88bc812f27e450984cb14d102461fe81e08107020c04895e111790246041953901f21e7404189f714262a1402f93e31106212453484fb149d020e02f85e10f42020ca9c88f50482014c008896708b229a4293894114b6113c4b184c70e1e1c0406e8bc881071e84a9c8a128103085c01f404b851a0dfa01ac149176100a6761817e804b009402585690bf215b42b785a90052) (ReplayFast.packedGroup 6 0x1edc00f877f0f063bfc00c924308ea0a341ef803300fa030c07583a301c500ce02f80b500d6109403d401f8092017c028804d0492001476187b70dba1f440c5803d0012001c0dc8215041e5e0400f8731011216e430f85d90a161d1ca168c7f09d218f407d86f5006611d414684a700ca020c06180b516ce0184780408385ba0a9c386828a80cb5e042eb954108dd00cebc0805f000a019401980831511022600f804900be01440268249000a3b0c3db86dd0316002c004820f001a185431084f7010a0324aa4408588b20382028c21500a2026203bc00503a9014610a81790092001402887470e5202b2028c21502f2012400285d9235a01dc02886a70df602b4024805f001a1ca40f280dd0f0213ac04986d480a3014402f97812ab101de006877713b21d4c0bd405180be001403b805104060c62028c0770fa2014402f8005033a14142ec8c7f060901de00280e680a300143c9821502f2012402f800500a2141418c801f0572458a028c7d1042a5e0402f800525c2014418c82c305be01dc359868b0541014602f933312be06c2024c00501761b8400289610c66017c042863100920142042c6310109014602882150131014631880510cf202142818626810b017c0028089156d0146339805101090226002824f00be4ce4383871304e5021600287b680a318cc318805f009300140cf86f5058203e404240179aba2e4200ac0150022011a00ac5e1002e00547a093fd0ee24f7c3a881c3053a0e3c4864015808e005c00a84771e0e1c5a00ac01500be005c2f081af0f121e1402980bd26fa06f4af8808d0b5e02240578f0c802f012400b80050ee24f7c14f92bf08ee015a024c0170bc21d043c487850166030400b87410bc21e140598789008a003407084eb0a2210540248a832e36576a023c00500ad005e022800d002e169c2d6808b014a1dac3a080e10556011c02840a5802e1d44022800d0149022e00b8751008a0034044808b014b1dc435681c6811716b42d3800d0e820384028c17d02b608f200bca830bc21dcc20a8045001a55ac07087890f0a005ca788ef1008207140ad8051257e014c045813f28b9022eacb823c80a3022c0db93cb09d6270428440178bc21dcc3c48a83082a001400b808b2d69005e54185e10ee61054ab58789000a005c029839100a20814b5a4017906a1784a13940f002e06bc05240bf8b5a169c00681ed025a4d1203fc0bf0baa01fa000c1af01be08c400080d91795037e06f80ef202e0e6c86a40ef873a0ed480340eb82de213a06fd0c90636402206dcb7511624aa206cc31721fd01ae0358528819f01ac0c48b8480d7017cbc08a0906ca155497787d1235a083c10a8b7f17022c9c54a818500d603da064c5692d5d0306300815b219d02fe0b98170817b07040c980ea811b02346cf407d80fa267a04ac123012a3912059cd91001a0c3415e813d028102760bc81a8812f033c0da408f990a1a1404b86f4811b0234b0989bd148e0b841cd952a811b0b6416d8f9f07320b3a03ec07d1f320e6c7d1407d876a0ea47c64057965e015c3d0800f1729015e5c8800f80da023c26c800e808b178422c400f80da01e403e8021013a1d046a68731001e2c04657888d0ff2182c9e78d18801f01f40368079004202743a08d4d02de1cfc6aa8611008a0a3c30c82a50bc2063c0469417023e003c0b4878f1a32073c3be805719961bbc1af80bd0166074c0fa8a4c817b505c2f086530d4e1a2c18a81868167178439f9417001e1d543a080e10166061cb6980bd25c61b342b78dbd0ef253c428840bd8eaa178471d832f243e18142db90db0a4a03ba059ced9263a0e4c2db81c30b560bda02bc41d0c16159430c8bb713d6015c9b4408d80da01f403c8d55062201e468c808d12c50276036808f004201f40368079017a34fc2ee80b3054a3554022828f160e02fc2fd83410eaa02743b786ab025902f6059841d00da01e403e8d550c2201141478021017a13645838d190ef6073c05f8b010682068c66584530dde2cdc2e98d4d02f221ac43787e511b21e642cb8c9f039a0abc6a386fb15860bdc2118c4c817f2c1c3bf85ff00f2346426c82a50bc23d040c78311071e258c1c2870f0e0e1c0492891f3001e0c3433492f0817b01b4047408d8dde332a03ec04500f202c419e404580f2008404680450c122b943d085d30e8255aca0189c902ca01f458285c7017e18742a380bc817f228c9a58567083a19bc0c0407d804202340228ae50f4201e403e80bdadb6350a03ec04500f201b40468ae5004210acb7185c30a8e02f2022c08d00da01e40108d551a9a01f46a386ed008a10ac18889631a31011603c806d011a3534022802080fb00840368079011a3534ab5940300921d042e98569054a185c03e80bf09d2538c46e8159047a04d425482e8817f55ac3a1866f0eaa0d0203ec06d00f202346a6802108560c443a08d550166023c03e40bda7e61e92046c079017a1cc404685bb0f42550468e408d80da008405e808d03ce01e46aa8b01017e34040478073801a1784a0b873f0326003c039883e817f0e240b787310c16072c3f788830afa122c9fa80bf0482058205fc41d017d02f6036808d00f20084059841d017a35545808f41062202fe0e59378817b05bc20e808d0c1601e401085670b761e843f9934b160a4d9c45185e12816)))) (q (q (ReplayFast.packedGroup 6 0xbc013928d0026457c01e8ff5009e04140a49289003e01440fd824e805f0004013928d0026457c008828300c5009e000801322be00bc77d802700a709fc92f40278002009c008803d00a2004c0178efb0cd24a143288fad22be00c47fa805b096a55ccb89402f804e19a41b98010804f00040088063000200f47fa8e611cbe004416691990026457c0288fad0142041413480272526019c02d40278002004c0288d37049d004e0008e5f1cc2004c335851b005e4662009c001004e014c1158011251a01840179199051a5654009821080c3000401e8ff5002a3bec03080511f5a19dc94284b72e261f14430979e804f000494980151df601447d6803d1fea04140139199005e0d1433b866b250a09dc94640278002009c02ece8b2519014e000822b04fa00bc8cc869100a500be0088065000200bc02e406780aa0d14762402f800200440338027005e051c4c59648805f00040088067051a009c94680511f5a00bc030803d1fea02840828efb006602040a483d7251212e4b8987c50f9a031a033c0010022016c00091990022019c032c42300c9019e0009199002a3bec008803d00a214e40a680811fea04141eb829b251a0fcc19b834523a607ec94940158002005400840658002002c0308011007a3fd41eb81f1025638da030c00100220184031c0151df501860008061251a009c6729198804f19ac115802680c30004203405b8b664a22028c001130e0046000920d0022335a013c68b00b50046000806900224664348802700a219ac02dc00100a701dc01f40518002009c0089199241a00f4946803311aa016c0a789092856156401f40278002356c4d84011800243a400080110d0a00f47fa920d065601540828051027e3eb448480a10d9e009c3e187d301d2145437c40278002014c0088051027e27843358fad028a3bec013920d04de00f47fa8055020a01c492f81a500bb0b4c83640538002014409f8fad028a3bec013920d04de00f47fa80a113c200441958055020a014c03a807109620684747809724be069483683fb06da20bc3d7815302e9014e3e287c70f9a20cc19280c480a300040294011800243a4000928d00223bec906814500a10046000920d007a3fd470d881b0faa1f1c138832b00aa041403390e900b63eb40a780a1197603940d081e70abe004202dc001027e01463909288807b000401e800100a2014e697920c80a30004524403d826643a201ac28524bd00ce00090e88053100492f4015828643a2008c0010a1a002e0008007007d0026000803e800b1e4c000c00500ae0054008803500be06bc000893f041a08a4004800b007a07a4178878700a63b640d6845f00b6075c9e595c5057611140b14001802a004402f81af1d86014c3c5878128a61964124809b0c621bd476a82510001005600a8477002205fc1a88233006a001420e81270052032c45e85b11b460e1c06182eb104e4a8442494a109f617ac1e982e4805300440bf8015024e094c0148a73000a1dc4a3282b70f125ad200ac011072205fa008c033002200d41c8805311b60e4402981a900ba010400a87870a0e036c63b815b00a1005600880350f1600544f1405d80220e44029810880a3004401a878b01ae025419392f4802b1dfc7824011872211dc02e800d000a049c0088061002a0b9c028817900c65c649858c8300160994a4796b480c7017401a9613055a0c7415f82d707365422030c035000a16c45dc8da280bb0d4401a8005083a1b5c1c881270f1201441c385b1019622f406181cf05aa0bbc1c18827105621243fb85e50835014623b800d002a0b9c04e401d807202a400e404d827203d2024c7270e8d00d60028035008f017c02b403581da00d405c81fb046e0e440238d3101e6096411f80b708ee52a42878ed11596012409384f4809318ec3198493099e531c05f8776808f06cc187890d012a02e4079823f09e100d61df83908067017c023401f8056018a00cc0190126080c00cc01925c2001400f850513620adc3c9401fa5c2006400382a28033006400392ef006a4b8200cc00513b200342ec80871212116406e400780324bbca9c801f000e00649c4804902f202645fe806e803f017c003842f00324e24024800d05a6062c02682490012002c01e81b9003e076c199816d02360b4478e400780324e24024978100be0034002803300a20174169818b009a09540038009001606e40ed8d1f01223b7404f96f5182e03f202ec05100324e24024805f000a185403080c9298e1d1c02e86270efe1f4431e855118fe1bd412f812080c3001400c80610c4e1404a9c93890d0d0186002801900be0744028c01900a2017402f80490492006400288fd116a01041dc405d80324e24024800d0e8e18f403b40518a0a189a019c5f1003301740028051042a00642e786210a02161487b803300be084c078831880bb083c10a80190b9e188402885010b0a45e4bc0953b21ee03ec019805f0426001423a81b10df60664162879700ba0d1c133405d8032173c028953b000a00cc02f8213042a1884280858521ee06c437d82c516ce11d40cc879702ee02acbc080c3012210045444051803200cc02f8213000a095c127403380320854bc0805f04ca017200cc0510032007e024805f0492091a00cc04900be0144026818b00160924761821502f206e41079781000a) (q (ReplayFast.packedGroup 6 0x1062af8006807f108c0034011801a0042013c019004d00f600c84d8807712c424d400f89a2003a01cc493001d00de261800e806b133400740238032008a00dc01d04b6006a00cc021003200a2019d2e10051006e0a58445000f001c03c801b142d001e00381688063001c10f402f800e0882016c007043100962b48025103d00ae2ad800e8043001c010400f8056003c03c8b9880571e8c007c007001e2e2a014c00700ad002e0bc8012800f001c005400180021eda013c00102c1008e000883e803f000451b401d8002242200bc0012469002e000800b00bd0046000817a80130024008805700320082008c001000e0024005c03f0482109406740098002004400484d9049e0d0c02f878f0f261e043bf804715421f440cf94910042003c00680011362093c02f837f0df610e45b3815723ba459c94c800b24f9004e00080ac8023000426c805f0f26011c008862508ca01cc010401180021364023824f0f26017c3c7877f0f0217dc2fd834300424bbc2ec873f043200340fb843b0045002e32e88b90da60edc83d907911ae088c74d826b09aa40ba004c00109b2093c004800b0002003410d80d502fa1d0400980d08017000426c8011049e0024005891300be00740588016803b000402f81eb1721002e06a8f0b001605f2009c7810bee05f478585d501a6064417a812c8023000426c824f0012003402f8343002203544d8817502fa0dfc02f8343043e033403f40118002002426c824f01aa05d49e0800100121364127834300be0864a78800b80be089401040098002136412780470012067c3c9400980be011c0ae806d00021bec5b392348007000c008800b025d000e000803f00020024009920d00d2000c9498011003a3bec08681131fea3eb428181292332007c0ec802702be474c191811d0d0a19ac03b40278002004c906801d1df6044c7d68011021a3fd400192930012007c0ec8129233209bc281928522be26c43f88d5f096e4a3200fc001008603540fc89b0803b00242a880010012004c906800325261c7c047928c801300040048013241a4a2408b8fad02223fd408c8efb21d232c46518039002207cc0fe810a8027002c0008013003e3bea009c00100064a4c0098ff5004e3eb400e8011022a4a24874852b10062a0458696c52b0a000493d919923a6264c77f8ac12481007e00080131fea00748cc801f00064a4c019802721d22a0493d80292b0a093a014c00102560a648e9833503e1004e0008033004e3eb400e9199002201540838efb00260a641bf401380023eb4008915f0062007c1bf829f251a497c0098807056608e4a1c824b24f5009e0088bb102a2000435f401f8022098c1bf401d8002000c949801113163bec0058037003a012c00f8ff5020e3eb487480010206474c001929313163bec008804b2da64a341bf8263007e00040019293003e3fd4027915f0cae00440138219034211ac0cb40278002497c3b380032526007c7fa820908d60004027915f11ae204444a880f0f8e201c015865724be0554351906d0c5a089c0a98f0a803f0004348812918f2093a00ec00100064a4c4c58efb2512043c7fa931f1c49000e000802f0006007401b812a803b000400191d3004e0a6477d828d23320ce400e829b1d86047200ec001003a000c0a882b101463eb200ec01d04c6009a00ec001241a098c00e8efb24be0a1c136928d1cd2466200ec001006a4832001c00122be007c00e800304c600a477d8059005a009c4f0402d8002098c09d83bb251900a6000828304f609a40164003800200bc000801f0006093c11b8001003a007c8af8029251a4c7c8cc925f00762054404822322e60ec49428c3120d900ee000925f003e01448af40298dce00ea001c001003a007c8af86e7006e00a4081880723a6000c8cc931f00b900ee0008e8a805b4834946931f23310076000801f005a3bec92f800100b2457c5c183b1001a41b401d815d04b6007412740138002497c8af8223274a4a1494691730762135c009402d8002007c8af802d241a00f4020931f2332497c340804d0cc61984942929517060ec4772906c80a30934406404d800225441e6880c80830004957403d800200b49068037801600ce0088bb0805b0004016401f803e0004017c70f241900b63889288805300041118408803f000400f8ff522be00440148efb007200b408191d32642208c36986c70e1a4a2401791991916580c94684d124be195c9428281006e4a92017c0011cea564a016c0010dce00a477d800b003e0134016829f2c9100b600080291df6007c7fa915f0016140c026928504c60a4c92f91992b2620541d88b8310c241b45ba8571092100a6000801f1fea457c008804f001600cc07a826504c600f40178503251a4a1432b867d096e00b42478867116600a4351402f8002098c14a91992b2620544308503005e4a14836849100820fda01ec0011fea1b9c00892892d5a043c28b8a7100f2283a019c0010206474c053833f2642208c41286d30faa00cc11192850a064a2428b8ca880670004029402f80020ec492f401f80023fd47d689e1003e00bc77d800b0002041c00896d323320d146e7402f8002278400f8011053e002c1bf4027801600441bf401f8dce000402e401589621052009c41520d900460008011004e00cc0a496490002005477d80330022) (ReplayFast.packedGroup 3 0x601e800500120004b258007848a009a000c0090cea0074006804d0086002433a801d005200640ca803b000e007c2638019032a19d401e800d0046004402280010d4e1d4c06681bb013608ec01640438086002400e8675001a01360f1812d004500fe01e8004803b00f40268004800f00f400c8007007e0072026c741004100a60158028809700343c0877f010a1d1a00fc01f0051009601e85f9004a144200fc03d000a185400680210046007c2ec873f1db24c2c0968755220900b601692ef0051011e01492b50052176401040438bb200a2020c041005100c60828030805f0414017402d820a00b2003c343000d))) (q (ReplayFast.packedGroup 2 0xc1d5839f2465001601f873f003e131c3a0800500220114005400580820064000815f004e00640ca800102be009401f8675025600f400480050076500c0104005805600d401c8037001e001400680310c32063c2db932900910036a4c81bf031a006a004c03f0cea160400a80350096008a002c02f008d) (q (ReplayFast.packedGroup 1 0xc0af800680070084004803f003e00f43a084c70e7e00440bc85e1000634cc38080168013007c0094005800a0082001c0030012450c1cb91508013) (ReplayFast.packedGroup 0 0x4200cc00c8001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35478 : (runProg 6 (evenMask 217) (s35478,get4 s35478 0) p35478).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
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
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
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
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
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
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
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
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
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
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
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
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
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
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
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
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6704 := (m.poolC false [54, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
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
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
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
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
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
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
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
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h26 h56 h64 h78 h87 h90 h92 h93 h102 h120 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35478 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3464,(R Z7173 u16 16),(R u1 Z3 1)⟩,⟨Z775,(R Z4752 u78 78),(R Z7648 u92 92),Z775⟩,⟨(R u26 Z1429 26),Z5292,(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u109 Z2326 109),Z6336,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z176,Z3688,Z7288,Z176⟩,⟨Z1004,Z4891,Z7776,Z1004⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5463 u93 93) u127 127),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2588 49),Z6727,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4068 u87 87),Z7398,(R Z351 u87 87)⟩,⟨Z1129,Z5016,Z1129,Z1129⟩,⟨(R u102 Z1981 102),Z5667,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨(R u64 (R u56 Z2842 56) 64),Z6860,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨Z512,(R Z4402 u87 87),Z7507,Z512⟩,⟨(R Z1253 u120 120),(R (R Z5141 u78 78) u93 93),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2201,(R Z5992 u92 92),Z2201,Z2201⟩,⟨(R u126 (R u109 Z3139 109) 126),Z6974,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3519,Z7193,(R u65 Z32 65)⟩,⟨(R Z829 u78 78),(R Z4773 u93 93),Z7678,(R Z829 u78 78)⟩,⟨Z1521,(R Z5328 u87 87),Z1521,Z1521⟩,⟨(R (R Z2482 u110 110) u128 128),Z6440,(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩⟩,⟨⟨(R u1 Z195 1),Z3758,(R (R Z7310 u16 16) u92 92),(R u1 Z195 1)⟩,⟨(R Z1036 u92 92),Z4922,Z7846,(R Z1036 u92 92)⟩,⟨Z1807,(R Z5498 u127 127),Z1807,Z1807⟩,⟨Z2648,(R Z6767 u16 16),Z2648,Z2648⟩⟩,⟨⟨(R Z379 u16 16),(R Z4126 u78 78),Z7419,(R Z379 u16 16)⟩,⟨Z1147,(R Z5058 u78 78),Z1147,Z1147⟩,⟨Z2021,(R Z5720 u93 93),Z2021,Z2021⟩,⟨(R u56 Z2859 56),Z6904,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z565,(R Z4520 u93 93),(R Z7568 u92 92),Z565⟩,⟨(R u26 Z1313 26),(R Z5178 u78 78),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u107 Z2229 107),(R Z6106 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u64 (R u56 Z3272 56) 64),(R Z6998 u92 92),(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3575,(R Z7228 u92 92),(R u65 Z66 65)⟩,⟨Z932,Z4810,Z7701,Z932⟩,⟨Z1578,(R Z5367 u93 93),Z1578,Z1578⟩,⟨(R u113 Z2514 113),Z6488,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z258,Z3843,(R Z7334 u16 16),Z258⟩,⟨Z1095,(R Z4952 u87 87),Z1095,Z1095⟩,⟨Z1863,(R (R Z5537 u87 87) u93 93),Z1863,Z1863⟩,⟨(R u49 Z2694 49),Z6797,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z395,Z4195,Z7438,Z395⟩,⟨Z1165,(R Z5079 u78 78),Z1165,Z1165⟩,⟨(R u56 Z2057 56),Z5758,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u126 Z2984 126),(R Z6927 u16 16),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R Z614 u92 92),Z4572,(R Z7588 u92 92),(R Z614 u92 92)⟩,⟨(R u26 Z1330 26),Z5210,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u43 Z2246 43),(R Z6194 u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3339,Z7031,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3633,(R Z7252 u92 92),(R u65 Z126 65)⟩,⟨(R Z988 u87 87),(R Z4849 u93 93),(R Z7738 u92 92),(R Z988 u87 87)⟩,⟨(R (R Z1619 u87 87) u93 93),(R Z5422 u87 87),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u49 Z2531 49),Z6588,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z310,Z3886,(R (R Z7360 u16 16) u92 92),Z310⟩,⟨Z1111,(R Z4976 u87 87),Z1111,Z1111⟩,⟨Z1887,(R Z5572 u87 87),Z1887,Z1887⟩,⟨(R u126 (R u102 Z2777 102) 126),Z6830,(R u126 (R u102 Z2777 102) 126),(R u126 (R u102 Z2777 102) 126)⟩⟩,⟨⟨(R u65 Z449 65),Z4349,Z7458,(R u65 Z449 65)⟩,⟨Z1213,(R (R (R Z5104 u78 78) u87 87) u93 93),Z1213,Z1213⟩,⟨Z2093,(R Z5810 u127 127),Z2093,Z2093⟩,⟨(R u64 Z3063 64),Z6950,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4692 u127 127),Z7614,(R Z695 u16 16)⟩,⟨(R Z1408 u92 92),Z5253,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2278 107),Z6296,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3403,(R Z7108 u92 92),Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3489,(R (R Z7178 u16 16) u92 92),(R u65 Z20 65)⟩,⟨Z810,(R (R Z4757 u78 78) u93 93),Z7654,Z810⟩,⟨Z1467,Z5304,Z1467,Z1467⟩,⟨(R u45 Z2333 45),Z6344,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z181,Z3712,(R Z7295 u16 16),Z181⟩,⟨Z1008,(R Z4902 u127 127),Z7783,Z1008⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5468,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2604 113),Z6740,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z356,Z4084,Z7403,Z356⟩,⟨Z1133,Z5026,Z1133,Z1133⟩,⟨(R (R u102 Z1990 102) u110 110),Z5693,(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨(R u56 Z2846 56),Z6871,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4418 u87 87) u127 127),(R Z7522 u92 92),(R u43 Z522 43)⟩,⟨Z1266,(R (R (R Z5147 u78 78) u93 93) u127 127),Z1266,Z1266⟩,⟨Z2205,Z6036,Z2205,Z2205⟩,⟨(R u126 Z3202 126),Z6978,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3531,Z7199,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4783 u127 127),Z7683,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1527,(R Z5333 u87 87),Z1527,Z1527⟩,⟨(R Z2486 u128 128),(R Z6454 u92 92),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨(R u65 Z221 65),Z3764,(R Z7316 u16 16),(R u65 Z221 65)⟩,⟨(R Z1040 u92 92),Z4931,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u107 Z1827 107),(R (R Z5521 u87 87) u93 93),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2664,(R Z6776 u16 16),Z2664,Z2664⟩⟩,⟨⟨Z383,(R Z4144 u78 78),(R Z7424 u92 92),Z383⟩,⟨Z1152,(R Z5063 u78 78),Z1152,Z1152⟩,⟨Z2028,(R Z5733 u93 93),Z2028,Z2028⟩,⟨(R u113 Z2928 113),Z6908,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4536 u93 93),Z7572,(R Z587 u16 16)⟩,⟨(R u26 Z1317 26),(R (R Z5186 u78 78) u127 127),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2234 107),(R Z6132 u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u64 (R u56 Z3282 56) 64),Z7003,(R u64 (R u56 Z3282 56) 64),(R u64 (R u56 Z3282 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3589,Z7235,(R u65 Z70 65)⟩,⟨Z941,(R Z4816 u87 87),Z7707,Z941⟩,⟨Z1582,Z5376,Z1582,Z1582⟩,⟨(R u113 Z2518 113),Z6518,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3861,(R (R Z7343 u16 16) u92 92),(R Z272 u38 38)⟩,⟨Z1099,Z4957,Z1099,Z1099⟩,⟨Z1870,(R Z5545 u87 87),Z1870,Z1870⟩,⟨(R u113 Z2714 113),Z6806,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z399,Z4214,(R Z7444 u92 92),Z399⟩,⟨Z1169,(R (R Z5087 u78 78) u127 127),Z1169,Z1169⟩,⟨Z2067,Z5771,Z2067,Z2067⟩,⟨Z2999,Z6933,Z2999,Z2999⟩⟩,⟨⟨Z618,(R Z4586 u127 127),(R Z7595 u92 92),Z618⟩,⟨Z1361,Z5217,Z1361,Z1361⟩,⟨(R u43 Z2250 43),(R Z6234 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3359,(R Z7055 u16 16),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z158,Z3641,Z7257,Z158⟩,⟨Z992,(R Z4854 u93 93),(R Z7744 u92 92),Z992⟩,⟨(R (R (R Z1624 u87 87) u93 93) u127 127),(R (R Z5430 u87 87) u127 127),(R (R (R Z1624 u87 87) u93 93) u127 127),(R (R (R Z1624 u87 87) u93 93) u127 127)⟩,⟨(R u113 Z2551 113),Z6620,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z323,(R Z3980 u78 78),(R Z7366 u16 16),Z323⟩,⟨Z1115,Z4996,Z1115,Z1115⟩,⟨(R u109 (R u102 Z1918 102) 109),(R (R Z5580 u87 87) u127 127),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u56 Z2789 56),(R Z6840 u92 92),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4366 u127 127),Z7466,(R u26 Z471 26)⟩,⟨(R u56 Z1220 56),(R (R Z5109 u78 78) u87 87),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5842 u127 127),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3076,(R Z6961 u92 92),Z3076,Z3076⟩⟩,⟨⟨(R Z746 u16 16),(R Z4733 u78 78),Z7628,(R Z746 u16 16)⟩,⟨Z1412,(R Z5262 u93 93),Z1412,Z1412⟩,⟨(R u45 Z2306 45),Z6304,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3436,Z7120,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3496,(R Z7183 u16 16),(R u65 Z24 65)⟩,⟨Z820,(R Z4762 u78 78),Z7658,Z820⟩,⟨Z1481,(R Z5316 u93 93),Z1481,Z1481⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6366,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z187,Z3719,(R Z7299 u16 16),Z187⟩,⟨Z1019,(R (R Z4907 u78 78) u87 87),Z7789,Z1019⟩,⟨(R Z1756 u38 38),Z5476,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2614 113),Z6753,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z363,Z4102,Z7408,Z363⟩,⟨Z1137,(R Z5041 u127 127),Z1137,Z1137⟩,⟨(R (R u102 Z1994 102) u110 110),(R Z5706 u127 127),(R (R u102 Z1994 102) u110 110),(R (R u102 Z1994 102) u110 110)⟩,⟨(R u56 Z2850 56),Z6888,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u107 Z547 107),Z4476,(R Z7527 u92 92),(R u107 Z547 107)⟩,⟨(R Z1304 u90 90),(R Z5152 u78 78),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2214 43),(R Z6062 u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 (R Z3209 u110 110) 126),Z6984,(R u126 (R Z3209 u110 110) 126),(R u126 (R Z3209 u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3546,Z7215,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4796,(R Z7692 u92 92),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u126 Z1560 126),(R (R Z5339 u87 87) u127 127),(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨(R u113 Z2506 113),Z6462,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3794,(R Z7323 u16 16),(R u65 Z231 65)⟩,⟨Z1065,(R Z4938 u87 87),Z1065,Z1065⟩,⟨Z1837,(R Z5526 u87 87),Z1837,Z1837⟩,⟨Z2674,(R Z6783 u92 92),Z2674,Z2674⟩⟩,⟨⟨Z387,(R Z4152 u78 78),Z7428,Z387⟩,⟨Z1157,(R Z5068 u78 78),Z1157,Z1157⟩,⟨Z2043,(R Z5740 u93 93),Z2043,Z2043⟩,⟨Z2946,(R Z6917 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4552 u93 93) u127 127),Z7576,(R Z591 u16 16)⟩,⟨(R u26 Z1321 26),Z5196,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u107 Z2238 107),Z6160,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3318,Z7007,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3596,Z7240,(R u1 Z91 1)⟩,⟨Z960,(R Z4823 u87 87),Z7723,Z960⟩,⟨Z1586,Z5403,Z1586,Z1586⟩,⟨Z2522,(R Z6534 u92 92),Z2522,Z2522⟩⟩,⟨⟨(R u102 Z286 102),Z3868,(R Z7348 u16 16),(R u102 Z286 102)⟩,⟨Z1103,Z4963,Z1103,Z1103⟩,⟨Z1876,(R Z5553 u87 87),Z1876,Z1876⟩,⟨(R u113 Z2725 113),(R Z6819 u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z404,Z4232,(R Z7449 u92 92),Z404⟩,⟨Z1201,(R Z5092 u78 78),Z1201,Z1201⟩,⟨(R u102 Z2077 102),(R Z5778 u127 127),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨(R u107 Z3028 107),Z6937,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4620 u127 127),Z7600,(R u45 Z634 45)⟩,⟨Z1369,(R (R Z5224 u87 87) u93 93),Z1369,Z1369⟩,⟨(R u107 Z2270 107),(R Z6246 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3378,Z7068,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z162,Z3654,Z7263,Z162⟩,⟨Z996,Z4861,(R Z7763 u92 92),Z996⟩,⟨Z1653,Z5449,Z1653,Z1653⟩,⟨(R u113 Z2555 113),Z6704,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z331,Z4010,(R Z7379 u16 16),Z331⟩,⟨Z1120,(R Z5002 u93 93),Z1120,Z1120⟩,⟨(R u109 Z1931 109),(R Z5656 u93 93),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u56 Z2797 56),(R Z6846 u92 92),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z489,(R (R Z4380 u87 87) u93 93),Z7483,Z489⟩,⟨Z1239,(R (R Z5127 u78 78) u93 93),Z1239,Z1239⟩,⟨Z2155,(R Z5856 u127 127),Z2155,Z2155⟩,⟨(R (R Z3100 u92 92) u128 128),Z6965,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z750,Z4739,Z7638,Z750⟩,⟨(R u26 Z1417 26),Z5268,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u45 Z2311 45),(R Z6312 u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3452,Z7139,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3503,Z7189,(R u65 Z28 65)⟩,⟨(R Z824 u78 78),Z4768,Z7669,(R Z824 u78 78)⟩,⟨Z1490,Z5321,Z1490,Z1490⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6408,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z191,Z3735,(R Z7303 u16 16),Z191⟩,⟨Z1027,(R Z4916 u78 78),Z7812,Z1027⟩,⟨(R u102 Z1775 102),Z5491,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨Z2628,Z6759,Z2628,Z2628⟩⟩,⟨⟨Z372,(R Z4118 u127 127),Z7414,Z372⟩,⟨Z1142,Z5048,Z1142,Z1142⟩,⟨Z2012,(R Z5712 u93 93),Z2012,Z2012⟩,⟨(R u64 (R u56 Z2854 56) 64),Z6897,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4510 u127 127),Z7535,(R u107 Z556 107)⟩,⟨(R u26 Z1309 26),(R (R Z5164 u78 78) u127 127),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u43 Z2225 43),Z6070,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3237,Z6990,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3569,Z7219,(R u65 Z62 65)⟩,⟨Z921,(R Z4802 u93 93),Z7697,Z921⟩,⟨Z1574,Z5360,Z1574,Z1574⟩,⟨(R u113 Z2510 113),Z6480,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3813,(R Z7328 u16 16),(R u65 Z239 65)⟩,⟨(R (R Z1090 u87 87) u93 93),Z4946,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1856,(R (R Z5532 u87 87) u93 93),Z1856,Z1856⟩,⟨(R Z2679 u120 120),Z6789,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z391,(R Z4180 u78 78),Z7432,Z391⟩,⟨Z1161,(R (R Z5074 u78 78) u87 87),Z1161,Z1161⟩,⟨Z2049,(R (R Z5751 u93 93) u127 127),Z2049,Z2049⟩,⟨(R u126 Z2973 126),(R (R Z6922 u16 16) u92 92),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z604,Z4564,Z7581,Z604⟩,⟨(R u26 Z1325 26),Z5203,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2242,Z6176,Z2242,Z2242⟩,⟨Z3325,Z7013,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3616,Z7246,(R u65 Z115 65)⟩,⟨(R Z983 u87 87),Z4843,(R Z7733 u92 92),(R Z983 u87 87)⟩,⟨Z1590,(R Z5411 u127 127),Z1590,Z1590⟩,⟨(R u49 Z2527 49),(R Z6564 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z300,Z3882,(R (R Z7354 u16 16) u92 92),Z300⟩,⟨Z1107,(R Z4970 u87 87),Z1107,Z1107⟩,⟨Z1880,(R Z5566 u87 87),Z1880,Z1880⟩,⟨(R u56 Z2747 56),Z6824,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4252 u127 127),Z7454,(R u65 Z434 65)⟩,⟨Z1207,(R Z5097 u78 78),Z1207,Z1207⟩,⟨Z2084,Z5796,Z2084,Z2084⟩,⟨(R u107 Z3045 107),Z6941,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z688,(R Z4672 u127 127),Z7607,Z688⟩,⟨Z1397,(R (R Z5234 u87 87) u127 127),Z1397,Z1397⟩,⟨(R u107 Z2274 107),(R Z6258 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3393,Z7079,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z166,Z3680,Z7275,Z166⟩,⟨Z1000,(R Z4867 u127 127),Z7771,Z1000⟩,⟨(R (R Z1673 u92 92) u128 128),(R Z5455 u93 93),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨Z2574,Z6718,Z2574,Z2574⟩⟩,⟨⟨(R Z347 u87 87),(R Z4048 u127 127),(R Z7389 u16 16),(R Z347 u87 87)⟩,⟨Z1125,(R (R Z5011 u93 93) u127 127),Z1125,Z1125⟩,⟨(R u102 Z1973 102),(R (R Z5662 u93 93) u127 127),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R (R Z2836 u87 87) u120 120),Z6851,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z4394 u87 87),(R Z7502 u92 92),(R (R Z508 u78 78) u90 90)⟩,⟨(R (R Z1249 u87 87) u120 120),(R Z5135 u78 78),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z2178,Z5960,Z2178,Z2178⟩,⟨(R (R Z3104 u92 92) u128 128),Z6969,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z758,Z4746,(R Z7643 u92 92),Z758⟩,⟨(R u26 Z1424 26),(R Z5276 u127 127),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u109 Z2322 109),Z6320,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3458,Z7148,Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3465,(R Z7175 u16 16),(R u1 Z8 1)⟩,⟨Z776,(R Z4753 u78 78),(R Z7649 u92 92),Z776⟩,⟨Z1430,Z5298,Z1430,Z1430⟩,⟨(R u109 Z2327 109),Z6338,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z177,Z3707,Z7290,Z177⟩,⟨Z1005,(R Z4893 u127 127),Z7777,Z1005⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5464,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2591 49),(R Z6732 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z352 u87 87),Z4076,Z7399,(R Z352 u87 87)⟩,⟨Z1130,Z5018,Z1130,Z1130⟩,⟨(R u102 Z1982 102),(R Z5671 u127 127),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R u56 Z2843 56),Z6863,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u43 Z516 43),(R Z4404 u87 87),(R Z7512 u92 92),(R u43 Z516 43)⟩,⟨Z1254,(R (R Z5142 u78 78) u93 93),Z1254,Z1254⟩,⟨(R Z2202 u110 110),Z6006,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u126 Z3189 126),Z6975,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3521,Z7194,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4774,Z7679,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1522,(R (R Z5329 u87 87) u93 93),Z1522,Z1522⟩,⟨(R Z2483 u110 110),Z6444,(R Z2483 u110 110),(R Z2483 u110 110)⟩⟩,⟨⟨(R u1 Z200 1),Z3759,(R Z7311 u16 16),(R u1 Z200 1)⟩,⟨(R Z1037 u92 92),Z4925,Z7849,(R Z1037 u92 92)⟩,⟨(R u107 Z1815 107),Z5500,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2652,(R Z6770 u16 16),Z2652,Z2652⟩⟩,⟨⟨Z380,(R (R Z4134 u78 78) u87 87),Z7420,Z380⟩,⟨Z1149,(R (R Z5059 u78 78) u87 87),Z1149,Z1149⟩,⟨Z2022,(R Z5722 u93 93),Z2022,Z2022⟩,⟨(R u64 (R u56 Z2860 56) 64),Z6905,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z573,(R Z4528 u93 93),Z7569,Z573⟩,⟨(R u26 Z1314 26),(R Z5180 u78 78),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u107 Z2230 107),Z6112,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u64 (R u56 Z3273 56) 64),(R Z6999 u92 92),(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3578,Z7229,(R u65 Z67 65)⟩,⟨(R Z933 u90 90),(R Z4812 u127 127),Z7702,(R Z933 u90 90)⟩,⟨Z1579,(R Z5368 u93 93),Z1579,Z1579⟩,⟨(R u113 Z2515 113),(R Z6494 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z261,Z3854,(R Z7338 u16 16),Z261⟩,⟨Z1096,Z4954,Z1096,Z1096⟩,⟨Z1864,(R (R Z5539 u87 87) u93 93),Z1864,Z1864⟩,⟨(R u113 Z2708 113),Z6800,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z396,Z4206,Z7440,Z396⟩,⟨Z1166,(R Z5082 u78 78),Z1166,Z1166⟩,⟨Z2058,(R Z5760 u127 127),Z2058,Z2058⟩,⟨Z2986,(R Z6928 u16 16),Z2986,Z2986⟩⟩,⟨⟨(R Z615 u92 92),Z4578,(R Z7589 u92 92),(R Z615 u92 92)⟩,⟨(R u26 Z1332 26),(R Z5211 u93 93),(R u26 Z1332 26),(R u26 Z1332 26)⟩,⟨(R u43 Z2247 43),(R Z6196 u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3351,Z7032,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3635,(R Z7253 u92 92),(R u65 Z128 65)⟩,⟨Z989,(R Z4850 u93 93),(R Z7739 u92 92),Z989⟩,⟨(R (R (R Z1620 u87 87) u93 93) u127 127),(R Z5424 u87 87),(R (R (R Z1620 u87 87) u93 93) u127 127),(R (R (R Z1620 u87 87) u93 93) u127 127)⟩,⟨(R u49 Z2532 49),Z6592,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z320,Z3892,(R Z7363 u16 16),Z320⟩,⟨Z1112,(R (R Z4978 u87 87) u127 127),Z1112,Z1112⟩,⟨Z1888,(R Z5574 u87 87),Z1888,Z1888⟩,⟨(R u126 Z2778 126),Z6831,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z455,Z4350,Z7459,Z455⟩,⟨(R u56 Z1214 56),(R (R Z5105 u78 78) u87 87),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R Z2100 u120 120),(R Z5815 u127 127),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u64 Z3065 64),Z6953,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z696,Z4700,Z7623,Z696⟩,⟨(R Z1409 u92 92),Z5255,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2299 45),Z6298,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3432,Z7109,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,(R Z7179 u16 16),(R u65 Z21 65)⟩,⟨Z811,(R Z4758 u78 78),Z7655,Z811⟩,⟨Z1468,(R Z5306 u127 127),Z1468,Z1468⟩,⟨(R u45 Z2336 45),Z6352,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z184,Z3713,(R Z7296 u16 16),Z184⟩,⟨Z1009,(R Z4904 u78 78),Z7784,Z1009⟩,⟨Z1731,Z5470,Z1731,Z1731⟩,⟨(R u113 Z2605 113),Z6742,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z357,Z4088,Z7405,Z357⟩,⟨Z1134,(R Z5028 u127 127),Z1134,Z1134⟩,⟨(R (R u102 Z1991 102) u110 110),(R Z5697 u127 127),(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,⟨(R u56 Z2847 56),Z6872,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4420 u87 87) u127 127),(R Z7523 u92 92),(R u43 Z531 43)⟩,⟨Z1267,(R Z5148 u78 78),Z1267,Z1267⟩,⟨(R Z2206 u110 110),Z6042,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R (R u126 (R Z3205 u110 110) 126) u128 128),Z6980,(R (R u126 (R Z3205 u110 110) 126) u128 128),(R (R u126 (R Z3205 u110 110) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3533,Z7200,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4785 u87 87),(R Z7688 u92 92),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u26 Z1531 26),(R Z5334 u87 87),(R u26 Z1531 26),(R u26 Z1531 26)⟩,⟨(R u49 Z2495 49),(R Z6456 u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3765,(R Z7320 u16 16),(R u65 Z225 65)⟩,⟨(R Z1041 u92 92),Z4934,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u107 Z1828 107),(R Z5522 u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2668,Z6779,Z2668,Z2668⟩⟩,⟨⟨Z384,(R (R Z4146 u78 78) u93 93),Z7425,Z384⟩,⟨Z1154,(R Z5064 u78 78),Z1154,Z1154⟩,⟨Z2032,(R Z5735 u93 93),Z2032,Z2032⟩,⟨(R u113 Z2934 113),Z6909,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4544 u93 93),Z7573,(R Z588 u16 16)⟩,⟨(R u26 Z1318 26),(R (R Z5191 u78 78) u127 127),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u107 Z2235 107),Z6134,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u64 (R u56 Z3284 56) 64),Z7004,(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3591,Z7236,(R u65 Z71 65)⟩,⟨Z957,(R Z4817 u87 87),Z7708,Z957⟩,⟨Z1583,Z5377,Z1583,Z1583⟩,⟨(R u113 Z2519 113),Z6520,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3862,(R Z7344 u16 16),(R u102 Z277 102)⟩,⟨Z1100,Z4959,Z1100,Z1100⟩,⟨Z1873,(R Z5546 u87 87),Z1873,Z1873⟩,⟨(R u113 Z2718 113),Z6807,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z400,Z4216,(R Z7445 u92 92),Z400⟩,⟨Z1170,(R (R Z5088 u78 78) u87 87),Z1170,Z1170⟩,⟨(R u56 Z2068 56),(R Z5773 u127 127),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u43 Z3005 43),Z6934,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4587 u127 127),Z7597,(R u45 Z622 45)⟩,⟨Z1362,Z5219,Z1362,Z1362⟩,⟨(R u43 Z2251 43),(R Z6236 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3372,(R Z7056 u16 16),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z159,Z3645,Z7260,Z159⟩,⟨Z993,(R Z4856 u93 93),(R Z7745 u92 92),Z993⟩,⟨Z1625,Z5444,Z1625,Z1625⟩,⟨(R u113 Z2552 113),Z6624,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z326,Z3984,(R Z7367 u16 16),Z326⟩,⟨Z1116,Z4997,Z1116,Z1116⟩,⟨(R u109 (R u102 Z1924 102) 109),(R (R Z5585 u87 87) u127 127),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u56 Z2792 56),(R Z6842 u92 92),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z472,(R Z4368 u127 127),Z7477,Z472⟩,⟨(R u56 Z1221 56),(R (R Z5110 u78 78) u87 87),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5846 u127 127),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3080,Z6962,Z3080,Z3080⟩⟩,⟨⟨(R Z747 u16 16),Z4734,(R Z7633 u92 92),(R Z747 u16 16)⟩,⟨(R u26 Z1414 26),(R Z5263 u93 93),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u45 Z2308 45),Z6306,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3437,(R Z7128 u92 92),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3498,(R Z7184 u16 16),(R u65 Z25 65)⟩,⟨Z821,(R Z4763 u78 78),Z7662,Z821⟩,⟨Z1487,Z5317,Z1487,Z1487⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6372,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z188,Z3721,(R Z7300 u16 16),Z188⟩,⟨Z1021,(R Z4909 u78 78),Z7791,Z1021⟩,⟨(R u102 Z1768 102),Z5478,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u113 Z2616 113),(R Z6754 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z365,Z4104,Z7411,Z365⟩,⟨Z1138,Z5042,Z1138,Z1138⟩,⟨(R (R u102 Z1995 102) u110 110),(R Z5708 u93 93),(R (R u102 Z1995 102) u110 110),(R (R u102 Z1995 102) u110 110)⟩,⟨(R u64 (R u56 Z2851 56) 64),Z6889,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨(R u107 Z548 107),Z4488,Z7531,(R u107 Z548 107)⟩,⟨(R (R Z1305 u90 90) u93 93),(R Z5154 u78 78),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u43 Z2222 43),(R Z6064 u92 92),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R u126 (R Z3210 u110 110) 126) u128 128),Z6986,(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3550,Z7216,(R u1 Z42 1)⟩,⟨Z883,(R Z4798 u127 127),(R Z7693 u92 92),Z883⟩,⟨(R (R (R Z1566 u78 78) u90 90) u93 93),(R Z5352 u93 93),(R (R (R Z1566 u78 78) u90 90) u93 93),(R (R (R Z1566 u78 78) u90 90) u93 93)⟩,⟨(R u113 Z2507 113),Z6464,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3799,(R Z7325 u16 16),(R u65 Z232 65)⟩,⟨Z1067,Z4940,Z1067,Z1067⟩,⟨Z1841,(R Z5527 u87 87),Z1841,Z1841⟩,⟨(R Z2675 u120 120),Z6784,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z388,(R Z4164 u78 78),Z7429,Z388⟩,⟨Z1158,(R Z5070 u78 78),Z1158,Z1158⟩,⟨Z2044,(R (R Z5742 u93 93) u127 127),Z2044,Z2044⟩,⟨(R u26 Z2962 26),(R Z6918 u16 16),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z592,Z4554,(R Z7578 u92 92),Z592⟩,⟨(R u26 Z1322 26),(R Z5197 u93 93),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u107 Z2239 107),(R Z6170 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3319,Z7010,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3613,Z7242,(R u1 Z92 1)⟩,⟨Z970,(R (R Z4825 u87 87) u127 127),Z7725,Z970⟩,⟨Z1587,Z5405,Z1587,Z1587⟩,⟨(R u49 Z2523 49),(R Z6552 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u102 Z289 102),Z3875,(R Z7349 u16 16),(R u102 Z289 102)⟩,⟨Z1104,(R Z4965 u127 127),Z1104,Z1104⟩,⟨Z1877,(R Z5554 u87 87),Z1877,Z1877⟩,⟨(R u113 Z2726 113),Z6820,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z406,Z4236,(R Z7450 u92 92),Z406⟩,⟨Z1202,(R Z5093 u78 78),Z1202,Z1202⟩,⟨(R u102 Z2079 102),Z5780,(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨(R u107 Z3033 107),Z6938,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u109 Z657 109),Z4652,Z7601,(R u109 Z657 109)⟩,⟨Z1371,(R Z5225 u87 87),Z1371,Z1371⟩,⟨(R u107 Z2271 107),(R Z6248 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3382,Z7069,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z163,Z3656,Z7268,Z163⟩,⟨Z997,Z4862,(R Z7764 u92 92),Z997⟩,⟨Z1654,Z5451,Z1654,Z1654⟩,⟨(R u113 Z2556 113),Z6713,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z333,Z4012,(R Z7380 u16 16),Z333⟩,⟨Z1121,(R Z5006 u93 93),Z1121,Z1121⟩,⟨(R u109 Z1936 109),(R Z5657 u93 93),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2807,Z6848,Z2807,Z2807⟩⟩,⟨⟨Z500,(R Z4384 u87 87),Z7484,Z500⟩,⟨Z1241,(R Z5128 u78 78),Z1241,Z1241⟩,⟨Z2175,(R Z5861 u127 127),Z2175,Z2175⟩,⟨(R (R Z3101 u92 92) u128 128),Z6966,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z752,(R Z4740 u93 93),Z7639,Z752⟩,⟨Z1419,Z5271,Z1419,Z1419⟩,⟨(R u45 Z2312 45),Z6314,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3454,Z7140,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3505,Z7190,(R u65 Z29 65)⟩,⟨(R Z825 u78 78),Z4769,Z7673,(R Z825 u78 78)⟩,⟨Z1491,Z5322,Z1491,Z1491⟩,⟨Z2435,(R Z6410 u92 92),Z2435,Z2435⟩⟩,⟨⟨Z192,Z3737,(R Z7305 u16 16),Z192⟩,⟨Z1028,(R Z4918 u78 78),Z7813,Z1028⟩,⟨Z1781,(R Z5493 u127 127),Z1781,Z1781⟩,⟨(R u56 Z2645 56),Z6761,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4120 u127 127),Z7415,(R Z374 u16 16)⟩,⟨Z1143,(R Z5050 u127 127),Z1143,Z1143⟩,⟨Z2017,(R Z5714 u93 93),Z2017,Z2017⟩,⟨(R u64 (R u56 Z2855 56) 64),Z6898,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4512 u127 127),Z7536,(R u107 Z557 107)⟩,⟨(R u26 Z1310 26),(R Z5172 u78 78),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u107 Z2226 107),Z6072,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u64 (R u56 Z3269 56) 64),(R Z6992 u92 92),(R u64 (R u56 Z3269 56) 64),(R u64 (R u56 Z3269 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3570,Z7223,(R u65 Z63 65)⟩,⟨Z925,Z4803,Z7698,Z925⟩,⟨Z1575,(R Z5362 u127 127),Z1575,Z1575⟩,⟨(R u113 Z2511 113),Z6482,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z244,Z3816,(R Z7330 u16 16),Z244⟩,⟨(R Z1091 u87 87),Z4947,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1858,(R (R Z5533 u87 87) u93 93),Z1858,Z1858⟩,⟨(R Z2680 u120 120),Z6791,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z392,(R (R Z4186 u78 78) u127 127),(R Z7434 u92 92),Z392⟩,⟨Z1162,(R Z5076 u78 78),Z1162,Z1162⟩,⟨Z2054,Z5754,Z2054,Z2054⟩,⟨Z2975,(R Z6923 u16 16),Z2975,Z2975⟩⟩,⟨⟨Z609,Z4566,Z7583,Z609⟩,⟨(R u26 Z1326 26),Z5205,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u43 Z2243 43),Z6182,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3327,Z7014,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3618,(R Z7248 u92 92),(R u65 Z117 65)⟩,⟨(R Z984 u87 87),Z4844,(R Z7735 u92 92),(R Z984 u87 87)⟩,⟨Z1591,(R Z5416 u127 127),Z1591,Z1591⟩,⟨(R u49 Z2528 49),Z6582,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z307,Z3883,(R (R Z7356 u16 16) u92 92),Z307⟩,⟨Z1108,(R Z4972 u87 87),Z1108,Z1108⟩,⟨Z1882,(R Z5567 u87 87),Z1882,Z1882⟩,⟨(R (R Z2759 u38 38) u62 62),Z6825,(R (R Z2759 u38 38) u62 62),(R (R Z2759 u38 38) u62 62)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4258 u87 87),Z7455,(R u65 Z437 65)⟩,⟨(R u56 Z1208 56),(R Z5099 u78 78),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u102 Z2086 102),Z5802,(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R Z3047 u127 127),Z6942,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R Z692 u16 16),Z4674,Z7608,(R Z692 u16 16)⟩,⟨Z1398,(R Z5247 u93 93),Z1398,Z1398⟩,⟨(R u107 Z2275 107),(R Z6266 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3394,Z7086,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z167,Z3682,Z7284,Z167⟩,⟨Z1001,Z4873,Z7772,Z1001⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z5458 u93 93),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨Z2575,Z6719,Z2575,Z2575⟩⟩,⟨⟨Z348,(R Z4050 u78 78),(R Z7390 u16 16),Z348⟩,⟨Z1126,Z5012,Z1126,Z1126⟩,⟨(R u102 Z1975 102),Z5663,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R (R (R Z2837 u87 87) u120 120) u127 127),Z6852,(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R (R Z2837 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R Z509 u90 90),(R Z4396 u87 87),Z7503,(R Z509 u90 90)⟩,⟨(R (R Z1250 u87 87) u120 120),(R (R Z5137 u78 78) u127 127),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2179,(R Z5966 u16 16),Z2179,Z2179⟩,⟨Z3105,Z6971,Z3105,Z3105⟩⟩,⟨⟨Z772,Z4748,(R Z7644 u92 92),Z772⟩,⟨(R u26 Z1425 26),Z5279,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u109 Z2323 109),Z6328,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3460,Z7149,Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3467,(R Z7176 u16 16),(R u1 Z18 1)⟩,⟨Z808,(R (R Z4754 u78 78) u87 87),(R Z7650 u92 92),Z808⟩,⟨Z1433,Z5300,Z1433,Z1433⟩,⟨(R (R u109 Z2328 109) u110 110),Z6340,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩⟩,⟨⟨Z178,Z3708,(R Z7293 u16 16),Z178⟩,⟨Z1006,Z4895,Z7778,Z1006⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5466,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2602 113),Z6736,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z353,(R Z4080 u93 93),(R Z7401 u92 92),Z353⟩,⟨Z1131,(R Z5020 u127 127),Z1131,Z1131⟩,⟨(R u102 Z1985 102),(R Z5679 u127 127),(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R u56 Z2844 56),Z6869,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4410 u87 87),Z7514,(R u43 Z519 43)⟩,⟨(R u26 Z1255 26),(R (R Z5143 u78 78) u93 93),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R Z2203 u110 110),Z6008,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u126 Z3191 126),Z6976,(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩⟩,⟨⟨⟨Z35,Z3524,Z7196,Z35⟩,⟨(R u49 (R u1 Z846 1) 49),Z4779,Z7680,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u26 Z1524 26),(R Z5330 u87 87),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R (R Z2484 u110 110) u128 128),Z6450,(R (R Z2484 u110 110) u128 128),(R (R Z2484 u110 110) u128 128)⟩⟩,⟨⟨(R u1 Z201 1),Z3760,(R Z7312 u16 16),(R u1 Z201 1)⟩,⟨Z1038,(R Z4926 u93 93),Z1038,Z1038⟩,⟨(R u107 Z1818 107),(R Z5502 u127 127),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2662,(R Z6774 u16 16),Z2662,Z2662⟩⟩,⟨⟨Z381,(R (R Z4136 u78 78) u87 87),Z7421,Z381⟩,⟨Z1150,(R Z5061 u78 78),Z1150,Z1150⟩,⟨Z2023,(R (R Z5724 u93 93) u127 127),Z2023,Z2023⟩,⟨Z2893,Z6906,Z2893,Z2893⟩⟩,⟨⟨Z579,(R Z4532 u93 93),Z7570,Z579⟩,⟨(R u26 Z1315 26),(R (R Z5182 u78 78) u127 127),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2232 107),Z6120,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u64 Z3274 64),Z7001,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3582,Z7230,(R u65 Z68 65)⟩,⟨(R Z934 u90 90),(R Z4814 u87 87),Z7703,(R Z934 u90 90)⟩,⟨Z1580,(R Z5370 u93 93),Z1580,Z1580⟩,⟨(R u113 Z2516 113),(R Z6496 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z268,Z3859,(R Z7339 u16 16),Z268⟩,⟨Z1097,(R Z4955 u93 93),Z1097,Z1097⟩,⟨Z1866,(R (R (R Z5541 u87 87) u93 93) u127 127),Z1866,Z1866⟩,⟨(R u113 Z2712 113),Z6801,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z397,(R Z4210 u93 93),Z7441,Z397⟩,⟨Z1167,(R Z5083 u78 78),Z1167,Z1167⟩,⟨(R u56 Z2059 56),Z5768,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u126 Z2989 126),(R Z6930 u16 16),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R Z616 u92 92),Z4580,(R Z7592 u92 92),(R Z616 u92 92)⟩,⟨(R u26 Z1333 26),Z5212,(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R u43 Z2248 43),Z6200,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3352,Z7040,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3637,(R Z7254 u92 92),(R u65 Z130 65)⟩,⟨Z990,(R Z4852 u93 93),(R Z7742 u92 92),Z990⟩,⟨(R (R Z1621 u93 93) u127 127),(R Z5426 u87 87),(R (R Z1621 u93 93) u127 127),(R (R Z1621 u93 93) u127 127)⟩,⟨(R u113 Z2549 113),Z6614,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z321,Z3976,(R Z7364 u16 16),Z321⟩,⟨Z1113,(R Z4991 u93 93),Z1113,Z1113⟩,⟨Z1890,(R (R Z5576 u87 87) u127 127),Z1890,Z1890⟩,⟨(R u126 (R u102 Z2780 102) 126),Z6833,(R u126 (R u102 Z2780 102) 126),(R u126 (R u102 Z2780 102) 126)⟩⟩,⟨⟨Z459,Z4351,Z7464,Z459⟩,⟨(R u56 Z1217 56),(R (R Z5106 u78 78) u87 87),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5838,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3067,Z6959,Z3067,Z3067⟩⟩,⟨⟨(R Z697 u16 16),(R Z4708 u127 127),Z7625,(R Z697 u16 16)⟩,⟨(R Z1410 u92 92),(R Z5257 u127 127),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2300 45),Z6300,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3433,Z7110,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3493,(R Z7180 u16 16),(R u65 Z22 65)⟩,⟨Z812,(R Z4759 u78 78),Z7656,Z812⟩,⟨Z1471,(R Z5311 u127 127),Z1471,Z1471⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6356,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z185,Z3715,(R (R Z7297 u16 16) u92 92),Z185⟩,⟨Z1016,(R Z4905 u78 78),Z7787,Z1016⟩,⟨(R Z1754 u38 38),(R Z5472 u127 127),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2612 113),Z6749,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z359,Z4096,Z7406,Z359⟩,⟨Z1135,Z5036,Z1135,Z1135⟩,⟨(R u102 Z1992 102),Z5699,(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨(R u64 (R u56 Z2848 56) 64),(R Z6885 u16 16),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4470 u93 93),(R Z7525 u92 92),(R u107 Z542 107)⟩,⟨(R (R Z1301 u90 90) u93 93),(R Z5150 u78 78),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u43 Z2212 43),Z6044,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R u126 (R Z3207 u110 110) 126) u128 128),(R Z6982 u92 92),(R (R u126 (R Z3207 u110 110) 126) u128 128),(R (R u126 (R Z3207 u110 110) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3540,(R Z7205 u92 92),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4788 u93 93),(R Z7689 u92 92),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1533,(R Z5335 u87 87),Z1533,Z1533⟩,⟨(R u49 Z2497 49),Z6458,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3767,(R Z7321 u16 16),(R u65 Z226 65)⟩,⟨Z1042,(R Z4936 u127 127),Z1042,Z1042⟩,⟨(R u107 Z1830 107),(R Z5523 u87 87),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2669,Z6780,Z2669,Z2669⟩⟩,⟨⟨Z385,(R (R Z4148 u78 78) u93 93),Z7426,Z385⟩,⟨Z1155,(R Z5066 u78 78),Z1155,Z1155⟩,⟨Z2038,(R (R Z5737 u93 93) u127 127),Z2038,Z2038⟩,⟨(R u113 Z2937 113),Z6913,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z589,(R (R Z4549 u93 93) u127 127),Z7574,Z589⟩,⟨(R u26 Z1319 26),Z5193,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u107 Z2236 107),Z6140,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u64 (R Z3287 u62 62) 64),Z7005,(R u64 (R Z3287 u62 62) 64),(R u64 (R Z3287 u62 62) 64)⟩⟩⟩,⟨⟨⟨Z88,Z3594,(R Z7238 u92 92),Z88⟩,⟨Z958,(R Z4820 u87 87),Z7709,Z958⟩,⟨Z1584,(R Z5381 u127 127),Z1584,Z1584⟩,⟨(R u113 Z2520 113),Z6526,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3863,(R Z7345 u16 16),(R u102 Z283 102)⟩,⟨Z1101,Z4960,Z1101,Z1101⟩,⟨Z1874,(R Z5548 u87 87),Z1874,Z1874⟩,⟨(R u113 Z2719 113),Z6809,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z401,Z4220,(R Z7447 u92 92),Z401⟩,⟨Z1172,(R Z5090 u78 78),Z1172,Z1172⟩,⟨(R u56 Z2069 56),Z5774,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u43 Z3009 43),Z6935,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u45 Z625 45),(R Z4588 u127 127),Z7598,(R u45 Z625 45)⟩,⟨Z1365,(R Z5221 u127 127),Z1365,Z1365⟩,⟨(R u43 Z2252 43),(R Z6242 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3373,(R Z7059 u16 16),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z160,Z3652,Z7261,Z160⟩,⟨Z994,(R (R Z4858 u93 93) u127 127),(R Z7746 u92 92),Z994⟩,⟨(R u64 Z1632 64),Z5445,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2553 113),Z6638,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z328,(R Z3996 u87 87),(R Z7368 u16 16),Z328⟩,⟨Z1117,Z4999,Z1117,Z1117⟩,⟨(R u109 (R u102 Z1925 102) 109),(R Z5653 u93 93),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R u56 Z2795 56),(R Z6843 u92 92),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4374 u87 87),Z7479,(R u26 Z475 26)⟩,⟨Z1222,(R (R Z5112 u78 78) u87 87),Z1222,Z1222⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5851 u127 127),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3092,Z6963,Z3092,Z3092⟩⟩,⟨⟨(R Z748 u16 16),Z4735,Z7634,(R Z748 u16 16)⟩,⟨(R u26 Z1415 26),(R Z5265 u93 93),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u45 Z2309 45),Z6308,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3439,(R Z7129 u92 92),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3500,(R Z7185 u16 16),(R u65 Z26 65)⟩,⟨Z822,(R Z4765 u78 78),Z7663,Z822⟩,⟨Z1488,Z5318,Z1488,Z1488⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6404,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z189,Z3724,(R Z7301 u16 16),Z189⟩,⟨Z1022,(R (R Z4910 u78 78) u93 93),Z7792,Z1022⟩,⟨Z1771,(R Z5480 u127 127),Z1771,Z1771⟩,⟨(R u113 Z2617 113),Z6755,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z366,Z4110,Z7412,Z366⟩,⟨Z1139,Z5044,Z1139,Z1139⟩,⟨Z1996,(R Z5710 u93 93),Z1996,Z1996⟩,⟨(R u56 Z2852 56),Z6892,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u107 Z551 107),Z4494,Z7533,(R u107 Z551 107)⟩,⟨(R Z1306 u93 93),(R (R Z5156 u78 78) u127 127),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u43 Z2223 43),Z6066,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u64 Z3218 64),Z6987,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3564,(R Z7217 u92 92),(R u1 Z44 1)⟩,⟨(R u26 Z894 26),(R Z4799 u87 87),(R Z7694 u92 92),(R u26 Z894 26)⟩,⟨Z1572,Z5353,Z1572,Z1572⟩,⟨(R u113 Z2508 113),Z6466,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3800,(R Z7326 u16 16),(R u65 Z233 65)⟩,⟨Z1068,(R Z4941 u93 93),Z1068,Z1068⟩,⟨Z1850,(R Z5529 u87 87),Z1850,Z1850⟩,⟨(R Z2676 u120 120),Z6785,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z389,(R Z4170 u78 78),Z7430,Z389⟩,⟨Z1159,(R (R Z5072 u78 78) u127 127),Z1159,Z1159⟩,⟨Z2046,(R Z5744 u93 93),Z2046,Z2046⟩,⟨(R u26 Z2966 26),(R Z6919 u16 16),(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨Z596,Z4556,Z7579,Z596⟩,⟨(R u26 Z1323 26),Z5199,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u107 Z2240 107),(R Z6172 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3320,Z7011,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3614,Z7244,(R u1 Z100 1)⟩,⟨Z971,(R Z4838 u93 93),Z7727,Z971⟩,⟨Z1588,(R Z5407 u127 127),Z1588,Z1588⟩,⟨(R u49 Z2525 49),(R Z6556 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u102 Z292 102),Z3880,(R Z7351 u16 16),(R u102 Z292 102)⟩,⟨Z1105,(R Z4967 u87 87),Z1105,Z1105⟩,⟨Z1878,(R Z5556 u87 87),Z1878,Z1878⟩,⟨Z2731,Z6821,Z2731,Z2731⟩⟩,⟨⟨(R u1 Z414 1),Z4244,(R Z7451 u92 92),(R u1 Z414 1)⟩,⟨Z1204,(R Z5095 u78 78),Z1204,Z1204⟩,⟨Z2080,(R Z5782 u127 127),Z2080,Z2080⟩,⟨(R u107 Z3035 107),Z6939,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u109 Z659 109),Z4656,Z7602,(R u109 Z659 109)⟩,⟨Z1383,(R Z5230 u87 87),Z1383,Z1383⟩,⟨(R u107 Z2272 107),(R Z6250 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3388,Z7070,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z164,Z3660,Z7269,Z164⟩,⟨Z998,Z4863,Z7769,Z998⟩,⟨Z1659,(R Z5453 u127 127),Z1659,Z1659⟩,⟨(R u113 Z2557 113),(R Z6715 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z335,Z4030,(R Z7386 u16 16),Z335⟩,⟨Z1122,(R Z5007 u93 93),Z1122,Z1122⟩,⟨(R u102 Z1970 102),(R Z5658 u93 93),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R (R Z2834 u120 120) u127 127),Z6849,(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z4386 u87 87),Z7486,(R (R Z506 u78 78) u90 90)⟩,⟨Z1244,(R Z5132 u78 78),Z1244,Z1244⟩,⟨Z2176,(R Z5867 u127 127),Z2176,Z2176⟩,⟨(R Z3102 u92 92),Z6967,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z753,Z4741,Z7640,Z753⟩,⟨Z1421,Z5272,Z1421,Z1421⟩,⟨(R u109 Z2319 109),Z6316,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3455,Z7141,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3506,Z7191,(R u65 Z30 65)⟩,⟨(R Z826 u78 78),(R Z4770 u87 87),Z7674,(R Z826 u78 78)⟩,⟨Z1519,Z5324,Z1519,Z1519⟩,⟨(R Z2457 u16 16),(R Z6412 u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z193,Z3741,(R Z7307 u16 16),Z193⟩,⟨Z1031,(R (R Z4920 u78 78) u127 127),Z7843,Z1031⟩,⟨Z1784,Z5494,Z1784,Z1784⟩,⟨(R u56 Z2646 56),(R Z6764 u16 16),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4122 u78 78),Z7417,(R Z377 u16 16)⟩,⟨Z1145,(R Z5055 u127 127),Z1145,Z1145⟩,⟨Z2018,(R (R Z5716 u93 93) u127 127),Z2018,Z2018⟩,⟨(R u64 (R u56 Z2857 56) 64),(R Z6901 u16 16),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4514 u93 93),Z7552,(R u107 Z558 107)⟩,⟨(R u26 Z1311 26),(R Z5175 u78 78),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u107 Z2227 107),Z6092,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u64 Z3270 64),(R Z6993 u92 92),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3572,Z7225,(R u65 Z64 65)⟩,⟨(R Z930 u90 90),Z4807,Z7699,(R Z930 u90 90)⟩,⟨Z1576,(R Z5363 u93 93),Z1576,Z1576⟩,⟨(R u113 Z2512 113),Z6484,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z247,Z3823,(R Z7332 u16 16),Z247⟩,⟨(R Z1093 u93 93),Z4949,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1859,(R (R Z5535 u87 87) u93 93),Z1859,Z1859⟩,⟨Z2681,Z6794,Z2681,Z2681⟩⟩,⟨⟨Z393,(R (R Z4188 u78 78) u127 127),Z7435,Z393⟩,⟨Z1163,(R (R Z5077 u78 78) u93 93),Z1163,Z1163⟩,⟨(R u56 Z2055 56),Z5755,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u126 Z2978 126),(R Z6924 u16 16),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R Z612 u92 92),Z4568,Z7584,(R Z612 u92 92)⟩,⟨(R u26 Z1327 26),(R Z5207 u127 127),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2244 43),Z6186,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3335,Z7024,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3620,(R Z7249 u92 92),(R u65 Z118 65)⟩,⟨(R Z985 u87 87),Z4846,(R Z7736 u92 92),(R Z985 u87 87)⟩,⟨Z1592,(R Z5419 u87 87),Z1592,Z1592⟩,⟨(R u49 Z2529 49),Z6584,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z308,Z3884,(R (R Z7357 u16 16) u92 92),Z308⟩,⟨Z1109,(R Z4973 u87 87),Z1109,Z1109⟩,⟨Z1884,(R Z5569 u87 87),Z1884,Z1884⟩,⟨(R u126 (R u102 Z2768 102) 126),Z6826,(R u126 (R u102 Z2768 102) 126),(R u126 (R u102 Z2768 102) 126)⟩⟩,⟨⟨(R u65 Z440 65),Z4296,Z7456,(R u65 Z440 65)⟩,⟨(R u56 Z1210 56),(R (R Z5101 u78 78) u127 127),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u102 Z2088 102),Z5804,(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨Z3052,Z6943,Z3052,Z3052⟩⟩,⟨⟨(R Z693 u16 16),Z4676,Z7609,(R Z693 u16 16)⟩,⟨Z1400,Z5248,Z1400,Z1400⟩,⟨(R u107 Z2276 107),(R Z6274 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3395,Z7087,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z172,Z3683,Z7285,Z172⟩,⟨Z1002,Z4886,Z7773,Z1002⟩,⟨(R (R Z1676 u92 92) u128 128),(R Z5459 u93 93),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u49 Z2576 49),Z6722,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4052 u78 78),(R Z7392 u16 16),(R Z349 u87 87)⟩,⟨Z1127,Z5014,Z1127,Z1127⟩,⟨(R u102 Z1976 102),Z5665,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R (R (R Z2838 u87 87) u120 120) u127 127),Z6853,(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R (R Z2838 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4398 u87 87),Z7504,(R (R Z510 u78 78) u90 90)⟩,⟨(R (R Z1251 u87 87) u120 120),(R (R Z5138 u78 78) u93 93),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2180,Z5972,Z2180,Z2180⟩,⟨(R u45 Z3121 45),(R Z6972 u92 92),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z773,(R Z4750 u127 127),(R Z7646 u92 92),Z773⟩,⟨(R u26 Z1427 26),Z5282,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u109 Z2324 109),Z6332,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3462,Z7160,Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3488,(R Z7177 u16 16),(R u65 Z19 65)⟩,⟨Z809,(R Z4756 u78 78),Z7653,Z809⟩,⟨Z1438,(R Z5302 u127 127),Z1438,Z1438⟩,⟨(R u45 Z2330 45),Z6342,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z179,Z3710,(R Z7294 u16 16),Z179⟩,⟨Z1007,(R Z4897 u127 127),Z7782,Z1007⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5467,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2603 113),Z6739,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z354,Z4082,Z7402,Z354⟩,⟨Z1132,Z5023,Z1132,Z1132⟩,⟨(R u102 Z1988 102),(R Z5692 u127 127),(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨(R u64 (R u56 Z2845 56) 64),Z6870,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4412 u87 87),Z7516,(R u43 Z521 43)⟩,⟨(R u26 Z1260 26),(R (R Z5145 u78 78) u93 93),(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨(R Z2204 u110 110),Z6032,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u126 Z3193 126),Z6977,(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3527,Z7198,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4781,Z7682,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u26 Z1525 26),(R Z5331 u87 87),(R u26 Z1525 26),(R u26 Z1525 26)⟩,⟨(R (R Z2485 u110 110) u128 128),Z6452,(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩⟩,⟨⟨(R u1 Z206 1),Z3763,(R Z7315 u16 16),(R u1 Z206 1)⟩,⟨(R Z1039 u92 92),Z4927,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u107 Z1819 107),(R Z5507 u127 127),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2663,(R Z6775 u16 16),Z2663,Z2663⟩⟩,⟨⟨Z382,(R Z4142 u78 78),Z7423,Z382⟩,⟨Z1151,(R (R Z5062 u78 78) u93 93),Z1151,Z1151⟩,⟨Z2025,(R Z5732 u93 93),Z2025,Z2025⟩,⟨(R u113 Z2921 113),(R Z6907 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4534 u93 93),Z7571,(R Z586 u16 16)⟩,⟨(R u26 Z1316 26),(R Z5184 u78 78),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2233 107),Z6124,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u64 (R u56 Z3281 56) 64),Z7002,(R u64 (R u56 Z3281 56) 64),(R u64 (R u56 Z3281 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3585,Z7234,(R u65 Z69 65)⟩,⟨Z936,(R (R Z4815 u87 87) u93 93),Z7705,Z936⟩,⟨Z1581,(R (R Z5372 u93 93) u127 127),Z1581,Z1581⟩,⟨(R u113 Z2517 113),Z6511,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3860,(R Z7340 u16 16),(R Z270 u38 38)⟩,⟨Z1098,Z4956,Z1098,Z1098⟩,⟨Z1869,(R Z5544 u87 87),Z1869,Z1869⟩,⟨(R u113 Z2713 113),Z6802,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z398,(R Z4212 u93 93),Z7442,Z398⟩,⟨Z1168,(R Z5085 u78 78),Z1168,Z1168⟩,⟨(R u56 Z2066 56),Z5769,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R Z2996 u90 90),Z6932,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R Z617 u92 92),(R Z4585 u127 127),(R Z7593 u92 92),(R Z617 u92 92)⟩,⟨Z1360,Z5216,Z1360,Z1360⟩,⟨(R u43 Z2249 43),Z6218,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3357,(R Z7053 u16 16),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z141,Z3639,(R Z7255 u92 92),Z141⟩,⟨Z991,(R Z4853 u93 93),(R Z7743 u92 92),Z991⟩,⟨(R (R (R Z1622 u87 87) u93 93) u127 127),(R Z5428 u87 87),(R (R (R Z1622 u87 87) u93 93) u127 127),(R (R (R Z1622 u87 87) u93 93) u127 127)⟩,⟨(R u113 Z2550 113),Z6616,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z322,(R Z3978 u78 78),(R Z7365 u16 16),Z322⟩,⟨Z1114,Z4992,Z1114,Z1114⟩,⟨(R Z1913 u38 38),(R Z5578 u87 87),(R Z1913 u38 38),(R Z1913 u38 38)⟩,⟨Z2787,(R Z6839 u92 92),Z2787,Z2787⟩⟩,⟨⟨(R u26 Z469 26),Z4352,Z7465,(R u26 Z469 26)⟩,⟨(R u56 Z1219 56),(R (R Z5108 u78 78) u87 87),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5840,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u64 Z3070 64),Z6960,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z724,(R Z4728 u127 127),Z7627,Z724⟩,⟨(R Z1411 u92 92),(R Z5258 u93 93),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2301 45),Z6302,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3434,Z7112,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3495,(R Z7182 u16 16),(R u65 Z23 65)⟩,⟨Z813,(R Z4761 u78 78),Z7657,Z813⟩,⟨Z1477,Z5315,Z1477,Z1477⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6364 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z186,Z3716,(R Z7298 u16 16),Z186⟩,⟨Z1018,(R Z4906 u78 78),Z7788,Z1018⟩,⟨Z1755,Z5475,Z1755,Z1755⟩,⟨(R u113 Z2613 113),Z6751,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z360,Z4100,Z7407,Z360⟩,⟨Z1136,Z5039,Z1136,Z1136⟩,⟨(R (R u102 Z1993 102) u110 110),(R Z5701 u127 127),(R (R u102 Z1993 102) u110 110),(R (R u102 Z1993 102) u110 110)⟩,⟨(R u64 (R u56 Z2849 56) 64),Z6886,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨(R u107 Z545 107),Z4474,(R Z7526 u92 92),(R u107 Z545 107)⟩,⟨(R (R Z1302 u90 90) u93 93),(R Z5151 u78 78),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u43 Z2213 43),Z6056,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R u126 (R Z3208 u110 110) 126) u128 128),Z6983,(R (R u126 (R Z3208 u110 110) 126) u128 128),(R (R u126 (R Z3208 u110 110) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3545,Z7212,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4794,(R Z7691 u92 92),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u26 Z1536 26),(R Z5337 u87 87),(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨(R u49 Z2505 49),Z6460,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3773,(R (R Z7322 u16 16) u92 92),(R u65 Z227 65)⟩,⟨Z1044,Z4937,Z1044,Z1044⟩,⟨Z1833,(R Z5525 u87 87),Z1833,Z1833⟩,⟨Z2670,Z6781,Z2670,Z2670⟩⟩,⟨⟨Z386,(R Z4150 u78 78),Z7427,Z386⟩,⟨Z1156,(R Z5067 u78 78),Z1156,Z1156⟩,⟨Z2041,(R Z5738 u93 93),Z2041,Z2041⟩,⟨Z2942,Z6915,Z2942,Z2942⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4550 u93 93) u127 127),Z7575,(R Z590 u16 16)⟩,⟨(R u26 Z1320 26),(R Z5194 u87 87),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u107 Z2237 107),Z6152,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3317,Z7006,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3595,Z7239,(R u1 Z89 1)⟩,⟨Z959,(R Z4821 u87 87),Z7710,Z959⟩,⟨Z1585,Z5387,Z1585,Z1585⟩,⟨(R u113 Z2521 113),Z6528,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z285,Z3866,(R Z7347 u16 16),Z285⟩,⟨Z1102,Z4961,Z1102,Z1102⟩,⟨Z1875,(R (R Z5550 u87 87) u127 127),Z1875,Z1875⟩,⟨(R u113 Z2720 113),Z6812,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z402,Z4228,(R Z7448 u92 92),Z402⟩,⟨Z1173,(R (R Z5091 u78 78) u93 93),Z1173,Z1173⟩,⟨(R u102 Z2076 102),Z5776,(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R u43 Z3018 43),(R Z6936 u92 92),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u45 Z628 45),Z4612,Z7599,(R u45 Z628 45)⟩,⟨Z1368,(R Z5223 u87 87),Z1368,Z1368⟩,⟨(R u107 Z2269 107),(R Z6244 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3375,(R Z7065 u16 16),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z161,Z3653,Z7262,Z161⟩,⟨Z995,Z4859,(R Z7754 u92 92),Z995⟩,⟨(R Z1646 u16 16),Z5447,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2554 113),Z6694,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z330,(R Z4008 u93 93),(R Z7373 u16 16),Z330⟩,⟨Z1119,(R Z5001 u127 127),Z1119,Z1119⟩,⟨(R u109 Z1930 109),(R Z5654 u93 93),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u56 Z2796 56),(R Z6844 u92 92),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z4378 u87 87) u93 93),Z7481,(R u26 Z478 26)⟩,⟨Z1238,(R (R (R Z5114 u78 78) u87 87) u127 127),Z1238,Z1238⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5854,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z3099 u128 128),Z6964,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4737 u87 87),Z7635,(R Z749 u16 16)⟩,⟨(R u26 Z1416 26),(R (R Z5267 u93 93) u127 127),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u45 Z2310 45),(R Z6310 u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3451,Z7137,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3501,(R Z7186 u16 16),(R u65 Z27 65)⟩,⟨Z823,(R (R Z4767 u78 78) u127 127),Z7665,Z823⟩,⟨Z1489,Z5320,Z1489,Z1489⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6406,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z190,Z3733,(R Z7302 u16 16),Z190⟩,⟨Z1025,(R Z4911 u78 78),Z7810,Z1025⟩,⟨(R u102 Z1774 102),Z5489,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨Z2626,Z6758,Z2626,Z2626⟩⟩,⟨⟨Z369,Z4112,(R Z7413 u92 92),Z369⟩,⟨Z1140,(R Z5046 u127 127),Z1140,Z1140⟩,⟨Z2006,(R Z5711 u93 93),Z2006,Z2006⟩,⟨(R u56 Z2853 56),Z6895,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u107 Z554 107),Z4496,Z7534,(R u107 Z554 107)⟩,⟨(R u26 Z1308 26),(R Z5162 u78 78),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u43 Z2224 43),Z6068,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u64 Z3220 64),Z6988,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3566,Z7218,(R u1 Z45 1)⟩,⟨Z906,Z4801,(R Z7695 u92 92),Z906⟩,⟨Z1573,Z5358,Z1573,Z1573⟩,⟨(R u113 Z2509 113),Z6476,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3810,(R Z7327 u16 16),(R u65 Z237 65)⟩,⟨(R (R Z1089 u87 87) u93 93),Z4942,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1853,(R (R Z5531 u87 87) u127 127),Z1853,Z1853⟩,⟨(R Z2677 u120 120),Z6788,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z390,(R Z4172 u78 78),Z7431,Z390⟩,⟨Z1160,(R Z5073 u78 78),Z1160,Z1160⟩,⟨Z2048,(R (R Z5746 u93 93) u127 127),Z2048,Z2048⟩,⟨(R Z2967 u62 62),(R Z6920 u16 16),(R Z2967 u62 62),(R Z2967 u62 62)⟩⟩,⟨⟨Z602,Z4562,Z7580,Z602⟩,⟨(R u26 Z1324 26),Z5202,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2241 107),Z6174,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3322,Z7012,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3615,Z7245,(R u1 Z104 1)⟩,⟨Z982,Z4839,Z7728,Z982⟩,⟨Z1589,Z5409,Z1589,Z1589⟩,⟨(R u49 Z2526 49),(R Z6562 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3881,(R (R Z7353 u16 16) u92 92),(R Z294 u78 78)⟩,⟨Z1106,(R (R Z4968 u87 87) u93 93),Z1106,Z1106⟩,⟨Z1879,(R (R Z5558 u87 87) u127 127),Z1879,Z1879⟩,⟨Z2734,Z6823,Z2734,Z2734⟩⟩,⟨⟨Z429,(R Z4250 u127 127),Z7453,Z429⟩,⟨(R u56 Z1205 56),(R Z5096 u78 78),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2082,(R Z5787 u127 127),Z2082,Z2082⟩,⟨(R u107 Z3041 107),Z6940,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4664,Z7603,(R (R Z665 u78 78) u93 93)⟩,⟨Z1385,(R Z5232 u87 87),Z1385,Z1385⟩,⟨(R u107 Z2273 107),(R (R Z6254 u16 16) u92 92),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3392,Z7073,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z165,Z3665,Z7270,Z165⟩,⟨Z999,Z4865,Z7770,Z999⟩,⟨Z1665,(R Z5454 u93 93),Z1665,Z1665⟩,⟨(R u113 Z2558 113),Z6716,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z341,Z4040,(R Z7388 u16 16),Z341⟩,⟨Z1124,(R Z5009 u93 93),Z1124,Z1124⟩,⟨(R u102 Z1972 102),(R Z5660 u93 93),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),Z6850,(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4388 u87 87),Z7492,(R Z507 u78 78)⟩,⟨(R Z1248 u87 87),(R Z5133 u78 78),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2177,Z5956,Z2177,Z2177⟩,⟨(R (R Z3103 u92 92) u128 128),Z6968,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z756,Z4745,Z7641,Z756⟩,⟨Z1423,Z5274,Z1423,Z1423⟩,⟨(R u109 Z2320 109),Z6318,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3456,Z7142,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3517,(R Z7192 u92 92),(R u65 Z31 65)⟩,⟨(R Z827 u78 78),Z4772,Z7675,(R Z827 u78 78)⟩,⟨(R u26 Z1520 26),(R Z5326 u127 127),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨Z2479,Z6416,Z2479,Z2479⟩⟩,⟨⟨Z194,Z3756,(R Z7308 u16 16),Z194⟩,⟨Z1034,Z4921,Z7844,Z1034⟩,⟨(R u43 Z1789 43),Z5496,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u56 Z2647 56),(R Z6766 u16 16),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4124 u78 78),Z7418,(R Z378 u16 16)⟩,⟨Z1146,(R Z5057 u78 78),Z1146,Z1146⟩,⟨Z2020,(R Z5719 u93 93),Z2020,Z2020⟩,⟨(R u64 (R u56 Z2858 56) 64),Z6902,(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z559,(R Z4516 u93 93),Z7567,Z559⟩,⟨(R u26 Z1312 26),(R (R Z5177 u78 78) u127 127),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u107 Z2228 107),Z6094,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u64 Z3271 64),(R Z6997 u92 92),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3574,Z7227,(R u65 Z65 65)⟩,⟨(R Z931 u90 90),Z4808,Z7700,(R Z931 u90 90)⟩,⟨Z1577,(R Z5364 u93 93),Z1577,Z1577⟩,⟨(R u113 Z2513 113),Z6486,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z249,Z3830,(R (R Z7333 u16 16) u92 92),Z249⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z4951 u127 127),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1862,(R (R Z5536 u87 87) u93 93),Z1862,Z1862⟩,⟨(R u49 Z2688 49),(R Z6796 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z394,Z4193,Z7436,Z394⟩,⟨Z1164,(R Z5078 u78 78),Z1164,Z1164⟩,⟨Z2056,Z5756,Z2056,Z2056⟩,⟨(R u126 Z2983 126),(R Z6925 u16 16),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z613,Z4570,Z7586,Z613⟩,⟨(R u26 Z1328 26),(R Z5208 u87 87),(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨(R u43 Z2245 43),Z6188,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3337,Z7027,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3632,(R Z7251 u92 92),(R u65 Z125 65)⟩,⟨Z986,(R Z4848 u127 127),(R Z7737 u92 92),Z986⟩,⟨Z1604,(R Z5421 u87 87),Z1604,Z1604⟩,⟨(R u49 Z2530 49),Z6586,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z309,Z3885,(R (R Z7358 u16 16) u92 92),Z309⟩,⟨Z1110,(R Z4974 u87 87),Z1110,Z1110⟩,⟨Z1885,(R (R Z5571 u87 87) u127 127),Z1885,Z1885⟩,⟨(R u126 Z2769 126),(R Z6829 u92 92),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4310 u127 127),Z7457,(R u65 Z446 65)⟩,⟨(R u56 Z1211 56),(R (R Z5103 u78 78) u87 87),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u102 Z2090 102),(R Z5806 u127 127),(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨Z3056,Z6944,Z3056,Z3056⟩⟩,⟨⟨(R Z694 u16 16),Z4684,Z7610,(R Z694 u16 16)⟩,⟨(R Z1407 u92 92),Z5252,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2277 107),(R Z6278 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3399,Z7098,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z175,Z3684,Z7287,Z175⟩,⟨Z1003,Z4889,Z7774,Z1003⟩,⟨(R (R Z1677 u92 92) u128 128),(R Z5461 u93 93),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u49 Z2579 49),Z6725,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z350 u87 87),Z4056,(R Z7393 u16 16),(R Z350 u87 87)⟩,⟨Z1128,Z5015,Z1128,Z1128⟩,⟨(R u102 Z1979 102),Z5666,(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R u56 Z2841 56),Z6857,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z4400 u87 87),Z7506,(R (R Z511 u78 78) u90 90)⟩,⟨(R (R Z1252 u87 87) u120 120),(R (R Z5139 u78 78) u93 93),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z2197,Z5984,Z2197,Z2197⟩,⟨(R u126 (R u109 Z3137 109) 126),Z6973,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z774,(R Z4751 u78 78),(R Z7647 u92 92),Z774⟩,⟨(R u26 Z1428 26),(R Z5284 u127 127),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u109 Z2325 109),Z6334,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3463,Z7165,Z3463,Z3463⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35478 ok35478)
